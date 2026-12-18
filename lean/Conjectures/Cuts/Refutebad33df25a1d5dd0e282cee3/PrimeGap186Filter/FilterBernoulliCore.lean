import Mathlib

section
namespace Physical186.Coarse
open Finset
noncomputable section

def bern (u v : ℝ) : ℝ := ∑ i ∈ range 20, u^(39-i) * v^i * (Nat.choose 39 i : ℝ)

theorem bern_nonneg {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ bern u v := by
  apply Finset.sum_nonneg
  intros
  positivity

theorem bern_add (u v : ℝ) : bern u v + bern v u = (u+v)^39 := by
  rw [add_pow,show 39+1=20+20 by rfl,Finset.sum_range_add]
  rw [add_comm (bern u v)]
  apply congrArg₂ (·+·)
  · apply Finset.sum_congr rfl
    intro i _
    rw [mul_comm (v^(39-i))]
  · rw [← Finset.sum_range_reflect (fun i => u^(20+i)*v^(39-(20+i))*(Nat.choose 39 (20+i):ℝ)) 20]
    apply Finset.sum_congr rfl
    intro i h
    have hi := Finset.mem_range.mp h
    rw [show 20+(20-1-i) = 39-i by omega,show 39-(39-i)=i by omega,
      Nat.choose_symm (by omega : i≤39)]

theorem bern_bound {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (h : u+v=1) :
    bern u v ≤ u^20*2^39 := by
  have hu' : u ≤ 1 := by linarith
  have hv' : v ≤ 1 := by linarith
  have h2 : bern 1 1 ≤ (2:ℝ)^39 := by
    rw [show (2:ℝ)=1+1 by norm_num,← bern_add]
    exact le_add_of_nonneg_right (bern_nonneg (by norm_num) (by norm_num))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (pow_nonneg hu _))
  unfold bern
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  simp only [one_pow,one_mul]
  have := Finset.mem_range.mp hi
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine le_trans ?_ (pow_le_pow_of_le_one hu hu' (by omega : 20≤39-i))
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hv hv')

def massFilter (z : ℂ) : ℝ := bern (‖1+z‖^2/4) (‖1-z‖^2/4)

theorem massFilter_neg (z : ℂ) : massFilter (-z) = bern (‖1-z‖^2/4) (‖1+z‖^2/4) := by
  simp [massFilter,sub_eq_add_neg]

theorem massFilter_nonneg (z : ℂ) : 0 ≤ massFilter z :=
  bern_nonneg (by positivity) (by positivity)

theorem circle_sum {z : ℂ} (hz : ‖z‖=1) : ‖1+z‖^2/4 + ‖1-z‖^2/4 = 1 := by
  have h := parallelogram_law_with_norm ℂ 1 z
  rw [norm_one,hz] at h
  linarith

theorem massFilter_sum {z : ℂ} (hz : ‖z‖=1) :
    massFilter z + massFilter (-z) = 1 := by
  rw [massFilter_neg,massFilter,bern_add,circle_sum hz,one_pow]

theorem massFilter_le {z : ℂ} (hz : ‖z‖=1) {d : ℕ} (hd : d ≤ 40) :
    massFilter z ≤ ‖1+z‖^d := by
  rcases le_total 1 ‖1+z‖ with h|h
  · have := massFilter_sum hz
    have := massFilter_nonneg (-z)
    exact (show massFilter z ≤ 1 by linarith).trans (one_le_pow₀ h)
  refine le_trans (bern_bound (by positivity) (by positivity) (circle_sum hz)) ?_
  rw [div_pow,← pow_mul,show 2*20=40 by rfl]
  refine le_trans ?_ (pow_le_pow_of_le_one (norm_nonneg _) h hd)
  have hf : (0:ℝ) ≤ ‖1+z‖^40 := by positivity
  norm_num
  linarith

theorem massFilter_le' {z : ℂ} (hz : ‖z‖=1) {d : ℕ} (hd : d ≤ 40) :
    massFilter (-z) ≤ ‖1-z‖^d := by
  simpa only [sub_eq_add_neg] using massFilter_le (z := -z) (by rwa [norm_neg]) hd

theorem circle_order {z : ℂ} (hz : ‖z‖=1) (h : ‖1+z‖ ≤ ‖1-z‖) :
    1 ≤ ‖1-z‖ := by
  have e := circle_sum hz
  have h₀ := norm_nonneg (1+z)
  nlinarith

end
end Physical186.Coarse
end

