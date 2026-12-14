import Conjectures.Goldbach.PcFixedShiftApDistribution.Packet

noncomputable section
open Finset ArithmeticFunction
open KcOmegaVeryShortAsymptotic.Basic PCFourier
open scoped Classical ComplexConjugate
namespace PCDist

theorem progression_count {X m : ℕ} (hm : 0 < m) (hmx : m ≤ X) (w : Finset ℕ)
    (hw : w ⊆ range X) (hc : ∀ x ∈ w, ∀ y ∈ w, Nat.ModEq m x y) :
    (w.card:ℝ) ≤ 2 * X * (m:ℝ)⁻¹ := by
  have h : w.card ≤ (range (X/m+1)).card := by
    apply card_le_card_of_injOn (fun x => x/m)
    · intro x hx
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (hw hx)).le))
    · intro x hx y hy he
      exact (Nat.modEq_iff_eq_of_div_eq he).mp (hc x hx y hy)
  rw [card_range] at h
  have h2 : w.card * m ≤ 2*X :=
    (Nat.mul_le_mul_right m h).trans (by rw [add_mul,one_mul]; linarith [Nat.div_mul_le_self X m])
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  exact_mod_cast h2

namespace Packet
variable {b X D u : ℕ} {U : ℝ} {a : ℤ} (P : Packet b D u a)

def hit (n d : ℕ) : ℝ := if Nat.ModEq (b*d) n (P.v d) then 1 else 0

theorem hit_nn (n d : ℕ) : 0 ≤ P.hit n d := by unfold hit; split <;> norm_num

theorem pair (s : Scale b X D U) {d r : ℕ} (hd : d ∈ P.w) (hr : r ∈ P.w) :
    ∑ n ∈ range X, P.hit n d * P.hit n r ≤ 2 * X * (↑(d.lcm r):ℝ)⁻¹ := by
  obtain ⟨hd1,hd2⟩ := mem_Icc.mp (P.sub hd)
  obtain ⟨hr1,hr2⟩ := mem_Icc.mp (P.sub hr)
  have hm : d.lcm r ≤ X :=
    (Nat.le_of_dvd (Nat.mul_pos hd1 hr1)
      (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))).trans ((Nat.mul_le_mul hd2 hr2).trans s.dll)
  let good := fun n => Nat.ModEq (b*d) n (P.v d) ∧ Nat.ModEq (b*r) n (P.v r)
  let w := (range X).filter good
  have h : (∑ n ∈ range X, P.hit n d * P.hit n r) = (w.card:ℝ) := by
    calc
      _ = ∑ n ∈ range X, if good n then (1:ℝ) else 0 := by
        apply sum_congr rfl
        intro n _
        unfold good hit
        split_ifs <;> simp_all only [one_mul,mul_zero,zero_mul] <;> tauto
      _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [h]
  apply progression_count (Nat.lcm_pos hd1 hr1) hm _ (filter_subset _ _)
  intro x hx y hy
  obtain ⟨hxd,hxr⟩ := (mem_filter.mp hx).2
  obtain ⟨hyd,hyr⟩ := (mem_filter.mp hy).2
  exact Nat.mod_lcm ((hxd.trans hyd.symm).of_mul_left b) ((hxr.trans hyr.symm).of_mul_left b)


theorem f_norm (s : Scale b X D U) {n : ℕ} (hn : n ∈ range X) :
    ‖P.f n‖ ≤ logs X * ∑ d ∈ P.w, P.hit n d := by
  rw [f,mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro d hd
  unfold hit ap
  rw [norm_mul]
  split
  · rw [mul_one]
    exact (mul_le_of_le_one_left (norm_nonneg _) (P.small d hd)).trans
      (pw_le s.ten (mem_range.mp hn).le)
  · simp

theorem energy_raw (s : Scale b X D U) :
    ∑ n ∈ range X, ‖P.f n‖^2 ≤ 16 * X * logs X ^ 5 := by
  have hL := zero_le_one.trans (one_le_logs s.ten)
  have he := lcm_all D P.w P.sub
  calc
    _ ≤ ∑ n ∈ range X, (logs X * ∑ d ∈ P.w, P.hit n d)^2 :=
      sum_le_sum fun n hn => pow_le_pow_left₀ (norm_nonneg _) (P.f_norm s hn) _
    _ = logs X ^ 2 * ∑ d ∈ P.w, ∑ r ∈ P.w, ∑ n ∈ range X, P.hit n d * P.hit n r := by
      simp only [mul_pow]
      rw [← mul_sum]
      congr 1
      simp only [pow_two,sum_mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun _ _ => ?_
      rw [sum_comm]
    _ ≤ logs X ^ 2 * (2 * X * (harm D * harm D * harm D)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 2 * X))
      simp only [mul_sum]
      exact sum_le_sum fun _ hd => sum_le_sum fun _ hr => P.pair s hd hr
    _ ≤ logs X ^ 2 * (2 * X * ((2 * logs X) * (2 * logs X) * (2 * logs X))) := by
      have := harm_nonneg D
      have := harm_logs s.ten s.dX
      gcongr
    _ = _ := by ring

theorem energy (s : Scale b X D U) :
    ∑ j ∈ range X, ‖four X P.f ((j:ℝ)/X)‖^2 ≤ 16 * (X:ℝ)^2 * logs X ^ 5 := by
  rw [parse _ (lt_of_lt_of_le (by decide) s.ten)]
  exact (mul_le_mul_of_nonneg_left (P.energy_raw s) (Nat.cast_nonneg (α := ℝ) X)).trans_eq (by ring)

end Packet
end PCDist
