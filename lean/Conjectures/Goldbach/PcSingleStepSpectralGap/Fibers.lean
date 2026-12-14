import Conjectures.Goldbach.PcSingleStepSpectralGap.Chain

open Finset
noncomputable section
namespace CarryGap

namespace Params
variable (s : Params)

def err (G F : Pt → ℝ) (z : Pt) : ℝ :=
  ∑ r ∈ range (s.K+1), if s.ok r z then s.w r * (G z - F (s.flip r z))^2 else 0

lemma err_nn (G F : Pt → ℝ) (z : Pt) : 0 ≤ s.err G F z := by
  apply sum_nonneg
  intro r _
  split
  · exact mul_nonneg (s.w_nn _) (sq_nonneg _)
  · exact le_rfl

lemma draw_val {z : Pt} (hz : z ∈ s.sqr 0) (G : Pt → ℝ) :
    ∑ u ∈ s.chain z, s.mass u * G u =
      draw (s.len z) s.K s.w (fun i _ => G (s.pt z i)) := by
  rw [s.chain_sum hz]
  apply sum_congr rfl
  intro i _
  unfold mass
  rw [sum_mul]
  apply sum_congr rfl
  intro r hr
  simp only [s.pt_ok hz (Nat.le_of_lt_succ (mem_range.mp hr)),ite_mul,zero_mul]

lemma draw_err {z : Pt} (hz : z ∈ s.sqr 0) (G F : Pt → ℝ) :
    ∑ u ∈ s.chain z, s.err G F u =
      draw (s.len z) s.K s.w
        (fun i j => (G (s.pt z i) - F (s.flip 0 (s.pt z j)))^2) := by
  rw [s.chain_sum hz]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro r hr
  have h := Nat.le_of_lt_succ (mem_range.mp hr)
  simp only [s.pt_ok hz h, s.flip_index z h i]

lemma on_chain {z : Pt} (hz : z ∈ s.sqr 0) (G F : Pt → ℝ) {A : ℕ}
    (hzero : ∑ u ∈ s.chain z, s.mass u * G u = 0)
    (hs : (∀ u ∈ s.chain z, G u = 0) ∨
      (∃ L : ℕ, 1 ≤ L ∧ 2*L ≤ s.K+1 ∧ 2*L ≤ s.len z ∧ s.len z ≤ A*L ∧ s.K ≤ A*L) ∨
      s.len z ≤ 1) :
    s.p * (∑ u ∈ s.chain z, s.mass u * (G u)^2) ≤
      price A * ∑ u ∈ s.chain z, s.err G F u := by
  rcases hs with he|hs
  · rw [sum_eq_zero (fun i hi => show s.mass i * (G i)^2 = 0 by rw [he i hi];ring),mul_zero]
    exact mul_nonneg (price_pos A).le (sum_nonneg (fun _ _ => s.err_nn ..))
  rw [s.draw_val hz] at hzero
  rw [s.draw_val hz (fun u => (G u)^2),s.draw_err hz]
  let y := fun j => F (s.flip 0 (s.pt z j))
  rcases hs with ⟨L,hl,hk,hh,ha,hk'⟩|hh
  · exact variance s.hp (by linarith [s.hq]) s.lo_pos.le s.w_floor (s.w_scaled hk')
      hl hk hh ha hzero y
  · exact CarryGap.singleton (fun r _ => s.w_nn r) hzero hh s.p A y

lemma by_chain (f g : Pt → ℝ)
    (h : ∀ z ∈ s.sqr 0, ∑ u ∈ s.chain z, f u ≤ ∑ u ∈ s.chain z, g u) :
    ∑ u ∈ s.sqr 0, f u ≤ ∑ u ∈ s.sqr 0, g u := by
  let t := (s.sqr 0).image s.base
  have ht : ∀ u ∈ s.sqr 0, s.base u ∈ t := fun u hu => mem_image_of_mem _ hu
  rw [← sum_fiberwise_of_maps_to ht f,← sum_fiberwise_of_maps_to ht g]
  apply sum_le_sum
  intro a ha
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
  have he : (s.sqr 0).filter (fun u => s.base u = s.base z) = s.chain z := by
    ext u
    rw [mem_filter,s.mem_chain]
  rw [he]
  exact h z hz

end Params
end CarryGap
