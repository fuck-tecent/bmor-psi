import Conjectures.Goldbach.PcSingleStepSpectralGap.Fibers

open Finset
noncomputable section
namespace CarryGap

namespace Params
variable (s : Params)

lemma sqr_subset (r : ℕ) : s.sqr r ⊆ s.sqr 0 := by
  intro z hz
  rw [s.mem_sqr, ok] at hz ⊢
  have := s.m_mono r
  omega

lemma inside (r : ℕ) (f : Pt → ℝ) :
    ∑ z ∈ s.sqr 0, (if s.ok r z then f z else 0) = ∑ z ∈ s.sqr r, f z := by
  have he : (s.sqr 0).filter (s.ok r) = s.sqr r := by
    ext z
    rw [mem_filter,← s.mem_sqr]
    exact and_iff_right_of_imp (fun h => s.sqr_subset r h)
  rw [← sum_filter,he]

lemma flip_sum (r : ℕ) (f : Pt → ℝ) :
    ∑ z ∈ s.sqr r, f z = ∑ z ∈ s.sqr r, f (s.flip r z) := by
  have h {z : Pt} (hz : z ∈ s.sqr r) : s.flip r z ∈ s.sqr r := by
    simp only [s.mem_sqr,ok,flip] at hz ⊢
    omega
  have h' {z : Pt} (hz : z ∈ s.sqr r) : s.flip r (s.flip r z) = z := by
    rw [s.mem_sqr,ok] at hz
    apply Prod.ext <;> simp only [flip] <;> omega
  symm
  exact sum_bij' (fun z _ => s.flip r z) (fun z _ => s.flip r z)
    (fun _ hz => h hz) (fun _ hz => h hz) (fun _ hz => h' hz)
    (fun _ hz => h' hz) (fun _ _ => rfl)

lemma mixed (G : Pt → ℝ) {z : Pt} (hz : z ∈ s.sqr 0) :
    ∑ r ∈ range (s.K+1), (if s.ok r z then s.w r * G (s.flip r z) else 0) =
      s.mass z * s.trans G z := by
  have hn := (s.mass_pos hz).ne'
  rw [trans,ite_eq_right hn,mul_inv_cancel_left₀ hn]

lemma cross (G : Pt → ℝ) :
    ∑ z ∈ s.sqr 0, ∑ r ∈ range (s.K+1),
      (if s.ok r z then s.w r * G z * s.trans G (s.flip r z) else 0) =
    ∑ z ∈ s.sqr 0, s.mass z * (s.trans G z)^2 := by
  calc
    _ = ∑ z ∈ s.sqr 0, ∑ r ∈ range (s.K+1),
        (if s.ok r z then s.w r * G (s.flip r z) * s.trans G z else 0) := by
      rw [sum_comm,sum_comm (s:=s.sqr 0) (t:=range (s.K+1))]
      apply sum_congr rfl
      intro r _
      rw [s.inside,s.inside,s.flip_sum r (fun z => s.w r * G z * s.trans G (s.flip r z))]
      apply sum_congr rfl
      intro z hz
      have he : s.flip r (s.flip r z) = z := by
        rw [s.mem_sqr,ok] at hz
        apply Prod.ext <;> simp only [flip] <;> omega
      rw [he]
    _ = _ := by
      apply sum_congr rfl
      intro z hz
      rw [sq,← mul_assoc,← s.mixed G hz,sum_mul]
      simp only [ite_mul,zero_mul]

def norm2 (G : Pt → ℝ) := ∑ z ∈ s.sqr 0, s.mass z * (G z)^2

lemma norm2_nn (G : Pt → ℝ) : 0 ≤ s.norm2 G :=
  sum_nonneg fun z _ => mul_nonneg (s.mass_nn z) (sq_nonneg _)

lemma square_flip (G : Pt → ℝ) :
    ∑ z ∈ s.sqr 0, ∑ r ∈ range (s.K+1), (if s.ok r z then
      s.w r * (G (s.flip r z))^2 else 0) = s.norm2 G := by
  unfold norm2 mass
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm,sum_comm (s:=s.sqr 0) (t:=range (s.K+1))]
  apply sum_congr rfl
  intro r _
  rw [s.inside,s.inside]
  exact (s.flip_sum r (fun z => s.w r * (G z)^2)).symm

lemma identity (G : Pt → ℝ) :
    ∑ z ∈ s.sqr 0, s.err G (s.trans G) z = s.norm2 G - s.norm2 (s.trans G) := by
  have he (z : Pt) (r : ℕ) :
      (if s.ok r z then s.w r * (G z - s.trans G (s.flip r z))^2 else 0) =
      (if s.ok r z then s.w r else 0) * G z ^ 2 -
      2 * (if s.ok r z then s.w r * G z * s.trans G (s.flip r z) else 0) +
      (if s.ok r z then s.w r * (s.trans G (s.flip r z))^2 else 0) := by
    split <;> ring
  unfold err
  simp only [he,sum_add_distrib,sum_sub_distrib,← mul_sum]
  rw [s.square_flip,s.cross]
  simp only [← sum_mul]
  unfold norm2 mass
  ring

end Params
end CarryGap
