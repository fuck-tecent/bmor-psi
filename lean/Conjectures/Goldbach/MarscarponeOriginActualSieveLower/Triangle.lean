import Mathlib
namespace OriginSieve
open Finset

lemma tri_sum (S : Finset ℕ) (w : ℕ → ℂ) :
    2 * (∑ b ∈ S, ∑ c ∈ S, if b ≤ c then w b * w c else 0) =
      (∑ b ∈ S, w b)*(∑ b ∈ S, w b) + ∑ b ∈ S, w b*w b := by
  let f := fun b c => if b ≤ c then w b*w c else 0
  have he : (∑ b ∈ S, ∑ c ∈ S, f b c) = ∑ b ∈ S, ∑ c ∈ S, f c b := sum_comm
  change 2 * (∑ b ∈ S, ∑ c ∈ S, f b c) = _
  rw [two_mul]
  conv_lhs => rhs; rw [he]
  rw [← sum_add_distrib,sum_mul,← sum_add_distrib]
  apply sum_congr rfl
  intro b hb
  rw [← sum_add_distrib,mul_sum]
  conv_rhs => rhs; rw [← sum_ite_eq_of_mem S b (fun _ => w b*w b) hb]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  unfold f
  rcases lt_trichotomy b c with h|rfl|h
  · simp [h.le,h.not_ge,h.ne]
  · simp
  · simp [h.le,h.not_ge,h.ne',mul_comm]

end OriginSieve
