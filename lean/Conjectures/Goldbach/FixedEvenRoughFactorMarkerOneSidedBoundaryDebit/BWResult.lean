import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.BWBound
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace Boundary

lemma transfer_limit {m : ℝ} (h : Tendsto plain atTop (𝓝 m)) : Tendsto model atTop (𝓝 m) := by
  have ht := asymptotic_model.add (normalization.mul h)
  rw [one_mul,zero_add] at ht
  exact ht.congr (fun x => sub_add_cancel _ _)

def Lower (f : ℕ → ℝ) (m : ℝ) := ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, m - ε ≤ f x

lemma scale_pos : ∀ᶠ x : ℕ in atTop, 0 < scale x :=
  normalization.eventually (lt_mem_nhds zero_lt_one)

theorem transfer_lower {m : ℝ} (h : Lower plain m) : Lower model m := by
  intro ε he
  have h₁ := asymptotic_model.add (normalization.mul_const (m-ε/2))
  rw [one_mul,zero_add] at h₁
  filter_upwards [scale_pos,h (ε/2) (half_pos he),
    h₁.eventually (lt_mem_nhds (show m-ε < m-ε/2 by linarith))] with x hx hm he'
  change m-ε < model x - scale x * plain x + scale x * (m-ε/2) at he'
  linarith [mul_le_mul_of_nonneg_left hm hx.le]

theorem transfer_iff {m : ℝ} : Lower model m ↔ Lower plain m := by
  refine ⟨?_,transfer_lower⟩
  intro h ε he
  have h₁ := asymptotic_model.add (normalization.mul_const (m-ε))
  rw [one_mul,zero_add] at h₁
  filter_upwards [scale_pos,h (ε/2) (half_pos he),
    h₁.eventually (gt_mem_nhds (show m-ε < m-ε/2 by linarith))] with x hx hm he'
  change model x - scale x * plain x + scale x * (m-ε) < m-ε/2 at he'
  exact le_of_mul_le_mul_left (show scale x * (m-ε) ≤ scale x * plain x by linarith) hx

end Boundary
end
