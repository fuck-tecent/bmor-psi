import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.FSBlock
open Finset Filter Real
open scoped Classical Topology
noncomputable section
namespace PrimeSimplex
namespace Upper
variable {x R : ℕ} {η C : ℝ} {D : Finset ℕ} {f g : ℕ → ℕ} {w : ℕ → ℝ}

lemma joined (hx : 1 ≤ log x) (hC : 0 ≤ C) (hr : Rectangular x R η C)
    (hd : ∀ d ∈ D, Row x η d (f d) (g d)) :
    (∑ d ∈ D, gap C x d (f d) (g d)) ≤ 9*(log x)^8 * slot x := by
  let tag := fun d => (index x (f d),index x (g d))
  have ht : ∀ d ∈ D, tag d ∈ tags x := fun d h =>
    bin_mem hx (hd d h).first (hd d h).order (hd d h).right
  have h : (∑ t ∈ tags x, ∑ d ∈ D.filter (fun d => tag d = t), gap C x d (f d) (g d)) ≤
      ∑ _t ∈ tags x, slot x := by
    refine sum_le_sum fun t _ => ?_
    exact one_block (t:=t) hx hC hr (fun d h => hd d (mem_filter.mp h).1)
      (fun _ h => (mem_filter.mp h).2)
  rw [sum_fiberwise_of_maps_to ht,sum_const,nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (tags_bound hx) (by unfold slot; positivity))

lemma joined_weight (hx : 1 ≤ log x) (hC : 0 ≤ C) (hr : Rectangular x R η C)
    (hd : ∀ d ∈ D, Row x η d (f d) (g d)) (hw : ∀ d ∈ D, 0 < w d ∧ w d ≤ 1) :
    (∑ d ∈ D, w d * gap C x d (f d) (g d)) ≤ 9*(log x)^8 * slot x := by
  apply le_trans _ (joined (D:=D.filter (fun d => 0 < gap C x d (f d) (g d))) hx hC hr
    (fun d h => hd d (mem_filter.mp h).1))
  rw [sum_filter]
  apply sum_le_sum
  intro d hh
  split
  · rename_i h
    exact mul_le_of_le_one_left h.le (hw d hh).2
  rename_i h
  exact mul_nonpos_of_nonneg_of_nonpos (hw d hh).1.le (not_lt.mp h)

lemma padding (hx : 1 ≤ x) (hl : 1 ≤ log x)
    (hd : ∀ d ∈ D, Row x η d (f d) (g d)) (hw : ∀ d ∈ D, 0 < w d ∧ w d ≤ 1) :
    (∑ d ∈ D, w d * pad x d) ≤ 2*x/(log x)^3 * (1+log x) := by
  have hl' : 0 < log x := by linarith
  have hs : D ⊆ Icc 1 x := by
    intro d h
    have h₁ := hd d h
    exact mem_Icc.mpr ⟨h₁.pos,(Nat.le_mul_of_pos_right _ (h₁.first.trans h₁.order)).trans h₁.area⟩
  apply le_trans (b:=∑ d ∈ D, pad x d)
  · exact sum_le_sum fun _ h => mul_le_of_le_one_left (by unfold pad; positivity) (hw _ h).2
  unfold pad
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
    (ExceptionalModuli.sum_inv_nat_le_one_add_log x hx)

def waste (x : ℕ) (C : ℝ) := C * (2*x/(log x)^3 * (1+log x)) + 9*(log x)^8 * slot x

theorem weighted_raw (hx : 1 ≤ x) (hl : 1 ≤ log x) (hC : 0 ≤ C) (hr : Rectangular x R η C)
    (hd : ∀ d ∈ D, Row x η d (f d) (g d)) (hw : ∀ d ∈ D, 0 < w d ∧ w d ≤ 1) :
    (∑ d ∈ D, w d * ∑ q ∈ prim (f d) (g d), a x (d*q)) ≤
      C * (∑ d ∈ D, w d * (prim (f d) (g d)).card) + waste x C := by
  calc
    _ = C * (∑ d ∈ D, w d * (prim (f d) (g d)).card) +
        (C * (∑ d ∈ D, w d * pad x d) + (∑ d ∈ D, w d * gap C x d (f d) (g d))) := by
          rw [mul_sum,mul_sum,←sum_add_distrib,←sum_add_distrib]
          apply sum_congr rfl
          intro d _
          unfold gap
          ring
    _ ≤ _ := add_le_add_right (add_le_add (mul_le_mul_of_nonneg_left (padding hx hl hd hw) hC)
      (joined_weight hl hC hr hd hw)) _

lemma waste_le (hx : 1 ≤ x) (hl : 1 ≤ log x) (hC : 0 ≤ C) (k : ℕ) :
    waste x C / (((k+1:ℕ):ℝ)*Z x) ≤ (8*C+18) / log x := by
  have hl' : 0 < log x := by linarith
  have hz : 0 < Z x := by unfold Z; positivity
  have h₀ : (1:ℝ) ≤ (k+1:ℕ) := by exact_mod_cast (show 1 ≤ k+1 by omega)
  apply le_trans (b:=waste x C / Z x)
  · exact div_le_div_of_nonneg_left (by unfold waste slot; positivity) hz (le_mul_of_one_le_left hz.le h₀)
  rw [waste,slot,Z,add_div]
  have he : (8*C+18) / log x = 8*C/log x + 18/log x := add_div _ _ _
  rw [he]
  apply add_le_add
  · field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hl hC]
  field_simp
  linarith [one_le_pow₀ (n:=2) hl]

end Upper
end PrimeSimplex
end
