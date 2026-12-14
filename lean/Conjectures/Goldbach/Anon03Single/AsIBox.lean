import Conjectures.Goldbach.Anon03Single.AsIDefs

/-!
Bounds for the four factors in a Type I box. At fixed positive product,
the first three divisors determine the fourth coordinate uniquely.
-/

open Finset ArithmeticFunction
noncomputable section
namespace ASingle.TI

variable {z S W h : ℕ} {i : Ix}

private lemma box_data (hi : i ∈ box z S W h) :
    ((1 ≤ i.1 ∧ i.1 ≤ S) ∧ i.1.Coprime h) ∧
    ((1 ≤ i.2.1 ∧ i.2.1 ≤ S) ∧ i.2.1.Coprime h) ∧
    ((1 ≤ i.2.2.1 ∧ i.2.2.1 ≤ W) ∧ i.2.2.1.Coprime h) ∧
    ((1 ≤ i.2.2.2 ∧ i.2.2.2 ≤ W) ∧ i.2.2.2.Coprime h) := by
  simp only [box,mem_product,smooth,rough,mem_filter,mem_Icc] at hi
  obtain ⟨⟨h₁,_,c₁⟩,⟨h₂,_,c₂⟩,⟨h₃,c₃,_⟩,h₄,c₄,_⟩ := hi
  exact ⟨⟨h₁,c₁⟩,⟨h₂,c₂⟩,⟨h₃,c₃⟩,⟨h₄,c₄⟩⟩

lemma scale_pos (hi : i ∈ box z S W h) : 1 ≤ scale i := by
  obtain ⟨⟨h₁,_⟩,⟨h₂,_⟩,⟨h₃,_⟩,h₄,_⟩ := box_data hi
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h₁.1 h₂.1) h₃.1) h₄.1

lemma scale_le (hi : i ∈ box z S W h) : scale i ≤ S * S * W * W := by
  obtain ⟨⟨h₁,_⟩,⟨h₂,_⟩,⟨h₃,_⟩,h₄,_⟩ := box_data hi
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h₁.2 h₂.2) h₃.2) h₄.2

lemma scale_cop (hi : i ∈ box z S W h) : (scale i).Coprime h := by
  obtain ⟨⟨_,c₁⟩,⟨_,c₂⟩,⟨_,c₃⟩,_,c₄⟩ := box_data hi
  exact ((c₁.mul_left c₂).mul_left c₃).mul_left c₄

lemma wt_le (i : Ix) : |wt i| ≤ 1 := by
  have hm (d : ℕ) : |(moebius d : ℝ)| ≤ 1 := by
    exact_mod_cast abs_moebius_le_one (n := d)
  have step {x : ℝ} (hx : |x| ≤ 1) (d : ℕ) : |x * (moebius d : ℝ)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hm d)).trans hx
  exact step (step (step (ChowlaLiouvilleTypeI.abs_liouville_real_le_one i.1)
    i.2.1) i.2.2.1) i.2.2.2

lemma fiber_le (z S W h y : ℕ) :
    ((box z S W h).filter (fun i => scale i = y)).card ≤ y.divisors.card ^ 3 := by
  let D := y.divisors
  have hD : (D ×ˢ D ×ˢ D).card = y.divisors.card ^ 3 := by
    rw [card_product,card_product]
    unfold D
    ring
  rw [← hD]
  refine card_le_card_of_injOn (fun i : Ix => (i.1,i.2.1,i.2.2.1)) ?_ ?_
  · intro j hj
    obtain ⟨hj,he⟩ := mem_filter.mp hj
    have hy : y ≠ 0 := he ▸ (Nat.ne_of_gt (scale_pos hj))
    simp only [mem_coe,D,mem_product,Nat.mem_divisors,hy,ne_eq,not_false_eq_true,and_true]
    rw [← he]
    exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _,
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _,
      dvd_mul_of_dvd_left (dvd_mul_left _ _) _⟩
  · rintro ⟨a,b,c,d⟩ hi ⟨a',b',c',d'⟩ hj he
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl,rfl,rfl⟩ := he
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    have hp : 0 < a*b*c := Nat.pos_of_mul_pos_right (scale_pos hi)
    have hd : d = d' := Nat.mul_left_cancel hp (hi'.trans (mem_filter.mp hj).2.symm)
    rw [hd]

end ASingle.TI
end
