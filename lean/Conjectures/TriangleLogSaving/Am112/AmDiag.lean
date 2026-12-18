import Conjectures.TriangleLogSaving.Am112.AmLocal
namespace PairBudget
open Finset
noncomputable section

theorem hit_prod {D : Finset ℕ} (hD : AllPrime D) (n : ℕ) :
    ∏ p ∈ D, hit p n = hit (size D) n := by
  induction D using Finset.induction_on with
  | empty => simp [size,hit]
  | @insert p D hp ih =>
    have hd := hD.mono (subset_insert p D)
    have hc := size_coprime hd (hD p (mem_insert_self _ _)) hp
    have he : size (insert p D) = p * size D := prod_insert hp
    rw [prod_insert hp,ih hd,he]
    have hi : p * size D ∣ n ↔ p ∣ n ∧ size D ∣ n :=
      ⟨fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,
         fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    by_cases h₁ : p ∣ n <;> by_cases h₂ : size D ∣ n <;> simp [hit,hi,h₁,h₂]

theorem hit_avg (H d : ℕ) :
    ∑ h ∈ Icc 1 H, hit d h ≤ (H:ℝ) / (d:ℝ) := by
  have he : Icc 1 H = Ico 1 (H+1) := by
    ext
    simp only [mem_Ico,mem_Icc]
    omega
  rw [he,sum_Ico_eq_sum_range,Nat.add_sub_cancel]
  simp only [hit,add_comm 1,sum_boole,Nat.card_multiples]
  exact Nat.cast_div_le

theorem hit_avg_prod {D : Finset ℕ} (hD : AllPrime D) (H : ℕ) :
    ∑ h ∈ Icc 1 H, ∏ p ∈ D, (1 + hit p h) ≤ (H:ℝ) * ∏ p ∈ D, (1 + 1/(p:ℝ)) := by
  simp only [prod_one_add]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro U hU
  have hu := hD.mono (mem_powerset.mp hU)
  simp only [hit_prod hu,prod_div_distrib,prod_const_one,mul_one_div]
  simpa only [size,Nat.cast_prod] using hit_avg H (size U)

theorem diag_avg {D : Finset ℕ} (hD : AllPrime D) (H : ℕ) :
    ∑ h ∈ Icc 1 H, diag D h ≤ (H:ℝ) * ∏ p ∈ D, (wt p + 2/(p:ℝ)^2) := by
  simp only [diag,prod_mul_distrib,←mul_sum]
  apply (mul_le_mul_of_nonneg_left (hit_avg_prod hD H)
    (prod_nonneg (fun p hp => (wt_pos (hD p hp)).le))).trans
  rw [mul_left_comm,←prod_mul_distrib]
  apply le_of_eq
  congr 1
  apply prod_congr rfl
  intro p hp
  have : 0 < (p:ℝ) := by exact_mod_cast (hD p hp).pos
  unfold wt
  field_simp

theorem diag_total {P : Finset ℕ} (hP : AllPrime P) (H z : ℕ) :
    ∑ h ∈ Icc 1 H, ∑ D ∈ family P z, diag D h ≤ (H:ℝ) * corrMass P := by
  rw [sum_comm]
  calc
    _ ≤ ∑ D ∈ family P z, (H:ℝ) * ∏ p ∈ D, (wt p + 2/(p:ℝ)^2) :=
      sum_le_sum (fun D hD => diag_avg (hP.mono (mem_powerset.mp (mem_filter.mp hD).1)) H)
    _ ≤ ∑ D ∈ P.powerset, (H:ℝ) * ∏ p ∈ D, (wt p + 2/(p:ℝ)^2) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intro D _ _
      apply mul_nonneg (by positivity)
      apply prod_nonneg
      intro p _
      unfold wt
      positivity
    _ = _ := by
      rw [←mul_sum,←prod_one_add]
      simp only [corrMass,add_assoc]

end
end PairBudget
