import Conjectures.Erdos.Beal55DigitPhase.Twist
open Finset
namespace BealDigitMR
lemma phase_residue (j k l : ℕ) :
    eAdd (j * ((k*l:ℕ):ℝ) / 60) = eAdd (j * ((k % 60:ℕ):ℝ) * l / 60) := by
  have h : (k:ℝ) = ((k % 60:ℕ):ℝ) + 60*((k/60:ℕ):ℝ) := by
    exact_mod_cast (Nat.mod_add_div k 60).symm
  rw [Nat.cast_mul]
  conv_lhs => rw [h]
  conv_rhs => rw [← eAdd_add_nat _ (j*(k/60)*l)]
  simp only [Nat.cast_mul]
  congr 1
  ring

lemma residue_bound (j q : ℕ) (α : ℝ) (s : Finset ℕ) (t : ℕ → Finset ℕ)
    (a b : ℕ → ℂ) (ha : ∀ k, ‖a k‖ ≤ 1) (hb : ∀ l, ‖b l‖ ≤ 1)
    {B : ℝ}
    (H : ∀ u v : ℕ → ℂ, (∀ k, ‖u k‖ ≤ 1) → (∀ l, ‖v l‖ ≤ 1) →
      ‖∑ k ∈ s, u k * ∑ l ∈ t k, v l * fDigit q α (k*l)‖ ≤ B) :
    ‖∑ k ∈ s, a k * ∑ l ∈ t k, b l * twist j q α (k*l)‖ ≤ 60 * B := by
  let u := fun r k : ℕ => if k % 60 = r then a k else 0
  let v := fun r l : ℕ => b l * eAdd (j*(r:ℝ)*l/60)
  have he : ∑ k ∈ s, a k * ∑ l ∈ t k, b l * twist j q α (k*l) =
      ∑ r ∈ range 60, ∑ k ∈ s, u r k * ∑ l ∈ t k, v r l * fDigit q α (k*l) := by
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_eq_single_of_mem (k % 60) (mem_range.mpr (Nat.mod_lt _ (by decide)))]
    · simp only [u,ite_true]
      congr 1
      refine sum_congr rfl fun l _ => ?_
      unfold twist v
      rw [phase_residue]
      ring
    · intro r _ hr
      simp [u,Ne.symm hr]
  rw [he]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _r ∈ range 60, B := by
      apply sum_le_sum
      intro r _
      apply H
      · intro k
        unfold u
        split_ifs
        · exact ha k
        · simp
      · intro l
        simp only [v,norm_mul,norm_eAdd,mul_one]
        exact hb l
    _ = _ := by simp
end BealDigitMR
