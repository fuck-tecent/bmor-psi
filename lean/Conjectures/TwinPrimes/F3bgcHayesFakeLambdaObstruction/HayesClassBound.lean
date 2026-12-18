import Conjectures.Goldbach.FqMonicThreeIrreducibles.JetSupportPart1

open scoped BigOperators Classical
open FqMonicThree.Jet

namespace FHayes

noncomputable section

variable {G : Type*} [CommGroup G] [Fintype G]

noncomputable local instance dualFintype : Fintype (G →* ℂˣ) := Fintype.ofFinite _

theorem single_class_bound (a : G → ℂ) (x : G) (E : ℝ) (hE : 0 ≤ E)
    (ha : ∀ χ : G →* ℂˣ, χ ≠ 1 → ‖rayMoment a χ‖ ≤ E) :
    ‖a x - (∑ y, a y) / (Fintype.card G : ℂ)‖ ≤ E := by
  classical
  let f : G → ℂ := fun y => if y = x then 1 else 0
  have hf : centered a f = a x - (∑ y, a y) / (Fintype.card G : ℂ) := by
    simp [centered, f]
  have hc (χ : G →* ℂˣ) : ‖coefficient f χ‖ = 1 := by
    simp only [coefficient, f, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    rw [Units.val_inv_eq_inv_val, norm_inv, norm_eval_character, inv_one]
  have h := norm_centered_times_card a f E hE ha
  rw [hf] at h
  simp_rw [hc] at h
  have hcard : Nat.card (G →* ℂˣ) = Fintype.card G := by
    simpa only [Nat.card_eq_fintype_card] using
      (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  have hc' : Fintype.card (G →* ℂˣ) = Fintype.card G := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  rw [hc', mul_comm E] at h
  exact (mul_le_mul_iff_right₀ (show 0 < (Fintype.card G : ℝ) by exact_mod_cast Fintype.card_pos)).mp h

theorem sum_fiber_weight {α : Type*} (s : Finset α) (r : α → G)
    (w : α → ℂ) (f : G → ℂ) :
    (∑ x : G, (∑ y ∈ s, if r y = x then w y else 0) * f x) =
      ∑ y ∈ s, w y * f (r y) := by
  classical
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y hy
  simp [ite_mul]

theorem weighted_class_bound {α : Type*} (s : Finset α) (r : α → G)
    (w : α → ℂ) (x : G) (E : ℝ) (hE : 0 ≤ E)
    (ha : ∀ χ : G →* ℂˣ, χ ≠ 1 → ‖∑ y ∈ s, w y * (χ (r y) : ℂ)‖ ≤ E) :
    ‖(∑ y ∈ s, if r y = x then w y else 0) -
      (∑ y ∈ s, w y) / (Fintype.card G : ℂ)‖ ≤ E := by
  classical
  let a : G → ℂ := fun x => ∑ y ∈ s, if r y = x then w y else 0
  have ha' : ∀ χ : G →* ℂˣ, χ ≠ 1 → ‖rayMoment a χ‖ ≤ E := by
    intro χ hχ
    simpa only [rayMoment, a, sum_fiber_weight] using ha χ hχ
  have htotal : ∑ x : G, a x = ∑ y ∈ s, w y := by
    simpa only [mul_one] using sum_fiber_weight s r w (fun _ => 1)
  simpa only [htotal, a] using single_class_bound a x E hE ha'


end
end FHayes
