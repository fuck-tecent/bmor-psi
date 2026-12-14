import Conjectures.Goldbach.Anon05Sign.AsTwist
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical ComplexConjugate
noncomputable section
namespace As05


lemma block_le {α : Type*} (s : Finset α) (f : α → ℂ) {C : ℝ}
    (h : ∀ z ∈ s, ‖f z‖ ≤ C) : ‖∑ z ∈ s, f z‖ ≤ s.card * C := by
  exact (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ h).trans_eq (nsmul_eq_mul _ _))

theorem averaged_disk {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (d : α → G) (F : Fn) (hf : ∀ t, ‖F t‖ ≤ 1)
    {X Z D E : ℝ} (hX : 1 ≤ X) (hZ : 1 ≤ Z) (hD : 1 ≤ D)
    (hd : D ≤ √X) (hE : 0 ≤ E) (hδ : ∀ i ∈ s, ‖ι (d i)‖ ≤ D)
    (hgood : ∀ z ∈ disk X, z ∉ disk Z → ‖∑ i ∈ s, F (d i + z)‖ ≤ s.card * E) :
    ‖∑ z ∈ disk X, F z‖ ≤ 47*X*E + 47*Z + 200*D*√X := by
  let B := fun z => ∑ i ∈ s, F (d i + z)
  have hx := zero_le_one.trans hX
  have hu : ‖∑ z ∈ disk X, B z‖ ≤ s.card * (47*X*E + 47*Z) := by
    rw [← sum_inter_add_sum_sdiff (disk X) (disk Z) B,add_comm]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖∑ z ∈ disk X \ disk Z, B z‖ ≤ 47*X*(s.card * E) := by
      refine (block_le _ _ (fun z hz => hgood z (mem_sdiff.mp hz).1
        (mem_sdiff.mp hz).2)).trans ?_
      exact mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (card_le_card sdiff_subset)).trans (disk_le hX)) (by positivity)
    have h2 : ‖∑ z ∈ disk X ∩ disk Z, B z‖ ≤ 47*Z*(s.card * 1) := by
      refine (block_le _ _ (fun z _ => block_le s (fun i => F (d i + z))
        (fun i _ => hf _))).trans ?_
      exact mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (disk_le hZ)) (by positivity)
    exact (add_le_add h1 h2).trans_eq (by ring)
  let S := ∑ z ∈ disk X, F z
  have he : ‖(∑ z ∈ disk X, B z) - (s.card:ℂ)*S‖ ≤ (s.card:ℝ)*(200*D*√X*1) := by
    unfold B
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    exact block_le s _ (fun i hi => disk_translate hx hD hd (hδ i hi) zero_le_one hf)
  have hn : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  apply le_of_mul_le_mul_left _ hn
  rw [← Complex.norm_natCast s.card, ← norm_mul]
  refine (norm_le_norm_add_norm_sub (∑ z ∈ disk X, B z) _).trans ?_
  rw [Complex.norm_natCast]
  exact (add_le_add hu he).trans_eq (by ring)

end As05
