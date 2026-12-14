import Conjectures.Goldbach.Ogp12FiWeighted.PhysicalSpace

/- The fourth moment argument for physical space only needs 4θ ≤ 1.
   Adapted from Ogp12FiWeighted.PhysicalSpace. -/

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Conjectures.Goldbach.Ogp12FiWeighted_aux
open Finset Filter
noncomputable section

open GaussianChen

lemma fw_card {X : ℝ} (hx : 0 ≤ X) {W : Finset (ℤ × ℤ)}
    (hw : ∀ w ∈ W, 0 < rad w ∧ rad w ≤ ⌊X⌋₊) : (W.card : ℝ) ≤ 60 * X := by
  have hs : W ⊆ (gBallPos ⌊X⌋₊).map lattice.toEmbedding := by
    intro w h
    obtain ⟨hp, hu⟩ := hw w h
    exact mem_map.mpr ⟨lattice.symm w, mem_gBallPos.mpr ⟨(gnorm_pos_iff _).mp hp, hu⟩,
      lattice.apply_symm_apply _⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [card_map]
  exact (disk_card_bound _).trans (mul_le_mul_of_nonneg_left (Nat.floor_le hx) (by norm_num))

theorem fw_physical_space {X θ : ℝ} (hx : 1 ≤ X) (hθ : θ < 3 / 22) {c : ℕ → ℕ}
    {Q : Finset ℕ} (hq : Q ⊆ unitModuli X θ c) {W : Finset (ℤ × ℤ)} (hw : ∀ w ∈ W, 0 < rad w ∧ rad w ≤ ⌊X⌋₊)
    {p : ℕ → ℤ × ℤ → ℤ → ℂ} (hp : ∀ q ∈ Q, ∀ w ∈ W, NormalKernel X q w (p q w))
    {f : ℤ × ℤ → ℤ × ℤ → ℂ} (hf : ∀ w ∈ W, ∀ z, ‖f w z‖ ≤ 1)
    (hs : ∀ w ∈ W, ∀ z, f w z ≠ 0 → (rad w : ℝ) * rad z ≤ X) :
    ∑ w ∈ W, ∑' z, ‖aggregate Q c p f w z‖ ^ 2 ≤ 540 * X * (1 + Real.log (10 * X)) ^ 64 := by
  have hx' : 0 < X := by linarith
  have hy : 1 ≤ 10 * X := by linarith
  have hr : (⌊X ^ θ⌋₊ : ℝ) ^ 4 ≤ 10 * X := by
    refine (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity : 0 ≤ X ^ θ)) 4).trans ?_
    rw [← Real.rpow_mul_natCast hx'.le]
    exact (Real.rpow_le_rpow_of_exponent_le hx (by push_cast; linarith : θ * (↑(4 : ℕ) : ℝ) ≤ 1)).trans
      (by rw [Real.rpow_one]; linarith)
  have hqr : Q ⊆ Icc 1 ⌊X ^ θ⌋₊ := hq.trans (filter_subset _ _)
  have hc : ∀ q ∈ Q, (c q).Coprime q := fun _ h => (mem_filter.mp (hq h)).2
  have hb (q : ℕ) (h : q ∈ Q) (w : ℤ × ℤ) (h' : w ∈ W) :=
    bounded_gram (mem_Icc.mp (hqr h)).1 (c q) (hp q h w h') (hf w h') (hs w h')
  refine le_trans (physical_majorant hy hr hqr hc (fun w h => (hw w h).1)
    (G := aggregate Q c p f) ?_ ?_) ?_
  · intro w h z
    refine (norm_sum_le _ _).trans (sum_le_sum fun q h' => ?_)
    have ht := hb q h' w h
    unfold hits; split
    · exact ht.1 _
    next hn => rw [not_ne_iff.mp fun he => hn (ht.2 z he).2, norm_zero]
  · intro w h z hz
    obtain ⟨q, h', hne⟩ := exists_ne_zero_of_sum_ne_zero hz
    exact Nat.le_floor (by rw [Nat.cast_mul]; exact ((hb q h' w h).2 z hne).1)
  · have hcard := fw_card hx'.le hw
    have hl := one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg hy) : 1 ≤ 1 + Real.log (10 * X))
      (n := 64)
    linarith only [hcard, mul_le_mul_of_nonneg_left hl hx'.le]

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
