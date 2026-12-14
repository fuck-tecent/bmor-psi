import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27Weights

-- Adapted from ji-jia, goldbach-proofs 9c332a37d, Q25Poly.
-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,7,14).

namespace Q27
open Q27MaxCore Finset Filter
open scoped Classical
noncomputable section

theorem polyBounded (P : Params) : ∀ᶠ T : ℕ in atTop, P.poly.Bounded T := by
  filter_upwards [eventually_ready P] with T h k _
  have ht0 : (0 : ℝ) < H T := by exact_mod_cast h.hpos
  have ht1 : (Ts T).card = H T := by simp [Ts, Nat.card_Icc]
  have hs (t : ℕ) (ht : t ∈ Ts T) :
      ‖∑ n ∈ P.Ns T, if P.freq n t = k then P.mass n t else 0‖ ≤ L T ^ 3 := by
    by_cases hk : ∃ n ∈ P.Ns T, P.freq n t = k
    · obtain ⟨n,hn,he⟩ := hk
      rw [Finset.sum_eq_single_of_mem n hn, ite_eq_left he]
      · exact h.mass_le n hn t ht
      · intro m _ hmn
        rw [ite_eq_right]
        exact fun he' => hmn (by unfold Params.freq at he he'; omega)
    · rw [Finset.sum_eq_zero]
      · rw [norm_zero]; have := h.logpos; positivity
      · exact fun n hn => ite_eq_right (fun he => hk ⟨n,hn,he⟩)
  change ‖P.ww T k‖ ≤ _
  rw [Params.ww, norm_div, Complex.norm_natCast, div_le_iff₀ ht0]
  exact (norm_sum_le _ _).trans ((sum_le_sum hs).trans (by
    rw [sum_const, nsmul_eq_mul, ht1, mul_comm]))

theorem poly_expand (P : Params) (T : ℕ) (h : Ready P T) (α : ℝ) :
    P.poly.Psum T α * (H T : ℂ) =
      ∑ n ∈ P.Ns T, ∑ t ∈ Ts T, P.mass n t * e (-(P.freq n t : ℝ) * α) := by
  let S := Finset.Icc (0 : ℤ) (P.poly.U T : ℤ)
  have hh : (H T:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h.hpos.ne'
  change (∑ k ∈ S, P.ww T k * e (-(k:ℝ)*α)) * (H T:ℂ) = _
  have h₁ (k : ℤ) :
      P.ww T k * e (-(k:ℝ)*α) * (H T:ℂ) =
        ∑ n ∈ P.Ns T, ∑ t ∈ Ts T,
          (if P.freq n t = k then P.mass n t else 0) * e (-(k:ℝ)*α) := by
    rw [mul_right_comm, Params.ww, div_mul_cancel₀ _ hh, Finset.sum_comm]
    simp only [Finset.sum_mul]
  rw [Finset.sum_mul]
  simp_rw [h₁]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun t ht => ?_
  simp only [ite_mul, zero_mul, sum_ite_eq, ite_eq_left (show P.freq n t ∈ S from h.freq_mem n hn t ht)]

end
end Q27
