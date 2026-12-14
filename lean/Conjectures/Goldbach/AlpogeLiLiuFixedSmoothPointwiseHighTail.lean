import Conjectures.Goldbach.AlpogeLiLiuFixedSmoothMellinFourthDecay
import Conjectures.Goldbach.AlpogeLiLiuFixedSmoothZeroFourthTail

theorem Conjectures.Goldbach.AlpogeLiLiuFixedSmoothPointwiseHighTail : (by
  classical
  exact
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2
    let window : ℝ → ℝ := fun u =>
      Real.smoothTransition (16*(u-3/8)) * Real.smoothTransition (16*(5/8-u))
    let zeroTerm : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → ℂ → ℂ :=
      fun N _ χ z =>
        (analyticOrderNatAt χ.LFunction z : ℂ) *
          (N : ℂ)^(Complex.I * (z.im : ℂ)) *
          (∫ u in Set.Icc (3/8 : ℝ) (5/8),
            (window u : ℂ) * (u : ℂ)^(-(1/2 : ℂ) + Complex.I * (z.im : ℂ)))
    let zeroSet : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → Type :=
      fun N _ χ => {z : ℂ // z.re = 1/2 ∧ χ.LFunction z = 0}
    ∀ N : ℕ, 625001627654 ≤ N → Even N → localGRH N →
      ∀ inst : NeZero N,
        letI : NeZero N := inst
        let converges : Prop := ∀ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) = -1 →
          Summable (fun z : zeroSet N χ => ‖zeroTerm N χ z.val‖)
        let T : ℝ := (Real.log N)^4
        let high : DirichletCharacter ℂ N → ℂ := fun χ =>
          ∑' z : zeroSet N χ, if z.val.im ≠ 0 ∧ T < |z.val.im| then zeroTerm N χ z.val else 0
        converges →
          ∀ χ : DirichletCharacter ℂ N, χ (-1 : ZMod N) = -1 →
            ‖high χ‖ ≤ 1/(128*(1+Real.log (N : ℝ)))) := by
  classical
  dsimp only
  intro N hN he hg inst
  intro _ χ hχ
  have hN3 : (3:ℝ) ≤ N := by exact_mod_cast (show 3 ≤ N by omega)
  have hlog : 1 ≤ Real.log (N:ℝ) :=
    le_trans (by linarith [Real.log_three_gt_d9] : (1:ℝ) ≤ Real.log 3)
      (Real.log_le_log (by norm_num) hN3)
  have ht : (1:ℝ) ≤ (Real.log (N:ℝ))^4 := one_le_pow₀ hlog
  have hz := Conjectures.Goldbach.AlpogeLiLiuFixedSmoothZeroFourthTail N hN he hg inst χ hχ
  dsimp only at hz
  obtain ⟨hs,hb⟩ := hz
  refine le_trans (tsum_of_norm_bounded (hs.hasSum.mul_left ((2:ℝ)^36)) ?_) ?_
  · intro z
    by_cases h : (Real.log (N:ℝ))^4 < |z.val.im|
    · have hn : z.val.im ≠ 0 := abs_pos.mp (by linarith)
      rw [if_pos ⟨hn,h⟩, if_pos h]
      have phase : ‖(N:ℂ)^(Complex.I * (z.val.im:ℂ))‖ = 1 := by
        rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < N)]
        simp [Complex.mul_re]
      rw [norm_mul, norm_mul, phase, mul_one, Complex.norm_natCast]
      have hm := Conjectures.Goldbach.AlpogeLiLiuFixedSmoothMellinFourthDecay
        z.val.im (ht.trans h.le)
      exact (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (analyticOrderNatAt χ.LFunction z.val))).trans
        (le_of_eq (by ring))
    · rw [if_neg (fun hh => h hh.2), if_neg h, norm_zero, mul_zero]
  · refine (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 2^36)).trans ?_
    have hp : 0 < 1 + Real.log (N:ℝ) := by linarith
    apply le_of_eq
    field_simp
    <;> ring

