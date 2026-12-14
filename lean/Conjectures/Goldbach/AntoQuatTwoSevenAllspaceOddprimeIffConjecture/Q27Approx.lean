import Conjectures.Goldbach.AntoQuatTwoSevenAllspaceOddprimeIffConjecture.Q27Tile

-- Adapted from ji-jia, goldbach-proofs 9c332a37d, Q25Approx.
-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,7,14).

namespace Q27
open Q27MaxCore Finset Filter
open scoped Classical

theorem approx (P : Params) (h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop, TileBound P C T) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℕ in atTop,
      ∀ q ∈ Icc 1 (Qcut T), ∀ a ∈ (range q).filter (fun a => Nat.Coprime a q),
      ∀ β : ℝ, |β| ≤ Δ T →
        ‖P.poly.Psum T ((a : ℝ) / q + β) - M P q a * P.poly.Jint T β‖ ≤
          C * (T : ℝ)^2 / (L T)^110 := by
  obtain ⟨C, hC, htiles⟩ := h
  refine ⟨5 * (P.W:ℝ) + C, by positivity, ?_⟩
  filter_upwards [eventually_ready P, htiles] with T hT htile
  intro q hq a ha β hβ
  have hl := hT.logpos
  have h1 : 1 ≤ L T := by linarith [hT.hL]
  have hh : (0 : ℝ) < H T := by exact_mod_cast hT.hpos
  have hq0 : 0 < q := (mem_Icc.mp hq).1
  have hqL : (q:ℝ) ≤ L T ^ 20 :=
    (show (q:ℝ) ≤ (Qcut T:ℝ) by exact_mod_cast (mem_Icc.mp hq).2).trans
      (Nat.floor_le (by positivity))
  have hq2 : (q:ℝ)^2 ≤ L T ^ 90 := by
    refine (pow_le_pow_left₀ (by positivity) hqL 2).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ h1 (by decide)
  have hcoef : 5 * (P.W:ℝ) + (q:ℝ)^2 * C ≤
      (5 * (P.W:ℝ) + C) * L T ^ 90 := by
    rw [add_mul, mul_comm C]
    exact add_le_add (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1))
      (mul_le_mul_of_nonneg_right hq2 hC.le)
  let S := ∑ i ∈ range q, ∑ j ∈ range q, PC P q a i j T β
  have hgroup : ‖S - M P q a * P.poly.Jint T β * (H T:ℂ)‖ ≤
      (q:ℝ)^2 * (C * H T * (T:ℝ)^2 / (L T)^200) := by
    unfold S
    rw [M_tiles]
    simp only [sum_mul]
    rw [← sum_sub_distrib]
    calc
      _ ≤ ∑ _i ∈ range q, ∑ _j ∈ range q, C * H T * (T:ℝ)^2 / (L T)^200 := by
        refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
        rw [← sum_sub_distrib]
        exact (norm_sum_le _ _).trans (sum_le_sum (htile q hq a ha β hβ i hi))
      _ = _ := by simp only [sum_const, card_range, nsmul_eq_mul]; ring
  apply le_of_mul_le_mul_right _ hh
  calc
    _ = ‖(P.poly.Psum T ((a:ℝ) / q + β) - M P q a * P.poly.Jint T β) * (H T:ℂ)‖ := by
      rw [norm_mul, Complex.norm_natCast]
    _ ≤ 5 * (P.W:ℝ) * H T * (T:ℝ)^2 / L T ^ 200 +
          (q:ℝ)^2 * (C * H T * (T:ℝ)^2 / (L T)^200) := by
      rw [sub_mul, poly_expand P T hT]
      exact (norm_sub_le_norm_sub_add_norm_sub _ S _).trans
        (add_le_add (partition_phase P T q a β hT hq0 hβ) hgroup)
    _ = (5 * (P.W:ℝ) + (q:ℝ)^2 * C) * ((H T:ℝ) * (T:ℝ)^2 / L T ^ 200) := by ring
    _ ≤ ((5 * (P.W:ℝ) + C) * L T ^ 90) * ((H T:ℝ) * (T:ℝ)^2 / L T ^ 200) :=
      mul_le_mul_of_nonneg_right hcoef (by positivity)
    _ = _ := by field_simp

end Q27
