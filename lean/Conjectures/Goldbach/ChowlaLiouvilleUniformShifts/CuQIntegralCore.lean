import Conjectures.Goldbach.MoebiusShiftedPrimesSubexpShift

/-!
SPDX-License-Identifier: Apache-2.0

The frequency split is adapted from Goldbach-Proofs contributors,
MoebiusShiftedPrimesSubexpShift, q34_bad_implies_principal_and_small_t.
For a single dyadic band we use q85 and q64 from MoebiusShiftedPrimesLargeShift
to estimate the square in the weighted integral.
-/

namespace CU.MA
open Filter MeasureTheory GoldbachMod8a GoldbachQuasiRh GoldbachSubexpMajor
open scoped Classical

private lemma prime_cut_integral {ω B : ℝ} (hB : 0 < B) (F : ℝ → ℂ)
    (hf : ∀ ξ, ‖F ξ‖ ≤ 1)
    (hnear : ∀ ξ : ℝ, |ξ| ≤ B → ‖F ξ‖ ≤ B⁻¹) :
    (∫ ξ : ℝ, ‖q46 (-ω) ξ‖ * ‖F ξ‖^2) ≤
      (12020 * (1 + |ω|) + 12000 * (2 * Real.pi) * (1 + |ω|)^2) / B := by
  let s := (Set.Icc (-B) B)ᶜ
  have hs : MeasurableSet s := measurableSet_Icc.compl
  let w := fun ξ : ℝ => ‖q46 (-ω) ξ‖
  have hw : Integrable w volume := (q64 (-ω)).1
  have h₁ := hw.const_mul B⁻¹
  have h₂ := hw.indicator hs
  have hw0 (ξ : ℝ) : 0 ≤ w ξ := norm_nonneg _
  have hi : (∫ ξ : ℝ, ‖q46 (-ω) ξ‖ * ‖F ξ‖^2) ≤
      ∫ ξ : ℝ, B⁻¹ * w ξ + s.indicator w ξ := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun ξ =>
      mul_nonneg (norm_nonneg _) (sq_nonneg _)) (h₁.add h₂) (Eventually.of_forall fun ξ => ?_)
    have hsq : ‖F ξ‖^2 ≤ ‖F ξ‖ := by
      rw [sq]
      exact mul_le_of_le_one_right (norm_nonneg _) (hf ξ)
    change w ξ * ‖F ξ‖^2 ≤ B⁻¹ * w ξ + s.indicator w ξ
    by_cases hx : |ξ| ≤ B
    · have hx' : ξ ∉ s := not_not.mpr (abs_le.mp hx)
      rw [Set.indicator_of_notMem hx', add_zero, mul_comm B⁻¹]
      exact mul_le_mul_of_nonneg_left (hsq.trans (hnear ξ hx)) (hw0 ξ)
    · have hx' : ξ ∈ s := fun h => hx (abs_le.mpr h)
      rw [Set.indicator_of_mem hx']
      exact (mul_le_of_le_one_right (hw0 ξ) (hsq.trans (hf ξ))).trans
        (le_add_of_nonneg_left (mul_nonneg (inv_nonneg.mpr hB.le) (hw0 ξ)))
  rw [integral_add h₁ h₂, integral_const_mul, integral_indicator hs] at hi
  have hm := (q64 (-ω)).2
  have ht := q46_tail_bound (-ω) hB
  rw [abs_neg] at hm ht
  rw [add_div, div_eq_inv_mul]
  exact hi.trans (add_le_add (mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hB.le)) ht)

private lemma prime_cut_cost {A D L ω : ℝ} (hA : 1 ≤ A)
    (hL : 1000000 ≤ L) (hω : |ω| ≤ 2 * L^A) :
    (12020 * (1 + |ω|) + 12000 * (2 * Real.pi) * (1 + |ω|)^2) /
      L^(D + 2*A + 1) ≤ L^(-D) := by
  have hl : 1 ≤ L := by linarith
  have hp := zero_lt_one.trans_le hl
  have hu := Real.one_le_rpow hl (zero_le_one.trans hA)
  have hv : 1 + |ω| ≤ 3 * L^A := by linarith
  have hw : 1 + |ω| ≤ 3 * (L^A)^2 := hv.trans
    (mul_le_mul_of_nonneg_left (by nlinarith only [hu]) (by norm_num))
  have hc : 12000 * (2 * Real.pi) ≤ 96000 := by linarith only [Real.pi_lt_four]
  rw [div_le_iff₀ (Real.rpow_pos_of_pos hp _), ← Real.rpow_add hp,
    show -D + (D + 2*A + 1) = 2*A + 1 by ring, Real.rpow_add hp,
    Real.rpow_one, mul_comm 2 A, Real.rpow_mul hp.le, Real.rpow_two]
  calc
    _ ≤ 12020 * (3 * (L^A)^2) + 96000 * (3 * L^A)^2 := by
      exact add_le_add (mul_le_mul_of_nonneg_left hw (by norm_num))
        (mul_le_mul hc (pow_le_pow_left₀ (by positivity) hv 2) (sq_nonneg _) (by norm_num))
    _ = (L^A)^2 * 900060 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hL]) (sq_nonneg _)


private lemma prime_cut_radius {K L H t ξ : ℝ} (hH : 2 ≤ H) (hL : 2 ≤ L)
    (hLH : L^K ≤ H) (ht : |t| ≤ H^2) (hξ : |ξ| ≤ L^K) :
    |t + ξ| ≤ H^3 ∧ (L^(K+3) ≤ |t| → L^(K+2) ≤ |t + ξ|) := by
  have hl : 1 ≤ L := by linarith
  have hp := zero_lt_one.trans_le hl
  constructor
  · have hh : H ≤ H^2 := by nlinarith only [hH]
    calc
      _ ≤ H^2 + H^2 := (abs_add_le t ξ).trans (add_le_add ht (hξ.trans (hLH.trans hh)))
      _ ≤ H^3 := by
        rw [← two_mul, pow_succ]
        exact (mul_le_mul_of_nonneg_right hH (sq_nonneg H)).trans_eq (mul_comm _ _)
  · intro hf
    have ha : |t| ≤ |t+ξ| + |ξ| := by simpa only [add_sub_cancel_right] using abs_sub (t+ξ) ξ
    have hb : |ξ| ≤ L^(K+2) := hξ.trans (Real.rpow_le_rpow_of_exponent_le hl (by linarith))
    have hc : 2 * L^(K+2) ≤ L^(K+3) := by
      rw [show K+3 = K+2+1 by ring, Real.rpow_add hp (K+2) 1, Real.rpow_one, mul_comm 2]
      exact mul_le_mul_of_nonneg_left hL (Real.rpow_pos_of_pos hp _).le
    linarith only [ha, hb, hc, hf]

theorem prime_integral_of_small {ε A0 D : ℝ} (sets : ℕ → ℕ → Finset ℕ)
    (hA : 1 ≤ A0) (hD : 1 ≤ D)
    (hs : ∀ᶠ H : ℕ in Filter.atTop, let L := Real.log (H : ℝ);
      ∀ (q j P : ℕ) [NeZero (q*H)], (q : ℝ) ≤ L^A0 →
        Real.exp (L^(ε/8)) ≤ 2 * (P : ℝ) → P ≤ H →
        ∀ (χ : DirichletCharacter ℂ (q*H)) (u : ℝ), |u| ≤ (H : ℝ)^3 →
          (χ ≠ 1 ∨ L^(D + 2*A0 + 1 + 2) ≤ |u|) →
          ‖GoldbachQuasiRh.q2l ((sets H j).filter
            (fun p => P ≤ p ∧ p < 2*P)) (fun _ => (1 : ℂ)) (q*H) χ u‖ ≤ L^(-(D + 2*A0 + 1))) :
    ∃ E : ℝ, 1 ≤ E ∧ ∀ᶠ H : ℕ in Filter.atTop, let L := Real.log (H : ℝ);
      ∀ (q j P : ℕ) [NeZero (q*H)], (q : ℝ) ≤ L^A0 →
        Real.exp (L^(ε/8)) ≤ 2 * (P : ℝ) → P ≤ H →
        ∀ (χ : DirichletCharacter ℂ (q*H)) (t ω : ℝ), |ω| ≤ 2 * L^A0 →
          |t| ≤ (H : ℝ)^2 → (χ ≠ 1 ∨ L^E ≤ |t|) →
          (∫ ξ : ℝ, ‖GoldbachMod8a.q46 (-ω) ξ‖ *
            ‖GoldbachQuasiRh.q2l ((sets H j).filter
              (fun p => P ≤ p ∧ p < 2*P)) (fun _ => (1 : ℂ)) (q*H) χ (t+ξ)‖^2) ≤ L^(-D) := by
  let K := D + 2*A0 + 1
  refine ⟨K+3, by unfold K; linarith, ?_⟩
  have hl : Tendsto (fun H : ℕ => Real.log (H : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLH := hl.eventually (eventually_C_log_pow_le_exp_rpow 1 K 1 zero_lt_one)
  filter_upwards [hs, hl.eventually_ge_atTop 1000000, hLH, eventually_ge_atTop 2]
    with H hsmall hL hpow hH L q j P _ hq hP hPH χ t ω hω ht ht'
  have hH' : 2 ≤ (H : ℝ) := by exact_mod_cast hH
  have hL' : 2 ≤ L := by change 1000000 ≤ L at hL; linarith
  have hp : 0 < L := by linarith
  have hpow' : L^K ≤ H := by
    change 1 * L^K ≤ Real.exp (L^(1 : ℝ)) at hpow
    rw [one_mul, Real.rpow_one, show Real.exp L = (H : ℝ) from
      Real.exp_log (by linarith)] at hpow
    exact hpow
  have hP' : 1 ≤ P := by
    by_contra! ho
    have he := (Real.exp_pos _).trans_le hP
    rw [show P = 0 by omega, Nat.cast_zero, mul_zero] at he
    exact lt_irrefl _ he
  refine le_trans (prime_cut_integral (ω := ω) (Real.rpow_pos_of_pos hp K)
    (fun ξ => q2l ((sets H j).filter (fun p => P ≤ p ∧ p < 2*P)) (fun _ => (1 : ℂ))
      (q*H) χ (t+ξ)) ?_ ?_) (prime_cut_cost hA hL hω)
  · intro ξ
    exact q85 hP' (fun p hm => (Finset.mem_filter.mp hm).2)
      (fun _ _ => by simp) χ (t+ξ)
  · intro ξ hξ
    obtain ⟨hu, hv⟩ := prime_cut_radius hH' hL' hpow' ht hξ
    rw [← Real.rpow_neg hp.le]
    exact hsmall q j P hq hP hPH χ (t+ξ) hu (ht'.imp_right hv)

end CU.MA
