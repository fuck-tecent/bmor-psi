import Mathlib

set_option maxHeartbeats 2400000 in

theorem Conjectures.Goldbach.FixedEvenDelaySieveGridOutwardRounding : (by
  classical
  exact ∀ (H N : ℕ) (Z : ℝ) (E : ℤ) (Y : Bool → ℝ → ℝ) (L U : Bool → ℕ → ℤ),
    0 < H → 0 < Z → Z/(2*(H : ℝ)^2) ≤ (E : ℝ) →
    let t := fun i : ℕ => (i : ℝ)/(H : ℝ)
    let n₀ := fun b : Bool => if b then 3*H else 2*H
    let good := fun b i => (L b i : ℝ) ≤ Z*Y b (t i) ∧ Z*Y b (t i) ≤ (U b i : ℝ)
    (∀ b i, i ≤ N → i ≤ n₀ b → good b i) →
    (∀ b i, i ≤ N → n₀ b < i →
      let I := Set.Icc (t (i-1)) (t i)
      let J := Set.Icc (t (i-1)-1) (t i-1)
      (∀ s ∈ I, HasDerivWithinAt (fun x => x*Y b x) (Y (!b) (s-1)) I s) ∧
      DifferentiableOn ℝ (Y (!b)) J ∧
      DifferentiableOn ℝ (derivWithin (Y (!b)) J) J ∧
      (∀ s ∈ J, |iteratedDerivWithin 2 (Y (!b)) J s| ≤ 3) ∧
      2*(i : ℤ)*L b i ≤ 2*((i : ℤ)-1)*L b (i-1) + L (!b) (i-H-1) + L (!b) (i-H) - E ∧
      2*((i : ℤ)-1)*U b (i-1) + U (!b) (i-H-1) + U (!b) (i-H) + E ≤ 2*(i : ℤ)*U b i) →
    ∀ b i, i ≤ N → good b i) := by
  intro H N Z E Y L U hH hZ hE t n₀ good hinit hstep b i
  have hp : 0 < (H : ℝ) := by exact_mod_cast hH
  induction i using Nat.strong_induction_on generalizing b with
  | ind i ih =>
    intro hi
    by_cases hbase : i ≤ n₀ b
    · exact hinit b i hi hbase
    have hbig : H < i := by
      dsimp [n₀] at hbase
      split at hbase <;> omega
    have hi1 : 1 ≤ i := by omega
    have hic : 1 ≤ (i : ℝ) := by exact_mod_cast hi1
    have ht : t i - t (i-1) = 1/(H : ℝ) := by
      dsimp [t]
      rw [Nat.cast_sub hi1, Nat.cast_one]
      ring
    have hlt : t (i-1) < t i := sub_pos.mp (ht.trans_gt (one_div_pos.mpr hp))
    have ha : t (i-1) - 1 = t (i-H-1) := by
      dsimp [t]
      rw [Nat.cast_sub hi1, Nat.cast_sub (show 1 ≤ i-H by omega),
        Nat.cast_sub hbig.le, Nat.cast_one]
      field_simp
      ring
    have hb : t i - 1 = t (i-H) := by
      dsimp [t]
      rw [Nat.cast_sub hbig.le]
      field_simp
    obtain ⟨hd, hf, hg, hbound, hlo, hup⟩ := hstep b i hi (lt_of_not_ge hbase)
    have heq : (∫ x in t (i-1)-1..t i-1, Y (!b) x) =
        t i * Y b (t i) - t (i-1) * Y b (t (i-1)) := by
      rw [← intervalIntegral.integral_comp_sub_right]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
        (f := fun x => x * Y b x) hlt.le
        (fun s hs => (hd s hs).continuousWithinAt) ?_ ?_
      · exact fun s hs => (hd s (Set.Ioo_subset_Icc_self hs)).hasDerivAt
          (Icc_mem_nhds hs.1 hs.2)
      · apply ContinuousOn.intervalIntegrable_of_Icc hlt.le
        exact hf.continuousOn.comp (continuousOn_id.sub continuousOn_const)
          (fun s hs => ⟨sub_le_sub_right hs.1 _, sub_le_sub_right hs.2 _⟩)
    have htrap : |trapezoidal_error (Y (!b)) 1 (t (i-1)-1) (t i-1)| ≤
        |t i-1-(t (i-1)-1)|^3 * 3 / (12 * (1:ℝ)^2) := by
      apply trapezoidal_error_le (N := 1) _ _ _ (by decide)
      all_goals rw [Set.uIcc_of_le (sub_le_sub_right hlt.le 1)]
      · exact hf
      · exact hg
      · intro x
        by_cases hx : x ∈ Set.Icc (t (i-1)-1) (t i-1)
        · exact hbound x hx
        · rw [iteratedDerivWithin_succ, derivWithin_zero_of_notMem_closure
            (by rwa [closure_Icc]), abs_zero]
          norm_num
    rw [trapezoidal_error, trapezoidal_integral_one, heq, sub_sub_sub_cancel_right,
      ht, abs_of_pos (one_div_pos.mpr hp), ha, hb] at htrap
    have herr : |Z * Y (!b) (t (i-H-1)) + Z * Y (!b) (t (i-H)) -
        (2*(i:ℝ)*(Z * Y b (t i)) - 2*((i:ℝ)-1)*(Z * Y b (t (i-1))))| ≤ (E:ℝ) := by
      have hm := mul_le_mul_of_nonneg_left htrap (show 0 ≤ 2*(H:ℝ)*Z by positivity)
      rw [← abs_of_pos (show 0 < 2*(H:ℝ)*Z by positivity)] at hm
      rw [← abs_mul, abs_of_pos (show 0 < 2*(H:ℝ)*Z by positivity)] at hm
      refine le_trans (le_of_eq ?_) (hm.trans (le_trans (le_of_eq ?_) hE))
      · congr 1
        dsimp [t]
        rw [Nat.cast_sub hi1, Nat.cast_one]
        field_simp
      · field_simp
        <;> ring
    obtain ⟨hneg, hpos⟩ := abs_le.mp herr
    obtain ⟨p₁,p₂⟩ := ih (i-1) (by omega) b (by omega)
    obtain ⟨q₁,q₂⟩ := ih (i-H-1) (by omega) (!b) (by omega)
    obtain ⟨r₁,r₂⟩ := ih (i-H) (by omega) (!b) (by omega)
    have hmul : 0 < 2*(i:ℝ) := by linarith
    have hprev : 0 ≤ 2*((i:ℝ)-1) := by linarith
    have hl := Int.cast_le (R := ℝ) |>.mpr hlo
    have hu := Int.cast_le (R := ℝ) |>.mpr hup
    push_cast at hl hu
    constructor
    · apply le_of_mul_le_mul_left _ hmul
      linarith only [hl, q₁, r₁, hpos, mul_le_mul_of_nonneg_left p₁ hprev]
    · apply le_of_mul_le_mul_left _ hmul
      linarith only [hu, q₂, r₂, hneg, mul_le_mul_of_nonneg_left p₂ hprev]

