import Mathlib

namespace LinnikArc

noncomputable def char (m : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (x : ℂ))

theorem char_add (m n : ℤ) (x : ℝ) : char (m+n) x = char m x * char n x := by
  unfold char
  rw [← Complex.exp_add, Int.cast_add]
  congr 1
  ring

@[simp] theorem char_zero (x : ℝ) : char 0 x = 1 := by simp [char]

theorem char_continuous (m : ℤ) : Continuous (char m) := by unfold char; fun_prop

theorem char_sum {ι : Type*} (s : Finset ι) (n : ι → ℤ) (x : ℝ) :
    char (∑ i ∈ s, n i) x = ∏ i ∈ s, char (n i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, char_add, ih]

end LinnikArc

namespace LinnikArc
theorem char_integral_zero (m : ℤ) (hm : m ≠ 0) :
    (∫ x in Set.Icc (0 : ℝ) 1, char m x) = 0 := by
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)
  have hc : c ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
      (Int.cast_ne_zero.mpr hm)
  have he : Complex.exp c = 1 := by
    simpa only [c, mul_comm (m : ℂ)] using Complex.exp_int_mul_two_pi_mul_I m
  change (∫ x in Set.Icc (0 : ℝ) 1, Complex.exp (c * (x : ℂ))) = 0
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (show (0 : ℝ) ≤ 1 by norm_num), integral_exp_mul_complex hc]
  simp [he]

end LinnikArc


open MeasureTheory Set

namespace LinnikArc

theorem split_norm_of_zero {F : ℝ → ℂ} (hF : Continuous F) {B : Set ℝ}
    (hB : MeasurableSet B) (hBI : B ⊆ Icc (0 : ℝ) 1)
    (hzero : (∫ x in Icc (0 : ℝ) 1, F x) = 0) :
    ‖∫ x in B, F x‖ = ‖∫ x in Icc (0 : ℝ) 1 \ B, F x‖ := by
  rw [setIntegral_sdiff hB hF.continuousOn.integrableOn_Icc hBI, hzero, zero_sub, norm_neg]

end LinnikArc

namespace LinnikArc

open MeasureTheory

theorem total_integral_zero (X L K M : ℕ) (w : ℕ → ℝ)
    (hw : ∀ n : ℕ, w n ≠ 0 → n.Prime)
    (hno : ¬ ∃ (p q : ℕ) (v : Fin K → ℕ),
      p.Prime ∧ p ≤ X ∧ q.Prime ∧ q ≤ X ∧ (∀ j, 1 ≤ v j ∧ v j ≤ L) ∧
      p + q + (∑ j, 2 ^ v j) = M)
    (hortho : ∀ m : ℤ, m ≠ 0 → (∫ x in Set.Icc (0:ℝ) 1, char m x) = 0) :
    (∫ x in Set.Icc (0:ℝ) 1,
      (∑ n ∈ Finset.Icc 1 X, (w n : ℂ) * char (n : ℤ) x)^2 *
      (∑ v ∈ Finset.Icc 1 L, char ((2^v : ℕ) : ℤ) x)^K * char (-(M : ℤ)) x) = 0 := by
  classical
  let P := Finset.Icc 1 X
  let V := Fintype.piFinset fun _ : Fin K => Finset.Icc 1 L
  let freq (p q : ℕ) (v : Fin K → ℕ) : ℤ := (p:ℤ) + (q:ℤ) + ∑ j, ((2^v j : ℕ) : ℤ) + (-(M:ℤ))
  let summand (p q : ℕ) (v : Fin K → ℕ) (x : ℝ) : ℂ := ((w p : ℂ) * (w q : ℂ)) * char (freq p q v) x
  have hcont (p q : ℕ) (v : Fin K → ℕ) : Continuous (summand p q v) :=
    continuous_const.mul (char_continuous _)
  have hexpand (x : ℝ) :
      (∑ n ∈ P, (w n : ℂ) * char (n : ℤ) x)^2 *
      (∑ v ∈ Finset.Icc 1 L, char ((2^v : ℕ) : ℤ) x)^K * char (-(M : ℤ)) x =
      ∑ v ∈ V, ∑ q ∈ P, ∑ p ∈ P, summand p q v x := by
    rw [pow_two, Finset.sum_pow']
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    apply Finset.sum_congr rfl
    intro q _
    apply Finset.sum_congr rfl
    intro p _
    dsimp only [summand, freq]
    rw [char_add, char_add, char_add, char_sum]
    ring
  have hvzero (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P) (v : Fin K → ℕ) (hv : v ∈ V) :
      (∫ x in Set.Icc (0:ℝ) 1, summand p q v x) = 0 := by
    dsimp only [summand]
    rw [integral_const_mul]
    by_cases hp0 : w p = 0
    · simp [hp0]
    by_cases hq0 : w q = 0
    · simp [hq0]
    rw [hortho _ (by
      intro heq
      apply hno
      refine ⟨p, q, v, hw p hp0, (Finset.mem_Icc.mp hp).2, hw q hq0,
        (Finset.mem_Icc.mp hq).2, fun j => Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hv j), ?_⟩
      have heq' : ((p + q + ∑ j, 2^v j : ℕ) : ℤ) = (M:ℤ) := by
        push_cast
        dsimp only [freq] at heq
        push_cast at heq
        omega
      exact_mod_cast heq'), mul_zero]
  change (∫ x in Set.Icc (0:ℝ) 1, (∑ n ∈ P, (w n : ℂ) * char (n : ℤ) x)^2 *
    (∑ v ∈ Finset.Icc 1 L, char ((2^v : ℕ) : ℤ) x)^K * char (-(M : ℤ)) x) = 0
  simp_rw [hexpand]
  rw [integral_finsetSum V (fun v _ => (continuous_finsetSum _ (fun q _ =>
    continuous_finsetSum _ (fun p _ => hcont p q v))).integrableOn_Icc)]
  apply Finset.sum_eq_zero
  intro v hv
  rw [integral_finsetSum P (fun q _ => (continuous_finsetSum _ (fun p _ => hcont p q v)).integrableOn_Icc)]
  apply Finset.sum_eq_zero
  intro q hq
  rw [integral_finsetSum P (fun p _ => (hcont p q v).integrableOn_Icc)]
  exact Finset.sum_eq_zero (fun p hp => hvzero p hp q hq v hv)

end LinnikArc

set_option maxHeartbeats 2000000 in
theorem Conjectures.Goldbach.ExploreLinnik2kShortIntervalMajorMinorSplit : (letI := Classical.propDecidable;
∀ (X L K M : ℕ) (w : ℕ → ℝ) (m_arcs : Set ℝ),
  1 ≤ X → 1 ≤ L → 1 ≤ K →
  (∀ n : ℕ, w n ≠ 0 → Nat.Prime n) →
  MeasurableSet m_arcs → m_arcs ⊆ Set.Icc (0 : ℝ) 1 →
  (¬ ∃ (p₁ p₂ : ℕ) (v : Fin K → ℕ),
    Nat.Prime p₁ ∧ p₁ ≤ X ∧ Nat.Prime p₂ ∧ p₂ ≤ X ∧
    (∀ j : Fin K, 1 ≤ v j ∧ v j ≤ L) ∧
    p₁ + p₂ + (∑ j : Fin K, 2 ^ (v j)) = M) →
  let S_w : ℝ → ℂ := fun α =>
    ∑ n ∈ Finset.Icc 1 X,
      ((w n : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (α : ℂ));
  let G_L : ℝ → ℂ := fun α =>
    ∑ v ∈ Finset.Icc 1 L,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (((2 ^ v : ℕ) : ℝ) : ℂ) * (α : ℂ));
  let maj_arcs : Set ℝ := Set.Icc (0 : ℝ) 1 \ m_arcs;
  ‖MeasureTheory.integral
    (MeasureTheory.Measure.restrict MeasureTheory.volume m_arcs)
    (fun α : ℝ => ((S_w α) ^ 2) * ((G_L α) ^ K) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (M : ℂ) * (α : ℂ)))‖ =
  ‖MeasureTheory.integral
    (MeasureTheory.Measure.restrict MeasureTheory.volume maj_arcs)
    (fun α : ℝ => ((S_w α) ^ 2) * ((G_L α) ^ K) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (M : ℂ) * (α : ℂ)))‖) := by
  classical
  intro X L K M w B _ _ _ hw hB hBI hno
  dsimp only
  refine LinnikArc.split_norm_of_zero ?_ hB hBI ?_
  · fun_prop
  · have h := LinnikArc.total_integral_zero X L K M w hw hno LinnikArc.char_integral_zero
    simp only [LinnikArc.char, Int.cast_neg, Int.cast_natCast, Complex.ofReal_natCast,
      neg_mul, mul_neg] at h ⊢
    exact h
