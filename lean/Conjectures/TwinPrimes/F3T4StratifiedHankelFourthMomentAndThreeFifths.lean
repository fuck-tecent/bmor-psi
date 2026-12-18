import Mathlib

theorem Conjectures.TwinPrimes.F3T4StratifiedHankelFourthMomentAndThreeFifths : ((∀ (Omega : Type) (c : ℕ) (Shell : Fin (c + 1) → Finset Omega)
   (Phi w1 w2 : Omega → ℂ) (B m : Fin (c + 1) → ℝ) (Q E1 E2 : ℝ),
  (∀ k : Fin (c + 1), 0 ≤ B k) →
  (∀ k : Fin (c + 1), 0 ≤ m k) →
  0 ≤ Q →
  (∀ k : Fin (c + 1), ∀ omega ∈ Shell k, ‖Phi omega‖ ≤ B k) →
  (∀ k : Fin (c + 1), (Shell k).sum (fun omega => ‖w1 omega‖ ^ 2) ≤ m k * Q * E1) →
  (∀ k : Fin (c + 1), (Shell k).sum (fun omega => ‖w2 omega‖ ^ 2) ≤ m k * Q * E2) →
  ‖(Finset.univ : Finset (Fin (c + 1))).sum
      (fun k => (Shell k).sum (fun omega => Phi omega * w1 omega * w2 omega))‖ ≤
    Q * ((Finset.univ : Finset (Fin (c + 1))).sum (fun k => m k * B k)) *
      Real.sqrt E1 * Real.sqrt E2) ∧
(∀ (Q : ℕ) (X : Matrix (Fin Q) (Fin Q) ℝ) (M : ℝ),
  0 ≤ M →
  (∀ u v : Fin Q → ℝ,
    |(Finset.univ : Finset (Fin Q)).sum (fun i =>
      (Finset.univ : Finset (Fin Q)).sum (fun j => u i * X i j * v j))| ≤
      M * Real.sqrt ((Finset.univ : Finset (Fin Q)).sum (fun i => u i ^ 2)) *
        Real.sqrt ((Finset.univ : Finset (Fin Q)).sum (fun j => v j ^ 2))) →
  (∀ i j : Fin Q, |X i j| ≤ 1) →
  (Finset.univ : Finset (Fin Q)).sum (fun i1 =>
    (Finset.univ : Finset (Fin Q)).sum (fun i2 =>
      ((Finset.univ : Finset (Fin Q)).sum (fun j => X i1 j * X i2 j)) ^ 2)) ≤
    ((Q : ℝ) ^ 2) * (M ^ 2)) ∧
(∀ (h K r : ℝ),
  0 < h →
  min (-K / 3 + r / 6) (-r / 6) ≤ -K / 6 ∧
  (r = K → -K / 3 + r / 6 = -K / 6 ∧ -K / 2 + r / 3 = -K / 6 ∧ -r / 6 = -K / 6) ∧
  (-h / 6 + (5 / 6) * (2 * K - h) < 0 ↔ K < (3 / 5) * h) ∧
  ((15 : ℝ) / 29 < 3 / 5) ∧
  (((3 : ℝ) / 5 - 1 / 2) = (29 / 5) * ((15 : ℝ) / 29 - 1 / 2)) ∧
  (K = (6 / 11) * h →
    2 * (-K / 6) = -(2 / 11) * h ∧ 2 * (-h / 6 + (5 / 6) * (2 * K - h)) = -(2 / 11) * h))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro Omega c Shell Phi w1 w2 B m Q E1 E2 hB hm hQ hPhi hw1 hw2
    have hsum_eq :
        Q * ((Finset.univ : Finset (Fin (c + 1))).sum (fun k => m k * B k)) *
            Real.sqrt E1 * Real.sqrt E2 =
          (Finset.univ : Finset (Fin (c + 1))).sum
            (fun k => Q * (m k * B k) * Real.sqrt E1 * Real.sqrt E2) := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
    rw [hsum_eq]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    have h1 : ‖(Shell k).sum (fun omega => Phi omega * w1 omega * w2 omega)‖ ≤
        (Shell k).sum (fun omega => ‖Phi omega * w1 omega * w2 omega‖) :=
      norm_sum_le _ _
    have h2 : (Shell k).sum (fun omega => ‖Phi omega * w1 omega * w2 omega‖) ≤
        B k * (Shell k).sum (fun omega => ‖w1 omega‖ * ‖w2 omega‖) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun omega homega => ?_
      rw [norm_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hPhi k omega homega) (by positivity)
    have hcs :
        ((Shell k).sum (fun omega => ‖w1 omega‖ * ‖w2 omega‖)) ^ 2 ≤
          ((Shell k).sum (fun omega => ‖w1 omega‖ ^ 2)) *
            ((Shell k).sum (fun omega => ‖w2 omega‖ ^ 2)) :=
      Finset.sum_mul_sq_le_sq_mul_sq (Shell k) (fun omega => ‖w1 omega‖) (fun omega => ‖w2 omega‖)
    have hA_nonneg : 0 ≤ (Shell k).sum (fun omega => ‖w1 omega‖ * ‖w2 omega‖) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have h3 : (Shell k).sum (fun omega => ‖w1 omega‖ * ‖w2 omega‖) ≤
        m k * Q * Real.sqrt E1 * Real.sqrt E2 := by
      have hmQ : 0 ≤ m k * Q := mul_nonneg (hm k) hQ
      rcases eq_or_lt_of_le hmQ with hmQ0 | hmQpos
      · have h0 : m k * Q = 0 := hmQ0.symm
        have hw1_le : (Shell k).sum (fun omega => ‖w1 omega‖ ^ 2) ≤ 0 := by
          simpa [h0] using hw1 k
        have hw1_nonneg : 0 ≤ (Shell k).sum (fun omega => ‖w1 omega‖ ^ 2) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hw1_zero : (Shell k).sum (fun omega => ‖w1 omega‖ ^ 2) = 0 :=
          le_antisymm hw1_le hw1_nonneg
        have hA_sq_le : ((Shell k).sum (fun omega => ‖w1 omega‖ * ‖w2 omega‖)) ^ 2 ≤ 0 := by
          simpa [hw1_zero] using hcs
        have hA_zero : (Shell k).sum (fun omega => ‖w1 omega‖ * ‖w2 omega‖) = 0 := by
          nlinarith [sq_nonneg ((Shell k).sum (fun omega => ‖w1 omega‖ * ‖w2 omega‖))]
        simp [h0, hA_zero]
      · have hw1_nonneg : 0 ≤ (Shell k).sum (fun omega => ‖w1 omega‖ ^ 2) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hw2_nonneg : 0 ≤ (Shell k).sum (fun omega => ‖w2 omega‖ ^ 2) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hE1 : 0 ≤ E1 := nonneg_of_mul_nonneg_right (hw1_nonneg.trans (hw1 k)) hmQpos
        have hE2 : 0 ≤ E2 := nonneg_of_mul_nonneg_right (hw2_nonneg.trans (hw2 k)) hmQpos
        have hprod_le :
            ((Shell k).sum (fun omega => ‖w1 omega‖ * ‖w2 omega‖)) ^ 2 ≤
              (m k * Q * E1) * (m k * Q * E2) :=
          hcs.trans (mul_le_mul (hw1 k) (hw2 k) hw2_nonneg (mul_nonneg hmQ hE1))
        have hR_nonneg : 0 ≤ m k * Q * Real.sqrt E1 * Real.sqrt E2 := by positivity
        have hR_sq :
            (m k * Q * Real.sqrt E1 * Real.sqrt E2) ^ 2 = (m k * Q * E1) * (m k * Q * E2) := by
          have h1sq : Real.sqrt E1 ^ 2 = E1 := Real.sq_sqrt hE1
          have h2sq : Real.sqrt E2 ^ 2 = E2 := Real.sq_sqrt hE2
          calc
            (m k * Q * Real.sqrt E1 * Real.sqrt E2) ^ 2
              = (m k * Q) ^ 2 * (Real.sqrt E1 ^ 2) * (Real.sqrt E2 ^ 2) := by ring
            _ = (m k * Q) ^ 2 * E1 * E2 := by rw [h1sq, h2sq]
            _ = (m k * Q * E1) * (m k * Q * E2) := by ring
        nlinarith
    have h4 : B k * (Shell k).sum (fun omega => ‖w1 omega‖ * ‖w2 omega‖) ≤
        Q * (m k * B k) * Real.sqrt E1 * Real.sqrt E2 := by
      have hmul := mul_le_mul_of_nonneg_left h3 (hB k)
      linarith
    exact (h1.trans h2).trans h4
  · intro Q X M hM hop hX
    have hrow : ∀ i1 : Fin Q,
        (Finset.univ : Finset (Fin Q)).sum (fun i2 =>
          ((Finset.univ : Finset (Fin Q)).sum (fun j => X i1 j * X i2 j)) ^ 2) ≤
          (Q : ℝ) * M ^ 2 := by
      intro i1
      let u : Fin Q → ℝ := fun i2 => (Finset.univ : Finset (Fin Q)).sum (fun j => X i1 j * X i2 j)
      let v : Fin Q → ℝ := fun j => X i1 j
      let S : ℝ := (Finset.univ : Finset (Fin Q)).sum (fun i2 => u i2 ^ 2)
      have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hS_eq : S = (Finset.univ : Finset (Fin Q)).sum (fun i2 =>
          (Finset.univ : Finset (Fin Q)).sum (fun j => u i2 * X i2 j * v j)) := by
        dsimp [S]
        refine Finset.sum_congr rfl fun i2 _ => ?_
        rw [sq]
        conv_lhs => rhs; dsimp [u]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp [v]
        ring
      have hbound1 :
          S ≤ M * Real.sqrt S *
            Real.sqrt ((Finset.univ : Finset (Fin Q)).sum (fun j => v j ^ 2)) := by
        have h := hop u v
        rw [← hS_eq, abs_of_nonneg hS_nonneg] at h
        exact h
      have hv_sum : (Finset.univ : Finset (Fin Q)).sum (fun j => v j ^ 2) ≤ (Q : ℝ) := by
        have h1 : (Finset.univ : Finset (Fin Q)).sum (fun j => v j ^ 2) ≤
            (Finset.univ : Finset (Fin Q)).sum (fun _ : Fin Q => (1 : ℝ)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj : |X i1 j| ≤ 1 := hX i1 j
          dsimp [v]
          nlinarith [abs_le.mp hj]
        simpa using h1
      have hv_sqrt :
          Real.sqrt ((Finset.univ : Finset (Fin Q)).sum (fun j => v j ^ 2)) ≤ Real.sqrt (Q : ℝ) :=
        Real.sqrt_le_sqrt hv_sum
      have hbound2 : S ≤ M * Real.sqrt S * Real.sqrt (Q : ℝ) :=
        hbound1.trans (mul_le_mul_of_nonneg_left hv_sqrt (by positivity))
      change S ≤ (Q : ℝ) * M ^ 2
      rcases eq_or_lt_of_le hS_nonneg with hS0 | hSpos
      · rw [← hS0]
        positivity
      · have hsqrtS_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hSpos
        have hsqrtS_le : Real.sqrt S ≤ M * Real.sqrt (Q : ℝ) := by
          have hmul : Real.sqrt S * Real.sqrt S ≤ (M * Real.sqrt (Q : ℝ)) * Real.sqrt S := by
            rw [Real.mul_self_sqrt hS_nonneg]
            linarith
          exact le_of_mul_le_mul_right hmul hsqrtS_pos
        have hQ_nonneg : 0 ≤ (Q : ℝ) := Nat.cast_nonneg Q
        have hsq : Real.sqrt S ^ 2 ≤ (M * Real.sqrt (Q : ℝ)) ^ 2 := by
          nlinarith [Real.sqrt_nonneg S, Real.sqrt_nonneg (Q : ℝ)]
        have hRHS_sq : (M * Real.sqrt (Q : ℝ)) ^ 2 = (Q : ℝ) * M ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hQ_nonneg]
          ring
        rw [Real.sq_sqrt hS_nonneg, hRHS_sq] at hsq
        exact hsq
    calc
      (Finset.univ : Finset (Fin Q)).sum (fun i1 =>
          (Finset.univ : Finset (Fin Q)).sum (fun i2 =>
            ((Finset.univ : Finset (Fin Q)).sum (fun j => X i1 j * X i2 j)) ^ 2))
        ≤ (Finset.univ : Finset (Fin Q)).sum (fun _ : Fin Q => (Q : ℝ) * M ^ 2) :=
          Finset.sum_le_sum fun i1 _ => hrow i1
      _ = ((Q : ℝ) ^ 2) * (M ^ 2) := by
          simp [Finset.sum_const]
          ring
  · intro h K r hh
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rcases le_total r K with hle | hle
      · exact (min_le_left _ _).trans (by linarith)
      · exact (min_le_right _ _).trans (by linarith)
    · intro hr
      exact ⟨by linarith, by linarith, by linarith⟩
    · constructor <;> intro hlt <;> linarith
    · norm_num
    · norm_num
    · intro hK
      exact ⟨by linarith, by linarith⟩
