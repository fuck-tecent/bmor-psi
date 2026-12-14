import Mathlib

theorem Conjectures.Tfc.Q4HighGraphThreeCoordinates : (by
  classical
  exact
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (T : (Fin 3 → ℝ) → H → H) (R : (Fin 3 → ℝ) → H → Fin 3 → ℝ)
      (J : H →L[ℝ] H),
      (∀ (z : Fin 3 → ℝ) h k, ∃ A : H →L[ℝ] H,
        T z h - T z k = A (h-k) ∧ IsSelfAdjoint A ∧
        ∀ v, 0 ≤ inner ℝ v (A v) ∧ inner ℝ v (A v) ≤ 6*‖J v‖^2 ∧
          (3/20)*‖J v‖^2 ≤ ‖v‖^2-inner ℝ v (A v)) →
      ∃ restore : (Fin 3 → ℝ) → H,
        (∀ z h, (T z h = h ↔ h = restore z)) ∧
        (∀ z h, ‖h-restore z‖ ≤ 41 * ‖h-T z h‖) ∧
        (∀ z h, (T z h = h ∧ R z h = 0) ↔ h=restore z ∧ R z (restore z)=0)) := by
  classical
  intro H _ _ _ T R J hsec
  have hc (z : Fin 3 → ℝ) : ContractingWith (⟨40/41, by norm_num⟩ : NNReal) (T z) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · exact_mod_cast (show (40/41:ℝ) < 1 by norm_num)
    obtain ⟨A, hA, ha, hv⟩ := hsec z x y
    have hb : ‖A‖ ≤ 40/41 := by
      rw [A.norm_eq_iSup_rayleighQuotient (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ha)]
      apply ciSup_le
      intro v
      obtain ⟨h0,h1,h2⟩ := hv v
      rw [ContinuousLinearMap.rayleighQuotient, abs_div, abs_sq,
        ContinuousLinearMap.reApplyInnerSelf_apply]
      change |inner ℝ (A v) v| / ‖v‖^2 ≤ 40/41
      rw [real_inner_comm, abs_of_nonneg h0]
      by_cases hz : v = 0
      · norm_num [hz]
      rw [div_le_iff₀ (by positivity : 0 < ‖v‖^2)]
      linarith only [h1,h2]
    rw [dist_eq_norm, dist_eq_norm,hA]
    exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _))
  let restore (z) := ContractingWith.fixedPoint (T z) (hc z)
  have hfix (z) : T z (restore z) = restore z := (hc z).fixedPoint_isFixedPt
  have unique (z h) : T z h = h ↔ h = restore z :=
    ⟨fun hy => (hc z).fixedPoint_unique hy, fun he => he.symm ▸ hfix z⟩
  refine ⟨restore,unique,?_,?_⟩
  · intro z h
    have hu := (hc z).dist_fixedPoint_le h
    change dist h (restore z) ≤ dist h (T z h) / (1 - (40/41:ℝ)) at hu
    rw [dist_eq_norm, dist_eq_norm] at hu
    refine hu.trans_eq ?_
    ring
  · intro z h
    rw [unique]
    exact and_congr_right fun he => by rw [he]
