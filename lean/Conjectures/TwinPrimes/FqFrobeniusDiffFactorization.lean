import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Ring

theorem Conjectures.TwinPrimes.FqFrobeniusDiffFactorization : (∀ (p : ℕ) [Fact p.Prime],
    (∏ c : ZMod p, (Polynomial.X - Polynomial.C c : Polynomial (ZMod p))) = Polynomial.X ^ p - Polynomial.X ∧
    (∀ c₁ c₂ : ZMod p, c₁ ≠ c₂ → IsCoprime (Polynomial.X - Polynomial.C c₁) (Polynomial.X - Polynomial.C c₂)) ∧
    (∀ P : Polynomial (ZMod p), P ^ p - P = ∏ c : ZMod p, (P - Polynomial.C c))) := by
  intro p hp
  have hp2 : 2 ≤ p := hp.out.two_le
  have hcop : ∀ c₁ c₂ : ZMod p, c₁ ≠ c₂ →
      IsCoprime (Polynomial.X - Polynomial.C c₁) (Polynomial.X - Polynomial.C c₂) := by
    intro c₁ c₂ hne
    refine ⟨Polynomial.C (c₂ - c₁)⁻¹, -Polynomial.C (c₂ - c₁)⁻¹, ?_⟩
    have hsub : c₂ - c₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    calc
      Polynomial.C (c₂ - c₁)⁻¹ * (Polynomial.X - Polynomial.C c₁) +
          -Polynomial.C (c₂ - c₁)⁻¹ * (Polynomial.X - Polynomial.C c₂)
        = Polynomial.C ((c₂ - c₁)⁻¹ * (c₂ - c₁)) := by
            rw [map_mul, map_sub]
            ring
      _ = 1 := by
            rw [inv_mul_cancel₀ hsub, map_one]
  have hprod :
      (∏ c : ZMod p, (Polynomial.X - Polynomial.C c : Polynomial (ZMod p))) =
        Polynomial.X ^ p - Polynomial.X := by
    let P : Polynomial (ZMod p) := ∏ c : ZMod p, (Polynomial.X - Polynomial.C c)
    let Q : Polynomial (ZMod p) := Polynomial.X ^ p - Polynomial.X
    have hP_monic : P.Monic :=
      Polynomial.monic_prod_of_monic Finset.univ _ (fun c _ => Polynomial.monic_X_sub_C c)
    have hdegXlt : (Polynomial.X : Polynomial (ZMod p)).degree < (Polynomial.X ^ p : Polynomial (ZMod p)).degree := by
      rw [Polynomial.degree_X, Polynomial.degree_X_pow]
      exact_mod_cast (by omega : 1 < p)
    have hQ_monic : Q.Monic := (Polynomial.monic_X_pow p).sub_of_left hdegXlt
    have hP_deg : P.natDegree = p := by
      change (∏ c ∈ (Finset.univ : Finset (ZMod p)), (Polynomial.X - Polynomial.C c)).natDegree = p
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun c _ => Polynomial.monic_X_sub_C c)]
      simp [ZMod.card]
    have hQ_deg : Q.natDegree = p := by
      have h1 : (Polynomial.X : Polynomial (ZMod p)).natDegree < (Polynomial.X ^ p : Polynomial (ZMod p)).natDegree := by
        rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]
        omega
      rw [show Q = Polynomial.X ^ p - Polynomial.X from rfl, Polynomial.natDegree_sub_eq_left_of_natDegree_lt h1,
        Polynomial.natDegree_X_pow]
    have hdvd : P ∣ Q := by
      apply Finset.prod_dvd_of_coprime
      · intro c₁ _ c₂ _ hne
        exact hcop c₁ c₂ hne
      · intro c _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
        simp [Q, ZMod.pow_card]
    rcases hdvd with ⟨R, hQR⟩
    have hR_ne : R ≠ 0 := by
      intro hR0
      rw [hR0, mul_zero] at hQR
      exact hQ_monic.ne_zero hQR
    have hR_deg : R.natDegree = 0 := by
      have hdeg := congrArg Polynomial.natDegree hQR
      rw [hQ_deg, Polynomial.natDegree_mul hP_monic.ne_zero hR_ne, hP_deg] at hdeg
      omega
    have hR_lc : R.leadingCoeff = 1 := by
      have hlc := congrArg Polynomial.leadingCoeff hQR
      rw [hQ_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hP_monic.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hR_eq : R = 1 := by
      have h0 : R.coeff 0 = 1 := by
        rw [← hR_deg]
        exact hR_lc
      rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg, h0, map_one]
    rw [hR_eq, mul_one] at hQR
    exact hQR.symm
  refine ⟨hprod, hcop, ?_⟩
  intro P
  let φ : Polynomial (ZMod p) →+* Polynomial (ZMod p) := Polynomial.eval₂RingHom Polynomial.C P
  have h := congrArg φ hprod.symm
  simp only [φ, map_sub, map_pow, map_prod, Polynomial.coe_eval₂RingHom,
    Polynomial.eval₂_X, Polynomial.eval₂_C] at h
  exact h
