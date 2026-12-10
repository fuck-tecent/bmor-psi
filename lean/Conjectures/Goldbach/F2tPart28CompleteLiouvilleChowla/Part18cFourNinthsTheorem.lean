import Conjectures.Goldbach.F2tPart28CompleteLiouvilleChowla.Part17fGlobalPhaseClosure

-- Copyright (c) 2026 CappuChira. MIT License.
-- Adapted from Char2Chowla.Part18cFourNinthsTheorem for the Goldbach proof bundle.

open Polynomial Finset

namespace Char2Chowla.Part18c

section CanonicalFactorization

open scoped Classical

private lemma chiHcan_modByMonic_and_abs (F₁ h₀ : (ZMod 2)[X]) :
    (∀ A B, Char2Chowla.Part17f.chiHcan F₁ h₀ A B =
      Char2Chowla.Part17f.chiHcan F₁ h₀
        (A %ₘ Char2Chowla.Part17a.sqfullPart F₁)
        (B %ₘ Char2Chowla.Part17a.sqfullPart F₁)) ∧
    (∀ A B, |Char2Chowla.Part17f.chiHcan F₁ h₀ A B| ≤ 1) := by
  set H := Char2Chowla.Part17a.sqfullPart F₁
  constructor
  · intro A B
    set G := A ^ 2 + Polynomial.X * B ^ 2
    set G' := (A %ₘ H) ^ 2 + Polynomial.X * (B %ₘ H) ^ 2
    have hA : H ^ 1 ∣ A - A %ₘ H := by
      rw [pow_one]; exact Char2Chowla.Part17c.dvd_sub_modByMonic_char2 A H
    have hB : H ^ 1 ∣ B - B %ₘ H := by
      rw [pow_one]; exact Char2Chowla.Part17c.dvd_sub_modByMonic_char2 B H
    have hGG' : H ^ 2 ∣ G - G' :=
      (Char2Chowla.Part2.double_frobenius_congruence_lift H A (A %ₘ H) B (B %ₘ H) 1 hA hB).1
    have hGG'' : H ^ 2 ∣ (G + h₀) - (G' + h₀) := by
      simpa [show (G + h₀) - (G' + h₀) = G - G' by ring] using hGG'
    have hc1 : IsCoprime G H ↔ IsCoprime G' H :=
      Char2Chowla.Part17f.isCoprime_of_dvd_sub
        (dvd_trans (dvd_pow_self H (by decide : 2 ≠ 0)) hGG')
    have hc2 : IsCoprime (G + h₀) H ↔ IsCoprime (G' + h₀) H :=
      Char2Chowla.Part17f.isCoprime_of_dvd_sub
        (dvd_trans (dvd_pow_self H (by decide : 2 ≠ 0)) hGG'')
    unfold Char2Chowla.Part17f.chiHcan; dsimp only
    by_cases h : IsCoprime G H ∧ IsCoprime (G + h₀) H
    · have h' : IsCoprime G' H ∧ IsCoprime (G' + h₀) H := ⟨hc1.mp h.1, hc2.mp h.2⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true h')]
      refine congrArg Char2Chowla.Part2.signZ2 ?_
      have hW1 : H ^ 2 ∣ Char2Chowla.Part17f.invHsq H G - Char2Chowla.Part17f.invHsq H G' := by
        refine Char2Chowla.Part17f.dvd_of_isCoprime_dvd_mul (h.1.pow_right (n := 2)) ?_
        have e : G * (Char2Chowla.Part17f.invHsq H G - Char2Chowla.Part17f.invHsq H G') =
            (G * Char2Chowla.Part17f.invHsq H G - 1) -
              (G' * Char2Chowla.Part17f.invHsq H G' - 1) -
              (G - G') * Char2Chowla.Part17f.invHsq H G' := by ring
        rw [e]
        exact dvd_sub (dvd_sub (Char2Chowla.Part17f.invHsq_spec h.1)
          (Char2Chowla.Part17f.invHsq_spec h'.1)) (dvd_mul_of_dvd_left hGG' _)
      have hW2 : H ^ 2 ∣
          Char2Chowla.Part17f.invHsq H (G + h₀) - Char2Chowla.Part17f.invHsq H (G' + h₀) := by
        refine Char2Chowla.Part17f.dvd_of_isCoprime_dvd_mul (h.2.pow_right (n := 2)) ?_
        have e : (G + h₀) * (Char2Chowla.Part17f.invHsq H (G + h₀) -
              Char2Chowla.Part17f.invHsq H (G' + h₀)) =
            ((G + h₀) * Char2Chowla.Part17f.invHsq H (G + h₀) - 1) -
              ((G' + h₀) * Char2Chowla.Part17f.invHsq H (G' + h₀) - 1) -
              ((G + h₀) - (G' + h₀)) * Char2Chowla.Part17f.invHsq H (G' + h₀) := by ring
        rw [e]
        exact dvd_sub (dvd_sub (Char2Chowla.Part17f.invHsq_spec h.2)
          (Char2Chowla.Part17f.invHsq_spec h'.2)) (dvd_mul_of_dvd_left hGG'' _)
      rw [Char2Chowla.Part17c.phiH_congr hGG' hW1, Char2Chowla.Part17c.phiH_congr hGG'' hW2]
    · have h' : ¬ (IsCoprime G' H ∧ IsCoprime (G' + h₀) H) := fun ⟨h1, h2⟩ =>
        h ⟨hc1.mpr h1, hc2.mpr h2⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h')]
  · intro A B; unfold Char2Chowla.Part17f.chiHcan; dsimp only
    split_ifs <;> simp [Char2Chowla.Part2.abs_signZ2]

private lemma box_factorization_coprime {m : ℕ} {h₀ F₁ : (ZMod 2)[X]}
    (hF₁ : F₁ ≠ 0) (hd1 : 1 ≤ F₁.natDegree) (hdm : F₁.natDegree < m)
    (hmh : m + h₀.natDegree ≤ 2 * F₁.natDegree)
    (F₀ : Char2Chowla.Part16.MonicDeg m)
    (hcop : IsCoprime F₀.1 F₁ ∧ IsCoprime (F₀.1 + h₀) F₁) :
    (Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2) *
      Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h₀ ^ 2) : ℤ) =
      Char2Chowla.Part17f.chiHcan F₁ h₀ (Char2Chowla.Part5.split0 F₀.1)
        (Char2Chowla.Part5.split1 F₀.1) *
        ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁),
          Char2Chowla.Part17c.chiP F₁ h₀ P (Char2Chowla.Part5.split0 F₀.1)
            (Char2Chowla.Part5.split1 F₀.1) := by
  set H := Char2Chowla.Part17a.sqfullPart F₁
  have hF₁split := Char2Chowla.Part17a.eq_sqfreePart_mul_sqfullPart hF₁
  have hHsq : H ^ 2 ∣ F₁ ^ 2 := ⟨(Char2Chowla.Part17a.sqfreePart F₁) ^ 2, by
    conv_lhs => rw [hF₁split]
    ring⟩
  have hG₀ : Char2Chowla.Part5.split0 F₀.1 ^ 2 +
      Polynomial.X * Char2Chowla.Part5.split1 F₀.1 ^ 2 = F₀.1 :=
    (Char2Chowla.Part5.frobenius_split_exists F₀.1).symm
  have hsplit := Char2Chowla.Part17f.split_add F₀.1 h₀
  obtain ⟨W, hW⟩ := Char2Chowla.Part17f.exists_zmod2_sq_inv F₁ F₀.1 hcop.1
  obtain ⟨Wh, hWh⟩ := Char2Chowla.Part17f.exists_zmod2_sq_inv F₁ (F₀.1 + h₀) hcop.2
  have hmu := Char2Chowla.Part17f.muZMod2_prod_eq_phiDF F₀ hF₁ hd1 hdm hmh hcop.1 hcop.2 W Wh hW hWh
  have hcopH : IsCoprime F₀.1 H ∧ IsCoprime (F₀.1 + h₀) H := by
    constructor
    · obtain ⟨u, v, huv⟩ := hcop.1
      refine ⟨u, v * Char2Chowla.Part17a.sqfreePart F₁, ?_⟩
      rw [hF₁split] at huv; linear_combination huv
    · obtain ⟨u, v, huv⟩ := hcop.2
      refine ⟨u, v * Char2Chowla.Part17a.sqfreePart F₁, ?_⟩
      rw [hF₁split] at huv; linear_combination huv
  have hchiH : Char2Chowla.Part17f.chiHcan F₁ h₀ (Char2Chowla.Part5.split0 F₀.1)
      (Char2Chowla.Part5.split1 F₀.1) =
      Char2Chowla.Part2.signZ2
        (Char2Chowla.Part17c.phiH F₁ F₀.1 W + Char2Chowla.Part17c.phiH F₁ (F₀.1 + h₀) Wh) := by
    unfold Char2Chowla.Part17f.chiHcan; dsimp only
    rw [hG₀, ite_eq_left_of_eq_true _ _ (eq_true hcopH)]
    have hW1 : H ^ 2 ∣ Char2Chowla.Part17f.invHsq H F₀.1 - W := by
      refine Char2Chowla.Part17f.dvd_of_isCoprime_dvd_mul (hcopH.1.pow_right (n := 2)) ?_
      have e : F₀.1 * (Char2Chowla.Part17f.invHsq H F₀.1 - W) =
          (F₀.1 * Char2Chowla.Part17f.invHsq H F₀.1 - 1) - (F₀.1 * W - 1) := by ring
      rw [e]; exact dvd_sub (Char2Chowla.Part17f.invHsq_spec hcopH.1) (dvd_trans hHsq hW)
    have hW2 : H ^ 2 ∣ Char2Chowla.Part17f.invHsq H (F₀.1 + h₀) - Wh := by
      refine Char2Chowla.Part17f.dvd_of_isCoprime_dvd_mul (hcopH.2.pow_right (n := 2)) ?_
      have e : (F₀.1 + h₀) * (Char2Chowla.Part17f.invHsq H (F₀.1 + h₀) - Wh) =
          ((F₀.1 + h₀) * Char2Chowla.Part17f.invHsq H (F₀.1 + h₀) - 1) -
            ((F₀.1 + h₀) * Wh - 1) := by ring
      rw [e]; exact dvd_sub (Char2Chowla.Part17f.invHsq_spec hcopH.2) (dvd_trans hHsq hWh)
    rw [Char2Chowla.Part17c.phiH_congr (Char2Chowla.Part17c.dvd_sub_self (H ^ 2) F₀.1) hW1,
      Char2Chowla.Part17c.phiH_congr (Char2Chowla.Part17c.dvd_sub_self (H ^ 2) (F₀.1 + h₀)) hW2]
  have hchiP : ∀ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁),
      Char2Chowla.Part17c.chiP F₁ h₀ P (Char2Chowla.Part5.split0 F₀.1)
        (Char2Chowla.Part5.split1 F₀.1) =
      Char2Chowla.Part2.signZ2
        (Char2Chowla.Part17c.phiP F₁ F₀.1 W P + Char2Chowla.Part17c.phiP F₁ (F₀.1 + h₀) Wh P) := by
    intro P hPmem
    have hPrime : Prime P := Char2Chowla.Part17a.prime_of_mem_irredSupp hPmem
    have hIrrP : Irreducible P := Char2Chowla.Part17a.irreducible_iff_prime_zmod2.mpr hPrime
    have hPmon : P.Monic := Char2Chowla.Part17a.monic_of_ne_zero hIrrP.ne_zero
    have hP1 : P ∣ F₁ := (Char2Chowla.Part17a.dvd_iff_mult_pos hPrime hF₁).mpr
      (Char2Chowla.Part17a.mult_pos_of_mem_irredSupp
        (Char2Chowla.Part17c.mem_irredSupp_sqfreePart.mp hPmem).1)
    have hnd1 : ¬ (P ∣ F₀.1) := by
      rintro ⟨s, hs⟩; obtain ⟨u, v, huv⟩ := hcop.1; obtain ⟨t, ht⟩ := hP1
      exact hPrime.not_dvd_one ⟨u * s + v * t, by rw [hs, ht] at huv; linear_combination -huv⟩
    have hnd2 : ¬ (P ∣ F₀.1 + h₀) := by
      rintro ⟨s, hs⟩; obtain ⟨u, v, huv⟩ := hcop.2; obtain ⟨t, ht⟩ := hP1
      exact hPrime.not_dvd_one ⟨u * s + v * t, by rw [hs, ht] at huv; linear_combination -huv⟩
    let _ : Fact (Irreducible P) := ⟨hIrrP⟩
    let _ : CharP (AdjoinRoot P) 2 := Char2Chowla.Part17b.charP_adjoinRoot_zmod2 P hIrrP
    let _ : Fintype (AdjoinRoot P) := Char2Chowla.Part17b.fintypeAdjoinRoot P hPmon
    rw [Char2Chowla.Part17f.chiP_eq_signZ2 hPmon hIrrP
      (Char2Chowla.Part17f.mk_split_ne_zero hnd1)
      (Char2Chowla.Part17f.mk_split_add_eta_ne_zero hnd2)]
    congr 1
    rw [Char2Chowla.Part17f.phiP_eq_localPhiSimple hF₁ hd1 hPmem hPmon hIrrP hcop.1 hW,
      Char2Chowla.Part17f.phiP_eq_localPhiSimple hF₁ hd1 hPmem hPmon hIrrP hcop.2 hWh,
      hsplit.1, hsplit.2]
  rw [hmu, hchiH, Finset.prod_congr rfl hchiP, Char2Chowla.Part17f.prod_signZ2,
    ← Char2Chowla.Part2.signZ2_add]
  refine congrArg Char2Chowla.Part2.signZ2 ?_
  rw [Char2Chowla.Part17c.phiDF_crt_split F₁ F₀.1 W hF₁ hd1,
    Char2Chowla.Part17c.phiDF_crt_split F₁ (F₀.1 + h₀) Wh hF₁ hd1, Finset.sum_add_distrib]
  ring

private lemma box_factorization_not_coprime {m : ℕ} {h₀ F₁ : (ZMod 2)[X]}
    (hF₁ : F₁ ≠ 0) (F₀ : Char2Chowla.Part16.MonicDeg m)
    (hcop : ¬ (IsCoprime F₀.1 F₁ ∧ IsCoprime (F₀.1 + h₀) F₁)) :
    (Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2) *
      Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h₀ ^ 2) : ℤ) =
      Char2Chowla.Part17f.chiHcan F₁ h₀ (Char2Chowla.Part5.split0 F₀.1)
        (Char2Chowla.Part5.split1 F₀.1) *
        ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁),
          Char2Chowla.Part17c.chiP F₁ h₀ P (Char2Chowla.Part5.split0 F₀.1)
            (Char2Chowla.Part5.split1 F₀.1) := by
  set H := Char2Chowla.Part17a.sqfullPart F₁
  have hG₀ : Char2Chowla.Part5.split0 F₀.1 ^ 2 +
      Polynomial.X * Char2Chowla.Part5.split1 F₀.1 ^ 2 = F₀.1 :=
    (Char2Chowla.Part5.frobenius_split_exists F₀.1).symm
  have hLHS : Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2) *
      Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h₀ ^ 2) = 0 := by
    by_cases h1 : IsCoprime F₀.1 F₁
    · have h2 : ¬ IsCoprime (F₀.1 + h₀) F₁ := fun h => hcop ⟨h1, h⟩
      have heq : F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h₀ ^ 2 =
          (F₀.1 + h₀) ^ 2 + Polynomial.X * F₁ ^ 2 := by rw [CharTwo.add_sq]; ring
      rw [heq, Char2Chowla.Part17c.muZMod2_frob_eq_zero_of_not_isCoprime (F₀.1 + h₀) F₁ h2, mul_zero]
    · rw [Char2Chowla.Part17c.muZMod2_frob_eq_zero_of_not_isCoprime F₀.1 F₁ h1, zero_mul]
  rw [hLHS]; symm
  by_cases hH1 : IsCoprime F₀.1 H
  · by_cases hH2 : IsCoprime (F₀.1 + h₀) H
    · by_cases h1 : IsCoprime F₀.1 F₁
      · obtain ⟨P, hIrrP, hPmem, hdvd⟩ := Char2Chowla.Part17f.exists_mem_irredSupp_sqfreePart_dvd
          hF₁ hH2 (fun h => hcop ⟨h1, h⟩)
        rw [Finset.prod_eq_zero hPmem (Char2Chowla.Part17f.chiP_eq_zero_of_dvd_add hIrrP hdvd),
          mul_zero]
      · obtain ⟨P, hIrrP, hPmem, hdvd⟩ := Char2Chowla.Part17f.exists_mem_irredSupp_sqfreePart_dvd
          hF₁ hH1 h1
        rw [Finset.prod_eq_zero hPmem (Char2Chowla.Part17f.chiP_eq_zero_of_dvd hIrrP hdvd),
          mul_zero]
    · have hch : Char2Chowla.Part17f.chiHcan F₁ h₀ (Char2Chowla.Part5.split0 F₀.1)
          (Char2Chowla.Part5.split1 F₀.1) = 0 := by
        unfold Char2Chowla.Part17f.chiHcan; dsimp only
        rw [hG₀, ite_eq_right_of_eq_false _ _ (eq_false (fun h => hH2 h.2))]
      rw [hch, zero_mul]
  · have hch : Char2Chowla.Part17f.chiHcan F₁ h₀ (Char2Chowla.Part5.split0 F₀.1)
        (Char2Chowla.Part5.split1 F₀.1) = 0 := by
      unfold Char2Chowla.Part17f.chiHcan; dsimp only
      rw [hG₀, ite_eq_right_of_eq_false _ _ (eq_false (fun h => hH1 h.1))]
    rw [hch, zero_mul]

theorem box_factorization_canonical {m : ℕ} {h₀ F₁ : (ZMod 2)[X]}
    (hF₁ : F₁ ≠ 0) (hd1 : 1 ≤ F₁.natDegree) (hdm : F₁.natDegree < m)
    (hmh : m + h₀.natDegree ≤ 2 * F₁.natDegree)
    (F₀ : Char2Chowla.Part16.MonicDeg m) :
    (Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2) *
      Char2Chowla.Part5.muZMod2 (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h₀ ^ 2) : ℤ) =
      Char2Chowla.Part17f.chiHcan F₁ h₀ (Char2Chowla.Part5.split0 F₀.1)
        (Char2Chowla.Part5.split1 F₀.1) *
        ∏ P ∈ Char2Chowla.Part17a.irredSupp (Char2Chowla.Part17a.sqfreePart F₁),
          Char2Chowla.Part17c.chiP F₁ h₀ P (Char2Chowla.Part5.split0 F₀.1)
            (Char2Chowla.Part5.split1 F₀.1) := by
  by_cases hcop : IsCoprime F₀.1 F₁ ∧ IsCoprime (F₀.1 + h₀) F₁
  · exact box_factorization_coprime hF₁ hd1 hdm hmh F₀ hcop
  · exact box_factorization_not_coprime hF₁ F₀ hcop

end CanonicalFactorization

end Char2Chowla.Part18c
