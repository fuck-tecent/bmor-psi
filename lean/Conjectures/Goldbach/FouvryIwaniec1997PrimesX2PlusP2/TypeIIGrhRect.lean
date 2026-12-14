import Mathlib
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.Basic
import Conjectures.Goldbach.FouvryIwaniec1997PrimesX2PlusP2.TypeIElementary

open scoped BigOperators Classical
open Finset Filter Topology ArithmeticFunction GoldbachProgression

namespace FouvryIwaniec1997

noncomputable section

/-! ### Part 1: GRH Interval Bounds and Bilinear Rectangle Congruence Asymptotic -/

/-- Twisted von Mangoldt sum on an interval `Finset.Icc A B`. -/
def twistedIcc {q : ℕ} (χ : DirichletCharacter ℂ q) (A B : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc A B, χ (k : ZMod q) * ((vonMangoldt k : ℝ) : ℂ)

/-- Uniform GRH bound for `twistedIcc χ A B` on any interval `[A, B] ⊆ [1, Y]`. -/
lemma grh_twistedIcc_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (A B Y : ℕ),
      1 ≤ A → A ≤ B → B ≤ Y → 2 ≤ Y →
      ‖twistedIcc χ A B - (if χ = 1 then ((B - A : ℕ) : ℂ) else 0)‖ ≤
        C * Real.sqrt (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 := by
  obtain ⟨Cg, hCg, htw⟩ := grh_twistedVonMangoldt_bound
  refine ⟨4 * Cg + 10, by positivity, fun q _ χ A B Y hA hAB hBY hY => ?_⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hlogY_ge1 : (1 : ℝ) ≤ Real.log (2 * (q : ℝ) * (Y : ℝ)) := by
    have h4 : (4 : ℝ) ≤ 2 * (q : ℝ) * (Y : ℝ) := by
      have : (2 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
      nlinarith
    have hl4 : (1 : ℝ) ≤ Real.log 4 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      linarith [Real.log_two_gt_d9]
    exact hl4.trans (Real.log_le_log (by norm_num) h4)
  -- Express twistedIcc χ A B = twistedVonMangoldt χ B - twistedVonMangoldt χ (A - 1)
  have hdiff : twistedIcc χ A B = twistedVonMangoldt χ B - twistedVonMangoldt χ (A - 1) := by
    unfold twistedIcc twistedVonMangoldt
    have hsub : Finset.range A ⊆ Finset.range (B + 1) := Finset.range_mono (by omega)
    have hsdiff : Finset.range (B + 1) \ Finset.range A = Finset.Icc A B := by
      ext k; simp only [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Icc]; omega
    have hAeq : A - 1 + 1 = A := by omega
    rw [hAeq, ← Finset.sum_sdiff_eq_sub hsub, hsdiff]
  -- Helper: bound ‖twistedVonMangoldt χ N - principalMainTerm χ N‖ for ANY N ≤ Y (including N = 0, 1!)
  have hboundN : ∀ N : ℕ, N ≤ Y →
      ‖twistedVonMangoldt χ N - principalMainTerm χ N‖ ≤
        (Cg + 2) * Real.sqrt (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 := by
    intro N hNY
    by_cases hN2 : 2 ≤ N
    · have h1 := htw q χ N hN2
      have hsq : Real.sqrt (N : ℝ) ≤ Real.sqrt (Y : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hNY)
      have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      have hNYR : (N : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hNY
      have hlg : Real.log (2 * (q : ℝ) * (N : ℝ)) ≤ Real.log (2 * (q : ℝ) * (Y : ℝ)) :=
        Real.log_le_log (by positivity) (by nlinarith)
      have hlg_nn : 0 ≤ Real.log (2 * (q : ℝ) * (N : ℝ)) :=
        Real.log_nonneg (by nlinarith)
      have hlg2 : (Real.log (2 * (q : ℝ) * (N : ℝ))) ^ 2 ≤ (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 :=
        pow_le_pow_left₀ hlg_nn hlg 2
      calc ‖twistedVonMangoldt χ N - principalMainTerm χ N‖
          ≤ Cg * Real.sqrt (N : ℝ) * (Real.log (2 * (q : ℝ) * (N : ℝ))) ^ 2 := h1
        _ ≤ Cg * Real.sqrt (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsq hCg.le) hlg2 (by positivity) (by positivity)
        _ ≤ (Cg + 2) * Real.sqrt (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 := by
            have : 0 ≤ Real.sqrt (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 := by positivity
            linarith
    · -- N = 0 or N = 1: twistedVonMangoldt χ N = 0 (since Λ(0) = Λ(1) = 0), ‖principalMainTerm χ N‖ ≤ 1
      have htw0 : twistedVonMangoldt χ N = 0 := by
        unfold twistedVonMangoldt
        refine Finset.sum_eq_zero fun k hk => ?_
        have hk1 : k ≤ 1 := by have := Finset.mem_range.1 hk; omega
        interval_cases k <;> simp [ArithmeticFunction.vonMangoldt_apply_one]
      rw [htw0, zero_sub, norm_neg]
      have hp1 : ‖principalMainTerm χ N‖ ≤ 1 := by
        unfold principalMainTerm; split_ifs
        · simp only [Complex.norm_natCast]; exact_mod_cast (by omega : N ≤ 1)
        · simp
      have hsq1 : (1 : ℝ) ≤ Real.sqrt (Y : ℝ) := by
        rw [Real.le_sqrt (by norm_num) hYpos.le]; norm_num; exact_mod_cast (by omega : 1 ≤ Y)
      have hlg2_ge1 : (1 : ℝ) ≤ (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 := by nlinarith
      have hprod : 1 ≤ Real.sqrt (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 :=
        one_le_mul_of_one_le_of_one_le hsq1 hlg2_ge1
      nlinarith [hCg]
  -- Difference of principalMainTerms: principalMainTerm χ B - principalMainTerm χ (A - 1) differs from (B - A) by ≤ 1!
  have hmain_diff : ‖(principalMainTerm χ B - principalMainTerm χ (A - 1)) -
      (if χ = 1 then ((B - A : ℕ) : ℂ) else 0)‖ ≤ 1 := by
    unfold principalMainTerm
    split_ifs
    · have hcast : ((B : ℂ) - ((A - 1 : ℕ) : ℂ)) - ((B - A : ℕ) : ℂ) = 1 := by
        have h1 : (B : ℂ) = ((B - A : ℕ) : ℂ) + (A : ℂ) := by exact_mod_cast (show B = (B - A) + A by omega)
        have h2 : (A : ℂ) = ((A - 1 : ℕ) : ℂ) + 1 := by exact_mod_cast (show A = (A - 1) + 1 by omega)
        rw [h1, h2]; ring
      rw [hcast, norm_one]
    · simp
  have h1 := hboundN B hBY
  have h2 := hboundN (A - 1) (by omega)
  have hsq1 : (1 : ℝ) ≤ Real.sqrt (Y : ℝ) := by
    rw [Real.le_sqrt (by norm_num) hYpos.le]; norm_num; exact_mod_cast (by omega : 1 ≤ Y)
  have hlg2_ge1 : (1 : ℝ) ≤ (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 := by nlinarith
  have hprod : 1 ≤ Real.sqrt (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 :=
    one_le_mul_of_one_le_of_one_le hsq1 hlg2_ge1
  rw [hdiff]
  have hsplit : (twistedVonMangoldt χ B - twistedVonMangoldt χ (A - 1)) -
      (if χ = 1 then ((B - A : ℕ) : ℂ) else 0) =
      (twistedVonMangoldt χ B - principalMainTerm χ B) -
      (twistedVonMangoldt χ (A - 1) - principalMainTerm χ (A - 1)) +
      ((principalMainTerm χ B - principalMainTerm χ (A - 1)) -
        (if χ = 1 then ((B - A : ℕ) : ℂ) else 0)) := by ring
  rw [hsplit]
  calc ‖(twistedVonMangoldt χ B - principalMainTerm χ B) -
          (twistedVonMangoldt χ (A - 1) - principalMainTerm χ (A - 1)) +
          ((principalMainTerm χ B - principalMainTerm χ (A - 1)) -
            (if χ = 1 then ((B - A : ℕ) : ℂ) else 0))‖
      ≤ ‖twistedVonMangoldt χ B - principalMainTerm χ B‖ +
        ‖twistedVonMangoldt χ (A - 1) - principalMainTerm χ (A - 1)‖ +
        ‖(principalMainTerm χ B - principalMainTerm χ (A - 1)) -
          (if χ = 1 then ((B - A : ℕ) : ℂ) else 0)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (Cg + 2) * Real.sqrt (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 +
        (Cg + 2) * Real.sqrt (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 + 1 :=
        (add_le_add (add_le_add h1 h2) hmain_diff)
    _ ≤ (4 * Cg + 10) * Real.sqrt (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 := by
        nlinarith [hCg]

/-- **GRH Bilinear Rectangle Congruence Theorem**:
For any `q ≥ 1`, `c` coprime to `q`, and intervals `[A1, B1], [A2, B2] ⊆ [1, Y]`,
`∑_{k1 ∈ [A1, B1], k2 ∈ [A2, B2], gcd(k1, q) = 1, k2 ≡ c k1 (mod q)} Λ(k1) Λ(k2)`
`= (B1 - A1)(B2 - A2) / φ(q) + O((B1 - A1 + B2 - A2) √Y (log 2qY)^2 / φ(q) + Y (log 2qY)^4)`. -/
theorem grh_rect_congruence_sum :
    ∃ C : ℝ, 0 < C ∧ ∀ (q c A1 B1 A2 B2 Y : ℕ),
      1 ≤ q → Nat.Coprime c q →
      1 ≤ A1 → A1 ≤ B1 → B1 ≤ Y →
      1 ≤ A2 → A2 ≤ B2 → B2 ≤ Y → 2 ≤ Y →
      |(∑ p ∈ (Finset.Icc A1 B1 ×ˢ Finset.Icc A2 B2).filter
          (fun p => Nat.Coprime p.1 q ∧ p.2 % q = (c * p.1) % q),
          vonMangoldt p.1 * vonMangoldt p.2) -
        (((B1 - A1 : ℕ) : ℝ) * ((B2 - A2 : ℕ) : ℝ)) / (Nat.totient q : ℝ)| ≤
        C * ((((B1 - A1 : ℕ) : ℝ) + ((B2 - A2 : ℕ) : ℝ)) * Real.sqrt (Y : ℝ) *
              (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 / (Nat.totient q : ℝ) +
            (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 4) := by
  obtain ⟨Ct, hCt, htw⟩ := grh_twistedIcc_bound
  refine ⟨Ct ^ 2 + Ct + 1, by positivity,
    fun q c A1 B1 A2 B2 Y hq hcop hA1 hAB1 hBY1 hA2 hAB2 hBY2 hY => ?_⟩
  haveI : NeZero q := ⟨by omega⟩
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hcUnit : IsUnit (c : ZMod q) := (ZMod.isUnit_iff_coprime c q).2 hcop
  have hcInvUnit : IsUnit ((c : ZMod q)⁻¹) :=
    isUnit_of_dvd_one ⟨(c : ZMod q), (ZMod.inv_mul_of_unit _ hcUnit).symm⟩
  have hCount : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  set S : ℝ := ∑ p ∈ (Finset.Icc A1 B1 ×ˢ Finset.Icc A2 B2).filter
    (fun p => Nat.Coprime p.1 q ∧ p.2 % q = (c * p.1) % q), vonMangoldt p.1 * vonMangoldt p.2
  -- Character projection identity:
  -- (S : ℂ) = φ(q)⁻¹ * ∑ χ, χ(c⁻¹) * twistedIcc χ⁻¹ A1 B1 * twistedIcc χ A2 B2!
  have hproj : (S : ℂ) = (q.totient : ℂ)⁻¹ *
      ∑ χ : DirichletCharacter ℂ q, χ ((c : ZMod q)⁻¹) * twistedIcc χ⁻¹ A1 B1 * twistedIcc χ A2 B2 := by
    have hS_eq : S = ∑ k1 ∈ (Finset.Icc A1 B1).filter (fun k => Nat.Coprime k q),
        vonMangoldt k1 * ∑ k2 ∈ Finset.Icc A2 B2, vonMangoldt.residueClass ((c * k1 : ℕ) : ZMod q) k2 := by
      dsimp only [S]
      rw [Finset.sum_filter, Finset.sum_product, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k1 _ => ?_
      by_cases hk1 : Nat.Coprime k1 q
      · rw [ite_eq_left_iff.mpr (fun h => (h hk1).elim), Finset.mul_sum]
        refine Finset.sum_congr rfl fun k2 _ => ?_
        have hmod_iff : (k2 : ZMod q) = ((c * k1 : ℕ) : ZMod q) ↔ k2 % q = (c * k1) % q :=
          ZMod.natCast_eq_natCast_iff' k2 (c * k1) q
        by_cases hmod : k2 % q = (c * k1) % q
        · rw [ite_eq_left_iff.mpr (fun h => (h ⟨hk1, hmod⟩).elim)]
          simp only [vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq, hmod_iff.mpr hmod, ite_true]
        · rw [ite_eq_right_iff.mpr (fun h => (hmod h.2).elim)]
          simp only [vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq, hmod_iff, hmod, ite_false, mul_zero]
      · simp [hk1]
    have hS_C : (S : ℂ) = ∑ k1 ∈ (Finset.Icc A1 B1).filter (fun k => Nat.Coprime k q),
        ((vonMangoldt k1 : ℝ) : ℂ) *
          ((q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
            χ (((c * k1 : ℕ) : ZMod q)⁻¹) * twistedIcc χ A2 B2) := by
      rw [hS_eq, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k1 hk1 => ?_
      have hk1_cop : Nat.Coprime k1 q := (Finset.mem_filter.1 hk1).2
      have haUnit : IsUnit (((c * k1 : ℕ) : ZMod q)) := by
        rw [Nat.cast_mul]; exact hcUnit.mul ((ZMod.isUnit_iff_coprime k1 q).2 hk1_cop)
      rw [Complex.ofReal_mul, Complex.ofReal_sum]
      congr 1
      calc ∑ k2 ∈ Finset.Icc A2 B2, ((vonMangoldt.residueClass ((c * k1 : ℕ) : ZMod q) k2 : ℝ) : ℂ)
          = ∑ k2 ∈ Finset.Icc A2 B2, (q.totient : ℂ)⁻¹ *
              ∑ χ : DirichletCharacter ℂ q, χ (((c * k1 : ℕ) : ZMod q)⁻¹) *
                (χ (k2 : ZMod q) * ((vonMangoldt k2 : ℝ) : ℂ)) := by
            refine Finset.sum_congr rfl fun k2 _ => ?_
            simpa only [mul_assoc] using vonMangoldt.residueClass_apply haUnit k2
        _ = (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
              χ (((c * k1 : ℕ) : ZMod q)⁻¹) * twistedIcc χ A2 B2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
            congr 1; refine Finset.sum_congr rfl fun χ _ => by simp only [twistedIcc, Finset.mul_sum]
    rw [hS_C]
    -- Pull (q.totient : ℂ)⁻¹ out, swap ∑_{k1} and ∑_{χ}, and drop the Nat.Coprime k1 q filter!
    have hfactor : ∀ (χ : DirichletCharacter ℂ q) (k1 : ℕ), Nat.Coprime k1 q →
        χ (((c * k1 : ℕ) : ZMod q)⁻¹) = χ ((c : ZMod q)⁻¹) * χ⁻¹ (k1 : ZMod q) := by
      intro χ k1 hk1_cop
      have hu1 : IsUnit (k1 : ZMod q) := (ZMod.isUnit_iff_coprime k1 q).2 hk1_cop
      rcases hcUnit with ⟨uc, huc⟩
      rcases hu1 with ⟨u1, hu1'⟩
      rw [Nat.cast_mul, ← huc, ← hu1', ← Units.val_mul, ZMod.inv_coe_unit, ZMod.inv_coe_unit,
        mul_inv_rev, Units.val_mul, map_mul, mul_comm]
      congr 1
      rw [MulChar.inv_apply_eq_inv, Ring.inverse_eq_inv']
      exact eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one])
    calc ∑ k1 ∈ (Finset.Icc A1 B1).filter (fun k => Nat.Coprime k q),
            ((vonMangoldt k1 : ℝ) : ℂ) *
              ((q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
                χ (((c * k1 : ℕ) : ZMod q)⁻¹) * twistedIcc χ A2 B2)
        = ∑ k1 ∈ (Finset.Icc A1 B1).filter (fun k => Nat.Coprime k q),
            ∑ χ : DirichletCharacter ℂ q,
              (q.totient : ℂ)⁻¹ * (χ ((c : ZMod q)⁻¹) * (χ⁻¹ (k1 : ZMod q) * ((vonMangoldt k1 : ℝ) : ℂ)) *
                twistedIcc χ A2 B2) := by
          refine Finset.sum_congr rfl fun k1 hk1 => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [hfactor χ k1 (Finset.mem_filter.1 hk1).2]; ring
      _ = ∑ χ : DirichletCharacter ℂ q,
            ∑ k1 ∈ (Finset.Icc A1 B1).filter (fun k => Nat.Coprime k q),
              (q.totient : ℂ)⁻¹ * (χ ((c : ZMod q)⁻¹) * (χ⁻¹ (k1 : ZMod q) * ((vonMangoldt k1 : ℝ) : ℂ)) *
                twistedIcc χ A2 B2) := Finset.sum_comm
      _ = (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
            χ ((c : ZMod q)⁻¹) *
              (∑ k1 ∈ (Finset.Icc A1 B1).filter (fun k => Nat.Coprime k q),
                χ⁻¹ (k1 : ZMod q) * ((vonMangoldt k1 : ℝ) : ℂ)) * twistedIcc χ A2 B2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      _ = (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
            χ ((c : ZMod q)⁻¹) * twistedIcc χ⁻¹ A1 B1 * twistedIcc χ A2 B2 := by
          congr 1; refine Finset.sum_congr rfl fun χ _ => ?_
          congr 2
          unfold twistedIcc
          refine Finset.sum_subset (Finset.filter_subset _ _) fun k1 hk1 hnot => ?_
          have hnc : ¬ Nat.Coprime k1 q := fun h => hnot (Finset.mem_filter.2 ⟨hk1, h⟩)
          have hnu : ¬ IsUnit (k1 : ZMod q) := fun hu => hnc ((ZMod.isUnit_iff_coprime k1 q).1 hu)
          rw [MulChar.map_nonunit χ⁻¹ hnu, zero_mul]
  -- Split χ = 1 and χ ≠ 1 and bound!
  set L1 : ℝ := ((B1 - A1 : ℕ) : ℝ)
  set L2 : ℝ := ((B2 - A2 : ℕ) : ℝ)
  set E : ℝ := Ct * Real.sqrt (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2
  have hE_nn : 0 ≤ E := by positivity
  have hbd_chi : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ‖χ ((c : ZMod q)⁻¹) * twistedIcc χ⁻¹ A1 B1 * twistedIcc χ A2 B2‖ ≤ E ^ 2 := by
    intro χ hχ
    have hχinv : χ⁻¹ ≠ 1 := fun h => hχ (inv_eq_one.1 h)
    have h1 := htw q χ⁻¹ A1 B1 Y hA1 hAB1 hBY1 hY
    have h2 := htw q χ A2 B2 Y hA2 hAB2 hBY2 hY
    simp only [hχinv, hχ, ↓reduceIte, sub_zero] at h1 h2
    rw [norm_mul, norm_mul, sq]
    calc ‖χ ((c : ZMod q)⁻¹)‖ * ‖twistedIcc χ⁻¹ A1 B1‖ * ‖twistedIcc χ A2 B2‖
        ≤ 1 * E * E :=
          mul_le_mul (mul_le_mul (χ.norm_le_one _) h1 (norm_nonneg _) zero_le_one) h2 (norm_nonneg _) (by positivity)
      _ = E * E := by ring
  have hbd_one : ‖(1 : DirichletCharacter ℂ q) ((c : ZMod q)⁻¹) *
        twistedIcc (1 : DirichletCharacter ℂ q)⁻¹ A1 B1 *
        twistedIcc (1 : DirichletCharacter ℂ q) A2 B2 - ((L1 * L2 : ℝ) : ℂ)‖ ≤
      (L1 + L2) * E + E ^ 2 := by
    rw [inv_one, MulChar.one_apply hcInvUnit, one_mul]
    have h1 := htw q (1 : DirichletCharacter ℂ q) A1 B1 Y hA1 hAB1 hBY1 hY
    have h2 := htw q (1 : DirichletCharacter ℂ q) A2 B2 Y hA2 hAB2 hBY2 hY
    simp only [↓reduceIte] at h1 h2
    set z1 : ℂ := twistedIcc (1 : DirichletCharacter ℂ q) A1 B1 - (L1 : ℂ)
    set z2 : ℂ := twistedIcc (1 : DirichletCharacter ℂ q) A2 B2 - (L2 : ℂ)
    have h1' : ‖z1‖ ≤ E := by simpa [z1, L1, E] using h1
    have h2' : ‖z2‖ ≤ E := by simpa [z2, L2, E] using h2
    have hid : twistedIcc (1 : DirichletCharacter ℂ q) A1 B1 *
        twistedIcc (1 : DirichletCharacter ℂ q) A2 B2 - ((L1 * L2 : ℝ) : ℂ) =
        (L1 : ℂ) * z2 + (L2 : ℂ) * z1 + z1 * z2 := by
      dsimp only [z1, z2]; rw [Complex.ofReal_mul]; ring
    rw [hid]
    calc ‖(L1 : ℂ) * z2 + (L2 : ℂ) * z1 + z1 * z2‖
        ≤ ‖(L1 : ℂ) * z2‖ + ‖(L2 : ℂ) * z1‖ + ‖z1 * z2‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ = L1 * ‖z2‖ + L2 * ‖z1‖ + ‖z1‖ * ‖z2‖ := by
          rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ L1),
            abs_of_nonneg (by positivity : 0 ≤ L2)]
      _ ≤ L1 * E + L2 * E + E * E :=
          (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h2' (by positivity))
            (mul_le_mul_of_nonneg_left h1' (by positivity)))
            (mul_le_mul h1' h2' (norm_nonneg _) hE_nn))
      _ = (L1 + L2) * E + E ^ 2 := by ring
  -- Combine via triangle inequality!
  have hdiffC : ((S - L1 * L2 / (q.totient : ℝ) : ℝ) : ℂ) =
      (q.totient : ℂ)⁻¹ * (((1 : DirichletCharacter ℂ q) ((c : ZMod q)⁻¹) *
        twistedIcc (1 : DirichletCharacter ℂ q)⁻¹ A1 B1 *
        twistedIcc (1 : DirichletCharacter ℂ q) A2 B2 - ((L1 * L2 : ℝ) : ℂ)) +
      ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
        χ ((c : ZMod q)⁻¹) * twistedIcc χ⁻¹ A1 B1 * twistedIcc χ A2 B2) := by
    rw [Complex.ofReal_sub, Complex.ofReal_div, hproj]
    have hsplit_sum := Finset.add_sum_erase Finset.univ
      (fun χ : DirichletCharacter ℂ q => χ ((c : ZMod q)⁻¹) * twistedIcc χ⁻¹ A1 B1 * twistedIcc χ A2 B2)
      (Finset.mem_univ (1 : DirichletCharacter ℂ q))
    rw [← hsplit_sum]
    have hphi_ne : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
    field_simp [hphi_ne]; push_cast; ring
  have hnorm_diff : |S - L1 * L2 / (q.totient : ℝ)| = ‖((S - L1 * L2 / (q.totient : ℝ) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_diff, hdiffC, norm_mul, norm_inv, Complex.norm_natCast]
  have hsum_nonprin : ‖∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
      χ ((c : ZMod q)⁻¹) * twistedIcc χ⁻¹ A1 B1 * twistedIcc χ A2 B2‖ ≤
      ((q.totient : ℝ) - 1) * E ^ 2 := by
    calc _ ≤ ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
              ‖χ ((c : ZMod q)⁻¹) * twistedIcc χ⁻¹ A1 B1 * twistedIcc χ A2 B2‖ := norm_sum_le _ _
      _ ≤ ∑ _χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q), E ^ 2 :=
            Finset.sum_le_sum fun χ hχ => hbd_chi χ (Finset.mem_erase.1 hχ).1
      _ = ((Finset.univ.erase (1 : DirichletCharacter ℂ q)).card : ℝ) * E ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ((q.totient : ℝ) - 1) * E ^ 2 := by
            congr 1
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hCount]
            have hq1 : 1 ≤ q.totient := Nat.totient_pos.2 (by omega)
            rw [Nat.cast_sub hq1, Nat.cast_one]
  have hE2_eq : E ^ 2 = Ct ^ 2 * (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 4 := by
    dsimp only [E]
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (Y : ℝ))]; ring
  calc (q.totient : ℝ)⁻¹ * ‖((1 : DirichletCharacter ℂ q) ((c : ZMod q)⁻¹) *
          twistedIcc (1 : DirichletCharacter ℂ q)⁻¹ A1 B1 *
          twistedIcc (1 : DirichletCharacter ℂ q) A2 B2 - ((L1 * L2 : ℝ) : ℂ)) +
        ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ q),
          χ ((c : ZMod q)⁻¹) * twistedIcc χ⁻¹ A1 B1 * twistedIcc χ A2 B2‖
      ≤ (q.totient : ℝ)⁻¹ * (((L1 + L2) * E + E ^ 2) + ((q.totient : ℝ) - 1) * E ^ 2) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hbd_one hsum_nonprin)) (by positivity)
    _ = (L1 + L2) * E / (q.totient : ℝ) + E ^ 2 := by field_simp [hphi_pos.ne']; ring
    _ = Ct * ((L1 + L2) * Real.sqrt (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 / (q.totient : ℝ)) +
        Ct ^ 2 * ((Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 4) := by
        rw [hE2_eq]; dsimp only [E]; ring
    _ ≤ (Ct ^ 2 + Ct + 1) * (((L1 + L2) * Real.sqrt (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 / (q.totient : ℝ)) +
        (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 4) := by
        have h1 : 0 ≤ (L1 + L2) * Real.sqrt (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 2 / (q.totient : ℝ) := by positivity
        have h2 : 0 ≤ (Y : ℝ) * (Real.log (2 * (q : ℝ) * (Y : ℝ))) ^ 4 := by positivity
        nlinarith [sq_nonneg Ct, hCt]

end

end FouvryIwaniec1997
