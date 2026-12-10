import Conjectures.Goldbach.F2tExp2MovingShiftBinaryGoldbach.Part30e2DegEqStep2Fq

-- Bad-set density bounds, 2x2 quadrant assembly, and boundary-degree binary Goldbach Mobius theorem.

namespace GoldbachF2tExp2MovingShiftAux.Part30e

open Polynomial Finset
open GoldbachF2tExp2CorrAux.Part1
open GoldbachF2tExp2CorrAux.Part27a1
open GoldbachF2tExp2CorrAux.Part27a2A
open GoldbachF2tExp2CorrAux.Part27a2B
open GoldbachF2tExp2CorrAux.Part27a3A
open GoldbachF2tExp2CorrAux.Part27a3B
open GoldbachF2tExp2CorrAux.Part27b1A
open GoldbachF2tExp2CorrAux.Part27b1
open GoldbachF2tExp2CorrAux.Part27b2A
open GoldbachF2tExp2CorrAux.Part27b2C
open GoldbachF2tExp2CorrAux.Part27b2CS
open GoldbachF2tExp2CorrAux.Part27b2D
open GoldbachF2tExp2CorrAux.Part29a
open GoldbachF2tExp2CorrAux.Part29b
open GoldbachF2tExp2CorrAux.Part29c1
open GoldbachF2tExp2CorrAux.Part29d
open GoldbachF2tExp2BdhAux.Part30a
open GoldbachF2tExp2BdhAux.Part30b
open scoped Classical

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-! ## §1. Boundary-Degree Bad-Set Density Helpers on `MonicDegK K m` -/

omit [Fintype K] [CharP K 2] in
private theorem card_irredSuppK_le_natDegree_of_monic_30e {B : K[X]} (hBm : B.Monic) :
    (irredSuppK B).card ≤ B.natDegree := by
  have hprod : (∏ P ∈ irredSuppK B, P) ∣ B :=
    (prod_monic_primes_dvd_iff_K (fun _ hP => monic_of_mem_irredSuppK hP)
      (fun _ hP => prime_of_mem_irredSuppK hP) B).mpr
      (fun P hP => ((mem_irredSuppK_iff hBm.ne_zero).mp hP).2.2)
  have hdeg := Polynomial.natDegree_le_of_dvd hprod hBm.ne_zero
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK hP)] at hdeg
  calc (irredSuppK B).card = ∑ _P ∈ irredSuppK B, 1 := by simp
    _ ≤ ∑ P ∈ irredSuppK B, P.natDegree :=
        Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (irreducible_of_mem_irredSuppK hP))
    _ ≤ B.natDegree := hdeg

/-- Shift-uniform density bound for large divisors of a monic polynomial `B` on `MonicDegK K d`,
allowing shifts `v ∈ U` of degree `≤ d` (including `v.natDegree = d`). -/
theorem density_exists_large_dvd_monic_deg_le {d j₀ : ℕ} {U : Finset K[X]} {B : K[X]}
    (hBm : B.Monic) (hUdeg : ∀ v ∈ U, v.natDegree ≤ d) :
    letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
    (((Finset.univ : Finset (MonicDegK K d)).filter
        (fun M => ∃ v ∈ U, ∃ P ∈ irredSuppK (M.1 + v), j₀ < P.natDegree ∧ P ∣ B)).card : ℝ) /
      (qK K : ℝ) ^ d ≤
      (U.card : ℝ) * (B.natDegree : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
  let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  set S_P := (irredSuppK B).filter (fun P => j₀ < P.natDegree ∧ P.natDegree ≤ d)
  have hcov : (Finset.univ : Finset (MonicDegK K d)).filter
      (fun M => ∃ v ∈ U, ∃ P ∈ irredSuppK (M.1 + v), j₀ < P.natDegree ∧ P ∣ B) ⊆
      U.biUnion (fun v => S_P.biUnion (fun P =>
        (Finset.univ : Finset (MonicDegK K d)).filter (fun M => P ∣ M.1 + v))) := by
    intro M hM
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hM
    obtain ⟨v, hv, P, hPm, hPj, hPB⟩ := hM
    have hMv_ne : M.1 + v ≠ 0 := by
      intro h0; rw [h0] at hPm; simp [irredSuppK] at hPm
    have hMvd : (M.1 + v).natDegree ≤ d :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (le_of_eq M.2.2) (hUdeg v hv))
    have hP_dvd : P ∣ M.1 + v := ((mem_irredSuppK_iff hMv_ne).mp hPm).2.2
    have hPd_le : P.natDegree ≤ d := (Polynomial.natDegree_le_of_dvd hP_dvd hMv_ne).trans hMvd
    have hP_in_B : P ∈ irredSuppK B := (mem_irredSuppK_iff hBm.ne_zero).mpr
      ⟨monic_of_mem_irredSuppK hPm, irreducible_of_mem_irredSuppK hPm, hPB⟩
    exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_biUnion.mpr
      ⟨P, Finset.mem_filter.mpr ⟨hP_in_B, hPj, hPd_le⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ M, hP_dvd⟩⟩⟩
  have hcard_one : ∀ v ∈ U, ∀ P ∈ S_P,
      (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => P ∣ M.1 + v)).card : ℝ) / (qK K : ℝ) ^ d ≤
        (qK K : ℝ) ^ (-(j₀ : ℤ)) := fun v _ P hP => by
    have hPf := Finset.mem_filter.mp hP
    have hPm := monic_of_mem_irredSuppK hPf.1
    rw [card_monicDegK_dvd_shift hPm hPf.2.2 v]
    have hdiv : ((qK K ^ (d - P.natDegree) : ℕ) : ℝ) / (qK K : ℝ) ^ d = (qK K : ℝ) ^ (-(P.natDegree : ℤ)) := by
      push_cast; rw [zpow_neg, zpow_natCast]
      have hqd : (qK K : ℝ) ^ d = (qK K : ℝ) ^ (d - P.natDegree) * (qK K : ℝ) ^ P.natDegree := by
        rw [← pow_add, Nat.sub_add_cancel hPf.2.2]
      rw [hqd]; field_simp [hqpos.ne']
    rw [hdiv, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (le_of_lt hPf.2.1))
  have hnat : ((Finset.univ : Finset (MonicDegK K d)).filter
      (fun M => ∃ v ∈ U, ∃ P ∈ irredSuppK (M.1 + v), j₀ < P.natDegree ∧ P ∣ B)).card ≤
      ∑ v ∈ U, ∑ P ∈ S_P, ((Finset.univ : Finset (MonicDegK K d)).filter (fun M => P ∣ M.1 + v)).card :=
    ((Finset.card_le_card hcov).trans Finset.card_biUnion_le).trans
      (Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le))
  have hSP_card : S_P.card ≤ B.natDegree :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (card_irredSuppK_le_natDegree_of_monic_30e hBm)
  calc _ ≤ ((∑ v ∈ U, ∑ P ∈ S_P,
            (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => P ∣ M.1 + v)).card : ℝ))) / (qK K : ℝ) ^ d := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hnat
    _ = ∑ v ∈ U, ∑ P ∈ S_P,
          (((Finset.univ : Finset (MonicDegK K d)).filter (fun M => P ∣ M.1 + v)).card : ℝ) / (qK K : ℝ) ^ d := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun _ _ => Finset.sum_div _ _ _)
    _ ≤ ∑ _v ∈ U, ∑ _P ∈ S_P, (qK K : ℝ) ^ (-(j₀ : ℤ)) :=
        Finset.sum_le_sum (fun v hv => Finset.sum_le_sum (fun P hP => hcard_one v hv P hP))
    _ = (U.card : ℝ) * (S_P.card : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ (U.card : ℝ) * (B.natDegree : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by exact_mod_cast hSP_card) (Nat.cast_nonneg _)) (by positivity)

private theorem char2_add_self_K (a : K) : a + a = 0 := by
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  calc a + a = 2 * a := by ring
    _ = 0 * a := by rw [h2]
    _ = 0 := zero_mul a

/-- Universal shift-uniform bad-bands + degree-drop density bound on `MonicDegK K m`,
allowing arbitrary shifts `w ∈ U` with `w.natDegree ≤ m` (covering `deg w < m`, `deg w = m ∧ lc w ≠ 1`,
and `deg w = m ∧ lc w = 1` uniformly). -/
theorem density_isBadShiftsMonicDegLeK {m κ j₀ hstar D₀ aTop bTop aMid bMid : ℕ}
    {U : Finset K[X]} (hκ : κ < m) (hUdeg : ∀ w ∈ U, w.natDegree ≤ m)
    (haTop : 1 ≤ aTop) (haMid : 1 ≤ aMid) {α : ℝ} (hα0 : 0 < α) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    (((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F => ∃ w ∈ U, isBadPolyDegDropBandsK j₀ hstar D₀ aTop bTop aMid bMid (m - κ) (F.1 + w))).card : ℝ) /
      (qK K : ℝ) ^ m ≤
      (U.card : ℝ) *
        ((qK K : ℝ) ^ (-(κ : ℤ)) +
         (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) +
         (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) +
         ((bTop + 1 - aTop : ℕ) : ℝ) / (aTop : ℝ) +
         ((bMid + 1 - aMid : ℕ) : ℝ) / (aMid : ℝ)) := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  set B_rhs : ℝ :=
    (qK K : ℝ) ^ (-(κ : ℤ)) +
    (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2 * (qK K : ℝ) ^ (-(hstar : ℝ) / 2) +
    (qK K : ℝ) ^ (-α * (D₀ : ℝ)) * Real.exp ((j₀ : ℝ) * (qK K : ℝ) ^ (α * (j₀ : ℝ))) +
    ((bTop + 1 - aTop : ℕ) : ℝ) / (aTop : ℝ) +
    ((bMid + 1 - aMid : ℕ) : ℝ) / (aMid : ℝ)
  have hmonic_base : (((Finset.univ : Finset (MonicDegK K m)).filter
      (fun M => isBadPolyBandsK ({0} : Finset K[X]) j₀ hstar D₀ aTop bTop aMid bMid M.1)).card : ℝ) /
      (qK K : ℝ) ^ m ≤ B_rhs := by
    have h0 := density_isBadPolyBandsK_monic (K := K) (d := m) (j₀ := j₀) (hstar := hstar)
      (D₀ := D₀) (aTop := aTop) (bTop := bTop) (aMid := aMid) (bMid := bMid)
      (U := ({0} : Finset K[X]))
      (fun v hv => by rw [Finset.mem_singleton.mp hv, Polynomial.natDegree_zero]; omega)
      haTop haMid hα0
    simp only [Finset.card_singleton, Nat.cast_one, one_mul] at h0
    have hqκ_nn : (0 : ℝ) ≤ (qK K : ℝ) ^ (-(κ : ℤ)) := by positivity
    dsimp only [B_rhs]; linarith
  have hdegLT_base : (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
      (fun G => isBadShiftsDegLTK ({0} : Finset K[X]) m κ j₀ hstar D₀ aTop bTop aMid bMid G.1)).card : ℝ) /
      (qK K : ℝ) ^ m ≤ B_rhs := by
    have h0 := density_isBadShiftsDegLTK (K := K) (D := m) (κ₀ := κ) (j₀ := j₀) (hstar := hstar)
      (D₀ := D₀) (aTop := aTop) (bTop := bTop) (aMid := aMid) (bMid := bMid)
      (U := ({0} : Finset K[X])) hκ
      (fun v hv => by rw [Finset.mem_singleton.mp hv, Polynomial.natDegree_zero]; omega)
      haTop haMid hα0
    simp only [Finset.card_singleton, Nat.cast_one, one_mul] at h0
    exact h0
  have hper : ∀ w ∈ U,
      (((Finset.univ : Finset (MonicDegK K m)).filter
          (fun F => isBadPolyDegDropBandsK j₀ hstar D₀ aTop bTop aMid bMid (m - κ) (F.1 + w))).card : ℝ) /
        (qK K : ℝ) ^ m ≤ B_rhs := fun w hw => by
    have hwle : w.natDegree ≤ m := hUdeg w hw
    by_cases hwlt : w.natDegree < m
    · set e := monicDegShiftEquivK hwlt
      have hcard_eq : ((Finset.univ : Finset (MonicDegK K m)).filter
          (fun F => isBadPolyDegDropBandsK j₀ hstar D₀ aTop bTop aMid bMid (m - κ) (F.1 + w))).card =
          ((Finset.univ : Finset (MonicDegK K m)).filter
            (fun M => isBadPolyBandsK ({0} : Finset K[X]) j₀ hstar D₀ aTop bTop aMid bMid M.1)).card := by
        refine Finset.card_bij (fun F _ => e F) ?_ (fun _ _ _ _ h => e.injective h) ?_
        · intro F hF
          have hbad := (Finset.mem_filter.mp hF).2
          have hene : (e F).1 ≠ 0 := (e F).2.1.ne_zero
          have hed : (e F).1.natDegree = m := (e F).2.2
          have heval : (e F).1 = F.1 + w := rfl
          unfold isBadPolyDegDropBandsK at hbad
          rcases hbad with (h0 | hlt) | hrest
          · exact absurd (heval.symm ▸ h0) hene
          · rw [← heval, hed] at hlt; omega
          · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            unfold isBadPolyBandsK
            exact ⟨0, Finset.mem_singleton_self 0, by rw [add_zero, heval]; exact hrest⟩
        · intro M hM
          have hbad := (Finset.mem_filter.mp hM).2
          unfold isBadPolyBandsK at hbad
          obtain ⟨v, hv, hrest⟩ := hbad
          rw [Finset.mem_singleton.mp hv, add_zero] at hrest
          refine ⟨e.symm M, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ?_⟩, e.apply_symm_apply M⟩
          have heq : (e.symm M).1 + w = M.1 := congrArg Subtype.val (e.apply_symm_apply M)
          rw [heq]; exact hrest
      rw [hcard_eq]; exact hmonic_base
    · have hweq : w.natDegree = m := by omega
      by_cases hlc1 : w.leadingCoeff = 1
      · -- Case `w.Monic ∧ w.natDegree = m`: bijection `F ↦ F + w` from `MonicDegK K m` to `degreeLT K m`.
        have hwmon : w.Monic := hlc1
        have hw_mem_lt : ∀ F : MonicDegK K m, F.1 + w ∈ Polynomial.degreeLT K m := fun F => by
          rw [Polynomial.mem_degreeLT]
          by_cases h0 : F.1 + w = 0
          · rw [h0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
          · rw [Polynomial.degree_eq_natDegree h0]
            have hle : (F.1 + w).natDegree ≤ m :=
              (Polynomial.natDegree_add_le F.1 w).trans (max_le (le_of_eq F.2.2) (le_of_eq hweq))
            have hne : (F.1 + w).natDegree ≠ m := fun heq => by
              have hc1 : F.1.coeff m = 1 := by have h := F.2.1.coeff_natDegree; rwa [F.2.2] at h
              have hc2 : w.coeff m = 1 := by have h := hwmon.coeff_natDegree; rwa [hweq] at h
              have hcm : (F.1 + w).coeff m = 0 := by
                rw [Polynomial.coeff_add, hc1, hc2]; exact char2_add_self_K 1
              have hlc0 : (F.1 + w).leadingCoeff = 0 := by rw [Polynomial.leadingCoeff, heq, hcm]
              exact h0 (Polynomial.leadingCoeff_eq_zero.mp hlc0)
            exact_mod_cast (show (F.1 + w).natDegree < m by omega)
        have hG_mon : ∀ G : Polynomial.degreeLT K m, (G.1 + w).Monic ∧ (G.1 + w).natDegree = m := fun G => by
          have hlt : G.1.degree < w.degree := by
            rw [Polynomial.degree_eq_natDegree hwmon.ne_zero, hweq]; exact Polynomial.mem_degreeLT.mp G.2
          exact ⟨hwmon.add_of_right hlt,
            by rw [Polynomial.natDegree_add_eq_right_of_degree_lt hlt, hweq]⟩
        have hcard_eq : ((Finset.univ : Finset (MonicDegK K m)).filter
            (fun F => isBadPolyDegDropBandsK j₀ hstar D₀ aTop bTop aMid bMid (m - κ) (F.1 + w))).card =
            ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
              (fun G => isBadShiftsDegLTK ({0} : Finset K[X]) m κ j₀ hstar D₀ aTop bTop aMid bMid G.1)).card := by
          refine Finset.card_bij (fun F _ => (⟨F.1 + w, hw_mem_lt F⟩ : Polynomial.degreeLT K m)) ?_ ?_ ?_
          · intro F hF
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            unfold isBadShiftsDegLTK
            exact ⟨0, Finset.mem_singleton_self 0, by rw [add_zero]; exact (Finset.mem_filter.mp hF).2⟩
          · intro F₁ _ F₂ _ heq
            have hval : F₁.1 + w = F₂.1 + w := congrArg Subtype.val heq
            exact Subtype.ext (add_right_cancel hval)
          · intro G hG
            obtain ⟨v, hv, hbad⟩ := (Finset.mem_filter.mp hG).2
            rw [Finset.mem_singleton.mp hv, add_zero] at hbad
            refine ⟨⟨G.1 + w, hG_mon G⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext ?_⟩
            · change isBadPolyDegDropBandsK j₀ hstar D₀ aTop bTop aMid bMid (m - κ) ((G.1 + w) + w)
              rw [add_assoc, add_self_polyK, add_zero]; exact hbad
            · change (G.1 + w) + w = G.1; rw [add_assoc, add_self_polyK, add_zero]
        rw [hcard_eq]; exact hdegLT_base
      · -- Case `w.natDegree = m ∧ w.leadingCoeff ≠ 1`: scaled bijection `F ↦ C (1 + lc w)⁻¹ * (F + w)`.
        set b := w.leadingCoeff
        set c : K := 1 + b
        have hc : c ≠ 0 := fun h0 => hlc1 (by
          have h1 : b = 1 + (1 + b) := by rw [← add_assoc, char2_add_self_K 1, zero_add]
          rw [h1, show 1 + b = c from rfl, h0, add_zero])
        have hcinv : c⁻¹ ≠ 0 := inv_ne_zero hc
        have hFw_props : ∀ F : MonicDegK K m,
            F.1 + w ≠ 0 ∧ (F.1 + w).natDegree = m ∧ (F.1 + w).leadingCoeff = c := fun F => by
          have hle : (F.1 + w).natDegree ≤ m :=
            (Polynomial.natDegree_add_le F.1 w).trans (max_le (le_of_eq F.2.2) (le_of_eq hweq))
          have hcm : (F.1 + w).coeff m = c := by
            have hFm : F.1.coeff m = 1 := by have h := F.2.1.coeff_natDegree; rwa [F.2.2] at h
            rw [Polynomial.coeff_add, hFm, show w.coeff m = b by rw [← hweq]; rfl]
          have hge : m ≤ (F.1 + w).natDegree := Polynomial.le_natDegree_of_ne_zero (by rw [hcm]; exact hc)
          have hdeg : (F.1 + w).natDegree = m := le_antisymm hle hge
          have hne : F.1 + w ≠ 0 := fun h0 => hc (by rw [← hcm, h0, Polynomial.coeff_zero])
          exact ⟨hne, hdeg, by rw [Polynomial.leadingCoeff, hdeg, hcm]⟩
        have hfwd_mon : ∀ F : MonicDegK K m,
            (Polynomial.C c⁻¹ * (F.1 + w)).Monic ∧ (Polynomial.C c⁻¹ * (F.1 + w)).natDegree = m := fun F => by
          obtain ⟨hne, hdeg, hlc⟩ := hFw_props F
          have hdeg' : (Polynomial.C c⁻¹ * (F.1 + w)).natDegree = m := by
            rw [Polynomial.natDegree_C_mul hcinv, hdeg]
          refine ⟨?_, hdeg'⟩
          have hcm' : (F.1 + w).coeff m = c := by
            have h := hlc; rw [Polynomial.leadingCoeff, hdeg] at h; exact h
          rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg', Polynomial.coeff_C_mul, hcm', inv_mul_cancel₀ hc]
        have hinv_mon : ∀ M : MonicDegK K m,
            (Polynomial.C c * M.1 + w).Monic ∧ (Polynomial.C c * M.1 + w).natDegree = m := fun M => by
          have hle : (Polynomial.C c * M.1 + w).natDegree ≤ m :=
            (Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans M.2.2.le) hweq.le)
          have hcm : (Polynomial.C c * M.1 + w).coeff m = 1 := by
            have hMm : M.1.coeff m = 1 := by have h := M.2.1.coeff_natDegree; rwa [M.2.2] at h
            rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, hMm, mul_one,
              show w.coeff m = b by rw [← hweq]; rfl]
            dsimp only [c]; rw [add_assoc, char2_add_self_K b, add_zero]
          have hge : m ≤ (Polynomial.C c * M.1 + w).natDegree :=
            Polynomial.le_natDegree_of_ne_zero (by rw [hcm]; exact one_ne_zero)
          have hdeg : (Polynomial.C c * M.1 + w).natDegree = m := le_antisymm hle hge
          exact ⟨by rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcm], hdeg⟩
        have hcard_eq : ((Finset.univ : Finset (MonicDegK K m)).filter
            (fun F => isBadPolyDegDropBandsK j₀ hstar D₀ aTop bTop aMid bMid (m - κ) (F.1 + w))).card =
            ((Finset.univ : Finset (MonicDegK K m)).filter
              (fun M => isBadPolyBandsK ({0} : Finset K[X]) j₀ hstar D₀ aTop bTop aMid bMid M.1)).card := by
          refine Finset.card_bij (fun F _ => (⟨Polynomial.C c⁻¹ * (F.1 + w), hfwd_mon F⟩ : MonicDegK K m)) ?_ ?_ ?_
          · intro F hF
            have hbad := (Finset.mem_filter.mp hF).2
            obtain ⟨hne, hdeg, _⟩ := hFw_props F
            unfold isBadPolyDegDropBandsK at hbad
            rcases hbad with (h0 | hlt) | hrest
            · exact absurd h0 hne
            · omega
            · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              unfold isBadPolyBandsK
              refine ⟨0, Finset.mem_singleton_self 0, ?_⟩
              rw [add_zero, sqfullPartK_C_mul hcinv, j0SmoothSqfK_C_mul hcinv, irredSuppK_C_mul hcinv]
              exact hrest
          · intro F₁ _ F₂ _ heq
            have hval : Polynomial.C c⁻¹ * (F₁.1 + w) = Polynomial.C c⁻¹ * (F₂.1 + w) := congrArg Subtype.val heq
            exact Subtype.ext (add_right_cancel (mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hcinv) hval))
          · intro M hM
            obtain ⟨v, hv, hrest⟩ := (Finset.mem_filter.mp hM).2
            rw [Finset.mem_singleton.mp hv, add_zero] at hrest
            have hrt : Polynomial.C c⁻¹ * ((Polynomial.C c * M.1 + w) + w) = M.1 := by
              rw [add_assoc, add_self_polyK, add_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
            refine ⟨⟨Polynomial.C c * M.1 + w, hinv_mon M⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ?_⟩,
              Subtype.ext hrt⟩
            change hstar < (sqfullPartK ((Polynomial.C c * M.1 + w) + w)).natDegree ∨
              D₀ < (j0SmoothSqfK j₀ ((Polynomial.C c * M.1 + w) + w)).natDegree ∨
              (∃ P ∈ irredSuppK ((Polynomial.C c * M.1 + w) + w), aTop ≤ P.natDegree ∧ P.natDegree ≤ bTop) ∨
              (∃ P ∈ irredSuppK ((Polynomial.C c * M.1 + w) + w), aMid ≤ P.natDegree ∧ P.natDegree ≤ bMid)
            have hC_eq : (Polynomial.C c * M.1 + w) + w = Polynomial.C c * M.1 := by
              rw [add_assoc, add_self_polyK, add_zero]
            rw [hC_eq, sqfullPartK_C_mul hc, j0SmoothSqfK_C_mul hc, irredSuppK_C_mul hc]
            exact hrest
        rw [hcard_eq]; exact hmonic_base
  have hcov : (Finset.univ : Finset (MonicDegK K m)).filter
      (fun F => ∃ w ∈ U, isBadPolyDegDropBandsK j₀ hstar D₀ aTop bTop aMid bMid (m - κ) (F.1 + w)) ⊆
      U.biUnion (fun w => (Finset.univ : Finset (MonicDegK K m)).filter
        (fun F => isBadPolyDegDropBandsK j₀ hstar D₀ aTop bTop aMid bMid (m - κ) (F.1 + w))) := by
    intro F hF
    obtain ⟨w, hw, hbad⟩ := (Finset.mem_filter.mp hF).2
    exact Finset.mem_biUnion.mpr ⟨w, hw, Finset.mem_filter.mpr ⟨Finset.mem_univ F, hbad⟩⟩
  have hnat : ((Finset.univ : Finset (MonicDegK K m)).filter
      (fun F => ∃ w ∈ U, isBadPolyDegDropBandsK j₀ hstar D₀ aTop bTop aMid bMid (m - κ) (F.1 + w))).card ≤
      ∑ w ∈ U, ((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F => isBadPolyDegDropBandsK j₀ hstar D₀ aTop bTop aMid bMid (m - κ) (F.1 + w))).card :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  calc _ ≤ ((∑ w ∈ U, (((Finset.univ : Finset (MonicDegK K m)).filter
            (fun F => isBadPolyDegDropBandsK j₀ hstar D₀ aTop bTop aMid bMid (m - κ) (F.1 + w))).card : ℝ))) /
            (qK K : ℝ) ^ m := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hnat
    _ = ∑ w ∈ U, (((Finset.univ : Finset (MonicDegK K m)).filter
          (fun F => isBadPolyDegDropBandsK j₀ hstar D₀ aTop bTop aMid bMid (m - κ) (F.1 + w))).card : ℝ) /
          (qK K : ℝ) ^ m := Finset.sum_div _ _ _
    _ ≤ ∑ _w ∈ U, B_rhs := Finset.sum_le_sum hper
    _ = (U.card : ℝ) * B_rhs := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ## §2. Boundary-Degree Bad-Set Densities & 2×2 Quadrant Assembly -/

private theorem one_le_log_of_three_le_30e {m : ℕ} (hm : 3 ≤ m) : (1 : ℝ) ≤ Real.log (m : ℝ) := by
  have hexp : Real.exp 1 ≤ (m : ℝ) := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h2 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have := Real.log_le_log (Real.exp_pos 1) hexp
  rwa [Real.log_exp] at this

private noncomputable def degLeBadDensityConstK (K : Type*) [Field K] [Fintype K] [CharP K 2] (L : ℕ) : ℝ :=
  let Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
  let Cband : ℝ := 2 * (4 / Real.log (qK K : ℝ) + 1) +
    ((vdcExpThreshold (4 * L) 4 : ℝ) / Real.log (qK K : ℝ) + 1) + 4
  (L : ℝ) * ((qK K : ℝ) + Csqf + 1 + 10 * Cband) + (L : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 3)

private theorem degLeBadDensityConstK_pos {L : ℕ} (hL : 1 ≤ L) : 0 < degLeBadDensityConstK K L := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  unfold degLeBadDensityConstK; dsimp only; positivity

private theorem deg_le_exp2_bad_densities_even_le {L m : ℕ} {h : Fin L → K[X]} (hL : 1 ≤ L)
    (P : UnifExp2LargeMParams K L m)
    (hdeg : ∀ j : Fin L, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree < m) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    let Cδ := degLeBadDensityConstK K L
    ((((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun F₁ => isBadRowEvenUnifK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card : ℝ) /
        (qK K : ℝ) ^ m ≤ Cδ * Real.log (m : ℝ) / (m : ℝ)) ∧
    ((((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₀ => isBadColEvenDegLeK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card : ℝ) /
        (qK K : ℝ) ^ m ≤ Cδ * Real.log (m : ℝ) / (m : ℝ)) := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  intro Cδ
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := hqgt1.le
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by have := P.hm49; omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by have := P.hm49; omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le_30e (by have := P.hm49; omega)
  have h1m_le : 1 / (m : ℝ) ≤ Real.log (m : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right hlog1 hm_pos.le
  have h1m2_le : 1 / (m : ℝ) ^ 2 ≤ Real.log (m : ℝ) / (m : ℝ) :=
    (one_div_le_one_div_of_le hm_pos (by nlinarith)).trans h1m_le
  have h1m4_le : 1 / (m : ℝ) ^ 4 ≤ Real.log (m : ℝ) / (m : ℝ) :=
    (one_div_le_one_div_of_le hm_pos (le_self_pow₀ hm1R (by norm_num : 4 ≠ 0))).trans h1m_le
  have hm_mul_inv : ∀ E : ℕ, 2 ≤ E → (m : ℝ) * (m : ℝ) ^ (-(E : ℤ)) ≤ Real.log (m : ℝ) / (m : ℝ) := fun E hE => by
    rw [zpow_neg, zpow_natCast]
    have hpow : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ E := pow_le_pow_right₀ hm1R hE
    have h1 : (m : ℝ) * ((m : ℝ) ^ E)⁻¹ ≤ (m : ℝ) * ((m : ℝ) ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hm_pos 2) hpow) hm_pos.le
    have h2 : (m : ℝ) * ((m : ℝ) ^ 2)⁻¹ = 1 / (m : ℝ) := by field_simp [hm_pos.ne']
    linarith
  have hE1_ge2 : 2 ≤ vdcExpThreshold (2 * L) 3 := by unfold vdcExpThreshold; omega
  have hE2_ge2 : 2 ≤ vdcExpThreshold (4 * L) 4 := by unfold vdcExpThreshold; omega
  have hE1_le_E2 : (vdcExpThreshold (2 * L) 3 : ℝ) ≤ (vdcExpThreshold (4 * L) 4 : ℝ) := by
    exact_mod_cast (show vdcExpThreshold (2 * L) 3 ≤ vdcExpThreshold (4 * L) 4 by
      unfold vdcExpThreshold
      have hpow : 2 ^ (3 * (2 * L) + 1) ≤ 2 ^ (3 * (4 * L) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
  set Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
  set Cband : ℝ := 2 * (4 / Real.log (qK K : ℝ) + 1) +
    ((vdcExpThreshold (4 * L) 4 : ℝ) / Real.log (qK K : ℝ) + 1) + 4
  have hCband_pos : 0 < Cband := by dsimp only [Cband]; positivity
  have h2κj1_le : (2 * P.κ₀ + P.j₁ + 4 : ℝ) ≤ Cband * Real.log (m : ℝ) := by
    have h1 := P.hκ_log; have h2 := P.hj1_log
    have h3 : ((vdcExpThreshold (2 * L) 3 : ℝ) / Real.log (qK K : ℝ) + 1) ≤
        ((vdcExpThreshold (4 * L) 4 : ℝ) / Real.log (qK K : ℝ) + 1) := add_le_add (div_le_div_of_nonneg_right hE1_le_E2 hlogq.le) le_rfl
    dsimp only [Cband]; nlinarith
  have h2κj2_le : (2 * P.κ₀ + P.j₂ + 4 : ℝ) ≤ Cband * Real.log (m : ℝ) := by
    have h1 := P.hκ_log; have h2 := P.hj2_log; dsimp only [Cband]; nlinarith
  have hα1_pos : (0 : ℝ) < 1 / (2 * (vdcExpThreshold (2 * L) 3 : ℝ)) := by
    have : 1 ≤ vdcExpThreshold (2 * L) 3 := by unfold vdcExpThreshold; omega
    positivity
  have hα2_pos : (0 : ℝ) < 1 / (2 * (vdcExpThreshold (4 * L) 4 : ℝ)) := by
    have : 1 ≤ vdcExpThreshold (4 * L) 4 := by unfold vdcExpThreshold; omega
    positivity
  have hband_div : ∀ (num den : ℕ), (num : ℝ) ≤ Cband * Real.log (m : ℝ) → m ≤ 5 * den → 1 ≤ den →
      (num : ℝ) / (den : ℝ) ≤ 5 * Cband * Real.log (m : ℝ) / (m : ℝ) := fun num den hnum hden hden1 => by
    have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast (by omega : 0 < den)
    rw [div_le_div_iff₀ hden_pos hm_pos]
    have hdenR : (m : ℝ) ≤ 5 * (den : ℝ) := by exact_mod_cast hden
    calc (num : ℝ) * (m : ℝ) ≤ (Cband * Real.log (m : ℝ)) * (5 * (den : ℝ)) :=
          mul_le_mul hnum hdenR hm_pos.le (by positivity)
      _ = 5 * Cband * Real.log (m : ℝ) * (den : ℝ) := by ring
  have hsqf_term : Csqf * (qK K : ℝ) ^ (-(P.hstar : ℝ) / 2) ≤ Csqf * Real.log (m : ℝ) / (m : ℝ) := by
    calc Csqf * (qK K : ℝ) ^ (-(P.hstar : ℝ) / 2) ≤ Csqf * (1 / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left P.hqhst (sq_nonneg _)
      _ ≤ Csqf * (Real.log (m : ℝ) / (m : ℝ)) := mul_le_mul_of_nonneg_left h1m2_le (sq_nonneg _)
      _ = Csqf * Real.log (m : ℝ) / (m : ℝ) := by ring
  have hdeg_le : ∀ j : Fin L, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree ≤ m :=
    fun j => ⟨(hdeg j).1, le_of_lt (hdeg j).2⟩
  have hE1 := P.hK1_le; have hE2 := P.hK2_le; have hm49 := P.hm49
  have hκ1 := P.hκ1; have hj1 := P.hj1_1; have hj2 := P.hj2_1
  constructor
  · -- Even Row
    have hsplit : (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun F₁ => isBadRowEvenUnifK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
        (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
          (fun F₁ => isBadShiftsDegLTK (fibreShiftsK h) m P.κ₀ P.j₁ P.hstar P.D₀1
            (m - (2 * P.κ₀ + P.j₁)) m ((m - (2 * P.κ₀ + P.j₁)) / 2) ((m + 1) / 2) F₁.1)).card : ℝ) / (qK K : ℝ) ^ m +
        (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
          (fun F₁ => HasLargeBadShiftPrimeStep1K h P.j₁ F₁.1)).card : ℝ) / (qK K : ℝ) ^ m := by
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hnat : ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
          (fun F₁ => isBadRowEvenUnifK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card ≤
          ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
            (fun F₁ => isBadShiftsDegLTK (fibreShiftsK h) m P.κ₀ P.j₁ P.hstar P.D₀1
              (m - (2 * P.κ₀ + P.j₁)) m ((m - (2 * P.κ₀ + P.j₁)) / 2) ((m + 1) / 2) F₁.1)).card +
          ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
            (fun F₁ => HasLargeBadShiftPrimeStep1K h P.j₁ F₁.1)).card := by
        refine (Finset.card_le_card (fun x hx => ?_)).trans (Finset.card_union_le _ _)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hx
      exact_mod_cast hnat
    have hpart1 : (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun F₁ => isBadShiftsDegLTK (fibreShiftsK h) m P.κ₀ P.j₁ P.hstar P.D₀1
          (m - (2 * P.κ₀ + P.j₁)) m ((m - (2 * P.κ₀ + P.j₁)) / 2) ((m + 1) / 2) F₁.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
        (L : ℝ) * ((qK K : ℝ) + Csqf + 1 + 10 * Cband) * Real.log (m : ℝ) / (m : ℝ) := by
      have hd := density_isBadShiftsDegLTK (K := K) (D := m) (κ₀ := P.κ₀) (j₀ := P.j₁)
        (hstar := P.hstar) (D₀ := P.D₀1) (aTop := m - (2 * P.κ₀ + P.j₁)) (bTop := m)
        (aMid := (m - (2 * P.κ₀ + P.j₁)) / 2) (bMid := (m + 1) / 2) (U := fibreShiftsK h)
        (by omega) (fun v hv => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact (hdeg j).2)
        (by omega) (by omega) hα1_pos
      have htop_eq : (m + 1 - (m - (2 * P.κ₀ + P.j₁)) : ℕ) = 2 * P.κ₀ + P.j₁ + 1 := by omega
      rw [htop_eq] at hd
      have htop := hband_div (2 * P.κ₀ + P.j₁ + 1) (m - (2 * P.κ₀ + P.j₁)) (by push_cast; linarith) (by omega) (by omega)
      have hmid := hband_div ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₁)) / 2) ((m - (2 * P.κ₀ + P.j₁)) / 2)
        (by have : ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₁)) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₁ + 4 := by omega
            have hR : (((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₁)) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₁ + 4 : ℝ) := by exact_mod_cast this
            linarith) (by omega) (by omega)
      have hκt : (qK K : ℝ) ^ (-(P.κ₀ : ℤ)) ≤ (qK K : ℝ) * Real.log (m : ℝ) / (m : ℝ) := by
        calc (qK K : ℝ) ^ (-(P.κ₀ : ℤ)) ≤ 1 * (Real.log (m : ℝ) / (m : ℝ)) := by
              rw [one_mul]; exact P.hqκ.trans h1m4_le
          _ ≤ (qK K : ℝ) * (Real.log (m : ℝ) / (m : ℝ)) := mul_le_mul_of_nonneg_right hqge1 (by positivity)
          _ = (qK K : ℝ) * Real.log (m : ℝ) / (m : ℝ) := by ring
      have hrkt := P.hrk1.trans h1m_le
      have hUle : ((fibreShiftsK h).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast fibreShiftsK_card_le h
      refine hd.trans ?_
      calc _ ≤ (L : ℝ) * ((qK K : ℝ) * Real.log (m : ℝ) / (m : ℝ) + Csqf * Real.log (m : ℝ) / (m : ℝ) +
              Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ) +
              5 * Cband * Real.log (m : ℝ) / (m : ℝ)) :=
            mul_le_mul hUle (by linarith [hsqf_term, hκt, hrkt, htop, hmid]) (by positivity) (by positivity)
        _ = _ := by ring
    have hpart2 : (((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun F₁ => HasLargeBadShiftPrimeStep1K h P.j₁ F₁.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
        ((L : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 3)) * Real.log (m : ℝ) / (m : ℝ) := by
      have hd := density_exists_large_dvd_degreeLT (K := K) (D := m) (j₀ := P.j₁)
        (U := fibreShiftsK h) (B := badShiftPolyK h) (badShiftPolyK_monic h)
        (fun v hv => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact (hdeg j).2)
      have hUle : ((fibreShiftsK h).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast fibreShiftsK_card_le h
      have hBle : ((badShiftPolyK h).natDegree : ℝ) ≤ ((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ) := by
        exact_mod_cast badShiftPolyK_natDegree_le_of_deg_le hdeg_le
      have h1 : ((fibreShiftsK h).card : ℝ) * ((badShiftPolyK h).natDegree : ℝ) * (qK K : ℝ) ^ (-(P.j₁ : ℤ)) ≤
          (L : ℝ) * (((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ)) * (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ)) :=
        mul_le_mul (mul_le_mul hUle hBle (Nat.cast_nonneg _) (Nat.cast_nonneg _)) P.hqj1 (by positivity) (by positivity)
      have hcard_eq : ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
          (fun F₁ => HasLargeBadShiftPrimeStep1K h P.j₁ F₁.1)).card =
          ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
            (fun F => ∃ v ∈ fibreShiftsK h, ∃ P' ∈ irredSuppK (F.1 + v), P.j₁ < P'.natDegree ∧ P' ∣ badShiftPolyK h)).card := by
        congr 1; ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      rw [hcard_eq]
      refine hd.trans (h1.trans ?_)
      rw [show (L : ℝ) * (((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ)) * (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ)) =
          ((L : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 3)) * ((m : ℝ) * (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ))) by ring]
      exact (mul_le_mul_of_nonneg_left (hm_mul_inv _ hE1_ge2) (by positivity)).trans_eq (by ring)
    exact hsplit.trans ((add_le_add hpart1 hpart2).trans_eq (by dsimp only [Cδ, degLeBadDensityConstK, Csqf, Cband]; ring))
  · -- Even Col
    have hsplit : (((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₀ => isBadColEvenDegLeK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
        (((Finset.univ : Finset (MonicDegK K m)).filter
          (fun F₀ => ∃ u ∈ uShiftsK h, isBadPolyDegDropBandsK P.j₂ P.hstar P.D₀2
            (m - (2 * P.κ₀ + P.j₂)) m ((m - (2 * P.κ₀ + P.j₂)) / 2) ((m + 1) / 2) (m - (P.κ₀ - 1)) (F₀.1 + u))).card : ℝ) / (qK K : ℝ) ^ m +
        (((Finset.univ : Finset (MonicDegK K m)).filter
          (fun F₀ => HasLargeBadShiftPrimeStep2K h P.j₂ F₀.1)).card : ℝ) / (qK K : ℝ) ^ m := by
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hnat : ((Finset.univ : Finset (MonicDegK K m)).filter
          (fun F₀ => isBadColEvenDegLeK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card ≤
          ((Finset.univ : Finset (MonicDegK K m)).filter
            (fun F₀ => ∃ u ∈ uShiftsK h, isBadPolyDegDropBandsK P.j₂ P.hstar P.D₀2
              (m - (2 * P.κ₀ + P.j₂)) m ((m - (2 * P.κ₀ + P.j₂)) / 2) ((m + 1) / 2) (m - (P.κ₀ - 1)) (F₀.1 + u))).card +
          ((Finset.univ : Finset (MonicDegK K m)).filter
            (fun F₀ => HasLargeBadShiftPrimeStep2K h P.j₂ F₀.1)).card := by
        refine (Finset.card_le_card (fun x hx => ?_)).trans (Finset.card_union_le _ _)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hx
      exact_mod_cast hnat
    have hpart1 : (((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₀ => ∃ u ∈ uShiftsK h, isBadPolyDegDropBandsK P.j₂ P.hstar P.D₀2
          (m - (2 * P.κ₀ + P.j₂)) m ((m - (2 * P.κ₀ + P.j₂)) / 2) ((m + 1) / 2) (m - (P.κ₀ - 1)) (F₀.1 + u))).card : ℝ) / (qK K : ℝ) ^ m ≤
        (L : ℝ) * ((qK K : ℝ) + Csqf + 1 + 10 * Cband) * Real.log (m : ℝ) / (m : ℝ) := by
      have hd := density_isBadShiftsMonicDegLeK (K := K) (m := m) (κ := P.κ₀ - 1) (j₀ := P.j₂)
        (hstar := P.hstar) (D₀ := P.D₀2) (aTop := m - (2 * P.κ₀ + P.j₂)) (bTop := m)
        (aMid := (m - (2 * P.κ₀ + P.j₂)) / 2) (bMid := (m + 1) / 2) (U := uShiftsK h)
        (by omega) (fun u hu => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; exact (hdeg j).1)
        (by omega) (by omega) hα2_pos
      have htop_eq : (m + 1 - (m - (2 * P.κ₀ + P.j₂)) : ℕ) = 2 * P.κ₀ + P.j₂ + 1 := by omega
      rw [htop_eq] at hd
      have htop := hband_div (2 * P.κ₀ + P.j₂ + 1) (m - (2 * P.κ₀ + P.j₂)) (by push_cast; linarith) (by omega) (by omega)
      have hmid := hband_div ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₂)) / 2) ((m - (2 * P.κ₀ + P.j₂)) / 2)
        (by have : ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₂)) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₂ + 4 := by omega
            have hR : (((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₂)) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₂ + 4 : ℝ) := by exact_mod_cast this
            linarith) (by omega) (by omega)
      have hκ_pred : (qK K : ℝ) ^ (-((P.κ₀ - 1 : ℕ) : ℤ)) ≤ (qK K : ℝ) * Real.log (m : ℝ) / (m : ℝ) := by
        have h1 : (-((P.κ₀ - 1 : ℕ) : ℤ)) = 1 + (-(P.κ₀ : ℤ)) := by omega
        rw [h1, zpow_add₀ hqpos.ne', zpow_one]
        calc (qK K : ℝ) * (qK K : ℝ) ^ (-(P.κ₀ : ℤ))
            ≤ (qK K : ℝ) * (1 / (m : ℝ) ^ 4) := mul_le_mul_of_nonneg_left P.hqκ hqpos.le
          _ ≤ (qK K : ℝ) * (Real.log (m : ℝ) / (m : ℝ)) := mul_le_mul_of_nonneg_left h1m4_le hqpos.le
          _ = (qK K : ℝ) * Real.log (m : ℝ) / (m : ℝ) := by ring
      have hrkt := P.hrk2.trans h1m_le
      have hUle : ((uShiftsK h).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast uShiftsK_card_le h
      refine hd.trans ?_
      calc _ ≤ (L : ℝ) * ((qK K : ℝ) * Real.log (m : ℝ) / (m : ℝ) + Csqf * Real.log (m : ℝ) / (m : ℝ) +
              Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ) +
              5 * Cband * Real.log (m : ℝ) / (m : ℝ)) :=
            mul_le_mul hUle (by linarith [hsqf_term, hκ_pred, hrkt, htop, hmid]) (by positivity) (by positivity)
        _ = _ := by ring
    have hpart2 : (((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₀ => HasLargeBadShiftPrimeStep2K h P.j₂ F₀.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
        ((L : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 3)) * Real.log (m : ℝ) / (m : ℝ) := by
      have hd := density_exists_large_dvd_monic_deg_le (K := K) (d := m) (j₀ := P.j₂)
        (U := uShiftsK h) (B := tdualBadShiftPolyK h) (tdualBadShiftPolyK_monic h)
        (fun u hu => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; exact (hdeg j).1)
      have hUle : ((uShiftsK h).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast uShiftsK_card_le h
      have hBle : ((tdualBadShiftPolyK h).natDegree : ℝ) ≤ ((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ) := by
        exact_mod_cast tdualBadShiftPolyK_natDegree_le_of_deg_le hdeg_le
      have h1 : ((uShiftsK h).card : ℝ) * ((tdualBadShiftPolyK h).natDegree : ℝ) * (qK K : ℝ) ^ (-(P.j₂ : ℤ)) ≤
          (L : ℝ) * (((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ)) * (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ)) :=
        mul_le_mul (mul_le_mul hUle hBle (Nat.cast_nonneg _) (Nat.cast_nonneg _)) P.hqj2 (by positivity) (by positivity)
      have hcard_eq : ((Finset.univ : Finset (MonicDegK K m)).filter
          (fun F₀ => HasLargeBadShiftPrimeStep2K h P.j₂ F₀.1)).card =
          ((Finset.univ : Finset (MonicDegK K m)).filter
            (fun M => ∃ v ∈ uShiftsK h, ∃ P' ∈ irredSuppK (M.1 + v), P.j₂ < P'.natDegree ∧ P' ∣ tdualBadShiftPolyK h)).card := by
        congr 1; ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      rw [hcard_eq]
      refine hd.trans (h1.trans ?_)
      rw [show (L : ℝ) * (((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ)) * (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ)) =
          ((L : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 3)) * ((m : ℝ) * (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ))) by ring]
      exact (mul_le_mul_of_nonneg_left (hm_mul_inv _ hE2_ge2) (by positivity)).trans_eq (by ring)
    exact hsplit.trans ((add_le_add hpart1 hpart2).trans_eq (by dsimp only [Cδ, degLeBadDensityConstK, Csqf, Cband]; ring))

private theorem deg_le_exp2_bad_densities_odd_le {L m : ℕ} {h : Fin L → K[X]} (hL : 1 ≤ L)
    (P : UnifExp2LargeMParams K L m)
    (hdeg : ∀ j : Fin L, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree ≤ m) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    letI : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    let Cδ := degLeBadDensityConstK K L
    ((((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₁ => isBadRowOddDegLeK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card : ℝ) /
        (qK K : ℝ) ^ m ≤ Cδ * Real.log (m : ℝ) / (m : ℝ)) ∧
    ((((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
        (fun F₀ => isBadColOddUnifK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card : ℝ) /
        (qK K : ℝ) ^ (m + 1) ≤ Cδ * Real.log (m : ℝ) / (m : ℝ)) := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  intro Cδ
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := hqgt1.le
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by have := P.hm49; omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by have := P.hm49; omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le_30e (by have := P.hm49; omega)
  have h1m_le : 1 / (m : ℝ) ≤ Real.log (m : ℝ) / (m : ℝ) := div_le_div_of_nonneg_right hlog1 hm_pos.le
  have h1m2_le : 1 / (m : ℝ) ^ 2 ≤ Real.log (m : ℝ) / (m : ℝ) :=
    (one_div_le_one_div_of_le hm_pos (by nlinarith)).trans h1m_le
  have h1m4_le : 1 / (m : ℝ) ^ 4 ≤ Real.log (m : ℝ) / (m : ℝ) :=
    (one_div_le_one_div_of_le hm_pos (le_self_pow₀ hm1R (by norm_num : 4 ≠ 0))).trans h1m_le
  have hm_mul_inv : ∀ E : ℕ, 2 ≤ E → (m : ℝ) * (m : ℝ) ^ (-(E : ℤ)) ≤ Real.log (m : ℝ) / (m : ℝ) := fun E hE => by
    rw [zpow_neg, zpow_natCast]
    have hpow : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ E := pow_le_pow_right₀ hm1R hE
    have h1 : (m : ℝ) * ((m : ℝ) ^ E)⁻¹ ≤ (m : ℝ) * ((m : ℝ) ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hm_pos 2) hpow) hm_pos.le
    have h2 : (m : ℝ) * ((m : ℝ) ^ 2)⁻¹ = 1 / (m : ℝ) := by field_simp [hm_pos.ne']
    linarith
  have hE1_ge2 : 2 ≤ vdcExpThreshold (2 * L) 3 := by unfold vdcExpThreshold; omega
  have hE2_ge2 : 2 ≤ vdcExpThreshold (4 * L) 4 := by unfold vdcExpThreshold; omega
  have hE1_le_E2 : (vdcExpThreshold (2 * L) 3 : ℝ) ≤ (vdcExpThreshold (4 * L) 4 : ℝ) := by
    exact_mod_cast (show vdcExpThreshold (2 * L) 3 ≤ vdcExpThreshold (4 * L) 4 by
      unfold vdcExpThreshold
      have hpow : 2 ^ (3 * (2 * L) + 1) ≤ 2 ^ (3 * (4 * L) + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
  set Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
  set Cband : ℝ := 2 * (4 / Real.log (qK K : ℝ) + 1) +
    ((vdcExpThreshold (4 * L) 4 : ℝ) / Real.log (qK K : ℝ) + 1) + 4
  have hCband_pos : 0 < Cband := by dsimp only [Cband]; positivity
  have h2κj1_le : (2 * P.κ₀ + P.j₁ + 4 : ℝ) ≤ Cband * Real.log (m : ℝ) := by
    have h1 := P.hκ_log; have h2 := P.hj1_log
    have h3 : ((vdcExpThreshold (2 * L) 3 : ℝ) / Real.log (qK K : ℝ) + 1) ≤
        ((vdcExpThreshold (4 * L) 4 : ℝ) / Real.log (qK K : ℝ) + 1) := add_le_add (div_le_div_of_nonneg_right hE1_le_E2 hlogq.le) le_rfl
    dsimp only [Cband]; nlinarith
  have h2κj2_le : (2 * P.κ₀ + P.j₂ + 4 : ℝ) ≤ Cband * Real.log (m : ℝ) := by
    have h1 := P.hκ_log; have h2 := P.hj2_log; dsimp only [Cband]; nlinarith
  have hα1_pos : (0 : ℝ) < 1 / (2 * (vdcExpThreshold (2 * L) 3 : ℝ)) := by
    have : 1 ≤ vdcExpThreshold (2 * L) 3 := by unfold vdcExpThreshold; omega
    positivity
  have hα2_pos : (0 : ℝ) < 1 / (2 * (vdcExpThreshold (4 * L) 4 : ℝ)) := by
    have : 1 ≤ vdcExpThreshold (4 * L) 4 := by unfold vdcExpThreshold; omega
    positivity
  have hband_div : ∀ (num den : ℕ), (num : ℝ) ≤ Cband * Real.log (m : ℝ) → m ≤ 5 * den → 1 ≤ den →
      (num : ℝ) / (den : ℝ) ≤ 5 * Cband * Real.log (m : ℝ) / (m : ℝ) := fun num den hnum hden hden1 => by
    have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast (by omega : 0 < den)
    rw [div_le_div_iff₀ hden_pos hm_pos]
    have hdenR : (m : ℝ) ≤ 5 * (den : ℝ) := by exact_mod_cast hden
    calc (num : ℝ) * (m : ℝ) ≤ (Cband * Real.log (m : ℝ)) * (5 * (den : ℝ)) :=
          mul_le_mul hnum hdenR hm_pos.le (by positivity)
      _ = 5 * Cband * Real.log (m : ℝ) * (den : ℝ) := by ring
  have hsqf_term : Csqf * (qK K : ℝ) ^ (-(P.hstar : ℝ) / 2) ≤ Csqf * Real.log (m : ℝ) / (m : ℝ) := by
    calc Csqf * (qK K : ℝ) ^ (-(P.hstar : ℝ) / 2) ≤ Csqf * (1 / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left P.hqhst (sq_nonneg _)
      _ ≤ Csqf * (Real.log (m : ℝ) / (m : ℝ)) := mul_le_mul_of_nonneg_left h1m2_le (sq_nonneg _)
      _ = Csqf * Real.log (m : ℝ) / (m : ℝ) := by ring
  have hκt : (qK K : ℝ) ^ (-(P.κ₀ : ℤ)) ≤ (qK K : ℝ) * Real.log (m : ℝ) / (m : ℝ) := by
    calc (qK K : ℝ) ^ (-(P.κ₀ : ℤ)) ≤ 1 * (Real.log (m : ℝ) / (m : ℝ)) := by
          rw [one_mul]; exact P.hqκ.trans h1m4_le
      _ ≤ (qK K : ℝ) * (Real.log (m : ℝ) / (m : ℝ)) := mul_le_mul_of_nonneg_right hqge1 (by positivity)
      _ = (qK K : ℝ) * Real.log (m : ℝ) / (m : ℝ) := by ring
  have hE1 := P.hK1_le; have hE2 := P.hK2_le; have hm49 := P.hm49
  have hκ1 := P.hκ1; have hj1 := P.hj1_1; have hj2 := P.hj2_1
  constructor
  · -- Odd Row
    have hsplit : (((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₁ => isBadRowOddDegLeK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
        (((Finset.univ : Finset (MonicDegK K m)).filter
          (fun F₁ => ∃ v ∈ fibreShiftsK h, isBadPolyDegDropBandsK P.j₁ P.hstar P.D₀1
            (m - (2 * P.κ₀ + P.j₁)) m ((m - (2 * P.κ₀ + P.j₁)) / 2) ((m + 1) / 2) (m - P.κ₀) (F₁.1 + v))).card : ℝ) / (qK K : ℝ) ^ m +
        (((Finset.univ : Finset (MonicDegK K m)).filter
          (fun F₁ => HasLargeBadShiftPrimeStep1K h P.j₁ F₁.1)).card : ℝ) / (qK K : ℝ) ^ m := by
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hnat : ((Finset.univ : Finset (MonicDegK K m)).filter
          (fun F₁ => isBadRowOddDegLeK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card ≤
          ((Finset.univ : Finset (MonicDegK K m)).filter
            (fun F₁ => ∃ v ∈ fibreShiftsK h, isBadPolyDegDropBandsK P.j₁ P.hstar P.D₀1
              (m - (2 * P.κ₀ + P.j₁)) m ((m - (2 * P.κ₀ + P.j₁)) / 2) ((m + 1) / 2) (m - P.κ₀) (F₁.1 + v))).card +
          ((Finset.univ : Finset (MonicDegK K m)).filter
            (fun F₁ => HasLargeBadShiftPrimeStep1K h P.j₁ F₁.1)).card := by
        refine (Finset.card_le_card (fun x hx => ?_)).trans (Finset.card_union_le _ _)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hx
      exact_mod_cast hnat
    have hpart1 : (((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₁ => ∃ v ∈ fibreShiftsK h, isBadPolyDegDropBandsK P.j₁ P.hstar P.D₀1
          (m - (2 * P.κ₀ + P.j₁)) m ((m - (2 * P.κ₀ + P.j₁)) / 2) ((m + 1) / 2) (m - P.κ₀) (F₁.1 + v))).card : ℝ) / (qK K : ℝ) ^ m ≤
        (L : ℝ) * ((qK K : ℝ) + Csqf + 1 + 10 * Cband) * Real.log (m : ℝ) / (m : ℝ) := by
      have hd := density_isBadShiftsMonicDegLeK (K := K) (m := m) (κ := P.κ₀) (j₀ := P.j₁)
        (hstar := P.hstar) (D₀ := P.D₀1) (aTop := m - (2 * P.κ₀ + P.j₁)) (bTop := m)
        (aMid := (m - (2 * P.κ₀ + P.j₁)) / 2) (bMid := (m + 1) / 2) (U := fibreShiftsK h)
        (by omega) (fun v hv => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact (hdeg j).2)
        (by omega) (by omega) hα1_pos
      have htop_eq : (m + 1 - (m - (2 * P.κ₀ + P.j₁)) : ℕ) = 2 * P.κ₀ + P.j₁ + 1 := by omega
      rw [htop_eq] at hd
      have htop := hband_div (2 * P.κ₀ + P.j₁ + 1) (m - (2 * P.κ₀ + P.j₁)) (by push_cast; linarith) (by omega) (by omega)
      have hmid := hband_div ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₁)) / 2) ((m - (2 * P.κ₀ + P.j₁)) / 2)
        (by have : ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₁)) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₁ + 4 := by omega
            have hR : (((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₁)) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₁ + 4 : ℝ) := by exact_mod_cast this
            linarith) (by omega) (by omega)
      have hrkt := P.hrk1.trans h1m_le
      have hUle : ((fibreShiftsK h).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast fibreShiftsK_card_le h
      refine hd.trans ?_
      calc _ ≤ (L : ℝ) * ((qK K : ℝ) * Real.log (m : ℝ) / (m : ℝ) + Csqf * Real.log (m : ℝ) / (m : ℝ) +
              Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ) +
              5 * Cband * Real.log (m : ℝ) / (m : ℝ)) :=
            mul_le_mul hUle (by linarith [hsqf_term, hκt, hrkt, htop, hmid]) (by positivity) (by positivity)
        _ = _ := by ring
    have hpart2 : (((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₁ => HasLargeBadShiftPrimeStep1K h P.j₁ F₁.1)).card : ℝ) / (qK K : ℝ) ^ m ≤
        ((L : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 3)) * Real.log (m : ℝ) / (m : ℝ) := by
      have hd := density_exists_large_dvd_monic_deg_le (K := K) (d := m) (j₀ := P.j₁)
        (U := fibreShiftsK h) (B := badShiftPolyK h) (badShiftPolyK_monic h)
        (fun v hv => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv; exact (hdeg j).2)
      have hUle : ((fibreShiftsK h).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast fibreShiftsK_card_le h
      have hBle : ((badShiftPolyK h).natDegree : ℝ) ≤ ((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ) := by
        exact_mod_cast badShiftPolyK_natDegree_le_of_deg_le hdeg
      have h1 : ((fibreShiftsK h).card : ℝ) * ((badShiftPolyK h).natDegree : ℝ) * (qK K : ℝ) ^ (-(P.j₁ : ℤ)) ≤
          (L : ℝ) * (((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ)) * (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ)) :=
        mul_le_mul (mul_le_mul hUle hBle (Nat.cast_nonneg _) (Nat.cast_nonneg _)) P.hqj1 (by positivity) (by positivity)
      have hcard_eq : ((Finset.univ : Finset (MonicDegK K m)).filter
          (fun F₁ => HasLargeBadShiftPrimeStep1K h P.j₁ F₁.1)).card =
          ((Finset.univ : Finset (MonicDegK K m)).filter
            (fun M => ∃ v ∈ fibreShiftsK h, ∃ P' ∈ irredSuppK (M.1 + v), P.j₁ < P'.natDegree ∧ P' ∣ badShiftPolyK h)).card := by
        congr 1; ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      rw [hcard_eq]
      refine hd.trans (h1.trans ?_)
      rw [show (L : ℝ) * (((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ)) * (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ)) =
          ((L : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 3)) * ((m : ℝ) * (m : ℝ) ^ (-(vdcExpThreshold (2 * L) 3 : ℤ))) by ring]
      exact (mul_le_mul_of_nonneg_left (hm_mul_inv _ hE1_ge2) (by positivity)).trans_eq (by ring)
    exact hsplit.trans ((add_le_add hpart1 hpart2).trans_eq (by dsimp only [Cδ, degLeBadDensityConstK, Csqf, Cband]; ring))
  · -- Odd Col
    have hsplit : (((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
        (fun F₀ => isBadColOddUnifK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card : ℝ) / (qK K : ℝ) ^ (m + 1) ≤
        (((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
          (fun F₀ => isBadShiftsDegLTK (uShiftsK h) (m + 1) P.κ₀ P.j₂ P.hstar P.D₀2
            (m - (2 * P.κ₀ + P.j₂)) (m + 1) ((m - (2 * P.κ₀ + P.j₂)) / 2) ((m + 1) / 2) F₀.1)).card : ℝ) / (qK K : ℝ) ^ (m + 1) +
        (((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
          (fun F₀ => HasLargeBadShiftPrimeStep2K h P.j₂ F₀.1)).card : ℝ) / (qK K : ℝ) ^ (m + 1) := by
      rw [← add_div]; refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hnat : ((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
          (fun F₀ => isBadColOddUnifK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card ≤
          ((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
            (fun F₀ => isBadShiftsDegLTK (uShiftsK h) (m + 1) P.κ₀ P.j₂ P.hstar P.D₀2
              (m - (2 * P.κ₀ + P.j₂)) (m + 1) ((m - (2 * P.κ₀ + P.j₂)) / 2) ((m + 1) / 2) F₀.1)).card +
          ((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
            (fun F₀ => HasLargeBadShiftPrimeStep2K h P.j₂ F₀.1)).card := by
        refine (Finset.card_le_card (fun x hx => ?_)).trans (Finset.card_union_le _ _)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hx
      exact_mod_cast hnat
    have hpart1 : (((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
        (fun F₀ => isBadShiftsDegLTK (uShiftsK h) (m + 1) P.κ₀ P.j₂ P.hstar P.D₀2
          (m - (2 * P.κ₀ + P.j₂)) (m + 1) ((m - (2 * P.κ₀ + P.j₂)) / 2) ((m + 1) / 2) F₀.1)).card : ℝ) / (qK K : ℝ) ^ (m + 1) ≤
        (L : ℝ) * ((qK K : ℝ) + Csqf + 1 + 10 * Cband) * Real.log (m : ℝ) / (m : ℝ) := by
      have hd := density_isBadShiftsDegLTK (K := K) (D := m + 1) (κ₀ := P.κ₀) (j₀ := P.j₂)
        (hstar := P.hstar) (D₀ := P.D₀2) (aTop := m - (2 * P.κ₀ + P.j₂)) (bTop := m + 1)
        (aMid := (m - (2 * P.κ₀ + P.j₂)) / 2) (bMid := (m + 1) / 2) (U := uShiftsK h)
        (by omega) (fun u hu => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; have := (hdeg j).1; omega)
        (by omega) (by omega) hα2_pos
      have htop_eq : ((m + 1) + 1 - (m - (2 * P.κ₀ + P.j₂)) : ℕ) = 2 * P.κ₀ + P.j₂ + 2 := by omega
      rw [htop_eq] at hd
      have htop := hband_div (2 * P.κ₀ + P.j₂ + 2) (m - (2 * P.κ₀ + P.j₂)) (by push_cast; linarith) (by omega) (by omega)
      have hmid := hband_div ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₂)) / 2) ((m - (2 * P.κ₀ + P.j₂)) / 2)
        (by have : ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₂)) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₂ + 4 := by omega
            have hR : (((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₂)) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₂ + 4 : ℝ) := by exact_mod_cast this
            linarith) (by omega) (by omega)
      have hrkt := P.hrk2.trans h1m_le
      have hUle : ((uShiftsK h).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast uShiftsK_card_le h
      refine hd.trans ?_
      calc _ ≤ (L : ℝ) * ((qK K : ℝ) * Real.log (m : ℝ) / (m : ℝ) + Csqf * Real.log (m : ℝ) / (m : ℝ) +
              Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ) +
              5 * Cband * Real.log (m : ℝ) / (m : ℝ)) :=
            mul_le_mul hUle (by linarith [hsqf_term, hκt, hrkt, htop, hmid]) (by positivity) (by positivity)
        _ = _ := by ring
    have hpart2 : (((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
        (fun F₀ => HasLargeBadShiftPrimeStep2K h P.j₂ F₀.1)).card : ℝ) / (qK K : ℝ) ^ (m + 1) ≤
        ((L : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 3)) * Real.log (m : ℝ) / (m : ℝ) := by
      have hd := density_exists_large_dvd_degreeLT (K := K) (D := m + 1) (j₀ := P.j₂)
        (U := uShiftsK h) (B := tdualBadShiftPolyK h) (tdualBadShiftPolyK_monic h)
        (fun u hu => by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; have := (hdeg j).1; omega)
      have hUle : ((uShiftsK h).card : ℝ) ≤ (L : ℝ) := by exact_mod_cast uShiftsK_card_le h
      have hBle : ((tdualBadShiftPolyK h).natDegree : ℝ) ≤ ((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ) := by
        exact_mod_cast tdualBadShiftPolyK_natDegree_le_of_deg_le hdeg
      have h1 : ((uShiftsK h).card : ℝ) * ((tdualBadShiftPolyK h).natDegree : ℝ) * (qK K : ℝ) ^ (-(P.j₂ : ℤ)) ≤
          (L : ℝ) * (((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ)) * (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ)) :=
        mul_le_mul (mul_le_mul hUle hBle (Nat.cast_nonneg _) (Nat.cast_nonneg _)) P.hqj2 (by positivity) (by positivity)
      have hcard_eq : ((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
          (fun F₀ => HasLargeBadShiftPrimeStep2K h P.j₂ F₀.1)).card =
          ((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
            (fun F => ∃ v ∈ uShiftsK h, ∃ P' ∈ irredSuppK (F.1 + v), P.j₂ < P'.natDegree ∧ P' ∣ tdualBadShiftPolyK h)).card := by
        congr 1; ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl
      rw [hcard_eq]
      refine hd.trans (h1.trans ?_)
      rw [show (L : ℝ) * (((L : ℝ) ^ 2 + (L : ℝ) ^ 3) * (m : ℝ)) * (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ)) =
          ((L : ℝ) * ((L : ℝ) ^ 2 + (L : ℝ) ^ 3)) * ((m : ℝ) * (m : ℝ) ^ (-(vdcExpThreshold (4 * L) 4 : ℤ))) by ring]
      exact (mul_le_mul_of_nonneg_left (hm_mul_inv _ hE2_ge2) (by positivity)).trans_eq (by ring)
    exact hsplit.trans ((add_le_add hpart1 hpart2).trans_eq (by dsimp only [Cδ, degLeBadDensityConstK, Csqf, Cband]; ring))

/-- Boundary-degree even (`n = 2m`) 2×2 quadrant assembly for large `m`, uniform over ALL
injective `h` with `∀ j, (h j).natDegree ≤ 2 * m` and ALL `HasANFDegLeTwoK Φ`. -/
theorem thm_exp2_deg_le_quad_anf_even_large_m_Fq {L : ℕ} (hL : 1 ≤ L) :
    ∃ M₀ : ℕ, 100 ≤ M₀ ∧ ∃ C > 0, ∀ m : ℕ, M₀ ≤ m →
      ∀ (h : Fin L → K[X]), Function.Injective h → (∀ j, (h j).natDegree ≤ 2 * m) →
      ∀ (Φ : K[X] → ZMod 2), HasANFDegLeTwoK Φ →
        evenFullSpacePhaseFibreL1K h m Φ ≤ C * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
  obtain ⟨M₀, hM0, hP_ex⟩ := exists_unif_exp2_large_m_params (K := K) hL
  set C₁ : ℝ := vdcPowConst (2 * L) L L
  set Cδ : ℝ := degLeBadDensityConstK K L
  set CL2 : ℝ := 2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)
  set C : ℝ := C₁ + Cδ ^ 2 + Real.sqrt (Cδ * CL2)
  have hCδ_pos : 0 < Cδ := degLeBadDensityConstK_pos hL
  have hC1_nn : 0 ≤ C₁ := by unfold C₁ vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hCL2_nn : 0 ≤ CL2 := by unfold CL2 vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hC_pos : 0 < C := by dsimp only [C]; have := Real.sqrt_nonneg (Cδ * CL2); nlinarith
  refine ⟨M₀, hM0, C, hC_pos, fun m hm h hh hdeg_h Φ hΦ => ?_⟩
  obtain ⟨P⟩ := hP_ex m hm
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le_30e (by omega)
  have hdeg : ∀ j : Fin L, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree < m :=
    fun j => splitK_natDegree_le_of_even (by omega) (hdeg_h j)
  set S₁ : Finset (Polynomial.degreeLT K m) := Finset.univ
  set S₀ : Finset (MonicDegK K m) := Finset.univ
  set E₁ := S₁.filter (fun F₁ => isBadRowEvenUnifK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)
  set E₀ := S₀.filter (fun F₀ => isBadColEvenDegLeK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)
  let M : Polynomial.degreeLT K m → MonicDegK K m → ℤ :=
    fun F₁ F₀ => (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
      signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))
  have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by dsimp only [S₁]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
  have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ m := by dsimp only [S₀]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
  have hS₁ne : S₁.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_degreeLTK]; exact pow_pos (qK_pos (K := K)) m)
  have hS₀ne : S₀.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_monicDegK]; exact pow_pos (qK_pos (K := K)) m)
  have hlhs_eq : evenFullSpacePhaseFibreL1K h m Φ =
      (∑ F₁ ∈ S₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) := by
    unfold evenFullSpacePhaseFibreL1K
    rw [hS₁card, hS₀card, ← Finset.sum_div, one_div_mul_eq_div, div_div]
    congr 1; refine Finset.sum_congr rfl (fun F₁ _ => ?_)
    unfold evenPhaseFibreSumK M; rw [Int.cast_sum]
  have hquad := quadrant_l1_le_of_good_and_l2 S₁ S₀ E₁ E₀ (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) hS₁ne hS₀ne M (fun F₁ _ F₀ _ => abs_prod_muK_mul_signZ2_le_one_30b _ _)
  have hQ₁ : (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤
      C₁ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    have hpt : ∀ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| / (qK K : ℝ) ^ m ≤ C₁ / (m : ℝ) ^ 3 := fun F₁ hF₁ => by
      have hg : ¬ isBadRowEvenUnifK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1 := fun hb =>
        (Finset.mem_sdiff.mp hF₁).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      have heq : |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| = (|evenPhaseFibreSumK h m Φ F₁.1| : ℝ) := by
        unfold evenPhaseFibreSumK M; rw [Int.cast_sum]
      rw [heq]
      exact good_row_even_deg_le_twisted_avg_le_pow (A := 3) (E_A := vdcExpThreshold (2 * L) 3) hh hL
        P.hκ1 P.hj1_1 P.hm_box48 hdeg P.hj1_1 le_rfl (by have := P.hK1_le; omega)
        (by unfold vdcExpThreshold; rw [show 3 * (2 * L) + 1 = 6 * L + 1 by ring]; omega)
        P.hR1 P.hpack1 P.hqj1 P.hqj1 P.hW16_1 P.hqmb16_1 hg hΦ
    have hcard : ((S₁ \ E₁).card : ℝ) ≤ (qK K : ℝ) ^ m := by
      have h1 := Finset.card_le_card (Finset.sdiff_subset (s := S₁) (t := E₁))
      rw [← hS₁card]; exact_mod_cast h1
    have hstep1 : (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤
        C₁ / (m : ℝ) ^ 3 := by
      rw [hS₁card, hS₀card]
      calc _ = (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| / (qK K : ℝ) ^ m) / (qK K : ℝ) ^ m := by
            rw [← Finset.sum_div, div_div]
        _ ≤ (∑ _F₁ ∈ S₁ \ E₁, C₁ / (m : ℝ) ^ 3) / (qK K : ℝ) ^ m :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (by positivity)
        _ = (((S₁ \ E₁).card : ℝ) / (qK K : ℝ) ^ m) * (C₁ / (m : ℝ) ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (C₁ / (m : ℝ) ^ 3) := mul_le_mul_of_nonneg_right ((div_le_one (pow_pos (qK_cast_pos (K := K)) m)).mpr hcard) (by positivity)
        _ = C₁ / (m : ℝ) ^ 3 := one_mul _
    refine hstep1.trans ?_
    rw [div_le_div_iff₀ (pow_pos hm_pos 3) (pow_pos hm_pos 2)]
    have hm_le : (m : ℝ) ^ 2 ≤ (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3 := by
      have h1 := mul_le_mul (one_le_pow₀ (n := 2) hlog1)
        (pow_le_pow_right₀ hm1R (by norm_num : 2 ≤ 3)) (sq_nonneg _) (by positivity)
      simpa only [one_mul] using h1
    calc C₁ * (m : ℝ) ^ 2 ≤ C₁ * ((Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hm_le hC1_nn
      _ = C₁ * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3 := by ring
  obtain ⟨hδ1, hδ0⟩ := deg_le_exp2_bad_densities_even_le hL P hdeg
  rw [← hS₁card] at hδ1; rw [← hS₀card] at hδ0
  have hB_L2 : (∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      CL2 / (m : ℝ) ^ 4 :=
    gram_l2_deg_le_twisted_even_le_pow (E₂ := vdcExpThreshold (4 * L) 4) hh hL P.hκ1 P.hj2_1 P.hm_box48 hdeg
      P.hj2_1 le_rfl (by have := P.hK2_le; omega)
      (by unfold vdcExpThreshold; rw [show 3 * (4 * L) + 1 = 12 * L + 1 by ring]; omega)
      P.hR2 P.hpack2 P.hqj2 P.hqj2 P.hqκ P.hW16_2 P.hqmb16_2 hΦ
  have hprod_le : ((E₁.card : ℝ) / (S₁.card : ℝ)) * ((E₀.card : ℝ) / (S₀.card : ℝ)) ≤
      Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    calc _ ≤ (Cδ * Real.log (m : ℝ) / (m : ℝ)) * (Cδ * Real.log (m : ℝ) / (m : ℝ)) :=
          mul_le_mul hδ1 hδ0 (by positivity) (by positivity)
      _ = Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by ring
  have hsqrt_le : Real.sqrt (((E₁.card : ℝ) / (S₁.card : ℝ)) *
      ((∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2))) ≤
      Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    have hinner : ((E₁.card : ℝ) / (S₁.card : ℝ)) *
        ((∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2)) ≤
        (Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) ^ 2 := by
      have h1 := mul_le_mul hδ1 hB_L2
        (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)) (by positivity)
      refine h1.trans ?_
      rw [show (Cδ * Real.log (m : ℝ) / (m : ℝ)) * (CL2 / (m : ℝ) ^ 4) =
          (Cδ * CL2) * (Real.log (m : ℝ) / (m : ℝ) ^ 5) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_pow, ← pow_mul, ← pow_mul, div_le_div_iff₀ (pow_pos hm_pos 5) (pow_pos hm_pos 4)]
      exact mul_le_mul (le_self_pow₀ hlog1 (by norm_num : 4 ≠ 0))
        (pow_le_pow_right₀ hm1R (by norm_num : 4 ≤ 5)) (by positivity) (by positivity)
    calc _ ≤ Real.sqrt ((Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) ^ 2) := Real.sqrt_le_sqrt hinner
      _ = Real.sqrt (Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by ring
  rw [hlhs_eq]
  calc _ ≤ C₁ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by linarith
    _ = C * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by dsimp only [C]; ring

/-- Boundary-degree odd (`n = 2m + 1`) 2×2 quadrant assembly for large `m`, uniform over ALL
injective `h` with `∀ j, (h j).natDegree ≤ 2 * m + 1` and ALL `HasANFDegLeTwoK Φ`. -/
theorem thm_exp2_deg_le_quad_anf_odd_large_m_Fq {L : ℕ} (hL : 1 ≤ L) :
    ∃ M₀ : ℕ, 100 ≤ M₀ ∧ ∃ C > 0, ∀ m : ℕ, M₀ ≤ m →
      ∀ (h : Fin L → K[X]), Function.Injective h → (∀ j, (h j).natDegree ≤ 2 * m + 1) →
      ∀ (Φ : K[X] → ZMod 2), HasANFDegLeTwoK Φ →
        oddFullSpacePhaseFibreL1K h m Φ ≤ C * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
  obtain ⟨M₀, hM0, hP_ex⟩ := exists_unif_exp2_large_m_params (K := K) hL
  set C₁ : ℝ := vdcPowConst (2 * L) L L
  set Cδ : ℝ := degLeBadDensityConstK K L
  set CL2 : ℝ := 2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)
  set C : ℝ := C₁ + Cδ ^ 2 + Real.sqrt (Cδ * CL2)
  have hCδ_pos : 0 < Cδ := degLeBadDensityConstK_pos hL
  have hC1_nn : 0 ≤ C₁ := by unfold C₁ vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hCL2_nn : 0 ≤ CL2 := by unfold CL2 vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hC_pos : 0 < C := by dsimp only [C]; have := Real.sqrt_nonneg (Cδ * CL2); nlinarith
  refine ⟨M₀, hM0, C, hC_pos, fun m hm h hh hdeg_h Φ hΦ => ?_⟩
  obtain ⟨P⟩ := hP_ex m hm
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le_30e (by omega)
  have hdeg : ∀ j : Fin L, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree ≤ m :=
    fun j => splitK_natDegree_le_of_odd (by omega) (hdeg_h j)
  set S₁ : Finset (MonicDegK K m) := Finset.univ
  set S₀ : Finset (Polynomial.degreeLT K (m + 1)) := Finset.univ
  set E₁ := S₁.filter (fun F₁ => isBadRowOddDegLeK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)
  set E₀ := S₀.filter (fun F₀ => isBadColOddUnifK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)
  let M : MonicDegK K m → Polynomial.degreeLT K (m + 1) → ℤ :=
    fun F₁ F₀ => (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
      signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))
  have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by dsimp only [S₁]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
  have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ (m + 1) := by dsimp only [S₀]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
  have hS₁ne : S₁.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_monicDegK]; exact pow_pos (qK_pos (K := K)) m)
  have hS₀ne : S₀.Nonempty := Finset.card_pos.mp (by rw [Finset.card_univ, card_degreeLTK]; exact pow_pos (qK_pos (K := K)) (m + 1))
  have hlhs_eq : oddFullSpacePhaseFibreL1K h m Φ =
      (∑ F₁ ∈ S₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) := by
    unfold oddFullSpacePhaseFibreL1K
    rw [hS₁card, hS₀card, ← Finset.sum_div, one_div_mul_eq_div, div_div, mul_comm ((qK K : ℝ) ^ (m + 1))]
    congr 1; refine Finset.sum_congr rfl (fun F₁ _ => ?_)
    unfold oddPhaseFibreSumK M; rw [Int.cast_sum]
  have hquad := quadrant_l1_le_of_good_and_l2 S₁ S₀ E₁ E₀ (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) hS₁ne hS₀ne M (fun F₁ _ F₀ _ => abs_prod_muK_mul_signZ2_le_one_30b _ _)
  have hQ₁ : (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤
      C₁ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    have hpt : ∀ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| / (qK K : ℝ) ^ (m + 1) ≤ C₁ / (m : ℝ) ^ 3 :=
      fun F₁ hF₁ => by
        have hg : ¬ isBadRowOddDegLeK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1 := fun hb =>
          (Finset.mem_sdiff.mp hF₁).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        have heq : |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| = (|oddPhaseFibreSumK h m Φ F₁.1| : ℝ) := by
          unfold oddPhaseFibreSumK M; rw [Int.cast_sum]
        rw [heq]
        exact good_row_odd_deg_le_twisted_avg_le_pow (A := 3) (E_A := vdcExpThreshold (2 * L) 3) hh hL
          P.hκ1 P.hj1_1 P.hm_box48 hdeg P.hj1_1 le_rfl (by have := P.hK1_le; omega)
          (by unfold vdcExpThreshold; rw [show 3 * (2 * L) + 1 = 6 * L + 1 by ring]; omega)
          P.hR1 P.hpack1 P.hqj1 P.hqj1 P.hW16_1 P.hqmb16_1 hg hΦ
    have hcard : ((S₁ \ E₁).card : ℝ) ≤ (qK K : ℝ) ^ m := by
      have h1 := Finset.card_le_card (Finset.sdiff_subset (s := S₁) (t := E₁))
      rw [← hS₁card]; exact_mod_cast h1
    have hstep1 : (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤
        C₁ / (m : ℝ) ^ 3 := by
      rw [hS₁card, hS₀card]
      calc _ = (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| / (qK K : ℝ) ^ (m + 1)) / (qK K : ℝ) ^ m := by
            rw [← Finset.sum_div, div_div, mul_comm]
        _ ≤ (∑ _F₁ ∈ S₁ \ E₁, C₁ / (m : ℝ) ^ 3) / (qK K : ℝ) ^ m :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (by positivity)
        _ = (((S₁ \ E₁).card : ℝ) / (qK K : ℝ) ^ m) * (C₁ / (m : ℝ) ^ 3) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (C₁ / (m : ℝ) ^ 3) := mul_le_mul_of_nonneg_right ((div_le_one (pow_pos (qK_cast_pos (K := K)) m)).mpr hcard) (by positivity)
        _ = C₁ / (m : ℝ) ^ 3 := one_mul _
    refine hstep1.trans ?_
    rw [div_le_div_iff₀ (pow_pos hm_pos 3) (pow_pos hm_pos 2)]
    have hm_le : (m : ℝ) ^ 2 ≤ (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3 := by
      have h1 := mul_le_mul (one_le_pow₀ (n := 2) hlog1)
        (pow_le_pow_right₀ hm1R (by norm_num : 2 ≤ 3)) (sq_nonneg _) (by positivity)
      simpa only [one_mul] using h1
    calc C₁ * (m : ℝ) ^ 2 ≤ C₁ * ((Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hm_le hC1_nn
      _ = C₁ * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3 := by ring
  obtain ⟨hδ1, hδ0⟩ := deg_le_exp2_bad_densities_odd_le hL P hdeg
  rw [← hS₁card] at hδ1; rw [← hS₀card] at hδ0
  have hB_L2 : (∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      CL2 / (m : ℝ) ^ 4 :=
    gram_l2_deg_le_twisted_odd_le_pow (E₂ := vdcExpThreshold (4 * L) 4) hh hL P.hκ1 P.hj2_1 P.hm_box48 hdeg
      P.hj2_1 le_rfl (by have := P.hK2_le; omega)
      (by unfold vdcExpThreshold; rw [show 3 * (4 * L) + 1 = 12 * L + 1 by ring]; omega)
      P.hR2 P.hpack2 P.hqj2 P.hqj2 P.hqκ P.hW16_2 P.hqmb16_2 hΦ
  have hprod_le : ((E₁.card : ℝ) / (S₁.card : ℝ)) * ((E₀.card : ℝ) / (S₀.card : ℝ)) ≤
      Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    calc _ ≤ (Cδ * Real.log (m : ℝ) / (m : ℝ)) * (Cδ * Real.log (m : ℝ) / (m : ℝ)) :=
          mul_le_mul hδ1 hδ0 (by positivity) (by positivity)
      _ = Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by ring
  have hsqrt_le : Real.sqrt (((E₁.card : ℝ) / (S₁.card : ℝ)) *
      ((∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2))) ≤
      Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
    have hinner : ((E₁.card : ℝ) / (S₁.card : ℝ)) *
        ((∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2)) ≤
        (Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) ^ 2 := by
      have h1 := mul_le_mul hδ1 hB_L2
        (div_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)) (by positivity)
      refine h1.trans ?_
      rw [show (Cδ * Real.log (m : ℝ) / (m : ℝ)) * (CL2 / (m : ℝ) ^ 4) =
          (Cδ * CL2) * (Real.log (m : ℝ) / (m : ℝ) ^ 5) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_pow, ← pow_mul, ← pow_mul, div_le_div_iff₀ (pow_pos hm_pos 5) (pow_pos hm_pos 4)]
      exact mul_le_mul (le_self_pow₀ hlog1 (by norm_num : 4 ≠ 0))
        (pow_le_pow_right₀ hm1R (by norm_num : 4 ≤ 5)) (by positivity) (by positivity)
    calc _ ≤ Real.sqrt ((Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) ^ 2) := Real.sqrt_le_sqrt hinner
      _ = Real.sqrt (Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by ring
  rw [hlhs_eq]
  calc _ ≤ C₁ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by linarith
    _ = C * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by dsimp only [C]; ring

/-! ## §3. Headline Boundary-Degree Moving-Shift & Binary Goldbach Möbius Theorems -/

/-- **Uniform Moving-Shift Quadratic-ANF Fibrewise `L¹` Bound (`deg h_j ≤ n`)**:
uniform over all `n ≥ 2`, all injective `h : Fin L → K[X]` with `∀ j, (h j).natDegree ≤ n`,
and all quadratic-ANF `Φ : K[X] → ZMod 2`. -/
theorem thm_exp2_uniform_moving_shift_quad_anf_fibreL1_deg_le_Fq
    {L : ℕ} (hL : 1 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (h : Fin L → K[X]), Function.Injective h → (∀ j, (h j).natDegree ≤ n) →
      ∀ (Φ : K[X] → ZMod 2), HasANFDegLeTwoK Φ →
        fullSpacePhaseFibreL1K K h n Φ ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  obtain ⟨Me, _, Ce, _, hCe⟩ := thm_exp2_deg_le_quad_anf_even_large_m_Fq (K := K) hL
  obtain ⟨Mo, _, Co, _, hCo⟩ := thm_exp2_deg_le_quad_anf_odd_large_m_Fq (K := K) hL
  set M₀ := max Me Mo
  set N₀ := 2 * M₀ + 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_fin : ℝ := (N₀ : ℝ) ^ 2 / (Real.log 2) ^ 2
  set C : ℝ := 9 * (Ce + Co) + C_fin + 1
  have hC_pos : 0 < C := by dsimp only [C, C_fin]; positivity
  refine ⟨C, hC_pos, fun n hn h hh hdeg Φ hΦ => ?_⟩
  by_cases hn_small : n < N₀
  · have hle1 : fullSpacePhaseFibreL1K K h n Φ ≤ 1 := by
      unfold fullSpacePhaseFibreL1K; split_ifs
      · exact evenFullSpacePhaseFibreL1K_le_one h (n / 2) Φ
      · exact oddFullSpacePhaseFibreL1K_le_one h (n / 2) Φ
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_le : (n : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast le_of_lt hn_small
    have hlog_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have h1_le : 1 ≤ C_fin * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
      rw [le_div_iff₀ (pow_pos hn_pos 2), one_mul]
      have hsq_n : (n : ℝ) ^ 2 ≤ (N₀ : ℝ) ^ 2 := pow_le_pow_left₀ hn_pos.le hn_le 2
      have hsq_l : (Real.log 2) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ hlog2_pos.le hlog_ge 2
      dsimp only [C_fin]; rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hlog2_pos 2)]
      exact mul_le_mul hsq_n hsq_l (sq_nonneg _) (sq_nonneg _)
    have hCf_le : C_fin ≤ C := by dsimp only [C]; linarith
    exact hle1.trans (h1_le.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCf_le (sq_nonneg _)) (sq_nonneg _)))
  · push Not at hn_small
    set m := n / 2
    have hm_ge_Me : Me ≤ m := by omega
    have hm_ge_Mo : Mo ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogm_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m))
    have hlog_le : Real.log (m : ℝ) ≤ Real.log (n : ℝ) := Real.log_le_log hm_pos (by exact_mod_cast (by omega : m ≤ n))
    have hratio : (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 ≤ 9 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (pow_pos hm_pos 2) (pow_pos hn_pos 2)]
      have h1 : (Real.log (m : ℝ)) ^ 2 ≤ (Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ hlogm_nn hlog_le 2
      have h2 : (n : ℝ) ^ 2 ≤ 9 * (m : ℝ) ^ 2 := by
        have hn3m : (n : ℝ) ≤ 3 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * m)
        nlinarith
      calc (Real.log (m : ℝ)) ^ 2 * (n : ℝ) ^ 2
          ≤ (Real.log (n : ℝ)) ^ 2 * (9 * (m : ℝ) ^ 2) := mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)
        _ = 9 * (Real.log (n : ℝ)) ^ 2 * (m : ℝ) ^ 2 := by ring
    have hstep : fullSpacePhaseFibreL1K K h n Φ ≤ (Ce + Co) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) := by
      unfold fullSpacePhaseFibreL1K; split_ifs with hev
      · have h2m : 2 * m = n := by obtain ⟨k, hk⟩ := hev; dsimp only [m]; omega
        exact (hCe m hm_ge_Me h hh (fun j => by rw [h2m]; exact hdeg j) Φ hΦ).trans (by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      · have h2m1 : 2 * m + 1 = n := by
          rw [Nat.not_even_iff_odd] at hev; obtain ⟨k, hk⟩ := hev; dsimp only [m]; omega
        exact (hCo m hm_ge_Mo h hh (fun j => by rw [h2m1]; exact hdeg j) Φ hΦ).trans (by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    calc fullSpacePhaseFibreL1K K h n Φ
        ≤ (Ce + Co) * (9 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
          hstep.trans (mul_le_mul_of_nonneg_left hratio (by positivity))
      _ = 9 * (Ce + Co) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by ring
      _ ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by dsimp only [C, C_fin]; linarith [show (0 : ℝ) ≤ (N₀ : ℝ) ^ 2 / (Real.log 2) ^ 2 by positivity])
            (sq_nonneg _)) (sq_nonneg _)

/-- **Boundary-Degree (`N.natDegree = n`) Uniform Binary Goldbach Möbius Correlation at Exponent 2**:
for every finite char-2 field `K`, there exists `C = C(K) > 0` uniform over all `n ≥ 2` and all
`0 ≠ N ∈ K[X]` with `N.natDegree = n`. -/
theorem cor_exp2_binary_goldbach_mobius_deg_eq_Fq :
    letI : ∀ n, Fintype (MonicDegK K n) := fun n => fintypeMonicDegK K n
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n →
      ∀ (N : K[X]), N ≠ 0 → N.natDegree = n →
        |(1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, (muK F.1 * muK (F.1 + N) : ℝ)| ≤
          C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  let _ : ∀ n, Fintype (MonicDegK K n) := fun n => fintypeMonicDegK K n
  obtain ⟨C, hCpos, hC⟩ := thm_exp2_uniform_moving_shift_quad_anf_fibreL1_deg_le_Fq (K := K) (L := 2) (by decide)
  refine ⟨C, hCpos, fun n hn N hN0 hNdeg => ?_⟩
  have hinj : Function.Injective (![0, N] : Fin 2 → K[X]) := by
    intro i j hij; fin_cases i <;> fin_cases j
    · rfl
    · exact absurd (by simpa using hij : (0 : K[X]) = N).symm hN0
    · exact absurd (by simpa using hij : N = 0) hN0
    · rfl
  have hdeg : ∀ j : Fin 2, ((![0, N] : Fin 2 → K[X]) j).natDegree ≤ n := fun j => by
    fin_cases j
    · simp
    · simpa using le_of_eq hNdeg
  have hbound := (abs_fullSpacePhaseCorrK_le_fullSpacePhaseFibreL1K ![0, N] n (0 : K[X] →+ ZMod 2)).trans
    (hC n hn ![0, N] hinj hdeg (0 : K[X] →+ ZMod 2) (hasANFDegLeTwoK_of_addMonoidHom 0))
  have heq : (1 / (qK K : ℝ) ^ n) * ∑ F : MonicDegK K n, (muK F.1 * muK (F.1 + N) : ℝ) =
      fullSpacePhaseCorrK K ![0, N] n (0 : K[X] →+ ZMod 2) := by
    unfold fullSpacePhaseCorrK
    congr 1; rw [Int.cast_sum]
    refine Finset.sum_congr rfl (fun F _ => ?_)
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, add_zero,
      AddMonoidHom.zero_apply, signZ2_zero, mul_one, Int.cast_mul]
  rwa [heq]

end GeneralChar2Field

end GoldbachF2tExp2MovingShiftAux.Part30e
