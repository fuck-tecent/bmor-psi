import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleSplitModulus
import Conjectures.Goldbach.F2tExp2QuadAnfSarnak.Upstream.Part29dQuadrantExp2AssemblyFqSlice1
import Conjectures.Goldbach.F2tExp2QuadAnfSarnak.Upstream.Part30aGlobalWalshU2FqSlice2

/-
The good-row and good-pair packing arguments below are adapted from the MIT-licensed
fq-char2-full-chowla-collapse by HY Wang, nap, and its Part 29 contributors,
revision b4f8c270fa163ae518dabe01a7c7b3b7aed1f0e8, Parts 29c1 and 29d.
The additional factor in the period and variable Gram exponent are handled here.

MIT License

Copyright (c) 2026 CappuChira

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/


namespace LiouvilleStrongSplits

open Polynomial Finset
open Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A Char2Chowla.Part27a3B Char2Chowla.Part27b1A Char2Chowla.Part27b1
open Char2Chowla.Part27b2A Char2Chowla.Part27b2C Char2Chowla.Part27b2CS Char2Chowla.Part27b2D
open Char2Chowla.Part29a Char2Chowla.Part29b Char2Chowla.Part29c1 Char2Chowla.Part29d
open scoped Classical

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem good_odd_row {L A E_A m j₁ K_gap hstar D₀ : ℕ}
    {h : Fin L → K[X]} (D : K[X]) (hD : D.Monic) (hshort : D.natDegree ≤ j₁)
    (hL : 1 ≤ L) (hm48 : 48 ≤ m) (hmH : shiftMaxDegK h + 1 ≤ m)
    (hK1 : 1 ≤ K_gap) (hjK : j₁ ≤ K_gap) (hKm : K_gap ≤ m + 1)
    (hE : 2 * A * 2 ^ (6 * L + 1) + 1 ≤ E_A)
    (hR_sum : (badShiftPolyK h).natDegree + L * hstar + L * D₀ + 2 * D.natDegree ≤ (m + 1) / 6)
    (hpack_fit : (2 * L + 1) * j₁ ≤ m)
    (hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hW16 : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁)
    (hqmb16 : (qK K : ℝ) ^ (-(((m + 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    {F₁ : MonicDegK K m}
    (hgood : ¬ isBadRowOddK h m j₁ K_gap hstar D₀ F₁.1) :
    ∃ S S₀ : AdmissibleSplitK h F₁.1 (m+1) j₁, S.R = D^2*S₀.R ∧ S.Bs = S₀.Bs ∧ S.Qstar = S₀.Qstar ∧ D^2 ∣ S.R ∧ splitVdCRhsK S ≤ vdcPowConst (2*L) L L / (m:ℝ)^A := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hM_mon : ∀ v ∈ fibreShiftsK h, (F₁.1 + v).Monic ∧ (F₁.1 + v).natDegree = m := by
    intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have hvd : (split1K (h i)).natDegree < m := by have := (splitK_deg_le_shiftMaxDegK h i).2; omega
    have hlt : (split1K (h i)).degree < F₁.1.degree := by
      rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hvd)
    exact ⟨F₁.2.1.add_of_left hlt,
      by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hvd), F₁.2.2]⟩
  unfold isBadRowOddK isBadPolyBandsK at hgood; push Not at hgood
  have hsqf : ∀ v ∈ fibreShiftsK h, (sqfullPartK (F₁.1 + v)).natDegree ≤ hstar :=
    fun v hv => (hgood v hv).1
  have hsm : ∀ v ∈ fibreShiftsK h, (j0SmoothSqfK j₁ (F₁.1 + v)).natDegree ≤ D₀ :=
    fun v hv => (hgood v hv).2.1
  set S_lp := largePrimesK h F₁.1 j₁
  have hS_mon : ∀ P ∈ S_lp, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_pr : ∀ P ∈ S_lp, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_deg_le : ∀ P ∈ S_lp, P.natDegree ≤ m := fun P hP => by
    obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hP
    have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    rw [← (hM_mon v hv).2]
    exact Polynomial.natDegree_le_of_dvd ((mem_irredSuppK_iff (hM_mon v hv).1.ne_zero).mp hPsf).2.2
      (hM_mon v hv).1.ne_zero
  have hS_no_top : ∀ P ∈ S_lp, ¬ ((m + 1) - K_gap ≤ P.natDegree ∧ P.natDegree ≤ m) :=
    fun P hP ⟨h1, h2⟩ => by
      obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hP
      have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
      have := (hgood v hv).2.2.1 P hPsf h1; omega
  have hS_no_mid : ∀ P ∈ S_lp, ¬ (((m + 1) - K_gap) / 2 ≤ P.natDegree ∧ P.natDegree ≤ (m + 2) / 2) :=
    fun P hP ⟨h1, h2⟩ => by
      obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hP
      have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
      have := (hgood v hv).2.2.2 P hPsf h1; omega
  have hS_sum_ge : (m + 1 + 1) / 2 ≤ ∑ P ∈ S_lp, P.natDegree :=
    Char2Chowla.Part30a.largePrimesK_sum_ge_of_one_fibre_30 hL h hM_mon hsqf hsm (by
      have h1 : hstar ≤ L * hstar := Nat.le_mul_of_pos_left hstar hL
      have h2 : D₀ ≤ L * D₀ := Nat.le_mul_of_pos_left D₀ hL
      omega)
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := m + 1) (K_gap := K_gap) (m := m)
      (by omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₁ ≤ m + 1 :=
    rest_cap_of_no_top_K hjK hKm hS_deg_le hS_no_top
  let S := buildSplitOfTargetK h (fun v hv => (hM_mon v hv).1) hsqf hsm (by omega)
    hTsub hTge hTlt hT1 hrest_cap
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ L * m := Char2Chowla.Part30a.largePrimesK_sum_le_30 h hM_mon
  have ht_le : S.Bs.length ≤ 2 * L :=
    card_greedyBinPackK_le_two_mul_M hL hTsub (by omega) hS_mon hS_sum_le hTge (by
      have : m - (m + 1) = 0 := by omega
      rw [this, zero_add]; exact hpack_fit)
  have hsumB : (∑ r : Fin S.Bs.length, (irredSuppK (S.Bs[r.1])).card) ≤ L * m :=
    (sum_irredSuppK_greedyBinPackK_le hS_mon).trans hS_sum_le
  have hQirred : irredSuppK S.Qstar = T :=
    irredSuppK_prod_monic_primes T (fun P hP => ⟨hS_mon P (hTsub hP), hS_pr P (hTsub hP)⟩)
  have hQdeg : S.Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hωm : (irredSuppK S.Qstar).card ≤ L * m := by
    rw [hQirred]
    calc T.card = ∑ _P ∈ T, 1 := by simp
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP =>
            Irreducible.natDegree_pos (hS_pr P (hTsub hP)).irreducible)
      _ ≤ ∑ P ∈ S_lp, P.natDegree := Finset.sum_le_sum_of_subset hTsub
      _ ≤ L * m := hS_sum_le
  have hRp := (smallBadModK_props h (fun v hv => (hM_mon v hv).1) hsqf hsm).2.1
  have hdeg : (2*D.natDegree + S.R.natDegree) ≤ (m + 1) / 6 := by
    change 2*D.natDegree + (smallBadModK h F₁.1 j₁).natDegree ≤ _
    omega
  have hspace : 2*(2*D.natDegree + S.R.natDegree)+2 ≤ (m + 1) := by omega
  let Z := LiouvilleSplitModulus.row S hD hshort hspace
  have hRZ : Z.R.natDegree = 2*D.natDegree + S.R.natDegree :=
    (natDegree_mul (hD.pow 2).ne_zero S.hRm.ne_zero).trans (by rw [natDegree_pow])
  have hRgap : (m + 1) / 16 ≤ (m + 1) - 2 * Z.R.natDegree := by rw [hRZ]; omega
  have hRterm : (qK K : ℝ) ^ (-(((m + 1) - 2 * Z.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 hRgap)
  have hbr :
      ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ (m + 1) - S.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (48 ≤ m + 1 ∧ (m + 1) / 6 - 1 ≤ (m + 1) - S.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * (2 * L) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁ ∧
        (qK K : ℝ) ^ (-(((m + 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) := by
    rcases hTcase with ⟨hTc, hTgap⟩ | hT56
    · exact Or.inl ⟨by rw [hQirred]; exact hTc, by rw [hQdeg]; omega, hqK⟩
    · exact Or.inr ⟨by omega, by rw [hQdeg]; omega, by simpa [show 3 * (2 * L) + 2 = 6 * L + 2 by ring] using hW16, hqmb16⟩
  refine ⟨Z,S,rfl,rfl,rfl,dvd_mul_right _ _,?_⟩
  exact splitVdCRhsK_le_of_params_pow (t_max := 2 * L) (M_cnt := L) (A := A) (E_A := E_A)
      (m := m) (K_gap := K_gap) hL hL (by omega) Z ht_le
      (by simpa [show 3 * (2 * L) + 1 = 6 * L + 1 by ring] using hE)
      hsumB hωm hqj1 hRterm hbr

theorem good_even_pair {L A E₂ m j₂ K_gap D_cr hstar D₀ : ℕ}
    {h : Fin L → K[X]} (D : K[X]) (hD : D.Monic) (hshort : D.natDegree ≤ j₂)
    (hL : 1 ≤ L) (hm49 : 49 ≤ m) (hmH : shiftMaxDegK h < m)
    (hK1 : 1 ≤ K_gap) (hjK : j₂ ≤ K_gap) (hKm : K_gap ≤ m - 1)
    (hE : 2 * A * 2 ^ (12 * L + 1) + 1 ≤ E₂)
    (hR_sum : 1 + (tdualBadShiftPolyK h).natDegree + L ^ 2 * D_cr + 2 * L * hstar + 2 * L * D₀ + 2 * D.natDegree ≤ (m - 1) / 6)
    (hpack_fit : (4 * L + 1) * (1 + j₂) ≤ m)
    (hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hW16 : ((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    {F₀ F₀' : MonicDegK K m}
    (hgood0 : ¬ isBadColEvenK h m j₂ K_gap hstar D₀ F₀.1)
    (hgood1 : ¬ isBadColEvenK h m j₂ K_gap hstar D₀ F₀'.1)
    (hcross : ¬ HasBadCrossGcdK (fun j => split0K (h j)) D_cr F₀.1 F₀'.1) :
    ∃ S S₀ : TDualAdmissibleSplitK h 1 F₀.1 F₀'.1 (m-1) j₂, S.R = D^2*S₀.R ∧ S.Bs = S₀.Bs ∧ S.Qstar = S₀.Qstar ∧ D^2 ∣ S.R ∧ tdualSplitVdCRhsK S ≤ vdcPowConst (4*L) L (2*L) / (m:ℝ)^A := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  unfold isBadColEvenK isBadPolyBandsK at hgood0 hgood1; push Not at hgood0 hgood1
  have hG_mon : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (condPolyK F₀.1 F₀'.1 side u).Monic ∧ (condPolyK F₀.1 F₀'.1 side u).natDegree = m := by
    intro side u hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    have hud : (split0K (h j)).natDegree < m := lt_of_le_of_lt (splitK_deg_le_shiftMaxDegK h j).1 hmH
    cases side
    · have hp := add_leadingCoeff_and_natDegree_eq (F₀ := F₀.1) (u := split0K (h j)) (by rw [F₀.2.2]; exact hud)
      exact ⟨by change (F₀.1 + split0K (h j)).leadingCoeff = 1; rw [hp.1, F₀.2.1.leadingCoeff],
        by change (F₀.1 + split0K (h j)).natDegree = m; rw [hp.2, F₀.2.2]⟩
    · have hp := add_leadingCoeff_and_natDegree_eq (F₀ := F₀'.1) (u := split0K (h j)) (by rw [F₀'.2.2]; exact hud)
      exact ⟨by change (F₀'.1 + split0K (h j)).leadingCoeff = 1; rw [hp.1, F₀'.2.1.leadingCoeff],
        by change (F₀'.1 + split0K (h j)).natDegree = m; rw [hp.2, F₀'.2.2]⟩
  have hG_ne : ∀ side : Bool, ∀ u ∈ uShiftsK h, condPolyK F₀.1 F₀'.1 side u ≠ 0 :=
    fun side u hu => (hG_mon side u hu).1.ne_zero
  have hcross_deg : (crossGcdPolyK h F₀.1 F₀'.1).natDegree ≤ L ^ 2 * D_cr :=
    crossGcdPolyK_natDegree_le_of_not_bad (fun u hu => ⟨hG_ne false u hu, hG_ne true u hu⟩) hcross
  have hbase_deg : (tdualBaseBadModK h F₀.1 F₀'.1).natDegree ≤
      1 + (tdualBadShiftPolyK h).natDegree + L ^ 2 * D_cr :=
    (tdualBaseBadModK_natDegree_le h F₀.1 F₀'.1).trans (by omega)
  have hsqf : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (sqfullPartK (Polynomial.C (1 : K)⁻¹ * condPolyK F₀.1 F₀'.1 side u)).natDegree ≤ hstar := by
    intro side u hu; rw [inv_one, map_one, one_mul]
    cases side
    · exact (hgood0 u hu).1
    · exact (hgood1 u hu).1
  have hsm : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (j0SmoothSqfK j₂ (Polynomial.C (1 : K)⁻¹ * condPolyK F₀.1 F₀'.1 side u)).natDegree ≤ D₀ := by
    intro side u hu; rw [inv_one, map_one, one_mul]
    cases side
    · exact (hgood0 u hu).2.1
    · exact (hgood1 u hu).2.1
  set S_lp := tdualLargePrimesK h 1 F₀.1 F₀'.1 j₂
  have hS_mon : ∀ P ∈ S_lp, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_pr : ∀ P ∈ S_lp, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_deg_le : ∀ P ∈ S_lp, P.natDegree ≤ m := fun P hP => by
    obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hP
    have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
    have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    rw [inv_one, map_one, one_mul] at hPsf
    rw [← (hG_mon su.1 su.2 hu).2]
    exact Polynomial.natDegree_le_of_dvd ((mem_irredSuppK_iff (hG_mon su.1 su.2 hu).1.ne_zero).mp hPsf).2.2
      (hG_mon su.1 su.2 hu).1.ne_zero
  have hS_no_top : ∀ P ∈ S_lp, ¬ ((m - 1) - K_gap ≤ P.natDegree ∧ P.natDegree ≤ m) :=
    fun P hP ⟨h1, h2⟩ => by
      obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hP
      have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
      have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
      rw [inv_one, map_one, one_mul] at hPsf
      cases hs : su.1
      · rw [hs] at hPsf; have := (hgood0 su.2 hu).2.2.1 P hPsf h1; omega
      · rw [hs] at hPsf; have := (hgood1 su.2 hu).2.2.1 P hPsf h1; omega
  have hS_no_mid : ∀ P ∈ S_lp, ¬ (((m - 1) - K_gap) / 2 ≤ P.natDegree ∧ P.natDegree ≤ (m - 1 + 1) / 2) :=
    fun P hP ⟨h1, h2⟩ => by
      obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hP
      have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
      have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
      rw [inv_one, map_one, one_mul] at hPsf
      have h2' : P.natDegree ≤ m / 2 := by omega
      cases hs : su.1
      · rw [hs] at hPsf; have := (hgood0 su.2 hu).2.2.2 P hPsf h1; omega
      · rw [hs] at hPsf; have := (hgood1 su.2 hu).2.2.2 P hPsf h1; omega
  have hS_sum_ge : (m - 1 + 1) / 2 ≤ ∑ P ∈ S_lp, P.natDegree :=
    tdualLargePrimesK_sum_ge_of_one_fibre (d_min := m) hL h
      (fun u hu => by
        rw [inv_one, map_one, one_mul]
        have hm' := hG_mon false u hu
        change (F₀.1 + u).Monic ∧ (F₀.1 + u).natDegree = m at hm'
        exact ⟨hm'.1, le_of_eq hm'.2.symm⟩)
      (fun u hu => hsqf false u hu) (fun u hu => hsm false u hu) (by
        have h1 : hstar ≤ 2 * L * hstar := Nat.le_mul_of_pos_left hstar (by omega)
        have h2 : D₀ ≤ 2 * L * D₀ := Nat.le_mul_of_pos_left D₀ (by omega)
        omega)
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := m - 1) (K_gap := K_gap) (m := m)
      (by omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₂ ≤ m - 1 :=
    rest_cap_of_no_top_K hjK hKm hS_deg_le hS_no_top
  let S := buildTDualSplitOfTargetK h one_ne_zero hG_ne hsqf hsm (by omega)
    hTsub hTge hTlt hT1 hrest_cap
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ 2 * L * m :=
    tdualLargePrimesK_sum_le (d_max := m) h (fun side u hu => by
      rw [inv_one, map_one, one_mul]; exact ⟨(hG_mon side u hu).1, le_of_eq (hG_mon side u hu).2⟩)
  have ht_le : S.Bs.length ≤ 4 * L := by
    have h1 := card_greedyBinPackK_le_two_mul_M (m := m) (mBox := m - 1) (j₀ := j₂) (M_cnt := 2 * L)
      (by omega) hTsub (by omega) hS_mon hS_sum_le hTge (by
        have hsub : m - (m - 1) + j₂ = 1 + j₂ := by omega
        rw [hsub]; exact by simpa [show 2 * (2 * L) + 1 = 4 * L + 1 by ring] using hpack_fit)
    change (greedyBinPackK (m - 1 - j₂) (S_lp \ T).toList).length ≤ 4 * L
    exact h1.trans_eq (by ring)
  have hsumB : (∑ r : Fin S.Bs.length, (irredSuppK (S.Bs[r.1])).card) ≤ 2 * L * m :=
    (sum_irredSuppK_greedyBinPackK_le hS_mon).trans hS_sum_le
  have hQirred : irredSuppK S.Qstar = T :=
    irredSuppK_prod_monic_primes T (fun P hP => ⟨hS_mon P (hTsub hP), hS_pr P (hTsub hP)⟩)
  have hQdeg : S.Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hωm : (irredSuppK S.Qstar).card ≤ 2 * L * m := by
    rw [hQirred]
    calc T.card = ∑ _P ∈ T, 1 := by simp
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP =>
            Irreducible.natDegree_pos (hS_pr P (hTsub hP)).irreducible)
      _ ≤ ∑ P ∈ S_lp, P.natDegree := Finset.sum_le_sum_of_subset hTsub
      _ ≤ 2 * L * m := hS_sum_le
  have hRp := (tdualSmallBadModK_props h one_ne_zero hG_ne hsqf hsm).2.1
  have hdeg : (2*D.natDegree + S.R.natDegree) ≤ (m - 1) / 6 := by
    change 2*D.natDegree + (tdualSmallBadModK h 1 F₀.1 F₀'.1 j₂).natDegree ≤ _
    omega
  have hspace : 2*(2*D.natDegree + S.R.natDegree)+2 ≤ (m - 1) := by omega
  let Z := LiouvilleSplitModulus.gram S hD hshort hspace
  have hRZ : Z.R.natDegree = 2*D.natDegree + S.R.natDegree :=
    (natDegree_mul (hD.pow 2).ne_zero S.hRm.ne_zero).trans (by rw [natDegree_pow])
  have hRgap : (m - 1) / 16 ≤ (m - 1) - 2 * Z.R.natDegree := by rw [hRZ]; omega
  have hRterm : (qK K : ℝ) ^ (-(((m - 1) - 2 * Z.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 hRgap)
  have hbr :
      ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ (m - 1) - S.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ))) ∨
      (48 ≤ m - 1 ∧ (m - 1) / 6 - 1 ≤ (m - 1) - S.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * (4 * L) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂ ∧
        (qK K : ℝ) ^ (-(((m - 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ))) := by
    rcases hTcase with ⟨hTc, hTgap⟩ | hT56
    · exact Or.inl ⟨by rw [hQirred]; exact hTc, by rw [hQdeg]; omega, hqK⟩
    · exact Or.inr ⟨by omega, by rw [hQdeg]; omega,
        by simpa [show 3 * (4 * L) + 2 = 12 * L + 2 by ring] using hW16, hqmb16⟩
  refine ⟨Z,S,rfl,rfl,rfl,dvd_mul_right _ _,?_⟩
  exact tdualSplitVdCRhsK_le_of_params_pow (t_max := 4 * L) (M_cnt := 2 * L) (A := A) (E_A := E₂)
      (m := m) (K_gap := K_gap) hL (by omega) (by omega) Z ht_le
      (by simpa [show 3 * (4 * L) + 1 = 12 * L + 1 by ring] using hE)
      hsumB hωm hqj2 hRterm hbr

theorem good_odd_pair {L A E₂ m κ₀ j₂ K_gap D_cr hstar D₀ : ℕ}
    {h : Fin L → K[X]} (D : K[X]) (hD : D.Monic) (hshort : D.natDegree ≤ j₂)
    (hL : 1 ≤ L) (hκ1 : 1 ≤ κ₀) (hm_box48 : 48 + 2 * κ₀ ≤ m)
    (hmH : shiftMaxDegK h + 2 * κ₀ ≤ m)
    (hK1 : 1 ≤ K_gap) (hjK : j₂ ≤ K_gap) (hKm : 2 * κ₀ + K_gap ≤ m)
    (hE : 2 * A * 2 ^ (12 * L + 1) + 1 ≤ E₂)
    (hR_sum : 1 + (tdualBadShiftPolyK h).natDegree + L ^ 2 * D_cr + 2 * L * hstar + 2 * L * D₀ + 2 * D.natDegree ≤
      (m - 2 * κ₀) / 6)
    (hpack_fit : (4 * L + 1) * (2 * κ₀ + j₂) ≤ m)
    (hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hW16 : ((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (c : Kˣ) {F₀ F₀' : Polynomial.degreeLT K (m + 1)}
    (hF0_lc : F₀.1.leadingCoeff = (c : K)) (hF0'_lc : F₀'.1.leadingCoeff = (c : K))
    (hgood0 : ¬ isBadColOddK h m κ₀ j₂ K_gap hstar D₀ F₀.1)
    (hgood1 : ¬ isBadColOddK h m κ₀ j₂ K_gap hstar D₀ F₀'.1)
    (hcross : ¬ HasBadCrossGcdK (fun j => split0K (h j)) D_cr F₀.1 F₀'.1) :
    ∃ S S₀ : TDualAdmissibleSplitK h (c : K) F₀.1 F₀'.1 (m-2*κ₀) j₂, S.R = D^2*S₀.R ∧ S.Bs = S₀.Bs ∧ S.Qstar = S₀.Qstar ∧ D^2 ∣ S.R ∧ tdualSplitVdCRhsK S ≤ vdcPowConst (4*L) L (2*L) / (m:ℝ)^A := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  unfold isBadColOddK isBadPolyBandsK at hgood0 hgood1; push Not at hgood0 hgood1
  obtain ⟨⟨hF0_ne, hF0_deg⟩, hgood0_u⟩ := hgood0
  obtain ⟨⟨hF0'_ne, hF0'_deg⟩, hgood1_u⟩ := hgood1
  have hF0_le : F₀.1.natDegree ≤ m := by have := natDegree_lt_of_mem_degreeLTK F₀.2 hF0_ne; omega
  have hF0'_le : F₀'.1.natDegree ≤ m := by have := natDegree_lt_of_mem_degreeLTK F₀'.2 hF0'_ne; omega
  set mBox := m - 2 * κ₀
  have hG_props : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (condPolyK F₀.1 F₀'.1 side u).leadingCoeff = (c : K) ∧
      m + 1 - κ₀ ≤ (condPolyK F₀.1 F₀'.1 side u).natDegree ∧
      (condPolyK F₀.1 F₀'.1 side u).natDegree ≤ m := by
    intro side u hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    have hud : (split0K (h j)).natDegree ≤ shiftMaxDegK h := (splitK_deg_le_shiftMaxDegK h j).1
    cases side
    · have hp := add_leadingCoeff_and_natDegree_eq (F₀ := F₀.1) (u := split0K (h j)) (by omega)
      exact ⟨by change (F₀.1 + split0K (h j)).leadingCoeff = _; rw [hp.1, hF0_lc],
        by change m + 1 - κ₀ ≤ (F₀.1 + split0K (h j)).natDegree; rw [hp.2]; omega,
        by change (F₀.1 + split0K (h j)).natDegree ≤ m; rw [hp.2]; omega⟩
    · have hp := add_leadingCoeff_and_natDegree_eq (F₀ := F₀'.1) (u := split0K (h j)) (by omega)
      exact ⟨by change (F₀'.1 + split0K (h j)).leadingCoeff = _; rw [hp.1, hF0'_lc],
        by change m + 1 - κ₀ ≤ (F₀'.1 + split0K (h j)).natDegree; rw [hp.2]; omega,
        by change (F₀'.1 + split0K (h j)).natDegree ≤ m; rw [hp.2]; omega⟩
  have hG_ne : ∀ side : Bool, ∀ u ∈ uShiftsK h, condPolyK F₀.1 F₀'.1 side u ≠ 0 :=
    fun side u hu h0 => c.ne_zero (by rw [← (hG_props side u hu).1, h0, Polynomial.leadingCoeff_zero])
  have hCG_mon : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (Polynomial.C (c : K)⁻¹ * condPolyK F₀.1 F₀'.1 side u).Monic ∧
      m + 1 - κ₀ ≤ (Polynomial.C (c : K)⁻¹ * condPolyK F₀.1 F₀'.1 side u).natDegree ∧
      (Polynomial.C (c : K)⁻¹ * condPolyK F₀.1 F₀'.1 side u).natDegree ≤ m := fun side u hu =>
    ⟨monic_C_inv_mul_of_leadingCoeff c.ne_zero (hG_props side u hu).1,
     by rw [Polynomial.natDegree_C_mul (inv_ne_zero c.ne_zero)]; exact (hG_props side u hu).2.1,
     by rw [Polynomial.natDegree_C_mul (inv_ne_zero c.ne_zero)]; exact (hG_props side u hu).2.2⟩
  have hcross_deg : (crossGcdPolyK h F₀.1 F₀'.1).natDegree ≤ L ^ 2 * D_cr :=
    crossGcdPolyK_natDegree_le_of_not_bad (fun u hu => ⟨hG_ne false u hu, hG_ne true u hu⟩) hcross
  have hbase_deg : (tdualBaseBadModK h F₀.1 F₀'.1).natDegree ≤
      1 + (tdualBadShiftPolyK h).natDegree + L ^ 2 * D_cr :=
    (tdualBaseBadModK_natDegree_le h F₀.1 F₀'.1).trans (by omega)
  have hsqf : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (sqfullPartK (Polynomial.C (c : K)⁻¹ * condPolyK F₀.1 F₀'.1 side u)).natDegree ≤ hstar := by
    intro side u hu; rw [sqfullPartK_C_mul (inv_ne_zero c.ne_zero)]
    cases side
    · exact (hgood0_u u hu).1
    · exact (hgood1_u u hu).1
  have hsm : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (j0SmoothSqfK j₂ (Polynomial.C (c : K)⁻¹ * condPolyK F₀.1 F₀'.1 side u)).natDegree ≤ D₀ := by
    intro side u hu; rw [j0SmoothSqfK_C_mul (inv_ne_zero c.ne_zero)]
    cases side
    · exact (hgood0_u u hu).2.1
    · exact (hgood1_u u hu).2.1
  set S_lp := tdualLargePrimesK h (c : K) F₀.1 F₀'.1 j₂
  have hS_mon : ∀ P ∈ S_lp, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_pr : ∀ P ∈ S_lp, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_deg_le : ∀ P ∈ S_lp, P.natDegree ≤ m := fun P hP => by
    obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hP
    have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
    have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    exact (Polynomial.natDegree_le_of_dvd
      ((mem_irredSuppK_iff (hCG_mon su.1 su.2 hu).1.ne_zero).mp hPsf).2.2
      (hCG_mon su.1 su.2 hu).1.ne_zero).trans (hCG_mon su.1 su.2 hu).2.2
  have hS_no_top : ∀ P ∈ S_lp, ¬ (mBox - K_gap ≤ P.natDegree ∧ P.natDegree ≤ m) :=
    fun P hP ⟨h1, h2⟩ => by
      obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hP
      have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
      have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
      rw [irredSuppK_C_mul (inv_ne_zero c.ne_zero)] at hPsf
      have h1' : m - (2 * κ₀ + K_gap) ≤ P.natDegree := by dsimp only [mBox] at h1; omega
      cases hs : su.1
      · rw [hs] at hPsf; have := (hgood0_u su.2 hu).2.2.1 P hPsf h1'; omega
      · rw [hs] at hPsf; have := (hgood1_u su.2 hu).2.2.1 P hPsf h1'; omega
  have hS_no_mid : ∀ P ∈ S_lp, ¬ ((mBox - K_gap) / 2 ≤ P.natDegree ∧ P.natDegree ≤ (mBox + 1) / 2) :=
    fun P hP ⟨h1, h2⟩ => by
      obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hP
      have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
      have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
      rw [irredSuppK_C_mul (inv_ne_zero c.ne_zero)] at hPsf
      have h1' : (m - (2 * κ₀ + K_gap)) / 2 ≤ P.natDegree := by dsimp only [mBox] at h1; omega
      have h2' : P.natDegree ≤ (m + 1) / 2 := by dsimp only [mBox] at h2; omega
      cases hs : su.1
      · rw [hs] at hPsf; have := (hgood0_u su.2 hu).2.2.2 P hPsf h1'; omega
      · rw [hs] at hPsf; have := (hgood1_u su.2 hu).2.2.2 P hPsf h1'; omega
  have hS_sum_ge : (mBox + 1) / 2 ≤ ∑ P ∈ S_lp, P.natDegree :=
    tdualLargePrimesK_sum_ge_of_one_fibre (d_min := m + 1 - κ₀) hL h
      (fun u hu => ⟨(hCG_mon false u hu).1, (hCG_mon false u hu).2.1⟩)
      (fun u hu => hsqf false u hu) (fun u hu => hsm false u hu) (by
        have h1 : hstar ≤ 2 * L * hstar := Nat.le_mul_of_pos_left hstar (by omega)
        have h2 : D₀ ≤ 2 * L * D₀ := Nat.le_mul_of_pos_left D₀ (by omega)
        dsimp only [mBox]; omega)
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := mBox) (K_gap := K_gap) (m := m)
      (by omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₂ ≤ mBox :=
    rest_cap_of_no_top_K hjK (by dsimp only [mBox]; omega) hS_deg_le hS_no_top
  let S := buildTDualSplitOfTargetK h c.ne_zero hG_ne hsqf hsm (by dsimp only [mBox]; omega)
    hTsub hTge hTlt hT1 hrest_cap
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ 2 * L * m :=
    tdualLargePrimesK_sum_le (d_max := m) h (fun side u hu =>
      ⟨(hCG_mon side u hu).1, (hCG_mon side u hu).2.2⟩)
  have ht_le : S.Bs.length ≤ 4 * L := by
    have h1 := card_greedyBinPackK_le_two_mul_M (m := m) (mBox := mBox) (j₀ := j₂) (M_cnt := 2 * L)
      (by omega) hTsub (by dsimp only [mBox]; omega) hS_mon hS_sum_le hTge (by
        have hsub : m - mBox + j₂ = 2 * κ₀ + j₂ := by dsimp only [mBox]; omega
        rw [hsub]; exact by simpa [show 2 * (2 * L) + 1 = 4 * L + 1 by ring] using hpack_fit)
    change (greedyBinPackK (mBox - j₂) (S_lp \ T).toList).length ≤ 4 * L
    exact h1.trans_eq (by ring)
  have hsumB : (∑ r : Fin S.Bs.length, (irredSuppK (S.Bs[r.1])).card) ≤ 2 * L * m :=
    (sum_irredSuppK_greedyBinPackK_le hS_mon).trans hS_sum_le
  have hQirred : irredSuppK S.Qstar = T :=
    irredSuppK_prod_monic_primes T (fun P hP => ⟨hS_mon P (hTsub hP), hS_pr P (hTsub hP)⟩)
  have hQdeg : S.Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hωm : (irredSuppK S.Qstar).card ≤ 2 * L * m := by
    rw [hQirred]
    calc T.card = ∑ _P ∈ T, 1 := by simp
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP =>
            Irreducible.natDegree_pos (hS_pr P (hTsub hP)).irreducible)
      _ ≤ ∑ P ∈ S_lp, P.natDegree := Finset.sum_le_sum_of_subset hTsub
      _ ≤ 2 * L * m := hS_sum_le
  have hRp := (tdualSmallBadModK_props h c.ne_zero hG_ne hsqf hsm).2.1
  have hdeg : (2*D.natDegree + S.R.natDegree) ≤ mBox / 6 := by
    change 2*D.natDegree + (tdualSmallBadModK h (c : K) F₀.1 F₀'.1 j₂).natDegree ≤ _
    omega
  have hspace : 2*(2*D.natDegree + S.R.natDegree)+2 ≤ mBox := by dsimp only [mBox] at *; omega
  let Z := LiouvilleSplitModulus.gram S hD hshort hspace
  have hRZ : Z.R.natDegree = 2*D.natDegree + S.R.natDegree :=
    (natDegree_mul (hD.pow 2).ne_zero S.hRm.ne_zero).trans (by rw [natDegree_pow])
  have hRgap : mBox / 16 ≤ mBox - 2 * Z.R.natDegree := by rw [hRZ]; omega
  have hRterm : (qK K : ℝ) ^ (-((mBox - 2 * Z.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 hRgap)
  have hbr :
      ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ mBox - S.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ))) ∨
      (48 ≤ mBox ∧ mBox / 6 - 1 ≤ mBox - S.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * (4 * L) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂ ∧
        (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ))) := by
    rcases hTcase with ⟨hTc, hTgap⟩ | hT56
    · exact Or.inl ⟨by rw [hQirred]; exact hTc, by rw [hQdeg]; omega, hqK⟩
    · exact Or.inr ⟨by dsimp only [mBox]; omega, by rw [hQdeg]; omega,
        by simpa [show 3 * (4 * L) + 2 = 12 * L + 2 by ring] using hW16, hqmb16⟩
  refine ⟨Z,S,rfl,rfl,rfl,dvd_mul_right _ _,?_⟩
  exact tdualSplitVdCRhsK_le_of_params_pow (t_max := 4 * L) (M_cnt := 2 * L) (A := A) (E_A := E₂)
      (m := m) (K_gap := K_gap) hL (by omega) (by omega) Z ht_le
      (by simpa [show 3 * (4 * L) + 1 = 12 * L + 1 by ring] using hE)
      hsumB hωm hqj2 hRterm hbr

theorem good_even_row {L A E_A m κ₀ j₁ K_gap hstar D₀ : ℕ}
    {h : Fin L → K[X]} (D : K[X]) (hD : D.Monic) (hshort : D.natDegree ≤ j₁)
    (hL : 1 ≤ L) (hκ1 : 1 ≤ κ₀) (hm_box48 : 48 + 2 * κ₀ ≤ m)
    (hmH : 2 * κ₀ + 2 + shiftMaxDegK h ≤ m)
    (hK1 : 1 ≤ K_gap) (hjK : j₁ ≤ K_gap) (hKm : 2 * κ₀ + K_gap ≤ m)
    (hE : 2 * A * 2 ^ (6 * L + 1) + 1 ≤ E_A)
    (hR_sum : badShiftDegMaxK h + L * hstar + L * D₀ + 2 * D.natDegree ≤ (m - 2 * κ₀) / 6)
    (hpack_fit : (2 * L + 1) * (2 * κ₀ + j₁) ≤ m)
    (hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hW16 : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    {F₁ : Polynomial.degreeLT K m}
    (hgood : ¬ isBadRowEvenK h m κ₀ j₁ K_gap hstar D₀ F₁.1) :
    ∃ (c : Kˣ) (k : ℕ) (M : MonicDegK K (m-k)), F₁.1 = C (c:K)*M.1 ∧
      1 ≤ k ∧ k ≤ κ₀ ∧ ∃ S S₀ : AdmissibleSplitK (fun i => C ((c:K)⁻¹ ^ 2)* h i) M.1 (m-(2*k-1)) j₁,
        S.R = D^2*S₀.R ∧ S.Bs = S₀.Bs ∧ S.Qstar = S₀.Qstar ∧ D^2 ∣ S.R ∧ splitVdCRhsK S ≤ vdcPowConst (2*L) L L / (m:ℝ)^A := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  unfold isBadRowEvenK isBadPolyBandsK at hgood; push Not at hgood
  obtain ⟨⟨hne0, hdeg_ge⟩, hgood_v⟩ := hgood
  have hdeg_lt : F₁.1.natDegree < m := natDegree_lt_of_mem_degreeLTK F₁.2 hne0
  set c : Kˣ := Units.mk0 F₁.1.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr hne0)
  set Kcod := m - F₁.1.natDegree
  have hKcod1 : 1 ≤ Kcod := by omega
  have hKcod_le : Kcod ≤ κ₀ := by omega
  set M_poly : K[X] := Polynomial.C (c : K)⁻¹ * F₁.1
  have hMm : M_poly.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
    exact inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hne0)
  have hMd : M_poly.natDegree = m - Kcod := by
    rw [Polynomial.natDegree_C_mul (inv_ne_zero c.ne_zero)]; omega
  set M : MonicDegK K (m - Kcod) := ⟨M_poly, hMm, hMd⟩
  have hF1_eq : F₁.1 = Polynomial.C (c : K) * M.1 := by
    dsimp only [M, M_poly]; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ c.ne_zero, map_one, one_mul]
  set hc_fn : Fin L → K[X] := fun i => Polynomial.C ((c : K)⁻¹ ^ 2) * h i
  set mBox := m - (2 * Kcod - 1)
  have hmBox_ge : m - 2 * κ₀ ≤ mBox := by dsimp only [mBox]; omega
  have hsp_c : ∀ i : Fin L, split1K (hc_fn i) = Polynomial.C (c : K)⁻¹ * split1K (h i) := fun i => by
    have := frobenius_split_unique_K (F₀ := split0K (hc_fn i)) (F₁ := split1K (hc_fn i))
      (G₀ := Polynomial.C (c : K)⁻¹ * split0K (h i)) (G₁ := Polynomial.C (c : K)⁻¹ * split1K (h i)) (by
        rw [← frobenius_split_exists_K (hc_fn i), mul_pow, mul_pow, ← Polynomial.C_pow]
        dsimp only [hc_fn]
        conv_lhs => rw [frobenius_split_exists_K (h i)]
        ring)
    exact this.2
  have hM_mon : ∀ w ∈ fibreShiftsK hc_fn, (M.1 + w).Monic ∧ (M.1 + w).natDegree = m - Kcod := by
    intro w hw; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    have hwd : (split1K (hc_fn i)).natDegree < m - Kcod := by
      rw [hsp_c i]
      exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _)
        (by have := (splitK_deg_le_shiftMaxDegK h i).2; omega)
    have hlt : (split1K (hc_fn i)).degree < M.1.degree := by
      rw [Polynomial.degree_eq_natDegree M.2.1.ne_zero, M.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hwd)
    exact ⟨M.2.1.add_of_left hlt,
      by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [M.2.2]; exact hwd), M.2.2]⟩
  have hlift : ∀ w ∈ fibreShiftsK hc_fn, ∃ v ∈ fibreShiftsK h,
      F₁.1 + v = Polynomial.C (c : K) * (M.1 + w) := fun w hw => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    refine ⟨split1K (h i), Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, ?_⟩
    rw [hF1_eq, hsp_c i, mul_add]
    congr 1
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ c.ne_zero, map_one, one_mul]
  have hsqf : ∀ w ∈ fibreShiftsK hc_fn, (sqfullPartK (M.1 + w)).natDegree ≤ hstar := fun w hw => by
    obtain ⟨v, hv, heq⟩ := hlift w hw
    have := (hgood_v v hv).1; rwa [heq, sqfullPartK_C_mul c.ne_zero] at this
  have hsm : ∀ w ∈ fibreShiftsK hc_fn, (j0SmoothSqfK j₁ (M.1 + w)).natDegree ≤ D₀ := fun w hw => by
    obtain ⟨v, hv, heq⟩ := hlift w hw
    have := (hgood_v v hv).2.1; rwa [heq, j0SmoothSqfK_C_mul c.ne_zero] at this
  set S_lp := largePrimesK hc_fn M.1 j₁
  have hS_mon : ∀ P ∈ S_lp, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_pr : ∀ P ∈ S_lp, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP
    exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_deg_le : ∀ P ∈ S_lp, P.natDegree ≤ m := fun P hP => by
    obtain ⟨w, hw, hPm⟩ := Finset.mem_biUnion.mp hP
    have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    have hle := Polynomial.natDegree_le_of_dvd ((mem_irredSuppK_iff (hM_mon w hw).1.ne_zero).mp hPsf).2.2
      (hM_mon w hw).1.ne_zero
    rw [(hM_mon w hw).2] at hle; omega
  have hS_no_top : ∀ P ∈ S_lp, ¬ (mBox - K_gap ≤ P.natDegree ∧ P.natDegree ≤ m) := fun P hP ⟨h1, h2⟩ => by
    obtain ⟨w, hw, hPm⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨v, hv, heq⟩ := hlift w hw
    have hPsf : P ∈ irredSuppK (F₁.1 + v) := by
      rw [heq, irredSuppK_C_mul c.ne_zero]
      exact (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    have := (hgood_v v hv).2.2.1 P hPsf (by omega); omega
  have hS_no_mid : ∀ P ∈ S_lp, ¬ ((mBox - K_gap) / 2 ≤ P.natDegree ∧ P.natDegree ≤ (mBox + 1) / 2) :=
    fun P hP ⟨h1, h2⟩ => by
      obtain ⟨w, hw, hPm⟩ := Finset.mem_biUnion.mp hP
      obtain ⟨v, hv, heq⟩ := hlift w hw
      have hPsf : P ∈ irredSuppK (F₁.1 + v) := by
        rw [heq, irredSuppK_C_mul c.ne_zero]
        exact (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
      have := (hgood_v v hv).2.2.2 P hPsf (by omega); omega
  have hbad_c : (badShiftPolyK hc_fn).natDegree ≤ badShiftDegMaxK h :=
    badShiftPolyK_scaled_natDegree_le_max h c
  have hS_sum_ge : (mBox + 1) / 2 ≤ ∑ P ∈ S_lp, P.natDegree :=
    Char2Chowla.Part30a.largePrimesK_sum_ge_of_one_fibre_30 hL hc_fn hM_mon hsqf hsm (by
      have h1 : hstar ≤ L * hstar := Nat.le_mul_of_pos_left hstar hL
      have h2 : D₀ ≤ L * D₀ := Nat.le_mul_of_pos_left D₀ hL
      omega)
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := mBox) (K_gap := K_gap) (m := m)
      (by omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₁ ≤ mBox :=
    rest_cap_of_no_top_K hjK (by omega) hS_deg_le hS_no_top
  let S := buildSplitOfTargetK hc_fn (fun w hw => (hM_mon w hw).1) hsqf hsm (by omega)
    hTsub hTge hTlt hT1 hrest_cap
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ L * m :=
    (Char2Chowla.Part30a.largePrimesK_sum_le_30 hc_fn hM_mon).trans (Nat.mul_le_mul_left L (Nat.sub_le m Kcod))
  have ht_le : S.Bs.length ≤ 2 * L :=
    card_greedyBinPackK_le_two_mul_M hL hTsub (by omega) hS_mon hS_sum_le hTge (by
      have hsub : m - mBox + j₁ ≤ 2 * κ₀ + j₁ := by dsimp only [mBox]; omega
      exact le_trans (Nat.mul_le_mul_left _ hsub) hpack_fit)
  have hsumB : (∑ r : Fin S.Bs.length, (irredSuppK (S.Bs[r.1])).card) ≤ L * m :=
    (sum_irredSuppK_greedyBinPackK_le hS_mon).trans hS_sum_le
  have hQirred : irredSuppK S.Qstar = T :=
    irredSuppK_prod_monic_primes T (fun P hP => ⟨hS_mon P (hTsub hP), hS_pr P (hTsub hP)⟩)
  have hQdeg : S.Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hωm : (irredSuppK S.Qstar).card ≤ L * m := by
    rw [hQirred]
    calc T.card = ∑ _P ∈ T, 1 := by simp
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP =>
            Irreducible.natDegree_pos (hS_pr P (hTsub hP)).irreducible)
      _ ≤ ∑ P ∈ S_lp, P.natDegree := Finset.sum_le_sum_of_subset hTsub
      _ ≤ L * m := hS_sum_le
  have hRp := (smallBadModK_props hc_fn (fun w hw => (hM_mon w hw).1) hsqf hsm).2.1
  have hdeg : (2*D.natDegree + S.R.natDegree) ≤ (m - 2 * κ₀) / 6 := by
    change 2*D.natDegree + (smallBadModK hc_fn M.1 j₁).natDegree ≤ _
    omega
  have hspace : 2*(2*D.natDegree + S.R.natDegree)+2 ≤ mBox := by omega
  let Z := LiouvilleSplitModulus.row S hD hshort hspace
  have hRZ : Z.R.natDegree = 2*D.natDegree + S.R.natDegree :=
    (natDegree_mul (hD.pow 2).ne_zero S.hRm.ne_zero).trans (by rw [natDegree_pow])
  have hRgap : (m - 2 * κ₀) / 16 ≤ mBox - 2 * Z.R.natDegree := by rw [hRZ]; omega
  have hRterm : (qK K : ℝ) ^ (-((mBox - 2 * Z.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 hRgap)
  have hqmBox16 : (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (Nat.div_le_div_right hmBox_ge))
  have hbr :
      ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ mBox - S.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (48 ≤ mBox ∧ mBox / 6 - 1 ≤ mBox - S.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * (2 * L) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁ ∧
        (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) := by
    rcases hTcase with ⟨hTc, hTgap⟩ | hT56
    · exact Or.inl ⟨by rw [hQirred]; exact hTc, by rw [hQdeg]; omega, hqK⟩
    · exact Or.inr ⟨by omega, by rw [hQdeg]; omega,
        by simpa [show 3 * (2 * L) + 2 = 6 * L + 2 by ring] using hW16, hqmBox16⟩
  refine ⟨c,Kcod,M,hF1_eq,hKcod1,hKcod_le,Z,S,rfl,rfl,rfl,dvd_mul_right _ _,?_⟩
  exact splitVdCRhsK_le_of_params_pow (t_max := 2 * L) (M_cnt := L) (A := A) (E_A := E_A)
      (m := m) (K_gap := K_gap) hL hL (by omega) Z ht_le
      (by simpa [show 3 * (2 * L) + 1 = 6 * L + 1 by ring] using hE)
      hsumB hωm hqj1 hRterm hbr

end LiouvilleStrongSplits
