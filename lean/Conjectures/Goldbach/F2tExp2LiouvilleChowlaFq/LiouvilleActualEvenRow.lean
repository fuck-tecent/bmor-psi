import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleActualRow
import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleEvenInput

/-
The scaled subbox coordinates follow the char-2 Chowla Part30a normalisation by nap (Apache 2.0).
-/

namespace LiouvilleActualRow

open Polynomial Finset
open Char2Chowla.Part1 Char2Chowla.Part27a1 Char2Chowla.Part27a2A Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A Char2Chowla.Part27b2C Char2Chowla.Part27b2CS Char2Chowla.Part30a
open LiouvilleFrobeniusMatrix LiouvilleEvenInput
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

set_option maxHeartbeats 1000000 in
/-- A complete even row of the masked fixed-divisor matrix, with the large-prime
bound supplied by its enlarged admissible split. -/
theorem even {L m Kcod j : ℕ} {h d : Fin L → K[X]} (hinj : Function.Injective h)
    (c : Kˣ) (M : MonicDegK K (m-Kcod)) (D R₀ : K[X])
    (S : AdmissibleSplitK (fun i => C ((c:K)⁻¹^2)*h i) M.1 (m-(2*Kcod-1)) j)
    (hR : S.R = D^2*R₀) (hd : ∀ i, (d i).Monic) (hdD : ∀ i, d i ∣ D)
    (hK1 : 1 ≤ Kcod) (hKm : 2*Kcod+2+shiftMaxDegK h ≤ m)
    (hshort : ∀ i, 2*Kcod + (d i).natDegree ≤ m)
    (hfull : ∀ v ∈ fibreShiftsK (fun i => C ((c:K)⁻¹^2)*h i), sqfullPartK (M.1+v) ∣ R₀) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    |∑ A : MonicDegK K m, (masked h d (A.1^2+X*(C (c:K)*M.1)^2):ℝ)| / (qK K:ℝ)^m ≤
      splitVdCRhsK S := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  have hHK : shiftMaxDegK h + 1 ≤ m - Kcod := by omega
  let hc_fn : Fin L → K[X] := fun i => Polynomial.C ((c : K)⁻¹ ^ 2) * h i
  have hcinv : (c : K)⁻¹ ≠ 0 := inv_ne_zero c.ne_zero
  have hcinv2 : (c : K)⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 hcinv
  have hinj_c : Function.Injective hc_fn := fun i j hij =>
    hinj (mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hcinv2) hij)
  have hsp_c : ∀ i : Fin L, split0K (hc_fn i) = Polynomial.C (c : K)⁻¹ * split0K (h i) ∧
      split1K (hc_fn i) = Polynomial.C (c : K)⁻¹ * split1K (h i) := fun i => by
    apply frobenius_split_unique_K
    rw [← frobenius_split_exists_K (hc_fn i), mul_pow, mul_pow, ← Polynomial.C_pow]
    dsimp only [hc_fn]
    conv_lhs => rw [frobenius_split_exists_K (h i)]
    ring
  have hmax_c : shiftMaxDegK hc_fn ≤ shiftMaxDegK h := by
    unfold shiftMaxDegK; refine Finset.sup_le (fun i _ => ?_)
    have h0 := (splitK_deg_le_shiftMaxDegK h i).1
    have h1 := (splitK_deg_le_shiftMaxDegK h i).2
    have hd0 : (split0K (hc_fn i)).natDegree ≤ (split0K (h i)).natDegree := by
      rw [(hsp_c i).1]; exact Polynomial.natDegree_C_mul_le _ _
    have hd1 : (split1K (hc_fn i)).natDegree ≤ (split1K (h i)).natDegree := by
      rw [(hsp_c i).2]; exact Polynomial.natDegree_C_mul_le _ _
    exact max_le (hd0.trans h0) (hd1.trans h1)
  have hM_pos : ∀ v ∈ fibreShiftsK hc_fn, (M.1 + v).Monic ∧ 1 ≤ (M.1 + v).natDegree ∧ (M.1 + v).natDegree = m - Kcod := by
    intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have hvd : (split1K (hc_fn i)).natDegree < m - Kcod := by
      have := (splitK_deg_le_shiftMaxDegK hc_fn i).2; omega
    have hlt : (split1K (hc_fn i)).degree < M.1.degree := by
      rw [Polynomial.degree_eq_natDegree M.2.1.ne_zero, M.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hvd)
    have hdeg : (M.1 + split1K (hc_fn i)).natDegree = m - Kcod := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [M.2.2]; exact hvd), M.2.2]
    exact ⟨M.2.1.add_of_left hlt, by omega, hdeg⟩
  have hscaled (A : K[X]) :
      masked h d (A^2+X*(C (c:K)*M.1)^2) =
      masked hc_fn d ((C (c:K)⁻¹ * A)^2 + X*M.1^2) := by
    rw [← masked_C_mul h d _ hcinv2]
    congr 1
    have hcc : C ((c:K)⁻¹^2) * C (c:K)^2 = (1 : K[X]) := by
      rw [← C_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ c.ne_zero, one_pow, map_one]
    rw [C_pow] at hcc
    rw [C_pow,mul_pow,mul_pow]
    linear_combination (X*M.1^2)*hcc
  simp_rw [hscaled]
  refine abs_sum_monicDegK_le_subBox_avg_scaled (m := m) (Kcod := Kcod) hK1 (by omega) c.ne_zero
    (fun G => masked hc_fn d (G^2+X*M.1^2)) (splitVdCRhsK S) (fun F₀_base => ?_)
  set α := (m - (2 * Kcod - 1) + 1) / 2; set β := (m - (2 * Kcod - 1)) / 2
  have hαβ : α + β = m - (2 * Kcod - 1) := by dsimp only [α, β]; omega
  have hcase : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  apply subBox hinj_c M.1 D R₀ S hR hd hdD
    (fun v hv => ⟨(hM_pos v hv).1,(hM_pos v hv).2.1⟩) hfull
  intro _hv
  refine ⟨fun i => evenInfSignK (F₀_base.1 /ₘ d i) (C (c:K) * ((M.1+split1K (hc_fn i)) /ₘ d i)),
    fun i => abs_evenInfSignK _ _, ?_⟩
  intro x hx i
  dsimp only
  intro _ Z hcop hW
  have hud : (split0K (hc_fn i)).natDegree ≤ shiftMaxDegK h := le_trans (splitK_deg_le_shiftMaxDegK hc_fn i).1 hmax_c
  rw [mem_subBoxK_iff] at hx
  set x₀ := splitPairK (Polynomial.C (c : K)⁻¹ * F₀_base.1)
  set δp : K[X] × K[X] := (x.1 + x₀.1, x.2 + x₀.2)
  have hδ0 : δp ∈ subBoxK α β 0 := by rw [mem_subBoxK_iff]; simpa [δp] using hx
  have hδmem : frobNormMapK δp ∈ Polynomial.degreeLT K (m - (2 * Kcod - 1)) := by
    have := (mem_subBoxK_zero_iff_frobNormMapK_mem hcase δp).mp hδ0; rwa [hαβ] at this
  set δ' := Polynomial.C (c : K) * frobNormMapK δp + Polynomial.C (c : K) * split0K (hc_fn i)
  have hF0_eq : Polynomial.C (c : K)⁻¹ * (F₀_base.1 + δ') = frobNormMapK x + split0K (hc_fn i) := by
    have hx_eq : x = x₀ + δp := Prod.ext
      (by dsimp only [δp]; calc x.1 = x.1 + (x₀.1 + x₀.1) := by rw [add_self_polyK, add_zero]
        _ = x₀.1 + (x.1 + x₀.1) := by ring)
      (by dsimp only [δp]; calc x.2 = x.2 + (x₀.2 + x₀.2) := by rw [add_self_polyK, add_zero]
        _ = x₀.2 + (x.2 + x₀.2) := by ring)
    have hfx : frobNormMapK x = Polynomial.C (c : K)⁻¹ * F₀_base.1 + frobNormMapK δp := by
      conv_lhs => rw [hx_eq, frobNormMapK_add, frobNormMapK_splitPairK]
    rw [hfx]; dsimp only [δ']
    have hcc : Polynomial.C (c : K)⁻¹ * Polynomial.C (c : K) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ c.ne_zero, map_one]
    rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc, hcc, one_mul, one_mul, add_assoc]
  have hδ'_deg : δ'.natDegree ≤ m - 2 * Kcod := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ((Polynomial.natDegree_C_mul_le _ _).trans (by omega)))
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    by_cases h0 : frobNormMapK δp = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · have h1 := natDegree_lt_of_mem_degreeLTK hδmem h0; omega
  have hh := hM_pos _ (mem_image.mpr ⟨i,mem_univ _,rfl⟩)
  rw [← hF0_eq] at hcop hW ⊢
  exact quotient_sign c.ne_zero hK1 F₀_base.2.1 F₀_base.2.2 hh.1 hh.2.2
    (hd i) (hshort i) hδ'_deg hcop hW

end LiouvilleActualRow
