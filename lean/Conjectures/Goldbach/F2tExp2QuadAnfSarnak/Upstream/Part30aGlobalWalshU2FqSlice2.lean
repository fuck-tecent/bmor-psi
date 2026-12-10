import Conjectures.Goldbach.F2tExp2QuadAnfSarnak.Upstream.Part30aGlobalWalshU2FqSlice1
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.Goldbach.F2tExp2QuadAnfSarnak.Upstream.Part29dQuadrantExp2AssemblyFq

namespace Char2Chowla.Part30a

open Polynomial Finset
open Char2Chowla.Part1
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A
open Char2Chowla.Part27a3B
open Char2Chowla.Part27b1A
open Char2Chowla.Part27b1
open Char2Chowla.Part27b2A
open Char2Chowla.Part27b2C
open Char2Chowla.Part27b2CS
open Char2Chowla.Part27b2D
open Char2Chowla.Part29a
open Char2Chowla.Part29b
open Char2Chowla.Part29c1
open Char2Chowla.Part29d
open scoped Classical

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

theorem abs_fullSpacePhaseCorrK_le_fullSpacePhaseFibreL1K {L : ℕ} (h : Fin L → K[X])
    (n : ℕ) (Φ : K[X] → ZMod 2) :
    |fullSpacePhaseCorrK K h n Φ| ≤ fullSpacePhaseFibreL1K K h n Φ := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  unfold fullSpacePhaseCorrK fullSpacePhaseFibreL1K
  by_cases hev : Even n
  · rw [ite_eq_left hev]
    have hnm_ex : ∃ m, n = 2 * m := by obtain ⟨k, hk⟩ := hev; exact ⟨k, by omega⟩
    obtain ⟨m, rfl⟩ := hnm_ex
    let _ : Fintype (MonicDegK K (2 * m)) := fintypeMonicDegK K (2 * m)
    let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    have hdiv : 2 * m / 2 = m := by omega
    rw [hdiv]
    have hsum : (∑ F : MonicDegK K (2 * m), (∏ i : Fin L, muK (F.1 + h i)) * signZ2 (Φ F.1)) =
        ∑ F₁ : Polynomial.degreeLT K m, evenPhaseFibreSumK h m Φ F₁.1 := by
      have heq := Fintype.sum_equiv (frobSplitEquivEvenK (K := K) m)
        (fun F => (∏ i : Fin L, muK (F.1 + h i)) * signZ2 (Φ F.1))
        (fun p => (∏ i : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2 + h i)) *
          signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2)))
        (fun F => by
          have hsp := (frobenius_split_exists_K F.1).symm
          simp only [frobSplitEquivEvenK, Equiv.coe_fn_mk]
          congr 1
          · exact Finset.prod_congr rfl (fun i _ => by conv_lhs => rw [← hsp])
          · congr 1; conv_lhs => rw [← hsp])
      rw [heq, Fintype.sum_prod_type_right]; rfl
    rw [hsum, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (qK K : ℝ) ^ (2 * m))]
    unfold evenFullSpacePhaseFibreL1K
    have hpow : (qK K : ℝ) ^ (2 * m) = (qK K : ℝ) ^ m * (qK K : ℝ) ^ m := by rw [two_mul, pow_add]
    rw [hpow, ← Finset.sum_div, one_div_mul_eq_div,
      show (1 / (qK K : ℝ) ^ m) * ((∑ i : Polynomial.degreeLT K m, (|evenPhaseFibreSumK h m Φ i.1| : ℝ)) / (qK K : ℝ) ^ m) =
        (∑ i : Polynomial.degreeLT K m, (|evenPhaseFibreSumK h m Φ i.1| : ℝ)) / ((qK K : ℝ) ^ m * (qK K : ℝ) ^ m) by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← Int.cast_abs]; exact_mod_cast Finset.abs_sum_le_sum_abs _ _
  · rw [ite_eq_right hev]
    rw [Nat.not_even_iff_odd] at hev
    obtain ⟨m, rfl⟩ := hev
    let _ : Fintype (MonicDegK K (2 * m + 1)) := fintypeMonicDegK K (2 * m + 1)
    let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    have hdiv : (2 * m + 1) / 2 = m := by omega
    rw [hdiv]
    have hsum : (∑ F : MonicDegK K (2 * m + 1), (∏ i : Fin L, muK (F.1 + h i)) * signZ2 (Φ F.1)) =
        ∑ F₁ : MonicDegK K m, oddPhaseFibreSumK h m Φ F₁.1 := by
      have heq := Fintype.sum_equiv (frobSplitEquivOddK (K := K) m)
        (fun F => (∏ i : Fin L, muK (F.1 + h i)) * signZ2 (Φ F.1))
        (fun p => (∏ i : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2 + h i)) *
          signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2)))
        (fun F => by
          have hsp := (frobenius_split_exists_K F.1).symm
          simp only [frobSplitEquivOddK, Equiv.coe_fn_mk]
          congr 1
          · exact Finset.prod_congr rfl (fun i _ => by conv_lhs => rw [← hsp])
          · congr 1; conv_lhs => rw [← hsp])
      rw [heq, Fintype.sum_prod_type_right]; rfl
    rw [hsum, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (qK K : ℝ) ^ (2 * m + 1))]
    unfold oddFullSpacePhaseFibreL1K
    have hpow : (qK K : ℝ) ^ (2 * m + 1) = (qK K : ℝ) ^ m * (qK K : ℝ) ^ (m + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hpow, ← Finset.sum_div, one_div_mul_eq_div,
      show (1 / (qK K : ℝ) ^ m) * ((∑ i : MonicDegK K m, (|oddPhaseFibreSumK h m Φ i.1| : ℝ)) / (qK K : ℝ) ^ (m + 1)) =
        (∑ i : MonicDegK K m, (|oddPhaseFibreSumK h m Φ i.1| : ℝ)) / ((qK K : ℝ) ^ m * (qK K : ℝ) ^ (m + 1)) by ring]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← Int.cast_abs]; exact_mod_cast Finset.abs_sum_le_sum_abs _ _

theorem subBox_twisted_avg_le_splitVdCRhs_K {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    {F₁ : K[X]} (hM_pos : ∀ v ∈ fibreShiftsK h, (F₁ + v).Monic ∧ 1 ≤ (F₁ + v).natDegree)
    {m_box j₀ : ℕ} (x₀ : K[X] × K[X])
    (εof : K[X] → K[X] → ℤ) (hε_abs : ∀ v u, |εof v u| = 1)
    (hsingle : ∀ x ∈ subBoxK ((m_box + 1) / 2) (m_box / 2) x₀, ∀ v ∈ fibreShiftsK h, ∀ u ∈ uShiftsAtK h v,
      muK ((frobNormMapK x + u) ^ 2 + Polynomial.X * (F₁ + v) ^ 2) =
        εof v u * chiSingleHcanK (F₁ + v) u x *
          ∏ P ∈ irredSuppK (sqfreePartK (F₁ + v)), chiMultiPK (F₁ + v) {u} P x)
    (S : AdmissibleSplitK h F₁ m_box j₀)
    {Ψ : (K[X] × K[X]) → ZMod 2} (hΨ : ANFDegreeLeK 2 Ψ) :
    (|∑ x ∈ subBoxK ((m_box + 1) / 2) (m_box / 2) x₀,
        (((∏ i : Fin L, muK (frobNormMapK x ^ 2 + Polynomial.X * F₁ ^ 2 + h i)) * signZ2 (Ψ x) : ℤ) : ℝ)|) ≤
      splitVdCRhsK S * (qK K : ℝ) ^ m_box := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set α := (m_box + 1) / 2; set β := m_box / 2
  have hαβ : α + β = m_box := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  obtain ⟨ε, fR, hε1, hfR1, hfR_per, hloc, hfac⟩ :=
    multi_fibre_crt_split_K hinj hM_pos εof hε_abs hsingle S.hbadR S.hsqfR
      S.hBs_mon S.hQmon S.hBs_pw S.hBsR S.hQR S.hBsQ S.hcover S.hsub
  let vOf : K[X] → K[X] := fun P =>
    if hex : ∃ v ∈ fibreShiftsK h, P ∈ irredSuppK (sqfreePartK (F₁ + v))
    then Classical.choose hex else 0
  let Mof : K[X] → K[X] := fun P => F₁ + vOf P
  let Uof : K[X] → Finset K[X] := fun P => uShiftsAtK h (vOf P)
  have hBpm : S.Bs.prod.Monic := by
    have aux : ∀ l : List K[X], (∀ B ∈ l, B.Monic) → l.prod.Monic := fun l => by
      induction l with
      | nil => intro _; exact Polynomial.monic_one
      | cons B rest ih => intro hm; exact (hm B List.mem_cons_self).mul (ih (fun Q hQ => hm Q (List.mem_cons_of_mem B hQ)))
    exact aux S.Bs S.hBs_mon
  let data : FibreSplitDataK K := {
    α := α, β := β, hbal := hbal, x₀ := x₀, L := L, t := S.Bs.length, j₀ := j₀,
    R := S.R, B := fun r => S.Bs[r.1], Qstar := S.Qstar, fR := fR, compM := Mof, compU := Uof,
    hRm := S.hRm, hRdegA := by have := S.hRdeg; omega, hRdegB := by have := S.hRdeg; omega,
    hfR_abs := hfR1,
    hfR_inv := fun x t₁ t₂ => hfR_per x (S.R * t₁, S.R * t₂) ⟨t₁, rfl⟩ ⟨t₂, rfl⟩,
    hBm := fun r => S.hBs_mon _ (List.getElem_mem r.2),
    hBdeg := fun r => by rw [hαβ]; exact S.hBs_deg _ (List.getElem_mem r.2),
    hQmon := S.hQmon, hQsqf := S.hQsqf,
    hQdegA := S.hQdeg_ge, hQdegB := by have := S.hQdeg_ge; omega,
    hQdeg_lt := by rw [hαβ]; exact S.hQdeg_lt, hQdeg1 := S.hQdeg1,
    hcopRQ := S.hQR.symm, hcopBQ := fun r => S.hBsQ _ (List.getElem_mem r.2),
    hQ_good := fun P hP => by
      have hPQ : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_right ((mem_irredSuppK_iff S.hQmon.ne_zero).mp hP).2.2 _
      have hPmem : P ∈ irredSuppK (S.Bs.prod * S.Qstar) :=
        (mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
          ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPQ⟩
      obtain ⟨h1, h2, h3, h4, h5⟩ := hloc P hPmem
      exact ⟨h1, h2, S.hQ_large P hP, Finset.card_pos.mp h3, h4, h5⟩,
    hB_U := fun r P hP => by
      have hBr := List.getElem_mem r.2
      have hPB : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_left
        (dvd_trans ((mem_irredSuppK_iff (S.hBs_mon _ hBr).ne_zero).mp hP).2.2 (List.dvd_prod hBr)) _
      have hPmem : P ∈ irredSuppK (S.Bs.prod * S.Qstar) :=
        (mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
          ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPB⟩
      exact (hloc P hPmem).2.2.2.1 }
  have hsum_abs : |∑ x ∈ subBoxK α β x₀,
      (∏ i : Fin L, muK (frobNormMapK x ^ 2 + Polynomial.X * F₁ ^ 2 + h i)) * signZ2 (Ψ x)| =
      |subBoxTwistedSumK data Ψ| := by
    have hprod_fin : ∀ x, (S.Bs.map (fun B => chiProdK Mof Uof B x)).prod =
        ∏ r : Fin S.Bs.length, chiProdK Mof Uof (S.Bs[r.1]) x := fun x => by
      rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem (by simp) (fun i _ _ => by simp)
    have hsum_eq : (∑ x ∈ subBoxK α β x₀,
        (∏ i : Fin L, muK (frobNormMapK x ^ 2 + Polynomial.X * F₁ ^ 2 + h i)) * signZ2 (Ψ x)) =
        ε * subBoxTwistedSumK data Ψ := by
      unfold subBoxTwistedSumK; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [hfac x hx, hprod_fin x]; dsimp only [data]; ring
    rw [hsum_eq, abs_mul, hε1, one_mul]
  have hvdc := prop_multifibre_vdc_twisted_Fq data hΨ
  have hmBox : data.mBox = m_box := hαβ
  have hpow_le : ((|subBoxTwistedSumK data Ψ| : ℝ) / (qK K : ℝ) ^ m_box) ^ (2 ^ data.kSteps) ≤
      data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm) := by
    simpa [hmBox] using hvdc
  have hroot : (|subBoxTwistedSumK data Ψ| : ℝ) / (qK K : ℝ) ^ m_box ≤
      (data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)) ^
        (1 / ((2 ^ data.kSteps : ℕ) : ℝ)) := by
    have hle := Real.rpow_le_rpow (by positivity) hpow_le (by positivity : (0 : ℝ) ≤ 1 / ((2 ^ data.kSteps : ℕ) : ℝ))
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel (by positivity : ((2 ^ data.kSteps : ℕ) : ℝ) ≠ 0), Real.rpow_one] at hle
    exact hle
  have hsum_absR : |∑ x ∈ subBoxK α β x₀,
      (((∏ i : Fin L, muK (frobNormMapK x ^ 2 + Polynomial.X * F₁ ^ 2 + h i)) * signZ2 (Ψ x) : ℤ) : ℝ)| =
      (|subBoxTwistedSumK data Ψ| : ℝ) := by
    rw [← Int.cast_sum, ← Int.cast_abs, hsum_abs, Int.cast_abs]
  rw [hsum_absR, ← div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ m_box)]
  refine hroot.trans_eq ?_
  unfold splitVdCRhsK FibreSplitDataK.E_ind FibreSplitDataK.diagTerm FibreSplitDataK.divTerm
    FibreSplitDataK.stabTerm FibreSplitDataK.walshTerm FibreSplitDataK.maxBinInv
    FibreSplitDataK.omegaStar FibreSplitDataK.kSteps
  simp only [hmBox]; rfl

theorem even_twisted_avg_le_splitVdCRhs_K {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    (c : Kˣ) {m Kcod j₀ : ℕ} (hK1 : 1 ≤ Kcod) (hKm : 2 * Kcod + 2 + shiftMaxDegK h ≤ m)
    {M : MonicDegK K (m - Kcod)} (hHK : shiftMaxDegK h + 1 ≤ m - Kcod)
    (S : AdmissibleSplitK (fun i => Polynomial.C ((c : K)⁻¹ ^ 2) * h i) M.1 (m - (2 * Kcod - 1)) j₀)
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    (|evenPhaseFibreSumK h m Φ (Polynomial.C (c : K) * M.1)| : ℝ) / (qK K : ℝ) ^ m ≤ splitVdCRhsK S := by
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
  have hsum_sc : evenPhaseFibreSumK h m Φ (Polynomial.C (c : K) * M.1) =
      letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
      ∑ F₀ : MonicDegK K m,
        (∏ i : Fin L, muK ((Polynomial.C (c : K)⁻¹ * F₀.1) ^ 2 + Polynomial.X * M.1 ^ 2 + hc_fn i)) *
          signZ2 (Φ ((Polynomial.C (c : K) * (Polynomial.C (c : K)⁻¹ * F₀.1)) ^ 2 +
            Polynomial.X * (Polynomial.C (c : K) * M.1) ^ 2)) := by
    unfold evenPhaseFibreSumK
    refine Finset.sum_congr rfl (fun F₀ _ => ?_)
    congr 1
    · refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [← muK_C_mul hcinv2 (F₀.1 ^ 2 + Polynomial.X * (Polynomial.C (c : K) * M.1) ^ 2 + h i)]
      congr 1; dsimp only [hc_fn]
      have hcc : Polynomial.C ((c : K)⁻¹ ^ 2) * (Polynomial.C (c : K)) ^ 2 = 1 := by
        rw [← Polynomial.C_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ c.ne_zero, one_pow, map_one]
      rw [Polynomial.C_pow] at hcc
      rw [mul_pow, mul_pow, Polynomial.C_pow]
      linear_combination (Polynomial.X * M.1 ^ 2) * hcc
    · congr 2; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ c.ne_zero, map_one, one_mul]
  rw [hsum_sc, Int.cast_sum]
  refine abs_sum_monicDegK_le_subBox_avg_scaled (m := m) (Kcod := Kcod) hK1 (by omega) c.ne_zero
    (fun G => (∏ i : Fin L, muK (G ^ 2 + Polynomial.X * M.1 ^ 2 + hc_fn i)) *
      signZ2 (Φ ((Polynomial.C (c : K) * G) ^ 2 + Polynomial.X * (Polynomial.C (c : K) * M.1) ^ 2)))
    (splitVdCRhsK S) (fun F₀_base => ?_)
  set α := (m - (2 * Kcod - 1) + 1) / 2; set β := (m - (2 * Kcod - 1)) / 2
  have hαβ : α + β = m - (2 * Kcod - 1) := by dsimp only [α, β]; omega
  have hcase : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  refine subBox_twisted_avg_le_splitVdCRhs_K hinj_c (fun v hv => ⟨(hM_pos v hv).1, (hM_pos v hv).2.1⟩)
    (splitPairK (Polynomial.C (c : K)⁻¹ * F₀_base.1))
    (fun v _ => evenInfSignK F₀_base.1 (Polynomial.C (c : K) * (M.1 + v)))
    (fun v _ => abs_evenInfSignK _ _) (fun x hx v hv u hu => ?_) S
    (quad_step1_pullback_anf2 hΦ (c : K) (Polynomial.C (c : K) * M.1))
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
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
  exact single_crt_split_of_sign_K (hM_pos v hv).1 _ _ (fun W hcop hW => by
    have hcop' : IsCoprime (F₀_base.1 + δ') (M.1 + v) := by
      have hsc : F₀_base.1 + δ' = Polynomial.C (c : K) * (frobNormMapK x + split0K (hc_fn i)) := by
        rw [← hF0_eq, ← mul_assoc, ← map_mul, mul_inv_cancel₀ c.ne_zero, map_one, one_mul]
      rw [hsc]
      have hcopC : IsCoprime (Polynomial.C (c : K)) (M.1 + v) :=
        ⟨Polynomial.C (c : K)⁻¹, 0, by rw [zero_mul, add_zero, ← map_mul, inv_mul_cancel₀ c.ne_zero, map_one]⟩
      exact hcopC.mul_left hcop
    have hmu_eq : muK ((frobNormMapK x + split0K (hc_fn i)) ^ 2 + Polynomial.X * (M.1 + v) ^ 2) =
        muK ((F₀_base.1 + δ') ^ 2 + Polynomial.X * (Polynomial.C (c : K) * (M.1 + v)) ^ 2) := by
      rw [← muK_C_mul hcinv2 ((F₀_base.1 + δ') ^ 2 + Polynomial.X * (Polynomial.C (c : K) * (M.1 + v)) ^ 2)]
      congr 1; rw [← hF0_eq]
      have hcc : Polynomial.C ((c : K)⁻¹ ^ 2) * (Polynomial.C (c : K)) ^ 2 = 1 := by
        rw [← Polynomial.C_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ c.ne_zero, one_pow, map_one]
      rw [mul_pow, mul_pow, ← Polynomial.C_pow]; linear_combination -(Polynomial.X * (M.1 + v) ^ 2) * hcc
    rw [hmu_eq]; rw [← hF0_eq] at hW ⊢
    exact muK_frob_single_even F₀_base.2.1 F₀_base.2.2 c.ne_zero (hM_pos v hv).1 (hM_pos v hv).2.2 rfl
      (by have := (hM_pos v hv).2.2; omega) (by have := (hM_pos v hv).2.2; omega) hcop' hW)

theorem odd_twisted_avg_le_splitVdCRhs_K {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    {m j₀ : ℕ} (hmH : shiftMaxDegK h + 1 ≤ m) {F₁ : MonicDegK K m}
    (S : AdmissibleSplitK h F₁.1 (m + 1) j₀)
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    (|oddPhaseFibreSumK h m Φ F₁.1| : ℝ) / (qK K : ℝ) ^ (m + 1) ≤ splitVdCRhsK S := by
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hM_pos : ∀ v ∈ fibreShiftsK h, (F₁.1 + v).Monic ∧ 1 ≤ (F₁.1 + v).natDegree ∧ (F₁.1 + v).natDegree = m := by
    intro v hv; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
    have hvd : (split1K (h i)).natDegree < m := by have := (splitK_deg_le_shiftMaxDegK h i).2; omega
    have hlt : (split1K (h i)).degree < F₁.1.degree := by
      rw [Polynomial.degree_eq_natDegree F₁.2.1.ne_zero, F₁.2.2]
      exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hvd)
    have hdeg : (F₁.1 + split1K (h i)).natDegree = m := by
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [F₁.2.2]; exact hvd), F₁.2.2]
    exact ⟨F₁.2.1.add_of_left hlt, by omega, hdeg⟩
  set α := (m + 1 + 1) / 2; set β := (m + 1) / 2
  have hαβ : α + β = m + 1 := by dsimp only [α, β]; omega
  have hcase : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  have hsum_eq : oddPhaseFibreSumK h m Φ F₁.1 =
      ∑ x ∈ subBoxK α β 0,
        (∏ i : Fin L, muK (frobNormMapK x ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i)) *
          signZ2 (Φ (frobNormMapK x ^ 2 + Polynomial.X * F₁.1 ^ 2)) := by
    unfold oddPhaseFibreSumK
    refine Finset.sum_bij (fun F₀ _ => splitPairK F₀.1) ?_ ?_ ?_ (fun F₀ _ => by rw [frobNormMapK_splitPairK])
    · intro F₀ _
      exact (mem_subBoxK_zero_iff_frobNormMapK_mem hcase _).mpr (by rw [hαβ, frobNormMapK_splitPairK]; exact F₀.2)
    · intro a _ b _ heq
      exact Subtype.ext (by rw [← frobNormMapK_splitPairK a.1, ← frobNormMapK_splitPairK b.1, heq])
    · intro x hx
      have hm' := (mem_subBoxK_zero_iff_frobNormMapK_mem hcase x).mp hx; rw [hαβ] at hm'
      exact ⟨⟨frobNormMapK x, hm'⟩, Finset.mem_univ _, splitPairK_frobNormMapK x⟩
  rw [hsum_eq, div_le_iff₀ (by positivity), Int.cast_sum]
  dsimp only [α, β]
  have hΨ : ANFDegreeLeK 2 (fun x : K[X] × K[X] => Φ (frobNormMapK x ^ 2 + Polynomial.X * F₁.1 ^ 2)) := by
    have h1 := quad_step1_pullback_anf2 hΦ (1 : K) F₁.1
    simpa only [map_one, one_mul] using h1
  refine subBox_twisted_avg_le_splitVdCRhs_K hinj (fun v hv => ⟨(hM_pos v hv).1, (hM_pos v hv).2.1⟩)
    0 (fun _ _ => oddInfSignK K m) (fun _ _ => abs_oddInfSignK m) (fun x hx v hv u hu => ?_) S hΨ
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
  have hud : (split0K (h i)).natDegree ≤ shiftMaxDegK h := (splitK_deg_le_shiftMaxDegK h i).1
  have hfx_mem : frobNormMapK x ∈ Polynomial.degreeLT K (m + 1) := by
    have hm' := (mem_subBoxK_zero_iff_frobNormMapK_mem hcase x).mp hx; rwa [hαβ] at hm'
  have hle_m : (frobNormMapK x + split0K (h i)).natDegree ≤ m := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by omega))
    by_cases h0 : frobNormMapK x = 0
    · rw [h0, Polynomial.natDegree_zero]; omega
    · have := natDegree_lt_of_mem_degreeLTK hfx_mem h0; omega
  exact single_crt_split_of_sign_K (hM_pos v hv).1 _ _ (fun W hcop hW =>
    muK_frob_single_odd (by omega) hle_m (hM_pos v hv).1 (hM_pos v hv).2.2 hcop hW)

theorem largePrimesK_sum_le_30 {L d j₀ : ℕ} (h : Fin L → K[X]) {M : K[X]}
    (hM_mon : ∀ v ∈ fibreShiftsK h, (M + v).Monic ∧ (M + v).natDegree = d) :
    (∑ P ∈ largePrimesK h M j₀, P.natDegree) ≤ L * d := by
  have hsum_biUnion : ∀ (s : Finset K[X]) (t : K[X] → Finset K[X]),
      (∑ x ∈ s.biUnion t, x.natDegree) ≤ ∑ i ∈ s, ∑ x ∈ t i, x.natDegree := fun s t => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := Polynomial.natDegree); omega
  calc (∑ P ∈ largePrimesK h M j₀, P.natDegree)
      ≤ ∑ v ∈ fibreShiftsK h, ∑ P ∈ (irredSuppK (sqfreePartK (M + v))).filter
          (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ badShiftPolyK h)), P.natDegree := hsum_biUnion _ _
    _ ≤ ∑ _v ∈ fibreShiftsK h, d := Finset.sum_le_sum (fun v hv => by
        set Ssf := irredSuppK (sqfreePartK (M + v))
        calc (∑ P ∈ Ssf.filter _, P.natDegree) ≤ ∑ P ∈ Ssf, P.natDegree :=
              Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
          _ = (sqfreePartK (M + v)).natDegree := by
              rw [sqfreePartK_eq_prod_irredSuppK,
                Polynomial.natDegree_prod_of_monic Ssf _ (fun _ hP => monic_of_mem_irredSuppK hP)]
          _ ≤ d := by
              rw [← (hM_mon v hv).2]
              exact Polynomial.natDegree_le_of_dvd
                ⟨sqfullPartK (M + v), monic_eq_sqfreePartK_mul_sqfullPartK (hM_mon v hv).1⟩
                (hM_mon v hv).1.ne_zero)
    _ = (fibreShiftsK h).card * d := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ L * d := Nat.mul_le_mul_right d (fibreShiftsK_card_le h)

theorem largePrimesK_sum_ge_of_one_fibre_30 {L d mBox j₀ hstar D₀ : ℕ} (hL : 1 ≤ L)
    (h : Fin L → K[X]) {M : K[X]}
    (hM_mon : ∀ v ∈ fibreShiftsK h, (M + v).Monic ∧ (M + v).natDegree = d)
    (hsqf : ∀ v ∈ fibreShiftsK h, (sqfullPartK (M + v)).natDegree ≤ hstar)
    (hsm : ∀ v ∈ fibreShiftsK h, (j0SmoothSqfK j₀ (M + v)).natDegree ≤ D₀)
    (hR_le : (badShiftPolyK h).natDegree + hstar + D₀ + (mBox + 1) / 2 ≤ d) :
    (mBox + 1) / 2 ≤ ∑ P ∈ largePrimesK h M j₀, P.natDegree := by
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (fibreShiftsK_card_pos hL h)
  set Ssf := irredSuppK (sqfreePartK (M + v₀))
  set S₁ := Ssf.filter (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ badShiftPolyK h))
  have htot : d = (sqfullPartK (M + v₀)).natDegree + ∑ P ∈ Ssf, P.natDegree := by
    have h1 := monic_eq_sqfreePartK_mul_sqfullPartK (hM_mon v₀ hv₀).1
    have h2 : (M + v₀).natDegree = (sqfreePartK (M + v₀)).natDegree + (sqfullPartK (M + v₀)).natDegree := by
      conv_lhs => rw [h1]; exact Polynomial.natDegree_mul (sqfreePartK_monic _).ne_zero (sqfullPartK_monic _).ne_zero
    have h3 : (sqfreePartK (M + v₀)).natDegree = ∑ P ∈ Ssf, P.natDegree := by
      rw [sqfreePartK_eq_prod_irredSuppK]
      exact Polynomial.natDegree_prod_of_monic Ssf _ (fun _ hP => monic_of_mem_irredSuppK hP)
    rw [(hM_mon v₀ hv₀).2] at h2; omega
  have hbad_le : (∑ P ∈ Ssf.filter (fun P => P ∣ badShiftPolyK h), P.natDegree) ≤ (badShiftPolyK h).natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd ((prod_monic_primes_dvd_iff_K
      (S := Ssf.filter (fun P => P ∣ badShiftPolyK h))
      (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
      (fun _ hP => prime_of_mem_irredSuppK (Finset.mem_filter.mp hP).1) (badShiftPolyK h)).mpr
      (fun _ hP => (Finset.mem_filter.mp hP).2)) (badShiftPolyK_ne_zero h)
    rwa [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)] at hle
  have hsm_le : (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₀), P.natDegree) ≤ D₀ := by
    have hdeg : (j0SmoothSqfK j₀ (M + v₀)).natDegree = ∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₀), P.natDegree := by
      unfold j0SmoothSqfK
      exact Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
    rw [← hdeg]; exact hsm v₀ hv₀
  have hcov : Ssf ⊆ S₁ ∪ Ssf.filter (fun P => P.natDegree ≤ j₀) ∪ Ssf.filter (fun P => P ∣ badShiftPolyK h) :=
    fun P hP => by
      by_cases h1 : P.natDegree ≤ j₀
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h1⟩))
      · by_cases h2 : P ∣ badShiftPolyK h
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, by omega, h2⟩))
  have hsum_cov : ∑ P ∈ Ssf, P.natDegree ≤ (∑ P ∈ S₁, P.natDegree) +
      (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₀), P.natDegree) +
      (∑ P ∈ Ssf.filter (fun P => P ∣ badShiftPolyK h), P.natDegree) := by
    have h1 := Finset.sum_le_sum_of_subset hcov (f := Polynomial.natDegree)
    have h2 := Finset.sum_union_inter (s₁ := S₁ ∪ Ssf.filter (fun P => P.natDegree ≤ j₀))
      (s₂ := Ssf.filter (fun P => P ∣ badShiftPolyK h)) (f := Polynomial.natDegree)
    have h3 := Finset.sum_union_inter (s₁ := S₁) (s₂ := Ssf.filter (fun P => P.natDegree ≤ j₀)) (f := Polynomial.natDegree)
    omega
  have hS1_sub : S₁ ⊆ largePrimesK h M j₀ := fun P hP => Finset.mem_biUnion.mpr ⟨v₀, hv₀, hP⟩
  have hS1_le := Finset.sum_le_sum_of_subset hS1_sub (f := Polynomial.natDegree)
  have := hsqf v₀ hv₀; omega

theorem good_row_odd_twisted_avg_le_pow {L A E_A m j₁ K_gap hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hm48 : 48 ≤ m) (hmH : shiftMaxDegK h + 1 ≤ m)
    (hK1 : 1 ≤ K_gap) (hjK : j₁ ≤ K_gap) (hKm : K_gap ≤ m + 1)
    (hE : 2 * A * 2 ^ (6 * L + 1) + 1 ≤ E_A)
    (hR_sum : (badShiftPolyK h).natDegree + L * hstar + L * D₀ ≤ (m + 1) / 6)
    (hpack_fit : (2 * L + 1) * j₁ ≤ m)
    (hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hW16 : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁)
    (hqmb16 : (qK K : ℝ) ^ (-(((m + 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    {F₁ : MonicDegK K m}
    (hgood : ¬ isBadRowOddK h m j₁ K_gap hstar D₀ F₁.1)
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    (|oddPhaseFibreSumK h m Φ F₁.1| : ℝ) / (qK K : ℝ) ^ (m + 1) ≤
      vdcPowConst (2 * L) L L / (m : ℝ) ^ A := by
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
  have hsqf : ∀ v ∈ fibreShiftsK h, (sqfullPartK (F₁.1 + v)).natDegree ≤ hstar := fun v hv => (hgood v hv).1
  have hsm : ∀ v ∈ fibreShiftsK h, (j0SmoothSqfK j₁ (F₁.1 + v)).natDegree ≤ D₀ := fun v hv => (hgood v hv).2.1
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
    largePrimesK_sum_ge_of_one_fibre_30 hL h hM_mon hsqf hsm (by
      have h1 : hstar ≤ L * hstar := Nat.le_mul_of_pos_left hstar hL
      have h2 : D₀ ≤ L * D₀ := Nat.le_mul_of_pos_left D₀ hL; omega)
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := m + 1) (K_gap := K_gap) (m := m)
      (by omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₁ ≤ m + 1 :=
    rest_cap_of_no_top_K hjK hKm hS_deg_le hS_no_top
  let S := buildSplitOfTargetK h (fun v hv => (hM_mon v hv).1) hsqf hsm (by omega)
    hTsub hTge hTlt hT1 hrest_cap
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ L * m := largePrimesK_sum_le_30 h hM_mon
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
  have hRgap : (m + 1) / 16 ≤ (m + 1) - 2 * S.R.natDegree := by
    have hRp := (smallBadModK_props h (fun v hv => (hM_mon v hv).1) hsqf hsm).2.1
    change (m + 1) / 16 ≤ (m + 1) - 2 * (smallBadModK h F₁.1 j₁).natDegree; omega
  have hRterm : (qK K : ℝ) ^ (-(((m + 1) - 2 * S.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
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
  exact (odd_twisted_avg_le_splitVdCRhs_K hinj hmH S hΦ).trans
    (splitVdCRhsK_le_of_params_pow (t_max := 2 * L) (M_cnt := L) (A := A) (E_A := E_A)
      (m := m) (K_gap := K_gap) hL hL (by omega) S ht_le
      (by simpa [show 3 * (2 * L) + 1 = 6 * L + 1 by ring] using hE)
      hsumB hωm hqj1 hRterm hbr)

theorem good_row_even_twisted_avg_le_pow {L A E_A m κ₀ j₁ K_gap hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hκ1 : 1 ≤ κ₀) (hm_box48 : 48 + 2 * κ₀ ≤ m)
    (hmH : 2 * κ₀ + 2 + shiftMaxDegK h ≤ m)
    (hK1 : 1 ≤ K_gap) (hjK : j₁ ≤ K_gap) (hKm : 2 * κ₀ + K_gap ≤ m)
    (hE : 2 * A * 2 ^ (6 * L + 1) + 1 ≤ E_A)
    (hR_sum : badShiftDegMaxK h + L * hstar + L * D₀ ≤ (m - 2 * κ₀) / 6)
    (hpack_fit : (2 * L + 1) * (2 * κ₀ + j₁) ≤ m)
    (hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hW16 : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    {F₁ : Polynomial.degreeLT K m}
    (hgood : ¬ isBadRowEvenK h m κ₀ j₁ K_gap hstar D₀ F₁.1)
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    (|evenPhaseFibreSumK h m Φ F₁.1| : ℝ) / (qK K : ℝ) ^ m ≤
      vdcPowConst (2 * L) L L / (m : ℝ) ^ A := by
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
    congr 1; rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ c.ne_zero, map_one, one_mul]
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
    largePrimesK_sum_ge_of_one_fibre_30 hL hc_fn hM_mon hsqf hsm (by
      have h1 : hstar ≤ L * hstar := Nat.le_mul_of_pos_left hstar hL
      have h2 : D₀ ≤ L * D₀ := Nat.le_mul_of_pos_left D₀ hL; omega)
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := mBox) (K_gap := K_gap) (m := m)
      (by omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₁ ≤ mBox :=
    rest_cap_of_no_top_K hjK (by omega) hS_deg_le hS_no_top
  let S := buildSplitOfTargetK hc_fn (fun w hw => (hM_mon w hw).1) hsqf hsm (by omega)
    hTsub hTge hTlt hT1 hrest_cap
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ L * m :=
    (largePrimesK_sum_le_30 hc_fn hM_mon).trans (Nat.mul_le_mul_left L (Nat.sub_le m Kcod))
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
  have hRgap : (m - 2 * κ₀) / 16 ≤ mBox - 2 * S.R.natDegree := by
    have hRp := (smallBadModK_props hc_fn (fun w hw => (hM_mon w hw).1) hsqf hsm).2.1
    change (m - 2 * κ₀) / 16 ≤ mBox - 2 * (smallBadModK hc_fn M.1 j₁).natDegree; omega
  have hRterm : (qK K : ℝ) ^ (-((mBox - 2 * S.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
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
  rw [hF1_eq]
  exact (even_twisted_avg_le_splitVdCRhs_K hinj c hKcod1 (by omega) (by omega) S hΦ).trans
    (splitVdCRhsK_le_of_params_pow (t_max := 2 * L) (M_cnt := L) (A := A) (E_A := E_A)
      (m := m) (K_gap := K_gap) hL hL (by omega) S ht_le
      (by simpa [show 3 * (2 * L) + 1 = 6 * L + 1 by ring] using hE)
      hsumB hωm hqj1 hRterm hbr)

noncomputable def gramInnerTwistedEvenK {L : ℕ} (h : Fin L → K[X]) (m : ℕ)
    (Φ : K[X] → ZMod 2) (F₀ F₀' : K[X]) : ℤ :=
  letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  ∑ F₁ : Polynomial.degreeLT K m,
    (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
    (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
    signZ2 (Φ (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2) + Φ (F₀' ^ 2 + Polynomial.X * F₁.1 ^ 2))

noncomputable def gramInnerTwistedOddK {L : ℕ} (h : Fin L → K[X]) (m : ℕ)
    (Φ : K[X] → ZMod 2) (F₀ F₀' : K[X]) : ℤ :=
  letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  ∑ F₁ : MonicDegK K m,
    (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
    (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
    signZ2 (Φ (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2) + Φ (F₀' ^ 2 + Polynomial.X * F₁.1 ^ 2))

omit [Fintype K] [CharP K 2] in
theorem list_prod_monic_30 {Bs : List K[X]} (hBs : ∀ B ∈ Bs, B.Monic) : Bs.prod.Monic := by
  induction Bs with
  | nil => exact Polynomial.monic_one
  | cons B rest ih => exact (hBs B List.mem_cons_self).mul (ih (fun Q hQ => hBs Q (List.mem_cons_of_mem B hQ)))

omit [Fintype K] [CharP K 2] in
theorem list_prod_isCoprime_30 {Bs : List K[X]} {Q : K[X]}
    (h : ∀ B ∈ Bs, IsCoprime B Q) : IsCoprime Bs.prod Q := by
  induction Bs with
  | nil => exact isCoprime_one_left
  | cons B rest ih =>
    rw [List.prod_cons]
    exact (h B List.mem_cons_self).mul_left (ih (fun R hR => h R (List.mem_cons_of_mem B hR)))

theorem chiProdK_tdual_mul_30 (compγ : K[X] → K) (compIsTdiv : K[X] → Bool)
    (compCaff : K[X] → K[X] × K[X]) (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    {A B : K[X]} (hA : A ≠ 0) (hB : B ≠ 0) (hcop : IsCoprime A B) (x : K[X] × K[X]) :
    chiProdK_tdual compγ compIsTdiv compCaff compM compU (A * B) x =
      chiProdK_tdual compγ compIsTdiv compCaff compM compU A x *
      chiProdK_tdual compγ compIsTdiv compCaff compM compU B x := by
  unfold chiProdK_tdual
  have hdisj : Disjoint (irredSuppK A) (irredSuppK B) := by
    rw [Finset.disjoint_left]; intro P hPA hPB
    have hPr := prime_of_mem_irredSuppK hPA; have hPm := monic_of_mem_irredSuppK hPA
    exact hPr.not_isUnit (hcop.isUnit_of_dvd'
      ((dvd_iff_multK_pos hPm hPr hA).mpr (multK_pos_of_mem_irredSuppK hPA))
      ((dvd_iff_multK_pos hPm hPr hB).mpr (multK_pos_of_mem_irredSuppK hPB)))
  have hun : irredSuppK (A * B) = irredSuppK A ∪ irredSuppK B := by
    ext P; simp only [Finset.mem_union, mem_irredSuppK_iff (mul_ne_zero hA hB),
      mem_irredSuppK_iff hA, mem_irredSuppK_iff hB]
    constructor
    · rintro ⟨hPm, hPirr, hdvd⟩
      rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hPirr).dvd_or_dvd hdvd with h1 | h2
      · exact Or.inl ⟨hPm, hPirr, h1⟩
      · exact Or.inr ⟨hPm, hPirr, h2⟩
    · rintro (⟨hPm, hPirr, h1⟩ | ⟨hPm, hPirr, h2⟩)
      · exact ⟨hPm, hPirr, dvd_mul_of_dvd_left h1 B⟩
      · exact ⟨hPm, hPirr, dvd_mul_of_dvd_right h2 A⟩
  rw [hun, Finset.prod_union hdisj]

theorem chiProdK_tdual_list_prod_30 (compγ : K[X] → K) (compIsTdiv : K[X] → Bool)
    (compCaff : K[X] → K[X] × K[X]) (compM : K[X] → K[X]) (compU : K[X] → Finset K[X])
    (x : K[X] × K[X]) {Bs : List K[X]} (hBs_mon : ∀ B ∈ Bs, B.Monic) (hBs_pw : Bs.Pairwise IsCoprime) :
    chiProdK_tdual compγ compIsTdiv compCaff compM compU Bs.prod x =
      (Bs.map (fun B => chiProdK_tdual compγ compIsTdiv compCaff compM compU B x)).prod := by
  induction Bs with
  | nil =>
    simp only [List.prod_nil, List.map_nil, chiProdK_tdual]
    have h1 : irredSuppK (1 : K[X]) = ∅ := by
      ext P; simp only [Finset.notMem_empty, iff_false, mem_irredSuppK_iff one_ne_zero]
      rintro ⟨_, hIrr, hd⟩; exact hIrr.not_isUnit (isUnit_of_dvd_one hd)
    rw [h1, Finset.prod_empty]
  | cons B rest ih =>
    rcases List.pairwise_cons.mp hBs_pw with ⟨hBrest, hrestpw⟩
    have hBm := hBs_mon B List.mem_cons_self
    have hrestm := list_prod_monic_30 (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ))
    have hcopB : IsCoprime B rest.prod :=
      (list_prod_isCoprime_30 (fun Q hQ => (hBrest Q hQ).symm)).symm
    rw [List.prod_cons, chiProdK_tdual_mul_30 _ _ _ _ _ hBm.ne_zero hrestm.ne_zero hcopB,
      List.map_cons, List.prod_cons, ih (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ)) hrestpw]

noncomputable def tdualMultiFibreRK_30 {L : ℕ} (h : Fin L → K[X]) (c : K)
    (F₀ F₀' F₁_base R : K[X]) (x : K[X] × K[X]) : ℤ :=
  let γ := sqrtK c⁻¹
  ∏ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
    let G := condPolyK F₀ F₀' su.1 su.2
    let isTdiv := decide (Polynomial.X ∣ G)
    let M := tdualModK c G
    let c_aff := tdualCaffK c F₁_base isTdiv
    (∏ v ∈ vShiftsAtK h su.2,
      chiSingleHcanK M (tdualShiftK c isTdiv v) (tdualAffineK γ isTdiv c_aff x)) *
    (∏ P ∈ (irredSuppK (sqfreePartK M)).filter (fun P => P ∣ R),
      chiMultiPK_tdual γ isTdiv c_aff M (tdualUShiftsK c isTdiv h su.2) P x)

theorem abs_finset_prod_le_one_int_30 {ι : Type*} (s : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ s, |f i| ≤ 1) : |∏ i ∈ s, f i| ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, abs_mul]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith [abs_nonneg (f a), abs_nonneg (∏ i ∈ s, f i)]

theorem abs_tdualMultiFibreRK_le_one_30 {L : ℕ} (h : Fin L → K[X]) (c : K)
    (F₀ F₀' F₁_base R : K[X]) (x : K[X] × K[X]) :
    |tdualMultiFibreRK_30 h c F₀ F₀' F₁_base R x| ≤ 1 := by
  unfold tdualMultiFibreRK_30; dsimp only
  refine abs_finset_prod_le_one_int_30 _ _ (fun su _ => ?_)
  rw [abs_mul]
  exact (mul_le_mul
    (abs_finset_prod_le_one_int_30 _ _ (fun _ _ => abs_chiSingleHcanK_le_one _ _ _))
    (abs_finset_prod_le_one_int_30 _ _ (fun _ _ => abs_chiMultiPK_tdual_le_one _ _ _ _ _ _ _))
    (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

theorem tdualMultiFibreRK_inv_30 {L : ℕ} {h : Fin L → K[X]} {c : K} (hc : c ≠ 0)
    {F₀ F₀' F₁_base R : K[X]}
    (hG0 : ∀ side : Bool, ∀ u ∈ uShiftsK h, condPolyK F₀ F₀' side u ≠ 0)
    (hsqfR0 : ∀ u ∈ uShiftsK h, sqfullPartK (Polynomial.C c⁻¹ * (F₀ + u)) ∣ R)
    (hsqfR1 : ∀ u ∈ uShiftsK h, sqfullPartK (Polynomial.C c⁻¹ * (F₀' + u)) ∣ R)
    (x : K[X] × K[X]) (t₁ t₂ : K[X]) :
    tdualMultiFibreRK_30 h c F₀ F₀' F₁_base R (x.1 + R * t₁, x.2 + R * t₂) =
      tdualMultiFibreRK_30 h c F₀ F₀' F₁_base R x := by
  unfold tdualMultiFibreRK_30; dsimp only
  refine Finset.prod_congr rfl (fun su hsu => ?_)
  have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
  have hsqf : sqfullPartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2)) ∣ R := by
    refine dvd_trans (sqfullPartK_tdualModK_dvd hc (hG0 su.1 su.2 hu)) ?_
    cases su.1
    · exact hsqfR0 su.2 hu
    · exact hsqfR1 su.2 hu
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl (fun v _ => ?_))
    (Finset.prod_congr rfl (fun P hP => ?_))
  · rw [tdualAffineK_add_smul]
    exact chiSingleHcanK_periodic hsqf _ (_, _) (dvd_mul_right R _) (dvd_mul_right R _)
  · have hPR : P ∣ R := (Finset.mem_filter.mp hP).2
    have hPmon : P.Monic := monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
    unfold chiMultiPK_tdual
    exact comp_tdualAffineK_inv_of_periodic_of_dvd hPmon hPR _ _ _ _
      (fun y => chiMultiPK_modByMonic _ _ hPmon y) x t₁ t₂

theorem condPolyK_unique_of_not_dvd_R_30 {L : ℕ} {h : Fin L → K[X]} {F₀ F₀' R P : K[X]}
    (hG0 : ∀ side : Bool, ∀ u ∈ uShiftsK h, condPolyK F₀ F₀' side u ≠ 0)
    (hbadR : tdualBadShiftPolyK h ∣ R) (hcrossR : crossGcdPolyK h F₀ F₀' ∣ R)
    (hPnr : ¬ (P ∣ R))
    {s₁ s₂ : Bool} {u₁ u₂ : K[X]} (hu₁ : u₁ ∈ uShiftsK h) (hu₂ : u₂ ∈ uShiftsK h)
    (hd1 : P ∣ condPolyK F₀ F₀' s₁ u₁) (hd2 : P ∣ condPolyK F₀ F₀' s₂ u₂) :
    s₁ = s₂ ∧ u₁ = u₂ := by
  by_cases hs : s₁ = s₂
  · subst hs; refine ⟨rfl, ?_⟩
    by_contra hne
    have hsum : u₁ + u₂ = condPolyK F₀ F₀' s₁ u₁ + condPolyK F₀ F₀' s₁ u₂ := by
      unfold condPolyK
      calc u₁ + u₂ = ((if s₁ then F₀' else F₀) + (if s₁ then F₀' else F₀)) + (u₁ + u₂) := by
            rw [add_self_polyK, zero_add]
        _ = _ := by ring
    exact hPnr (dvd_trans (dvd_trans (hsum ▸ dvd_add hd1 hd2)
      (dvd_tdualBadShiftPolyK_of_ne_uShift hu₁ hu₂ hne)) hbadR)
  · exfalso
    cases s₁ <;> cases s₂
    · exact hs rfl
    · exact hPnr (dvd_trans (dvd_crossGcdPolyK hu₁ hu₂ (Or.inl (hG0 false u₁ hu₁)) hd1 hd2) hcrossR)
    · exact hPnr (dvd_trans (dvd_crossGcdPolyK hu₂ hu₁ (Or.inl (hG0 false u₂ hu₂)) hd2 hd1) hcrossR)
    · exact hs rfl

theorem muK_tdual_pullback_eq_30 {c : K} (hc : c ≠ 0) (G F₁_base v : K[X]) (x : K[X] × K[X])
    (hnoX : Polynomial.X ∣ G → ¬ (Polynomial.X ∣ F₁_base + v)) :
    let isTdiv := decide (Polynomial.X ∣ G)
    let M := tdualModK c G
    let y := tdualAffineK (sqrtK c⁻¹) isTdiv (tdualCaffK c F₁_base isTdiv) x
    let w := tdualShiftK c isTdiv v
    muK (G ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x + v) ^ 2) =
      - muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) := by
  have hcinv : c⁻¹ ≠ 0 := inv_ne_zero hc
  by_cases hXG : Polynomial.X ∣ G
  · have hisT : decide (Polynomial.X ∣ G) = true := decide_eq_true hXG
    have hnoX' : ¬ (Polynomial.X ∣ (F₁_base + Polynomial.X * frobNormMapK x) + v) := by
      rw [show (F₁_base + Polynomial.X * frobNormMapK x) + v =
        (F₁_base + v) + Polynomial.X * frobNormMapK x by ring, dvd_X_add_X_mul_iff]
      exact hnoX hXG
    have hpb := frobNormMapK_tdualAffineK_add_shift c F₁_base v true x
    simp only [hisT]
    rw [muK_tdual_star_dvd_K hXG hcinv, ite_eq_right hnoX']
    have hM_eq : tdualModK c G = Polynomial.C c⁻¹ * (G /ₘ Polynomial.X) := by
      unfold tdualModK; exact ite_eq_left hXG
    have harg : (Polynomial.C c⁻¹ * (F₁_base + Polynomial.X * frobNormMapK x) + Polynomial.C c⁻¹ * v) ^ 2 +
        Polynomial.X * (Polynomial.C c⁻¹ * (G /ₘ Polynomial.X)) ^ 2 =
        (frobNormMapK (tdualAffineK (sqrtK c⁻¹) true (tdualCaffK c F₁_base true) x) +
          tdualShiftK c true v) ^ 2 + Polynomial.X * (tdualModK c G) ^ 2 := by
      rw [hpb, ite_eq_left rfl, hM_eq]; ring
    rw [harg]
  · have hisF : decide (Polynomial.X ∣ G) = false := decide_eq_false hXG
    have hpb := frobNormMapK_tdualAffineK_add_shift c F₁_base v false x
    simp only [hisF]
    rw [muK_tdual_sharp_K hXG hcinv]
    have hM_eq : tdualModK c G = Polynomial.C c⁻¹ * G := by
      unfold tdualModK; exact ite_eq_right hXG
    have harg : (Polynomial.C c⁻¹ * Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) +
          Polynomial.C c⁻¹ * Polynomial.X * v) ^ 2 + Polynomial.X * (Polynomial.C c⁻¹ * G) ^ 2 =
        (frobNormMapK (tdualAffineK (sqrtK c⁻¹) false (tdualCaffK c F₁_base false) x) +
          tdualShiftK c false v) ^ 2 + Polynomial.X * (tdualModK c G) ^ 2 := by
      rw [hpb, ite_eq_right Bool.false_ne_true, hM_eq]; ring
    rw [harg]

theorem tdual_subBox_twisted_sum_eq_zero_of_not_noXDiv {L : ℕ} {h : Fin L → K[X]}
    {F₀ F₀' F₁_base : K[X]} {α β : ℕ} (Ψ : (K[X] × K[X]) → ZMod 2)
    (hnoX : ¬ NoXDivAtBaseK h F₀ F₀' F₁_base) :
    (∑ x ∈ subBoxK α β 0,
      (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
      (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
      signZ2 (Ψ x)) = 0 := by
  unfold NoXDivAtBaseK at hnoX; push Not at hnoX
  obtain ⟨side, u, _, hXG, v, hv, hXv⟩ := hnoX
  obtain ⟨j, hjf, hjv⟩ := Finset.mem_image.mp hv
  have hju : split0K (h j) = u := (Finset.mem_filter.mp hjf).2
  have hsplit_j : h j = u ^ 2 + Polynomial.X * v ^ 2 := by
    rw [← hju, ← hjv]; exact frobenius_split_exists_K (h j)
  have hmu_zero_of : ∀ (G₀ F₁ : K[X]), Polynomial.X ∣ G₀ + u → Polynomial.X ∣ F₁ + v →
      muK (G₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h j) = 0 := fun G₀ F₁ hG hF => by
    have hrew : G₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h j = (G₀ + u) ^ 2 + Polynomial.X * (F₁ + v) ^ 2 := by
      rw [hsplit_j, CharTwo.add_sq, CharTwo.add_sq]; ring
    rw [hrew, muK_tdual_star_dvd_K hG one_ne_zero, ite_eq_left hF]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  have hX_f1v : Polynomial.X ∣ (F₁_base + Polynomial.X * frobNormMapK x) + v := by
    have heq : (F₁_base + Polynomial.X * frobNormMapK x) + v =
        (F₁_base + v) + Polynomial.X * frobNormMapK x := by ring
    rw [heq, dvd_X_add_X_mul_iff]; exact hXv
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte] at hXG
    have hz : (∏ i : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (hmu_zero_of F₀ _ hXG hX_f1v)
    rw [hz, zero_mul, zero_mul]
  · simp only [↓reduceIte] at hXG
    have hz : (∏ i : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h i)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (hmu_zero_of F₀' _ hXG hX_f1v)
    rw [hz, mul_zero, zero_mul]

theorem tdual_subBox_twisted_avg_le_splitVdCRhs_K {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    {c : K} (hc : c ≠ 0) {F₀ F₀' F₁_base : K[X]}
    (hG_lc : ∀ side : Bool, ∀ u ∈ uShiftsK h, (condPolyK F₀ F₀' side u).leadingCoeff = c)
    {m_box j₀ : ℕ}
    (S : TDualAdmissibleSplitK h c F₀ F₀' m_box j₀)
    (εof : Bool → K[X] → K[X] → ℤ) (hε_abs : ∀ side u v, |εof side u v| = 1)
    (hsingle : NoXDivAtBaseK h F₀ F₀' F₁_base →
      ∀ x ∈ subBoxK ((m_box + 1) / 2) (m_box / 2) 0,
        ∀ side : Bool, ∀ u ∈ uShiftsK h, ∀ v ∈ vShiftsAtK h u,
          let G := condPolyK F₀ F₀' side u
          let isTdiv := decide (Polynomial.X ∣ G)
          let M := tdualModK c G
          let y := tdualAffineK (sqrtK c⁻¹) isTdiv (tdualCaffK c F₁_base isTdiv) x
          let w := tdualShiftK c isTdiv v
          muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) =
            εof side u v * chiSingleHcanK M w y *
              ∏ P ∈ irredSuppK (sqfreePartK M), chiMultiPK M {w} P y)
    {Ψ : (K[X] × K[X]) → ZMod 2} (hΨ : ANFDegreeLeK 2 Ψ) :
    (|((∑ x ∈ subBoxK ((m_box + 1) / 2) (m_box / 2) 0,
        (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        signZ2 (Ψ x) : ℤ) : ℝ)|) ≤
      tdualSplitVdCRhsK S * (qK K : ℝ) ^ m_box := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set α := (m_box + 1) / 2; set β := m_box / 2
  have hαβ : α + β = m_box := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  have hG0 : ∀ side : Bool, ∀ u ∈ uShiftsK h, condPolyK F₀ F₀' side u ≠ 0 := fun side u hu h0 =>
    hc (by rw [← hG_lc side u hu, h0, Polynomial.leadingCoeff_zero])
  have hcinv : c⁻¹ ≠ 0 := inv_ne_zero hc
  have hγ : sqrtK c⁻¹ ≠ 0 := fun h0 => hcinv ((sqrtK_eq_zero_iff c⁻¹).mp h0)
  by_cases hnoX : NoXDivAtBaseK h F₀ F₀' F₁_base
  · have hBpm : S.Bs.prod.Monic := list_prod_monic_30 S.hBs_mon
    have hcop_all : IsCoprime (S.Bs.prod * S.Qstar) S.R :=
      (list_prod_isCoprime_30 S.hBsR).mul_left S.hQR
    have hPneX_all : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar), P ≠ Polynomial.X := fun P hP =>
      ne_X_of_mem_irredSuppK_of_X_dvd_coprime S.hXR hcop_all.symm (hBpm.mul S.hQmon) hP
    have hPnr_all : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar), ¬ (P ∣ S.R) := fun P hP hPR =>
      (prime_of_mem_irredSuppK hP).not_isUnit
        (hcop_all.isUnit_of_dvd' ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mp hP).2.2 hPR)
    have hsub_su : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar),
        ∃ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
          P ∈ irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2))) := by
      intro P hP
      have hPX := hPneX_all P hP
      obtain ⟨u, hu, h0 | h1⟩ := S.hsub P hP
      · refine ⟨(false, u), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu⟩, ?_⟩
        exact (mem_irredSuppK_sqfreePartK_tdualModK_iff_of_ne_X hc (hG0 false u hu) hPX).mpr h0
      · refine ⟨(true, u), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu⟩, ?_⟩
        exact (mem_irredSuppK_sqfreePartK_tdualModK_iff_of_ne_X hc (hG0 true u hu) hPX).mpr h1
    let suOf : K[X] → Bool × K[X] := fun P =>
      if hex : ∃ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
          P ∈ irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2)))
      then Classical.choose hex else (false, 0)
    let compγ : K[X] → K := fun _ => sqrtK c⁻¹
    let compIsTdiv : K[X] → Bool := fun P => decide (Polynomial.X ∣ condPolyK F₀ F₀' (suOf P).1 (suOf P).2)
    let compCaff : K[X] → K[X] × K[X] := fun P => tdualCaffK c F₁_base (compIsTdiv P)
    let compM : K[X] → K[X] := fun P => tdualModK c (condPolyK F₀ F₀' (suOf P).1 (suOf P).2)
    let compU : K[X] → Finset K[X] := fun P => tdualUShiftsK c (compIsTdiv P) h (suOf P).2
    have hPdvd_cond : ∀ (side : Bool) (u : K[X]), u ∈ uShiftsK h → ∀ P,
        P ∈ irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' side u))) →
        P ∣ condPolyK F₀ F₀' side u := by
      intro side u hu P hP
      have hMm := tdualModK_monic hc (hG_lc side u hu)
      have hP1 : P ∣ tdualModK c (condPolyK F₀ F₀' side u) :=
        ((mem_irredSuppK_iff hMm.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp hP).1).2.2
      have hP2 : P ∣ Polynomial.C c⁻¹ * condPolyK F₀ F₀' side u := by
        rw [C_inv_mul_eq_tdualModK c]; exact dvd_mul_of_dvd_right hP1 _
      exact (isCoprime_C_of_ne_zero hcinv).symm.dvd_of_dvd_mul_left hP2
    have hdisj : ∀ su₁ ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
        ∀ su₂ ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h, su₁ ≠ su₂ →
        Disjoint ((irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su₁.1 su₁.2)))).filter (fun P => ¬ (P ∣ S.R)))
                 ((irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su₂.1 su₂.2)))).filter (fun P => ¬ (P ∣ S.R))) := by
      intro su₁ hsu₁ su₂ hsu₂ hne; rw [Finset.disjoint_left]; intro P h1 h2
      have hu₁ := (Finset.mem_product.mp hsu₁).2; have hu₂ := (Finset.mem_product.mp hsu₂).2
      have ⟨hs, hu⟩ := condPolyK_unique_of_not_dvd_R_30 hG0 S.hbadR S.hcrossR
        (Finset.mem_filter.mp h1).2 hu₁ hu₂
        (hPdvd_cond su₁.1 su₁.2 hu₁ P (Finset.mem_filter.mp h1).1)
        (hPdvd_cond su₂.1 su₂.2 hu₂ P (Finset.mem_filter.mp h2).1)
      exact hne (Prod.ext hs hu)
    have hunion : ((Finset.univ : Finset Bool) ×ˢ uShiftsK h).biUnion (fun su =>
        (irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => ¬ (P ∣ S.R))) =
        irredSuppK (S.Bs.prod * S.Qstar) := by
      ext P; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨⟨side, u⟩, hsu, hPmem, hPnr⟩
        have hu : u ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
        have hPX : P ≠ Polynomial.X := fun h => hPnr (h ▸ S.hXR)
        have hPcg := (mem_irredSuppK_sqfreePartK_tdualModK_iff_of_ne_X hc (hG0 side u hu) hPX).mp hPmem
        have hcov : P ∣ S.R ∨ P ∣ S.Bs.prod ∨ P ∣ S.Qstar := by
          cases side
          · exact S.hcover0 u hu P hPcg
          · exact S.hcover1 u hu P hPcg
        have hdvd : P ∣ S.Bs.prod * S.Qstar := by
          rcases hcov with hR' | hB' | hQ'
          · exact absurd hR' hPnr
          · exact dvd_mul_of_dvd_left hB' _
          · exact dvd_mul_of_dvd_right hQ' _
        exact (mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
          ⟨monic_of_mem_irredSuppK hPmem, irreducible_of_mem_irredSuppK hPmem, hdvd⟩
      · intro hP; obtain ⟨su, hsu, hPmem⟩ := hsub_su P hP; exact ⟨su, hsu, hPmem, hPnr_all P hP⟩
    have hsu_eq : ∀ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
        ∀ P ∈ (irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => ¬ (P ∣ S.R)),
        suOf P = su := by
      intro su hsu P hP
      have hm := Finset.mem_filter.mp hP
      have hex : ∃ w ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
          P ∈ irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' w.1 w.2))) := ⟨su, hsu, hm.1⟩
      have hspec := Classical.choose_spec hex
      have hch : suOf P = Classical.choose hex := by dsimp only [suOf]; rw [dite_eq_left hex]
      rw [hch]
      have ⟨hs, hu⟩ := condPolyK_unique_of_not_dvd_R_30 hG0 S.hbadR S.hcrossR hm.2
        (Finset.mem_product.mp hspec.1).2 (Finset.mem_product.mp hsu).2
        (hPdvd_cond _ _ (Finset.mem_product.mp hspec.1).2 P hspec.2)
        (hPdvd_cond _ _ (Finset.mem_product.mp hsu).2 P hm.1)
      exact Prod.ext hs hu
    have hloc : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar),
        P ∣ compM P ∧ ¬ (P ^ 2 ∣ compM P) ∧ (compU P).Nonempty ∧ (compU P).card ≤ L ∧
        (∀ w₁ ∈ compU P, ∀ w₂ ∈ compU P, w₁ ≠ w₂ → ¬ (P ∣ w₁ + w₂)) := by
      intro P hP
      have hex := hsub_su P hP
      have hspec : suOf P ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h ∧
          P ∈ irredSuppK (sqfreePartK (compM P)) := by
        dsimp only [suOf, compM]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
      have hu := (Finset.mem_product.mp hspec.1).2
      have hMm := tdualModK_monic hc (hG_lc (suOf P).1 (suOf P).2 hu)
      have hPpr := prime_of_mem_irredSuppK hP; have hPmon := monic_of_mem_irredSuppK hP
      have hPX := hPneX_all P hP; have hPnr := hPnr_all P hP
      have hmem := mem_irredSuppK_sqfreePartK.mp hspec.2
      refine ⟨(dvd_iff_multK_pos hPmon hPpr hMm.ne_zero).mpr (multK_pos_of_mem_irredSuppK hmem.1),
        fun hsq => by
          have hm1 : multK (compM P) P = 1 := hmem.2
          have hm2 : 2 ≤ multK (compM P) P := (pow_dvd_iff_multK_le hPmon hPpr hMm.ne_zero 2).mp hsq
          omega,
        Finset.Nonempty.image (Finset.card_pos.mp (vShiftsAtK_card_pos hu)) _,
        Finset.card_image_le.trans (vShiftsAtK_card_le h _),
        fun w₁ hw₁ w₂ hw₂ hne hd => ?_⟩
      obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hw₁
      obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hw₂
      have hvne : v₁ ≠ v₂ := fun heq => hne (by rw [heq])
      have hd_v : P ∣ v₁ + v₂ := by
        cases htd : compIsTdiv P
        · simp only [htd, tdualShiftK, Bool.false_eq_true, ↓reduceIte] at hd
          rw [show Polynomial.C c⁻¹ * Polynomial.X * v₁ + Polynomial.C c⁻¹ * Polynomial.X * v₂ =
              (Polynomial.C c⁻¹ * Polynomial.X) * (v₁ + v₂) by ring] at hd
          have hcopCX : IsCoprime (Polynomial.C c⁻¹ * Polynomial.X) P :=
            (isCoprime_C_of_ne_zero hcinv).mul_left (isCoprime_X_of_monic_irred_ne_X hPmon hPpr.irreducible hPX)
          exact hcopCX.symm.dvd_of_dvd_mul_left hd
        · simp only [htd, tdualShiftK, ↓reduceIte] at hd
          rw [← mul_add] at hd
          exact (isCoprime_C_of_ne_zero hcinv).symm.dvd_of_dvd_mul_left hd
      exact hPnr (dvd_trans (dvd_trans hd_v (dvd_tdualBadShiftPolyK_of_ne_vShift hu hv₁ hv₂ hvne)) S.hbadR)
    have htdualShift_inj : ∀ isTdiv, Function.Injective (tdualShiftK c isTdiv) := fun isTdiv a b hab => by
      cases isTdiv
      · simp only [tdualShiftK, Bool.false_eq_true, ↓reduceIte] at hab
        exact mul_left_cancel₀ (mul_ne_zero (Polynomial.C_ne_zero.mpr hcinv) Polynomial.X_ne_zero) hab
      · simp only [tdualShiftK, ↓reduceIte] at hab
        exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hcinv) hab
    let ε : ℤ := ∏ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
      ∏ v ∈ vShiftsAtK h su.2, (- εof su.1 su.2 v)
    have hε1 : |ε| = 1 := by
      unfold ε; rw [Finset.abs_prod]
      refine Finset.prod_eq_one (fun su _ => ?_)
      rw [Finset.abs_prod]
      exact Finset.prod_eq_one (fun v _ => by rw [abs_neg, hε_abs])
    have hpt : ∀ x ∈ subBoxK α β 0,
        (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        signZ2 (Ψ x) =
        ε * (tdualMultiFibreRK_30 h c F₀ F₀' F₁_base S.R x *
          (∏ r : Fin S.Bs.length,
            chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x) *
          chiProdK_tdual compγ compIsTdiv compCaff compM compU S.Qstar x * signZ2 (Ψ x)) := by
      intro x hx
      have hcore :
          (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
          (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) =
          ε * (tdualMultiFibreRK_30 h c F₀ F₀' F₁_base S.R x *
            (∏ r : Fin S.Bs.length,
              chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x) *
            chiProdK_tdual compγ compIsTdiv compCaff compM compU S.Qstar x) := by
        rw [prod_muK_eq_prod_uShifts hinj, prod_muK_eq_prod_uShifts hinj]
        have hpair_prod :
            (∏ u ∈ uShiftsK h, ∏ v ∈ vShiftsAtK h u,
              muK ((F₀ + u) ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x + v) ^ 2)) *
            (∏ u ∈ uShiftsK h, ∏ v ∈ vShiftsAtK h u,
              muK ((F₀' + u) ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x + v) ^ 2)) =
            ∏ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h, ∏ v ∈ vShiftsAtK h su.2,
              muK ((condPolyK F₀ F₀' su.1 su.2) ^ 2 +
                Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x + v) ^ 2) := by
          rw [Finset.prod_product, Fintype.prod_bool, mul_comm]; rfl
        rw [hpair_prod]
        have hfib_eq : ∀ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
            (∏ v ∈ vShiftsAtK h su.2,
              muK ((condPolyK F₀ F₀' su.1 su.2) ^ 2 +
                Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x + v) ^ 2)) =
            (∏ v ∈ vShiftsAtK h su.2, (- εof su.1 su.2 v)) *
            ((∏ v ∈ vShiftsAtK h su.2,
                chiSingleHcanK (tdualModK c (condPolyK F₀ F₀' su.1 su.2))
                  (tdualShiftK c (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) v)
                  (tdualAffineK (sqrtK c⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                    (tdualCaffK c F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))) x)) *
             (∏ P ∈ (irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => P ∣ S.R),
                chiMultiPK_tdual (sqrtK c⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                  (tdualCaffK c F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)))
                  (tdualModK c (condPolyK F₀ F₀' su.1 su.2))
                  (tdualUShiftsK c (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) h su.2) P x)) *
            (∏ P ∈ (irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => ¬ (P ∣ S.R)),
                chiMultiPK_tdual (sqrtK c⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                  (tdualCaffK c F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)))
                  (tdualModK c (condPolyK F₀ F₀' su.1 su.2))
                  (tdualUShiftsK c (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) h su.2) P x) := by
          intro su hsu; have hu := (Finset.mem_product.mp hsu).2
          have hv_eq : ∀ v ∈ vShiftsAtK h su.2,
              muK ((condPolyK F₀ F₀' su.1 su.2) ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x + v) ^ 2) =
              (- εof su.1 su.2 v) *
                chiSingleHcanK (tdualModK c (condPolyK F₀ F₀' su.1 su.2))
                  (tdualShiftK c (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) v)
                  (tdualAffineK (sqrtK c⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                    (tdualCaffK c F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))) x) *
                ∏ P ∈ irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2))),
                  chiMultiPK (tdualModK c (condPolyK F₀ F₀' su.1 su.2))
                    {tdualShiftK c (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) v} P
                    (tdualAffineK (sqrtK c⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                      (tdualCaffK c F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))) x) := fun v hv => by
            rw [muK_tdual_pullback_eq_30 hc (condPolyK F₀ F₀' su.1 su.2) F₁_base v x
              (fun hXG => hnoX su.1 su.2 hu hXG v hv),
              hsingle hnoX x hx su.1 su.2 hu v hv]; simp only [neg_mul]
          have hmerge : ∀ P ∈ irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2))),
              (∏ v ∈ vShiftsAtK h su.2,
                chiMultiPK (tdualModK c (condPolyK F₀ F₀' su.1 su.2))
                  {tdualShiftK c (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) v} P
                  (tdualAffineK (sqrtK c⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                    (tdualCaffK c F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))) x)) =
              chiMultiPK_tdual (sqrtK c⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                (tdualCaffK c F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)))
                (tdualModK c (condPolyK F₀ F₀' su.1 su.2))
                (tdualUShiftsK c (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) h su.2) P x := fun P _ => by
            unfold chiMultiPK_tdual tdualUShiftsK
            rw [← prod_chiMultiPK_singleton _ (Finset.Nonempty.image (Finset.card_pos.mp (vShiftsAtK_card_pos hu)) _),
              Finset.prod_image (fun a _ b _ hab => htdualShift_inj _ hab)]
          rw [Finset.prod_congr rfl hv_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
            Finset.prod_comm, Finset.prod_congr rfl hmerge,
            ← Finset.prod_filter_mul_prod_filter_not
                (irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2)))) (fun P => P ∣ S.R)]
          simp only [mul_assoc]
        have hnonR_eq :
            (∏ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
              ∏ P ∈ (irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => ¬ (P ∣ S.R)),
                chiMultiPK_tdual (sqrtK c⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                  (tdualCaffK c F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)))
                  (tdualModK c (condPolyK F₀ F₀' su.1 su.2))
                  (tdualUShiftsK c (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) h su.2) P x) =
            (∏ r : Fin S.Bs.length,
              chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x) *
            chiProdK_tdual compγ compIsTdiv compCaff compM compU S.Qstar x := by
          have h1 : (∏ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
              ∏ P ∈ (irredSuppK (sqfreePartK (tdualModK c (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => ¬ (P ∣ S.R)),
                chiMultiPK_tdual (sqrtK c⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                  (tdualCaffK c F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)))
                  (tdualModK c (condPolyK F₀ F₀' su.1 su.2))
                  (tdualUShiftsK c (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) h su.2) P x) =
              chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs.prod * S.Qstar) x := by
            unfold chiProdK_tdual
            rw [← hunion, Finset.prod_biUnion hdisj]
            exact Finset.prod_congr rfl (fun su hsu => Finset.prod_congr rfl (fun P hP => by
              dsimp only [compγ, compIsTdiv, compCaff, compM, compU]; rw [hsu_eq su hsu P hP]))
          rw [h1, chiProdK_tdual_mul_30 _ _ _ _ _ hBpm.ne_zero S.hQmon.ne_zero
            (list_prod_isCoprime_30 S.hBsQ),
            chiProdK_tdual_list_prod_30 _ _ _ _ _ x S.hBs_mon S.hBs_pw]
          congr 1; rw [← List.prod_ofFn]; congr 1
          apply List.ext_getElem (by simp) (fun i _ _ => by simp)
        rw [Finset.prod_congr rfl hfib_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib, hnonR_eq]
        change ε * tdualMultiFibreRK_30 h c F₀ F₀' F₁_base S.R x *
          ((∏ r : Fin S.Bs.length,
              chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x) *
            chiProdK_tdual compγ compIsTdiv compCaff compM compU S.Qstar x) = _
        simp only [mul_assoc]
      rw [hcore]; ring
    let data : TDualFibreSplitDataK K := {
      α := α, β := β, hbal := hbal, x₀ := 0, L := L, t := S.Bs.length, j₀ := j₀,
      R := S.R, B := fun r => S.Bs[r.1], Qstar := S.Qstar,
      fR := tdualMultiFibreRK_30 h c F₀ F₀' F₁_base S.R,
      compγ := compγ, compIsTdiv := compIsTdiv, compCaff := compCaff,
      compM := compM, compU := compU,
      hRm := S.hRm, hXR := S.hXR,
      hRdegA := by have := S.hRdeg; omega, hRdegB := by have := S.hRdeg; omega,
      hfR_abs := abs_tdualMultiFibreRK_le_one_30 h c F₀ F₀' F₁_base S.R,
      hfR_inv := tdualMultiFibreRK_inv_30 hc hG0 S.hsqfR0 S.hsqfR1,
      hBm := fun r => S.hBs_mon _ (List.getElem_mem r.2),
      hBdeg := fun r => by rw [hαβ]; exact S.hBs_deg _ (List.getElem_mem r.2),
      hcopRB := fun r => (S.hBsR _ (List.getElem_mem r.2)).symm,
      hQmon := S.hQmon, hQsqf := S.hQsqf,
      hQdegA := S.hQdeg_ge, hQdegB := by have := S.hQdeg_ge; omega,
      hQdeg_lt := by rw [hαβ]; exact S.hQdeg_lt, hQdeg1 := S.hQdeg1,
      hcopRQ := S.hQR.symm,
      hcopBQ := fun r => S.hBsQ _ (List.getElem_mem r.2),
      hQ_γ := fun _ _ => hγ, hB_γ := fun _ _ _ => hγ,
      hQ_good := fun P hP => by
        have hPQ : P ∣ S.Bs.prod * S.Qstar :=
          dvd_mul_of_dvd_right ((mem_irredSuppK_iff S.hQmon.ne_zero).mp hP).2.2 _
        have hPmem : P ∈ irredSuppK (S.Bs.prod * S.Qstar) :=
          (mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
            ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPQ⟩
        obtain ⟨h1, h2, h3, h4, h5⟩ := hloc P hPmem
        exact ⟨h1, h2, S.hQ_large P hP, h3, h4, h5⟩,
      hB_U := fun r P hP => by
        have hBr := List.getElem_mem r.2
        have hPB : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_left
          (dvd_trans ((mem_irredSuppK_iff (S.hBs_mon _ hBr).ne_zero).mp hP).2.2 (List.dvd_prod hBr)) _
        have hPmem : P ∈ irredSuppK (S.Bs.prod * S.Qstar) :=
          (mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
            ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPB⟩
        exact (hloc P hPmem).2.2.2.1 }
    have hsum_abs : |∑ x ∈ subBoxK α β 0,
        (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        signZ2 (Ψ x)| = |subBoxTwistedSumK_tdual data Ψ| := by
      have hsum_eq : (∑ x ∈ subBoxK α β 0,
          (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
          (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
          signZ2 (Ψ x)) = ε * subBoxTwistedSumK_tdual data Ψ := by
        unfold subBoxTwistedSumK_tdual; rw [Finset.mul_sum]; exact Finset.sum_congr rfl hpt
      rw [hsum_eq, abs_mul, hε1, one_mul]
    have havg := subBoxTwistedSumK_tdual_avg_le data hΨ
    have hmBox : data.mBox = m_box := hαβ
    rw [← Int.cast_abs, hsum_abs, ← div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ m_box)]
    rw [← Int.cast_abs] at havg
    have havg' : ((|subBoxTwistedSumK_tdual data Ψ| : ℤ) : ℝ) / (qK K : ℝ) ^ m_box ≤
        (data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)) ^
          (1 / ((2 ^ data.kSteps : ℕ) : ℝ)) := by simpa [hmBox] using havg
    refine havg'.trans_eq ?_
    unfold tdualSplitVdCRhsK TDualFibreSplitDataK.E_ind TDualFibreSplitDataK.diagTerm
      TDualFibreSplitDataK.divTerm TDualFibreSplitDataK.stabTerm TDualFibreSplitDataK.walshTerm
      TDualFibreSplitDataK.maxBinInv TDualFibreSplitDataK.omegaStar TDualFibreSplitDataK.kSteps
    simp only [hmBox]; rfl
  · rw [tdual_subBox_twisted_sum_eq_zero_of_not_noXDiv Ψ hnoX, Int.cast_zero, abs_zero]
    exact mul_nonneg (tdualSplitVdCRhsK_nonneg S) (by positivity)

theorem even_single_crt_tdual_30 {m : ℕ} (hm : 2 ≤ m) (a₀ : K)
    {G v : K[X]} (hGm : G.Monic) (hGd : G.natDegree = m) (hvd : v.natDegree < m)
    {x : K[X] × K[X]} (hx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 1)) :
    let isTdiv := decide (Polynomial.X ∣ G)
    let M := tdualModK 1 G
    let y := tdualAffineK (sqrtK (1 : K)⁻¹) isTdiv (tdualCaffK 1 (Polynomial.C a₀) isTdiv) x
    let w := tdualShiftK 1 isTdiv v
    muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) =
      oddInfSignK K M.natDegree * chiSingleHcanK M w y *
        ∏ P ∈ irredSuppK (sqfreePartK M), chiMultiPK M {w} P y := by
  set isTdiv := decide (Polynomial.X ∣ G)
  set M := tdualModK 1 G
  set y := tdualAffineK (sqrtK (1 : K)⁻¹) isTdiv (tdualCaffK 1 (Polynomial.C a₀) isTdiv) x
  set w := tdualShiftK 1 isTdiv v
  have hMm : M.Monic := tdualModK_monic one_ne_zero hGm.leadingCoeff
  have hMd : M.natDegree = if Polynomial.X ∣ G then m - 1 else m := by
    rw [tdualModK_natDegree one_ne_zero hGm.leadingCoeff, hGd]
  have hMpos : 1 ≤ M.natDegree := by rw [hMd]; split_ifs <;> omega
  have hF1v_deg : (Polynomial.C a₀ + Polynomial.X * frobNormMapK x + v).natDegree ≤ m - 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by omega))
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    by_cases h0 : frobNormMapK x = 0
    · rw [h0, mul_zero, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.natDegree_mul Polynomial.X_ne_zero h0, Polynomial.natDegree_X]
      have := natDegree_lt_of_mem_degreeLTK hx h0; omega
  have hdeg_le : (frobNormMapK y + w).natDegree ≤ M.natDegree := by
    rw [frobNormMapK_tdualAffineK_add_shift, inv_one, map_one, one_mul, one_mul, hMd]
    by_cases hXG : Polynomial.X ∣ G
    · have hisT : isTdiv = true := decide_eq_true hXG
      rw [hisT, ite_eq_left rfl, ite_eq_left hXG]; exact hF1v_deg
    · have hisF : isTdiv = false := decide_eq_false hXG
      rw [hisF, ite_eq_right Bool.false_ne_true, ite_eq_right hXG]
      refine Polynomial.natDegree_mul_le.trans ?_
      rw [Polynomial.natDegree_X]; omega
  exact single_crt_split_of_sign_K hMm y _ (fun W hcop hW =>
    muK_frob_single_odd hMpos hdeg_le hMm rfl hcop hW)

theorem odd_single_crt_tdual_30 {m κmax : ℕ} {c : K} (hc : c ≠ 0)
    (hκ1 : 1 ≤ κmax) (h2κ : 2 * κmax < m)
    {F₁_base G v : K[X]} (hF1m : F₁_base.Monic) (hF1d : F₁_base.natDegree = m)
    (hGlc : G.leadingCoeff = c) (hGge : m + 1 - κmax ≤ G.natDegree) (hGle : G.natDegree ≤ m)
    (hvd : v.natDegree ≤ m - 2 * κmax)
    {x : K[X] × K[X]} (hx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 2 * κmax)) :
    let isTdiv := decide (Polynomial.X ∣ G)
    let M := tdualModK c G
    let y := tdualAffineK (sqrtK c⁻¹) isTdiv (tdualCaffK c F₁_base isTdiv) x
    let w := tdualShiftK c isTdiv v
    muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) =
      (if Polynomial.X ∣ G then evenInfSignK F₁_base (Polynomial.C c * M)
       else evenInfSignK (Polynomial.X * F₁_base) (Polynomial.C c * M)) *
        chiSingleHcanK M w y *
        ∏ P ∈ irredSuppK (sqfreePartK M), chiMultiPK M {w} P y := by
  set m_box := m - 2 * κmax
  set isTdiv := decide (Polynomial.X ∣ G)
  set M := tdualModK c G
  set y := tdualAffineK (sqrtK c⁻¹) isTdiv (tdualCaffK c F₁_base isTdiv) x
  set w := tdualShiftK c isTdiv v
  have hMm : M.Monic := tdualModK_monic hc hGlc
  have hMd : M.natDegree = if Polynomial.X ∣ G then G.natDegree - 1 else G.natDegree :=
    tdualModK_natDegree hc hGlc
  have hXfx_deg : (Polynomial.X * frobNormMapK x).natDegree ≤ m_box := by
    by_cases h0 : frobNormMapK x = 0
    · rw [h0, mul_zero, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.natDegree_mul Polynomial.X_ne_zero h0, Polynomial.natDegree_X]
      have := natDegree_lt_of_mem_degreeLTK hx h0; omega
  have hδ_star_deg : (Polynomial.X * frobNormMapK x + v).natDegree ≤ m_box :=
    (Polynomial.natDegree_add_le _ _).trans (max_le hXfx_deg hvd)
  have hcinv2 : c⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hc)
  have hcc2 : Polynomial.C (c⁻¹ ^ 2) * (Polynomial.C c) ^ 2 = 1 := by
    rw [← Polynomial.C_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ hc, one_pow, map_one]
  have hcc1 : Polynomial.C c * Polynomial.C c⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  exact single_crt_split_of_sign_K hMm y _ (fun W hcop hW => by
    have hpb := frobNormMapK_tdualAffineK_add_shift c F₁_base v isTdiv x
    by_cases hXG : Polynomial.X ∣ G
    · have hisT : isTdiv = true := decide_eq_true hXG
      have hMd' : M.natDegree = G.natDegree - 1 := by rw [hMd, ite_eq_left hXG]
      set δ := Polynomial.X * frobNormMapK x + v
      have hF0_eq : Polynomial.C c⁻¹ * (F₁_base + δ) = frobNormMapK y + w := by
        rw [hpb, hisT, ite_eq_left rfl]; dsimp only [δ]; ring
      have hcop' : IsCoprime (F₁_base + δ) M := by
        have hsc : F₁_base + δ = Polynomial.C c * (frobNormMapK y + w) := by
          rw [← hF0_eq, ← mul_assoc, hcc1, one_mul]
        rw [hsc]; exact (isCoprime_C_of_ne_zero hc).mul_left hcop
      have hmu_eq : muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) =
          muK ((F₁_base + δ) ^ 2 + Polynomial.X * (Polynomial.C c * M) ^ 2) := by
        rw [← muK_C_mul hcinv2 ((F₁_base + δ) ^ 2 + Polynomial.X * (Polynomial.C c * M) ^ 2)]
        congr 1; rw [← hF0_eq, mul_pow, mul_pow, Polynomial.C_pow]
        rw [Polynomial.C_pow] at hcc2; linear_combination -(Polynomial.X * M ^ 2) * hcc2
      rw [hmu_eq, ite_eq_left hXG]; rw [← hF0_eq] at hW ⊢
      exact muK_frob_single_even hF1m hF1d hc hMm hMd' rfl
        (by omega) (by dsimp only [m_box] at hδ_star_deg; omega) hcop' hW
    · have hisF : isTdiv = false := decide_eq_false hXG
      have hMd' : M.natDegree = G.natDegree := by rw [hMd, ite_eq_right hXG]
      set F_base_sh := Polynomial.X * F₁_base
      set δ := Polynomial.X * (Polynomial.X * frobNormMapK x + v)
      have hFb_sh_mon : F_base_sh.Monic := Polynomial.monic_X.mul hF1m
      have hFb_sh_deg : F_base_sh.natDegree = m + 1 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hF1m.ne_zero,
          Polynomial.natDegree_X, hF1d]; omega
      have hδ_sh_deg : δ.natDegree ≤ m_box + 1 := by
        refine Polynomial.natDegree_mul_le.trans ?_; rw [Polynomial.natDegree_X]; omega
      have hF0_eq : Polynomial.C c⁻¹ * (F_base_sh + δ) = frobNormMapK y + w := by
        rw [hpb, hisF, ite_eq_right Bool.false_ne_true]; dsimp only [F_base_sh, δ]; ring
      have hcop' : IsCoprime (F_base_sh + δ) M := by
        have hsc : F_base_sh + δ = Polynomial.C c * (frobNormMapK y + w) := by
          rw [← hF0_eq, ← mul_assoc, hcc1, one_mul]
        rw [hsc]; exact (isCoprime_C_of_ne_zero hc).mul_left hcop
      have hmu_eq : muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) =
          muK ((F_base_sh + δ) ^ 2 + Polynomial.X * (Polynomial.C c * M) ^ 2) := by
        rw [← muK_C_mul hcinv2 ((F_base_sh + δ) ^ 2 + Polynomial.X * (Polynomial.C c * M) ^ 2)]
        congr 1; rw [← hF0_eq, mul_pow, mul_pow, Polynomial.C_pow]
        rw [Polynomial.C_pow] at hcc2; linear_combination -(Polynomial.X * M ^ 2) * hcc2
      rw [hmu_eq, ite_eq_right hXG]; rw [← hF0_eq] at hW ⊢
      exact muK_frob_single_even hFb_sh_mon hFb_sh_deg hc hMm hMd' rfl
        (by omega) (by dsimp only [m_box] at hδ_sh_deg; omega) hcop' hW)

theorem gramInnerTwistedEvenK_avg_le_splitVdCRhs_K {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    {m j₀ : ℕ} (hm : 2 ≤ m) (hmH : shiftMaxDegK h < m)
    {F₀ F₀' : MonicDegK K m}
    (S : TDualAdmissibleSplitK h 1 F₀.1 F₀'.1 (m - 1) j₀)
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    (|(gramInnerTwistedEvenK h m Φ F₀.1 F₀'.1 : ℝ)|) / (qK K : ℝ) ^ m ≤ tdualSplitVdCRhsK S := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set α := (m - 1 + 1) / 2; set β := (m - 1) / 2
  have hαβ : α + β = m - 1 := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  have hG_props : ∀ side : Bool, ∀ u ∈ uShiftsK h,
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
  have hpart := sum_degreeLT_eq_sum_const_subBoxK (by omega : 1 ≤ m)
    (fun F₁ => (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h j)) *
      (∏ j : Fin L, muK (F₀'.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h j)) *
      signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2) + Φ (F₀'.1 ^ 2 + Polynomial.X * F₁ ^ 2)))
  have hgramR : (gramInnerTwistedEvenK h m Φ F₀.1 F₀'.1 : ℝ) =
      ∑ a₀ : K, ((∑ x ∈ subBoxK α β 0,
        (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        (∏ j : Fin L, muK (F₀'.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2) +
                Φ (F₀'.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2)) : ℤ) : ℝ) := by
    unfold gramInnerTwistedEvenK; rw [hpart, Int.cast_sum]
  rw [hgramR, div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ m)]
  calc _ ≤ ∑ a₀ : K, |((∑ x ∈ subBoxK α β 0,
          (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
          (∏ j : Fin L, muK (F₀'.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
          signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2) +
                  Φ (F₀'.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2)) : ℤ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a₀ : K, tdualSplitVdCRhsK S * (qK K : ℝ) ^ (m - 1) := by
        refine Finset.sum_le_sum (fun a₀ _ => ?_)
        refine tdual_subBox_twisted_avg_le_splitVdCRhs_K hinj one_ne_zero
          (fun side u hu => (hG_props side u hu).1.leadingCoeff) S
          (fun side u _ => oddInfSignK K (tdualModK 1 (condPolyK F₀.1 F₀'.1 side u)).natDegree)
          (fun side u _ => abs_oddInfSignK _) (fun _ x hx side u hu v hv => ?_)
          (quad_step2_pair_pullback_anf2 hΦ F₀.1 F₀'.1 (Polynomial.C a₀))
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
        have hfx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 1) := by
          have := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal x).mp hx; rwa [hαβ] at this
        exact even_single_crt_tdual_30 hm a₀ (hG_props side u hu).1 (hG_props side u hu).2
          (lt_of_le_of_lt (splitK_deg_le_shiftMaxDegK h j).2 hmH) hfx
    _ = tdualSplitVdCRhsK S * (qK K : ℝ) ^ m := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change (qK K : ℝ) * (tdualSplitVdCRhsK S * (qK K : ℝ) ^ (m - 1)) = _
        have hpow : (qK K : ℝ) * (qK K : ℝ) ^ (m - 1) = (qK K : ℝ) ^ m := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [← hpow]; ring

theorem gramInnerTwistedOddK_avg_le_splitVdCRhs_K {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    {m κmax j₀ : ℕ} {c : K} (hc : c ≠ 0)
    (hκ1 : 1 ≤ κmax) (h2κ : 2 * κmax < m)
    (hHbox : shiftMaxDegK h + 2 * κmax ≤ m)
    {F₀ F₀' : Polynomial.degreeLT K (m + 1)}
    (hF0_lc : F₀.1.leadingCoeff = c) (hF0'_lc : F₀'.1.leadingCoeff = c)
    (hF0_deg : m + 1 - κmax ≤ F₀.1.natDegree) (hF0'_deg : m + 1 - κmax ≤ F₀'.1.natDegree)
    (S : TDualAdmissibleSplitK h c F₀.1 F₀'.1 (m - 2 * κmax) j₀)
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    (|(gramInnerTwistedOddK h m Φ F₀.1 F₀'.1 : ℝ)|) / (qK K : ℝ) ^ m ≤ tdualSplitVdCRhsK S := by
  let _ : Fintype (MonicDegK K (2 * κmax - 1)) := fintypeMonicDegK K (2 * κmax - 1)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  let m_box := m - 2 * κmax
  set α := (m_box + 1) / 2; set β := m_box / 2
  have hαβ : α + β = m_box := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  have hF0_ne : F₀.1 ≠ 0 := fun h0 => hc (by rw [← hF0_lc, h0, Polynomial.leadingCoeff_zero])
  have hF0'_ne : F₀'.1 ≠ 0 := fun h0 => hc (by rw [← hF0'_lc, h0, Polynomial.leadingCoeff_zero])
  have hF0_lt : F₀.1.natDegree ≤ m := by have := natDegree_lt_of_mem_degreeLTK F₀.2 hF0_ne; omega
  have hF0'_lt : F₀'.1.natDegree ≤ m := by have := natDegree_lt_of_mem_degreeLTK F₀'.2 hF0'_ne; omega
  have hG_props : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (condPolyK F₀.1 F₀'.1 side u).leadingCoeff = c ∧
      m + 1 - κmax ≤ (condPolyK F₀.1 F₀'.1 side u).natDegree ∧
      (condPolyK F₀.1 F₀'.1 side u).natDegree ≤ m := by
    intro side u hu
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
    have hud : (split0K (h j)).natDegree ≤ shiftMaxDegK h := (splitK_deg_le_shiftMaxDegK h j).1
    cases side
    · have hp := add_leadingCoeff_and_natDegree_eq (F₀ := F₀.1) (u := split0K (h j)) (by omega)
      exact ⟨by change (F₀.1 + split0K (h j)).leadingCoeff = c; rw [hp.1, hF0_lc],
        by change m + 1 - κmax ≤ (F₀.1 + split0K (h j)).natDegree; rw [hp.2]; omega,
        by change (F₀.1 + split0K (h j)).natDegree ≤ m; rw [hp.2]; omega⟩
    · have hp := add_leadingCoeff_and_natDegree_eq (F₀ := F₀'.1) (u := split0K (h j)) (by omega)
      exact ⟨by change (F₀'.1 + split0K (h j)).leadingCoeff = c; rw [hp.1, hF0'_lc],
        by change m + 1 - κmax ≤ (F₀'.1 + split0K (h j)).natDegree; rw [hp.2]; omega,
        by change (F₀'.1 + split0K (h j)).natDegree ≤ m; rw [hp.2]; omega⟩
  have hpart := sum_monicDegK_eq_sum_top_const_subBoxK hκ1 h2κ
    (fun F₁ => (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h j)) *
      (∏ j : Fin L, muK (F₀'.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h j)) *
      signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * F₁ ^ 2) + Φ (F₀'.1 ^ 2 + Polynomial.X * F₁ ^ 2)))
  have hgramR : (gramInnerTwistedOddK h m Φ F₀.1 F₀'.1 : ℝ) =
      ∑ top : MonicDegK K (2 * κmax - 1), ∑ a₀ : K, ((∑ x ∈ subBoxK α β 0,
        (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X *
            ((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        (∏ j : Fin L, muK (F₀'.1 ^ 2 + Polynomial.X *
            ((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X *
            ((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2) +
                Φ (F₀'.1 ^ 2 + Polynomial.X *
            ((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2)) : ℤ) : ℝ) := by
    unfold gramInnerTwistedOddK; rw [hpart, Int.cast_sum]
    exact Finset.sum_congr rfl (fun _ _ => Int.cast_sum _ _)
  rw [hgramR, div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ m)]
  calc _ ≤ ∑ top : MonicDegK K (2 * κmax - 1), ∑ a₀ : K, |((∑ x ∈ subBoxK α β 0,
          (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X *
              ((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
          (∏ j : Fin L, muK (F₀'.1 ^ 2 + Polynomial.X *
              ((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
          signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X *
              ((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2) +
                  Φ (F₀'.1 ^ 2 + Polynomial.X *
              ((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2)) : ℤ) : ℝ)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ _top : MonicDegK K (2 * κmax - 1), ∑ _a₀ : K, tdualSplitVdCRhsK S * (qK K : ℝ) ^ m_box := by
        refine Finset.sum_le_sum (fun top _ => Finset.sum_le_sum (fun a₀ _ => ?_))
        set F₁_base := top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀
        have hm_pos : 0 < m := by omega
        have hF1b_mon : F₁_base.Monic ∧ F₁_base.natDegree = m := by
          have hmT : (top.1 * Polynomial.X ^ (m_box + 1)).Monic := top.2.1.mul (Polynomial.monic_X_pow _)
          have hdT : (top.1 * Polynomial.X ^ (m_box + 1)).natDegree = m := by
            rw [Polynomial.natDegree_mul top.2.1.ne_zero (pow_ne_zero _ Polynomial.X_ne_zero),
              Polynomial.natDegree_X_pow, top.2.2]; dsimp only [m_box]; omega
          have hlt : (Polynomial.C a₀).degree < (top.1 * Polynomial.X ^ (m_box + 1)).degree := by
            rw [Polynomial.degree_eq_natDegree hmT.ne_zero, hdT]
            exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hm_pos)
          exact ⟨hmT.add_of_left hlt,
            by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
                (by rw [Polynomial.natDegree_C, hdT]; exact hm_pos), hdT]⟩
        refine tdual_subBox_twisted_avg_le_splitVdCRhs_K hinj hc
          (fun side u hu => (hG_props side u hu).1) S
          (fun side u _ =>
            let G := condPolyK F₀.1 F₀'.1 side u
            let M := tdualModK c G
            if Polynomial.X ∣ G then evenInfSignK F₁_base (Polynomial.C c * M)
            else evenInfSignK (Polynomial.X * F₁_base) (Polynomial.C c * M))
          (fun side u _ => by dsimp only; split_ifs <;> exact abs_evenInfSignK _ _)
          (fun _ x hx side u hu v hv => ?_)
          (quad_step2_pair_pullback_anf2 hΦ F₀.1 F₀'.1 F₁_base)
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
        have hfx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 2 * κmax) := by
          have := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal x).mp hx; rwa [hαβ] at this
        have hvd : (split1K (h j)).natDegree ≤ m - 2 * κmax := by
          have := (splitK_deg_le_shiftMaxDegK h j).2; omega
        exact odd_single_crt_tdual_30 hc hκ1 h2κ hF1b_mon.1 hF1b_mon.2
          (hG_props side u hu).1 (hG_props side u hu).2.1 (hG_props side u hu).2.2 hvd hfx
    _ = tdualSplitVdCRhsK S * (qK K : ℝ) ^ m := by
        simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [card_monicDegK]
        change ((qK K ^ (2 * κmax - 1) : ℕ) : ℝ) * ((qK K : ℝ) * (tdualSplitVdCRhsK S * (qK K : ℝ) ^ m_box)) = _
        push_cast
        have hpow : (qK K : ℝ) ^ (2 * κmax - 1) * (qK K : ℝ) * (qK K : ℝ) ^ m_box = (qK K : ℝ) ^ m := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * κmax), ← pow_add,
            show 2 * κmax + m_box = m by dsimp only [m_box]; omega]
        calc (qK K : ℝ) ^ (2 * κmax - 1) * ((qK K : ℝ) * (tdualSplitVdCRhsK S * (qK K : ℝ) ^ m_box))
            = tdualSplitVdCRhsK S * ((qK K : ℝ) ^ (2 * κmax - 1) * (qK K : ℝ) * (qK K : ℝ) ^ m_box) := by ring
          _ = tdualSplitVdCRhsK S * (qK K : ℝ) ^ m := by rw [hpow]

theorem sum_biUnion_nat_le_30 {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) (f : α → ℕ) :
    (∑ x ∈ s.biUnion t, f x) ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    omega

theorem tdualLargePrimesK_sum_le_30 {L d_max j₀ : ℕ} (h : Fin L → K[X]) {c : K}
    {F₀ F₀' : K[X]}
    (hG_mon : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (Polynomial.C c⁻¹ * condPolyK F₀ F₀' side u).Monic ∧
      (Polynomial.C c⁻¹ * condPolyK F₀ F₀' side u).natDegree ≤ d_max) :
    (∑ P ∈ tdualLargePrimesK h c F₀ F₀' j₀, P.natDegree) ≤ 2 * L * d_max := by
  have hSU_card : ((Finset.univ : Finset Bool) ×ˢ uShiftsK h).card ≤ 2 * L := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
    exact Nat.mul_le_mul_left 2 (uShiftsK_card_le h)
  unfold tdualLargePrimesK
  refine (sum_biUnion_nat_le_30 _ _ (Polynomial.natDegree (R := K))).trans ?_
  calc _ ≤ ∑ _su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h, d_max :=
        Finset.sum_le_sum (fun su hsu => by
          have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
          set G := Polynomial.C c⁻¹ * condPolyK F₀ F₀' su.1 su.2
          set Ssf := irredSuppK (sqfreePartK G)
          calc (∑ P ∈ Ssf.filter _, P.natDegree) ≤ ∑ P ∈ Ssf, P.natDegree :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            _ = (sqfreePartK G).natDegree := by
                rw [sqfreePartK_eq_prod_irredSuppK,
                  Polynomial.natDegree_prod_of_monic Ssf _ (fun _ hP => monic_of_mem_irredSuppK hP)]
            _ ≤ G.natDegree := Polynomial.natDegree_le_of_dvd
                ⟨sqfullPartK G, monic_eq_sqfreePartK_mul_sqfullPartK (hG_mon su.1 su.2 hu).1⟩
                (hG_mon su.1 su.2 hu).1.ne_zero
            _ ≤ d_max := (hG_mon su.1 su.2 hu).2)
    _ = ((Finset.univ : Finset Bool) ×ˢ uShiftsK h).card * d_max := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 * L * d_max := Nat.mul_le_mul_right d_max hSU_card

theorem tdualLargePrimesK_sum_ge_of_one_fibre_30 {L d_min mBox j₀ hstar D₀ : ℕ}
    (hL : 1 ≤ L) (h : Fin L → K[X]) {c : K} {F₀ F₀' : K[X]}
    (hG_mon : ∀ u ∈ uShiftsK h,
      (Polynomial.C c⁻¹ * (F₀ + u)).Monic ∧ d_min ≤ (Polynomial.C c⁻¹ * (F₀ + u)).natDegree)
    (hsqf : ∀ u ∈ uShiftsK h, (sqfullPartK (Polynomial.C c⁻¹ * (F₀ + u))).natDegree ≤ hstar)
    (hsm : ∀ u ∈ uShiftsK h, (j0SmoothSqfK j₀ (Polynomial.C c⁻¹ * (F₀ + u))).natDegree ≤ D₀)
    (hR_le : (tdualBaseBadModK h F₀ F₀').natDegree + hstar + D₀ + (mBox + 1) / 2 ≤ d_min) :
    (mBox + 1) / 2 ≤ ∑ P ∈ tdualLargePrimesK h c F₀ F₀' j₀, P.natDegree := by
  obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (uShiftsK_card_pos hL h)
  set G := Polynomial.C c⁻¹ * (F₀ + u₀)
  set Ssf := irredSuppK (sqfreePartK G)
  set S₁ := Ssf.filter (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ tdualBaseBadModK h F₀ F₀'))
  have htot : G.natDegree = (sqfullPartK G).natDegree + ∑ P ∈ Ssf, P.natDegree := by
    have h1 : G = sqfreePartK G * sqfullPartK G := monic_eq_sqfreePartK_mul_sqfullPartK (hG_mon u₀ hu₀).1
    have h2 : G.natDegree = (sqfreePartK G).natDegree + (sqfullPartK G).natDegree := by
      conv_lhs => rw [h1]; exact Polynomial.natDegree_mul (sqfreePartK_monic _).ne_zero (sqfullPartK_monic _).ne_zero
    have h3 : (sqfreePartK G).natDegree = ∑ P ∈ Ssf, P.natDegree := by
      rw [sqfreePartK_eq_prod_irredSuppK]
      exact Polynomial.natDegree_prod_of_monic Ssf _ (fun _ hP => monic_of_mem_irredSuppK hP)
    omega
  have hbad_le : (∑ P ∈ Ssf.filter (fun P => P ∣ tdualBaseBadModK h F₀ F₀'), P.natDegree) ≤
      (tdualBaseBadModK h F₀ F₀').natDegree := by
    have hle := Polynomial.natDegree_le_of_dvd ((prod_monic_primes_dvd_iff_K
      (S := Ssf.filter (fun P => P ∣ tdualBaseBadModK h F₀ F₀'))
      (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
      (fun _ hP => prime_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
      (tdualBaseBadModK h F₀ F₀')).mpr (fun _ hP => (Finset.mem_filter.mp hP).2))
      (tdualBaseBadModK_monic h F₀ F₀').ne_zero
    rwa [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)] at hle
  have hsm_le : (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₀), P.natDegree) ≤ D₀ := by
    have hdeg : (j0SmoothSqfK j₀ G).natDegree = ∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₀), P.natDegree := by
      unfold j0SmoothSqfK
      exact Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
    rw [← hdeg]; exact hsm u₀ hu₀
  have hcov : Ssf ⊆ S₁ ∪ Ssf.filter (fun P => P.natDegree ≤ j₀) ∪
      Ssf.filter (fun P => P ∣ tdualBaseBadModK h F₀ F₀') := fun P hP => by
    by_cases h1 : P.natDegree ≤ j₀
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h1⟩))
    · by_cases h2 : P ∣ tdualBaseBadModK h F₀ F₀'
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, by omega, h2⟩))
  have hsum_cov : ∑ P ∈ Ssf, P.natDegree ≤ (∑ P ∈ S₁, P.natDegree) +
      (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₀), P.natDegree) +
      (∑ P ∈ Ssf.filter (fun P => P ∣ tdualBaseBadModK h F₀ F₀'), P.natDegree) := by
    have h1 := Finset.sum_le_sum_of_subset hcov (f := Polynomial.natDegree)
    have h2 := Finset.sum_union_inter (s₁ := S₁ ∪ Ssf.filter (fun P => P.natDegree ≤ j₀))
      (s₂ := Ssf.filter (fun P => P ∣ tdualBaseBadModK h F₀ F₀')) (f := Polynomial.natDegree)
    have h3 := Finset.sum_union_inter (s₁ := S₁) (s₂ := Ssf.filter (fun P => P.natDegree ≤ j₀))
      (f := Polynomial.natDegree)
    omega
  have hS1_sub : S₁ ⊆ tdualLargePrimesK h c F₀ F₀' j₀ := fun P hP =>
    Finset.mem_biUnion.mpr ⟨(false, u₀), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu₀⟩, hP⟩
  have hS1_le := Finset.sum_le_sum_of_subset hS1_sub (f := Polynomial.natDegree)
  have hsqG : (sqfullPartK G).natDegree ≤ hstar := hsqf u₀ hu₀
  have hGd : d_min ≤ G.natDegree := (hG_mon u₀ hu₀).2; omega

theorem good_pair_gramInnerTwistedEvenK_le_pow {L E₂ m j₂ K_gap D_cr hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hm49 : 49 ≤ m) (hmH : shiftMaxDegK h < m)
    (hK1 : 1 ≤ K_gap) (hjK : j₂ ≤ K_gap) (hKm : K_gap ≤ m - 1)
    (hE : 2 * 4 * 2 ^ (12 * L + 1) + 1 ≤ E₂)
    (hR_sum : 1 + (tdualBadShiftPolyK h).natDegree + L ^ 2 * D_cr + 2 * L * hstar + 2 * L * D₀ ≤ (m - 1) / 6)
    (hpack_fit : (4 * L + 1) * (1 + j₂) ≤ m)
    (hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hW16 : ((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    {F₀ F₀' : MonicDegK K m}
    (hgood0 : ¬ isBadColEvenK h m j₂ K_gap hstar D₀ F₀.1)
    (hgood1 : ¬ isBadColEvenK h m j₂ K_gap hstar D₀ F₀'.1)
    (hcross : ¬ HasBadCrossGcdK (fun j => split0K (h j)) D_cr F₀.1 F₀'.1)
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    |(gramInnerTwistedEvenK h m Φ F₀.1 F₀'.1 : ℝ)| / (qK K : ℝ) ^ m ≤
      vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hG_mon : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (condPolyK F₀.1 F₀'.1 side u).Monic ∧ (condPolyK F₀.1 F₀'.1 side u).natDegree = m := by
    intro side u hu; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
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
  unfold isBadColEvenK isBadPolyBandsK at hgood0 hgood1; push Not at hgood0 hgood1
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
  set S_lp := tdualLargePrimesK h (1 : K) F₀.1 F₀'.1 j₂
  have hS_mon : ∀ P ∈ S_lp, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_pr : ∀ P ∈ S_lp, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_deg_le : ∀ P ∈ S_lp, P.natDegree ≤ m := fun P hP => by
    obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hP
    have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
    have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    rw [inv_one, map_one, one_mul] at hPsf
    rw [← (hG_mon su.1 su.2 hu).2]
    exact Polynomial.natDegree_le_of_dvd ((mem_irredSuppK_iff (hG_ne su.1 su.2 hu)).mp hPsf).2.2 (hG_ne su.1 su.2 hu)
  have hS_no_top : ∀ P ∈ S_lp, ¬ ((m - 1) - K_gap ≤ P.natDegree ∧ P.natDegree ≤ m) := fun P hP ⟨h1, h2⟩ => by
    obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hP
    have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
    have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    rw [inv_one, map_one, one_mul] at hPsf
    cases hs : su.1
    · rw [hs] at hPsf; have := (hgood0 su.2 hu).2.2.1 P hPsf h1; omega
    · rw [hs] at hPsf; have := (hgood1 su.2 hu).2.2.1 P hPsf h1; omega
  have hS_no_mid : ∀ P ∈ S_lp, ¬ (((m - 1) - K_gap) / 2 ≤ P.natDegree ∧ P.natDegree ≤ ((m - 1) + 1) / 2) :=
    fun P hP ⟨h1, h2⟩ => by
      obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hP
      have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
      have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
      rw [inv_one, map_one, one_mul] at hPsf
      have h2' : P.natDegree ≤ m / 2 := by omega
      cases hs : su.1
      · rw [hs] at hPsf; have := (hgood0 su.2 hu).2.2.2 P hPsf h1; omega
      · rw [hs] at hPsf; have := (hgood1 su.2 hu).2.2.2 P hPsf h1; omega
  have hS_sum_ge : ((m - 1) + 1) / 2 ≤ ∑ P ∈ S_lp, P.natDegree :=
    tdualLargePrimesK_sum_ge_of_one_fibre_30 (d_min := m) hL h
      (fun u hu => by rw [inv_one, map_one, one_mul]; exact ⟨(hG_mon false u hu).1, le_of_eq (hG_mon false u hu).2.symm⟩)
      (fun u hu => hsqf false u hu) (fun u hu => hsm false u hu) (by
        have h1 : hstar ≤ 2 * L * hstar := Nat.le_mul_of_pos_left hstar (by omega)
        have h2 : D₀ ≤ 2 * L * D₀ := Nat.le_mul_of_pos_left D₀ (by omega); omega)
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := m - 1) (K_gap := K_gap) (m := m)
      (by omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₂ ≤ m - 1 :=
    rest_cap_of_no_top_K hjK hKm hS_deg_le hS_no_top
  let S := buildTDualSplitOfTargetK h one_ne_zero hG_ne hsqf hsm (by omega)
    hTsub hTge hTlt hT1 hrest_cap
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ 2 * L * m :=
    tdualLargePrimesK_sum_le_30 (d_max := m) h (fun side u hu => by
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
  have hRgap : (m - 1) / 16 ≤ (m - 1) - 2 * S.R.natDegree := by
    have hRp := (tdualSmallBadModK_props h one_ne_zero hG_ne hsqf hsm).2.1
    change (m - 1) / 16 ≤ (m - 1) - 2 * (tdualSmallBadModK h 1 F₀.1 F₀'.1 j₂).natDegree; omega
  have hRterm : (qK K : ℝ) ^ (-(((m - 1) - 2 * S.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)) := by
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
  exact (gramInnerTwistedEvenK_avg_le_splitVdCRhs_K hinj (by omega) hmH S hΦ).trans
    (tdualSplitVdCRhsK_le_of_params_pow (t_max := 4 * L) (M_cnt := 2 * L) (A := 4) (E_A := E₂)
      (m := m) (K_gap := K_gap) hL (by omega) (by omega) S ht_le
      (by simpa [show 3 * (4 * L) + 1 = 12 * L + 1 by ring] using hE)
      hsumB hωm hqj2 hRterm hbr)


end GeneralChar2Field
end Char2Chowla.Part30a
