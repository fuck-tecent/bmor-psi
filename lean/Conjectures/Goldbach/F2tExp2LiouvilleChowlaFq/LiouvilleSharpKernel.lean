import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleMaskedPeriod
import Conjectures.Goldbach.F2tExp2QuadAnfSarnak.Upstream.Part30aGlobalWalshU2FqSlice2

/- The split-to-vdC conversion adapts the MIT-licensed Part 30a argument.
All primes here use the sharp coordinate, including those whose fibre derivative
contains a factor X. The periodic amplitude and the ANF phase may vary. -/
namespace LiouvilleSharpKernel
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
open Char2Chowla.Part30a
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

noncomputable def sharpM (c : K) (F F' : K[X]) (s : Bool × K[X]) : K[X] :=
  C c⁻¹ * condPolyK F F' s.1 s.2

noncomputable def owner {L : ℕ} (h : Fin L → K[X]) (c : K) (F F' P : K[X]) : Bool × K[X] :=
  if hex : ∃ s ∈ (univ : Finset Bool) ×ˢ uShiftsK h,
    P ∈ irredSuppK (sqfreePartK (sharpM c F F' s)) then Classical.choose hex else (false,0)

noncomputable def factor {L : ℕ} (h : Fin L → K[X]) (c : K) (F F' base A : K[X])
    (x : K[X] × K[X]) : ℤ :=
  chiProdK_tdual (fun _ => sqrtK c⁻¹) (fun _ => false) (fun _ => tdualCaffK c base false)
    (fun P => sharpM c F F' (owner h c F F' P))
    (fun P => tdualUShiftsK c false h (owner h c F F' P).2) A x

theorem packed {L m_box j₀ : ℕ} {h : Fin L → K[X]} {c : K} (hc : c ≠ 0)
    {F₀ F₀' : K[X]} (base : K[X])
    (hG_lc : ∀ side : Bool, ∀ u ∈ uShiftsK h, (condPolyK F₀ F₀' side u).leadingCoeff = c)
    (S : TDualAdmissibleSplitK h c F₀ F₀' m_box j₀)
    (fR : K[X] × K[X] → ℤ) (hf : ∀ x, |fR x| ≤ 1) (hp : LiouvilleMaskedPeriod.periodic S.R fR)
    (Ψ : (K[X] × K[X]) → ZMod 2) (hΨ : ANFDegreeLeK 2 Ψ) :
    |((∑ x ∈ subBoxK ((m_box+1)/2) (m_box/2) 0,
      fR x * (∏ r : Fin S.Bs.length, factor h c F₀ F₀' base S.Bs[r.1] x) *
      factor h c F₀ F₀' base S.Qstar x * signZ2 (Ψ x) : ℤ) : ℝ)| ≤
      tdualSplitVdCRhsK S * (qK K : ℝ)^m_box := by
  classical
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  let α := (m_box+1)/2
  let β := m_box/2
  have hαβ : α+β=m_box := by dsimp [α,β]; omega
  have hbal : α=β ∨ α=β+1 := by dsimp [α,β]; omega
  have hcinv := inv_ne_zero hc
  have hγ : sqrtK c⁻¹ ≠ 0 := fun h0 => hcinv ((sqrtK_eq_zero_iff c⁻¹).mp h0)
  have hBpm := list_prod_monic_30 S.hBs_mon
  have hcop_all : IsCoprime (S.Bs.prod*S.Qstar) S.R := (list_prod_isCoprime_30 S.hBsR).mul_left S.hQR
  let suOf := owner h c F₀ F₀'
  let compM := fun P => sharpM c F₀ F₀' (suOf P)
  let compU := fun P => tdualUShiftsK c false h (suOf P).2
  have hloc (P : K[X]) (hP : P ∈ irredSuppK (S.Bs.prod*S.Qstar)) :
      P ∣ compM P ∧ ¬ (P^2 ∣ compM P) ∧ (compU P).Nonempty ∧ (compU P).card ≤ L ∧
      (∀ w₁ ∈ compU P, ∀ w₂ ∈ compU P, w₁ ≠ w₂ → ¬ (P ∣ w₁+w₂)) := by
    have hex : ∃ s ∈ (univ : Finset Bool) ×ˢ uShiftsK h,
        P ∈ irredSuppK (sqfreePartK (sharpM c F₀ F₀' s)) := by
      obtain ⟨u,hu,h0|h1⟩ := S.hsub P hP
      · exact ⟨(false,u),mem_product.mpr ⟨mem_univ _,hu⟩,h0⟩
      · exact ⟨(true,u),mem_product.mpr ⟨mem_univ _,hu⟩,h1⟩
    have hs : (suOf P) ∈ (univ : Finset Bool) ×ˢ uShiftsK h ∧
        P ∈ irredSuppK (sqfreePartK (compM P)) := by
      simpa only [suOf,compM,owner,dite_eq_left hex] using Classical.choose_spec hex
    have hu := (mem_product.mp hs.1).2
    have hpr := prime_of_mem_irredSuppK hP
    have hmon := monic_of_mem_irredSuppK hP
    have hG : condPolyK F₀ F₀' (suOf P).1 (suOf P).2 ≠ 0 := fun hz =>
      hc (by rw [← hG_lc _ _ hu,hz,leadingCoeff_zero])
    have hM : compM P ≠ 0 := mul_ne_zero (C_ne_zero.mpr hcinv) hG
    have hm := mem_irredSuppK_sqfreePartK.mp hs.2
    have hnr : ¬P ∣ S.R := fun hPR => hpr.not_isUnit
      (hcop_all.isUnit_of_dvd' ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mp hP).2.2 hPR)
    have hPX : P ≠ X := fun e => hnr (e ▸ S.hXR)
    refine ⟨(dvd_iff_multK_pos hmon hpr hM).mpr (multK_pos_of_mem_irredSuppK hm.1), ?_,
      Nonempty.image (card_pos.mp (vShiftsAtK_card_pos hu)) _, card_image_le.trans (vShiftsAtK_card_le h _), ?_⟩
    · intro hsq
      have h2 := (pow_dvd_iff_multK_le hmon hpr hM 2).mp hsq
      have h1 := hm.2
      omega
    · intro w₁ hw₁ w₂ hw₂ hn hd
      obtain ⟨v₁,hv₁,rfl⟩ := mem_image.mp hw₁
      obtain ⟨v₂,hv₂,rfl⟩ := mem_image.mp hw₂
      have hv : v₁≠v₂ := fun e => hn (by rw [e])
      change P ∣ C c⁻¹*X*v₁ + C c⁻¹*X*v₂ at hd
      rw [← mul_add] at hd
      have hcop : IsCoprime (C c⁻¹*X) P :=
        (isCoprime_C_of_ne_zero hcinv).mul_left (isCoprime_X_of_monic_irred_ne_X hmon hpr.irreducible hPX)
      exact hnr (dvd_trans (dvd_trans (hcop.symm.dvd_of_dvd_mul_left hd)
        (dvd_tdualBadShiftPolyK_of_ne_vShift hu hv₁ hv₂ hv)) S.hbadR)
  let data : TDualFibreSplitDataK K := {
    α := α, β := β, hbal := hbal, x₀ := 0, L := L, t := S.Bs.length, j₀ := j₀,
    R := S.R, B := fun r => S.Bs[r.1], Qstar := S.Qstar,
    fR := fR,
    compγ := fun _ => sqrtK c⁻¹, compIsTdiv := fun _ => false, compCaff := fun _ => tdualCaffK c base false,
    compM := compM, compU := compU,
    hRm := S.hRm, hXR := S.hXR,
    hRdegA := by have := S.hRdeg; omega, hRdegB := by have := S.hRdeg; omega,
    hfR_abs := hf,
    hfR_inv := hp,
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
  change |((subBoxTwistedSumK_tdual data Ψ : ℤ) : ℝ)| ≤ _
  have havg := subBoxTwistedSumK_tdual_avg_le data hΨ
  have hmBox : data.mBox = m_box := hαβ
  rw [← div_le_iff₀ (by positivity : (0:ℝ) < (qK K : ℝ)^m_box)]
  refine le_trans (by simpa only [hmBox] using havg) ?_
  apply le_of_eq
  unfold tdualSplitVdCRhsK TDualFibreSplitDataK.E_ind TDualFibreSplitDataK.diagTerm
    TDualFibreSplitDataK.divTerm TDualFibreSplitDataK.stabTerm TDualFibreSplitDataK.walshTerm
    TDualFibreSplitDataK.maxBinInv TDualFibreSplitDataK.omegaStar TDualFibreSplitDataK.kSteps
  simp only [hmBox]; rfl

end LiouvilleSharpKernel
