import Conjectures.Goldbach.F2tExp2LiouvilleChowlaFq.LiouvilleFibreRows
import Conjectures.Goldbach.F2tExp2QuadAnfSarnak.Upstream.Part30aGlobalWalshU2FqSlice2

/-
The supporting multiplicative CRT argument and vdC normalisation are adapted from
Char2Chowla.Part27b2C and Part30a by nap, released under Apache 2.0.
-/

namespace LiouvilleRowVdC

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


variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

open Char2Chowla.Part30a
open LiouvilleMaskedPeriod LiouvilleTDualGauge LiouvilleFibreQuotient LiouvilleDilatedGauge LiouvilleFibreRows

omit [Fintype K] [CharP K 2] in
private theorem list_prod_monic_of_forall_K {Bs : List K[X]}
    (hBs_mon : ∀ B ∈ Bs, B.Monic) : Bs.prod.Monic := by
  induction Bs with
  | nil => exact Polynomial.monic_one
  | cons B rest ih =>
    exact (hBs_mon B List.mem_cons_self).mul (ih (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ)))

omit [Fintype K] [CharP K 2] in
private theorem list_prod_isCoprime_of_forall_K {Bs : List K[X]} {M : K[X]}
    (hBsM : ∀ B ∈ Bs, IsCoprime B M) : IsCoprime Bs.prod M := by
  induction Bs with
  | nil => exact isCoprime_one_left
  | cons B rest ih =>
    exact (hBsM B List.mem_cons_self).mul_left (ih (fun Q hQ => hBsM Q (List.mem_cons_of_mem B hQ)))

private theorem chiProdK_mul (Mof : K[X] → K[X]) (Uof : K[X] → Finset K[X]) {A B : K[X]}
    (hA : A ≠ 0) (hB : B ≠ 0) (hcop : IsCoprime A B) (x : K[X] × K[X]) :
    chiProdK Mof Uof (A * B) x = chiProdK Mof Uof A x * chiProdK Mof Uof B x := by
  unfold chiProdK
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

private theorem chiProdK_list_prod (Mof : K[X] → K[X]) (Uof : K[X] → Finset K[X])
    (x : K[X] × K[X]) {Bs : List K[X]} (hBs_mon : ∀ B ∈ Bs, B.Monic) (hBs_pw : Bs.Pairwise IsCoprime) :
    chiProdK Mof Uof Bs.prod x = (Bs.map (fun B => chiProdK Mof Uof B x)).prod := by
  induction Bs with
  | nil =>
    simp only [List.prod_nil, List.map_nil, chiProdK]
    have h1 : irredSuppK (1 : K[X]) = ∅ := by
      ext P; simp only [Finset.notMem_empty, iff_false, mem_irredSuppK_iff one_ne_zero]
      rintro ⟨_, hIrr, hd⟩; exact hIrr.not_isUnit (isUnit_of_dvd_one hd)
    rw [h1, Finset.prod_empty]
  | cons B rest ih =>
    rcases List.pairwise_cons.mp hBs_pw with ⟨hBrest, hrestpw⟩
    have hBm := hBs_mon B List.mem_cons_self
    have hrestm := list_prod_monic_of_forall_K (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ))
    have hcopB : IsCoprime B rest.prod :=
      (list_prod_isCoprime_of_forall_K (fun Q hQ => (hBrest Q hQ).symm)).symm
    rw [List.prod_cons, chiProdK_mul Mof Uof hBm.ne_zero hrestm.ne_zero hcopB,
      List.map_cons, List.prod_cons, ih (fun Q hQ => hBs_mon Q (List.mem_cons_of_mem B hQ)) hrestpw]

private theorem multi_fibre_nonR_prod_eq_K {L : ℕ} {h : Fin L → K[X]}
    {F₁ R Qstar : K[X]} {Bs : List K[X]}
    (hM_pos : ∀ v ∈ fibreShiftsK h, (F₁ + v).Monic ∧ 1 ≤ (F₁ + v).natDegree)
    (hbadR : badShiftPolyK h ∣ R)
    (hBs_mon : ∀ B ∈ Bs, B.Monic) (hQmon : Qstar.Monic)
    (hBs_pw : Bs.Pairwise IsCoprime) (hBsR : ∀ B ∈ Bs, IsCoprime B R)
    (hQR : IsCoprime Qstar R) (hBsQ : ∀ B ∈ Bs, IsCoprime B Qstar)
    (hcover : ∀ v ∈ fibreShiftsK h, ∀ P ∈ irredSuppK (sqfreePartK (F₁ + v)),
      P ∣ R ∨ P ∣ Bs.prod ∨ P ∣ Qstar)
    (hsub : ∀ P ∈ irredSuppK (Bs.prod * Qstar),
      ∃ v ∈ fibreShiftsK h, P ∈ irredSuppK (sqfreePartK (F₁ + v)))
    (x : K[X] × K[X]) :
    let vOf : K[X] → K[X] := fun P =>
      if hex : ∃ v ∈ fibreShiftsK h, P ∈ irredSuppK (sqfreePartK (F₁ + v))
      then Classical.choose hex else 0
    let Mof : K[X] → K[X] := fun P => F₁ + vOf P
    let Uof : K[X] → Finset K[X] := fun P => uShiftsAtK h (vOf P)
    (∏ v ∈ fibreShiftsK h,
      ∏ P ∈ (irredSuppK (sqfreePartK (F₁ + v))).filter (fun P => ¬ (P ∣ R)),
        chiMultiPK (F₁ + v) (uShiftsAtK h v) P x) =
      (Bs.map (fun B => chiProdK Mof Uof B x)).prod * chiProdK Mof Uof Qstar x := by
  intro vOf Mof Uof
  have hBpm := list_prod_monic_of_forall_K hBs_mon
  have hcop_all : IsCoprime (Bs.prod * Qstar) R := (list_prod_isCoprime_of_forall_K hBsR).mul_left hQR
  have hv_uniq : ∀ P, ¬ (P ∣ badShiftPolyK h) → ∀ v₁ ∈ fibreShiftsK h, ∀ v₂ ∈ fibreShiftsK h,
      P ∣ F₁ + v₁ → P ∣ F₁ + v₂ → v₁ = v₂ := fun P hPnb v₁ hv₁ v₂ hv₂ h1 h2 => by
    by_contra hne
    have hsum : v₁ + v₂ = (F₁ + v₁) + (F₁ + v₂) := by
      calc v₁ + v₂ = (F₁ + F₁) + (v₁ + v₂) := by rw [add_self_polyK, zero_add]
        _ = (F₁ + v₁) + (F₁ + v₂) := by ring
    exact hPnb (dvd_trans (hsum ▸ dvd_add h1 h2) (dvd_badShiftPolyK_of_ne_fibre hv₁ hv₂ hne))
  have hdisj : ∀ v₁ ∈ fibreShiftsK h, ∀ v₂ ∈ fibreShiftsK h, v₁ ≠ v₂ →
      Disjoint ((irredSuppK (sqfreePartK (F₁ + v₁))).filter (fun P => ¬ (P ∣ R)))
               ((irredSuppK (sqfreePartK (F₁ + v₂))).filter (fun P => ¬ (P ∣ R))) := by
    intro v₁ hv₁ v₂ hv₂ hne; rw [Finset.disjoint_left]; intro P h1 h2
    have hPpr := prime_of_mem_irredSuppK (Finset.mem_filter.mp h1).1
    have hPmon := monic_of_mem_irredSuppK (Finset.mem_filter.mp h1).1
    have hd1 : P ∣ F₁ + v₁ := (dvd_iff_multK_pos hPmon hPpr (hM_pos v₁ hv₁).1.ne_zero).mpr
      (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp h1).1).1)
    have hd2 : P ∣ F₁ + v₂ := (dvd_iff_multK_pos hPmon hPpr (hM_pos v₂ hv₂).1.ne_zero).mpr
      (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp h2).1).1)
    exact hne (hv_uniq P (fun hdb => (Finset.mem_filter.mp h1).2 (dvd_trans hdb hbadR)) v₁ hv₁ v₂ hv₂ hd1 hd2)
  have hunion : (fibreShiftsK h).biUnion (fun v =>
      (irredSuppK (sqfreePartK (F₁ + v))).filter (fun P => ¬ (P ∣ R))) =
      irredSuppK (Bs.prod * Qstar) := by
    ext P; simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨v, hv, hPmem, hPnr⟩
      have hdvd : P ∣ Bs.prod * Qstar := by
        rcases hcover v hv P hPmem with hR' | hB' | hQ'
        · exact absurd hR' hPnr
        · exact dvd_mul_of_dvd_left hB' _
        · exact dvd_mul_of_dvd_right hQ' _
      exact (mem_irredSuppK_iff (hBpm.mul hQmon).ne_zero).mpr
        ⟨monic_of_mem_irredSuppK hPmem, irreducible_of_mem_irredSuppK hPmem, hdvd⟩
    · intro hP
      obtain ⟨v, hv, hPmem⟩ := hsub P hP
      have hPpr := prime_of_mem_irredSuppK hP
      have hPdvd := ((mem_irredSuppK_iff (hBpm.mul hQmon).ne_zero).mp hP).2.2
      exact ⟨v, hv, hPmem, fun hPR => hPpr.not_isUnit (hcop_all.isUnit_of_dvd' hPdvd hPR)⟩
  have hv_eq : ∀ v ∈ fibreShiftsK h, ∀ P ∈ (irredSuppK (sqfreePartK (F₁ + v))).filter
      (fun P => ¬ (P ∣ R)), vOf P = v := by
    intro v hv P hP
    have hm := Finset.mem_filter.mp hP
    have hex : ∃ w ∈ fibreShiftsK h, P ∈ irredSuppK (sqfreePartK (F₁ + w)) := ⟨v, hv, hm.1⟩
    have hspec := Classical.choose_spec hex
    have hveq : vOf P = Classical.choose hex := by dsimp only [vOf]; rw [dite_eq_left hex]
    rw [hveq]
    have hPpr := prime_of_mem_irredSuppK hm.1; have hPmon := monic_of_mem_irredSuppK hm.1
    exact hv_uniq P (fun hdb => hm.2 (dvd_trans hdb hbadR)) (Classical.choose hex) hspec.1 v hv
      ((dvd_iff_multK_pos hPmon hPpr (hM_pos _ hspec.1).1.ne_zero).mpr
        (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp hspec.2).1))
      ((dvd_iff_multK_pos hPmon hPpr (hM_pos v hv).1.ne_zero).mpr
        (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp hm.1).1))
  have h1 : (∏ v ∈ fibreShiftsK h,
      ∏ P ∈ (irredSuppK (sqfreePartK (F₁ + v))).filter (fun P => ¬ (P ∣ R)),
        chiMultiPK (F₁ + v) (uShiftsAtK h v) P x) = chiProdK Mof Uof (Bs.prod * Qstar) x := by
    unfold chiProdK
    rw [← hunion, Finset.prod_biUnion hdisj]
    exact Finset.prod_congr rfl (fun v hv => Finset.prod_congr rfl (fun P hP => by
      dsimp only [Mof, Uof]; rw [hv_eq v hv P hP]))
  rw [h1, chiProdK_mul Mof Uof hBpm.ne_zero hQmon.ne_zero (list_prod_isCoprime_of_forall_K hBsQ),
    chiProdK_list_prod Mof Uof x hBs_mon hBs_pw]

/-- The original split vdC bound applies to any integrand with a bounded periodic factor
and a single quadratic phase times the unscaled good-prime characters. -/
theorem subBox_bound_of_factors {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    {F₁ : K[X]} (hM_pos : ∀ v ∈ fibreShiftsK h, (F₁ + v).Monic ∧ 1 ≤ (F₁ + v).natDegree)
    {m_box j₀ : ℕ} (x₀ : K[X] × K[X]) (S : AdmissibleSplitK h F₁ m_box j₀)
    (H fR : (K[X] × K[X]) → ℤ) (hfR1 : ∀ x, |fR x| ≤ 1) (hfR_per : periodic S.R fR)
    {Ψ : (K[X] × K[X]) → ZMod 2} (hΨ : ANFDegreeLeK 2 Ψ)
    (hH : ∀ x ∈ subBoxK ((m_box+1)/2) (m_box/2) x₀,
      H x = fR x * (∏ v ∈ fibreShiftsK h, ∏ P ∈ good (F₁+v) S.R, chiMultiPK (F₁+v) (uShiftsAtK h v) P x) * signZ2 (Ψ x)) :
    (|∑ x ∈ subBoxK ((m_box+1)/2) (m_box/2) x₀, (H x : ℝ)|) ≤
      splitVdCRhsK S * (qK K : ℝ)^m_box := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  set α := (m_box + 1) / 2; set β := m_box / 2
  have hαβ : α + β = m_box := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  obtain ⟨_, _, _, _, _, hloc, _⟩ :=
    multi_fibre_crt_split_K (Sbox := ∅) hinj hM_pos (fun _ _ => 1)
      (by simp) (by simp) S.hbadR S.hsqfR S.hBs_mon S.hQmon S.hBs_pw S.hBsR S.hQR S.hBsQ S.hcover S.hsub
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
    hfR_inv := fun x t₁ t₂ => hfR_per x t₁ t₂,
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
  have hprod_fin (x : K[X] × K[X]) : (S.Bs.map (fun B => chiProdK Mof Uof B x)).prod =
      ∏ r : Fin S.Bs.length, chiProdK Mof Uof (S.Bs[r.1]) x := by
    rw [← List.prod_ofFn]; congr 1; apply List.ext_getElem (by simp) (fun i _ _ => by simp)
  have hsum_eq : (∑ x ∈ subBoxK α β x₀, H x) = subBoxTwistedSumK data Ψ := by
    unfold subBoxTwistedSumK
    apply sum_congr rfl
    intro x hx
    rw [hH x hx]
    have hgood := multi_fibre_nonR_prod_eq_K hM_pos S.hbadR S.hBs_mon S.hQmon S.hBs_pw S.hBsR S.hQR S.hBsQ S.hcover S.hsub x
    change (∏ v ∈ fibreShiftsK h, ∏ P ∈ good (F₁+v) S.R, chiMultiPK (F₁+v) (uShiftsAtK h v) P x) =
      (S.Bs.map (fun B => chiProdK Mof Uof B x)).prod * chiProdK Mof Uof S.Qstar x at hgood
    rw [hgood,hprod_fin x]
    dsimp only [data]
    ring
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
  rw [← Int.cast_sum, ← Int.cast_abs, hsum_eq, Int.cast_abs, ← div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ)^m_box)]
  refine hroot.trans_eq ?_
  unfold splitVdCRhsK FibreSplitDataK.E_ind FibreSplitDataK.diagTerm FibreSplitDataK.divTerm
    FibreSplitDataK.stabTerm FibreSplitDataK.walshTerm FibreSplitDataK.maxBinInv
    FibreSplitDataK.omegaStar FibreSplitDataK.kSteps
  simp only [hmBox]; rfl

end LiouvilleRowVdC
