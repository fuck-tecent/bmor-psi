import Conjectures.Goldbach.F2tExp2HigherGowersUsAnf.Part30d2AnfDStep2GramFq

-- Arbitrary-degree ANF exponent-2 quadrant assembly over finite characteristic-2 fields.

namespace GoldbachF2tExp2GowersAux.Part30d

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

/-! ## §3. Step-1 Good-Row `O(m^{-A})` Bounds for Arbitrary `ANFDegreeLeK D` -/

/-- Direct sub-box VdC bridge for any `ANFDegreeLeK D Ψ` with `D ≤ 3 * S.Bs.length + 2`. -/
theorem subBox_twisted_avg_le_splitVdCRhs_anfD_K {L D : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    {F₁ : K[X]} (hM_pos : ∀ v ∈ fibreShiftsK h, (F₁ + v).Monic ∧ 1 ≤ (F₁ + v).natDegree)
    {m_box j₀ : ℕ} (x₀ : K[X] × K[X])
    (εof : K[X] → K[X] → ℤ) (hε_abs : ∀ v u, |εof v u| = 1)
    (hsingle : ∀ x ∈ subBoxK ((m_box + 1) / 2) (m_box / 2) x₀, ∀ v ∈ fibreShiftsK h, ∀ u ∈ uShiftsAtK h v,
      muK ((frobNormMapK x + u) ^ 2 + Polynomial.X * (F₁ + v) ^ 2) =
        εof v u * chiSingleHcanK (F₁ + v) u x *
          ∏ P ∈ irredSuppK (sqfreePartK (F₁ + v)), chiMultiPK (F₁ + v) {u} P x)
    (S : AdmissibleSplitK h F₁ m_box j₀) (hD_len : D ≤ 3 * S.Bs.length + 2)
    {Ψ : (K[X] × K[X]) → ZMod 2} (hΨ : ANFDegreeLeK D Ψ) :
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
  have hBpm : S.Bs.prod.Monic := list_prod_monic_30b S.hBs_mon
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
  have hvdc := prop_multifibre_vdc_anfD_Fq data hD_len hΨ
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

/-- Phase-twisted even-degree top-slice fibre bound for any `ANFDegreeLeK D Φ`. -/
theorem even_twisted_avg_le_splitVdCRhs_anfD_K {L D : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    (c : Kˣ) {m Kcod j₀ : ℕ} (hK1 : 1 ≤ Kcod) (hKm : 2 * Kcod + 2 + shiftMaxDegK h ≤ m)
    {M : MonicDegK K (m - Kcod)} (hHK : shiftMaxDegK h + 1 ≤ m - Kcod)
    (S : AdmissibleSplitK (fun i => Polynomial.C ((c : K)⁻¹ ^ 2) * h i) M.1 (m - (2 * Kcod - 1)) j₀)
    (hD_len : D ≤ 3 * S.Bs.length + 2)
    {Φ : K[X] → ZMod 2} (hΦ : ANFDegreeLeK D Φ) :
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
  refine subBox_twisted_avg_le_splitVdCRhs_anfD_K hinj_c (fun v hv => ⟨(hM_pos v hv).1, (hM_pos v hv).2.1⟩)
    (splitPairK (Polynomial.C (c : K)⁻¹ * F₀_base.1))
    (fun v _ => evenInfSignK F₀_base.1 (Polynomial.C (c : K) * (M.1 + v)))
    (fun v _ => abs_evenInfSignK _ _) (fun x hx v hv u hu => ?_) S hD_len
    (anfD_step1_pullback hΦ (c : K) (Polynomial.C (c : K) * M.1))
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

/-- Phase-twisted odd-degree fibre bound for any `ANFDegreeLeK D Φ`. -/
theorem odd_twisted_avg_le_splitVdCRhs_anfD_K {L D : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    {m j₀ : ℕ} (hmH : shiftMaxDegK h + 1 ≤ m) {F₁ : MonicDegK K m}
    (S : AdmissibleSplitK h F₁.1 (m + 1) j₀) (hD_len : D ≤ 3 * S.Bs.length + 2)
    {Φ : K[X] → ZMod 2} (hΦ : ANFDegreeLeK D Φ) :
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
  have hΨ : ANFDegreeLeK D (fun x : K[X] × K[X] => Φ (frobNormMapK x ^ 2 + Polynomial.X * F₁.1 ^ 2)) := by
    have h1 := anfD_step1_pullback hΦ (1 : K) F₁.1
    simpa only [map_one, one_mul] using h1
  refine subBox_twisted_avg_le_splitVdCRhs_anfD_K hinj (fun v hv => ⟨(hM_pos v hv).1, (hM_pos v hv).2.1⟩)
    0 (fun _ _ => oddInfSignK K m) (fun _ _ => abs_oddInfSignK m) (fun x hx v hv u hu => ?_) S hD_len hΨ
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

private theorem largePrimesK_sum_le_30d {L d j₀ : ℕ} (h : Fin L → K[X]) {M : K[X]}
    (hM_mon : ∀ v ∈ fibreShiftsK h, (M + v).Monic ∧ (M + v).natDegree = d) :
    (∑ P ∈ largePrimesK h M j₀, P.natDegree) ≤ L * d := by
  calc (∑ P ∈ largePrimesK h M j₀, P.natDegree)
      ≤ ∑ v ∈ fibreShiftsK h, ∑ P ∈ (irredSuppK (sqfreePartK (M + v))).filter
          (fun P => j₀ < P.natDegree ∧ ¬ (P ∣ badShiftPolyK h)), P.natDegree :=
        sum_biUnion_nat_le_30b _ _ Polynomial.natDegree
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

private theorem largePrimesK_sum_ge_of_one_fibre_30d {L d mBox j₀ hstar D₀ : ℕ} (hL : 1 ≤ L)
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

/-- **Step 1 Odd Good-Row Phase-Twisted `O(1 / m^A)` Bound** for arbitrary `ANFDegreeLeK D Φ`. -/
theorem good_row_odd_twisted_anfD_avg_le_pow {L D A E_A m j₁ K_gap hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hm48 : 48 ≤ m) (hmH : shiftMaxDegK h + 1 ≤ m)
    (hK1 : 1 ≤ K_gap) (hjK : j₁ ≤ K_gap) (hKm : K_gap ≤ m + 1)
    (hE : 2 * A * 2 ^ (3 * (2 * L + D) + 1) + 1 ≤ E_A)
    (hR_sum : (badShiftPolyK h).natDegree + L * hstar + L * D₀ ≤ (m + 1) / 6)
    (hpack_fit : (2 * L + 1) * j₁ ≤ m)
    (hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hW16 : ((2 : ℝ) ^ (3 * (2 * L + D) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁)
    (hqmb16 : (qK K : ℝ) ^ (-(((m + 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    {F₁ : MonicDegK K m}
    (hgood : ¬ isBadRowOddK h m j₁ K_gap hstar D₀ F₁.1)
    {Φ : K[X] → ZMod 2} (hΦ : ANFDegreeLeK D Φ) :
    (|oddPhaseFibreSumK h m Φ F₁.1| : ℝ) / (qK K : ℝ) ^ (m + 1) ≤
      vdcPowConst (2 * L + D) L L / (m : ℝ) ^ A := by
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
    largePrimesK_sum_ge_of_one_fibre_30d hL h hM_mon hsqf hsm (by
      have h1 : hstar ≤ L * hstar := Nat.le_mul_of_pos_left hstar hL
      have h2 : D₀ ≤ L * D₀ := Nat.le_mul_of_pos_left D₀ hL; omega)
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := m + 1) (K_gap := K_gap) (m := m)
      (by omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₁ ≤ m + 1 :=
    rest_cap_of_no_top_K hjK hKm hS_deg_le hS_no_top
  let S := buildSplitOfTargetK h (fun v hv => (hM_mon v hv).1) hsqf hsm (by omega)
    hTsub hTge hTlt hT1 hrest_cap
  let S' := padSplitWithOnes S D (by omega)
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ L * m := largePrimesK_sum_le_30d h hM_mon
  have ht_le : S.Bs.length ≤ 2 * L :=
    card_greedyBinPackK_le_two_mul_M hL hTsub (by omega) hS_mon hS_sum_le hTge (by
      have : m - (m + 1) = 0 := by omega
      rw [this, zero_add]; exact hpack_fit)
  have ht'_le : S'.Bs.length ≤ 2 * L + D := by
    change (S.Bs ++ List.replicate D 1).length ≤ 2 * L + D
    simp only [List.length_append, List.length_replicate]; omega
  have hD_len : D ≤ 3 * S'.Bs.length + 2 := by
    change D ≤ 3 * (S.Bs ++ List.replicate D 1).length + 2
    simp only [List.length_append, List.length_replicate]; omega
  have hsumB : (∑ r : Fin S'.Bs.length, (irredSuppK (S'.Bs[r.1])).card) ≤ L * m := by
    change (∑ r : Fin (S.Bs ++ List.replicate D 1).length,
      (irredSuppK ((S.Bs ++ List.replicate D 1)[r.1])).card) ≤ L * m
    rw [sum_irredSuppK_append_replicate_one]
    exact (sum_irredSuppK_greedyBinPackK_le hS_mon).trans hS_sum_le
  have hQirred : irredSuppK S'.Qstar = T :=
    irredSuppK_prod_monic_primes T (fun P hP => ⟨hS_mon P (hTsub hP), hS_pr P (hTsub hP)⟩)
  have hQdeg : S'.Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hωm : (irredSuppK S'.Qstar).card ≤ L * m := by
    rw [hQirred]
    calc T.card = ∑ _P ∈ T, 1 := by simp
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP =>
            Irreducible.natDegree_pos (hS_pr P (hTsub hP)).irreducible)
      _ ≤ ∑ P ∈ S_lp, P.natDegree := Finset.sum_le_sum_of_subset hTsub
      _ ≤ L * m := hS_sum_le
  have hRgap : (m + 1) / 16 ≤ (m + 1) - 2 * S'.R.natDegree := by
    have hRp := (smallBadModK_props h (fun v hv => (hM_mon v hv).1) hsqf hsm).2.1
    change (m + 1) / 16 ≤ (m + 1) - 2 * (smallBadModK h F₁.1 j₁).natDegree; omega
  have hRterm : (qK K : ℝ) ^ (-(((m + 1) - 2 * S'.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 hRgap)
  have hbr :
      ((irredSuppK S'.Qstar).card ≤ 2 ∧ K_gap ≤ (m + 1) - S'.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (48 ≤ m + 1 ∧ (m + 1) / 6 - 1 ≤ (m + 1) - S'.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * (2 * L + D) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁ ∧
        (qK K : ℝ) ^ (-(((m + 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) := by
    rcases hTcase with ⟨hTc, hTgap⟩ | hT56
    · exact Or.inl ⟨by rw [hQirred]; exact hTc, by rw [hQdeg]; omega, hqK⟩
    · exact Or.inr ⟨by omega, by rw [hQdeg]; omega, hW16, hqmb16⟩
  exact (odd_twisted_avg_le_splitVdCRhs_anfD_K hinj hmH S' hD_len hΦ).trans
    (splitVdCRhsK_le_of_params_pow (t_max := 2 * L + D) (M_cnt := L) (A := A) (E_A := E_A)
      (m := m) (K_gap := K_gap) hL hL (by omega) S' ht'_le hE hsumB hωm hqj1 hRterm hbr)

/-- **Step 1 Even Good-Row Phase-Twisted `O(1 / m^A)` Bound** for arbitrary `ANFDegreeLeK D Φ`. -/
theorem good_row_even_twisted_anfD_avg_le_pow {L D A E_A m κ₀ j₁ K_gap hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hκ1 : 1 ≤ κ₀) (hm_box48 : 48 + 2 * κ₀ ≤ m)
    (hmH : 2 * κ₀ + 2 + shiftMaxDegK h ≤ m)
    (hK1 : 1 ≤ K_gap) (hjK : j₁ ≤ K_gap) (hKm : 2 * κ₀ + K_gap ≤ m)
    (hE : 2 * A * 2 ^ (3 * (2 * L + D) + 1) + 1 ≤ E_A)
    (hR_sum : badShiftDegMaxK h + L * hstar + L * D₀ ≤ (m - 2 * κ₀) / 6)
    (hpack_fit : (2 * L + 1) * (2 * κ₀ + j₁) ≤ m)
    (hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hW16 : ((2 : ℝ) ^ (3 * (2 * L + D) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    {F₁ : Polynomial.degreeLT K m}
    (hgood : ¬ isBadRowEvenK h m κ₀ j₁ K_gap hstar D₀ F₁.1)
    {Φ : K[X] → ZMod 2} (hΦ : ANFDegreeLeK D Φ) :
    (|evenPhaseFibreSumK h m Φ F₁.1| : ℝ) / (qK K : ℝ) ^ m ≤
      vdcPowConst (2 * L + D) L L / (m : ℝ) ^ A := by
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
    largePrimesK_sum_ge_of_one_fibre_30d hL hc_fn hM_mon hsqf hsm (by
      have h1 : hstar ≤ L * hstar := Nat.le_mul_of_pos_left hstar hL
      have h2 : D₀ ≤ L * D₀ := Nat.le_mul_of_pos_left D₀ hL; omega)
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := mBox) (K_gap := K_gap) (m := m)
      (by omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₁ ≤ mBox :=
    rest_cap_of_no_top_K hjK (by omega) hS_deg_le hS_no_top
  let S := buildSplitOfTargetK hc_fn (fun w hw => (hM_mon w hw).1) hsqf hsm (by omega)
    hTsub hTge hTlt hT1 hrest_cap
  let S' := padSplitWithOnes S D (by omega)
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ L * m :=
    (largePrimesK_sum_le_30d hc_fn hM_mon).trans (Nat.mul_le_mul_left L (Nat.sub_le m Kcod))
  have ht_le : S.Bs.length ≤ 2 * L :=
    card_greedyBinPackK_le_two_mul_M hL hTsub (by omega) hS_mon hS_sum_le hTge (by
      have hsub : m - mBox + j₁ ≤ 2 * κ₀ + j₁ := by dsimp only [mBox]; omega
      exact le_trans (Nat.mul_le_mul_left _ hsub) hpack_fit)
  have ht'_le : S'.Bs.length ≤ 2 * L + D := by
    change (S.Bs ++ List.replicate D 1).length ≤ 2 * L + D
    simp only [List.length_append, List.length_replicate]; omega
  have hD_len : D ≤ 3 * S'.Bs.length + 2 := by
    change D ≤ 3 * (S.Bs ++ List.replicate D 1).length + 2
    simp only [List.length_append, List.length_replicate]; omega
  have hsumB : (∑ r : Fin S'.Bs.length, (irredSuppK (S'.Bs[r.1])).card) ≤ L * m := by
    change (∑ r : Fin (S.Bs ++ List.replicate D 1).length,
      (irredSuppK ((S.Bs ++ List.replicate D 1)[r.1])).card) ≤ L * m
    rw [sum_irredSuppK_append_replicate_one]
    exact (sum_irredSuppK_greedyBinPackK_le hS_mon).trans hS_sum_le
  have hQirred : irredSuppK S'.Qstar = T :=
    irredSuppK_prod_monic_primes T (fun P hP => ⟨hS_mon P (hTsub hP), hS_pr P (hTsub hP)⟩)
  have hQdeg : S'.Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hωm : (irredSuppK S'.Qstar).card ≤ L * m := by
    rw [hQirred]
    calc T.card = ∑ _P ∈ T, 1 := by simp
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP =>
            Irreducible.natDegree_pos (hS_pr P (hTsub hP)).irreducible)
      _ ≤ ∑ P ∈ S_lp, P.natDegree := Finset.sum_le_sum_of_subset hTsub
      _ ≤ L * m := hS_sum_le
  have hRgap : (m - 2 * κ₀) / 16 ≤ mBox - 2 * S'.R.natDegree := by
    have hRp := (smallBadModK_props hc_fn (fun w hw => (hM_mon w hw).1) hsqf hsm).2.1
    change (m - 2 * κ₀) / 16 ≤ mBox - 2 * (smallBadModK hc_fn M.1 j₁).natDegree; omega
  have hRterm : (qK K : ℝ) ^ (-((mBox - 2 * S'.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 hRgap)
  have hqmBox16 : (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (Nat.div_le_div_right hmBox_ge))
  have hbr :
      ((irredSuppK S'.Qstar).card ≤ 2 ∧ K_gap ≤ mBox - S'.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (48 ≤ mBox ∧ mBox / 6 - 1 ≤ mBox - S'.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * (2 * L + D) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁ ∧
        (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) := by
    rcases hTcase with ⟨hTc, hTgap⟩ | hT56
    · exact Or.inl ⟨by rw [hQirred]; exact hTc, by rw [hQdeg]; omega, hqK⟩
    · exact Or.inr ⟨by omega, by rw [hQdeg]; omega, hW16, hqmBox16⟩
  rw [hF1_eq]
  exact (even_twisted_avg_le_splitVdCRhs_anfD_K hinj c hKcod1 (by omega) (by omega) S' hD_len hΦ).trans
    (splitVdCRhsK_le_of_params_pow (t_max := 2 * L + D) (M_cnt := L) (A := A) (E_A := E_A)
      (m := m) (K_gap := K_gap) hL hL (by omega) S' ht'_le hE hsumB hωm hqj1 hRterm hbr)

/-! ## §1. Degree-`D` Large-`m` Parameters & Bad-Set Density Bounds -/

private theorem one_le_log_of_three_le_30d3 {m : ℕ} (hm : 3 ≤ m) : (1 : ℝ) ≤ Real.log (m : ℝ) := by
  have hexp : Real.exp 1 ≤ (m : ℝ) := by
    have h1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have h2 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have := Real.log_le_log (Real.exp_pos 1) hexp
  rwa [Real.log_exp] at this

private theorem log_le_four_rpow_quarter_30d3 {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by
  have h1 : Real.log (x ^ (1 / 4 : ℝ)) ≤ x ^ (1 / 4 : ℝ) :=
    (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx _)).trans (by linarith)
  rw [Real.log_rpow hx] at h1; linarith

private theorem exists_pow_le_exp_linear_30d3 (a : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m → (m : ℝ) ^ a ≤ Real.exp (c * (m : ℝ)) := by
  set M₀ : ℕ := max 1 (Nat.ceil (((a + 1).factorial : ℝ) / c ^ (a + 1)))
  refine ⟨M₀, le_max_left _ _, fun m hm => ?_⟩
  have hexp : (c * (m : ℝ)) ^ (a + 1) / ((a + 1).factorial : ℝ) ≤ Real.exp (c * (m : ℝ)) :=
    Real.pow_div_factorial_le_exp (c * (m : ℝ)) (by positivity) (a + 1)
  have hm_ge : (((a + 1).factorial : ℝ) / c ^ (a + 1)) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hm)
  have hm_ge' : ((a + 1).factorial : ℝ) ≤ c ^ (a + 1) * (m : ℝ) := by
    rwa [div_le_iff₀ (pow_pos hc (a + 1)), mul_comm] at hm_ge
  have hle : (m : ℝ) ^ a ≤ (c * (m : ℝ)) ^ (a + 1) / ((a + 1).factorial : ℝ) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < ((a + 1).factorial : ℝ)), mul_pow, pow_succ]
    calc (m : ℝ) ^ a * ((a + 1).factorial : ℝ)
        ≤ (m : ℝ) ^ a * (c ^ (a + 1) * (m : ℝ)) := mul_le_mul_of_nonneg_left hm_ge' (by positivity)
      _ = c ^ (a + 1) * ((m : ℝ) ^ a * (m : ℝ)) := by ring
  exact hle.trans hexp

private theorem ceil_E_log_inv_le_30d3 {E m : ℕ} (hm : 1 ≤ m) :
    let j := Nat.ceil ((E : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ))
    (qK K : ℝ) ^ (-(j : ℤ)) ≤ (m : ℝ) ^ (-(E : ℤ)) := by
  intro j
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  refine inv_anti₀ (pow_pos hm_pos E) ?_
  have hce : (E : ℝ) * Real.log (m : ℝ) ≤ (j : ℝ) * Real.log (qK K : ℝ) := by
    have := Nat.le_ceil ((E : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ))
    rwa [div_le_iff₀ hlogq] at this
  rw [← Real.exp_log (pow_pos hm_pos E), ← Real.exp_log (pow_pos hqpos j), Real.log_pow, Real.log_pow]
  exact Real.exp_le_exp.mpr hce

/-- Large-`m` parameter package parameterized by ANF degree `D` (with `t_max_1 = 2 * L + D` and
`t_max_2 = 4 * L + D`). -/
structure Exp2LargeMParamsD (K : Type*) [Field K] [Fintype K] [CharP K 2]
    {L : ℕ} (h : Fin L → K[X]) (D m : ℕ) where
  κ₀ : ℕ
  j₁ : ℕ
  j₂ : ℕ
  hstar : ℕ
  D₀1 : ℕ
  D₀2 : ℕ
  hκ1 : 1 ≤ κ₀
  hj1_1 : 1 ≤ j₁
  hj2_1 : 1 ≤ j₂
  hm49 : 49 ≤ m
  hm_box48 : 48 + 2 * κ₀ ≤ m
  hmH : 2 * κ₀ + 2 + shiftMaxDegK h ≤ m
  h2κ_le : 2 * κ₀ ≤ m / 2
  hK1_le : 2 * (2 * κ₀ + j₁) + 2 ≤ m
  hK2_le : 2 * (2 * κ₀ + j₂) + 2 ≤ m
  hR1 : badShiftDegMaxK h + L * hstar + L * D₀1 ≤ (m - 2 * κ₀) / 6
  hR2 : 1 + (tdualBadShiftPolyK h).natDegree + L ^ 2 * κ₀ + 2 * L * hstar + 2 * L * D₀2 ≤
    (m - 2 * κ₀) / 6
  hpack1 : (2 * L + 1) * (2 * κ₀ + j₁) ≤ m
  hpack2 : (4 * L + 1) * (2 * κ₀ + j₂) ≤ m
  hqκ : (qK K : ℝ) ^ (-(κ₀ : ℤ)) ≤ 1 / (m : ℝ) ^ 4
  hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ (m : ℝ) ^ (-(vdcExpThreshold (2 * L + D) 3 : ℤ))
  hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(vdcExpThreshold (4 * L + D) 4 : ℤ))
  hqhst : (qK K : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2
  hrk1 : (qK K : ℝ) ^ (-(1 / (2 * (vdcExpThreshold (2 * L + D) 3 : ℝ))) * (D₀1 : ℝ)) *
    Real.exp ((j₁ : ℝ) * (qK K : ℝ) ^ ((1 / (2 * (vdcExpThreshold (2 * L + D) 3 : ℝ))) * (j₁ : ℝ))) ≤
    1 / (m : ℝ)
  hrk2 : (qK K : ℝ) ^ (-(1 / (2 * (vdcExpThreshold (4 * L + D) 4 : ℝ))) * (D₀2 : ℝ)) *
    Real.exp ((j₂ : ℝ) * (qK K : ℝ) ^ ((1 / (2 * (vdcExpThreshold (4 * L + D) 4 : ℝ))) * (j₂ : ℝ))) ≤
    1 / (m : ℝ)
  hW16_1 : ((2 : ℝ) ^ (3 * (2 * L + D) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁
  hW16_2 : ((2 : ℝ) ^ (3 * (4 * L + D) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂
  hqmb16_1 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤
    (m : ℝ) ^ (-(vdcExpThreshold (2 * L + D) 3 : ℤ))
  hqmb16_2 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤
    (m : ℝ) ^ (-(vdcExpThreshold (4 * L + D) 4 : ℤ))
  hκ_log : (κ₀ : ℝ) ≤ (4 / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ)
  hj1_log : (j₁ : ℝ) ≤ ((vdcExpThreshold (2 * L + D) 3 : ℝ) / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ)
  hj2_log : (j₂ : ℝ) ≤ ((vdcExpThreshold (4 * L + D) 4 : ℝ) / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ)

theorem exists_exp2_large_m_params_D {L : ℕ} (hL : 1 ≤ L) (h : Fin L → K[X]) (D : ℕ) :
    ∃ M₀ : ℕ, 100 ≤ M₀ ∧ ∀ m : ℕ, M₀ ≤ m → Nonempty (Exp2LargeMParamsD K h D m) := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  set E₁ := vdcExpThreshold (2 * L + D) 3
  set E₂ := vdcExpThreshold (4 * L + D) 4
  have hE1_pos : 1 ≤ E₁ := by unfold E₁ vdcExpThreshold; omega
  have hE2_pos : 1 ≤ E₂ := by unfold E₂ vdcExpThreshold; omega
  have hE1_le_E2 : E₁ ≤ E₂ := by
    unfold E₁ E₂ vdcExpThreshold
    have hpow : 2 ^ (3 * (2 * L + D) + 1) ≤ 2 ^ (3 * (4 * L + D) + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨Mrk1, _, hrk1_spec⟩ := exists_rankin_regime0_threshold_K K E₁ L hE1_pos hL
  obtain ⟨Mrk2, _, hrk2_spec⟩ := exists_rankin_regime0_threshold_K K E₂ (2 * L) hE2_pos (by omega)
  obtain ⟨Mexp, _, hexp_spec⟩ := exists_pow_le_exp_linear_30d3 E₂ (c := Real.log (qK K : ℝ) / 36) (by positivity)
  set Clog : ℝ := 4 * ((E₂ : ℝ) / Real.log (qK K : ℝ) + 1)
  have hClog_pos : 0 < Clog := by positivity
  set Ch : ℝ := 4 * (4 / Real.log (qK K : ℝ) + 2)
  set B_const : ℕ := max (badShiftDegMaxK h) (1 + (tdualBadShiftPolyK h).natDegree)
  set K_lin : ℝ := (48 * ((4 * L + 1 : ℕ) : ℝ) + 48 * ((L ^ 2 : ℕ) : ℝ) + 48 * ((2 * L : ℕ) : ℝ)) *
    (3 * Clog + Ch)
  set M_W : ℕ := Nat.ceil (((2 : ℝ) ^ (3 * (4 * L + D) + 2) * (L : ℝ)) ^ 16)
  set M_sq : ℕ := Nat.ceil (K_lin ^ 2)
  set M₀ : ℕ := max (200 + 4 * shiftMaxDegK h + 48 * B_const)
    (max Mrk1 (max Mrk2 (max Mexp (max M_W M_sq))))
  refine ⟨M₀, by omega, fun m hm => ?_⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hm3 : 3 ≤ m := by omega
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le_30d3 hm3
  have hlog_q4 : Real.log (m : ℝ) ≤ 4 * (m : ℝ) ^ (1 / 4 : ℝ) := log_le_four_rpow_quarter_30d3 hm_pos
  have hm14_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hm1 (by norm_num)
  set κ₀ := Nat.ceil (4 * Real.log (m : ℝ) / Real.log (qK K : ℝ))
  set j₁ := Nat.ceil ((E₁ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ))
  set j₂ := Nat.ceil ((E₂ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ))
  set hstar := 4 * (Nat.ceil (Real.log (m : ℝ) / Real.log (qK K : ℝ)) + 1)
  set D₀1 := (m - 2 * κ₀) / (12 * L)
  set D₀2 := (m - 2 * κ₀) / (12 * (2 * L))
  have hκ1 : 1 ≤ κ₀ := Nat.ceil_pos.mpr (by positivity)
  have hj1_1 : 1 ≤ j₁ := Nat.ceil_pos.mpr (by positivity)
  have hj2_1 : 1 ≤ j₂ := Nat.ceil_pos.mpr (by positivity)
  have hκ_log : (κ₀ : ℝ) ≤ (4 / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ) := by
    have h1 : (κ₀ : ℝ) ≤ 4 * Real.log (m : ℝ) / Real.log (qK K : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : 4 * Real.log (m : ℝ) / Real.log (qK K : ℝ) = (4 / Real.log (qK K : ℝ)) * Real.log (m : ℝ) := by ring
    nlinarith
  have hj1_log : (j₁ : ℝ) ≤ ((E₁ : ℝ) / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ) := by
    have h1 : (j₁ : ℝ) ≤ (E₁ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (E₁ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ) = ((E₁ : ℝ) / Real.log (qK K : ℝ)) * Real.log (m : ℝ) := by ring
    nlinarith
  have hj2_log : (j₂ : ℝ) ≤ ((E₂ : ℝ) / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ) := by
    have h1 : (j₂ : ℝ) ≤ (E₂ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : (E₂ : ℝ) * Real.log (m : ℝ) / Real.log (qK K : ℝ) = ((E₂ : ℝ) / Real.log (qK K : ℝ)) * Real.log (m : ℝ) := by ring
    nlinarith
  have hκ_le_j2 : κ₀ ≤ j₂ := Nat.ceil_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 4 ≤ E₂ by unfold E₂ vdcExpThreshold; omega)) (by positivity)) hlogq.le)
  have hj1_le_j2 : j₁ ≤ j₂ := Nat.ceil_mono (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hE1_le_E2) (by positivity)) hlogq.le)
  have hj2_m14 : (j₂ : ℝ) ≤ Clog * (m : ℝ) ^ (1 / 4 : ℝ) := by
    calc (j₂ : ℝ) ≤ ((E₂ : ℝ) / Real.log (qK K : ℝ) + 1) * Real.log (m : ℝ) := hj2_log
      _ ≤ ((E₂ : ℝ) / Real.log (qK K : ℝ) + 1) * (4 * (m : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_q4 (by positivity)
      _ = Clog * (m : ℝ) ^ (1 / 4 : ℝ) := by dsimp only [Clog]; ring
  have hst_m14 : (hstar : ℝ) ≤ Ch * (m : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (Nat.ceil (Real.log (m : ℝ) / Real.log (qK K : ℝ)) : ℝ) ≤ Real.log (m : ℝ) / Real.log (qK K : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have h2 : Real.log (m : ℝ) / Real.log (qK K : ℝ) ≤ (4 / Real.log (qK K : ℝ)) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlogq]; linarith
    dsimp only [hstar, Ch]; push_cast; nlinarith
  have hKlin_root : K_lin ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : K_lin ^ 2 ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (show M_sq ≤ m by omega))
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_sq (by dsimp only [K_lin]; positivity)).symm.trans_le (Real.sqrt_le_sqrt hsq)
  have hm34 : (m : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) ^ (1 / 4 : ℝ) ≤ (m : ℝ) := by
    rw [← Real.rpow_add hm_pos]
    exact (Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num : (1 / 2 : ℝ) + 1 / 4 ≤ 1)).trans_eq (Real.rpow_one _)
  have hbig_bound : 48 * ((((4 * L + 1) * (2 * κ₀ + j₂) : ℕ) : ℝ) +
      ((L ^ 2 * κ₀ : ℕ) : ℝ) + ((2 * L * hstar : ℕ) : ℝ)) ≤ (m : ℝ) := by
    have h2κj : ((2 * κ₀ + j₂ : ℕ) : ℝ) ≤ (3 * Clog + Ch) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have hκ_r : (κ₀ : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hκ_le_j2
      have hCh_nn : 0 ≤ Ch * (m : ℝ) ^ (1 / 4 : ℝ) := by positivity
      push_cast; linarith
    have hκ_r : (κ₀ : ℝ) ≤ (3 * Clog + Ch) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have : (κ₀ : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hκ_le_j2
      have hCh_nn : 0 ≤ Ch * (m : ℝ) ^ (1 / 4 : ℝ) := by positivity
      have hCl_nn : 0 ≤ Clog * (m : ℝ) ^ (1 / 4 : ℝ) := by positivity
      linarith
    have hst_r : (hstar : ℝ) ≤ (3 * Clog + Ch) * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have hCl_nn : 0 ≤ Clog * (m : ℝ) ^ (1 / 4 : ℝ) := by positivity
      linarith
    have hA : (((4 * L + 1) * (2 * κ₀ + j₂) : ℕ) : ℝ) ≤
        ((4 * L + 1 : ℕ) : ℝ) * ((3 * Clog + Ch) * (m : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left h2κj (Nat.cast_nonneg _)
    have hB : ((L ^ 2 * κ₀ : ℕ) : ℝ) ≤ ((L ^ 2 : ℕ) : ℝ) * ((3 * Clog + Ch) * (m : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hκ_r (Nat.cast_nonneg _)
    have hC : ((2 * L * hstar : ℕ) : ℝ) ≤ ((2 * L : ℕ) : ℝ) * ((3 * Clog + Ch) * (m : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hst_r (Nat.cast_nonneg _)
    have hsum3 : 48 * ((((4 * L + 1) * (2 * κ₀ + j₂) : ℕ) : ℝ) + ((L ^ 2 * κ₀ : ℕ) : ℝ) +
        ((2 * L * hstar : ℕ) : ℝ)) ≤ K_lin * (m : ℝ) ^ (1 / 4 : ℝ) := by
      have h3 := add_le_add (add_le_add hA hB) hC
      have h4 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 48)
      refine h4.trans_eq ?_; dsimp only [K_lin]; ring
    exact hsum3.trans ((mul_le_mul_of_nonneg_right hKlin_root (by positivity)).trans hm34)
  have hbig_nat : 48 * ((4 * L + 1) * (2 * κ₀ + j₂) + L ^ 2 * κ₀ + 2 * L * hstar) ≤ m := by
    exact_mod_cast (by push_cast at hbig_bound ⊢; exact hbig_bound :
      ((48 * ((4 * L + 1) * (2 * κ₀ + j₂) + L ^ 2 * κ₀ + 2 * L * hstar) : ℕ) : ℝ) ≤ (m : ℝ))
  have h2κj2_48 : 48 * (2 * κ₀ + j₂) ≤ m := by
    have : 2 * κ₀ + j₂ ≤ (4 * L + 1) * (2 * κ₀ + j₂) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hmb_ge : m / 2 ≤ m - 2 * κ₀ := by omega
  have hD01_le : 12 * (L * D₀1) ≤ m - 2 * κ₀ := by
    rw [← mul_assoc]; exact Nat.mul_div_le (m - 2 * κ₀) (12 * L)
  have hD02_le : 12 * (2 * L * D₀2) ≤ m - 2 * κ₀ := by
    rw [← mul_assoc]; exact Nat.mul_div_le (m - 2 * κ₀) (12 * (2 * L))
  have hqκ : (qK K : ℝ) ^ (-(κ₀ : ℤ)) ≤ 1 / (m : ℝ) ^ 4 := by
    have h1 := ceil_E_log_inv_le_30d3 (K := K) (E := 4) (m := m) (by omega)
    rwa [show ((4 : ℕ) : ℤ) = 4 from rfl, zpow_neg, zpow_ofNat, ← one_div] at h1
  have hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ (m : ℝ) ^ (-(E₁ : ℤ)) :=
    ceil_E_log_inv_le_30d3 (K := K) (E := E₁) (m := m) (by omega)
  have hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)) :=
    ceil_E_log_inv_le_30d3 (K := K) (E := E₂) (m := m) (by omega)
  have hqhst : (qK K : ℝ) ^ (-(hstar : ℝ) / 2) ≤ 1 / (m : ℝ) ^ 2 := by
    rw [neg_div, Real.rpow_neg hqpos.le, one_div]
    refine inv_anti₀ (pow_pos hm_pos 2) ?_
    have hce : Real.log (m : ℝ) ≤ (Nat.ceil (Real.log (m : ℝ) / Real.log (qK K : ℝ)) : ℝ) * Real.log (qK K : ℝ) := by
      have := Nat.le_ceil (Real.log (m : ℝ) / Real.log (qK K : ℝ)); rwa [div_le_iff₀ hlogq] at this
    rw [← Real.exp_log (pow_pos hm_pos 2), Real.log_pow, Real.rpow_def_of_pos hqpos]
    refine Real.exp_le_exp.mpr ?_; dsimp only [hstar]; push_cast; nlinarith
  have hMW_le : ((2 : ℝ) ^ (3 * (4 * L + D) + 2) * (L : ℝ)) ^ 16 ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (show (M_W : ℝ) ≤ (m : ℝ) by exact_mod_cast (show M_W ≤ m by omega))
  have hW16_2 : ((2 : ℝ) ^ (3 * (4 * L + D) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂ := by
    have h2 : (m : ℝ) ≤ (m : ℝ) ^ E₂ := le_self_pow₀ hm1 (by omega)
    have h3 : (m : ℝ) ^ E₂ ≤ (qK K : ℝ) ^ j₂ := by
      have hinv := hqj2; rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast] at hinv
      exact (inv_le_inv₀ (pow_pos hqpos j₂) (pow_pos hm_pos E₂)).mp hinv
    exact hMW_le.trans (h2.trans h3)
  have hW16_1 : ((2 : ℝ) ^ (3 * (2 * L + D) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁ := by
    have h0 : ((2 : ℝ) ^ (3 * (2 * L + D) + 2) * (L : ℝ)) ^ 16 ≤
        ((2 : ℝ) ^ (3 * (4 * L + D) + 2) * (L : ℝ)) ^ 16 :=
      pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (Nat.cast_nonneg _)) 16
    have h2 : (m : ℝ) ≤ (m : ℝ) ^ E₁ := le_self_pow₀ hm1 (by omega)
    have h3 : (m : ℝ) ^ E₁ ≤ (qK K : ℝ) ^ j₁ := by
      have hinv := hqj1; rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast] at hinv
      exact (inv_le_inv₀ (pow_pos hqpos j₁) (pow_pos hm_pos E₁)).mp hinv
    exact h0.trans (hMW_le.trans (h2.trans h3))
  have hqmb16_2 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)) := by
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    refine inv_anti₀ (pow_pos hm_pos E₂) ?_
    have he := hexp_spec m (by omega)
    have hR : (m : ℝ) / 36 ≤ (((m - 2 * κ₀) / 16 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 36)]
      exact_mod_cast (by omega : m ≤ ((m - 2 * κ₀) / 16) * 36)
    refine he.trans ?_
    rw [← Real.exp_log (pow_pos hqpos _), Real.log_pow]
    exact Real.exp_le_exp.mpr (by
      have hrew : Real.log (qK K : ℝ) / 36 * (m : ℝ) = ((m : ℝ) / 36) * Real.log (qK K : ℝ) := by ring
      rw [hrew]; exact mul_le_mul_of_nonneg_right hR hlogq.le)
  have hqmb16_1 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₁ : ℤ)) := by
    refine hqmb16_2.trans ?_
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (pow_pos hm_pos E₁) (pow_le_pow_right₀ hm1 hE1_le_E2)
  have hpack1 : (2 * L + 1) * (2 * κ₀ + j₁) ≤ m := by
    have h1 : (2 * L + 1) * (2 * κ₀ + j₁) ≤ (4 * L + 1) * (2 * κ₀ + j₂) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  have hR1 : badShiftDegMaxK h + L * hstar + L * D₀1 ≤ (m - 2 * κ₀) / 6 := by
    have hB1 : badShiftDegMaxK h ≤ B_const := le_max_left _ _
    have hLh : L * hstar ≤ 2 * L * hstar := Nat.mul_le_mul_right hstar (by omega)
    omega
  have hR2 : 1 + (tdualBadShiftPolyK h).natDegree + L ^ 2 * κ₀ + 2 * L * hstar + 2 * L * D₀2 ≤
      (m - 2 * κ₀) / 6 := by
    have hB2 : 1 + (tdualBadShiftPolyK h).natDegree ≤ B_const := le_max_right _ _
    omega
  exact ⟨{
    κ₀ := κ₀, j₁ := j₁, j₂ := j₂, hstar := hstar, D₀1 := D₀1, D₀2 := D₀2,
    hκ1 := hκ1, hj1_1 := hj1_1, hj2_1 := hj2_1,
    hm49 := by omega, hm_box48 := by omega, hmH := by omega, h2κ_le := by omega,
    hK1_le := by omega, hK2_le := by omega,
    hR1 := hR1, hR2 := hR2, hpack1 := hpack1, hpack2 := by omega,
    hqκ := hqκ, hqj1 := hqj1, hqj2 := hqj2, hqhst := hqhst,
    hrk1 := hrk1_spec m (m - 2 * κ₀) (by omega) hmb_ge,
    hrk2 := hrk2_spec m (m - 2 * κ₀) (by omega) hmb_ge,
    hW16_1 := hW16_1, hW16_2 := hW16_2,
    hqmb16_1 := hqmb16_1, hqmb16_2 := hqmb16_2,
    hκ_log := hκ_log, hj1_log := hj1_log, hj2_log := hj2_log }⟩

private noncomputable def badDensityConstKD (K : Type*) [Field K] [Fintype K] [CharP K 2]
    (L D : ℕ) : ℝ :=
  let Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
  let Cband : ℝ := 2 * (4 / Real.log (qK K : ℝ) + 1) +
    ((vdcExpThreshold (4 * L + D) 4 : ℝ) / Real.log (qK K : ℝ) + 1) + 4
  1 + (L : ℝ) * (Csqf + 1 + 10 * Cband)

private theorem badDensityConstKD_pos (L D : ℕ) : 0 < badDensityConstKD K L D := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  unfold badDensityConstKD; dsimp only; positivity

private theorem exp2_bad_densities_D_le {L D m : ℕ} {h : Fin L → K[X]} (hL : 1 ≤ L)
    (P : Exp2LargeMParamsD K h D m) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    letI : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    let Cδ := badDensityConstKD K L D
    ((((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun F₁ => isBadRowEvenK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card : ℝ) /
        (qK K : ℝ) ^ m ≤ Cδ * Real.log (m : ℝ) / (m : ℝ)) ∧
    ((((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₀ => isBadColEvenK h m P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card : ℝ) /
        (qK K : ℝ) ^ m ≤ Cδ * Real.log (m : ℝ) / (m : ℝ)) ∧
    ((((Finset.univ : Finset (MonicDegK K m)).filter
        (fun F₁ => isBadRowOddK h m P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)).card : ℝ) /
        (qK K : ℝ) ^ m ≤ Cδ * Real.log (m : ℝ) / (m : ℝ)) ∧
    ((((Finset.univ : Finset (Polynomial.degreeLT K (m + 1))).filter
        (fun F₀ => isBadColOddK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)).card : ℝ) /
        (qK K : ℝ) ^ (m + 1) ≤ Cδ * Real.log (m : ℝ) / (m : ℝ)) := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  intro Cδ
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqgt1 : (1 : ℝ) < (qK K : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) (two_le_qK (K := K)))
  have hlogq : (0 : ℝ) < Real.log (qK K : ℝ) := Real.log_pos hqgt1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by have := P.hm49; omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by have := P.hm49; omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le_30d3 (by have := P.hm49; omega)
  have h1m_le : 1 / (m : ℝ) ≤ Real.log (m : ℝ) / (m : ℝ) :=
    div_le_div_of_nonneg_right hlog1 hm_pos.le
  have h1m2_le : 1 / (m : ℝ) ^ 2 ≤ Real.log (m : ℝ) / (m : ℝ) := by
    refine le_trans ?_ h1m_le
    exact one_div_le_one_div_of_le hm_pos (by nlinarith)
  have h1m4_le : 1 / (m : ℝ) ^ 4 ≤ Real.log (m : ℝ) / (m : ℝ) := by
    refine le_trans ?_ h1m_le
    exact one_div_le_one_div_of_le hm_pos (le_self_pow₀ hm1R (by norm_num : 4 ≠ 0))
  have hE1_le_E2 : (vdcExpThreshold (2 * L + D) 3 : ℝ) ≤ (vdcExpThreshold (4 * L + D) 4 : ℝ) := by
    exact_mod_cast (show vdcExpThreshold (2 * L + D) 3 ≤ vdcExpThreshold (4 * L + D) 4 by
      unfold vdcExpThreshold
      have hpow : 2 ^ (3 * (2 * L + D) + 1) ≤ 2 ^ (3 * (4 * L + D) + 1) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
  set Csqf : ℝ := (1 - (qK K : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ^ 2
  set Cband : ℝ := 2 * (4 / Real.log (qK K : ℝ) + 1) +
    ((vdcExpThreshold (4 * L + D) 4 : ℝ) / Real.log (qK K : ℝ) + 1) + 4
  have hCband_pos : 0 < Cband := by dsimp only [Cband]; positivity
  have h2κj1_le : (2 * P.κ₀ + P.j₁ + 4 : ℝ) ≤ Cband * Real.log (m : ℝ) := by
    have h1 := P.hκ_log; have h2 := P.hj1_log
    have h3 : ((vdcExpThreshold (2 * L + D) 3 : ℝ) / Real.log (qK K : ℝ) + 1) ≤
        ((vdcExpThreshold (4 * L + D) 4 : ℝ) / Real.log (qK K : ℝ) + 1) := by
      exact add_le_add (div_le_div_of_nonneg_right hE1_le_E2 hlogq.le) le_rfl
    dsimp only [Cband]; nlinarith
  have h2κj2_le : (2 * P.κ₀ + P.j₂ + 4 : ℝ) ≤ Cband * Real.log (m : ℝ) := by
    have h1 := P.hκ_log; have h2 := P.hj2_log
    dsimp only [Cband]; nlinarith
  have hα1_pos : (0 : ℝ) < 1 / (2 * (vdcExpThreshold (2 * L + D) 3 : ℝ)) := by
    have : 1 ≤ vdcExpThreshold (2 * L + D) 3 := by unfold vdcExpThreshold; omega
    positivity
  have hα2_pos : (0 : ℝ) < 1 / (2 * (vdcExpThreshold (4 * L + D) 4 : ℝ)) := by
    have : 1 ≤ vdcExpThreshold (4 * L + D) 4 := by unfold vdcExpThreshold; omega
    positivity
  have hE1 := P.hK1_le; have hE2 := P.hK2_le; have hm49 := P.hm49; have hmH := P.hmH
  have hκ1 := P.hκ1; have hj1 := P.hj1_1; have hj2 := P.hj2_1
  have hband_div : ∀ (num den : ℕ), (num : ℝ) ≤ Cband * Real.log (m : ℝ) → m ≤ 5 * den → 1 ≤ den →
      (num : ℝ) / (den : ℝ) ≤ 5 * Cband * Real.log (m : ℝ) / (m : ℝ) := fun num den hnum hden hden1 => by
    have hden_pos : (0 : ℝ) < (den : ℝ) := by exact_mod_cast (by omega : 0 < den)
    rw [div_le_div_iff₀ hden_pos hm_pos]
    have hdenR : (m : ℝ) ≤ 5 * (den : ℝ) := by exact_mod_cast hden
    calc (num : ℝ) * (m : ℝ) ≤ (Cband * Real.log (m : ℝ)) * (5 * (den : ℝ)) :=
          mul_le_mul hnum hdenR hm_pos.le (by positivity)
      _ = 5 * Cband * Real.log (m : ℝ) * (den : ℝ) := by ring
  have hsqf_term : Csqf * (qK K : ℝ) ^ (-(P.hstar : ℝ) / 2) ≤ Csqf * Real.log (m : ℝ) / (m : ℝ) := by
    calc Csqf * (qK K : ℝ) ^ (-(P.hstar : ℝ) / 2)
        ≤ Csqf * (1 / (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left P.hqhst (sq_nonneg _)
      _ ≤ Csqf * (Real.log (m : ℝ) / (m : ℝ)) := mul_le_mul_of_nonneg_left h1m2_le (sq_nonneg _)
      _ = Csqf * Real.log (m : ℝ) / (m : ℝ) := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hd := density_isBadRowEvenK (K := K) (h := h) (m := m) (κ₀ := P.κ₀) (j₁ := P.j₁)
      (K_gap := P.j₁) (hstar := P.hstar) (D₀ := P.D₀1) (by omega) (by omega) hE1 hα1_pos
    have htop := hband_div (2 * P.κ₀ + P.j₁ + 1) (m - (2 * P.κ₀ + P.j₁))
      (by push_cast; linarith) (by omega) (by omega)
    have hmid := hband_div ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₁)) / 2)
      ((m - (2 * P.κ₀ + P.j₁)) / 2)
      (by have : ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₁)) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₁ + 4 := by omega
          have hR : (((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₁)) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₁ + 4 : ℝ) := by
            exact_mod_cast this
          linarith) (by omega) (by omega)
    have hκt : (qK K : ℝ) ^ (-(P.κ₀ : ℤ)) ≤ Real.log (m : ℝ) / (m : ℝ) := P.hqκ.trans h1m4_le
    have hrkt := P.hrk1.trans h1m_le
    refine hd.trans ?_
    calc _ ≤ Real.log (m : ℝ) / (m : ℝ) + (L : ℝ) * (Csqf * Real.log (m : ℝ) / (m : ℝ) +
            Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ) +
            5 * Cband * Real.log (m : ℝ) / (m : ℝ)) := by
          refine add_le_add hκt (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
          linarith [hsqf_term, hrkt, htop, hmid]
      _ = Cδ * Real.log (m : ℝ) / (m : ℝ) := by dsimp only [Cδ, badDensityConstKD, Csqf, Cband]; ring
  · have hd := density_isBadColEvenK (K := K) (h := h) (m := m) (j₂ := P.j₂) (K_gap := P.j₂)
      (hstar := P.hstar) (D₀ := P.D₀2) (by omega) (by omega) hα2_pos
    have htop := hband_div (P.j₂ + 2) (m - 1 - P.j₂)
      (by push_cast; linarith [show (0 : ℝ) ≤ (P.κ₀ : ℝ) by positivity]) (by omega) (by omega)
    have hmid := hband_div (m / 2 + 1 - (m - 1 - P.j₂) / 2) ((m - 1 - P.j₂) / 2)
      (by have : (m / 2 + 1 - (m - 1 - P.j₂) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₂ + 4 := by omega
          have hR : ((m / 2 + 1 - (m - 1 - P.j₂) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₂ + 4 : ℝ) := by
            exact_mod_cast this
          linarith) (by omega) (by omega)
    have hrkt := P.hrk2.trans h1m_le
    refine hd.trans ?_
    calc _ ≤ (L : ℝ) * (Csqf * Real.log (m : ℝ) / (m : ℝ) +
            Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ) +
            5 * Cband * Real.log (m : ℝ) / (m : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          linarith [hsqf_term, hrkt, htop, hmid]
      _ = ((L : ℝ) * (Csqf + 1 + 10 * Cband)) * Real.log (m : ℝ) / (m : ℝ) := by ring
      _ ≤ Cδ * Real.log (m : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by dsimp only [Cδ, badDensityConstKD, Csqf, Cband]; linarith) (by positivity)) hm_pos.le
  · have hd := density_isBadRowOddK (K := K) (h := h) (m := m) (j₁ := P.j₁) (K_gap := P.j₁)
      (hstar := P.hstar) (D₀ := P.D₀1) (by omega) (by omega) hα1_pos
    have htop := hband_div P.j₁ (m + 1 - P.j₁)
      (by linarith [show (0 : ℝ) ≤ (P.κ₀ : ℝ) by positivity]) (by omega) (by omega)
    have hmid := hband_div ((m + 2) / 2 + 1 - ((m + 1) - P.j₁) / 2) (((m + 1) - P.j₁) / 2)
      (by have : ((m + 2) / 2 + 1 - ((m + 1) - P.j₁) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₁ + 4 := by omega
          have hR : (((m + 2) / 2 + 1 - ((m + 1) - P.j₁) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₁ + 4 : ℝ) := by
            exact_mod_cast this
          linarith) (by omega) (by omega)
    have hrkt := P.hrk1.trans h1m_le
    refine hd.trans ?_
    calc _ ≤ (L : ℝ) * (Csqf * Real.log (m : ℝ) / (m : ℝ) +
            Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ) +
            5 * Cband * Real.log (m : ℝ) / (m : ℝ)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          linarith [hsqf_term, hrkt, htop, hmid]
      _ = ((L : ℝ) * (Csqf + 1 + 10 * Cband)) * Real.log (m : ℝ) / (m : ℝ) := by ring
      _ ≤ Cδ * Real.log (m : ℝ) / (m : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by dsimp only [Cδ, badDensityConstKD, Csqf, Cband]; linarith) (by positivity)) hm_pos.le
  · have hd := density_isBadColOddK (K := K) (h := h) (m := m) (κ₀ := P.κ₀) (j₂ := P.j₂)
      (K_gap := P.j₂) (hstar := P.hstar) (D₀ := P.D₀2) (by omega) (by omega) hE2 hα2_pos
    have htop := hband_div (2 * P.κ₀ + P.j₂ + 2) (m - (2 * P.κ₀ + P.j₂))
      (by push_cast; linarith) (by omega) (by omega)
    have hmid := hband_div ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₂)) / 2)
      ((m - (2 * P.κ₀ + P.j₂)) / 2)
      (by have : ((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₂)) / 2 : ℕ) ≤ 2 * P.κ₀ + P.j₂ + 4 := by omega
          have hR : (((m + 1) / 2 + 1 - (m - (2 * P.κ₀ + P.j₂)) / 2 : ℕ) : ℝ) ≤ (2 * P.κ₀ + P.j₂ + 4 : ℝ) := by
            exact_mod_cast this
          linarith) (by omega) (by omega)
    have hκt : (qK K : ℝ) ^ (-(P.κ₀ : ℤ)) ≤ Real.log (m : ℝ) / (m : ℝ) := P.hqκ.trans h1m4_le
    have hrkt := P.hrk2.trans h1m_le
    refine hd.trans ?_
    calc _ ≤ Real.log (m : ℝ) / (m : ℝ) + (L : ℝ) * (Csqf * Real.log (m : ℝ) / (m : ℝ) +
            Real.log (m : ℝ) / (m : ℝ) + 5 * Cband * Real.log (m : ℝ) / (m : ℝ) +
            5 * Cband * Real.log (m : ℝ) / (m : ℝ)) := by
          refine add_le_add hκt (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
          linarith [hsqf_term, hrkt, htop, hmid]
      _ = Cδ * Real.log (m : ℝ) / (m : ℝ) := by dsimp only [Cδ, badDensityConstKD, Csqf, Cband]; ring

/-! ## §2. Quadrant Assembly for Arbitrary-Degree ANF (`1 ≤ D`) -/

theorem thm_exp2_anfD_even_large_m_Fq {L D : ℕ} (hD : 1 ≤ D) (hL : 1 ≤ L)
    (h : Fin L → K[X]) (hh : Function.Injective h) :
    ∃ M₀ : ℕ, 100 ≤ M₀ ∧ ∃ C > 0, ∀ m : ℕ, M₀ ≤ m → ∀ Φ : K[X] → ZMod 2, ANFDegreeLeK D Φ →
      evenFullSpacePhaseFibreL1K h m Φ ≤ C * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
  obtain ⟨M₀, hM0, hP_ex⟩ := exists_exp2_large_m_params_D (K := K) hL h D
  set C₁ : ℝ := vdcPowConst (2 * L + D) L L
  set Cδ : ℝ := badDensityConstKD K L D
  set CL2 : ℝ := 2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L + D) L (2 * L)
  set C : ℝ := C₁ + Cδ ^ 2 + Real.sqrt (Cδ * CL2)
  have hCδ_pos : 0 < Cδ := badDensityConstKD_pos L D
  have hC1_nn : 0 ≤ C₁ := by unfold C₁ vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hCL2_nn : 0 ≤ CL2 := by unfold CL2 vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hC_pos : 0 < C := by
    dsimp only [C]; have := Real.sqrt_nonneg (Cδ * CL2); nlinarith
  refine ⟨M₀, hM0, C, hC_pos, fun m hm Φ hΦ => ?_⟩
  obtain ⟨P⟩ := hP_ex m hm
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le_30d3 (by omega)
  set S₁ : Finset (Polynomial.degreeLT K m) := Finset.univ
  set S₀ : Finset (MonicDegK K m) := Finset.univ
  set E₁ := S₁.filter (fun F₁ => isBadRowEvenK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)
  set E₀ := S₀.filter (fun F₀ => isBadColEvenK h m P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)
  let M : Polynomial.degreeLT K m → MonicDegK K m → ℤ :=
    fun F₁ F₀ => (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
      signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))
  have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by
    dsimp only [S₁]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
  have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ m := by
    dsimp only [S₀]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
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
      have hg : ¬ isBadRowEvenK h m P.κ₀ P.j₁ P.j₁ P.hstar P.D₀1 F₁.1 := fun hb =>
        (Finset.mem_sdiff.mp hF₁).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      have heq : |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| = (|evenPhaseFibreSumK h m Φ F₁.1| : ℝ) := by
        unfold evenPhaseFibreSumK M; rw [Int.cast_sum]
      rw [heq]
      exact good_row_even_twisted_anfD_avg_le_pow (A := 3) (E_A := vdcExpThreshold (2 * L + D) 3)
        hh hL P.hκ1 P.hm_box48 P.hmH P.hj1_1 le_rfl (by have := P.hK1_le; omega)
        (by unfold vdcExpThreshold; omega)
        P.hR1 P.hpack1 P.hqj1 P.hqj1 P.hW16_1 P.hqmb16_1 hg hΦ
    have hcard : ((S₁ \ E₁).card : ℝ) ≤ (qK K : ℝ) ^ m := by
      have h1 := Finset.card_le_card (Finset.sdiff_subset (s := S₁) (t := E₁))
      rw [← hS₁card]; exact_mod_cast h1
    have hstep1 : (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))|) / ((S₁.card : ℝ) * (S₀.card : ℝ)) ≤
        C₁ / (m : ℝ) ^ 3 := by
      rw [hS₁card, hS₀card]
      calc _ = (∑ F₁ ∈ S₁ \ E₁, |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| / (qK K : ℝ) ^ m) / (qK K : ℝ) ^ m := by
            rw [← Finset.sum_div, div_div, mul_comm]
        _ ≤ (∑ _F₁ ∈ S₁ \ E₁, C₁ / (m : ℝ) ^ 3) / (qK K : ℝ) ^ m :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hpt) (by positivity)
        _ = (((S₁ \ E₁).card : ℝ) / (qK K : ℝ) ^ m) * (C₁ / (m : ℝ) ^ 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (C₁ / (m : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hcard) (by positivity)
        _ = C₁ / (m : ℝ) ^ 3 := one_mul _
    refine hstep1.trans ?_
    rw [div_le_div_iff₀ (pow_pos hm_pos 3) (pow_pos hm_pos 2)]
    have hm_le : (m : ℝ) ^ 2 ≤ (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3 := by
      have h1 := mul_le_mul (one_le_pow₀ (n := 2) hlog1)
        (pow_le_pow_right₀ hm1R (by norm_num : 2 ≤ 3)) (sq_nonneg _) (by positivity)
      simpa only [one_mul] using h1
    calc C₁ * (m : ℝ) ^ 2 ≤ C₁ * ((Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hm_le hC1_nn
      _ = C₁ * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3 := by ring
  obtain ⟨hδ1, hδ0, _, _⟩ := exp2_bad_densities_D_le hL P
  rw [← hS₁card] at hδ1; rw [← hS₀card] at hδ0
  have hB_L2 : (∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      CL2 / (m : ℝ) ^ 4 := by
    have hmb_le : (m - 2 * P.κ₀) / 16 ≤ (m - 1) / 16 := Nat.div_le_div_right (by have := P.hκ1; omega)
    have hqmb16' : (qK K : ℝ) ^ (-(((m - 1) / 16 : ℕ) : ℤ)) ≤
        (m : ℝ) ^ (-(vdcExpThreshold (4 * L + D) 4 : ℤ)) := by
      refine le_trans ?_ P.hqmb16_2
      rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 hmb_le)
    exact gram_l2_twisted_even_anfD_le_pow (E₂ := vdcExpThreshold (4 * L + D) 4) hD hh hL P.hm49
      (by have := P.hmH; omega) P.hj2_1 le_rfl (by have := P.hK2_le; have := P.hκ1; omega)
      (by unfold vdcExpThreshold; omega)
      (P.hR2.trans (Nat.div_le_div_right (by have := P.hκ1; omega)))
      ((Nat.mul_le_mul_left (4 * L + 1) (by have := P.hκ1; omega)).trans P.hpack2)
      P.hqj2 P.hqj2 P.hqκ P.hW16_2 hqmb16' hΦ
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
    calc _ ≤ Real.sqrt ((Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt hinner
      _ = Real.sqrt (Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by ring
  rw [hlhs_eq]
  calc _ ≤ C₁ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by linarith
    _ = C * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by dsimp only [C]; ring

theorem thm_exp2_anfD_odd_large_m_Fq {L D : ℕ} (hD : 1 ≤ D) (hL : 1 ≤ L)
    (h : Fin L → K[X]) (hh : Function.Injective h) :
    ∃ M₀ : ℕ, 100 ≤ M₀ ∧ ∃ C > 0, ∀ m : ℕ, M₀ ≤ m → ∀ Φ : K[X] → ZMod 2, ANFDegreeLeK D Φ →
      oddFullSpacePhaseFibreL1K h m Φ ≤ C * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by
  obtain ⟨M₀, hM0, hP_ex⟩ := exists_exp2_large_m_params_D (K := K) hL h D
  set C₁ : ℝ := vdcPowConst (2 * L + D) L L
  set Cδ : ℝ := badDensityConstKD K L D
  set CL2 : ℝ := ((qK K - 1 : ℕ) : ℝ) ^ 2 * (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L + D) L (2 * L))
  set C : ℝ := C₁ + Cδ ^ 2 + Real.sqrt (Cδ * CL2)
  have hCδ_pos : 0 < Cδ := badDensityConstKD_pos L D
  have hC1_nn : 0 ≤ C₁ := by unfold C₁ vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hCL2_nn : 0 ≤ CL2 := by unfold CL2 vdcPowConst vdcTailConst vdcWalshConst; positivity
  have hC_pos : 0 < C := by
    dsimp only [C]; have := Real.sqrt_nonneg (Cδ * CL2); nlinarith
  refine ⟨M₀, hM0, C, hC_pos, fun m hm Φ hΦ => ?_⟩
  obtain ⟨P⟩ := hP_ex m hm
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1R : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
  have hlog1 : (1 : ℝ) ≤ Real.log (m : ℝ) := one_le_log_of_three_le_30d3 (by omega)
  set S₁ : Finset (MonicDegK K m) := Finset.univ
  set S₀ : Finset (Polynomial.degreeLT K (m + 1)) := Finset.univ
  set E₁ := S₁.filter (fun F₁ => isBadRowOddK h m P.j₁ P.j₁ P.hstar P.D₀1 F₁.1)
  set E₀ := S₀.filter (fun F₀ => isBadColOddK h m P.κ₀ P.j₂ P.j₂ P.hstar P.D₀2 F₀.1)
  let M : MonicDegK K m → Polynomial.degreeLT K (m + 1) → ℤ :=
    fun F₁ F₀ => (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
      signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))
  have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by
    dsimp only [S₁]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
  have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ (m + 1) := by
    dsimp only [S₀]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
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
        have hg : ¬ isBadRowOddK h m P.j₁ P.j₁ P.hstar P.D₀1 F₁.1 := fun hb =>
          (Finset.mem_sdiff.mp hF₁).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        have heq : |(∑ F₀ ∈ S₀, (M F₁ F₀ : ℝ))| = (|oddPhaseFibreSumK h m Φ F₁.1| : ℝ) := by
          unfold oddPhaseFibreSumK M; rw [Int.cast_sum]
        rw [heq]
        have hqmb16' : (qK K : ℝ) ^ (-(((m + 1) / 16 : ℕ) : ℤ)) ≤
            (m : ℝ) ^ (-(vdcExpThreshold (2 * L + D) 3 : ℤ)) := by
          refine le_trans ?_ P.hqmb16_1
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (Nat.div_le_div_right (by omega)))
        exact good_row_odd_twisted_anfD_avg_le_pow (A := 3) (E_A := vdcExpThreshold (2 * L + D) 3)
          hh hL (by have := P.hm49; omega) (by have := P.hmH; omega) P.hj1_1 le_rfl
          (by have := P.hK1_le; omega) (by unfold vdcExpThreshold; omega)
          ((Nat.add_le_add_right (Nat.add_le_add_right (badShiftPolyK_natDegree_le_max h) _) _).trans
            (P.hR1.trans (Nat.div_le_div_right (by omega))))
          ((Nat.mul_le_mul_left (2 * L + 1) (Nat.le_add_left P.j₁ (2 * P.κ₀))).trans P.hpack1)
          P.hqj1 P.hqj1 P.hW16_1 hqmb16' hg hΦ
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
        _ = (((S₁ \ E₁).card : ℝ) / (qK K : ℝ) ^ m) * (C₁ / (m : ℝ) ^ 3) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (C₁ / (m : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hcard) (by positivity)
        _ = C₁ / (m : ℝ) ^ 3 := one_mul _
    refine hstep1.trans ?_
    rw [div_le_div_iff₀ (pow_pos hm_pos 3) (pow_pos hm_pos 2)]
    have hm_le : (m : ℝ) ^ 2 ≤ (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3 := by
      have h1 := mul_le_mul (one_le_pow₀ (n := 2) hlog1)
        (pow_le_pow_right₀ hm1R (by norm_num : 2 ≤ 3)) (sq_nonneg _) (by positivity)
      simpa only [one_mul] using h1
    calc C₁ * (m : ℝ) ^ 2 ≤ C₁ * ((Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_left hm_le hC1_nn
      _ = C₁ * (Real.log (m : ℝ)) ^ 2 * (m : ℝ) ^ 3 := by ring
  obtain ⟨_, _, hδ1, hδ0⟩ := exp2_bad_densities_D_le hL P
  rw [← hS₁card] at hδ1; rw [← hS₀card] at hδ0
  have hB_L2 : (∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      CL2 / (m : ℝ) ^ 4 :=
    gram_l2_twisted_odd_anfD_le_pow (E₂ := vdcExpThreshold (4 * L + D) 4) hD hh hL P.hκ1 P.hm_box48
      (by have := P.hmH; omega) P.hj2_1 le_rfl (by have := P.hK2_le; omega)
      (by unfold vdcExpThreshold; omega)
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
    calc _ ≤ Real.sqrt ((Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt hinner
      _ = Real.sqrt (Cδ * CL2) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      _ = Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by ring
  rw [hlhs_eq]
  calc _ ≤ C₁ * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Cδ ^ 2 * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 +
          Real.sqrt (Cδ * CL2) * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by linarith
    _ = C * (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ 2 := by dsimp only [C]; ring

/-- **Arbitrary-Degree ANF Fibrewise `L¹` Exponent-2 Disjointness**:
For every finite char-2 field `K`, `L ≥ 1`, injective `h : Fin L → K[X]`, and `D ≥ 1`, there exists
`C > 0` such that for all `n ≥ 2` and all `Φ : K[X] → ZMod 2` with `ANFDegreeLeK D Φ`:
`fullSpacePhaseFibreL1K K h n Φ ≤ C * (Real.log n)^2 / n^2`. -/
theorem thm_exp2_anfD_fibreL1_Fq {L D : ℕ} (hD : 1 ≤ D) (hL : 1 ≤ L)
    (h : Fin L → K[X]) (hh : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ Φ : K[X] → ZMod 2, ANFDegreeLeK D Φ →
      fullSpacePhaseFibreL1K K h n Φ ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  obtain ⟨Me, hMe, Ce, hCe_pos, hCe⟩ := thm_exp2_anfD_even_large_m_Fq (K := K) hD hL h hh
  obtain ⟨Mo, hMo, Co, hCo_pos, hCo⟩ := thm_exp2_anfD_odd_large_m_Fq (K := K) hD hL h hh
  set M₀ := max Me Mo
  set N₀ := 2 * M₀ + 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C_fin : ℝ := (N₀ : ℝ) ^ 2 / (Real.log 2) ^ 2
  set C : ℝ := 9 * (Ce + Co) + C_fin + 1
  have hC_pos : 0 < C := by dsimp only [C, C_fin]; positivity
  refine ⟨C, hC_pos, fun n hn Φ hΦ => ?_⟩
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
      unfold fullSpacePhaseFibreL1K; split_ifs
      · exact (hCe m hm_ge_Me Φ hΦ).trans (by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      · exact (hCo m hm_ge_Mo Φ hΦ).trans (by
          rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    calc fullSpacePhaseFibreL1K K h n Φ
        ≤ (Ce + Co) * (9 * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2) :=
          hstep.trans (mul_le_mul_of_nonneg_left hratio (by positivity))
      _ = 9 * (Ce + Co) * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by ring
      _ ≤ C * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
            (by dsimp only [C, C_fin]; linarith [show (0 : ℝ) ≤ (N₀ : ℝ) ^ 2 / (Real.log 2) ^ 2 by positivity])
            (sq_nonneg _)) (sq_nonneg _)

/-- **Arbitrary-Degree ANF Sarnak Disjointness at Exponent 2**:
For every finite char-2 field `K`, `L ≥ 1`, injective `h : Fin L → K[X]`, and `D ≥ 1`, there exists
`C > 0` such that for all `n ≥ 2` and all `Φ : K[X] → ZMod 2` with `ANFDegreeLeK D Φ`:
`|fullSpacePhaseCorrK K h n Φ| ≤ C * 2^D * (Real.log n)^2 / n^2`. -/
theorem thm_exp2_anfD_sarnak_Fq {L D : ℕ} (hD : 1 ≤ D) (hL : 1 ≤ L)
    (h : Fin L → K[X]) (hh : Function.Injective h) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ Φ : K[X] → ZMod 2, ANFDegreeLeK D Φ →
      |fullSpacePhaseCorrK K h n Φ| ≤ C * (2 : ℝ) ^ D * (Real.log (n : ℝ)) ^ 2 / (n : ℝ) ^ 2 := by
  obtain ⟨C, hCpos, hC⟩ := thm_exp2_anfD_fibreL1_Fq (K := K) hD hL h hh
  refine ⟨C, hCpos, fun n hn Φ hΦ => ?_⟩
  have h1 := (abs_fullSpacePhaseCorrK_le_fullSpacePhaseFibreL1K h n Φ).trans (hC n hn Φ hΦ)
  have h2D : (1 : ℝ) ≤ (2 : ℝ) ^ D := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hC_le : C ≤ C * (2 : ℝ) ^ D := le_mul_of_one_le_right hCpos.le h2D
  exact h1.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (sq_nonneg _)) (sq_nonneg _))

end GeneralChar2Field

end GoldbachF2tExp2GowersAux.Part30d
