import Conjectures.Goldbach.F2tExp2ApBdhChowla.Part30b2Step1EvenUnifFq

-- Ported from Char2Chowla.Part30bUniformMovingShiftFq (§4).

namespace GoldbachF2tExp2BdhAux.Part30b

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
open scoped Classical

section GeneralChar2Field

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Phase-twisted even-degree Gram inner `F₁`-sum over `Polynomial.degreeLT K m`. -/
noncomputable def gramInnerTwistedEvenK {L : ℕ} (h : Fin L → K[X]) (m : ℕ)
    (Φ : K[X] → ZMod 2) (F₀ F₀' : K[X]) : ℤ :=
  letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  ∑ F₁ : Polynomial.degreeLT K m,
    (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
    (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
    signZ2 (Φ (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2) + Φ (F₀' ^ 2 + Polynomial.X * F₁.1 ^ 2))

/-- Phase-twisted odd-degree Gram inner `F₁`-sum over `MonicDegK K m`. -/
noncomputable def gramInnerTwistedOddK {L : ℕ} (h : Fin L → K[X]) (m : ℕ)
    (Φ : K[X] → ZMod 2) (F₀ F₀' : K[X]) : ℤ :=
  letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  ∑ F₁ : MonicDegK K m,
    (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
    (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
    signZ2 (Φ (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2) + Φ (F₀' ^ 2 + Polynomial.X * F₁.1 ^ 2))

/-! ## §4. Step 2 Shift-Uniform T-Dual CRT Split & Gram `L²` `O(1 / m^4)` Bounds -/

/-- Shift-uniform T-dual admissible split for a pair `(F₀, F₀')`:
- handles per-conductor leading coefficients `c = (condPolyK F₀ F₀' side u).leadingCoeff` via `monicizePolyK`,
- replaces global `tdualBadShiftPolyK h ∣ R` by the local condition `P ∣ tdualBadShiftPolyK h → P ∣ R`,
  so `R` carries **zero** `tdualBadShiftPolyK` factor! -/
structure UnifTDualSplitK {L : ℕ} (h : Fin L → K[X]) (F₀ F₀' : K[X]) (m_box j₀ : ℕ) where
  R : K[X]
  Bs : List K[X]
  Qstar : K[X]
  hRm : R.Monic
  hXR : Polynomial.X ∣ R
  hRdeg : 2 * R.natDegree + 2 ≤ m_box
  hbadR : ∀ side : Bool, ∀ u ∈ uShiftsK h,
    ∀ P ∈ irredSuppK (sqfreePartK (monicizePolyK (condPolyK F₀ F₀' side u))),
      P ∣ tdualBadShiftPolyK h → P ∣ R
  hcrossR : crossGcdPolyK h F₀ F₀' ∣ R
  hsqfR : ∀ side : Bool, ∀ u ∈ uShiftsK h,
    sqfullPartK (monicizePolyK (condPolyK F₀ F₀' side u)) ∣ R
  hBs_mon : ∀ B ∈ Bs, B.Monic
  hBs_pw : Bs.Pairwise IsCoprime
  hBsR : ∀ B ∈ Bs, IsCoprime B R
  hBsQ : ∀ B ∈ Bs, IsCoprime B Qstar
  hBs_deg : ∀ B ∈ Bs, B.natDegree + j₀ ≤ m_box
  hQmon : Qstar.Monic
  hQsqf : Squarefree Qstar
  hQR : IsCoprime Qstar R
  hQdeg_ge : (m_box + 1) / 2 ≤ Qstar.natDegree
  hQdeg_lt : Qstar.natDegree < m_box
  hQdeg1 : 1 ≤ Qstar.natDegree
  hQ_large : ∀ P ∈ irredSuppK Qstar, j₀ < P.natDegree
  hB_large : ∀ B ∈ Bs, ∀ P ∈ irredSuppK B, j₀ < P.natDegree
  hcover : ∀ side : Bool, ∀ u ∈ uShiftsK h,
    ∀ P ∈ irredSuppK (sqfreePartK (monicizePolyK (condPolyK F₀ F₀' side u))),
      P ∣ R ∨ P ∣ Bs.prod ∨ P ∣ Qstar
  hsub : ∀ P ∈ irredSuppK (Bs.prod * Qstar),
    ∃ side : Bool, ∃ u ∈ uShiftsK h,
      P ∈ irredSuppK (sqfreePartK (monicizePolyK (condPolyK F₀ F₀' side u)))

/-- Abstract numeric VdC RHS for `UnifTDualSplitK`. -/
noncomputable def unifTDualVdCRhsK {L : ℕ} {h : Fin L → K[X]} {F₀ F₀' : K[X]} {m_box j₀ : ℕ}
    (S : UnifTDualSplitK h F₀ F₀' m_box j₀) : ℝ :=
  let t := S.Bs.length
  let k := 3 * t + 1
  let ω := (irredSuppK S.Qstar).card
  let E_ind := (2 : ℝ) ^ (k - 3) * (L : ℝ) *
    ∑ r : Fin t, ∑ P ∈ irredSuppK (S.Bs[r.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))
  let diagT := (qK K : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ))
  let divT := (ω : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ))
  let maxB := (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
    (fun r => (qK K : ℝ) ^ (-(m_box - (S.Bs[r.1]).natDegree : ℤ)))
  let stabT := (ω : ℝ) * (2 : ℝ) ^ k * (L : ℝ) *
    ((qK K : ℝ) ^ (-(j₀ : ℤ)) + (qK K : ℝ) ^ (-(m_box - 2 * S.R.natDegree : ℤ)) + maxB)
  let walshT := ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ ω * (qK K : ℝ) ^ (-(m_box - S.Qstar.natDegree : ℤ))
  (E_ind + Real.sqrt (diagT + divT + stabT + walshT)) ^ (1 / ((2 ^ k : ℕ) : ℝ))

theorem unifTDualVdCRhsK_nonneg {L : ℕ} {h : Fin L → K[X]} {F₀ F₀' : K[X]} {m_box j₀ : ℕ}
    (S : UnifTDualSplitK h F₀ F₀' m_box j₀) : 0 ≤ unifTDualVdCRhsK S := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  unfold unifTDualVdCRhsK
  refine Real.rpow_nonneg (add_nonneg ?_ (Real.sqrt_nonneg _)) _
  exact mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
    (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => zpow_nonneg hqpos.le _)))

/-- Numeric arbitrary-power bound on `unifTDualVdCRhsK`. -/
theorem unifTDualVdCRhsK_le_of_params_pow {L t_max M_cnt A E_A m mBox j₀ K_gap : ℕ}
    (hL : 1 ≤ L) (hM : 1 ≤ M_cnt) (hm1 : 1 ≤ m)
    {h : Fin L → K[X]} {F₀ F₀' : K[X]}
    (S : UnifTDualSplitK h F₀ F₀' mBox j₀)
    (ht : S.Bs.length ≤ t_max)
    (hE : 2 * A * 2 ^ (3 * t_max + 1) + 1 ≤ E_A)
    (hsumB : (∑ r : Fin S.Bs.length, (irredSuppK (S.Bs[r.1])).card) ≤ M_cnt * m)
    (hωm : (irredSuppK S.Qstar).card ≤ M_cnt * m)
    (hj0 : (qK K : ℝ) ^ (-(j₀ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hRterm : (qK K : ℝ) ^ (-((mBox - 2 * S.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hbranch :
      ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ mBox - S.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (48 ≤ mBox ∧ mBox / 6 - 1 ≤ mBox - S.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * t_max + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₀ ∧
        (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))) :
    unifTDualVdCRhsK S ≤ vdcPowConst t_max L M_cnt / (m : ℝ) ^ A := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  set t := S.Bs.length; set k := 3 * t + 1; set r := mBox - S.Qstar.natDegree
  have hE_ind : (2 : ℝ) ^ (k - 3) * (L : ℝ) *
      (∑ i : Fin t, ∑ P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) ≤
      (2 : ℝ) ^ (3 * t_max + 1) * (L : ℝ) * (M_cnt : ℝ) * (m : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) := by
    have hsum_le : (∑ i : Fin t, ∑ P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) ≤
        ((M_cnt * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) := by
      calc _ ≤ ∑ i : Fin t, ∑ _P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(j₀ : ℤ)) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun P hP => by
              have hPgt := S.hB_large _ (List.getElem_mem i.2) P hP
              rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
              exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (le_of_lt hPgt))))
        _ = ((∑ i : Fin t, (irredSuppK (S.Bs[i.1])).card : ℕ) : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
            simp_rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Nat.cast_sum]
        _ ≤ ((M_cnt * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E_A : ℤ)) :=
            mul_le_mul (by exact_mod_cast hsumB) hj0 (by positivity) (by positivity)
    have h2k_sub : (2 : ℝ) ^ (k - 3) ≤ (2 : ℝ) ^ (3 * t_max + 1) :=
      pow_le_pow_right₀ (by norm_num) (by dsimp only [k, t]; omega)
    calc _ ≤ (2 : ℝ) ^ (3 * t_max + 1) * (L : ℝ) * (((M_cnt * m : ℕ) : ℝ) * (m : ℝ) ^ (-(E_A : ℤ))) :=
          mul_le_mul (mul_le_mul_of_nonneg_right h2k_sub (Nat.cast_nonneg _)) hsum_le
            (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => by positivity))) (by positivity)
      _ = _ := by push_cast; ring
  have hmaxB_nn : (0 : ℝ) ≤ (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
      (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ))) := by
    have aux : ∀ s : Finset (Fin t), (0 : ℝ) ≤ s.fold max (0 : ℝ)
        (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ))) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.fold_insert ha]; exact ih.trans (le_max_right _ _)
    exact aux Finset.univ
  have hmaxB_le : (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
      (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ))) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    have aux : ∀ s : Finset (Fin t), s.fold max (0 : ℝ)
        (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ))) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.fold_insert ha]; refine max_le ?_ ih
        have hBd := S.hBs_deg _ (List.getElem_mem a.2)
        have hsub : (-(↑mBox - ↑(S.Bs[a.1]).natDegree : ℤ)) =
            -((mBox - (S.Bs[a.1]).natDegree : ℕ) : ℤ) := by omega
        rw [hsub]
        have h1 : (qK K : ℝ) ^ (-((mBox - (S.Bs[a.1]).natDegree : ℕ) : ℤ)) ≤ (qK K : ℝ) ^ (-(j₀ : ℤ)) := by
          rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (by omega))
        exact h1.trans hj0
    exact aux Finset.univ
  have hQsub : (-(↑mBox - ↑S.Qstar.natDegree : ℤ)) = -(r : ℤ) := by have := S.hQdeg_lt; dsimp only [r]; omega
  have hsplit := vdc_rhs_split_le_pow (K := K) (t_max := t_max) (L_eff := L) (M_cnt := M_cnt)
    (A := A) (E_A := E_A) (m := m) (mBox := mBox) (j₀ := j₀) (t := t)
    (ω := (irredSuppK S.Qstar).card) (r := r) (Rdeg := S.R.natDegree)
    hL hM hm1 ht hE hωm (by have := S.hRdeg; omega)
    (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => zpow_nonneg hqpos.le _))))
    hmaxB_nn hE_ind hmaxB_le hj0 hRterm
  have hEq : unifTDualVdCRhsK S =
      ((2 : ℝ) ^ (k - 3) * (L : ℝ) *
        (∑ i : Fin t, ∑ P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) +
      Real.sqrt ((qK K : ℝ) ^ (-(r : ℤ)) +
        ((irredSuppK S.Qstar).card : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) +
        ((irredSuppK S.Qstar).card : ℝ) * (2 : ℝ) ^ k * (L : ℝ) *
          ((qK K : ℝ) ^ (-(j₀ : ℤ)) + (qK K : ℝ) ^ (-(mBox - 2 * S.R.natDegree : ℤ)) +
            (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
              (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ)))) +
        ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ (irredSuppK S.Qstar).card * (qK K : ℝ) ^ (-(r : ℤ)))) ^
      (1 / ((2 ^ k : ℕ) : ℝ)) := by unfold unifTDualVdCRhsK; dsimp only [t, k]; simp only [hQsub]
  have hE' : A * 2 ^ (3 * t_max + 2) ≤ E_A := by
    have : A * 2 ^ (3 * t_max + 2) = 2 * A * 2 ^ (3 * t_max + 1) := by rw [pow_succ]; ring
    omega
  have hbr : ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ r ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      ((irredSuppK S.Qstar).card * j₀ ≤ mBox ∧ 48 ≤ mBox ∧ mBox / 6 - 1 ≤ r ∧
        ((2 : ℝ) ^ (3 * t_max + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₀ ∧
        (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) := by
    rcases hbranch with h1 | ⟨h48, hr6, hW16, hq16⟩
    · exact Or.inl h1
    · exact Or.inr ⟨(card_irredSuppK_mul_le_natDegree S.hQmon S.hQ_large).trans (le_of_lt S.hQdeg_lt),
        h48, hr6, hW16, hq16⟩
  have hw := vdc_walsh_root_le_const_div_pow (K := K) (t_max := t_max) (L_eff := L)
    (A := A) (E_A := E_A) (m := m) (mBox := mBox) (j₀ := j₀) (K_gap := K_gap)
    (t := t) (ω := (irredSuppK S.Qstar).card) (r := r) hL hm1 ht hE' hbr
  rw [hEq]
  calc _ ≤ vdcTailConst t_max L M_cnt / (m : ℝ) ^ A + vdcWalshConst t_max L / (m : ℝ) ^ A :=
        hsplit.trans (add_le_add le_rfl hw)
    _ = vdcPowConst t_max L M_cnt / (m : ℝ) ^ A := by unfold vdcPowConst; ring

private noncomputable def unifTDualMultiFibreRK {L : ℕ} (h : Fin L → K[X])
    (F₀ F₀' F₁_base R : K[X]) (x : K[X] × K[X]) : ℤ :=
  ∏ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
    let G := condPolyK F₀ F₀' su.1 su.2
    let c := G.leadingCoeff
    let γ := sqrtK c⁻¹
    let isTdiv := decide (Polynomial.X ∣ G)
    let M := tdualModK c G
    let c_aff := tdualCaffK c F₁_base isTdiv
    (∏ v ∈ vShiftsAtK h su.2,
      chiSingleHcanK M (tdualShiftK c isTdiv v) (tdualAffineK γ isTdiv c_aff x)) *
    (∏ P ∈ (irredSuppK (sqfreePartK M)).filter (fun P => P ∣ R),
      chiMultiPK_tdual γ isTdiv c_aff M (tdualUShiftsK c isTdiv h su.2) P x)

private theorem abs_unifTDualMultiFibreRK_le_one {L : ℕ} (h : Fin L → K[X])
    (F₀ F₀' F₁_base R : K[X]) (x : K[X] × K[X]) :
    |unifTDualMultiFibreRK h F₀ F₀' F₁_base R x| ≤ 1 := by
  unfold unifTDualMultiFibreRK; dsimp only
  refine abs_finset_prod_le_one_int_30b _ _ (fun _ _ => ?_)
  rw [abs_mul]
  exact (mul_le_mul
    (abs_finset_prod_le_one_int_30b _ _ (fun _ _ => abs_chiSingleHcanK_le_one _ _ _))
    (abs_finset_prod_le_one_int_30b _ _ (fun _ _ => abs_chiMultiPK_tdual_le_one _ _ _ _ _ _ _))
    (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

private theorem unifTDualMultiFibreRK_inv {L : ℕ} {h : Fin L → K[X]} {F₀ F₀' F₁_base R : K[X]}
    (hG0 : ∀ side : Bool, ∀ u ∈ uShiftsK h, condPolyK F₀ F₀' side u ≠ 0)
    (hsqfR : ∀ side : Bool, ∀ u ∈ uShiftsK h, sqfullPartK (monicizePolyK (condPolyK F₀ F₀' side u)) ∣ R)
    (x : K[X] × K[X]) (t₁ t₂ : K[X]) :
    unifTDualMultiFibreRK h F₀ F₀' F₁_base R (x.1 + R * t₁, x.2 + R * t₂) =
      unifTDualMultiFibreRK h F₀ F₀' F₁_base R x := by
  unfold unifTDualMultiFibreRK; dsimp only
  refine Finset.prod_congr rfl (fun su hsu => ?_)
  have hu : su.2 ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
  have hne := hG0 su.1 su.2 hu
  have hc : (condPolyK F₀ F₀' su.1 su.2).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hsqf : sqfullPartK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2)) ∣ R :=
    dvd_trans (sqfullPartK_tdualModK_dvd hc hne) (hsqfR su.1 su.2 hu)
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl (fun v _ => ?_)) (Finset.prod_congr rfl (fun P hP => ?_))
  · rw [tdualAffineK_add_smul]
    exact chiSingleHcanK_periodic hsqf _ (_, _) (dvd_mul_right R _) (dvd_mul_right R _)
  · have hPR : P ∣ R := (Finset.mem_filter.mp hP).2
    have hPmon : P.Monic := monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
    unfold chiMultiPK_tdual
    exact comp_tdualAffineK_inv_of_periodic_of_dvd hPmon hPR _ _ _ _
      (fun y => chiMultiPK_modByMonic _ _ hPmon y) x t₁ t₂

private theorem muK_tdual_pullback_eq_30b {c : K} (hc : c ≠ 0) (G F₁_base v : K[X]) (x : K[X] × K[X])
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
      rw [show (F₁_base + Polynomial.X * frobNormMapK x) + v = (F₁_base + v) + Polynomial.X * frobNormMapK x by ring,
        dvd_X_add_X_mul_iff]
      exact hnoX hXG
    have hpb := frobNormMapK_tdualAffineK_add_shift c F₁_base v true x
    simp only [hisT]
    rw [muK_tdual_star_dvd_K hXG hcinv, ite_eq_right hnoX']
    have hM_eq : tdualModK c G = Polynomial.C c⁻¹ * (G /ₘ Polynomial.X) := by unfold tdualModK; exact ite_eq_left hXG
    have harg : (Polynomial.C c⁻¹ * (F₁_base + Polynomial.X * frobNormMapK x) + Polynomial.C c⁻¹ * v) ^ 2 +
        Polynomial.X * (Polynomial.C c⁻¹ * (G /ₘ Polynomial.X)) ^ 2 =
        (frobNormMapK (tdualAffineK (sqrtK c⁻¹) true (tdualCaffK c F₁_base true) x) + tdualShiftK c true v) ^ 2 +
          Polynomial.X * (tdualModK c G) ^ 2 := by rw [hpb, ite_eq_left rfl, hM_eq]; ring
    rw [harg]
  · have hisF : decide (Polynomial.X ∣ G) = false := decide_eq_false hXG
    have hpb := frobNormMapK_tdualAffineK_add_shift c F₁_base v false x
    simp only [hisF]
    rw [muK_tdual_sharp_K hXG hcinv]
    have hM_eq : tdualModK c G = Polynomial.C c⁻¹ * G := by unfold tdualModK; exact ite_eq_right hXG
    have harg : (Polynomial.C c⁻¹ * Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) +
          Polynomial.C c⁻¹ * Polynomial.X * v) ^ 2 + Polynomial.X * (Polynomial.C c⁻¹ * G) ^ 2 =
        (frobNormMapK (tdualAffineK (sqrtK c⁻¹) false (tdualCaffK c F₁_base false) x) + tdualShiftK c false v) ^ 2 +
          Polynomial.X * (tdualModK c G) ^ 2 := by rw [hpb, ite_eq_right Bool.false_ne_true, hM_eq]; ring
    rw [harg]

private theorem tdual_subBox_twisted_sum_eq_zero_of_not_noXDiv_30b {L : ℕ} {h : Fin L → K[X]}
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
  have hsplit_j : h j = u ^ 2 + Polynomial.X * v ^ 2 := by rw [← hju, ← hjv]; exact frobenius_split_exists_K (h j)
  have hmu_zero_of : ∀ (G₀ F₁ : K[X]), Polynomial.X ∣ G₀ + u → Polynomial.X ∣ F₁ + v →
      muK (G₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h j) = 0 := fun G₀ F₁ hG hF => by
    have hrew : G₀ ^ 2 + Polynomial.X * F₁ ^ 2 + h j = (G₀ + u) ^ 2 + Polynomial.X * (F₁ + v) ^ 2 := by
      rw [hsplit_j, CharTwo.add_sq, CharTwo.add_sq]; ring
    rw [hrew, muK_tdual_star_dvd_K hG one_ne_zero, ite_eq_left hF]
  refine Finset.sum_eq_zero (fun x _ => ?_)
  have hX_f1v : Polynomial.X ∣ (F₁_base + Polynomial.X * frobNormMapK x) + v := by
    rw [show (F₁_base + Polynomial.X * frobNormMapK x) + v = (F₁_base + v) + Polynomial.X * frobNormMapK x by ring,
      dvd_X_add_X_mul_iff]; exact hXv
  cases side
  · simp only [Bool.false_eq_true, ↓reduceIte] at hXG
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (hmu_zero_of F₀ _ hXG hX_f1v), zero_mul, zero_mul]
  · simp only [↓reduceIte] at hXG
    have hz : (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (hmu_zero_of F₀' _ hXG hX_f1v)
    rw [hz, mul_zero, zero_mul]

/-- **Per-conductor, shift-uniform T-dual phase-twisted sub-box VdC average bound**:
handles arbitrary distinct nonzero leading coefficients `c_{side,u} = (condPolyK F₀ F₀' side u).leadingCoeff`
directly via `Part30a.subBoxTwistedSumK_tdual_avg_le`, with zero `tdualBadShiftPolyK` in `R`! -/
theorem tdual_unif_subBox_twisted_avg_le_vdc {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    {F₀ F₀' F₁_base : K[X]}
    (hG0 : ∀ side : Bool, ∀ u ∈ uShiftsK h, condPolyK F₀ F₀' side u ≠ 0)
    {m_box j₀ : ℕ}
    (S : UnifTDualSplitK h F₀ F₀' m_box j₀)
    (εof : Bool → K[X] → K[X] → ℤ) (hε_abs : ∀ side u v, |εof side u v| = 1)
    (hsingle : NoXDivAtBaseK h F₀ F₀' F₁_base →
      ∀ x ∈ subBoxK ((m_box + 1) / 2) (m_box / 2) 0,
        ∀ side : Bool, ∀ u ∈ uShiftsK h, ∀ v ∈ vShiftsAtK h u,
          let G := condPolyK F₀ F₀' side u
          let c := G.leadingCoeff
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
      unifTDualVdCRhsK S * (qK K : ℝ) ^ m_box := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  set α := (m_box + 1) / 2; set β := m_box / 2
  have hαβ : α + β = m_box := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  by_cases hnoX : NoXDivAtBaseK h F₀ F₀' F₁_base
  · have hBpm : S.Bs.prod.Monic := list_prod_monic_30b S.hBs_mon
    have hcop_all : IsCoprime (S.Bs.prod * S.Qstar) S.R := (list_prod_isCoprime_30b S.hBsR).mul_left S.hQR
    have hPneX_all : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar), P ≠ Polynomial.X := fun P hP =>
      ne_X_of_mem_irredSuppK_of_X_dvd_coprime S.hXR hcop_all.symm (hBpm.mul S.hQmon) hP
    have hPnr_all : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar), ¬ (P ∣ S.R) := fun P hP hPR =>
      (prime_of_mem_irredSuppK hP).not_isUnit
        (hcop_all.isUnit_of_dvd' ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mp hP).2.2 hPR)
    have hPnb_all : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar), ¬ (P ∣ tdualBadShiftPolyK h) := fun P hP hdb => by
      obtain ⟨side, u, hu, hPmem⟩ := S.hsub P hP
      exact hPnr_all P hP (S.hbadR side u hu P hPmem hdb)
    have hsub_su : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar),
        ∃ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
          P ∈ irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2))) := by
      intro P hP
      have hPX := hPneX_all P hP
      obtain ⟨side, u, hu, hPmem⟩ := S.hsub P hP
      have hc : (condPolyK F₀ F₀' side u).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hG0 side u hu)
      refine ⟨(side, u), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu⟩, ?_⟩
      exact (mem_irredSuppK_sqfreePartK_tdualModK_iff_of_ne_X hc (hG0 side u hu) hPX).mpr hPmem
    let suOf : K[X] → Bool × K[X] := fun P =>
      if hex : ∃ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
          P ∈ irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2)))
      then Classical.choose hex else (false, 0)
    let cOf : K[X] → K := fun P => (condPolyK F₀ F₀' (suOf P).1 (suOf P).2).leadingCoeff
    let compγ : K[X] → K := fun P => sqrtK (cOf P)⁻¹
    let compIsTdiv : K[X] → Bool := fun P => decide (Polynomial.X ∣ condPolyK F₀ F₀' (suOf P).1 (suOf P).2)
    let compCaff : K[X] → K[X] × K[X] := fun P => tdualCaffK (cOf P) F₁_base (compIsTdiv P)
    let compM : K[X] → K[X] := fun P => tdualModK (cOf P) (condPolyK F₀ F₀' (suOf P).1 (suOf P).2)
    let compU : K[X] → Finset K[X] := fun P => tdualUShiftsK (cOf P) (compIsTdiv P) h (suOf P).2
    have hPdvd_cond : ∀ (side : Bool) (u : K[X]), u ∈ uShiftsK h → ∀ P,
        P ∈ irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' side u).leadingCoeff (condPolyK F₀ F₀' side u))) →
        P ∣ condPolyK F₀ F₀' side u := by
      intro side u hu P hP
      have hne := hG0 side u hu
      have hc : (condPolyK F₀ F₀' side u).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
      have hMm := tdualModK_monic hc rfl
      have hP1 : P ∣ tdualModK (condPolyK F₀ F₀' side u).leadingCoeff (condPolyK F₀ F₀' side u) :=
        ((mem_irredSuppK_iff hMm.ne_zero).mp (mem_irredSuppK_sqfreePartK.mp hP).1).2.2
      have hP2 : P ∣ Polynomial.C (condPolyK F₀ F₀' side u).leadingCoeff⁻¹ * condPolyK F₀ F₀' side u := by
        rw [C_inv_mul_eq_tdualModK]; exact dvd_mul_of_dvd_right hP1 _
      exact (isCoprime_C_of_ne_zero (inv_ne_zero hc)).symm.dvd_of_dvd_mul_left hP2
    have hcond_uniq : ∀ (P : K[X]) (s₁ s₂ : Bool) (u₁ u₂ : K[X]),
        u₁ ∈ uShiftsK h → u₂ ∈ uShiftsK h → ¬ (P ∣ S.R) →
        P ∈ irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' s₁ u₁).leadingCoeff (condPolyK F₀ F₀' s₁ u₁))) →
        P ∈ irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' s₂ u₂).leadingCoeff (condPolyK F₀ F₀' s₂ u₂))) →
        s₁ = s₂ ∧ u₁ = u₂ := by
      intro P s₁ s₂ u₁ u₂ hu₁ hu₂ hPnr h1 h2
      have hd1 := hPdvd_cond s₁ u₁ hu₁ P h1
      have hd2 := hPdvd_cond s₂ u₂ hu₂ P h2
      have hPX : P ≠ Polynomial.X := fun hX => hPnr (hX ▸ S.hXR)
      have hc1 : (condPolyK F₀ F₀' s₁ u₁).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hG0 s₁ u₁ hu₁)
      have hP1m : P ∈ irredSuppK (sqfreePartK (monicizePolyK (condPolyK F₀ F₀' s₁ u₁))) :=
        (mem_irredSuppK_sqfreePartK_tdualModK_iff_of_ne_X hc1 (hG0 s₁ u₁ hu₁) hPX).mp h1
      by_cases hs : s₁ = s₂
      · subst hs; refine ⟨rfl, ?_⟩
        by_contra hne
        have hsum : u₁ + u₂ = condPolyK F₀ F₀' s₁ u₁ + condPolyK F₀ F₀' s₁ u₂ := by
          unfold condPolyK
          calc u₁ + u₂ = ((if s₁ then F₀' else F₀) + (if s₁ then F₀' else F₀)) + (u₁ + u₂) := by
                rw [add_self_polyK, zero_add]
            _ = _ := by ring
        have hPb : P ∣ tdualBadShiftPolyK h :=
          dvd_trans (hsum ▸ dvd_add hd1 hd2) (dvd_tdualBadShiftPolyK_of_ne_uShift hu₁ hu₂ hne)
        exact hPnr (S.hbadR s₁ u₁ hu₁ P hP1m hPb)
      · exfalso
        cases s₁ <;> cases s₂
        · exact hs rfl
        · exact hPnr (dvd_trans (dvd_crossGcdPolyK hu₁ hu₂ (Or.inl (hG0 false u₁ hu₁)) hd1 hd2) S.hcrossR)
        · exact hPnr (dvd_trans (dvd_crossGcdPolyK hu₂ hu₁ (Or.inl (hG0 false u₂ hu₂)) hd2 hd1) S.hcrossR)
        · exact hs rfl
    have hdisj : ∀ su₁ ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
        ∀ su₂ ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h, su₁ ≠ su₂ →
        Disjoint ((irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' su₁.1 su₁.2).leadingCoeff
            (condPolyK F₀ F₀' su₁.1 su₁.2)))).filter (fun P => ¬ (P ∣ S.R)))
          ((irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' su₂.1 su₂.2).leadingCoeff
            (condPolyK F₀ F₀' su₂.1 su₂.2)))).filter (fun P => ¬ (P ∣ S.R))) := by
      intro su₁ hsu₁ su₂ hsu₂ hne; rw [Finset.disjoint_left]; intro P h1 h2
      have ⟨hs, hu⟩ := hcond_uniq P su₁.1 su₂.1 su₁.2 su₂.2
        (Finset.mem_product.mp hsu₁).2 (Finset.mem_product.mp hsu₂).2
        (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
      exact hne (Prod.ext hs hu)
    have hunion : ((Finset.univ : Finset Bool) ×ˢ uShiftsK h).biUnion (fun su =>
        (irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff
          (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => ¬ (P ∣ S.R))) =
        irredSuppK (S.Bs.prod * S.Qstar) := by
      ext P; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨⟨side, u⟩, hsu, hPmem, hPnr⟩
        have hu : u ∈ uShiftsK h := (Finset.mem_product.mp hsu).2
        have hPX : P ≠ Polynomial.X := fun h => hPnr (h ▸ S.hXR)
        have hc : (condPolyK F₀ F₀' side u).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hG0 side u hu)
        have hPcg := (mem_irredSuppK_sqfreePartK_tdualModK_iff_of_ne_X hc (hG0 side u hu) hPX).mp hPmem
        have hdvd : P ∣ S.Bs.prod * S.Qstar := by
          rcases S.hcover side u hu P hPcg with hR' | hB' | hQ'
          · exact absurd hR' hPnr
          · exact dvd_mul_of_dvd_left hB' _
          · exact dvd_mul_of_dvd_right hQ' _
        exact (mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
          ⟨monic_of_mem_irredSuppK hPmem, irreducible_of_mem_irredSuppK hPmem, hdvd⟩
      · intro hP; obtain ⟨su, hsu, hPmem⟩ := hsub_su P hP; exact ⟨su, hsu, hPmem, hPnr_all P hP⟩
    have hsu_eq : ∀ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
        ∀ P ∈ (irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff
          (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => ¬ (P ∣ S.R)), suOf P = su := by
      intro su hsu P hP; have hm := Finset.mem_filter.mp hP
      have hex : ∃ w ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
          P ∈ irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' w.1 w.2).leadingCoeff
            (condPolyK F₀ F₀' w.1 w.2))) := ⟨su, hsu, hm.1⟩
      have hspec := Classical.choose_spec hex
      rw [show suOf P = Classical.choose hex by dsimp only [suOf]; rw [dite_eq_left hex]]
      have ⟨hs, hu⟩ := hcond_uniq P (Classical.choose hex).1 su.1 (Classical.choose hex).2 su.2
        (Finset.mem_product.mp hspec.1).2 (Finset.mem_product.mp hsu).2 hm.2 hspec.2 hm.1
      exact Prod.ext hs hu
    have hloc : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar),
        compγ P ≠ 0 ∧ P ∣ compM P ∧ ¬ (P ^ 2 ∣ compM P) ∧ (compU P).Nonempty ∧ (compU P).card ≤ L ∧
        (∀ w₁ ∈ compU P, ∀ w₂ ∈ compU P, w₁ ≠ w₂ → ¬ (P ∣ w₁ + w₂)) := by
      intro P hP
      have hex := hsub_su P hP
      have hspec : suOf P ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h ∧
          P ∈ irredSuppK (sqfreePartK (compM P)) := by
        dsimp only [suOf, compM, cOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
      have hu := (Finset.mem_product.mp hspec.1).2
      have hne := hG0 (suOf P).1 (suOf P).2 hu
      have hc : cOf P ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
      have hcinv : (cOf P)⁻¹ ≠ 0 := inv_ne_zero hc
      have hMm := tdualModK_monic hc rfl
      have hPpr := prime_of_mem_irredSuppK hP; have hPmon := monic_of_mem_irredSuppK hP
      have hPX := hPneX_all P hP
      have hmem := mem_irredSuppK_sqfreePartK.mp hspec.2
      refine ⟨fun h0 => hcinv ((sqrtK_eq_zero_iff _).mp h0),
        (dvd_iff_multK_pos hPmon hPpr hMm.ne_zero).mpr (multK_pos_of_mem_irredSuppK hmem.1),
        fun hsq => by
          have hm1 : multK (compM P) P = 1 := hmem.2
          have hm2 : 2 ≤ multK (compM P) P := (pow_dvd_iff_multK_le hPmon hPpr hMm.ne_zero 2).mp hsq
          omega,
        Finset.Nonempty.image (Finset.card_pos.mp (vShiftsAtK_card_pos hu)) _,
        Finset.card_image_le.trans (vShiftsAtK_card_le h _),
        fun w₁ hw₁ w₂ hw₂ hne' hd => ?_⟩
      obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hw₁
      obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hw₂
      have hvne : v₁ ≠ v₂ := fun heq => hne' (by rw [heq])
      have hd_v : P ∣ v₁ + v₂ := by
        cases htd : compIsTdiv P
        · simp only [htd, tdualShiftK, Bool.false_eq_true, ↓reduceIte] at hd
          rw [show Polynomial.C (cOf P)⁻¹ * Polynomial.X * v₁ + Polynomial.C (cOf P)⁻¹ * Polynomial.X * v₂ =
              (Polynomial.C (cOf P)⁻¹ * Polynomial.X) * (v₁ + v₂) by ring] at hd
          have hcopCX : IsCoprime (Polynomial.C (cOf P)⁻¹ * Polynomial.X) P :=
            (isCoprime_C_of_ne_zero hcinv).mul_left (isCoprime_X_of_monic_irred_ne_X hPmon hPpr.irreducible hPX)
          exact hcopCX.symm.dvd_of_dvd_mul_left hd
        · simp only [htd, tdualShiftK, ↓reduceIte] at hd
          rw [← mul_add] at hd
          exact (isCoprime_C_of_ne_zero hcinv).symm.dvd_of_dvd_mul_left hd
      exact hPnb_all P hP (dvd_trans hd_v (dvd_tdualBadShiftPolyK_of_ne_vShift hu hv₁ hv₂ hvne))
    let ε : ℤ := ∏ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
      ∏ v ∈ vShiftsAtK h su.2, (- εof su.1 su.2 v)
    have hε1 : |ε| = 1 := by
      unfold ε; rw [Finset.abs_prod]
      exact Finset.prod_eq_one (fun su _ => by rw [Finset.abs_prod]; exact Finset.prod_eq_one (fun v _ => by rw [abs_neg, hε_abs]))
    have hpt : ∀ x ∈ subBoxK α β 0,
        (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
        signZ2 (Ψ x) =
        ε * (unifTDualMultiFibreRK h F₀ F₀' F₁_base S.R x *
          (∏ r : Fin S.Bs.length, chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x) *
          chiProdK_tdual compγ compIsTdiv compCaff compM compU S.Qstar x * signZ2 (Ψ x)) := by
      intro x hx
      have hcore :
          (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
          (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) =
          ε * (unifTDualMultiFibreRK h F₀ F₀' F₁_base S.R x *
            (∏ r : Fin S.Bs.length, chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x) *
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
                chiSingleHcanK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2))
                  (tdualShiftK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) v)
                  (tdualAffineK (sqrtK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                    (tdualCaffK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))) x)) *
             (∏ P ∈ (irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => P ∣ S.R),
                chiMultiPK_tdual (sqrtK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                  (tdualCaffK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)))
                  (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2))
                  (tdualUShiftsK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) h su.2) P x)) *
            (∏ P ∈ (irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => ¬ (P ∣ S.R)),
                chiMultiPK_tdual (sqrtK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                  (tdualCaffK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)))
                  (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2))
                  (tdualUShiftsK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) h su.2) P x) := by
          intro su hsu; have hu := (Finset.mem_product.mp hsu).2
          have hc : (condPolyK F₀ F₀' su.1 su.2).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hG0 su.1 su.2 hu)
          have hinj_sh : ∀ isTdiv, Function.Injective (tdualShiftK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff isTdiv) := fun isTdiv a b hab => by
            cases isTdiv
            · simp only [tdualShiftK, Bool.false_eq_true, ↓reduceIte] at hab
              exact mul_left_cancel₀ (mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero hc)) Polynomial.X_ne_zero) hab
            · simp only [tdualShiftK, ↓reduceIte] at hab
              exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (inv_ne_zero hc)) hab
          have hv_eq : ∀ v ∈ vShiftsAtK h su.2,
              muK ((condPolyK F₀ F₀' su.1 su.2) ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x + v) ^ 2) =
              (- εof su.1 su.2 v) *
                chiSingleHcanK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2))
                  (tdualShiftK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) v)
                  (tdualAffineK (sqrtK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                    (tdualCaffK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))) x) *
                ∏ P ∈ irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2))),
                  chiMultiPK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2))
                    {tdualShiftK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) v} P
                    (tdualAffineK (sqrtK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                      (tdualCaffK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))) x) := fun v hv => by
            rw [muK_tdual_pullback_eq_30b hc (condPolyK F₀ F₀' su.1 su.2) F₁_base v x
              (fun hXG => hnoX su.1 su.2 hu hXG v hv),
              hsingle hnoX x hx su.1 su.2 hu v hv]; simp only [neg_mul]
          have hmerge : ∀ P ∈ irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2))),
              (∏ v ∈ vShiftsAtK h su.2,
                chiMultiPK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2))
                  {tdualShiftK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) v} P
                  (tdualAffineK (sqrtK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                    (tdualCaffK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))) x)) =
              chiMultiPK_tdual (sqrtK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                (tdualCaffK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)))
                (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2))
                (tdualUShiftsK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) h su.2) P x := fun P _ => by
            unfold chiMultiPK_tdual tdualUShiftsK
            rw [← prod_chiMultiPK_singleton _ (Finset.Nonempty.image (Finset.card_pos.mp (vShiftsAtK_card_pos hu)) _),
              Finset.prod_image (fun a _ b _ hab => hinj_sh _ hab)]
          rw [Finset.prod_congr rfl hv_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
            Finset.prod_comm, Finset.prod_congr rfl hmerge,
            ← Finset.prod_filter_mul_prod_filter_not
                (irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2)))) (fun P => P ∣ S.R)]
          simp only [mul_assoc]
        have hnonR_eq :
            (∏ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
              ∏ P ∈ (irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => ¬ (P ∣ S.R)),
                chiMultiPK_tdual (sqrtK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                  (tdualCaffK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)))
                  (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2))
                  (tdualUShiftsK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) h su.2) P x) =
            (∏ r : Fin S.Bs.length, chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x) *
            chiProdK_tdual compγ compIsTdiv compCaff compM compU S.Qstar x := by
          have h1 : (∏ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
              ∏ P ∈ (irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => ¬ (P ∣ S.R)),
                chiMultiPK_tdual (sqrtK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                  (tdualCaffK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)))
                  (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2))
                  (tdualUShiftsK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) h su.2) P x) =
              chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs.prod * S.Qstar) x := by
            unfold chiProdK_tdual; rw [← hunion, Finset.prod_biUnion hdisj]
            exact Finset.prod_congr rfl (fun su hsu => Finset.prod_congr rfl (fun P hP => by
              dsimp only [compγ, compIsTdiv, compCaff, compM, compU, cOf]; rw [hsu_eq su hsu P hP]))
          rw [h1, chiProdK_tdual_mul_30b _ _ _ _ _ hBpm.ne_zero S.hQmon.ne_zero
            (list_prod_isCoprime_30b S.hBsQ), chiProdK_tdual_list_prod_30b _ _ _ _ _ x S.hBs_mon S.hBs_pw]
          have hlist : (S.Bs.map (fun B => chiProdK_tdual compγ compIsTdiv compCaff compM compU B x)).prod =
              ∏ r : Fin S.Bs.length, chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x := by
            rw [← List.prod_ofFn]; congr 1
            exact List.ext_getElem (by simp) (fun i _ _ => by simp)
          rw [hlist]
        rw [Finset.prod_congr rfl hfib_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib, hnonR_eq]
        have hε_def : (∏ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h, ∏ v ∈ vShiftsAtK h su.2, -εof su.1 su.2 v) = ε := rfl
        have hR_def : (∏ su ∈ (Finset.univ : Finset Bool) ×ˢ uShiftsK h,
            ((∏ v ∈ vShiftsAtK h su.2,
                chiSingleHcanK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2))
                  (tdualShiftK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) v)
                  (tdualAffineK (sqrtK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                    (tdualCaffK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))) x)) *
             (∏ P ∈ (irredSuppK (sqfreePartK (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2)))).filter (fun P => P ∣ S.R),
                chiMultiPK_tdual (sqrtK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff⁻¹) (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2))
                  (tdualCaffK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff F₁_base (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)))
                  (tdualModK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (condPolyK F₀ F₀' su.1 su.2))
                  (tdualUShiftsK (condPolyK F₀ F₀' su.1 su.2).leadingCoeff (decide (Polynomial.X ∣ condPolyK F₀ F₀' su.1 su.2)) h su.2) P x))) =
            unifTDualMultiFibreRK h F₀ F₀' F₁_base S.R x := rfl
        rw [hε_def, hR_def]; ring
      rw [hcore]; ring
    let data : TDualFibreSplitDataK K := {
      α := α, β := β, hbal := hbal, x₀ := 0, L := L, t := S.Bs.length, j₀ := j₀,
      R := S.R, B := fun r => S.Bs[r.1], Qstar := S.Qstar,
      fR := unifTDualMultiFibreRK h F₀ F₀' F₁_base S.R,
      compγ := compγ, compIsTdiv := compIsTdiv, compCaff := compCaff, compM := compM, compU := compU,
      hRm := S.hRm, hXR := S.hXR,
      hRdegA := by have := S.hRdeg; omega, hRdegB := by have := S.hRdeg; omega,
      hfR_abs := abs_unifTDualMultiFibreRK_le_one h F₀ F₀' F₁_base S.R,
      hfR_inv := unifTDualMultiFibreRK_inv hG0 S.hsqfR,
      hBm := fun r => S.hBs_mon _ (List.getElem_mem r.2),
      hBdeg := fun r => by rw [hαβ]; exact S.hBs_deg _ (List.getElem_mem r.2),
      hcopRB := fun r => (S.hBsR _ (List.getElem_mem r.2)).symm,
      hQmon := S.hQmon, hQsqf := S.hQsqf,
      hQdegA := S.hQdeg_ge, hQdegB := by have := S.hQdeg_ge; omega,
      hQdeg_lt := by rw [hαβ]; exact S.hQdeg_lt, hQdeg1 := S.hQdeg1,
      hcopRQ := S.hQR.symm, hcopBQ := fun r => S.hBsQ _ (List.getElem_mem r.2),
      hQ_γ := fun P hP => by
        have hPQ : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_right ((mem_irredSuppK_iff S.hQmon.ne_zero).mp hP).2.2 _
        exact (hloc P ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
          ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPQ⟩)).1,
      hB_γ := fun r P hP => by
        have hBr := List.getElem_mem r.2
        have hPB : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_left
          (dvd_trans ((mem_irredSuppK_iff (S.hBs_mon _ hBr).ne_zero).mp hP).2.2 (List.dvd_prod hBr)) _
        exact (hloc P ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
          ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPB⟩)).1,
      hQ_good := fun P hP => by
        have hPQ : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_right ((mem_irredSuppK_iff S.hQmon.ne_zero).mp hP).2.2 _
        obtain ⟨_, h1, h2, h3, h4, h5⟩ := hloc P ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
          ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPQ⟩)
        exact ⟨h1, h2, S.hQ_large P hP, h3, h4, h5⟩,
      hB_U := fun r P hP => by
        have hBr := List.getElem_mem r.2
        have hPB : P ∣ S.Bs.prod * S.Qstar := dvd_mul_of_dvd_left
          (dvd_trans ((mem_irredSuppK_iff (S.hBs_mon _ hBr).ne_zero).mp hP).2.2 (List.dvd_prod hBr)) _
        exact (hloc P ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
          ⟨monic_of_mem_irredSuppK hP, irreducible_of_mem_irredSuppK hP, hPB⟩)).2.2.2.2.1 }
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
    unfold unifTDualVdCRhsK TDualFibreSplitDataK.E_ind TDualFibreSplitDataK.diagTerm
      TDualFibreSplitDataK.divTerm TDualFibreSplitDataK.stabTerm TDualFibreSplitDataK.walshTerm
      TDualFibreSplitDataK.maxBinInv TDualFibreSplitDataK.omegaStar TDualFibreSplitDataK.kSteps
    simp only [hmBox]; rfl
  · rw [tdual_subBox_twisted_sum_eq_zero_of_not_noXDiv_30b Ψ hnoX, Int.cast_zero, abs_zero]
    exact mul_nonneg (unifTDualVdCRhsK_nonneg S) (by positivity)

/-- Single-factor CRT split for Step 2 Even (`deg G = m`, `v.natDegree < m`). -/
private theorem even_single_crt_tdual_30b {m : ℕ} (hm : 2 ≤ m) (a₀ : K)
    {G v : K[X]} (hGm : G.Monic) (hGd : G.natDegree = m) (hvd : v.natDegree < m)
    {x : K[X] × K[X]} (hx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 1)) :
    let c := G.leadingCoeff
    let isTdiv := decide (Polynomial.X ∣ G)
    let M := tdualModK c G
    let y := tdualAffineK (sqrtK c⁻¹) isTdiv (tdualCaffK c (Polynomial.C a₀) isTdiv) x
    let w := tdualShiftK c isTdiv v
    muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) =
      oddInfSignK K M.natDegree * chiSingleHcanK M w y *
        ∏ P ∈ irredSuppK (sqfreePartK M), chiMultiPK M {w} P y := by
  have hc1 : G.leadingCoeff = 1 := hGm.leadingCoeff
  simp only [hc1]
  set isTdiv := decide (Polynomial.X ∣ G)
  set M := tdualModK 1 G
  set y := tdualAffineK (sqrtK (1 : K)⁻¹) isTdiv (tdualCaffK 1 (Polynomial.C a₀) isTdiv) x
  set w := tdualShiftK 1 isTdiv v
  have hMm : M.Monic := tdualModK_monic one_ne_zero hc1
  have hMd : M.natDegree = if Polynomial.X ∣ G then m - 1 else m := by rw [tdualModK_natDegree one_ne_zero hc1, hGd]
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
    · have hTd : isTdiv = true := decide_eq_true hXG
      simp only [hTd, hXG, ↓reduceIte]; exact hF1v_deg
    · have hTd : isTdiv = false := decide_eq_false hXG
      simp only [hTd, hXG, Bool.false_eq_true, ↓reduceIte]
      exact Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X]; omega)
  exact single_crt_split_of_sign_K hMm y _ (fun W hcop hW =>
    muK_frob_single_odd hMpos hdeg_le hMm rfl hcop hW)

/-- **Moving-shift Single-factor CRT split for Step 2 Odd**: puts `v` (`v.natDegree < m`) into the
base `F₁_base + v` (which remains monic of degree `m`), so **no** `v.natDegree ≤ m - 2 * κ₀` is needed! -/
private theorem odd_single_crt_tdual_unif_K {m κ₀ : ℕ} (_hκ1 : 1 ≤ κ₀) (h2κ : 2 * κ₀ < m)
    {F₁_base G v : K[X]} (hF1m : F₁_base.Monic) (hF1d : F₁_base.natDegree = m)
    (hGne : G ≠ 0) (hGge : m + 1 - κ₀ ≤ G.natDegree) (hGle : G.natDegree ≤ m)
    (hvd : v.natDegree < m)
    {x : K[X] × K[X]} (hx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 2 * κ₀)) :
    let c := G.leadingCoeff
    let isTdiv := decide (Polynomial.X ∣ G)
    let M := tdualModK c G
    let y := tdualAffineK (sqrtK c⁻¹) isTdiv (tdualCaffK c F₁_base isTdiv) x
    let w := tdualShiftK c isTdiv v
    muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) =
      (if Polynomial.X ∣ G then evenInfSignK (F₁_base + v) (Polynomial.C c * M)
       else evenInfSignK (Polynomial.X * (F₁_base + v)) (Polynomial.C c * M)) *
        chiSingleHcanK M w y *
        ∏ P ∈ irredSuppK (sqfreePartK M), chiMultiPK M {w} P y := by
  set m_box := m - 2 * κ₀
  set c := G.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hGne
  set isTdiv := decide (Polynomial.X ∣ G)
  set M := tdualModK c G
  set y := tdualAffineK (sqrtK c⁻¹) isTdiv (tdualCaffK c F₁_base isTdiv) x
  set w := tdualShiftK c isTdiv v
  have hMm : M.Monic := tdualModK_monic hc rfl
  have hMd : M.natDegree = if Polynomial.X ∣ G then G.natDegree - 1 else G.natDegree := tdualModK_natDegree hc rfl
  have hF1v_lt : v.degree < F₁_base.degree := by
    rw [Polynomial.degree_eq_natDegree hF1m.ne_zero, hF1d]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hvd)
  have hF1vm : (F₁_base + v).Monic := hF1m.add_of_left hF1v_lt
  have hF1vd : (F₁_base + v).natDegree = m := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hF1d]; exact hvd), hF1d]
  have hXfx_deg : (Polynomial.X * frobNormMapK x).natDegree ≤ m_box := by
    by_cases h0 : frobNormMapK x = 0
    · rw [h0, mul_zero, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.natDegree_mul Polynomial.X_ne_zero h0, Polynomial.natDegree_X]
      have := natDegree_lt_of_mem_degreeLTK hx h0; omega
  have hcinv2 : c⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hc)
  have hcc2 : Polynomial.C (c⁻¹ ^ 2) * (Polynomial.C c) ^ 2 = 1 := by
    rw [← Polynomial.C_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ hc, one_pow, map_one]
  have hcc1 : Polynomial.C c * Polynomial.C c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc, map_one]
  exact single_crt_split_of_sign_K hMm y _ (fun W hcop hW => by
    have hpb := frobNormMapK_tdualAffineK_add_shift c F₁_base v isTdiv x
    by_cases hXG : Polynomial.X ∣ G
    · have hisT : isTdiv = true := decide_eq_true hXG
      have hMd' : M.natDegree = G.natDegree - 1 := by rw [hMd, ite_eq_left hXG]
      set δ := Polynomial.X * frobNormMapK x
      have hF0_eq : Polynomial.C c⁻¹ * ((F₁_base + v) + δ) = frobNormMapK y + w := by
        rw [hpb, hisT, ite_eq_left rfl]; dsimp only [δ]; ring
      have hcop' : IsCoprime ((F₁_base + v) + δ) M := by
        have hsc : (F₁_base + v) + δ = Polynomial.C c * (frobNormMapK y + w) := by
          rw [← hF0_eq, ← mul_assoc, hcc1, one_mul]
        rw [hsc]; exact (isCoprime_C_of_ne_zero hc).mul_left hcop
      have hmu_eq : muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) =
          muK (((F₁_base + v) + δ) ^ 2 + Polynomial.X * (Polynomial.C c * M) ^ 2) := by
        rw [← muK_C_mul hcinv2 (((F₁_base + v) + δ) ^ 2 + Polynomial.X * (Polynomial.C c * M) ^ 2)]
        congr 1; rw [← hF0_eq, mul_pow, mul_pow, Polynomial.C_pow]
        rw [Polynomial.C_pow] at hcc2; linear_combination -(Polynomial.X * M ^ 2) * hcc2
      rw [hmu_eq, ite_eq_left hXG]; rw [← hF0_eq] at hW ⊢
      exact muK_frob_single_even hF1vm hF1vd hc hMm hMd' rfl (by omega)
        (by dsimp only [m_box] at hXfx_deg; omega) hcop' hW
    · have hisF : isTdiv = false := decide_eq_false hXG
      have hMd' : M.natDegree = G.natDegree := by rw [hMd, ite_eq_right hXG]
      set F_base_sh := Polynomial.X * (F₁_base + v)
      set δ := Polynomial.X * (Polynomial.X * frobNormMapK x)
      have hFb_sh_mon : F_base_sh.Monic := Polynomial.monic_X.mul hF1vm
      have hFb_sh_deg : F_base_sh.natDegree = m + 1 := by
        rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hF1vm.ne_zero, Polynomial.natDegree_X, hF1vd]; omega
      have hδ_sh_deg : δ.natDegree ≤ m_box + 1 :=
        Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X]; omega)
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
      exact muK_frob_single_even hFb_sh_mon hFb_sh_deg hc hMm hMd' rfl (by omega)
        (by dsimp only [m_box] at hδ_sh_deg; omega) hcop' hW)

/-- Builder for `UnifTDualSplitK`: constructs the shift-uniform T-dual split `(R, Bs, Qstar)`
with **zero** `tdualBadShiftPolyK` absorbed into `R`, whenever `¬ HasLargeBadShiftPrimeStep2K`
holds for both `F₀` and `F₀'`. -/
private theorem build_unifTDualSplit_and_bound {L E₂ m d_min mBox j₂ K_gap D_cr hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hL : 1 ≤ L) (hm48 : 48 ≤ mBox) (hmBox_le : mBox ≤ m)
    (hK1 : 1 ≤ K_gap) (_hj2_1 : 1 ≤ j₂) (hjK : j₂ ≤ K_gap) (hKm : K_gap ≤ mBox)
    (hE : 2 * 4 * 2 ^ (12 * L + 1) + 1 ≤ E₂)
    (hR_sum : 1 + L ^ 2 * D_cr + 2 * L * hstar + 2 * L * D₀ ≤ mBox / 6)
    (hd_min_ge : 1 + L ^ 2 * D_cr + hstar + D₀ + (mBox + 1) / 2 ≤ d_min)
    (hpack_fit : (4 * L + 1) * (m - mBox + j₂) ≤ m)
    (hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hW16 : ((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂)
    (hqmb16 : (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    {F₀ F₀' : K[X]}
    (hG_props : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      condPolyK F₀ F₀' side u ≠ 0 ∧ d_min ≤ (condPolyK F₀ F₀' side u).natDegree ∧
      (condPolyK F₀ F₀' side u).natDegree ≤ m)
    (hsqf : ∀ side : Bool, ∀ u ∈ uShiftsK h, (sqfullPartK (condPolyK F₀ F₀' side u)).natDegree ≤ hstar)
    (hsm : ∀ side : Bool, ∀ u ∈ uShiftsK h, (j0SmoothSqfK j₂ (condPolyK F₀ F₀' side u)).natDegree ≤ D₀)
    (hnotop : ∀ side : Bool, ∀ u ∈ uShiftsK h, ∀ P ∈ irredSuppK (condPolyK F₀ F₀' side u),
      ¬ (mBox - K_gap ≤ P.natDegree ∧ P.natDegree ≤ m))
    (hnomid : ∀ side : Bool, ∀ u ∈ uShiftsK h, ∀ P ∈ irredSuppK (condPolyK F₀ F₀' side u),
      ¬ ((mBox - K_gap) / 2 ≤ P.natDegree ∧ P.natDegree ≤ (mBox + 1) / 2))
    (hnobad0 : ¬ HasLargeBadShiftPrimeStep2K h j₂ F₀)
    (hnobad1 : ¬ HasLargeBadShiftPrimeStep2K h j₂ F₀')
    (hcross : ¬ HasBadCrossGcdK (fun j => split0K (h j)) D_cr F₀ F₀') :
    ∃ S : UnifTDualSplitK h F₀ F₀' mBox j₂,
      unifTDualVdCRhsK S ≤ vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  unfold HasLargeBadShiftPrimeStep2K at hnobad0 hnobad1; push Not at hnobad0 hnobad1
  have hG_ne : ∀ side : Bool, ∀ u ∈ uShiftsK h, condPolyK F₀ F₀' side u ≠ 0 := fun side u hu => (hG_props side u hu).1
  have hcross_deg : (crossGcdPolyK h F₀ F₀').natDegree ≤ L ^ 2 * D_cr :=
    crossGcdPolyK_natDegree_le_of_not_bad (fun u hu => ⟨hG_ne false u hu, hG_ne true u hu⟩) hcross
  set Base := Polynomial.X * crossGcdPolyK h F₀ F₀'
  have hBase_mon : Base.Monic := Polynomial.monic_X.mul (crossGcdPolyK_monic h F₀ F₀')
  have hBase_deg : Base.natDegree ≤ 1 + L ^ 2 * D_cr :=
    Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X]; omega)
  set SU := (Finset.univ : Finset Bool) ×ˢ uShiftsK h
  have hSU_card : SU.card ≤ 2 * L := by
    dsimp only [SU]; rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
    exact Nat.mul_le_mul_left 2 (uShiftsK_card_le h)
  set S_lp := SU.biUnion (fun su =>
    (irredSuppK (sqfreePartK (monicizePolyK (condPolyK F₀ F₀' su.1 su.2)))).filter
      (fun P => j₂ < P.natDegree ∧ ¬ (P ∣ Base)))
  set U_sm := SU.biUnion (fun su =>
    (irredSuppK (sqfreePartK (monicizePolyK (condPolyK F₀ F₀' su.1 su.2)))).filter
      (fun P => P.natDegree ≤ j₂))
  set R := Base * (∏ su ∈ SU, sqfullPartK (monicizePolyK (condPolyK F₀ F₀' su.1 su.2))) * (∏ P ∈ U_sm, P)
  have hS_mon : ∀ P ∈ S_lp, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_pr : ∀ P ∈ S_lp, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hU_mon : ∀ P ∈ U_sm, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hU_pr : ∀ P ∈ U_sm, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hRmon : R.Monic :=
    (hBase_mon.mul (Polynomial.monic_prod_of_monic _ _ (fun _ _ => sqfullPartK_monic _))).mul
      (Polynomial.monic_prod_of_monic _ _ hU_mon)
  have hRdeg : R.natDegree ≤ 1 + L ^ 2 * D_cr + 2 * L * hstar + 2 * L * D₀ := by
    have h1 : (∏ su ∈ SU, sqfullPartK (monicizePolyK (condPolyK F₀ F₀' su.1 su.2))).natDegree ≤ 2 * L * hstar := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => sqfullPartK_monic _)]
      calc _ ≤ ∑ _su ∈ SU, hstar := Finset.sum_le_sum (fun su hsu => by
            have hu := (Finset.mem_product.mp hsu).2
            rw [sqfullPartK_monicizePolyK (hG_ne su.1 su.2 hu)]; exact hsqf su.1 su.2 hu)
        _ = SU.card * hstar := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 * L * hstar := Nat.mul_le_mul_right _ hSU_card
    have h2 : (∏ P ∈ U_sm, P).natDegree ≤ 2 * L * D₀ := by
      rw [Polynomial.natDegree_prod_of_monic _ _ hU_mon]
      calc ∑ P ∈ U_sm, P.natDegree
          ≤ ∑ su ∈ SU, ∑ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (condPolyK F₀ F₀' su.1 su.2)))).filter
              (fun P => P.natDegree ≤ j₂), P.natDegree := sum_biUnion_nat_le_30b _ _ Polynomial.natDegree
        _ ≤ ∑ _su ∈ SU, D₀ := Finset.sum_le_sum (fun su hsu => by
            have hu := (Finset.mem_product.mp hsu).2
            have hdeg_sm : (j0SmoothSqfK j₂ (monicizePolyK (condPolyK F₀ F₀' su.1 su.2))).natDegree =
                ∑ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (condPolyK F₀ F₀' su.1 su.2)))).filter
                  (fun P => P.natDegree ≤ j₂), P.natDegree := by
              unfold j0SmoothSqfK
              exact Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
            rw [← hdeg_sm, j0SmoothSqfK_monicizePolyK j₂ (hG_ne su.1 su.2 hu)]; exact hsm su.1 su.2 hu)
        _ = SU.card * D₀ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 2 * L * D₀ := Nat.mul_le_mul_right _ hSU_card
    calc R.natDegree ≤ (Base * ∏ su ∈ SU, sqfullPartK (monicizePolyK (condPolyK F₀ F₀' su.1 su.2))).natDegree +
            (∏ P ∈ U_sm, P).natDegree := Polynomial.natDegree_mul_le
      _ ≤ Base.natDegree + (∏ su ∈ SU, sqfullPartK (monicizePolyK (condPolyK F₀ F₀' su.1 su.2))).natDegree +
            (∏ P ∈ U_sm, P).natDegree := Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ ≤ _ := by omega
  have hnobad_side : ∀ side : Bool, ∀ u ∈ uShiftsK h, ∀ P ∈ irredSuppK (condPolyK F₀ F₀' side u),
      j₂ < P.natDegree → ¬ (P ∣ tdualBadShiftPolyK h) := fun side u hu P hP hgt => by
    cases side
    · exact hnobad0 u hu P hP hgt
    · exact hnobad1 u hu P hP hgt
  have hcop_PR : ∀ P ∈ S_lp, IsCoprime P R := fun P hP => by
    obtain ⟨su₁, hsu₁, hPm⟩ := Finset.mem_biUnion.mp hP
    have hu₁ := (Finset.mem_product.mp hsu₁).2
    obtain ⟨hPsf, hPgt, hPnb⟩ := Finset.mem_filter.mp hPm
    have hPpr := prime_of_mem_irredSuppK hPsf; have hPmon := monic_of_mem_irredSuppK hPsf
    refine hPpr.irreducible.coprime_iff_not_dvd.mpr (fun hd => ?_)
    rcases hPpr.dvd_or_dvd hd with h1 | hsm'
    · rcases hPpr.dvd_or_dvd h1 with hbase | hsq
      · exact hPnb hbase
      · obtain ⟨su₂, hsu₂, hPw⟩ := prime_dvd_finset_prod_30b hPpr hsq
        have hu₂ := (Finset.mem_product.mp hsu₂).2
        have hM2 := monicizePolyK_monic (hG_ne su₂.1 su₂.2 hu₂)
        have hPw2 : P ^ 2 ∣ monicizePolyK (condPolyK F₀ F₀' su₂.1 su₂.2) := by
          unfold sqfullPartK at hPw
          obtain ⟨Q, hQm, hPQ⟩ := prime_dvd_finset_prod_30b hPpr hPw
          have hQf := Finset.mem_filter.mp hQm
          have heq := monic_prime_dvd_prime_eq hPmon (monic_of_mem_irredSuppK hQf.1)
            hPpr (prime_of_mem_irredSuppK hQf.1) (hPpr.dvd_of_dvd_pow hPQ)
          subst heq; exact (pow_dvd_iff_multK_le hPmon hPpr hM2.ne_zero 2).mpr hQf.2
        have hd1 : P ∣ condPolyK F₀ F₀' su₁.1 su₁.2 := (monicizePolyK_dvd_iff (hG_ne su₁.1 su₁.2 hu₁)).mp
          ((mem_irredSuppK_iff (monicizePolyK_monic (hG_ne su₁.1 su₁.2 hu₁)).ne_zero).mp
            (mem_irredSuppK_sqfreePartK.mp hPsf).1).2.2
        have hd2 : P ∣ condPolyK F₀ F₀' su₂.1 su₂.2 :=
          (monicizePolyK_dvd_iff (hG_ne su₂.1 su₂.2 hu₂)).mp (dvd_trans ⟨P, sq P⟩ hPw2)
        by_cases hseq : su₁.1 = su₂.1
        · by_cases hueq : su₁.2 = su₂.2
          · have hsu_eq : su₁ = su₂ := Prod.ext hseq hueq; subst hsu_eq
            have hm1 := (mem_irredSuppK_sqfreePartK.mp hPsf).2
            have hm2 := (pow_dvd_iff_multK_le hPmon hPpr hM2.ne_zero 2).mp hPw2
            omega
          · have hsum : su₁.2 + su₂.2 = condPolyK F₀ F₀' su₁.1 su₁.2 + condPolyK F₀ F₀' su₁.1 su₂.2 := by
              unfold condPolyK
              calc su₁.2 + su₂.2 = ((if su₁.1 then F₀' else F₀) + (if su₁.1 then F₀' else F₀)) + (su₁.2 + su₂.2) := by
                    rw [add_self_polyK, zero_add]
                _ = _ := by ring
            have hPb : P ∣ tdualBadShiftPolyK h :=
              dvd_trans (hsum ▸ dvd_add hd1 (hseq ▸ hd2)) (dvd_tdualBadShiftPolyK_of_ne_uShift hu₁ hu₂ hueq)
            have hPin : P ∈ irredSuppK (condPolyK F₀ F₀' su₁.1 su₁.2) := by
              rw [← irredSuppK_monicizePolyK (hG_ne su₁.1 su₁.2 hu₁)]; exact (mem_irredSuppK_sqfreePartK.mp hPsf).1
            exact hnobad_side su₁.1 su₁.2 hu₁ P hPin hPgt hPb
        · cases hs1 : su₁.1 <;> cases hs2 : su₂.1
          · exact hseq (hs1.trans hs2.symm)
          · rw [hs1] at hd1; rw [hs2] at hd2
            exact hPnb (dvd_mul_of_dvd_right (dvd_crossGcdPolyK hu₁ hu₂ (Or.inl (hG_ne false su₁.2 hu₁)) hd1 hd2) _)
          · rw [hs1] at hd1; rw [hs2] at hd2
            exact hPnb (dvd_mul_of_dvd_right (dvd_crossGcdPolyK hu₂ hu₁ (Or.inl (hG_ne false su₂.2 hu₂)) hd2 hd1) _)
          · exact hseq (hs1.trans hs2.symm)
    · obtain ⟨Q, hQ, hPQ⟩ := prime_dvd_finset_prod_30b hPpr hsm'
      have hQdeg : Q.natDegree ≤ j₂ := by
        obtain ⟨_, _, hQm⟩ := Finset.mem_biUnion.mp hQ; exact (Finset.mem_filter.mp hQm).2
      have heq := monic_prime_dvd_prime_eq hPmon (hU_mon Q hQ) hPpr (hU_pr Q hQ) hPQ
      subst heq; omega
  have hS_deg_le : ∀ P ∈ S_lp, P.natDegree ≤ m := fun P hP => by
    obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hP
    have hu := (Finset.mem_product.mp hsu).2
    have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    have hMm := monicizePolyK_monic (hG_ne su.1 su.2 hu)
    refine (Polynomial.natDegree_le_of_dvd ((mem_irredSuppK_iff hMm.ne_zero).mp hPsf).2.2 hMm.ne_zero).trans ?_
    rw [monicizePolyK_natDegree (hG_ne su.1 su.2 hu)]; exact (hG_props su.1 su.2 hu).2.2
  have hS_no_top : ∀ P ∈ S_lp, ¬ (mBox - K_gap ≤ P.natDegree ∧ P.natDegree ≤ m) := fun P hP h1 => by
    obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hP
    have hu := (Finset.mem_product.mp hsu).2
    have hPsf : P ∈ irredSuppK (condPolyK F₀ F₀' su.1 su.2) := by
      rw [← irredSuppK_monicizePolyK (hG_ne su.1 su.2 hu)]
      exact (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    exact hnotop su.1 su.2 hu P hPsf h1
  have hS_no_mid : ∀ P ∈ S_lp, ¬ ((mBox - K_gap) / 2 ≤ P.natDegree ∧ P.natDegree ≤ (mBox + 1) / 2) := fun P hP h1 => by
    obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hP
    have hu := (Finset.mem_product.mp hsu).2
    have hPsf : P ∈ irredSuppK (condPolyK F₀ F₀' su.1 su.2) := by
      rw [← irredSuppK_monicizePolyK (hG_ne su.1 su.2 hu)]
      exact (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    exact hnomid su.1 su.2 hu P hPsf h1
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ 2 * L * m := by
    calc (∑ P ∈ S_lp, P.natDegree)
        ≤ ∑ su ∈ SU, ∑ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (condPolyK F₀ F₀' su.1 su.2)))).filter
            (fun P => j₂ < P.natDegree ∧ ¬ (P ∣ Base)), P.natDegree := sum_biUnion_nat_le_30b _ _ Polynomial.natDegree
      _ ≤ ∑ _su ∈ SU, m := Finset.sum_le_sum (fun su hsu => by
          have hu := (Finset.mem_product.mp hsu).2
          set M := monicizePolyK (condPolyK F₀ F₀' su.1 su.2); set Ssf := irredSuppK (sqfreePartK M)
          have hMm := monicizePolyK_monic (hG_ne su.1 su.2 hu)
          calc (∑ P ∈ Ssf.filter _, P.natDegree) ≤ ∑ P ∈ Ssf, P.natDegree :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            _ = (sqfreePartK M).natDegree := by
                rw [sqfreePartK_eq_prod_irredSuppK, Polynomial.natDegree_prod_of_monic Ssf _ (fun _ hP => monic_of_mem_irredSuppK hP)]
            _ ≤ M.natDegree := Polynomial.natDegree_le_of_dvd
                ⟨sqfullPartK M, monic_eq_sqfreePartK_mul_sqfullPartK hMm⟩ hMm.ne_zero
            _ ≤ m := by rw [monicizePolyK_natDegree (hG_ne su.1 su.2 hu)]; exact (hG_props su.1 su.2 hu).2.2)
      _ = SU.card * m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * L * m := Nat.mul_le_mul_right m hSU_card
  have hS_sum_ge : (mBox + 1) / 2 ≤ ∑ P ∈ S_lp, P.natDegree := by
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (uShiftsK_card_pos hL h)
    set M := monicizePolyK (condPolyK F₀ F₀' false u₀)
    have hMm := monicizePolyK_monic (hG_ne false u₀ hu₀)
    set Ssf := irredSuppK (sqfreePartK M)
    set S₁ := Ssf.filter (fun P => j₂ < P.natDegree ∧ ¬ (P ∣ Base))
    have htot : M.natDegree = (sqfullPartK M).natDegree + ∑ P ∈ Ssf, P.natDegree := by
      have h1 : M = sqfreePartK M * sqfullPartK M := monic_eq_sqfreePartK_mul_sqfullPartK hMm
      have h2 : M.natDegree = (sqfreePartK M).natDegree + (sqfullPartK M).natDegree := by
        conv_lhs => rw [h1]
        exact Polynomial.natDegree_mul (sqfreePartK_monic _).ne_zero (sqfullPartK_monic _).ne_zero
      have h3 : (sqfreePartK M).natDegree = ∑ P ∈ Ssf, P.natDegree := by
        rw [sqfreePartK_eq_prod_irredSuppK]
        exact Polynomial.natDegree_prod_of_monic Ssf _ (fun _ hP => monic_of_mem_irredSuppK hP)
      omega
    have hbase_le : (∑ P ∈ Ssf.filter (fun P => P ∣ Base), P.natDegree) ≤ Base.natDegree := by
      have hle := Polynomial.natDegree_le_of_dvd ((prod_monic_primes_dvd_iff_K
        (S := Ssf.filter (fun P => P ∣ Base))
        (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
        (fun _ hP => prime_of_mem_irredSuppK (Finset.mem_filter.mp hP).1) Base).mpr
        (fun _ hP => (Finset.mem_filter.mp hP).2)) hBase_mon.ne_zero
      rwa [Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)] at hle
    have hsm_le : (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₂), P.natDegree) ≤ D₀ := by
      have hdeg_sm : (j0SmoothSqfK j₂ M).natDegree = ∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₂), P.natDegree := by
        unfold j0SmoothSqfK
        exact Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
      rw [← hdeg_sm, j0SmoothSqfK_monicizePolyK j₂ (hG_ne false u₀ hu₀)]; exact hsm false u₀ hu₀
    have hcov : Ssf ⊆ S₁ ∪ Ssf.filter (fun P => P.natDegree ≤ j₂) ∪ Ssf.filter (fun P => P ∣ Base) := fun P hP => by
      by_cases h1 : P.natDegree ≤ j₂
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h1⟩))
      · by_cases h2 : P ∣ Base
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h2⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, by omega, h2⟩))
    have hsum_cov : ∑ P ∈ Ssf, P.natDegree ≤ (∑ P ∈ S₁, P.natDegree) +
        (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₂), P.natDegree) +
        (∑ P ∈ Ssf.filter (fun P => P ∣ Base), P.natDegree) := by
      have h1 := Finset.sum_le_sum_of_subset hcov (f := Polynomial.natDegree)
      have h2 := Finset.sum_union_inter (s₁ := S₁ ∪ Ssf.filter (fun P => P.natDegree ≤ j₂))
        (s₂ := Ssf.filter (fun P => P ∣ Base)) (f := Polynomial.natDegree)
      have h3 := Finset.sum_union_inter (s₁ := S₁) (s₂ := Ssf.filter (fun P => P.natDegree ≤ j₂)) (f := Polynomial.natDegree)
      omega
    have hS1_le : ∑ P ∈ S₁, P.natDegree ≤ ∑ P ∈ S_lp, P.natDegree :=
      Finset.sum_le_sum_of_subset (fun P hP => Finset.mem_biUnion.mpr ⟨(false, u₀), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu₀⟩, hP⟩)
    have hsqM : (sqfullPartK M).natDegree ≤ hstar := by
      rw [sqfullPartK_monicizePolyK (hG_ne false u₀ hu₀)]; exact hsqf false u₀ hu₀
    have hMd : d_min ≤ M.natDegree := by
      rw [monicizePolyK_natDegree (hG_ne false u₀ hu₀)]; exact (hG_props false u₀ hu₀).2.1
    omega
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := mBox) (K_gap := K_gap) (m := m)
      (by omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₂ ≤ mBox :=
    rest_cap_of_no_top_K hjK hKm hS_deg_le hS_no_top
  let Ps := (S_lp \ T).toList
  let Bs := greedyBinPackK (mBox - j₂) Ps
  let Qstar := ∏ P ∈ T, P
  have hPsmem : ∀ P ∈ Ps, P ∈ S_lp \ T := fun P hP => Finset.mem_toList.mp hP
  have hPs_pr : ∀ P ∈ Ps, Prime P := fun P hP => hS_pr P (Finset.mem_sdiff.mp (hPsmem P hP)).1
  have hPs_mon : ∀ P ∈ Ps, P.Monic := fun P hP => hS_mon P (Finset.mem_sdiff.mp (hPsmem P hP)).1
  have hQmon : Qstar.Monic := Polynomial.monic_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hQdeg : Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hQirred : irredSuppK Qstar = T :=
    irredSuppK_prod_monic_primes T (fun P hP => ⟨hS_mon P (hTsub hP), hS_pr P (hTsub hP)⟩)
  let S : UnifTDualSplitK h F₀ F₀' mBox j₂ := {
    R := R, Bs := Bs, Qstar := Qstar,
    hRm := hRmon,
    hXR := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _,
    hRdeg := by omega,
    hbadR := fun side u hu P hP hPb => by
      have hPin : P ∈ irredSuppK (condPolyK F₀ F₀' side u) := by
        rw [← irredSuppK_monicizePolyK (hG_ne side u hu)]; exact (mem_irredSuppK_sqfreePartK.mp hP).1
      have hle : P.natDegree ≤ j₂ := by
        by_contra hgt; push Not at hgt; exact hnobad_side side u hu P hPin hgt hPb
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
        (Finset.mem_biUnion.mpr ⟨(side, u), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu⟩, Finset.mem_filter.mpr ⟨hP, hle⟩⟩)) _,
    hcrossR := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _,
    hsqfR := fun side u hu => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (f := fun su : Bool × K[X] => sqfullPartK (monicizePolyK (condPolyK F₀ F₀' su.1 su.2)))
        (a := (side, u)) (Finset.mem_product.mpr ⟨Finset.mem_univ _, hu⟩)) _) _,
    hBs_mon := greedyBinPackK_monic hPs_mon,
    hBs_pw := greedyBinPackK_pairwise_coprime hPs_mon hPs_pr (Finset.nodup_toList _),
    hBsR := greedyBinPackK_isCoprime_of_all (fun P hP => hcop_PR P (Finset.mem_sdiff.mp (hPsmem P hP)).1),
    hBsQ := greedyBinPackK_isCoprime_of_all (fun P hP => IsCoprime.prod_right (fun Q hQ => by
      have hne : P ≠ Q := fun hEq => (Finset.mem_sdiff.mp (hPsmem P hP)).2 (hEq ▸ hQ)
      exact (hPs_pr P hP).irreducible.coprime_iff_not_dvd.mpr (fun hd =>
        hne (monic_prime_dvd_prime_eq (hPs_mon P hP) (hS_mon Q (hTsub hQ)) (hPs_pr P hP) (hS_pr Q (hTsub hQ)) hd)))),
    hBs_deg := fun B hB => by
      have hle := greedyBinPackK_cap hPs_mon (fun P hP => by have := hrest_cap P (hPsmem P hP); omega) B hB
      omega,
    hQmon := hQmon,
    hQsqf := squarefree_of_monic_prod_primes_K T (fun P hP => hS_mon P (hTsub hP)) (fun P hP => hS_pr P (hTsub hP)),
    hQR := IsCoprime.prod_left (fun P hP => hcop_PR P (hTsub hP)),
    hQdeg_ge := by rw [hQdeg]; exact hTge,
    hQdeg_lt := by rw [hQdeg]; exact hTlt,
    hQdeg1 := by rw [hQdeg]; exact hT1,
    hQ_large := fun P hP => by
      rw [hQirred] at hP; obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (hTsub hP); exact (Finset.mem_filter.mp hPm).2.1,
    hB_large := fun B hB P hP => by
      have hPps := greedyBinPackK_irredSuppK_subset hPs_mon hPs_pr B hB P hP
      obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (hPsmem P hPps)).1
      exact (Finset.mem_filter.mp hPm).2.1,
    hcover := fun side u hu P hP => by
      by_cases h1 : P.natDegree ≤ j₂
      · left; exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
          (Finset.mem_biUnion.mpr ⟨(side, u), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu⟩, Finset.mem_filter.mpr ⟨hP, h1⟩⟩)) _
      · by_cases h2 : P ∣ Base
        · left; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h2 _) _
        · have hPl : P ∈ S_lp := Finset.mem_biUnion.mpr
            ⟨(side, u), Finset.mem_product.mpr ⟨Finset.mem_univ _, hu⟩, Finset.mem_filter.mpr ⟨hP, by omega, h2⟩⟩
          by_cases hPT : P ∈ T
          · right; right; exact Finset.dvd_prod_of_mem _ hPT
          · right; left; rw [greedyBinPackK_prod]
            exact List.dvd_prod (Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hPl, hPT⟩)),
    hsub := fun P hP => by
      have hPpr := prime_of_mem_irredSuppK hP; have hPmon := monic_of_mem_irredSuppK hP
      have hBpm : Bs.prod.Monic := list_prod_monic_30b (greedyBinPackK_monic hPs_mon)
      have hPdvd := ((mem_irredSuppK_iff (hBpm.mul hQmon).ne_zero).mp hP).2.2
      have hPl : P ∈ S_lp := by
        rcases hPpr.dvd_or_dvd hPdvd with hB | hQ
        · rw [greedyBinPackK_prod] at hB
          have aux : ∀ l : List K[X], P ∣ l.prod → ∃ Q ∈ l, P ∣ Q := fun l => by
            induction l with
            | nil => intro hd; exact absurd hd hPpr.not_dvd_one
            | cons Q rest ih =>
              intro hd; rcases hPpr.dvd_or_dvd hd with h1 | h2
              · exact ⟨Q, List.mem_cons_self, h1⟩
              · obtain ⟨W, hW, hPW⟩ := ih h2; exact ⟨W, List.mem_cons_of_mem Q hW, hPW⟩
          obtain ⟨Q, hQps, hPQ⟩ := aux Ps hB
          rw [monic_prime_dvd_prime_eq hPmon (hPs_mon Q hQps) hPpr (hPs_pr Q hQps) hPQ]
          exact (Finset.mem_sdiff.mp (hPsmem Q hQps)).1
        · obtain ⟨Q, hQT, hPQ⟩ := prime_dvd_finset_prod_30b hPpr hQ
          rw [monic_prime_dvd_prime_eq hPmon (hS_mon Q (hTsub hQT)) hPpr (hS_pr Q (hTsub hQT)) hPQ]
          exact hTsub hQT
      obtain ⟨su, hsu, hPm⟩ := Finset.mem_biUnion.mp hPl
      exact ⟨su.1, su.2, (Finset.mem_product.mp hsu).2, (Finset.mem_filter.mp hPm).1⟩ }
  have ht_le : S.Bs.length ≤ 4 * L := by
    have h1 := card_greedyBinPackK_le_two_mul_M (m := m) (mBox := mBox) (j₀ := j₂) (M_cnt := 2 * L)
      (by omega) hTsub (by omega) hS_mon hS_sum_le hTge
      (by simpa [show 2 * (2 * L) + 1 = 4 * L + 1 by ring] using hpack_fit)
    change (greedyBinPackK (mBox - j₂) (S_lp \ T).toList).length ≤ 4 * L
    exact h1.trans_eq (by ring)
  have hsumB : (∑ r : Fin S.Bs.length, (irredSuppK (S.Bs[r.1])).card) ≤ 2 * L * m :=
    (sum_irredSuppK_greedyBinPackK_le hS_mon).trans hS_sum_le
  have hωm : (irredSuppK S.Qstar).card ≤ 2 * L * m := by
    change (irredSuppK Qstar).card ≤ 2 * L * m; rw [hQirred]
    calc T.card = ∑ _P ∈ T, 1 := by simp
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (hS_pr P (hTsub hP)).irreducible)
      _ ≤ ∑ P ∈ S_lp, P.natDegree := Finset.sum_le_sum_of_subset hTsub
      _ ≤ 2 * L * m := hS_sum_le
  have hRterm : (qK K : ℝ) ^ (-((mBox - 2 * S.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (by change mBox / 16 ≤ mBox - 2 * R.natDegree; omega))
  have hbr :
      ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ mBox - S.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ))) ∨
      (48 ≤ mBox ∧ mBox / 6 - 1 ≤ mBox - S.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * (4 * L) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂ ∧
        (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ))) := by
    rcases hTcase with ⟨hTc, hTgap⟩ | hT56
    · exact Or.inl ⟨by change (irredSuppK Qstar).card ≤ 2; rw [hQirred]; exact hTc,
        by change K_gap ≤ mBox - Qstar.natDegree; rw [hQdeg]; omega, hqK⟩
    · exact Or.inr ⟨hm48, by change mBox / 6 - 1 ≤ mBox - Qstar.natDegree; rw [hQdeg]; omega,
        by simpa [show 3 * (4 * L) + 2 = 12 * L + 2 by ring] using hW16, hqmb16⟩
  exact ⟨S, unifTDualVdCRhsK_le_of_params_pow (t_max := 4 * L) (M_cnt := 2 * L) (A := 4) (E_A := E₂)
    (m := m) (K_gap := K_gap) hL (by omega) (by omega) S ht_le
    (by simpa [show 3 * (4 * L) + 1 = 12 * L + 1 by ring] using hE)
    hsumB hωm hqj2 hRterm hbr⟩

omit [Fintype K] [CharP K 2] in
theorem abs_prod_muK_mul_signZ2_le_one_30b {L : ℕ} (f : Fin L → K[X]) (a : ZMod 2) :
    |(∏ i : Fin L, muK (f i)) * signZ2 a| ≤ 1 := by
  rw [abs_mul, abs_signZ2, mul_one]
  have hgen : ∀ s : Finset (Fin L), |∏ i ∈ s, muK (f i)| ≤ 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, abs_mul]
      have h1 : |muK (f a)| ≤ 1 := by unfold muK; split_ifs <;> simp [abs_pow]
      nlinarith [abs_nonneg (muK (f a)), abs_nonneg (∏ i ∈ s, muK (f i))]
  exact hgen Finset.univ

/-- **Shift-uniform Even-degree Gram `L²` bound (`O(1 / m^4)`)** for ANY `HasANFDegLeTwoK Φ` and
ANY injective moving tuple `h` with `deg(split0K(h j)) < m, deg(split1K(h j)) < m`. -/
theorem gram_l2_unif_twisted_even_le_pow {L E₂ m j₂ K_gap D_cr hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hm49 : 49 ≤ m) (hj2_1 : 1 ≤ j₂)
    (hdeg : ∀ j : Fin L, (split0K (h j)).natDegree < m ∧ (split1K (h j)).natDegree < m)
    (hK1 : 1 ≤ K_gap) (hjK : j₂ ≤ K_gap) (hKm : K_gap ≤ m - 1)
    (hE : 2 * 4 * 2 ^ (12 * L + 1) + 1 ≤ E₂)
    (hR_sum : 1 + L ^ 2 * D_cr + 2 * L * hstar + 2 * L * D₀ ≤ (m - 1) / 6)
    (hpack_fit : (4 * L + 1) * (1 + j₂) ≤ m)
    (hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqDcr : (qK K : ℝ) ^ (-(D_cr : ℤ)) ≤ 1 / (m : ℝ) ^ 4)
    (hW16 : ((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    let S₁ : Finset (Polynomial.degreeLT K m) := Finset.univ
    let S₀ : Finset (MonicDegK K m) := Finset.univ
    let E₀ := S₀.filter (fun F₀ => isBadColEvenUnifK h m j₂ K_gap hstar D₀ F₀.1)
    let M : Polynomial.degreeLT K m → MonicDegK K m → ℤ :=
      fun F₁ F₀ => (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
        signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))
    (∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)) / (m : ℝ) ^ 4 := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  intro S₁ S₀ E₀ M
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hexp := gram_l2_expand_eq S₁ (S₀ \ E₀) M
  have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by dsimp only [S₁]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
  have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ m := by dsimp only [S₀]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
  rw [hexp, hS₁card, hS₀card]
  have hinner_eq : ∀ p : MonicDegK K m × MonicDegK K m,
      (∑ F₁ ∈ S₁, (M F₁ p.1 : ℝ) * (M F₁ p.2 : ℝ)) = (gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ) := fun p => by
    unfold gramInnerTwistedEvenK M; rw [Int.cast_sum]
    refine Finset.sum_congr rfl (fun F₁ _ => ?_)
    have hmul : ((∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
          signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))) *
        ((∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
          signZ2 (Φ (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))) =
        (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
        (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
        signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) + Φ (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2)) := by
      rw [signZ2_add]; ring
    exact_mod_cast hmul
  rw [← Finset.sum_product']
  simp_rw [hinner_eq]
  set P_all := (S₀ \ E₀) ×ˢ (S₀ \ E₀)
  set Pbad := P_all.filter (fun p => HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)
  set Pgood := P_all.filter (fun p => ¬ HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)
  rw [← Finset.sum_filter_add_sum_filter_not P_all
    (fun p => HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1), add_div]
  have hbad_le : (∑ p ∈ Pbad, (gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ)) /
      ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ m) ^ 2) ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by
    have hsum_le : (∑ p ∈ Pbad, (gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ)) ≤ (Pbad.card : ℝ) * (qK K : ℝ) ^ m := by
      calc _ ≤ ∑ _p ∈ Pbad, (qK K : ℝ) ^ m := Finset.sum_le_sum (fun p _ => by
            have h1 : |gramInnerTwistedEvenK h m Φ p.1.1 p.2.1| ≤ (qK K : ℤ) ^ m := by
              unfold gramInnerTwistedEvenK
              calc _ ≤ ∑ _F₁ : Polynomial.degreeLT K m, (1 : ℤ) :=
                    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun F₁ _ => by
                      have ha := abs_prod_muK_mul_signZ2_le_one_30b (fun j => p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
                        (Φ (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))
                      have hb := abs_prod_muK_mul_signZ2_le_one_30b (fun j => p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
                        (Φ (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))
                      rw [show (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
                          (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
                          signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) + Φ (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2)) =
                          ((∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
                            signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))) *
                          ((∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
                            signZ2 (Φ (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))) by rw [signZ2_add]; ring, abs_mul]
                      nlinarith [abs_nonneg ((∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
                          signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))),
                        abs_nonneg ((∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
                          signZ2 (Φ (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2)))]))
                _ = (qK K : ℤ) ^ m := by simp [card_degreeLTK]
            exact (le_abs_self _).trans (by exact_mod_cast h1))
        _ = (Pbad.card : ℝ) * (qK K : ℝ) ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
    have hPsub : Pbad ⊆ (Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).filter
        (fun p => HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1) := fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩
    have hcard_le : (Pbad.card : ℝ) / ((qK K : ℝ) ^ m) ^ 2 ≤ 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) :=
      (div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hPsub) (by positivity)).trans
        (card_badCrossGcd_even_le (fun j => (hdeg j).1))
    have hqstep : 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by
      have hq1 : 1 / (qK K : ℝ) ^ (D_cr + 1) ≤ 1 / (m : ℝ) ^ 4 := by
        refine le_trans ?_ hqDcr
        rw [zpow_neg, zpow_natCast, one_div]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (Nat.le_succ D_cr))
      calc 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) = 2 * (L : ℝ) ^ 2 * (1 / (qK K : ℝ) ^ (D_cr + 1)) := by ring
        _ ≤ 2 * (L : ℝ) ^ 2 * (1 / (m : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hq1 (by positivity)
        _ = 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by ring
    calc _ ≤ ((Pbad.card : ℝ) * (qK K : ℝ) ^ m) / ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ m) ^ 2) :=
          div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = (Pbad.card : ℝ) / ((qK K : ℝ) ^ m) ^ 2 := by field_simp [hqpos.ne']
      _ ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := hcard_le.trans hqstep
  have hgood_le : (∑ p ∈ Pgood, (gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ)) /
      ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ m) ^ 2) ≤ vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := by
    have hterm : ∀ p ∈ Pgood, (gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ) ≤
        (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) * (qK K : ℝ) ^ m := fun p hp => by
      obtain ⟨hpmem, hncr⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpmem
      have hg1 : ¬ isBadColEvenUnifK h m j₂ K_gap hstar D₀ p.1.1 := fun hb =>
        (Finset.mem_sdiff.mp hp1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      have hg2 : ¬ isBadColEvenUnifK h m j₂ K_gap hstar D₀ p.2.1 := fun hb =>
        (Finset.mem_sdiff.mp hp2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      unfold isBadColEvenUnifK at hg1 hg2; push Not at hg1 hg2
      obtain ⟨hg1a, hnb1⟩ := hg1; obtain ⟨hg2a, hnb2⟩ := hg2
      unfold isBadColEvenK isBadPolyBandsK at hg1a hg2a; push Not at hg1a hg2a
      have hG_mon : ∀ side : Bool, ∀ u ∈ uShiftsK h,
          (condPolyK p.1.1 p.2.1 side u).Monic ∧ (condPolyK p.1.1 p.2.1 side u).natDegree = m := by
        intro side u hu; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
        cases side
        · have hp' := add_leadingCoeff_and_natDegree_eq (F₀ := p.1.1) (u := split0K (h j)) (by rw [p.1.2.2]; exact (hdeg j).1)
          exact ⟨by change (p.1.1 + split0K (h j)).leadingCoeff = 1; rw [hp'.1, p.1.2.1.leadingCoeff],
            by change (p.1.1 + split0K (h j)).natDegree = m; rw [hp'.2, p.1.2.2]⟩
        · have hp' := add_leadingCoeff_and_natDegree_eq (F₀ := p.2.1) (u := split0K (h j)) (by rw [p.2.2.2]; exact (hdeg j).1)
          exact ⟨by change (p.2.1 + split0K (h j)).leadingCoeff = 1; rw [hp'.1, p.2.2.1.leadingCoeff],
            by change (p.2.1 + split0K (h j)).natDegree = m; rw [hp'.2, p.2.2.2]⟩
      obtain ⟨S, hS_le⟩ := build_unifTDualSplit_and_bound (E₂ := E₂) (m := m) (d_min := m) (mBox := m - 1)
        (j₂ := j₂) (K_gap := K_gap) (D_cr := D_cr) (hstar := hstar) (D₀ := D₀)
        hL (by omega) (by omega) hK1 hj2_1 hjK hKm hE hR_sum
        (by have h1 : hstar ≤ 2 * L * hstar := Nat.le_mul_of_pos_left hstar (by omega)
            have h2 : D₀ ≤ 2 * L * D₀ := Nat.le_mul_of_pos_left D₀ (by omega); omega)
        (by have hsub : m - (m - 1) = 1 := (by omega); rw [hsub]; exact hpack_fit)
        hqj2 hqK hW16 hqmb16
        (fun side u hu => ⟨(hG_mon side u hu).1.ne_zero, le_of_eq (hG_mon side u hu).2.symm, le_of_eq (hG_mon side u hu).2⟩)
        (fun side u hu => by cases side; exact (hg1a u hu).1; exact (hg2a u hu).1)
        (fun side u hu => by cases side; exact (hg1a u hu).2.1; exact (hg2a u hu).2.1)
        (fun side u hu P hP ⟨h1, h2⟩ => by
          cases side
          · have := (hg1a u hu).2.2.1 P hP h1; omega
          · have := (hg2a u hu).2.2.1 P hP h1; omega)
        (fun side u hu P hP ⟨h1, h2⟩ => by
          have h2' : P.natDegree ≤ m / 2 := by omega
          cases side
          · have := (hg1a u hu).2.2.2 P hP h1; omega
          · have := (hg2a u hu).2.2.2 P hP h1; omega)
        hnb1 hnb2 hncr
      have havg : |(gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ)| / (qK K : ℝ) ^ m ≤ unifTDualVdCRhsK S := by
        set α := (m - 1 + 1) / 2; set β := (m - 1) / 2
        have hαβ : α + β = m - 1 := by dsimp only [α, β]; omega
        have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
        have hpart := sum_degreeLT_eq_sum_const_subBoxK (by omega : 1 ≤ m)
          (fun F₁ => (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h j)) *
            (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h j)) *
            signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * F₁ ^ 2) + Φ (p.2.1 ^ 2 + Polynomial.X * F₁ ^ 2)))
        have hgramR : (gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ) =
            ∑ a₀ : K, ((∑ x ∈ subBoxK α β 0,
              (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
              (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
              signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2) +
                      Φ (p.2.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2)) : ℤ) : ℝ) := by
          unfold gramInnerTwistedEvenK; rw [hpart, Int.cast_sum]
        rw [hgramR, div_le_iff₀ (by positivity)]
        calc _ ≤ ∑ a₀ : K, |((∑ x ∈ subBoxK α β 0,
                (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
                (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
                signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2) +
                        Φ (p.2.1 ^ 2 + Polynomial.X * (Polynomial.C a₀ + Polynomial.X * frobNormMapK x) ^ 2)) : ℤ) : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _a₀ : K, unifTDualVdCRhsK S * (qK K : ℝ) ^ (m - 1) := Finset.sum_le_sum (fun a₀ _ => by
              refine tdual_unif_subBox_twisted_avg_le_vdc hinj (fun side u hu => (hG_mon side u hu).1.ne_zero) S
                (fun side u _ => oddInfSignK K (tdualModK (condPolyK p.1.1 p.2.1 side u).leadingCoeff
                  (condPolyK p.1.1 p.2.1 side u)).natDegree)
                (fun side u _ => abs_oddInfSignK _) (fun _ x hx side u hu v hv => ?_)
                (quad_step2_pair_pullback_anf2 hΦ p.1.1 p.2.1 (Polynomial.C a₀))
              obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
              have hfx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 1) := by
                have := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal x).mp hx; rwa [hαβ] at this
              exact even_single_crt_tdual_30b (by omega) a₀ (hG_mon side u hu).1 (hG_mon side u hu).2 (hdeg j).2 hfx)
          _ = unifTDualVdCRhsK S * (qK K : ℝ) ^ m := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              change (qK K : ℝ) * (unifTDualVdCRhsK S * (qK K : ℝ) ^ (m - 1)) = _
              have hpow : (qK K : ℝ) * (qK K : ℝ) ^ (m - 1) = (qK K : ℝ) ^ m := by
                rw [← pow_succ', Nat.sub_add_cancel (by omega)]
              rw [← hpow]; ring
      have hbd := havg.trans hS_le
      rw [div_le_iff₀ (by positivity)] at hbd
      exact (le_abs_self _).trans hbd
    have hPcard : (Pgood.card : ℝ) ≤ ((qK K : ℝ) ^ m) ^ 2 := by
      have h1 : Pgood.card ≤ (Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).card := Finset.card_le_univ Pgood
      rw [Finset.card_univ, Fintype.card_prod, card_monicDegK, ← sq] at h1; exact_mod_cast h1
    have hCnn : 0 ≤ vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := by unfold vdcPowConst vdcTailConst vdcWalshConst; positivity
    calc _ ≤ (∑ _p ∈ Pgood, (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) * (qK K : ℝ) ^ m) /
            ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ m) ^ 2) := div_le_div_of_nonneg_right (Finset.sum_le_sum hterm) (by positivity)
      _ = ((Pgood.card : ℝ) / ((qK K : ℝ) ^ m) ^ 2) * (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hqpos.ne']
      _ ≤ 1 * (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hPcard) hCnn
      _ = vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := one_mul _
  calc _ ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 + vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := add_le_add hbad_le hgood_le
    _ = (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)) / (m : ℝ) ^ 4 := by ring

/-- **Shift-uniform Odd-degree Gram `L²` bound (`O(1 / m^4)`)** for ANY `HasANFDegLeTwoK Φ` and
ANY injective moving tuple `h` with `deg(split0K(h j)) ≤ m, deg(split1K(h j)) < m`:
NO `leading_coeff_units_l2_cs_le` split needed because `tdual_unif_subBox_twisted_avg_le_vdc` handles
per-conductor leading coefficients directly! -/
theorem gram_l2_unif_twisted_odd_le_pow {L E₂ m κ₀ j₂ K_gap D_cr hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hκ1 : 1 ≤ κ₀) (hj2_1 : 1 ≤ j₂) (hm_box48 : 48 + 2 * κ₀ ≤ m)
    (hdeg : ∀ j : Fin L, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree < m)
    (hK1 : 1 ≤ K_gap) (hjK : j₂ ≤ K_gap) (hKm : 2 * κ₀ + K_gap ≤ m)
    (hE : 2 * 4 * 2 ^ (12 * L + 1) + 1 ≤ E₂)
    (hR_sum : 1 + L ^ 2 * D_cr + 2 * L * hstar + 2 * L * D₀ ≤ (m - 2 * κ₀) / 6)
    (hpack_fit : (4 * L + 1) * (2 * κ₀ + j₂) ≤ m)
    (hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqDcr : (qK K : ℝ) ^ (-(D_cr : ℤ)) ≤ 1 / (m : ℝ) ^ 4)
    (hW16 : ((2 : ℝ) ^ (12 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    letI : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    let S₁ : Finset (MonicDegK K m) := Finset.univ
    let S₀ : Finset (Polynomial.degreeLT K (m + 1)) := Finset.univ
    let E₀ := S₀.filter (fun F₀ => isBadColOddUnifK h m κ₀ j₂ K_gap hstar D₀ F₀.1)
    let M : MonicDegK K m → Polynomial.degreeLT K (m + 1) → ℤ :=
      fun F₁ F₀ => (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
        signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))
    (∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)) / (m : ℝ) ^ 4 := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  let _ : Fintype (MonicDegK K (2 * κ₀ - 1)) := fintypeMonicDegK K (2 * κ₀ - 1)
  intro S₁ S₀ E₀ M
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hexp := gram_l2_expand_eq S₁ (S₀ \ E₀) M
  have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by dsimp only [S₁]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
  have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ (m + 1) := by dsimp only [S₀]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
  rw [hexp, hS₁card, hS₀card]
  have hinner_eq : ∀ p : Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1),
      (∑ F₁ ∈ S₁, (M F₁ p.1 : ℝ) * (M F₁ p.2 : ℝ)) = (gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ) := fun p => by
    unfold gramInnerTwistedOddK M; rw [Int.cast_sum]
    refine Finset.sum_congr rfl (fun F₁ _ => ?_)
    have hmul : ((∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
          signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))) *
        ((∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
          signZ2 (Φ (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))) =
        (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
        (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
        signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) + Φ (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2)) := by
      rw [signZ2_add]; ring
    exact_mod_cast hmul
  rw [← Finset.sum_product']
  simp_rw [hinner_eq]
  set P_all := (S₀ \ E₀) ×ˢ (S₀ \ E₀)
  set Pbad := P_all.filter (fun p => HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)
  set Pgood := P_all.filter (fun p => ¬ HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)
  rw [← Finset.sum_filter_add_sum_filter_not P_all
    (fun p => HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1), add_div]
  have hbad_le : (∑ p ∈ Pbad, (gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ)) /
      ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ (m + 1)) ^ 2) ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by
    have hsum_le : (∑ p ∈ Pbad, (gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ)) ≤ (Pbad.card : ℝ) * (qK K : ℝ) ^ m := by
      calc _ ≤ ∑ _p ∈ Pbad, (qK K : ℝ) ^ m := Finset.sum_le_sum (fun p _ => by
            have h1 : |gramInnerTwistedOddK h m Φ p.1.1 p.2.1| ≤ (qK K : ℤ) ^ m := by
              unfold gramInnerTwistedOddK
              calc _ ≤ ∑ _F₁ : MonicDegK K m, (1 : ℤ) :=
                    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun F₁ _ => by
                      have ha := abs_prod_muK_mul_signZ2_le_one_30b (fun j => p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
                        (Φ (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))
                      have hb := abs_prod_muK_mul_signZ2_le_one_30b (fun j => p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
                        (Φ (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))
                      rw [show (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
                          (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
                          signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2) + Φ (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2)) =
                          ((∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
                            signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))) *
                          ((∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
                            signZ2 (Φ (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))) by rw [signZ2_add]; ring, abs_mul]
                      nlinarith [abs_nonneg ((∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
                          signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))),
                        abs_nonneg ((∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
                          signZ2 (Φ (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2)))]))
                _ = (qK K : ℤ) ^ m := by simp [card_monicDegK]
            exact (le_abs_self _).trans (by exact_mod_cast h1))
        _ = (Pbad.card : ℝ) * (qK K : ℝ) ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
    have hPsub : Pbad ⊆ (Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).filter
        (fun p => (¬ isBadColOddUnifK h m κ₀ j₂ K_gap hstar D₀ p.1.1) ∧
          (¬ isBadColOddUnifK h m κ₀ j₂ K_gap hstar D₀ p.2.1) ∧
          HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1) := fun p hp => by
      obtain ⟨hpmem, hcr⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun hb => (Finset.mem_sdiff.mp hp1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩),
        fun hb => (Finset.mem_sdiff.mp hp2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩), hcr⟩
    have hne_of_good : ∀ F₀ : Polynomial.degreeLT K (m + 1),
        ¬ isBadColOddUnifK h m κ₀ j₂ K_gap hstar D₀ F₀.1 → ∀ a : Fin L, F₀.1 + split0K (h a) ≠ 0 := by
      intro F₀ hg a; unfold isBadColOddUnifK isBadShiftsDegLTK at hg; push Not at hg
      exact (hg.1 (split0K (h a)) (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)).1.1
    have hcard_le : (Pbad.card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2 ≤ 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) := by
      have hnat : Pbad.card ≤ ((Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).filter
          (fun p => ¬ isBadColOddUnifK h m κ₀ j₂ K_gap hstar D₀ p.1.1 ∧
            ¬ isBadColOddUnifK h m κ₀ j₂ K_gap hstar D₀ p.2.1 ∧
            HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)).card :=
        Finset.card_le_card hPsub
      have hcardR : (Pbad.card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2 ≤
          (((Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).filter
            (fun p => ¬ isBadColOddUnifK h m κ₀ j₂ K_gap hstar D₀ p.1.1 ∧
              ¬ isBadColOddUnifK h m κ₀ j₂ K_gap hstar D₀ p.2.1 ∧
              HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)).card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hnat) (by positivity)
      have hcr := card_badCrossGcd_odd_of_pred_le (D_cr := D_cr) (fun j => (hdeg j).1)
        (fun F₀ => ¬ isBadColOddUnifK h m κ₀ j₂ K_gap hstar D₀ F₀) hne_of_good
      refine hcardR.trans ?_
      convert hcr using 3
      congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hqstep : 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by
      have hq1 : 1 / (qK K : ℝ) ^ (D_cr + 1) ≤ 1 / (m : ℝ) ^ 4 := by
        refine le_trans ?_ hqDcr
        rw [zpow_neg, zpow_natCast, one_div]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (Nat.le_succ D_cr))
      calc 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) = 2 * (L : ℝ) ^ 2 * (1 / (qK K : ℝ) ^ (D_cr + 1)) := by ring
        _ ≤ 2 * (L : ℝ) ^ 2 * (1 / (m : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hq1 (by positivity)
        _ = 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by ring
    calc _ ≤ ((Pbad.card : ℝ) * (qK K : ℝ) ^ m) / ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ (m + 1)) ^ 2) :=
          div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = (Pbad.card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2 := by field_simp [hqpos.ne']
      _ ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := hcard_le.trans hqstep
  have hgood_le : (∑ p ∈ Pgood, (gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ)) /
      ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ (m + 1)) ^ 2) ≤ vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := by
    have hterm : ∀ p ∈ Pgood, (gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ) ≤
        (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) * (qK K : ℝ) ^ m := fun p hp => by
      obtain ⟨hpmem, hncr⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpmem
      have hg1 : ¬ isBadColOddUnifK h m κ₀ j₂ K_gap hstar D₀ p.1.1 := fun hb =>
        (Finset.mem_sdiff.mp hp1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      have hg2 : ¬ isBadColOddUnifK h m κ₀ j₂ K_gap hstar D₀ p.2.1 := fun hb =>
        (Finset.mem_sdiff.mp hp2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      unfold isBadColOddUnifK at hg1 hg2; push Not at hg1 hg2
      obtain ⟨hg1a, hnb1⟩ := hg1; obtain ⟨hg2a, hnb2⟩ := hg2
      unfold isBadShiftsDegLTK at hg1a hg2a; push Not at hg1a hg2a
      have hG_props : ∀ side : Bool, ∀ u ∈ uShiftsK h,
          condPolyK p.1.1 p.2.1 side u ≠ 0 ∧ m + 1 - κ₀ ≤ (condPolyK p.1.1 p.2.1 side u).natDegree ∧
          (condPolyK p.1.1 p.2.1 side u).natDegree ≤ m := by
        intro side u hu
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
        have hu_mem : split0K (h j) ∈ Polynomial.degreeLT K (m + 1) :=
          mem_degreeLTK_of_natDegree_lt (by have := (hdeg j).1; omega)
        cases side
        · have h1 := (hg1a _ hu).1
          have hmem : p.1.1 + split0K (h j) ∈ Polynomial.degreeLT K (m + 1) := Submodule.add_mem _ p.1.2 hu_mem
          have hlt := natDegree_lt_of_mem_degreeLTK hmem h1.1
          simp only [condPolyK, Bool.false_eq_true, ↓reduceIte]; exact ⟨h1.1, h1.2, by omega⟩
        · have h2 := (hg2a _ hu).1
          have hmem : p.2.1 + split0K (h j) ∈ Polynomial.degreeLT K (m + 1) := Submodule.add_mem _ p.2.2 hu_mem
          have hlt := natDegree_lt_of_mem_degreeLTK hmem h2.1
          simp only [condPolyK, ↓reduceIte]; exact ⟨h2.1, h2.2, by omega⟩
      set mBox := m - 2 * κ₀
      obtain ⟨S, hS_le⟩ := build_unifTDualSplit_and_bound (E₂ := E₂) (m := m) (d_min := m + 1 - κ₀) (mBox := mBox)
        (j₂ := j₂) (K_gap := K_gap) (D_cr := D_cr) (hstar := hstar) (D₀ := D₀)
        hL (by dsimp only [mBox]; omega) (by dsimp only [mBox]; omega) hK1 hj2_1 hjK (by dsimp only [mBox]; omega)
        hE hR_sum
        (by have h1 : hstar ≤ 2 * L * hstar := Nat.le_mul_of_pos_left hstar (by omega)
            have h2 : D₀ ≤ 2 * L * D₀ := Nat.le_mul_of_pos_left D₀ (by omega); dsimp only [mBox]; omega)
        (by have hsub : m - mBox = 2 * κ₀ := (by dsimp only [mBox]; omega); rw [hsub]; exact hpack_fit)
        hqj2 hqK hW16 hqmb16 hG_props
        (fun side u hu => by cases side; exact (hg1a u hu).2.1; exact (hg2a u hu).2.1)
        (fun side u hu => by cases side; exact (hg1a u hu).2.2.1; exact (hg2a u hu).2.2.1)
        (fun side u hu P hP ⟨h1, h2⟩ => by
          have h1' : m - (2 * κ₀ + K_gap) ≤ P.natDegree := by dsimp only [mBox] at h1; omega
          cases side
          · have := (hg1a u hu).2.2.2.1 P hP h1'; omega
          · have := (hg2a u hu).2.2.2.1 P hP h1'; omega)
        (fun side u hu P hP ⟨h1, h2⟩ => by
          have h1' : (m - (2 * κ₀ + K_gap)) / 2 ≤ P.natDegree := by dsimp only [mBox] at h1; omega
          have h2' : P.natDegree ≤ (m + 1) / 2 := by dsimp only [mBox] at h2; omega
          cases side
          · have := (hg1a u hu).2.2.2.2 P hP h1'; omega
          · have := (hg2a u hu).2.2.2.2 P hP h1'; omega)
        hnb1 hnb2 hncr
      have havg : |(gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ)| / (qK K : ℝ) ^ m ≤ unifTDualVdCRhsK S := by
        set α := (mBox + 1) / 2; set β := mBox / 2
        have hαβ : α + β = mBox := by dsimp only [α, β]; omega
        have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
        have hpart := sum_monicDegK_eq_sum_top_const_subBoxK hκ1 (by omega : 2 * κ₀ < m)
          (fun F₁ => (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h j)) *
            (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h j)) *
            signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * F₁ ^ 2) + Φ (p.2.1 ^ 2 + Polynomial.X * F₁ ^ 2)))
        have hgramR : (gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ) =
            ∑ top : MonicDegK K (2 * κ₀ - 1), ∑ a₀ : K, ((∑ x ∈ subBoxK α β 0,
              (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X *
                ((top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
              (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X *
                ((top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
              signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X *
                ((top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2) +
                      Φ (p.2.1 ^ 2 + Polynomial.X *
                ((top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2)) : ℤ) : ℝ) := by
          unfold gramInnerTwistedOddK; rw [hpart, Int.cast_sum]
          exact Finset.sum_congr rfl (fun _ _ => Int.cast_sum _ _)
        rw [hgramR, div_le_iff₀ (by positivity)]
        calc _ ≤ ∑ top : MonicDegK K (2 * κ₀ - 1), ∑ a₀ : K, |((∑ x ∈ subBoxK α β 0,
                (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X *
                  ((top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
                (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X *
                  ((top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
                signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X *
                  ((top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2) +
                        Φ (p.2.1 ^ 2 + Polynomial.X *
                  ((top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2)) : ℤ) : ℝ)| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
          _ ≤ ∑ _top : MonicDegK K (2 * κ₀ - 1), ∑ _a₀ : K, unifTDualVdCRhsK S * (qK K : ℝ) ^ mBox :=
              Finset.sum_le_sum (fun top _ => Finset.sum_le_sum (fun a₀ _ => by
                set F₁_base := top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀
                have hm_pos : 0 < m := by omega
                have hF1b_mon : F₁_base.Monic ∧ F₁_base.natDegree = m := by
                  have hmT : (top.1 * Polynomial.X ^ (mBox + 1)).Monic := top.2.1.mul (Polynomial.monic_X_pow _)
                  have hdT : (top.1 * Polynomial.X ^ (mBox + 1)).natDegree = m := by
                    rw [Polynomial.natDegree_mul top.2.1.ne_zero (pow_ne_zero _ Polynomial.X_ne_zero),
                      Polynomial.natDegree_X_pow, top.2.2]; dsimp only [mBox]; omega
                  have hlt : (Polynomial.C a₀).degree < (top.1 * Polynomial.X ^ (mBox + 1)).degree := by
                    rw [Polynomial.degree_eq_natDegree hmT.ne_zero, hdT]
                    exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr hm_pos)
                  exact ⟨hmT.add_of_left hlt,
                    by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt
                        (by rw [Polynomial.natDegree_C, hdT]; exact hm_pos), hdT]⟩
                refine tdual_unif_subBox_twisted_avg_le_vdc hinj (fun side u hu => (hG_props side u hu).1) S
                  (fun side u v =>
                    let G := condPolyK p.1.1 p.2.1 side u
                    let c := G.leadingCoeff
                    let M := tdualModK c G
                    if Polynomial.X ∣ G then evenInfSignK (F₁_base + v) (Polynomial.C c * M)
                    else evenInfSignK (Polynomial.X * (F₁_base + v)) (Polynomial.C c * M))
                  (fun side u v => by dsimp only; split_ifs <;> exact abs_evenInfSignK _ _)
                  (fun _ x hx side u hu v hv => ?_)
                  (quad_step2_pair_pullback_anf2 hΦ p.1.1 p.2.1 F₁_base)
                obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
                have hfx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 2 * κ₀) := by
                  have := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal x).mp hx; rwa [hαβ] at this
                exact odd_single_crt_tdual_unif_K hκ1 (by omega) hF1b_mon.1 hF1b_mon.2
                  (hG_props side u hu).1 (hG_props side u hu).2.1 (hG_props side u hu).2.2 (hdeg j).2 hfx))
          _ = unifTDualVdCRhsK S * (qK K : ℝ) ^ m := by
              simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              rw [card_monicDegK]
              change ((qK K ^ (2 * κ₀ - 1) : ℕ) : ℝ) * ((qK K : ℝ) * (unifTDualVdCRhsK S * (qK K : ℝ) ^ mBox)) = _
              push_cast
              have hpow : (qK K : ℝ) ^ (2 * κ₀ - 1) * (qK K : ℝ) * (qK K : ℝ) ^ mBox = (qK K : ℝ) ^ m := by
                rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * κ₀), ← pow_add,
                  show 2 * κ₀ + mBox = m by dsimp only [mBox]; omega]
              calc (qK K : ℝ) ^ (2 * κ₀ - 1) * ((qK K : ℝ) * (unifTDualVdCRhsK S * (qK K : ℝ) ^ mBox))
                  = unifTDualVdCRhsK S * ((qK K : ℝ) ^ (2 * κ₀ - 1) * (qK K : ℝ) * (qK K : ℝ) ^ mBox) := by ring
                _ = unifTDualVdCRhsK S * (qK K : ℝ) ^ m := by rw [hpow]
      have hbd := havg.trans hS_le
      rw [div_le_iff₀ (by positivity)] at hbd
      exact (le_abs_self _).trans hbd
    have hPcard : (Pgood.card : ℝ) ≤ ((qK K : ℝ) ^ (m + 1)) ^ 2 := by
      have h1 : Pgood.card ≤ (Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).card :=
        Finset.card_le_univ Pgood
      rw [Finset.card_univ, Fintype.card_prod, card_degreeLTK, ← sq] at h1; exact_mod_cast h1
    have hCnn : 0 ≤ vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := by unfold vdcPowConst vdcTailConst vdcWalshConst; positivity
    calc _ ≤ (∑ _p ∈ Pgood, (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) * (qK K : ℝ) ^ m) /
            ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ (m + 1)) ^ 2) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum hterm) (by positivity)
      _ = ((Pgood.card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2) * (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hqpos.ne']
      _ ≤ 1 * (vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hPcard) hCnn
      _ = vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := one_mul _
  calc _ ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 + vdcPowConst (4 * L) L (2 * L) / (m : ℝ) ^ 4 := add_le_add hbad_le hgood_le
    _ = (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)) / (m : ℝ) ^ 4 := by ring


end GeneralChar2Field

end GoldbachF2tExp2BdhAux.Part30b
