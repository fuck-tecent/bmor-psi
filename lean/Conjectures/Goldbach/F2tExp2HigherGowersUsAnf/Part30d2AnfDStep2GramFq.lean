import Conjectures.Goldbach.F2tExp2HigherGowersUsAnf.Part30d1AnfDVdCFq

-- Step-2 T-dual sub-box, good-pair Gram inner-sum, and Gram L^2 O(1/m^4) bounds
-- for arbitrary degree D >= 1 Boolean ANF phases over finite characteristic-2 fields.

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

/-! ## §1. Phase-Twisted T-Dual Sub-Box Bridge for Arbitrary `ANFDegreeLeK D` -/

private noncomputable def tdualMultiFibreRK_30d {L : ℕ} (h : Fin L → K[X]) (c : K)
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

private theorem abs_tdualMultiFibreRK_le_one_30d {L : ℕ} (h : Fin L → K[X]) (c : K)
    (F₀ F₀' F₁_base R : K[X]) (x : K[X] × K[X]) :
    |tdualMultiFibreRK_30d h c F₀ F₀' F₁_base R x| ≤ 1 := by
  unfold tdualMultiFibreRK_30d; dsimp only
  refine abs_finset_prod_le_one_int_30b _ _ (fun su _ => ?_)
  rw [abs_mul]
  exact (mul_le_mul
    (abs_finset_prod_le_one_int_30b _ _ (fun _ _ => abs_chiSingleHcanK_le_one _ _ _))
    (abs_finset_prod_le_one_int_30b _ _ (fun _ _ => abs_chiMultiPK_tdual_le_one _ _ _ _ _ _ _))
    (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

private theorem tdualMultiFibreRK_inv_30d {L : ℕ} {h : Fin L → K[X]} {c : K} (hc : c ≠ 0)
    {F₀ F₀' F₁_base R : K[X]}
    (hG0 : ∀ side : Bool, ∀ u ∈ uShiftsK h, condPolyK F₀ F₀' side u ≠ 0)
    (hsqfR0 : ∀ u ∈ uShiftsK h, sqfullPartK (Polynomial.C c⁻¹ * (F₀ + u)) ∣ R)
    (hsqfR1 : ∀ u ∈ uShiftsK h, sqfullPartK (Polynomial.C c⁻¹ * (F₀' + u)) ∣ R)
    (x : K[X] × K[X]) (t₁ t₂ : K[X]) :
    tdualMultiFibreRK_30d h c F₀ F₀' F₁_base R (x.1 + R * t₁, x.2 + R * t₂) =
      tdualMultiFibreRK_30d h c F₀ F₀' F₁_base R x := by
  unfold tdualMultiFibreRK_30d; dsimp only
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

private theorem condPolyK_unique_of_not_dvd_R_30d {L : ℕ} {h : Fin L → K[X]} {F₀ F₀' R P : K[X]}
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

private theorem muK_tdual_pullback_eq_30d {c : K} (hc : c ≠ 0) (G F₁_base v : K[X]) (x : K[X] × K[X])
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

private theorem tdual_subBox_twisted_sum_eq_zero_of_not_noXDiv_30d {L : ℕ} {h : Fin L → K[X]}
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

/-- **Phase-twisted T-dual sub-box VdC average bound** for any `ANFDegreeLeK D Ψ` with `D ≤ 3 * S.Bs.length + 2`. -/
theorem tdual_subBox_twisted_avg_le_splitVdCRhs_anfD_K {L D : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    {c : K} (hc : c ≠ 0) {F₀ F₀' F₁_base : K[X]}
    (hG_lc : ∀ side : Bool, ∀ u ∈ uShiftsK h, (condPolyK F₀ F₀' side u).leadingCoeff = c)
    {m_box j₀ : ℕ}
    (S : TDualAdmissibleSplitK h c F₀ F₀' m_box j₀) (hD_len : D ≤ 3 * S.Bs.length + 2)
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
    {Ψ : (K[X] × K[X]) → ZMod 2} (hΨ : ANFDegreeLeK D Ψ) :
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
  · have hBpm : S.Bs.prod.Monic := list_prod_monic_30b S.hBs_mon
    have hcop_all : IsCoprime (S.Bs.prod * S.Qstar) S.R :=
      (list_prod_isCoprime_30b S.hBsR).mul_left S.hQR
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
      have ⟨hs, hu⟩ := condPolyK_unique_of_not_dvd_R_30d hG0 S.hbadR S.hcrossR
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
      have ⟨hs, hu⟩ := condPolyK_unique_of_not_dvd_R_30d hG0 S.hbadR S.hcrossR hm.2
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
        ε * (tdualMultiFibreRK_30d h c F₀ F₀' F₁_base S.R x *
          (∏ r : Fin S.Bs.length,
            chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x) *
          chiProdK_tdual compγ compIsTdiv compCaff compM compU S.Qstar x * signZ2 (Ψ x)) := by
      intro x hx
      have hcore :
          (∏ j : Fin L, muK (F₀ ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
          (∏ j : Fin L, muK (F₀' ^ 2 + Polynomial.X * (F₁_base + Polynomial.X * frobNormMapK x) ^ 2 + h j)) =
          ε * (tdualMultiFibreRK_30d h c F₀ F₀' F₁_base S.R x *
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
            rw [muK_tdual_pullback_eq_30d hc (condPolyK F₀ F₀' su.1 su.2) F₁_base v x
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
          rw [h1, chiProdK_tdual_mul_30b _ _ _ _ _ hBpm.ne_zero S.hQmon.ne_zero
            (list_prod_isCoprime_30b S.hBsQ),
            chiProdK_tdual_list_prod_30b _ _ _ _ _ x S.hBs_mon S.hBs_pw]
          congr 1; rw [← List.prod_ofFn]; congr 1
          apply List.ext_getElem (by simp) (fun i _ _ => by simp)
        rw [Finset.prod_congr rfl hfib_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib, hnonR_eq]
        change ε * tdualMultiFibreRK_30d h c F₀ F₀' F₁_base S.R x *
          ((∏ r : Fin S.Bs.length,
              chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x) *
            chiProdK_tdual compγ compIsTdiv compCaff compM compU S.Qstar x) = _
        simp only [mul_assoc]
      rw [hcore]; ring
    let data : TDualFibreSplitDataK K := {
      α := α, β := β, hbal := hbal, x₀ := 0, L := L, t := S.Bs.length, j₀ := j₀,
      R := S.R, B := fun r => S.Bs[r.1], Qstar := S.Qstar,
      fR := tdualMultiFibreRK_30d h c F₀ F₀' F₁_base S.R,
      compγ := compγ, compIsTdiv := compIsTdiv, compCaff := compCaff,
      compM := compM, compU := compU,
      hRm := S.hRm, hXR := S.hXR,
      hRdegA := by have := S.hRdeg; omega, hRdegB := by have := S.hRdeg; omega,
      hfR_abs := abs_tdualMultiFibreRK_le_one_30d h c F₀ F₀' F₁_base S.R,
      hfR_inv := tdualMultiFibreRK_inv_30d hc hG0 S.hsqfR0 S.hsqfR1,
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
    have havg := subBoxTwistedSumK_tdual_avg_le_anfD data hD_len hΨ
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
  · rw [tdual_subBox_twisted_sum_eq_zero_of_not_noXDiv_30d Ψ hnoX, Int.cast_zero, abs_zero]
    exact mul_nonneg (tdualSplitVdCRhsK_nonneg S) (by positivity)

private theorem even_single_crt_tdual_30d {m : ℕ} (hm : 2 ≤ m) (a₀ : K)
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

private theorem odd_single_crt_tdual_30d {m κmax : ℕ} {c : K} (hc : c ≠ 0)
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

/-! ## §2. Good-Pair Gram Inner-Sum & Gram `L²` Bounds (`O(1 / m^4)`) for `ANFDegreeLeK D` -/

/-- Phase-twisted even-degree T-dual Gram inner-sum bound for `ANFDegreeLeK D Φ` (`1 ≤ D`). -/
theorem gramInnerTwistedEvenK_avg_le_splitVdCRhs_anfD_K {L D : ℕ} (hD : 1 ≤ D)
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    {m j₀ : ℕ} (hm : 2 ≤ m) (hmH : shiftMaxDegK h < m)
    {F₀ F₀' : MonicDegK K m}
    (S : TDualAdmissibleSplitK h 1 F₀.1 F₀'.1 (m - 1) j₀) (hD_len : D ≤ 3 * S.Bs.length + 2)
    {Φ : K[X] → ZMod 2} (hΦ : ANFDegreeLeK D Φ) :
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
        refine tdual_subBox_twisted_avg_le_splitVdCRhs_anfD_K hinj one_ne_zero
          (fun side u hu => (hG_props side u hu).1.leadingCoeff) S hD_len
          (fun side u _ => oddInfSignK K (tdualModK 1 (condPolyK F₀.1 F₀'.1 side u)).natDegree)
          (fun side u _ => abs_oddInfSignK _) (fun _ x hx side u hu v hv => ?_)
          (anfD_step2_pair_pullback hD hΦ F₀.1 F₀'.1 (Polynomial.C a₀))
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
        have hfx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 1) := by
          have := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal x).mp hx; rwa [hαβ] at this
        exact even_single_crt_tdual_30d hm a₀ (hG_props side u hu).1 (hG_props side u hu).2
          (lt_of_le_of_lt (splitK_deg_le_shiftMaxDegK h j).2 hmH) hfx
    _ = tdualSplitVdCRhsK S * (qK K : ℝ) ^ m := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change (qK K : ℝ) * (tdualSplitVdCRhsK S * (qK K : ℝ) ^ (m - 1)) = _
        have hpow : (qK K : ℝ) * (qK K : ℝ) ^ (m - 1) = (qK K : ℝ) ^ m := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega)]
        rw [← hpow]; ring

/-- Phase-twisted odd-degree T-dual Gram inner-sum bound for `ANFDegreeLeK D Φ` (`1 ≤ D`). -/
theorem gramInnerTwistedOddK_avg_le_splitVdCRhs_anfD_K {L D : ℕ} (hD : 1 ≤ D)
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    {m κmax j₀ : ℕ} {c : K} (hc : c ≠ 0)
    (hκ1 : 1 ≤ κmax) (h2κ : 2 * κmax < m)
    (hHbox : shiftMaxDegK h + 2 * κmax ≤ m)
    {F₀ F₀' : Polynomial.degreeLT K (m + 1)}
    (hF0_lc : F₀.1.leadingCoeff = c) (hF0'_lc : F₀'.1.leadingCoeff = c)
    (hF0_deg : m + 1 - κmax ≤ F₀.1.natDegree) (hF0'_deg : m + 1 - κmax ≤ F₀'.1.natDegree)
    (S : TDualAdmissibleSplitK h c F₀.1 F₀'.1 (m - 2 * κmax) j₀) (hD_len : D ≤ 3 * S.Bs.length + 2)
    {Φ : K[X] → ZMod 2} (hΦ : ANFDegreeLeK D Φ) :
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
        refine tdual_subBox_twisted_avg_le_splitVdCRhs_anfD_K hinj hc
          (fun side u hu => (hG_props side u hu).1) S hD_len
          (fun side u _ =>
            let G := condPolyK F₀.1 F₀'.1 side u
            let M := tdualModK c G
            if Polynomial.X ∣ G then evenInfSignK F₁_base (Polynomial.C c * M)
            else evenInfSignK (Polynomial.X * F₁_base) (Polynomial.C c * M))
          (fun side u _ => by dsimp only; split_ifs <;> exact abs_evenInfSignK _ _)
          (fun _ x hx side u hu v hv => ?_)
          (anfD_step2_pair_pullback hD hΦ F₀.1 F₀'.1 F₁_base)
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
        have hfx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 2 * κmax) := by
          have := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal x).mp hx; rwa [hαβ] at this
        have hvd : (split1K (h j)).natDegree ≤ m - 2 * κmax := by
          have := (splitK_deg_le_shiftMaxDegK h j).2; omega
        exact odd_single_crt_tdual_30d hc hκ1 h2κ hF1b_mon.1 hF1b_mon.2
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

private theorem tdualLargePrimesK_sum_le_30d {L d_max j₀ : ℕ} (h : Fin L → K[X]) {c : K}
    {F₀ F₀' : K[X]}
    (hG_mon : ∀ side : Bool, ∀ u ∈ uShiftsK h,
      (Polynomial.C c⁻¹ * condPolyK F₀ F₀' side u).Monic ∧
      (Polynomial.C c⁻¹ * condPolyK F₀ F₀' side u).natDegree ≤ d_max) :
    (∑ P ∈ tdualLargePrimesK h c F₀ F₀' j₀, P.natDegree) ≤ 2 * L * d_max := by
  have hSU_card : ((Finset.univ : Finset Bool) ×ˢ uShiftsK h).card ≤ 2 * L := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool]
    exact Nat.mul_le_mul_left 2 (uShiftsK_card_le h)
  unfold tdualLargePrimesK
  refine (sum_biUnion_nat_le_30b _ _ (Polynomial.natDegree (R := K))).trans ?_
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

private theorem tdualLargePrimesK_sum_ge_of_one_fibre_30d {L d_min mBox j₀ hstar D₀ : ℕ}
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

/-- Phase-twisted even-degree good-pair Gram inner-sum bound (`O(1 / m^4)`) for `ANFDegreeLeK D Φ`. -/
theorem good_pair_gramInnerTwistedEvenK_anfD_le_pow {L D E₂ m j₂ K_gap D_cr hstar D₀ : ℕ}
    (hD : 1 ≤ D) {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hm49 : 49 ≤ m) (hmH : shiftMaxDegK h < m)
    (hK1 : 1 ≤ K_gap) (hjK : j₂ ≤ K_gap) (hKm : K_gap ≤ m - 1)
    (hE : 2 * 4 * 2 ^ (3 * (4 * L + D) + 1) + 1 ≤ E₂)
    (hR_sum : 1 + (tdualBadShiftPolyK h).natDegree + L ^ 2 * D_cr + 2 * L * hstar + 2 * L * D₀ ≤ (m - 1) / 6)
    (hpack_fit : (4 * L + 1) * (1 + j₂) ≤ m)
    (hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hW16 : ((2 : ℝ) ^ (3 * (4 * L + D) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    {F₀ F₀' : MonicDegK K m}
    (hgood0 : ¬ isBadColEvenK h m j₂ K_gap hstar D₀ F₀.1)
    (hgood1 : ¬ isBadColEvenK h m j₂ K_gap hstar D₀ F₀'.1)
    (hcross : ¬ HasBadCrossGcdK (fun j => split0K (h j)) D_cr F₀.1 F₀'.1)
    {Φ : K[X] → ZMod 2} (hΦ : ANFDegreeLeK D Φ) :
    |(gramInnerTwistedEvenK h m Φ F₀.1 F₀'.1 : ℝ)| / (qK K : ℝ) ^ m ≤
      vdcPowConst (4 * L + D) L (2 * L) / (m : ℝ) ^ 4 := by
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
    tdualLargePrimesK_sum_ge_of_one_fibre_30d (d_min := m) hL h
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
  let S' := padTDualSplitWithOnes S D (by omega)
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ 2 * L * m :=
    tdualLargePrimesK_sum_le_30d (d_max := m) h (fun side u hu => by
      rw [inv_one, map_one, one_mul]; exact ⟨(hG_mon side u hu).1, le_of_eq (hG_mon side u hu).2⟩)
  have ht_le : S.Bs.length ≤ 4 * L := by
    have h1 := card_greedyBinPackK_le_two_mul_M (m := m) (mBox := m - 1) (j₀ := j₂) (M_cnt := 2 * L)
      (by omega) hTsub (by omega) hS_mon hS_sum_le hTge (by
        have hsub : m - (m - 1) + j₂ = 1 + j₂ := by omega
        rw [hsub]; exact by simpa [show 2 * (2 * L) + 1 = 4 * L + 1 by ring] using hpack_fit)
    change (greedyBinPackK (m - 1 - j₂) (S_lp \ T).toList).length ≤ 4 * L
    exact h1.trans_eq (by ring)
  have ht'_le : S'.Bs.length ≤ 4 * L + D := by
    change (S.Bs ++ List.replicate D 1).length ≤ 4 * L + D
    simp only [List.length_append, List.length_replicate]; omega
  have hD_len : D ≤ 3 * S'.Bs.length + 2 := by
    change D ≤ 3 * (S.Bs ++ List.replicate D 1).length + 2
    simp only [List.length_append, List.length_replicate]; omega
  have hsumB : (∑ r : Fin S'.Bs.length, (irredSuppK (S'.Bs[r.1])).card) ≤ 2 * L * m := by
    change (∑ r : Fin (S.Bs ++ List.replicate D 1).length,
      (irredSuppK ((S.Bs ++ List.replicate D 1)[r.1])).card) ≤ 2 * L * m
    rw [sum_irredSuppK_append_replicate_one]
    exact (sum_irredSuppK_greedyBinPackK_le hS_mon).trans hS_sum_le
  have hQirred : irredSuppK S'.Qstar = T :=
    irredSuppK_prod_monic_primes T (fun P hP => ⟨hS_mon P (hTsub hP), hS_pr P (hTsub hP)⟩)
  have hQdeg : S'.Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hωm : (irredSuppK S'.Qstar).card ≤ 2 * L * m := by
    rw [hQirred]
    calc T.card = ∑ _P ∈ T, 1 := by simp
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP =>
            Irreducible.natDegree_pos (hS_pr P (hTsub hP)).irreducible)
      _ ≤ ∑ P ∈ S_lp, P.natDegree := Finset.sum_le_sum_of_subset hTsub
      _ ≤ 2 * L * m := hS_sum_le
  have hRgap : (m - 1) / 16 ≤ (m - 1) - 2 * S'.R.natDegree := by
    have hRp := (tdualSmallBadModK_props h one_ne_zero hG_ne hsqf hsm).2.1
    change (m - 1) / 16 ≤ (m - 1) - 2 * (tdualSmallBadModK h 1 F₀.1 F₀'.1 j₂).natDegree; omega
  have hRterm : (qK K : ℝ) ^ (-(((m - 1) - 2 * S'.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 hRgap)
  have hbr :
      ((irredSuppK S'.Qstar).card ≤ 2 ∧ K_gap ≤ (m - 1) - S'.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ))) ∨
      (48 ≤ m - 1 ∧ (m - 1) / 6 - 1 ≤ (m - 1) - S'.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * (4 * L + D) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂ ∧
        (qK K : ℝ) ^ (-(((m - 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ))) := by
    rcases hTcase with ⟨hTc, hTgap⟩ | hT56
    · exact Or.inl ⟨by rw [hQirred]; exact hTc, by rw [hQdeg]; omega, hqK⟩
    · exact Or.inr ⟨by omega, by rw [hQdeg]; omega, hW16, hqmb16⟩
  exact (gramInnerTwistedEvenK_avg_le_splitVdCRhs_anfD_K hD hinj (by omega) hmH S' hD_len hΦ).trans
    (tdualSplitVdCRhsK_le_of_params_pow (t_max := 4 * L + D) (M_cnt := 2 * L) (A := 4) (E_A := E₂)
      (m := m) (K_gap := K_gap) hL (by omega) (by omega) S' ht'_le hE hsumB hωm hqj2 hRterm hbr)

/-- Phase-twisted odd-degree good-pair Gram inner-sum bound (`O(1 / m^4)`) for `ANFDegreeLeK D Φ`. -/
theorem good_pair_gramInnerTwistedOddK_anfD_le_pow {L D E₂ m κ₀ j₂ K_gap D_cr hstar D₀ : ℕ}
    (hD : 1 ≤ D) {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hκ1 : 1 ≤ κ₀) (hm_box48 : 48 + 2 * κ₀ ≤ m)
    (hmH : shiftMaxDegK h + 2 * κ₀ ≤ m)
    (hK1 : 1 ≤ K_gap) (hjK : j₂ ≤ K_gap) (hKm : 2 * κ₀ + K_gap ≤ m)
    (hE : 2 * 4 * 2 ^ (3 * (4 * L + D) + 1) + 1 ≤ E₂)
    (hR_sum : 1 + (tdualBadShiftPolyK h).natDegree + L ^ 2 * D_cr + 2 * L * hstar + 2 * L * D₀ ≤
      (m - 2 * κ₀) / 6)
    (hpack_fit : (4 * L + 1) * (2 * κ₀ + j₂) ≤ m)
    (hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hW16 : ((2 : ℝ) ^ (3 * (4 * L + D) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (c : Kˣ) {F₀ F₀' : Polynomial.degreeLT K (m + 1)}
    (hF0_lc : F₀.1.leadingCoeff = (c : K)) (hF0'_lc : F₀'.1.leadingCoeff = (c : K))
    (hgood0 : ¬ isBadColOddK h m κ₀ j₂ K_gap hstar D₀ F₀.1)
    (hgood1 : ¬ isBadColOddK h m κ₀ j₂ K_gap hstar D₀ F₀'.1)
    (hcross : ¬ HasBadCrossGcdK (fun j => split0K (h j)) D_cr F₀.1 F₀'.1)
    {Φ : K[X] → ZMod 2} (hΦ : ANFDegreeLeK D Φ) :
    |(gramInnerTwistedOddK h m Φ F₀.1 F₀'.1 : ℝ)| / (qK K : ℝ) ^ m ≤
      vdcPowConst (4 * L + D) L (2 * L) / (m : ℝ) ^ 4 := by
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
    intro side u hu; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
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
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_pr : ∀ P ∈ S_lp, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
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
    tdualLargePrimesK_sum_ge_of_one_fibre_30d (d_min := m + 1 - κ₀) hL h
      (fun u hu => ⟨(hCG_mon false u hu).1, (hCG_mon false u hu).2.1⟩)
      (fun u hu => hsqf false u hu) (fun u hu => hsm false u hu) (by
        have h1 : hstar ≤ 2 * L * hstar := Nat.le_mul_of_pos_left hstar (by omega)
        have h2 : D₀ ≤ 2 * L * D₀ := Nat.le_mul_of_pos_left D₀ (by omega); dsimp only [mBox]; omega)
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := mBox) (K_gap := K_gap) (m := m)
      (by omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₂ ≤ mBox :=
    rest_cap_of_no_top_K hjK (by dsimp only [mBox]; omega) hS_deg_le hS_no_top
  let S := buildTDualSplitOfTargetK h c.ne_zero hG_ne hsqf hsm (by dsimp only [mBox]; omega)
    hTsub hTge hTlt hT1 hrest_cap
  let S' := padTDualSplitWithOnes S D (by dsimp only [mBox]; omega)
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ 2 * L * m :=
    tdualLargePrimesK_sum_le_30d (d_max := m) h (fun side u hu =>
      ⟨(hCG_mon side u hu).1, (hCG_mon side u hu).2.2⟩)
  have ht_le : S.Bs.length ≤ 4 * L := by
    have h1 := card_greedyBinPackK_le_two_mul_M (m := m) (mBox := mBox) (j₀ := j₂) (M_cnt := 2 * L)
      (by omega) hTsub (by dsimp only [mBox]; omega) hS_mon hS_sum_le hTge (by
        have hsub : m - mBox + j₂ = 2 * κ₀ + j₂ := by dsimp only [mBox]; omega
        rw [hsub]; exact by simpa [show 2 * (2 * L) + 1 = 4 * L + 1 by ring] using hpack_fit)
    change (greedyBinPackK (mBox - j₂) (S_lp \ T).toList).length ≤ 4 * L
    exact h1.trans_eq (by ring)
  have ht'_le : S'.Bs.length ≤ 4 * L + D := by
    change (S.Bs ++ List.replicate D 1).length ≤ 4 * L + D
    simp only [List.length_append, List.length_replicate]; omega
  have hD_len : D ≤ 3 * S'.Bs.length + 2 := by
    change D ≤ 3 * (S.Bs ++ List.replicate D 1).length + 2
    simp only [List.length_append, List.length_replicate]; omega
  have hsumB : (∑ r : Fin S'.Bs.length, (irredSuppK (S'.Bs[r.1])).card) ≤ 2 * L * m := by
    change (∑ r : Fin (S.Bs ++ List.replicate D 1).length,
      (irredSuppK ((S.Bs ++ List.replicate D 1)[r.1])).card) ≤ 2 * L * m
    rw [sum_irredSuppK_append_replicate_one]
    exact (sum_irredSuppK_greedyBinPackK_le hS_mon).trans hS_sum_le
  have hQirred : irredSuppK S'.Qstar = T :=
    irredSuppK_prod_monic_primes T (fun P hP => ⟨hS_mon P (hTsub hP), hS_pr P (hTsub hP)⟩)
  have hQdeg : S'.Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hωm : (irredSuppK S'.Qstar).card ≤ 2 * L * m := by
    rw [hQirred]
    calc T.card = ∑ _P ∈ T, 1 := by simp
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP =>
            Irreducible.natDegree_pos (hS_pr P (hTsub hP)).irreducible)
      _ ≤ ∑ P ∈ S_lp, P.natDegree := Finset.sum_le_sum_of_subset hTsub
      _ ≤ 2 * L * m := hS_sum_le
  have hRgap : mBox / 16 ≤ mBox - 2 * S'.R.natDegree := by
    have hRp := (tdualSmallBadModK_props h c.ne_zero hG_ne hsqf hsm).2.1
    change mBox / 16 ≤ mBox - 2 * (tdualSmallBadModK h (c : K) F₀.1 F₀'.1 j₂).natDegree
    dsimp only [mBox] at *; omega
  have hRterm : (qK K : ℝ) ^ (-((mBox - 2 * S'.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 hRgap)
  have hbr :
      ((irredSuppK S'.Qstar).card ≤ 2 ∧ K_gap ≤ mBox - S'.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ))) ∨
      (48 ≤ mBox ∧ mBox / 6 - 1 ≤ mBox - S'.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * (4 * L + D) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂ ∧
        (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ))) := by
    rcases hTcase with ⟨hTc, hTgap⟩ | hT56
    · exact Or.inl ⟨by rw [hQirred]; exact hTc, by rw [hQdeg]; omega, hqK⟩
    · exact Or.inr ⟨by dsimp only [mBox]; omega, by rw [hQdeg]; omega, hW16, hqmb16⟩
  exact (gramInnerTwistedOddK_avg_le_splitVdCRhs_anfD_K hD hinj c.ne_zero hκ1 (by omega) hmH
      hF0_lc hF0'_lc hF0_deg hF0'_deg S' hD_len hΦ).trans
    (tdualSplitVdCRhsK_le_of_params_pow (t_max := 4 * L + D) (M_cnt := 2 * L) (A := 4) (E_A := E₂)
      (m := m) (K_gap := K_gap) hL (by omega) (by omega) S' ht'_le hE hsumB hωm hqj2 hRterm hbr)

omit [Fintype K] [CharP K 2] in
private theorem abs_prod_muK_le_one_30d {L : ℕ} (f : Fin L → K[X]) :
    |∏ i : Fin L, muK (f i)| ≤ 1 := by
  have hgen : ∀ s : Finset (Fin L), |∏ i ∈ s, muK (f i)| ≤ 1 := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, abs_mul]
      have h1 : |muK (f a)| ≤ 1 := by unfold muK; split_ifs <;> simp [abs_pow]
      nlinarith [abs_nonneg (muK (f a)), abs_nonneg (∏ i ∈ s, muK (f i))]
  exact hgen Finset.univ

/-- **Phase-twisted even-degree Gram `L²` bound** for arbitrary `ANFDegreeLeK D Φ` (`1 ≤ D`). -/
theorem gram_l2_twisted_even_anfD_le_pow {L D E₂ m j₂ K_gap D_cr hstar D₀ : ℕ}
    (hD : 1 ≤ D) {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hm49 : 49 ≤ m) (hmH : shiftMaxDegK h < m)
    (hK1 : 1 ≤ K_gap) (hjK : j₂ ≤ K_gap) (hKm : K_gap ≤ m - 1)
    (hE : 2 * 4 * 2 ^ (3 * (4 * L + D) + 1) + 1 ≤ E₂)
    (hR_sum : 1 + (tdualBadShiftPolyK h).natDegree + L ^ 2 * D_cr + 2 * L * hstar + 2 * L * D₀ ≤ (m - 1) / 6)
    (hpack_fit : (4 * L + 1) * (1 + j₂) ≤ m)
    (hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqDcr : (qK K : ℝ) ^ (-(D_cr : ℤ)) ≤ 1 / (m : ℝ) ^ 4)
    (hW16 : ((2 : ℝ) ^ (3 * (4 * L + D) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 1) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    {Φ : K[X] → ZMod 2} (hΦ : ANFDegreeLeK D Φ) :
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    let S₁ : Finset (Polynomial.degreeLT K m) := Finset.univ
    let S₀ : Finset (MonicDegK K m) := Finset.univ
    let E₀ := S₀.filter (fun F₀ => isBadColEvenK h m j₂ K_gap hstar D₀ F₀.1)
    let M : Polynomial.degreeLT K m → MonicDegK K m → ℤ :=
      fun F₁ F₀ => (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
        signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))
    (∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L + D) L (2 * L)) / (m : ℝ) ^ 4 := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  intro S₁ S₀ E₀ M
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  set G₀ := S₀ \ E₀
  have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by
    dsimp only [S₁]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
  have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ m := by
    dsimp only [S₀]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
  rw [gram_l2_expand_eq S₁ G₀ M, hS₁card, hS₀card]
  have hinner_eq : ∀ F₀ F₀' : MonicDegK K m,
      (∑ F₁ ∈ S₁, (M F₁ F₀ : ℝ) * (M F₁ F₀' : ℝ)) = (gramInnerTwistedEvenK h m Φ F₀.1 F₀'.1 : ℝ) := fun F₀ F₀' => by
    unfold gramInnerTwistedEvenK M; rw [Int.cast_sum]
    refine Finset.sum_congr rfl (fun F₁ _ => ?_)
    rw [signZ2_add]; push_cast; ring
  simp_rw [hinner_eq]; rw [← Finset.sum_product']
  set Pbad := (G₀ ×ˢ G₀).filter (fun p => HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)
  set Pgood := (G₀ ×ˢ G₀).filter (fun p => ¬ HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)
  have hsplit_sum : (∑ p ∈ G₀ ×ˢ G₀, (gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ)) =
      (∑ p ∈ Pbad, (gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ)) +
      (∑ p ∈ Pgood, (gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ)) :=
    (Finset.sum_filter_add_sum_filter_not (G₀ ×ˢ G₀) _ _).symm
  rw [hsplit_sum, add_div]
  have hbad_le : (∑ p ∈ Pbad, (gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ)) /
      ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ m) ^ 2) ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by
    have hsum_le : (∑ p ∈ Pbad, (gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ)) ≤
        (Pbad.card : ℝ) * (qK K : ℝ) ^ m := by
      calc _ ≤ ∑ p ∈ Pbad, |(gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ)| :=
            Finset.sum_le_sum (fun p _ => le_abs_self _)
        _ ≤ ∑ _p ∈ Pbad, (qK K : ℝ) ^ m := Finset.sum_le_sum (fun p _ => by
            have h1 : |gramInnerTwistedEvenK h m Φ p.1.1 p.2.1| ≤ (qK K : ℤ) ^ m := by
              unfold gramInnerTwistedEvenK
              calc _ ≤ ∑ _F₁ : Polynomial.degreeLT K m, (1 : ℤ) :=
                    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun F₁ _ => by
                      rw [abs_mul, abs_mul, abs_signZ2, mul_one]
                      have ha := abs_prod_muK_le_one_30d (fun j => p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
                      have hb := abs_prod_muK_le_one_30d (fun j => p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
                      nlinarith [abs_nonneg (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)),
                        abs_nonneg (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j))]))
                _ = (qK K : ℤ) ^ m := by simp [card_degreeLTK]
            rw [← Int.cast_abs]; exact_mod_cast h1)
        _ = (Pbad.card : ℝ) * (qK K : ℝ) ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
    have hPsub : Pbad ⊆ (Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).filter
        (fun p => HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1) := fun p hp =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2⟩
    have hcard_le : (Pbad.card : ℝ) / ((qK K : ℝ) ^ m) ^ 2 ≤
        2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) := by
      calc (Pbad.card : ℝ) / ((qK K : ℝ) ^ m) ^ 2
          ≤ ((((Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).filter
              (fun p => HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)).card : ℝ)) /
              ((qK K : ℝ) ^ m) ^ 2 :=
            div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hPsub) (by positivity)
        _ ≤ 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) :=
            card_badCrossGcd_even_le (fun j => lt_of_le_of_lt (splitK_deg_le_shiftMaxDegK h j).1 hmH)
    have hqstep : 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by
      have hq1 : 1 / (qK K : ℝ) ^ (D_cr + 1) ≤ 1 / (m : ℝ) ^ 4 := by
        refine le_trans ?_ hqDcr
        rw [zpow_neg, zpow_natCast, one_div]
        exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (Nat.le_succ D_cr))
      calc 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1)
          = 2 * (L : ℝ) ^ 2 * (1 / (qK K : ℝ) ^ (D_cr + 1)) := by ring
        _ ≤ 2 * (L : ℝ) ^ 2 * (1 / (m : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hq1 (by positivity)
        _ = 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by ring
    calc _ ≤ ((Pbad.card : ℝ) * (qK K : ℝ) ^ m) / ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ m) ^ 2) :=
          div_le_div_of_nonneg_right hsum_le (by positivity)
      _ = (Pbad.card : ℝ) / ((qK K : ℝ) ^ m) ^ 2 := by field_simp [hqpos.ne']
      _ ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := hcard_le.trans hqstep
  have hgood_le : (∑ p ∈ Pgood, (gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ)) /
      ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ m) ^ 2) ≤ vdcPowConst (4 * L + D) L (2 * L) / (m : ℝ) ^ 4 := by
    have hterm : ∀ p ∈ Pgood, (gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ) ≤
        (vdcPowConst (4 * L + D) L (2 * L) / (m : ℝ) ^ 4) * (qK K : ℝ) ^ m := fun p hp => by
      obtain ⟨hpmem, hncr⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpmem
      have hg1 : ¬ isBadColEvenK h m j₂ K_gap hstar D₀ p.1.1 := fun hb =>
        (Finset.mem_sdiff.mp hp1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      have hg2 : ¬ isBadColEvenK h m j₂ K_gap hstar D₀ p.2.1 := fun hb =>
        (Finset.mem_sdiff.mp hp2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      have havg := good_pair_gramInnerTwistedEvenK_anfD_le_pow hD hinj hL hm49 hmH hK1 hjK hKm hE hR_sum hpack_fit
        hqj2 hqK hW16 hqmb16 hg1 hg2 hncr hΦ
      rw [div_le_iff₀ (by positivity)] at havg
      exact (le_abs_self _).trans havg
    have hPcard : (Pgood.card : ℝ) ≤ ((qK K : ℝ) ^ m) ^ 2 := by
      have h1 : Pgood.card ≤ (Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).card :=
        Finset.card_le_univ Pgood
      rw [Finset.card_univ, Fintype.card_prod, card_monicDegK, ← sq] at h1; exact_mod_cast h1
    have hCnn : 0 ≤ vdcPowConst (4 * L + D) L (2 * L) / (m : ℝ) ^ 4 := by
      unfold vdcPowConst vdcTailConst vdcWalshConst; positivity
    calc _ ≤ (∑ _p ∈ Pgood, (vdcPowConst (4 * L + D) L (2 * L) / (m : ℝ) ^ 4) * (qK K : ℝ) ^ m) /
            ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ m) ^ 2) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum hterm) (by positivity)
      _ = ((Pgood.card : ℝ) / ((qK K : ℝ) ^ m) ^ 2) * (vdcPowConst (4 * L + D) L (2 * L) / (m : ℝ) ^ 4) := by
          rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hqpos.ne']
      _ ≤ 1 * (vdcPowConst (4 * L + D) L (2 * L) / (m : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hPcard) hCnn
      _ = vdcPowConst (4 * L + D) L (2 * L) / (m : ℝ) ^ 4 := one_mul _
  calc _ ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 + vdcPowConst (4 * L + D) L (2 * L) / (m : ℝ) ^ 4 := by
        exact add_le_add hbad_le hgood_le
    _ = (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L + D) L (2 * L)) / (m : ℝ) ^ 4 := by ring

private noncomputable def oddLeadingUnitK_30d (m : ℕ) (F₀ : Polynomial.degreeLT K (m + 1)) : Kˣ :=
  if h0 : F₀.1 = 0 then 1 else Units.mk0 F₀.1.leadingCoeff (Polynomial.leadingCoeff_ne_zero.mpr h0)

/-- **Phase-twisted odd-degree Gram `L²` bound** for arbitrary `ANFDegreeLeK D Φ` (`1 ≤ D`). -/
theorem gram_l2_twisted_odd_anfD_le_pow {L D E₂ m κ₀ j₂ K_gap D_cr hstar D₀ : ℕ}
    (hD : 1 ≤ D) {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hκ1 : 1 ≤ κ₀) (hm_box48 : 48 + 2 * κ₀ ≤ m)
    (hmH : shiftMaxDegK h + 2 * κ₀ ≤ m)
    (hK1 : 1 ≤ K_gap) (hjK : j₂ ≤ K_gap) (hKm : 2 * κ₀ + K_gap ≤ m)
    (hE : 2 * 4 * 2 ^ (3 * (4 * L + D) + 1) + 1 ≤ E₂)
    (hR_sum : 1 + (tdualBadShiftPolyK h).natDegree + L ^ 2 * D_cr + 2 * L * hstar + 2 * L * D₀ ≤
      (m - 2 * κ₀) / 6)
    (hpack_fit : (4 * L + 1) * (2 * κ₀ + j₂) ≤ m)
    (hqj2 : (qK K : ℝ) ^ (-(j₂ : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    (hqDcr : (qK K : ℝ) ^ (-(D_cr : ℤ)) ≤ 1 / (m : ℝ) ^ 4)
    (hW16 : ((2 : ℝ) ^ (3 * (4 * L + D) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₂)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E₂ : ℤ)))
    {Φ : K[X] → ZMod 2} (hΦ : ANFDegreeLeK D Φ) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    letI : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
    let S₁ : Finset (MonicDegK K m) := Finset.univ
    let S₀ : Finset (Polynomial.degreeLT K (m + 1)) := Finset.univ
    let E₀ := S₀.filter (fun F₀ => isBadColOddK h m κ₀ j₂ K_gap hstar D₀ F₀.1)
    let M : MonicDegK K m → Polynomial.degreeLT K (m + 1) → ℤ :=
      fun F₁ F₀ => (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
        signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))
    (∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      ((qK K - 1 : ℕ) : ℝ) ^ 2 * (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L + D) L (2 * L)) / (m : ℝ) ^ 4 := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  intro S₁ S₀ E₀ M
  have hqpos : (0 : ℝ) < (qK K : ℝ) := by exact_mod_cast qK_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by
    exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  have hcs := leading_coeff_units_l2_cs_le (K := K) S₁ S₀ (S₀ \ E₀) (oddLeadingUnitK_30d m) M
  have hslice : ∀ c : Kˣ,
      (∑ F₁ ∈ S₁, (∑ F₀ ∈ (S₀ \ E₀).filter (fun y => oddLeadingUnitK_30d m y = c), (M F₁ F₀ : ℝ)) ^ 2) /
        ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L + D) L (2 * L)) / (m : ℝ) ^ 4 := fun c => by
    set Gc := (S₀ \ E₀).filter (fun y => oddLeadingUnitK_30d m y = c)
    have hS₁card : (S₁.card : ℝ) = (qK K : ℝ) ^ m := by
      dsimp only [S₁]; rw [Finset.card_univ, card_monicDegK]; push_cast; rfl
    have hS₀card : (S₀.card : ℝ) = (qK K : ℝ) ^ (m + 1) := by
      dsimp only [S₀]; rw [Finset.card_univ, card_degreeLTK]; push_cast; rfl
    rw [gram_l2_expand_eq S₁ Gc M, hS₁card, hS₀card]
    have hinner_eq : ∀ F₀ F₀' : Polynomial.degreeLT K (m + 1),
        (∑ F₁ ∈ S₁, (M F₁ F₀ : ℝ) * (M F₁ F₀' : ℝ)) = (gramInnerTwistedOddK h m Φ F₀.1 F₀'.1 : ℝ) := fun F₀ F₀' => by
      unfold gramInnerTwistedOddK M; rw [Int.cast_sum]
      refine Finset.sum_congr rfl (fun F₁ _ => ?_)
      rw [signZ2_add]; push_cast; ring
    simp_rw [hinner_eq]; rw [← Finset.sum_product']
    set Pbad := (Gc ×ˢ Gc).filter (fun p => HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)
    set Pgood := (Gc ×ˢ Gc).filter (fun p => ¬ HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)
    have hsplit_sum : (∑ p ∈ Gc ×ˢ Gc, (gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ)) =
        (∑ p ∈ Pbad, (gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ)) +
        (∑ p ∈ Pgood, (gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ)) :=
      (Finset.sum_filter_add_sum_filter_not (Gc ×ˢ Gc) _ _).symm
    rw [hsplit_sum, add_div]
    have hgood_ne_shift : ∀ F₀ : Polynomial.degreeLT K (m + 1),
        ¬ isBadColOddK h m κ₀ j₂ K_gap hstar D₀ F₀.1 → ∀ a : Fin L, F₀.1 + split0K (h a) ≠ 0 :=
      fun F₀ hg a => by
        unfold isBadColOddK at hg; push Not at hg
        have hdeg := hg.1.2; have hu := (splitK_deg_le_shiftMaxDegK h a).1
        have hnd := (add_leadingCoeff_and_natDegree_eq (F₀ := F₀.1) (u := split0K (h a)) (by omega)).2
        intro h0; rw [h0, Polynomial.natDegree_zero] at hnd; omega
    have hbad_le : (∑ p ∈ Pbad, (gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ)) /
        ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ (m + 1)) ^ 2) ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by
      have hsum_le : (∑ p ∈ Pbad, (gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ)) ≤
          (Pbad.card : ℝ) * (qK K : ℝ) ^ m := by
        calc _ ≤ ∑ p ∈ Pbad, |(gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ)| :=
              Finset.sum_le_sum (fun p _ => le_abs_self _)
          _ ≤ ∑ _p ∈ Pbad, (qK K : ℝ) ^ m := Finset.sum_le_sum (fun p _ => by
              have h1 : |gramInnerTwistedOddK h m Φ p.1.1 p.2.1| ≤ (qK K : ℤ) ^ m := by
                unfold gramInnerTwistedOddK
                calc _ ≤ ∑ _F₁ : MonicDegK K m, (1 : ℤ) :=
                      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun F₁ _ => by
                        rw [abs_mul, abs_mul, abs_signZ2, mul_one]
                        have ha := abs_prod_muK_le_one_30d (fun j => p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
                        have hb := abs_prod_muK_le_one_30d (fun j => p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)
                        nlinarith [abs_nonneg (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)),
                          abs_nonneg (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j))]))
                  _ = (qK K : ℤ) ^ m := by simp [card_monicDegK]
              rw [← Int.cast_abs]; exact_mod_cast h1)
          _ = (Pbad.card : ℝ) * (qK K : ℝ) ^ m := by rw [Finset.sum_const, nsmul_eq_mul]
      have hPsub : Pbad ⊆ (Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).filter
          (fun p => (∀ a : Fin L, p.1.1 + split0K (h a) ≠ 0 ∧ p.2.1 + split0K (h a) ≠ 0) ∧
            HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1) := by
        intro p hp; obtain ⟨hpm, hcr⟩ := Finset.mem_filter.mp hp; obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpm
        have hg1 : ¬ isBadColOddK h m κ₀ j₂ K_gap hstar D₀ p.1.1 := fun hb =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        have hg2 : ¬ isBadColOddK h m κ₀ j₂ K_gap hstar D₀ p.2.1 := fun hb =>
          (Finset.mem_sdiff.mp (Finset.mem_filter.mp h2).1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a =>
          ⟨hgood_ne_shift p.1 hg1 a, hgood_ne_shift p.2 hg2 a⟩, hcr⟩
      have hcard_le : (Pbad.card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2 ≤
          2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) := by
        calc (Pbad.card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2
            ≤ ((((Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).filter
                (fun p => (∀ a : Fin L, p.1.1 + split0K (h a) ≠ 0 ∧ p.2.1 + split0K (h a) ≠ 0) ∧
                  HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)).card : ℝ)) /
                ((qK K : ℝ) ^ (m + 1)) ^ 2 :=
              div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hPsub) (by positivity)
          _ ≤ 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) :=
              card_badCrossGcd_odd_le (fun j => by have := (splitK_deg_le_shiftMaxDegK h j).1; omega)
      have hqstep : 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by
        have hq1 : 1 / (qK K : ℝ) ^ (D_cr + 1) ≤ 1 / (m : ℝ) ^ 4 := by
          refine le_trans ?_ hqDcr
          rw [zpow_neg, zpow_natCast, one_div]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (Nat.le_succ D_cr))
        calc 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1)
            = 2 * (L : ℝ) ^ 2 * (1 / (qK K : ℝ) ^ (D_cr + 1)) := by ring
          _ ≤ 2 * (L : ℝ) ^ 2 * (1 / (m : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hq1 (by positivity)
          _ = 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := by ring
      calc _ ≤ ((Pbad.card : ℝ) * (qK K : ℝ) ^ m) / ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ (m + 1)) ^ 2) :=
            div_le_div_of_nonneg_right hsum_le (by positivity)
        _ = (Pbad.card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2 := by field_simp [hqpos.ne']
        _ ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 := hcard_le.trans hqstep
    have hgood_le : (∑ p ∈ Pgood, (gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ)) /
        ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ (m + 1)) ^ 2) ≤ vdcPowConst (4 * L + D) L (2 * L) / (m : ℝ) ^ 4 := by
      have hterm : ∀ p ∈ Pgood, (gramInnerTwistedOddK h m Φ p.1.1 p.2.1 : ℝ) ≤
          (vdcPowConst (4 * L + D) L (2 * L) / (m : ℝ) ^ 4) * (qK K : ℝ) ^ m := fun p hp => by
        obtain ⟨hpmem, hncr⟩ := Finset.mem_filter.mp hp; obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpmem
        obtain ⟨hp1G, hlc1⟩ := Finset.mem_filter.mp hp1; obtain ⟨hp2G, hlc2⟩ := Finset.mem_filter.mp hp2
        have hg1 : ¬ isBadColOddK h m κ₀ j₂ K_gap hstar D₀ p.1.1 := fun hb =>
          (Finset.mem_sdiff.mp hp1G).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        have hg2 : ¬ isBadColOddK h m κ₀ j₂ K_gap hstar D₀ p.2.1 := fun hb =>
          (Finset.mem_sdiff.mp hp2G).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
        have hne1 : p.1.1 ≠ 0 := by unfold isBadColOddK at hg1; push Not at hg1; exact hg1.1.1
        have hne2 : p.2.1 ≠ 0 := by unfold isBadColOddK at hg2; push Not at hg2; exact hg2.1.1
        have hlc1' : p.1.1.leadingCoeff = (c : K) := by
          have := congrArg Units.val hlc1
          simp only [oddLeadingUnitK_30d, dite_eq_right hne1, Units.val_mk0] at this; exact this
        have hlc2' : p.2.1.leadingCoeff = (c : K) := by
          have := congrArg Units.val hlc2
          simp only [oddLeadingUnitK_30d, dite_eq_right hne2, Units.val_mk0] at this; exact this
        have havg := good_pair_gramInnerTwistedOddK_anfD_le_pow hD hinj hL hκ1 hm_box48 hmH hK1 hjK hKm hE hR_sum
          hpack_fit hqj2 hqK hW16 hqmb16 c hlc1' hlc2' hg1 hg2 hncr hΦ
        rw [div_le_iff₀ (by positivity)] at havg; exact (le_abs_self _).trans havg
      have hPcard : (Pgood.card : ℝ) ≤ ((qK K : ℝ) ^ (m + 1)) ^ 2 := by
        have h1 : Pgood.card ≤
            (Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).card :=
          Finset.card_le_univ Pgood
        rw [Finset.card_univ, Fintype.card_prod, card_degreeLTK, ← sq] at h1; exact_mod_cast h1
      have hCnn : 0 ≤ vdcPowConst (4 * L + D) L (2 * L) / (m : ℝ) ^ 4 := by
        unfold vdcPowConst vdcTailConst vdcWalshConst; positivity
      calc _ ≤ (∑ _p ∈ Pgood, (vdcPowConst (4 * L + D) L (2 * L) / (m : ℝ) ^ 4) * (qK K : ℝ) ^ m) /
              ((qK K : ℝ) ^ m * ((qK K : ℝ) ^ (m + 1)) ^ 2) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hterm) (by positivity)
        _ = ((Pgood.card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2) * (vdcPowConst (4 * L + D) L (2 * L) / (m : ℝ) ^ 4) := by
            rw [Finset.sum_const, nsmul_eq_mul]; field_simp [hqpos.ne']
        _ ≤ 1 * (vdcPowConst (4 * L + D) L (2 * L) / (m : ℝ) ^ 4) :=
            mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr hPcard) hCnn
        _ = vdcPowConst (4 * L + D) L (2 * L) / (m : ℝ) ^ 4 := one_mul _
    calc _ ≤ 2 * (L : ℝ) ^ 2 / (m : ℝ) ^ 4 + vdcPowConst (4 * L + D) L (2 * L) / (m : ℝ) ^ 4 := by
          exact add_le_add hbad_le hgood_le
      _ = (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L + D) L (2 * L)) / (m : ℝ) ^ 4 := by ring
  calc _ ≤ ((qK K - 1 : ℕ) : ℝ) * ∑ c : Kˣ,
          (∑ F₁ ∈ S₁, (∑ F₀ ∈ (S₀ \ E₀).filter (fun y => oddLeadingUnitK_30d m y = c), (M F₁ F₀ : ℝ)) ^ 2) /
            ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) := hcs
    _ ≤ ((qK K - 1 : ℕ) : ℝ) * ∑ _c : Kˣ,
          (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L + D) L (2 * L)) / (m : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun c _ => hslice c)) (Nat.cast_nonneg _)
    _ = ((qK K - 1 : ℕ) : ℝ) ^ 2 * (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L + D) L (2 * L)) / (m : ℝ) ^ 4 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_units, nsmul_eq_mul]
        change ((qK K - 1 : ℕ) : ℝ) * (((qK K - 1 : ℕ) : ℝ) * _) = _; ring

end GeneralChar2Field

end GoldbachF2tExp2GowersAux.Part30d
