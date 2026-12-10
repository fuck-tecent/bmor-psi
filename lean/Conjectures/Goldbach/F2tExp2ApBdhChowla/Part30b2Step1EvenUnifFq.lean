import Conjectures.Goldbach.F2tExp2ApBdhChowla.Part30b1Step1OddUnifFq

-- Ported from Char2Chowla.Part30bUniformMovingShiftFq (§3b).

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

/-! ### §3b. Step 1 Even (`n = 2m`): Per-Fibre `c_v` via `TDualFibreSplitDataK` (`isTdiv = true`) -/

/-- Additive map `x ↦ (X * frobNormMapK x) ^ 2` for Step-1 even sub-box pullback. -/
private noncomputable def step1EvenFrobSqHom : (K[X] × K[X]) →+ K[X] where
  toFun x := (Polynomial.X * frobNormMapK x) ^ 2
  map_zero' := by simp [frobNormMapK_zero]
  map_add' x y := by rw [frobNormMapK_add, mul_add, CharTwo.add_sq]

omit [Fintype K] in
private theorem quad_step1_even_pullback_anf2 {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ)
    (F₀_base F₁ : K[X]) :
    ANFDegreeLeK 2 (fun x : K[X] × K[X] =>
      Φ ((F₀_base + Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁ ^ 2)) := by
  have hcomp := anf_comp_addHom (step1EvenFrobSqHom (K := K))
    (anf_comp_add_const ((hasANFDegLeTwoK_iff_anfDegreeLeK Φ).mp hΦ) (F₀_base ^ 2 + Polynomial.X * F₁ ^ 2))
  have heq : (fun x : K[X] × K[X] =>
      Φ (step1EvenFrobSqHom x + (F₀_base ^ 2 + Polynomial.X * F₁ ^ 2))) =
      (fun x : K[X] × K[X] =>
        Φ ((F₀_base + Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁ ^ 2)) := by
    funext x; congr 1
    dsimp only [step1EvenFrobSqHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [CharTwo.add_sq]; ring
  rwa [← heq]

/-- Shift-uniform admissible split for Step 1 Even (`n = 2m`): uses per-fibre `monicizePolyK (F₁ + v)`
and forces `X ∣ R` (so it plugs directly into `Part30a.subBoxTwistedSumK_tdual_avg_le` with `isTdiv = true`),
with **zero** `badShiftPolyK` absorbed into `R`. -/
structure UnifStep1EvenSplitK {L : ℕ} (h : Fin L → K[X]) (F₁ : K[X]) (m_box j₀ : ℕ) where
  R : K[X]
  Bs : List K[X]
  Qstar : K[X]
  hRm : R.Monic
  hXR : Polynomial.X ∣ R
  hRdeg : 2 * R.natDegree + 2 ≤ m_box
  hbadR : ∀ v ∈ fibreShiftsK h, ∀ P ∈ irredSuppK (sqfreePartK (monicizePolyK (F₁ + v))),
    P ∣ badShiftPolyK h → P ∣ R
  hsqfR : ∀ v ∈ fibreShiftsK h, sqfullPartK (monicizePolyK (F₁ + v)) ∣ R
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
  hcover : ∀ v ∈ fibreShiftsK h, ∀ P ∈ irredSuppK (sqfreePartK (monicizePolyK (F₁ + v))),
    P ∣ R ∨ P ∣ Bs.prod ∨ P ∣ Qstar
  hsub : ∀ P ∈ irredSuppK (Bs.prod * Qstar),
    ∃ v ∈ fibreShiftsK h, P ∈ irredSuppK (sqfreePartK (monicizePolyK (F₁ + v)))

/-- Abstract numeric VdC RHS for `UnifStep1EvenSplitK`. -/
noncomputable def unifStep1EvenVdCRhsK {L : ℕ} {h : Fin L → K[X]} {F₁ : K[X]} {m_box j₀ : ℕ}
    (S : UnifStep1EvenSplitK h F₁ m_box j₀) : ℝ :=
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

private noncomputable def step1EvenMultiFibreRK {L : ℕ} (h : Fin L → K[X]) (F₁ F₀_base R : K[X])
    (x : K[X] × K[X]) : ℤ :=
  ∏ v ∈ fibreShiftsK h,
    let c := (F₁ + v).leadingCoeff
    let M := monicizePolyK (F₁ + v)
    let γ := sqrtK c⁻¹
    let c_aff := tdualCaffK c F₀_base true
    (∏ u ∈ uShiftsAtK h v,
      chiSingleHcanK M (tdualShiftK c true u) (tdualAffineK γ true c_aff x)) *
    (∏ P ∈ (irredSuppK (sqfreePartK M)).filter (fun P => P ∣ R),
      chiMultiPK_tdual γ true c_aff M ((uShiftsAtK h v).image (tdualShiftK c true)) P x)

private theorem abs_step1EvenMultiFibreRK_le_one {L : ℕ} (h : Fin L → K[X]) (F₁ F₀_base R : K[X])
    (x : K[X] × K[X]) : |step1EvenMultiFibreRK h F₁ F₀_base R x| ≤ 1 := by
  unfold step1EvenMultiFibreRK; dsimp only
  refine abs_finset_prod_le_one_int_30b (fibreShiftsK h) _ (fun v _ => ?_)
  rw [abs_mul]
  exact (mul_le_mul
    (abs_finset_prod_le_one_int_30b _ _ (fun _ _ => abs_chiSingleHcanK_le_one _ _ _))
    (abs_finset_prod_le_one_int_30b _ _ (fun _ _ => abs_chiMultiPK_tdual_le_one _ _ _ _ _ _ _))
    (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

private theorem step1EvenMultiFibreRK_inv {L : ℕ} {h : Fin L → K[X]} {F₁ F₀_base R : K[X]}
    (hsqfR : ∀ v ∈ fibreShiftsK h, sqfullPartK (monicizePolyK (F₁ + v)) ∣ R)
    (x : K[X] × K[X]) (t₁ t₂ : K[X]) :
    step1EvenMultiFibreRK h F₁ F₀_base R (x.1 + R * t₁, x.2 + R * t₂) =
      step1EvenMultiFibreRK h F₁ F₀_base R x := by
  unfold step1EvenMultiFibreRK; dsimp only
  refine Finset.prod_congr rfl (fun v hv => congrArg₂ (· * ·)
    (Finset.prod_congr rfl (fun u _ => by
      rw [tdualAffineK_add_smul]
      exact chiSingleHcanK_periodic (hsqfR v hv) _ (_, _) (dvd_mul_right R _) (dvd_mul_right R _)))
    (Finset.prod_congr rfl (fun P hP => by
      have hPR : P ∣ R := (Finset.mem_filter.mp hP).2
      have hPmon : P.Monic := monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1
      unfold chiMultiPK_tdual
      exact comp_tdualAffineK_inv_of_periodic_of_dvd hPmon hPR _ _ _ _
        (fun y => chiMultiPK_modByMonic _ _ hPmon y) x t₁ t₂)))

/-- Single-factor CRT split for Step 1 Even on `F₀(x) = F₀_base + X * frobNormMapK x`, allowing
distinct leading coefficients `c_v = lc(F₁ + v)` and degree drops `κ_v ≤ κ₀`, with `u.natDegree < m`. -/
private theorem step1_even_single_crt_K {m κ₀ : ℕ} (_hκ1 : 1 ≤ κ₀) (h2κ : 2 * κ₀ < m)
    {F₀_base G u : K[X]} (hF0m : F₀_base.Monic) (hF0d : F₀_base.natDegree = m)
    (hGne : G ≠ 0) (hGge : m - κ₀ ≤ G.natDegree) (hGlt : G.natDegree < m)
    (hud : u.natDegree < m)
    {x : K[X] × K[X]} (hx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 2 * κ₀)) :
    let c := G.leadingCoeff
    let M := monicizePolyK G
    let y := tdualAffineK (sqrtK c⁻¹) true (tdualCaffK c F₀_base true) x
    let w := tdualShiftK c true u
    muK ((F₀_base + Polynomial.X * frobNormMapK x + u) ^ 2 + Polynomial.X * G ^ 2) =
      evenInfSignK (F₀_base + u) G * chiSingleHcanK M w y *
        ∏ P ∈ irredSuppK (sqfreePartK M), chiMultiPK M {w} P y := by
  set c := G.leadingCoeff
  set M := monicizePolyK G
  set y := tdualAffineK (sqrtK c⁻¹) true (tdualCaffK c F₀_base true) x
  set w := tdualShiftK c true u
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hGne
  have hcinv : c⁻¹ ≠ 0 := inv_ne_zero hc
  have hcinv2 : c⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 hcinv
  have hMm : M.Monic := monicizePolyK_monic hGne
  have hMd : M.natDegree = G.natDegree := monicizePolyK_natDegree hGne
  have hG_eq : G = Polynomial.C c * M := by
    dsimp only [M]; unfold monicizePolyK
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  have hF0u_lt : u.degree < F₀_base.degree := by
    rw [Polynomial.degree_eq_natDegree hF0m.ne_zero, hF0d]
    exact lt_of_le_of_lt Polynomial.degree_le_natDegree (WithBot.coe_lt_coe.mpr hud)
  have hF0um : (F₀_base + u).Monic := hF0m.add_of_left hF0u_lt
  have hF0ud : (F₀_base + u).natDegree = m := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt (by rw [hF0d]; exact hud), hF0d]
  set δ := Polynomial.X * frobNormMapK x
  have hδ_deg : δ.natDegree ≤ m - 2 * κ₀ := by
    by_cases h0 : frobNormMapK x = 0
    · dsimp only [δ]; rw [h0, mul_zero, Polynomial.natDegree_zero]; omega
    · dsimp only [δ]; rw [Polynomial.natDegree_mul Polynomial.X_ne_zero h0, Polynomial.natDegree_X]
      have := natDegree_lt_of_mem_degreeLTK hx h0; omega
  have hpb : frobNormMapK y + w = Polynomial.C c⁻¹ * ((F₀_base + u) + δ) := by
    have h1 := frobNormMapK_tdualAffineK_add_shift c F₀_base u true x
    rw [ite_eq_left rfl] at h1
    dsimp only [y, w, δ]; rw [h1]; ring
  have hmu_eq : muK ((F₀_base + Polynomial.X * frobNormMapK x + u) ^ 2 + Polynomial.X * G ^ 2) =
      muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) := by
    rw [← muK_C_mul hcinv2 ((F₀_base + Polynomial.X * frobNormMapK x + u) ^ 2 + Polynomial.X * G ^ 2)]
    congr 1; rw [hpb, mul_pow, Polynomial.C_pow]
    dsimp only [M, δ, c]; unfold monicizePolyK
    rw [mul_pow]; ring
  rw [hmu_eq]
  exact single_crt_split_of_sign_K hMm y _ (fun W hcop hW => by
    have hcop' : IsCoprime ((F₀_base + u) + δ) M := by
      have hsc : (F₀_base + u) + δ = Polynomial.C c * (frobNormMapK y + w) := by
        rw [hpb, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
      rw [hsc]; exact (isCoprime_C_of_ne_zero hc).mul_left hcop
    rw [← hmu_eq, show F₀_base + Polynomial.X * frobNormMapK x + u = (F₀_base + u) + δ by dsimp only [δ]; ring]
    rw [hpb] at hW ⊢
    exact muK_frob_single_even hF0um hF0ud hc hMm hMd hG_eq (by omega) (by omega) hcop' hW)

/-- **Step 1 Even Shift-Uniform Phase-Twisted Sub-Box VdC Bound**:
uses `sum_monicDegK_eq_sum_top_const_subBoxK` and `Part30a.subBoxTwistedSumK_tdual_avg_le` (`isTdiv = true`). -/
theorem even_unif_twisted_avg_le_vdc {L : ℕ} {h : Fin L → K[X]} (hinj : Function.Injective h)
    {m κ₀ j₀ : ℕ} (hκ1 : 1 ≤ κ₀) (h2κ : 2 * κ₀ < m)
    (hdeg : ∀ j : Fin L, (split0K (h j)).natDegree < m ∧ (split1K (h j)).natDegree < m)
    {F₁ : Polynomial.degreeLT K m}
    (hF1_good : ∀ v ∈ fibreShiftsK h, F₁.1 + v ≠ 0 ∧ m - κ₀ ≤ (F₁.1 + v).natDegree)
    (S : UnifStep1EvenSplitK h F₁.1 (m - 2 * κ₀) j₀)
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    (|evenPhaseFibreSumK h m Φ F₁.1| : ℝ) / (qK K : ℝ) ^ m ≤ unifStep1EvenVdCRhsK S := by
  let _ : Fintype (MonicDegK K (2 * κ₀ - 1)) := fintypeMonicDegK K (2 * κ₀ - 1)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  let m_box := m - 2 * κ₀
  set α := (m_box + 1) / 2; set β := m_box / 2
  have hαβ : α + β = m_box := by dsimp only [α, β]; omega
  have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  have hF1v_lt : ∀ v ∈ fibreShiftsK h, (F₁.1 + v).natDegree < m := fun v hv => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact natDegree_lt_of_mem_degreeLTK
      (Submodule.add_mem _ F₁.2 (mem_degreeLTK_of_natDegree_lt (hdeg j).2)) (hF1_good _ hv).1
  have hBpm : S.Bs.prod.Monic := list_prod_monic_30b S.hBs_mon
  have hcop_all : IsCoprime (S.Bs.prod * S.Qstar) S.R := (list_prod_isCoprime_30b S.hBsR).mul_left S.hQR
  have hPnb_of_mem : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar), ¬ (P ∣ badShiftPolyK h) := by
    intro P hP hd
    obtain ⟨v, hv, hPmem⟩ := S.hsub P hP
    have hPpr := prime_of_mem_irredSuppK hP
    have hPdvd := ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mp hP).2.2
    exact hPpr.not_isUnit (hcop_all.isUnit_of_dvd' hPdvd (S.hbadR v hv P hPmem hd))
  have hv_uniq : ∀ P, ¬ (P ∣ badShiftPolyK h) → ∀ v₁ ∈ fibreShiftsK h, ∀ v₂ ∈ fibreShiftsK h,
      P ∣ F₁.1 + v₁ → P ∣ F₁.1 + v₂ → v₁ = v₂ := fun P hPnb v₁ hv₁ v₂ hv₂ h1 h2 => by
    by_contra hne
    have hsum : v₁ + v₂ = (F₁.1 + v₁) + (F₁.1 + v₂) := by
      calc v₁ + v₂ = (F₁.1 + F₁.1) + (v₁ + v₂) := by rw [add_self_polyK, zero_add]
        _ = _ := by ring
    exact hPnb (dvd_trans (hsum ▸ dvd_add h1 h2) (dvd_badShiftPolyK_of_ne_fibre hv₁ hv₂ hne))
  let vOf : K[X] → K[X] := fun P =>
    if hex : ∃ v ∈ fibreShiftsK h, P ∈ irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v)))
    then Classical.choose hex else 0
  have hdisj : ∀ v₁ ∈ fibreShiftsK h, ∀ v₂ ∈ fibreShiftsK h, v₁ ≠ v₂ →
      Disjoint ((irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v₁)))).filter (fun P => ¬ (P ∣ S.R)))
               ((irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v₂)))).filter (fun P => ¬ (P ∣ S.R))) := by
    intro v₁ hv₁ v₂ hv₂ hne; rw [Finset.disjoint_left]; intro P h1 h2
    have hP1 := Finset.mem_filter.mp h1; have hP2 := Finset.mem_filter.mp h2
    have hPpr := prime_of_mem_irredSuppK hP1.1; have hPmon := monic_of_mem_irredSuppK hP1.1
    have hM1 := monicizePolyK_monic (hF1_good v₁ hv₁).1
    have hM2 := monicizePolyK_monic (hF1_good v₂ hv₂).1
    have hd1 : P ∣ F₁.1 + v₁ := (monicizePolyK_dvd_iff (hF1_good v₁ hv₁).1).mp
      ((dvd_iff_multK_pos hPmon hPpr hM1.ne_zero).mpr (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp hP1.1).1))
    have hd2 : P ∣ F₁.1 + v₂ := (monicizePolyK_dvd_iff (hF1_good v₂ hv₂).1).mp
      ((dvd_iff_multK_pos hPmon hPpr hM2.ne_zero).mpr (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp hP2.1).1))
    exact hne (hv_uniq P (fun hdb => hP1.2 (S.hbadR v₁ hv₁ P hP1.1 hdb)) v₁ hv₁ v₂ hv₂ hd1 hd2)
  have hunion : (fibreShiftsK h).biUnion (fun v =>
      (irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v)))).filter (fun P => ¬ (P ∣ S.R))) =
      irredSuppK (S.Bs.prod * S.Qstar) := by
    ext P; simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨v, hv, hPmem, hPnr⟩
      have hdvd : P ∣ S.Bs.prod * S.Qstar := by
        rcases S.hcover v hv P hPmem with hR' | hB' | hQ'
        · exact absurd hR' hPnr
        · exact dvd_mul_of_dvd_left hB' _
        · exact dvd_mul_of_dvd_right hQ' _
      exact (mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mpr
        ⟨monic_of_mem_irredSuppK hPmem, irreducible_of_mem_irredSuppK hPmem, hdvd⟩
    · intro hP; obtain ⟨v, hv, hPmem⟩ := S.hsub P hP
      have hPpr := prime_of_mem_irredSuppK hP
      have hPdvd := ((mem_irredSuppK_iff (hBpm.mul S.hQmon).ne_zero).mp hP).2.2
      exact ⟨v, hv, hPmem, fun hPR => hPpr.not_isUnit (hcop_all.isUnit_of_dvd' hPdvd hPR)⟩
  have hv_eq : ∀ v ∈ fibreShiftsK h, ∀ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v)))).filter
      (fun P => ¬ (P ∣ S.R)), vOf P = v := by
    intro v hv P hP; have hm := Finset.mem_filter.mp hP
    have hex : ∃ w ∈ fibreShiftsK h, P ∈ irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + w))) := ⟨v, hv, hm.1⟩
    have hspec := Classical.choose_spec hex
    rw [show vOf P = Classical.choose hex by dsimp only [vOf]; rw [dite_eq_left hex]]
    have hPpr := prime_of_mem_irredSuppK hm.1; have hPmon := monic_of_mem_irredSuppK hm.1
    exact hv_uniq P (fun hdb => hm.2 (S.hbadR v hv P hm.1 hdb)) (Classical.choose hex) hspec.1 v hv
      ((monicizePolyK_dvd_iff (hF1_good _ hspec.1).1).mp
        ((dvd_iff_multK_pos hPmon hPpr (monicizePolyK_monic (hF1_good _ hspec.1).1).ne_zero).mpr
          (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp hspec.2).1)))
      ((monicizePolyK_dvd_iff (hF1_good v hv).1).mp
        ((dvd_iff_multK_pos hPmon hPpr (monicizePolyK_monic (hF1_good v hv).1).ne_zero).mpr
          (multK_pos_of_mem_irredSuppK (mem_irredSuppK_sqfreePartK.mp hm.1).1)))
  have hpart := sum_monicDegK_eq_sum_top_const_subBoxK hκ1 h2κ
    (fun F₀ => (∏ i : Fin L, muK (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i)) *
      signZ2 (Φ (F₀ ^ 2 + Polynomial.X * F₁.1 ^ 2)))
  have hevenR : (evenPhaseFibreSumK h m Φ F₁.1 : ℝ) =
      ∑ top : MonicDegK K (2 * κ₀ - 1), ∑ a₀ : K,
        ((∑ x ∈ subBoxK α β 0,
          (∏ i : Fin L, muK (((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) +
            Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i)) *
          signZ2 (Φ (((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) +
            Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁.1 ^ 2)) : ℤ) : ℝ) := by
    unfold evenPhaseFibreSumK; rw [hpart, Int.cast_sum]
    exact Finset.sum_congr rfl (fun _ _ => Int.cast_sum _ _)
  rw [hevenR, div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ m)]
  calc _ ≤ ∑ top : MonicDegK K (2 * κ₀ - 1), ∑ a₀ : K,
          |((∑ x ∈ subBoxK α β 0,
            (∏ i : Fin L, muK (((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) +
              Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i)) *
            signZ2 (Φ (((top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀) +
              Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁.1 ^ 2)) : ℤ) : ℝ)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
    _ ≤ ∑ _top : MonicDegK K (2 * κ₀ - 1), ∑ _a₀ : K, unifStep1EvenVdCRhsK S * (qK K : ℝ) ^ m_box := by
        refine Finset.sum_le_sum (fun top _ => Finset.sum_le_sum (fun a₀ _ => ?_))
        set F₀_base := top.1 * Polynomial.X ^ (m_box + 1) + Polynomial.C a₀
        have hm_pos : 0 < m := by omega
        have hF0b_mon : F₀_base.Monic ∧ F₀_base.natDegree = m := by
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
        let compγ : K[X] → K := fun P => sqrtK (F₁.1 + vOf P).leadingCoeff⁻¹
        let compIsTdiv : K[X] → Bool := fun _ => true
        let compCaff : K[X] → K[X] × K[X] := fun P => tdualCaffK (F₁.1 + vOf P).leadingCoeff F₀_base true
        let compM : K[X] → K[X] := fun P => monicizePolyK (F₁.1 + vOf P)
        let compU : K[X] → Finset K[X] := fun P => (uShiftsAtK h (vOf P)).image (tdualShiftK (F₁.1 + vOf P).leadingCoeff true)
        have hloc : ∀ P ∈ irredSuppK (S.Bs.prod * S.Qstar),
            compγ P ≠ 0 ∧ P ∣ compM P ∧ ¬ (P ^ 2 ∣ compM P) ∧ (compU P).Nonempty ∧ (compU P).card ≤ L ∧
            (∀ w₁ ∈ compU P, ∀ w₂ ∈ compU P, w₁ ≠ w₂ → ¬ (P ∣ w₁ + w₂)) := by
          intro P hP
          have hex := S.hsub P hP
          have hspec : vOf P ∈ fibreShiftsK h ∧ P ∈ irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + vOf P))) := by
            dsimp only [vOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
          have hne := (hF1_good (vOf P) hspec.1).1
          have hc : (F₁.1 + vOf P).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
          have hcinv : (F₁.1 + vOf P).leadingCoeff⁻¹ ≠ 0 := inv_ne_zero hc
          have hMm := monicizePolyK_monic hne
          have hPpr := prime_of_mem_irredSuppK hP; have hPmon := monic_of_mem_irredSuppK hP
          have hmem := mem_irredSuppK_sqfreePartK.mp hspec.2
          refine ⟨fun h0 => hcinv ((sqrtK_eq_zero_iff _).mp h0),
            (dvd_iff_multK_pos hPmon hPpr hMm.ne_zero).mpr (multK_pos_of_mem_irredSuppK hmem.1),
            fun hsq => by
              have hm1 : multK (compM P) P = 1 := hmem.2
              have hm2 : 2 ≤ multK (compM P) P := (pow_dvd_iff_multK_le hPmon hPpr hMm.ne_zero 2).mp hsq
              omega,
            Finset.Nonempty.image (Finset.card_pos.mp (uShiftsAtK_card_pos hspec.1)) _,
            Finset.card_image_le.trans (uShiftsAtK_card_le h (vOf P)),
            fun w₁ hw₁ w₂ hw₂ hne' hd => ?_⟩
          obtain ⟨u₁, hu₁, rfl⟩ := Finset.mem_image.mp hw₁
          obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hw₂
          have hune : u₁ ≠ u₂ := fun h' => hne' (by rw [h'])
          simp only [tdualShiftK, ↓reduceIte] at hd
          rw [← mul_add] at hd
          have hdu : P ∣ u₁ + u₂ := (isCoprime_C_of_ne_zero hcinv).symm.dvd_of_dvd_mul_left hd
          exact hPnb_of_mem P hP (dvd_trans hdu (dvd_badShiftPolyK_of_ne_uShift hspec.1 hu₁ hu₂ hune))
        let ε : ℤ := ∏ v ∈ fibreShiftsK h, ∏ u ∈ uShiftsAtK h v, evenInfSignK (F₀_base + u) (F₁.1 + v)
        have hε1 : |ε| = 1 := by
          unfold ε; rw [Finset.abs_prod]
          exact Finset.prod_eq_one (fun v _ => by rw [Finset.abs_prod]; exact Finset.prod_eq_one (fun u _ => abs_evenInfSignK _ _))
        have hpt : ∀ x ∈ subBoxK α β 0,
            (∏ i : Fin L, muK ((F₀_base + Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i)) =
              ε * (step1EvenMultiFibreRK h F₁.1 F₀_base S.R x *
                (∏ r : Fin S.Bs.length, chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x) *
                chiProdK_tdual compγ compIsTdiv compCaff compM compU S.Qstar x) := by
          intro x hx
          have hfx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 2 * κ₀) := by
            have := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal x).mp hx; rwa [hαβ] at this
          rw [prod_muK_eq_prod_fibres hinj]
          have hfib_eq : ∀ v ∈ fibreShiftsK h,
              (∏ u ∈ uShiftsAtK h v, muK ((F₀_base + Polynomial.X * frobNormMapK x + u) ^ 2 + Polynomial.X * (F₁.1 + v) ^ 2)) =
              (∏ u ∈ uShiftsAtK h v, evenInfSignK (F₀_base + u) (F₁.1 + v)) *
              ((∏ u ∈ uShiftsAtK h v,
                  chiSingleHcanK (monicizePolyK (F₁.1 + v)) (tdualShiftK (F₁.1 + v).leadingCoeff true u)
                    (tdualAffineK (sqrtK (F₁.1 + v).leadingCoeff⁻¹) true (tdualCaffK (F₁.1 + v).leadingCoeff F₀_base true) x)) *
               (∏ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v)))).filter (fun P => P ∣ S.R),
                  chiMultiPK_tdual (sqrtK (F₁.1 + v).leadingCoeff⁻¹) true (tdualCaffK (F₁.1 + v).leadingCoeff F₀_base true)
                    (monicizePolyK (F₁.1 + v)) ((uShiftsAtK h v).image (tdualShiftK (F₁.1 + v).leadingCoeff true)) P x)) *
              (∏ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v)))).filter (fun P => ¬ (P ∣ S.R)),
                  chiMultiPK_tdual (sqrtK (F₁.1 + v).leadingCoeff⁻¹) true (tdualCaffK (F₁.1 + v).leadingCoeff F₀_base true)
                    (monicizePolyK (F₁.1 + v)) ((uShiftsAtK h v).image (tdualShiftK (F₁.1 + v).leadingCoeff true)) P x) := by
            intro v hv
            have hne := (hF1_good v hv).1
            have hc : (F₁.1 + v).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
            have hsingle : ∀ u ∈ uShiftsAtK h v,
                muK ((F₀_base + Polynomial.X * frobNormMapK x + u) ^ 2 + Polynomial.X * (F₁.1 + v) ^ 2) =
                evenInfSignK (F₀_base + u) (F₁.1 + v) *
                  chiSingleHcanK (monicizePolyK (F₁.1 + v)) (tdualShiftK (F₁.1 + v).leadingCoeff true u)
                    (tdualAffineK (sqrtK (F₁.1 + v).leadingCoeff⁻¹) true (tdualCaffK (F₁.1 + v).leadingCoeff F₀_base true) x) *
                  ∏ P ∈ irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v))),
                    chiMultiPK (monicizePolyK (F₁.1 + v)) {tdualShiftK (F₁.1 + v).leadingCoeff true u} P
                      (tdualAffineK (sqrtK (F₁.1 + v).leadingCoeff⁻¹) true (tdualCaffK (F₁.1 + v).leadingCoeff F₀_base true) x) := by
              intro u hu; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
              exact step1_even_single_crt_K hκ1 h2κ hF0b_mon.1 hF0b_mon.2 hne
                (hF1_good v hv).2 (hF1v_lt v hv) (hdeg j).1 hfx
            have hinj_sh : Function.Injective (tdualShiftK (F₁.1 + v).leadingCoeff true) := fun a b hab => by
              simp only [tdualShiftK, ↓reduceIte] at hab
              exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr (inv_ne_zero hc)) hab
            have hmerge : ∀ P ∈ irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v))),
                (∏ u ∈ uShiftsAtK h v,
                  chiMultiPK (monicizePolyK (F₁.1 + v)) {tdualShiftK (F₁.1 + v).leadingCoeff true u} P
                    (tdualAffineK (sqrtK (F₁.1 + v).leadingCoeff⁻¹) true (tdualCaffK (F₁.1 + v).leadingCoeff F₀_base true) x)) =
                chiMultiPK_tdual (sqrtK (F₁.1 + v).leadingCoeff⁻¹) true (tdualCaffK (F₁.1 + v).leadingCoeff F₀_base true)
                  (monicizePolyK (F₁.1 + v)) ((uShiftsAtK h v).image (tdualShiftK (F₁.1 + v).leadingCoeff true)) P x := fun P _ => by
              unfold chiMultiPK_tdual
              rw [← prod_chiMultiPK_singleton _ (Finset.Nonempty.image (Finset.card_pos.mp (uShiftsAtK_card_pos hv)) _),
                Finset.prod_image (fun a _ b _ hab => hinj_sh hab)]
            rw [Finset.prod_congr rfl hsingle, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
              Finset.prod_comm, Finset.prod_congr rfl hmerge,
              ← Finset.prod_filter_mul_prod_filter_not (irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v)))) (fun P => P ∣ S.R)]
            simp only [mul_assoc]
          have hnonR : (∏ v ∈ fibreShiftsK h,
              ∏ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v)))).filter (fun P => ¬ (P ∣ S.R)),
                chiMultiPK_tdual (sqrtK (F₁.1 + v).leadingCoeff⁻¹) true (tdualCaffK (F₁.1 + v).leadingCoeff F₀_base true)
                  (monicizePolyK (F₁.1 + v)) ((uShiftsAtK h v).image (tdualShiftK (F₁.1 + v).leadingCoeff true)) P x) =
              (∏ r : Fin S.Bs.length, chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x) *
              chiProdK_tdual compγ compIsTdiv compCaff compM compU S.Qstar x := by
            have h1 : (∏ v ∈ fibreShiftsK h,
                ∏ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v)))).filter (fun P => ¬ (P ∣ S.R)),
                  chiMultiPK_tdual (sqrtK (F₁.1 + v).leadingCoeff⁻¹) true (tdualCaffK (F₁.1 + v).leadingCoeff F₀_base true)
                    (monicizePolyK (F₁.1 + v)) ((uShiftsAtK h v).image (tdualShiftK (F₁.1 + v).leadingCoeff true)) P x) =
                chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs.prod * S.Qstar) x := by
              unfold chiProdK_tdual; rw [← hunion, Finset.prod_biUnion hdisj]
              exact Finset.prod_congr rfl (fun v hv => Finset.prod_congr rfl (fun P hP => by
                dsimp only [compγ, compIsTdiv, compCaff, compM, compU]; rw [hv_eq v hv P hP]))
            rw [h1, chiProdK_tdual_mul_30b _ _ _ _ _ hBpm.ne_zero S.hQmon.ne_zero
              (list_prod_isCoprime_30b S.hBsQ), chiProdK_tdual_list_prod_30b _ _ _ _ _ x S.hBs_mon S.hBs_pw]
            have hlist : (S.Bs.map (fun B => chiProdK_tdual compγ compIsTdiv compCaff compM compU B x)).prod =
                ∏ r : Fin S.Bs.length, chiProdK_tdual compγ compIsTdiv compCaff compM compU (S.Bs[r.1]) x := by
              rw [← List.prod_ofFn]; congr 1
              exact List.ext_getElem (by simp) (fun i _ _ => by simp)
            rw [hlist]
          rw [Finset.prod_congr rfl hfib_eq, Finset.prod_mul_distrib, Finset.prod_mul_distrib, hnonR]
          have hε_def : (∏ v ∈ fibreShiftsK h, ∏ u ∈ uShiftsAtK h v, evenInfSignK (F₀_base + u) (F₁.1 + v)) = ε := rfl
          have hR_def : (∏ v ∈ fibreShiftsK h,
              ((∏ u ∈ uShiftsAtK h v,
                  chiSingleHcanK (monicizePolyK (F₁.1 + v)) (tdualShiftK (F₁.1 + v).leadingCoeff true u)
                    (tdualAffineK (sqrtK (F₁.1 + v).leadingCoeff⁻¹) true (tdualCaffK (F₁.1 + v).leadingCoeff F₀_base true) x)) *
               (∏ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v)))).filter (fun P => P ∣ S.R),
                  chiMultiPK_tdual (sqrtK (F₁.1 + v).leadingCoeff⁻¹) true (tdualCaffK (F₁.1 + v).leadingCoeff F₀_base true)
                    (monicizePolyK (F₁.1 + v)) ((uShiftsAtK h v).image (tdualShiftK (F₁.1 + v).leadingCoeff true)) P x))) =
              step1EvenMultiFibreRK h F₁.1 F₀_base S.R x := rfl
          rw [hε_def, hR_def]; ring
        let data : TDualFibreSplitDataK K := {
          α := α, β := β, hbal := hbal, x₀ := 0, L := L, t := S.Bs.length, j₀ := j₀,
          R := S.R, B := fun r => S.Bs[r.1], Qstar := S.Qstar,
          fR := step1EvenMultiFibreRK h F₁.1 F₀_base S.R,
          compγ := compγ, compIsTdiv := compIsTdiv, compCaff := compCaff, compM := compM, compU := compU,
          hRm := S.hRm, hXR := S.hXR,
          hRdegA := by have := S.hRdeg; omega, hRdegB := by have := S.hRdeg; omega,
          hfR_abs := abs_step1EvenMultiFibreRK_le_one h F₁.1 F₀_base S.R,
          hfR_inv := step1EvenMultiFibreRK_inv S.hsqfR,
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
        let Ψ : (K[X] × K[X]) → ZMod 2 := fun x =>
          Φ ((F₀_base + Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁.1 ^ 2)
        have hΨ := quad_step1_even_pullback_anf2 hΦ F₀_base F₁.1
        have hsum_abs : |∑ x ∈ subBoxK α β 0,
            (∏ i : Fin L, muK ((F₀_base + Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i)) *
            signZ2 (Ψ x)| = |subBoxTwistedSumK_tdual data Ψ| := by
          have hsum_eq : (∑ x ∈ subBoxK α β 0,
              (∏ i : Fin L, muK ((F₀_base + Polynomial.X * frobNormMapK x) ^ 2 + Polynomial.X * F₁.1 ^ 2 + h i)) *
              signZ2 (Ψ x)) = ε * subBoxTwistedSumK_tdual data Ψ := by
            unfold subBoxTwistedSumK_tdual; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun x hx => ?_)
            rw [hpt x hx]; dsimp only [data]; ring
          rw [hsum_eq, abs_mul, hε1, one_mul]
        have havg := subBoxTwistedSumK_tdual_avg_le data hΨ
        have hmBox : data.mBox = m_box := hαβ
        rw [← Int.cast_abs, hsum_abs, ← div_le_iff₀ (by positivity : (0 : ℝ) < (qK K : ℝ) ^ m_box)]
        rw [← Int.cast_abs] at havg
        have havg' : ((|subBoxTwistedSumK_tdual data Ψ| : ℤ) : ℝ) / (qK K : ℝ) ^ m_box ≤
            (data.E_ind + Real.sqrt (data.diagTerm + data.divTerm + data.stabTerm + data.walshTerm)) ^
              (1 / ((2 ^ data.kSteps : ℕ) : ℝ)) := by simpa [hmBox] using havg
        refine havg'.trans_eq ?_
        unfold unifStep1EvenVdCRhsK TDualFibreSplitDataK.E_ind TDualFibreSplitDataK.diagTerm
          TDualFibreSplitDataK.divTerm TDualFibreSplitDataK.stabTerm TDualFibreSplitDataK.walshTerm
          TDualFibreSplitDataK.maxBinInv TDualFibreSplitDataK.omegaStar TDualFibreSplitDataK.kSteps
        simp only [hmBox]; rfl
    _ = unifStep1EvenVdCRhsK S * (qK K : ℝ) ^ m := by
        simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [card_monicDegK]
        change ((qK K ^ (2 * κ₀ - 1) : ℕ) : ℝ) * ((qK K : ℝ) * (unifStep1EvenVdCRhsK S * (qK K : ℝ) ^ m_box)) = _
        push_cast
        have hpow : (qK K : ℝ) ^ (2 * κ₀ - 1) * (qK K : ℝ) * (qK K : ℝ) ^ m_box = (qK K : ℝ) ^ m := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ 2 * κ₀), ← pow_add,
            show 2 * κ₀ + m_box = m by dsimp only [m_box]; omega]
        calc (qK K : ℝ) ^ (2 * κ₀ - 1) * ((qK K : ℝ) * (unifStep1EvenVdCRhsK S * (qK K : ℝ) ^ m_box))
            = unifStep1EvenVdCRhsK S * ((qK K : ℝ) ^ (2 * κ₀ - 1) * (qK K : ℝ) * (qK K : ℝ) ^ m_box) := by ring
          _ = unifStep1EvenVdCRhsK S * (qK K : ℝ) ^ m := by rw [hpow]

/-- Numeric arbitrary-power bound on `unifStep1EvenVdCRhsK`. -/
theorem unifStep1EvenVdCRhsK_le_of_params_pow {L t_max M_cnt A E_A m mBox j₀ K_gap : ℕ}
    (hL : 1 ≤ L) (hM : 1 ≤ M_cnt) (hm1 : 1 ≤ m)
    {h : Fin L → K[X]} {F₁ : K[X]}
    (S : UnifStep1EvenSplitK h F₁ mBox j₀)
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
    unifStep1EvenVdCRhsK S ≤ vdcPowConst t_max L M_cnt / (m : ℝ) ^ A := by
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
  have hEq : unifStep1EvenVdCRhsK S =
      ((2 : ℝ) ^ (k - 3) * (L : ℝ) *
        (∑ i : Fin t, ∑ P ∈ irredSuppK (S.Bs[i.1]), (qK K : ℝ) ^ (-(P.natDegree : ℤ))) +
      Real.sqrt ((qK K : ℝ) ^ (-(r : ℤ)) +
        ((irredSuppK S.Qstar).card : ℝ) * (qK K : ℝ) ^ (-(j₀ : ℤ)) +
        ((irredSuppK S.Qstar).card : ℝ) * (2 : ℝ) ^ k * (L : ℝ) *
          ((qK K : ℝ) ^ (-(j₀ : ℤ)) + (qK K : ℝ) ^ (-(mBox - 2 * S.R.natDegree : ℤ)) +
            (Finset.univ : Finset (Fin t)).fold max (0 : ℝ)
              (fun i => (qK K : ℝ) ^ (-(mBox - (S.Bs[i.1]).natDegree : ℤ)))) +
        ((2 : ℝ) ^ (k + 1) * (L : ℝ)) ^ (irredSuppK S.Qstar).card * (qK K : ℝ) ^ (-(r : ℤ)))) ^
      (1 / ((2 ^ k : ℕ) : ℝ)) := by unfold unifStep1EvenVdCRhsK; dsimp only [t, k]; simp only [hQsub]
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

/-- **Step 1 Even Shift-Uniform Good-Row `O(1 / m^A)` Bound** (zero `badShiftPolyK`, moving shifts!). -/
theorem good_row_even_unif_twisted_avg_le_pow {L A E_A m κ₀ j₁ K_gap hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hκ1 : 1 ≤ κ₀) (hj1_1 : 1 ≤ j₁) (hm_box48 : 48 + 2 * κ₀ ≤ m)
    (hdeg : ∀ j : Fin L, (split0K (h j)).natDegree < m ∧ (split1K (h j)).natDegree < m)
    (hK1 : 1 ≤ K_gap) (hjK : j₁ ≤ K_gap) (hKm : 2 * κ₀ + K_gap ≤ m)
    (hE : 2 * A * 2 ^ (6 * L + 1) + 1 ≤ E_A)
    (hR_sum : 1 + L * hstar + L * D₀ ≤ (m - 2 * κ₀) / 6)
    (hpack_fit : (2 * L + 1) * (2 * κ₀ + j₁) ≤ m)
    (hqj1 : (qK K : ℝ) ^ (-(j₁ : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hqK : (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    (hW16 : ((2 : ℝ) ^ (6 * L + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁)
    (hqmb16 : (qK K : ℝ) ^ (-(((m - 2 * κ₀) / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)))
    {F₁ : Polynomial.degreeLT K m}
    (hgood : ¬ isBadRowEvenUnifK h m κ₀ j₁ K_gap hstar D₀ F₁.1)
    {Φ : K[X] → ZMod 2} (hΦ : HasANFDegLeTwoK Φ) :
    (|evenPhaseFibreSumK h m Φ F₁.1| : ℝ) / (qK K : ℝ) ^ m ≤
      vdcPowConst (2 * L) L L / (m : ℝ) ^ A := by
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) (two_le_qK (K := K)))
  unfold isBadRowEvenUnifK at hgood; push Not at hgood
  obtain ⟨hgood0, hnobad⟩ := hgood
  unfold isBadShiftsDegLTK at hgood0; push Not at hgood0
  unfold HasLargeBadShiftPrimeStep1K at hnobad; push Not at hnobad
  have hF1_good : ∀ v ∈ fibreShiftsK h, F₁.1 + v ≠ 0 ∧ m - κ₀ ≤ (F₁.1 + v).natDegree :=
    fun v hv => ⟨(hgood0 v hv).1.1, (hgood0 v hv).1.2⟩
  have hF1v_lt : ∀ v ∈ fibreShiftsK h, (F₁.1 + v).natDegree < m := fun v hv => by
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
    exact natDegree_lt_of_mem_degreeLTK
      (Submodule.add_mem _ F₁.2 (mem_degreeLTK_of_natDegree_lt (hdeg j).2)) (hF1_good _ hv).1
  have hM_props : ∀ v ∈ fibreShiftsK h,
      (monicizePolyK (F₁.1 + v)).Monic ∧
      m - κ₀ ≤ (monicizePolyK (F₁.1 + v)).natDegree ∧
      (monicizePolyK (F₁.1 + v)).natDegree ≤ m := fun v hv =>
    ⟨monicizePolyK_monic (hF1_good v hv).1,
     by rw [monicizePolyK_natDegree (hF1_good v hv).1]; exact (hF1_good v hv).2,
     by rw [monicizePolyK_natDegree (hF1_good v hv).1]; exact le_of_lt (hF1v_lt v hv)⟩
  have hsqf : ∀ v ∈ fibreShiftsK h, (sqfullPartK (monicizePolyK (F₁.1 + v))).natDegree ≤ hstar :=
    fun v hv => by rw [sqfullPartK_monicizePolyK (hF1_good v hv).1]; exact (hgood0 v hv).2.1
  have hsm : ∀ v ∈ fibreShiftsK h, (j0SmoothSqfK j₁ (monicizePolyK (F₁.1 + v))).natDegree ≤ D₀ :=
    fun v hv => by rw [j0SmoothSqfK_monicizePolyK j₁ (hF1_good v hv).1]; exact (hgood0 v hv).2.2.1
  set mBox := m - 2 * κ₀
  set S_lp := (fibreShiftsK h).biUnion (fun v =>
    (irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v)))).filter (fun P => j₁ < P.natDegree))
  set U_sm := (fibreShiftsK h).biUnion (fun v =>
    (irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v)))).filter (fun P => P.natDegree ≤ j₁))
  set R := Polynomial.X * (∏ v ∈ fibreShiftsK h, sqfullPartK (monicizePolyK (F₁.1 + v))) * (∏ P ∈ U_sm, P)
  have hS_mon : ∀ P ∈ S_lp, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hS_pr : ∀ P ∈ S_lp, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hU_mon : ∀ P ∈ U_sm, P.Monic := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact monic_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hU_pr : ∀ P ∈ U_sm, Prime P := fun P hP => by
    obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp hP; exact prime_of_mem_irredSuppK (Finset.mem_filter.mp hPm).1
  have hRmon : R.Monic :=
    (Polynomial.monic_X.mul (Polynomial.monic_prod_of_monic _ _ (fun _ _ => sqfullPartK_monic _))).mul
      (Polynomial.monic_prod_of_monic _ _ hU_mon)
  have hRdeg : R.natDegree ≤ 1 + L * hstar + L * D₀ := by
    have h1 : (∏ v ∈ fibreShiftsK h, sqfullPartK (monicizePolyK (F₁.1 + v))).natDegree ≤ L * hstar := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun _ _ => sqfullPartK_monic _)]
      calc _ ≤ ∑ _v ∈ fibreShiftsK h, hstar := Finset.sum_le_sum hsqf
        _ = (fibreShiftsK h).card * hstar := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ L * hstar := Nat.mul_le_mul_right _ (fibreShiftsK_card_le h)
    have h2 : (∏ P ∈ U_sm, P).natDegree ≤ L * D₀ := by
      rw [Polynomial.natDegree_prod_of_monic _ _ hU_mon]
      calc ∑ P ∈ U_sm, P.natDegree
          ≤ ∑ v ∈ fibreShiftsK h, ∑ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v)))).filter
              (fun P => P.natDegree ≤ j₁), P.natDegree :=
            sum_biUnion_nat_le_30b _ _ Polynomial.natDegree
        _ ≤ ∑ _v ∈ fibreShiftsK h, D₀ := Finset.sum_le_sum (fun v hv => by
            have hdeg_sm : (j0SmoothSqfK j₁ (monicizePolyK (F₁.1 + v))).natDegree =
                ∑ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v)))).filter (fun P => P.natDegree ≤ j₁), P.natDegree := by
              unfold j0SmoothSqfK
              exact Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
            rw [← hdeg_sm]; exact hsm v hv)
        _ = (fibreShiftsK h).card * D₀ := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ L * D₀ := Nat.mul_le_mul_right _ (fibreShiftsK_card_le h)
    calc R.natDegree ≤ (Polynomial.X * ∏ v ∈ fibreShiftsK h, sqfullPartK (monicizePolyK (F₁.1 + v))).natDegree +
            (∏ P ∈ U_sm, P).natDegree := Polynomial.natDegree_mul_le
      _ ≤ Polynomial.X.natDegree + (∏ v ∈ fibreShiftsK h, sqfullPartK (monicizePolyK (F₁.1 + v))).natDegree +
            (∏ P ∈ U_sm, P).natDegree := Nat.add_le_add_right Polynomial.natDegree_mul_le _
      _ ≤ 1 + L * hstar + L * D₀ := by rw [Polynomial.natDegree_X]; omega
  have hcop_PR : ∀ P ∈ S_lp, IsCoprime P R := fun P hP => by
    obtain ⟨v₁, hv₁, hPm⟩ := Finset.mem_biUnion.mp hP
    obtain ⟨hPsf, hPgt⟩ := Finset.mem_filter.mp hPm
    have hPpr := prime_of_mem_irredSuppK hPsf; have hPmon := monic_of_mem_irredSuppK hPsf
    refine hPpr.irreducible.coprime_iff_not_dvd.mpr (fun hd => ?_)
    rcases hPpr.dvd_or_dvd hd with h1 | hsm'
    · rcases hPpr.dvd_or_dvd h1 with hX | hsq
      · have hPX : P = Polynomial.X :=
          monic_prime_dvd_prime_eq hPmon Polynomial.monic_X hPpr
            (UniqueFactorizationMonoid.irreducible_iff_prime.mp Polynomial.irreducible_X) hX
        rw [hPX, Polynomial.natDegree_X] at hPgt; omega
      · obtain ⟨v₂, hv₂, hPw⟩ := prime_dvd_finset_prod_30b hPpr hsq
        have hM2 := monicizePolyK_monic (hF1_good v₂ hv₂).1
        have hPw2 : P ^ 2 ∣ monicizePolyK (F₁.1 + v₂) := by
          unfold sqfullPartK at hPw
          obtain ⟨Q, hQm, hPQ⟩ := prime_dvd_finset_prod_30b hPpr hPw
          have hQf := Finset.mem_filter.mp hQm
          have heq := monic_prime_dvd_prime_eq hPmon (monic_of_mem_irredSuppK hQf.1)
            hPpr (prime_of_mem_irredSuppK hQf.1) (hPpr.dvd_of_dvd_pow hPQ)
          subst heq; exact (pow_dvd_iff_multK_le hPmon hPpr hM2.ne_zero 2).mpr hQf.2
        by_cases hveq : v₁ = v₂
        · subst hveq
          have hm1 := (mem_irredSuppK_sqfreePartK.mp hPsf).2
          have hm2 := (pow_dvd_iff_multK_le hPmon hPpr hM2.ne_zero 2).mp hPw2
          omega
        · have hd1 : P ∣ F₁.1 + v₁ := (monicizePolyK_dvd_iff (hF1_good v₁ hv₁).1).mp
            ((mem_irredSuppK_iff (monicizePolyK_monic (hF1_good v₁ hv₁).1).ne_zero).mp
              (mem_irredSuppK_sqfreePartK.mp hPsf).1).2.2
          have hd2 : P ∣ F₁.1 + v₂ := (monicizePolyK_dvd_iff (hF1_good v₂ hv₂).1).mp (dvd_trans ⟨P, sq P⟩ hPw2)
          have hsum : v₁ + v₂ = (F₁.1 + v₁) + (F₁.1 + v₂) := by
            calc v₁ + v₂ = (F₁.1 + F₁.1) + (v₁ + v₂) := by rw [add_self_polyK, zero_add]
              _ = _ := by ring
          have hPb : P ∣ badShiftPolyK h := dvd_trans (hsum ▸ dvd_add hd1 hd2) (dvd_badShiftPolyK_of_ne_fibre hv₁ hv₂ hveq)
          have hPin : P ∈ irredSuppK (F₁.1 + v₁) := by
            rw [← irredSuppK_monicizePolyK (hF1_good v₁ hv₁).1]; exact (mem_irredSuppK_sqfreePartK.mp hPsf).1
          exact hnobad v₁ hv₁ P hPin hPgt hPb
    · obtain ⟨Q, hQ, hPQ⟩ := prime_dvd_finset_prod_30b hPpr hsm'
      have hQdeg : Q.natDegree ≤ j₁ := by
        obtain ⟨_, _, hQm⟩ := Finset.mem_biUnion.mp hQ; exact (Finset.mem_filter.mp hQm).2
      have heq := monic_prime_dvd_prime_eq hPmon (hU_mon Q hQ) hPpr (hU_pr Q hQ) hPQ
      subst heq; omega
  have hS_deg_le : ∀ P ∈ S_lp, P.natDegree ≤ m := fun P hP => by
    obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hP
    have hPsf := (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    exact (Polynomial.natDegree_le_of_dvd
      ((mem_irredSuppK_iff (hM_props v hv).1.ne_zero).mp hPsf).2.2 (hM_props v hv).1.ne_zero).trans (hM_props v hv).2.2
  have hS_no_top : ∀ P ∈ S_lp, ¬ (mBox - K_gap ≤ P.natDegree ∧ P.natDegree ≤ m) := fun P hP ⟨h1, h2⟩ => by
    obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hP
    have hPsf : P ∈ irredSuppK (F₁.1 + v) := by
      rw [← irredSuppK_monicizePolyK (hF1_good v hv).1]
      exact (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
    have := (hgood0 v hv).2.2.2.1 P hPsf (by dsimp only [mBox] at h1; omega); omega
  have hS_no_mid : ∀ P ∈ S_lp, ¬ ((mBox - K_gap) / 2 ≤ P.natDegree ∧ P.natDegree ≤ (mBox + 1) / 2) :=
    fun P hP ⟨h1, h2⟩ => by
      obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hP
      have hPsf : P ∈ irredSuppK (F₁.1 + v) := by
        rw [← irredSuppK_monicizePolyK (hF1_good v hv).1]
        exact (mem_irredSuppK_sqfreePartK.mp (Finset.mem_filter.mp hPm).1).1
      have := (hgood0 v hv).2.2.2.2 P hPsf (by dsimp only [mBox] at h1; omega)
      dsimp only [mBox] at h2; omega
  have hS_sum_le : (∑ P ∈ S_lp, P.natDegree) ≤ L * m := by
    calc (∑ P ∈ S_lp, P.natDegree)
        ≤ ∑ v ∈ fibreShiftsK h, ∑ P ∈ (irredSuppK (sqfreePartK (monicizePolyK (F₁.1 + v)))).filter
            (fun P => j₁ < P.natDegree), P.natDegree := sum_biUnion_nat_le_30b _ _ Polynomial.natDegree
      _ ≤ ∑ _v ∈ fibreShiftsK h, m := Finset.sum_le_sum (fun v hv => by
          set M := monicizePolyK (F₁.1 + v); set Ssf := irredSuppK (sqfreePartK M)
          calc (∑ P ∈ Ssf.filter _, P.natDegree) ≤ ∑ P ∈ Ssf, P.natDegree :=
                Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
            _ = (sqfreePartK M).natDegree := by
                rw [sqfreePartK_eq_prod_irredSuppK, Polynomial.natDegree_prod_of_monic Ssf _ (fun _ hP => monic_of_mem_irredSuppK hP)]
            _ ≤ M.natDegree := Polynomial.natDegree_le_of_dvd
                ⟨sqfullPartK M, monic_eq_sqfreePartK_mul_sqfullPartK (hM_props v hv).1⟩ (hM_props v hv).1.ne_zero
            _ ≤ m := (hM_props v hv).2.2)
      _ = (fibreShiftsK h).card * m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ L * m := Nat.mul_le_mul_right m (fibreShiftsK_card_le h)
  have hS_sum_ge : (mBox + 1) / 2 ≤ ∑ P ∈ S_lp, P.natDegree := by
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (fibreShiftsK_card_pos hL h)
    set M := monicizePolyK (F₁.1 + v₀)
    set Ssf := irredSuppK (sqfreePartK M)
    set S₁ := Ssf.filter (fun P => j₁ < P.natDegree)
    have htot : M.natDegree = (sqfullPartK M).natDegree + ∑ P ∈ Ssf, P.natDegree := by
      have h1 : M = sqfreePartK M * sqfullPartK M := monic_eq_sqfreePartK_mul_sqfullPartK (hM_props v₀ hv₀).1
      have h2 : M.natDegree = (sqfreePartK M).natDegree + (sqfullPartK M).natDegree := by
        conv_lhs => rw [h1]
        exact Polynomial.natDegree_mul (sqfreePartK_monic _).ne_zero (sqfullPartK_monic _).ne_zero
      have h3 : (sqfreePartK M).natDegree = ∑ P ∈ Ssf, P.natDegree := by
        rw [sqfreePartK_eq_prod_irredSuppK]
        exact Polynomial.natDegree_prod_of_monic Ssf _ (fun _ hP => monic_of_mem_irredSuppK hP)
      omega
    have hsm_le : (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₁), P.natDegree) ≤ D₀ := by
      have hdeg_sm : (j0SmoothSqfK j₁ M).natDegree = ∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₁), P.natDegree := by
        unfold j0SmoothSqfK
        exact Polynomial.natDegree_prod_of_monic _ _ (fun _ hP => monic_of_mem_irredSuppK (Finset.mem_filter.mp hP).1)
      rw [← hdeg_sm]; exact hsm v₀ hv₀
    have hcov : Ssf ⊆ S₁ ∪ Ssf.filter (fun P => P.natDegree ≤ j₁) := fun P hP => by
      by_cases h1 : P.natDegree ≤ j₁
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hP, h1⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hP, by omega⟩)
    have hsum_cov : ∑ P ∈ Ssf, P.natDegree ≤ (∑ P ∈ S₁, P.natDegree) +
        (∑ P ∈ Ssf.filter (fun P => P.natDegree ≤ j₁), P.natDegree) := by
      have h1 := Finset.sum_le_sum_of_subset hcov (f := Polynomial.natDegree)
      have h2 := Finset.sum_union_inter (s₁ := S₁) (s₂ := Ssf.filter (fun P => P.natDegree ≤ j₁)) (f := Polynomial.natDegree)
      omega
    have hS1_le : ∑ P ∈ S₁, P.natDegree ≤ ∑ P ∈ S_lp, P.natDegree :=
      Finset.sum_le_sum_of_subset (fun P hP => Finset.mem_biUnion.mpr ⟨v₀, hv₀, hP⟩)
    have hsqM : (sqfullPartK M).natDegree ≤ hstar := hsqf v₀ hv₀
    have hMd : m - κ₀ ≤ M.natDegree := (hM_props v₀ hv₀).2.1
    have hLh : hstar ≤ L * hstar := Nat.le_mul_of_pos_left hstar hL
    have hLD : D₀ ≤ L * D₀ := Nat.le_mul_of_pos_left D₀ hL
    dsimp only [mBox] at hR_sum ⊢; omega
  obtain ⟨T, hTsub, hTge, hTlt, hT1, hTcase⟩ :=
    exists_three_case_target_K (mBox := mBox) (K_gap := K_gap) (m := m)
      (by dsimp only [mBox]; omega) hK1 hS_sum_ge hS_deg_le hS_no_top hS_no_mid
  have hrest_cap : ∀ P ∈ S_lp \ T, P.natDegree + j₁ ≤ mBox :=
    rest_cap_of_no_top_K hjK (by dsimp only [mBox]; omega) hS_deg_le hS_no_top
  let Ps := (S_lp \ T).toList
  let Bs := greedyBinPackK (mBox - j₁) Ps
  let Qstar := ∏ P ∈ T, P
  have hPsmem : ∀ P ∈ Ps, P ∈ S_lp \ T := fun P hP => Finset.mem_toList.mp hP
  have hPs_pr : ∀ P ∈ Ps, Prime P := fun P hP => hS_pr P (Finset.mem_sdiff.mp (hPsmem P hP)).1
  have hPs_mon : ∀ P ∈ Ps, P.Monic := fun P hP => hS_mon P (Finset.mem_sdiff.mp (hPsmem P hP)).1
  have hQmon : Qstar.Monic := Polynomial.monic_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hQdeg : Qstar.natDegree = ∑ P ∈ T, P.natDegree :=
    Polynomial.natDegree_prod_of_monic T _ (fun P hP => hS_mon P (hTsub hP))
  have hQirred : irredSuppK Qstar = T :=
    irredSuppK_prod_monic_primes T (fun P hP => ⟨hS_mon P (hTsub hP), hS_pr P (hTsub hP)⟩)
  let S : UnifStep1EvenSplitK h F₁.1 mBox j₁ := {
    R := R, Bs := Bs, Qstar := Qstar,
    hRm := hRmon, hXR := dvd_mul_of_dvd_left (dvd_mul_right _ _) _,
    hRdeg := by dsimp only [mBox]; omega,
    hbadR := fun v hv P hP hPb => by
      have hPin : P ∈ irredSuppK (F₁.1 + v) := by
        rw [← irredSuppK_monicizePolyK (hF1_good v hv).1]; exact (mem_irredSuppK_sqfreePartK.mp hP).1
      have hle : P.natDegree ≤ j₁ := by
        by_contra hgt; push Not at hgt; exact hnobad v hv P hPin hgt hPb
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
        (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hP, hle⟩⟩)) _,
    hsqfR := fun v hv => dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hv) _) _,
    hBs_mon := greedyBinPackK_monic hPs_mon,
    hBs_pw := greedyBinPackK_pairwise_coprime hPs_mon hPs_pr (Finset.nodup_toList _),
    hBsR := greedyBinPackK_isCoprime_of_all (fun P hP => hcop_PR P (Finset.mem_sdiff.mp (hPsmem P hP)).1),
    hBsQ := greedyBinPackK_isCoprime_of_all (fun P hP => IsCoprime.prod_right (fun Q hQ => by
      have hne : P ≠ Q := fun hEq => (Finset.mem_sdiff.mp (hPsmem P hP)).2 (hEq ▸ hQ)
      exact (hPs_pr P hP).irreducible.coprime_iff_not_dvd.mpr (fun hd =>
        hne (monic_prime_dvd_prime_eq (hPs_mon P hP) (hS_mon Q (hTsub hQ)) (hPs_pr P hP) (hS_pr Q (hTsub hQ)) hd)))),
    hBs_deg := fun B hB => by
      have hle := greedyBinPackK_cap hPs_mon (fun P hP => by have := hrest_cap P (hPsmem P hP); omega) B hB
      dsimp only [mBox] at hle ⊢; omega,
    hQmon := hQmon,
    hQsqf := squarefree_of_monic_prod_primes_K T (fun P hP => hS_mon P (hTsub hP)) (fun P hP => hS_pr P (hTsub hP)),
    hQR := IsCoprime.prod_left (fun P hP => hcop_PR P (hTsub hP)),
    hQdeg_ge := by rw [hQdeg]; exact hTge,
    hQdeg_lt := by rw [hQdeg]; exact hTlt,
    hQdeg1 := by rw [hQdeg]; exact hT1,
    hQ_large := fun P hP => by
      rw [hQirred] at hP; obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (hTsub hP); exact (Finset.mem_filter.mp hPm).2,
    hB_large := fun B hB P hP => by
      have hPps := greedyBinPackK_irredSuppK_subset hPs_mon hPs_pr B hB P hP
      obtain ⟨_, _, hPm⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp (hPsmem P hPps)).1
      exact (Finset.mem_filter.mp hPm).2,
    hcover := fun v hv P hP => by
      by_cases h1 : P.natDegree ≤ j₁
      · left; exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _
          (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hP, h1⟩⟩)) _
      · have hPl : P ∈ S_lp := Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨hP, by omega⟩⟩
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
      obtain ⟨v, hv, hPm⟩ := Finset.mem_biUnion.mp hPl
      exact ⟨v, hv, (Finset.mem_filter.mp hPm).1⟩ }
  have ht_le : S.Bs.length ≤ 2 * L :=
    card_greedyBinPackK_le_two_mul_M hL hTsub (by dsimp only [mBox]; omega) hS_mon hS_sum_le hTge (by
      have hsub : m - mBox + j₁ = 2 * κ₀ + j₁ := by dsimp only [mBox]; omega
      rw [hsub]; exact hpack_fit)
  have hsumB : (∑ r : Fin S.Bs.length, (irredSuppK (S.Bs[r.1])).card) ≤ L * m :=
    (sum_irredSuppK_greedyBinPackK_le hS_mon).trans hS_sum_le
  have hωm : (irredSuppK S.Qstar).card ≤ L * m := by
    change (irredSuppK Qstar).card ≤ L * m; rw [hQirred]
    calc T.card = ∑ _P ∈ T, 1 := by simp
      _ ≤ ∑ P ∈ T, P.natDegree := Finset.sum_le_sum (fun P hP => Irreducible.natDegree_pos (hS_pr P (hTsub hP)).irreducible)
      _ ≤ ∑ P ∈ S_lp, P.natDegree := Finset.sum_le_sum_of_subset hTsub
      _ ≤ L * m := hS_sum_le
  have hRterm : (qK K : ℝ) ^ (-((mBox - 2 * S.R.natDegree : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ)) := by
    refine le_trans ?_ hqmb16
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hqge1 (by change (m - 2 * κ₀) / 16 ≤ mBox - 2 * R.natDegree; dsimp only [mBox]; omega))
  have hbr :
      ((irredSuppK S.Qstar).card ≤ 2 ∧ K_gap ≤ mBox - S.Qstar.natDegree ∧
        (qK K : ℝ) ^ (-(K_gap : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) ∨
      (48 ≤ mBox ∧ mBox / 6 - 1 ≤ mBox - S.Qstar.natDegree ∧
        ((2 : ℝ) ^ (3 * (2 * L) + 2) * (L : ℝ)) ^ 16 ≤ (qK K : ℝ) ^ j₁ ∧
        (qK K : ℝ) ^ (-((mBox / 16 : ℕ) : ℤ)) ≤ (m : ℝ) ^ (-(E_A : ℤ))) := by
    rcases hTcase with ⟨hTc, hTgap⟩ | hT56
    · exact Or.inl ⟨by change (irredSuppK Qstar).card ≤ 2; rw [hQirred]; exact hTc,
        by change K_gap ≤ mBox - Qstar.natDegree; rw [hQdeg]; omega, hqK⟩
    · exact Or.inr ⟨by dsimp only [mBox]; omega, by change mBox / 6 - 1 ≤ mBox - Qstar.natDegree; rw [hQdeg]; omega,
        by simpa [show 3 * (2 * L) + 2 = 6 * L + 2 by ring] using hW16, hqmb16⟩
  exact (even_unif_twisted_avg_le_vdc hinj hκ1 (by omega) hdeg hF1_good S hΦ).trans
    (unifStep1EvenVdCRhsK_le_of_params_pow (t_max := 2 * L) (M_cnt := L) (A := A) (E_A := E_A)
      (m := m) (K_gap := K_gap) hL hL (by omega) S ht_le
      (by simpa [show 3 * (2 * L) + 1 = 6 * L + 1 by ring] using hE)
      hsumB hωm hqj1 hRterm hbr)


end GeneralChar2Field

end GoldbachF2tExp2BdhAux.Part30b
