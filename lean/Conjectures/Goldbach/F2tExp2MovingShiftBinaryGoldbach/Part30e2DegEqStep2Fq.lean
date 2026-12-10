import Conjectures.Goldbach.F2tExp2MovingShiftBinaryGoldbach.Part30e1DegEqStep1Fq

-- Step 2 (T-Dual Gram L^2 O(1 / m^4)) for boundary-degree shifts (deg h_j <= n).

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

/-! ## §1. Shifted Monic Divisibility Count & Even Cross-GCD Density for `deg u ≤ m` -/

/-- Exact count of `F ∈ MonicDegK K m` with `G ∣ F + w` for ANY shift `w : K[X]` (no degree
restriction on `w`) and any monic `G` of degree `≤ m`. -/
theorem card_monicDegK_dvd_shift {m : ℕ} {G : K[X]} (hGm : G.Monic) (hGd : G.natDegree ≤ m) (w : K[X]) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    ((Finset.univ : Finset (MonicDegK K m)).filter (fun F => G ∣ F.1 + w)).card =
      qK K ^ (m - G.natDegree) := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  set e := degreeLTEquivMonicDegK K m
  have hbij : ((Finset.univ : Finset (MonicDegK K m)).filter (fun F => G ∣ F.1 + w)).card =
      ((Finset.univ : Finset (Polynomial.degreeLT K m)).filter
        (fun H => G ∣ H.1 + (Polynomial.X ^ m + w))).card := by
    refine Finset.card_bij (fun F _ => e.symm F) ?_ (fun _ _ _ _ h => e.symm.injective h) ?_
    · intro F hF
      have hdiv : G ∣ F.1 + w := (Finset.mem_filter.mp hF).2
      have hval : (e (e.symm F)).1 = F.1 := congrArg Subtype.val (e.apply_symm_apply F)
      have heq : (e.symm F).1 + (Polynomial.X ^ m + w) = F.1 + w := by
        have h1 : Polynomial.X ^ m + (e.symm F).1 = F.1 := hval
        linear_combination h1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm ▸ hdiv⟩
    · intro H hH
      have hdiv : G ∣ H.1 + (Polynomial.X ^ m + w) := (Finset.mem_filter.mp hH).2
      have heq : (e H).1 + w = H.1 + (Polynomial.X ^ m + w) := by
        change (Polynomial.X ^ m + H.1) + w = H.1 + (Polynomial.X ^ m + w); ring
      exact ⟨e H, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hdiv⟩, e.symm_apply_apply H⟩
  rw [hbij, card_degreeLTK_dvd_shift hGm hGd (Polynomial.X ^ m + w)]

/-- Even-degree cross-GCD density bound on `MonicDegK K m × MonicDegK K m` allowing `(u a).natDegree ≤ m`,
under any column predicate `P` guaranteeing `∀ a, F₀ + u a ≠ 0`. -/
private theorem sum_inv_qK_pow_Icc_le_30e (a b : ℕ) :
    (∑ d ∈ Finset.Icc a b, (1 / (qK K : ℝ)) ^ d) ≤ 2 / (qK K : ℝ) ^ a := by
  have hq2 : (2 : ℝ) ≤ (qK K : ℝ) := qK_cast_ge_two (K := K)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  by_cases hab : a ≤ b
  · have hbij : (∑ d ∈ Finset.Icc a b, (1 / (qK K : ℝ)) ^ d) =
        (1 / (qK K : ℝ)) ^ a * ∑ k ∈ Finset.range (b - a + 1), (1 / (qK K : ℝ)) ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun d _ => d - a) ?_ ?_ ?_ ?_
      · intro d hd; exact Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hd; omega)
      · intro d₁ hd₁ d₂ hd₂ heq
        have h1 := (Finset.mem_Icc.mp hd₁).1; have h2 := (Finset.mem_Icc.mp hd₂).1; omega
      · intro k hk
        refine ⟨a + k, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩
      · intro d hd
        rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hd).1]
    have hgeom : (∑ k ∈ Finset.range (b - a + 1), (1 / (qK K : ℝ)) ^ k) ≤ 2 := by
      calc ∑ k ∈ Finset.range (b - a + 1), (1 / (qK K : ℝ)) ^ k
          ≤ ∑ k ∈ Finset.range (b - a + 1), (1 / 2 : ℝ) ^ k :=
            Finset.sum_le_sum (fun k _ => pow_le_pow_left₀ (by positivity)
              (one_div_le_one_div_of_le (by norm_num) hq2) k)
        _ = (1 - (1 / 2 : ℝ) ^ (b - a + 1)) / (1 - (1 / 2 : ℝ)) := by
            rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
            rw [show (1 / 2 : ℝ) - 1 = -(1 - (1 / 2 : ℝ)) by ring, div_neg, ← neg_div, neg_sub]
        _ ≤ 2 := by
            rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, div_div_eq_mul_div, div_one]
            linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (b - a + 1)]
    rw [hbij]
    calc (1 / (qK K : ℝ)) ^ a * ∑ k ∈ Finset.range (b - a + 1), (1 / (qK K : ℝ)) ^ k
        ≤ (1 / (qK K : ℝ)) ^ a * 2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 2 / (qK K : ℝ) ^ a := by rw [one_div_pow]; ring
  · have hemp : Finset.Icc a b = ∅ := Finset.Icc_eq_empty hab
    rw [hemp, Finset.sum_empty]; positivity

theorem card_badCrossGcd_even_of_pred_le {L m D_cr : ℕ} {u : Fin L → K[X]}
    (hu : ∀ a : Fin L, (u a).natDegree ≤ m)
    (P : MonicDegK K m → Prop)
    (hP_ne : ∀ F₀ : MonicDegK K m, P F₀ → ∀ a : Fin L, F₀.1 + u a ≠ 0) :
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    ((((Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).filter
        (fun p => P p.1 ∧ P p.2 ∧ HasBadCrossGcdK u D_cr p.1.1 p.2.1)).card : ℝ)) /
      ((qK K : ℝ) ^ m) ^ 2 ≤ 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) := by
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  let S_pair (a b : Fin L) (d : ℕ) (G : MonicDegK K d) : Finset (MonicDegK K m × MonicDegK K m) :=
    ((Finset.univ : Finset (MonicDegK K m)).filter (fun F₀ => G.1 ∣ F₀.1 + u a)) ×ˢ
    ((Finset.univ : Finset (MonicDegK K m)).filter (fun F₀' => G.1 ∣ F₀'.1 + u b))
  have hcov : (Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).filter
      (fun p => P p.1 ∧ P p.2 ∧ HasBadCrossGcdK u D_cr p.1.1 p.2.1) ⊆
      ((Finset.univ : Finset (Fin L × Fin L)).biUnion (fun ab =>
        (Finset.Icc (D_cr + 1) m).biUnion (fun d =>
          letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
          (Finset.univ : Finset (MonicDegK K d)).biUnion (fun G => S_pair ab.1 ab.2 d G)))) := by
    intro p hp
    obtain ⟨hP1, _, a, b, G, hGm, hGgt, hd1, hd2⟩ := (Finset.mem_filter.mp hp).2
    have hF0u_ne : p.1.1 + u a ≠ 0 := hP_ne p.1 hP1 a
    have hF0u_deg : (p.1.1 + u a).natDegree ≤ m :=
      (Polynomial.natDegree_add_le _ _).trans (max_le (le_of_eq p.1.2.2) (hu a))
    have hGd : G.natDegree ≤ m := (Polynomial.natDegree_le_of_dvd hd1 hF0u_ne).trans hF0u_deg
    let _ : Fintype (MonicDegK K G.natDegree) := fintypeMonicDegK K G.natDegree
    exact Finset.mem_biUnion.mpr ⟨(a, b), Finset.mem_univ _,
      Finset.mem_biUnion.mpr ⟨G.natDegree, Finset.mem_Icc.mpr ⟨by omega, hGd⟩,
        Finset.mem_biUnion.mpr ⟨⟨G, hGm, rfl⟩, Finset.mem_univ _,
          Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd2⟩⟩⟩⟩⟩
  have hnat : ((Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).filter
      (fun p => P p.1 ∧ P p.2 ∧ HasBadCrossGcdK u D_cr p.1.1 p.2.1)).card ≤
      ∑ _ab : Fin L × Fin L, ∑ d ∈ Finset.Icc (D_cr + 1) m, qK K ^ d * (qK K ^ (m - d) * qK K ^ (m - d)) := by
    calc _ ≤ ∑ ab : Fin L × Fin L,
            ((Finset.Icc (D_cr + 1) m).biUnion (fun d =>
              letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
              (Finset.univ : Finset (MonicDegK K d)).biUnion (fun G => S_pair ab.1 ab.2 d G))).card :=
          (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      _ ≤ ∑ ab : Fin L × Fin L, ∑ d ∈ Finset.Icc (D_cr + 1) m,
            (letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
            ((Finset.univ : Finset (MonicDegK K d)).biUnion (fun G => S_pair ab.1 ab.2 d G)).card) :=
          Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)
      _ ≤ ∑ ab : Fin L × Fin L, ∑ d ∈ Finset.Icc (D_cr + 1) m,
            (letI : Fintype (MonicDegK K d) := fintypeMonicDegK K d
            ∑ G : MonicDegK K d, (S_pair ab.1 ab.2 d G).card) :=
          Finset.sum_le_sum (fun _ _ => Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le))
      _ = ∑ _ab : Fin L × Fin L, ∑ d ∈ Finset.Icc (D_cr + 1) m, qK K ^ d * (qK K ^ (m - d) * qK K ^ (m - d)) := by
          refine Finset.sum_congr rfl (fun ab _ => Finset.sum_congr rfl (fun d hd => ?_))
          let _ : Fintype (MonicDegK K d) := fintypeMonicDegK K d
          have hdm : d ≤ m := (Finset.mem_Icc.mp hd).2
          have hsc : ∀ G : MonicDegK K d, (S_pair ab.1 ab.2 d G).card = qK K ^ (m - d) * qK K ^ (m - d) := fun G => by
            dsimp only [S_pair]
            rw [Finset.card_product,
              card_monicDegK_dvd_shift G.2.1 (by rw [G.2.2]; exact hdm) (u ab.1),
              card_monicDegK_dvd_shift G.2.1 (by rw [G.2.2]; exact hdm) (u ab.2), G.2.2]
          simp_rw [hsc, Finset.sum_const, Finset.card_univ, card_monicDegK, smul_eq_mul]
  calc (((Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).filter
          (fun p => P p.1 ∧ P p.2 ∧ HasBadCrossGcdK u D_cr p.1.1 p.2.1)).card : ℝ) / ((qK K : ℝ) ^ m) ^ 2
      ≤ ((∑ _ab : Fin L × Fin L, ∑ d ∈ Finset.Icc (D_cr + 1) m,
            ((qK K : ℝ) ^ d * ((qK K : ℝ) ^ (m - d) * (qK K : ℝ) ^ (m - d))))) / ((qK K : ℝ) ^ m) ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hnat
    _ = ∑ _ab : Fin L × Fin L, ∑ d ∈ Finset.Icc (D_cr + 1) m, (1 / (qK K : ℝ)) ^ d := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun _ _ => ?_)
        rw [Finset.sum_div]; refine Finset.sum_congr rfl (fun d hd => ?_)
        have hdm : d ≤ m := (Finset.mem_Icc.mp hd).2
        have hqm : (qK K : ℝ) ^ m = (qK K : ℝ) ^ d * (qK K : ℝ) ^ (m - d) := by
          rw [← pow_add, Nat.add_sub_of_le hdm]
        rw [hqm, one_div_pow]; field_simp [hqpos.ne']
    _ ≤ ∑ _ab : Fin L × Fin L, (2 / (qK K : ℝ) ^ (D_cr + 1)) :=
        Finset.sum_le_sum (fun _ _ => sum_inv_qK_pow_Icc_le_30e (D_cr + 1) m)
    _ = 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-! ## §2. Unified Step-2 T-Dual Single-Factor CRT Split -/

/-- Unified infinity sign for Step-2 T-dual single-factor CRT splits. -/
noncomputable def tdualInfSignK (F₁_base G v : K[X]) : ℤ :=
  let c := G.leadingCoeff
  let M := tdualModK c G
  if Polynomial.X ∣ G then
    step1InfSignK (F₁_base + v) (Polynomial.C c * M)
  else
    step1InfSignK (Polynomial.X * (F₁_base + v)) (Polynomial.C c * M)

theorem abs_tdualInfSignK (F₁_base G v : K[X]) : |tdualInfSignK F₁_base G v| = 1 := by
  unfold tdualInfSignK; dsimp only; split_ifs <;> exact abs_step1InfSignK _ _

/-- Unified single-factor T-dual CRT split for BOTH Even and Odd Step 2:
works for ANY `F₁_base.natDegree ≤ m`, `v.natDegree ≤ m`, `G ≠ 0`, `m + 1 - κ₀ ≤ G.natDegree ≤ m`,
and `frobNormMapK x ∈ degreeLT K (m - 2 * κ₀)`, handling both `X ∣ G` and `¬ (X ∣ G)` and branching
between `muK_frob_single_even` (with leading-coeff scaling) and `muK_frob_single_odd`. -/
theorem tdual_general_single_crt_K {m κ₀ : ℕ} (hκ1 : 1 ≤ κ₀) (h2κ : 2 * κ₀ < m)
    {F₁_base G v : K[X]} (hF1d : F₁_base.natDegree ≤ m)
    (hGne : G ≠ 0) (hGge : m + 1 - κ₀ ≤ G.natDegree) (_hGle : G.natDegree ≤ m)
    (hvd : v.natDegree ≤ m)
    {x : K[X] × K[X]} (hx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 2 * κ₀)) :
    let c := G.leadingCoeff
    let isTdiv := decide (Polynomial.X ∣ G)
    let M := tdualModK c G
    let y := tdualAffineK (sqrtK c⁻¹) isTdiv (tdualCaffK c F₁_base isTdiv) x
    let w := tdualShiftK c isTdiv v
    muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) =
      tdualInfSignK F₁_base G v * chiSingleHcanK M w y *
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
  have hCMd : (Polynomial.C c * M).natDegree = M.natDegree := Polynomial.natDegree_C_mul hc
  have hXfx_deg : (Polynomial.X * frobNormMapK x).natDegree ≤ m_box := by
    by_cases h0 : frobNormMapK x = 0
    · rw [h0, mul_zero, Polynomial.natDegree_zero]; omega
    · rw [Polynomial.natDegree_mul Polynomial.X_ne_zero h0, Polynomial.natDegree_X]
      have := natDegree_lt_of_mem_degreeLTK hx h0; omega
  exact single_crt_split_of_sign_K hMm y _ (fun W hcop hW => by
    have hpb := frobNormMapK_tdualAffineK_add_shift c F₁_base v isTdiv x
    unfold tdualInfSignK; dsimp only
    by_cases hXG : Polynomial.X ∣ G
    · rw [if_pos hXG]
      have hisT : isTdiv = true := decide_eq_true hXG
      have hMd' : M.natDegree = G.natDegree - 1 := by rw [hMd, ite_eq_left hXG]
      set A := F₁_base + v
      set δ := Polynomial.X * frobNormMapK x
      have hAdeg : A.natDegree ≤ m := (Polynomial.natDegree_add_le _ _).trans (max_le hF1d hvd)
      have hF0_eq : Polynomial.C c⁻¹ * (A + δ) = frobNormMapK y + w := by
        rw [hpb, hisT, ite_eq_left rfl]; dsimp only [A, δ]; ring
      unfold step1InfSignK; rw [hCMd]
      by_cases hcase : A ≠ 0 ∧ M.natDegree < A.natDegree
      · rw [if_pos hcase]
        set c₀ := A.leadingCoeff
        have hc0 : c₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hcase.1
        set c' := c₀⁻¹ * c
        have hc' : c' ≠ 0 := mul_ne_zero (inv_ne_zero hc0) hc
        set A_mon := monicizePolyK A
        set δ' := Polynomial.C c₀⁻¹ * δ
        have hAmon : A_mon.Monic := monicizePolyK_monic hcase.1
        have hAmd : A_mon.natDegree = A.natDegree := monicizePolyK_natDegree hcase.1
        have hδ'_deg : δ'.natDegree ≤ m_box := (Polynomial.natDegree_C_mul_le _ _).trans hXfx_deg
        have hG'_eq : Polynomial.C c' * M = Polynomial.C c₀⁻¹ * (Polynomial.C c * M) := by
          dsimp only [c']; rw [map_mul, mul_assoc]
        have hpb' : Polynomial.C c'⁻¹ * (A_mon + δ') = frobNormMapK y + w := by
          have hc'inv : c'⁻¹ = c⁻¹ * c₀ := by dsimp only [c']; rw [mul_inv_rev, inv_inv]
          have hc0_cancel : Polynomial.C c₀ * Polynomial.C c₀⁻¹ = 1 := by
            rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
          rw [← hF0_eq, hc'inv]; dsimp only [A_mon, δ']; unfold monicizePolyK
          rw [map_mul, mul_add]
          linear_combination (Polynomial.C c⁻¹ * A + Polynomial.C c⁻¹ * δ) * hc0_cancel
        have hcop' : IsCoprime (A_mon + δ') M := by
          have hsc : A_mon + δ' = Polynomial.C c' * (frobNormMapK y + w) := by
            rw [← hpb', ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc', map_one, one_mul]
          rw [hsc]; exact (isCoprime_C_of_ne_zero hc').mul_left hcop
        have hmu' : muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) =
            muK ((A_mon + δ') ^ 2 + Polynomial.X * (Polynomial.C c' * M) ^ 2) := by
          rw [← muK_C_mul (pow_ne_zero 2 (inv_ne_zero hc'))
            ((A_mon + δ') ^ 2 + Polynomial.X * (Polynomial.C c' * M) ^ 2)]
          congr 1; rw [← hpb', mul_pow, mul_pow, Polynomial.C_pow]
          have hcc' : Polynomial.C (c'⁻¹ ^ 2) * Polynomial.C c' ^ 2 = 1 := by
            rw [← Polynomial.C_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ hc', one_pow, map_one]
          rw [Polynomial.C_pow] at hcc'
          linear_combination -(Polynomial.X * M ^ 2) * hcc'
        rw [hmu', ← hG'_eq]; rw [← hpb'] at hW ⊢
        exact muK_frob_single_even hAmon hAmd hc' hMm rfl rfl hcase.2
          (by dsimp only [m_box] at hδ'_deg; omega) hcop' hW
      · rw [if_neg hcase]
        have hAle : A.natDegree ≤ M.natDegree := by
          by_cases hA0 : A = 0
          · rw [hA0, Polynomial.natDegree_zero]; omega
          · push Not at hcase; exact hcase hA0
        have hMpos : 1 ≤ M.natDegree := by omega
        have hdeg_le : (frobNormMapK y + w).natDegree ≤ M.natDegree := by
          rw [← hF0_eq]
          exact (Polynomial.natDegree_C_mul_le _ _).trans
            ((Polynomial.natDegree_add_le _ _).trans (max_le hAle (by dsimp only [m_box] at hXfx_deg; omega)))
        exact muK_frob_single_odd hMpos hdeg_le hMm rfl hcop hW
    · rw [if_neg hXG]
      have hisF : isTdiv = false := decide_eq_false hXG
      have hMd' : M.natDegree = G.natDegree := by rw [hMd, ite_eq_right hXG]
      set A_sh := Polynomial.X * (F₁_base + v)
      set δ_sh := Polynomial.X * (Polynomial.X * frobNormMapK x)
      have hA_sh_deg : A_sh.natDegree ≤ m + 1 :=
        Polynomial.natDegree_mul_le.trans (by
          rw [Polynomial.natDegree_X]
          have := (Polynomial.natDegree_add_le F₁_base v).trans (max_le hF1d hvd); omega)
      have hδ_sh_deg : δ_sh.natDegree ≤ m_box + 1 :=
        Polynomial.natDegree_mul_le.trans (by rw [Polynomial.natDegree_X]; omega)
      have hF0_eq : Polynomial.C c⁻¹ * (A_sh + δ_sh) = frobNormMapK y + w := by
        rw [hpb, hisF, ite_eq_right Bool.false_ne_true]; dsimp only [A_sh, δ_sh]; ring
      unfold step1InfSignK; rw [hCMd]
      by_cases hcase : A_sh ≠ 0 ∧ M.natDegree < A_sh.natDegree
      · rw [if_pos hcase]
        set c₀ := A_sh.leadingCoeff
        have hc0 : c₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hcase.1
        set c' := c₀⁻¹ * c
        have hc' : c' ≠ 0 := mul_ne_zero (inv_ne_zero hc0) hc
        set A_mon := monicizePolyK A_sh
        set δ' := Polynomial.C c₀⁻¹ * δ_sh
        have hAmon : A_mon.Monic := monicizePolyK_monic hcase.1
        have hAmd : A_mon.natDegree = A_sh.natDegree := monicizePolyK_natDegree hcase.1
        have hδ'_deg : δ'.natDegree ≤ m_box + 1 := (Polynomial.natDegree_C_mul_le _ _).trans hδ_sh_deg
        have hG'_eq : Polynomial.C c' * M = Polynomial.C c₀⁻¹ * (Polynomial.C c * M) := by
          dsimp only [c']; rw [map_mul, mul_assoc]
        have hpb' : Polynomial.C c'⁻¹ * (A_mon + δ') = frobNormMapK y + w := by
          have hc'inv : c'⁻¹ = c⁻¹ * c₀ := by dsimp only [c']; rw [mul_inv_rev, inv_inv]
          have hc0_cancel : Polynomial.C c₀ * Polynomial.C c₀⁻¹ = 1 := by
            rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
          rw [← hF0_eq, hc'inv]; dsimp only [A_mon, δ']; unfold monicizePolyK
          rw [map_mul, mul_add]
          linear_combination (Polynomial.C c⁻¹ * A_sh + Polynomial.C c⁻¹ * δ_sh) * hc0_cancel
        have hcop' : IsCoprime (A_mon + δ') M := by
          have hsc : A_mon + δ' = Polynomial.C c' * (frobNormMapK y + w) := by
            rw [← hpb', ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc', map_one, one_mul]
          rw [hsc]; exact (isCoprime_C_of_ne_zero hc').mul_left hcop
        have hmu' : muK ((frobNormMapK y + w) ^ 2 + Polynomial.X * M ^ 2) =
            muK ((A_mon + δ') ^ 2 + Polynomial.X * (Polynomial.C c' * M) ^ 2) := by
          rw [← muK_C_mul (pow_ne_zero 2 (inv_ne_zero hc'))
            ((A_mon + δ') ^ 2 + Polynomial.X * (Polynomial.C c' * M) ^ 2)]
          congr 1; rw [← hpb', mul_pow, mul_pow, Polynomial.C_pow]
          have hcc' : Polynomial.C (c'⁻¹ ^ 2) * Polynomial.C c' ^ 2 = 1 := by
            rw [← Polynomial.C_pow, ← map_mul, ← mul_pow, inv_mul_cancel₀ hc', one_pow, map_one]
          rw [Polynomial.C_pow] at hcc'
          linear_combination -(Polynomial.X * M ^ 2) * hcc'
        rw [hmu', ← hG'_eq]; rw [← hpb'] at hW ⊢
        exact muK_frob_single_even hAmon hAmd hc' hMm rfl rfl hcase.2
          (by dsimp only [m_box] at hδ'_deg; omega) hcop' hW
      · rw [if_neg hcase]
        have hAle : A_sh.natDegree ≤ M.natDegree := by
          by_cases hA0 : A_sh = 0
          · rw [hA0, Polynomial.natDegree_zero]; omega
          · push Not at hcase; exact hcase hA0
        have hMpos : 1 ≤ M.natDegree := by omega
        have hdeg_le : (frobNormMapK y + w).natDegree ≤ M.natDegree := by
          rw [← hF0_eq]
          exact (Polynomial.natDegree_C_mul_le _ _).trans
            ((Polynomial.natDegree_add_le _ _).trans (max_le hAle (by dsimp only [m_box] at hδ_sh_deg; omega)))
        exact muK_frob_single_odd hMpos hdeg_le hMm rfl hcop hW)

/-! ## §3. Public T-Dual Split Builder & Boundary-Degree Even / Odd Gram `L²` Bounds -/

/-- Public builder for `UnifTDualSplitK` with `unifTDualVdCRhsK S ≤ vdcPowConst (4 * L) L (2 * L) / m^4`. -/
theorem build_unifTDualSplit_and_bound_30e {L E₂ m d_min mBox j₂ K_gap D_cr hstar D₀ : ℕ}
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

/-- **Boundary-Degree Even (`n = 2m`) T-Dual Gram `L²` Bound (`O(1 / m^4)`)**:
holds for ANY injective `h` with `∀ j, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree < m`
and ANY `HasANFDegLeTwoK Φ`. -/
theorem gram_l2_deg_le_twisted_even_le_pow {L E₂ m κ₀ j₂ K_gap D_cr hstar D₀ : ℕ}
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
    letI : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
    letI : Fintype (MonicDegK K m) := fintypeMonicDegK K m
    let S₁ : Finset (Polynomial.degreeLT K m) := Finset.univ
    let S₀ : Finset (MonicDegK K m) := Finset.univ
    let E₀ := S₀.filter (fun F₀ => isBadColEvenDegLeK h m κ₀ j₂ K_gap hstar D₀ F₀.1)
    let M : Polynomial.degreeLT K m → MonicDegK K m → ℤ :=
      fun F₁ F₀ => (∏ j : Fin L, muK (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2 + h j)) *
        signZ2 (Φ (F₀.1 ^ 2 + Polynomial.X * F₁.1 ^ 2))
    (∑ F₁ ∈ S₁, (∑ F₀ ∈ S₀ \ E₀, (M F₁ F₀ : ℝ)) ^ 2) / ((S₁.card : ℝ) * (S₀.card : ℝ) ^ 2) ≤
      (2 * (L : ℝ) ^ 2 + vdcPowConst (4 * L) L (2 * L)) / (m : ℝ) ^ 4 := by
  let _ : Fintype (Polynomial.degreeLT K m) := fintypeDegreeLTK K m
  let _ : Fintype (MonicDegK K m) := fintypeMonicDegK K m
  let _ : Fintype (Polynomial.degreeLT K (2 * κ₀ - 1)) := fintypeDegreeLTK K (2 * κ₀ - 1)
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
        (fun p => (¬ isBadColEvenDegLeK h m κ₀ j₂ K_gap hstar D₀ p.1.1) ∧
          (¬ isBadColEvenDegLeK h m κ₀ j₂ K_gap hstar D₀ p.2.1) ∧
          HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1) := fun p hp => by
      obtain ⟨hpmem, hcr⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpmem
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun hb => (Finset.mem_sdiff.mp hp1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩),
        fun hb => (Finset.mem_sdiff.mp hp2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩), hcr⟩
    have hne_of_good : ∀ F₀ : MonicDegK K m,
        ¬ isBadColEvenDegLeK h m κ₀ j₂ K_gap hstar D₀ F₀.1 → ∀ a : Fin L, F₀.1 + split0K (h a) ≠ 0 := by
      intro F₀ hg a; unfold isBadColEvenDegLeK isBadPolyDegDropBandsK at hg; push Not at hg
      exact (hg.1 (split0K (h a)) (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)).1.1
    have hcard_le : (Pbad.card : ℝ) / ((qK K : ℝ) ^ m) ^ 2 ≤ 2 * (L : ℝ) ^ 2 / (qK K : ℝ) ^ (D_cr + 1) := by
      have hcardR : (Pbad.card : ℝ) / ((qK K : ℝ) ^ m) ^ 2 ≤
          (((Finset.univ : Finset (MonicDegK K m × MonicDegK K m)).filter
            (fun p => ¬ isBadColEvenDegLeK h m κ₀ j₂ K_gap hstar D₀ p.1.1 ∧
              ¬ isBadColEvenDegLeK h m κ₀ j₂ K_gap hstar D₀ p.2.1 ∧
              HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)).card : ℝ) / ((qK K : ℝ) ^ m) ^ 2 :=
        div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hPsub) (by positivity)
      have hcr := card_badCrossGcd_even_of_pred_le (D_cr := D_cr) (fun j => (hdeg j).1)
        (fun F₀ => ¬ isBadColEvenDegLeK h m κ₀ j₂ K_gap hstar D₀ F₀.1) hne_of_good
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
      have hg1 : ¬ isBadColEvenDegLeK h m κ₀ j₂ K_gap hstar D₀ p.1.1 := fun hb =>
        (Finset.mem_sdiff.mp hp1).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      have hg2 : ¬ isBadColEvenDegLeK h m κ₀ j₂ K_gap hstar D₀ p.2.1 := fun hb =>
        (Finset.mem_sdiff.mp hp2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)
      unfold isBadColEvenDegLeK at hg1 hg2; push Not at hg1 hg2
      obtain ⟨hg1a, hnb1⟩ := hg1; obtain ⟨hg2a, hnb2⟩ := hg2
      unfold isBadPolyDegDropBandsK at hg1a hg2a; push Not at hg1a hg2a
      have hG_props : ∀ side : Bool, ∀ u ∈ uShiftsK h,
          condPolyK p.1.1 p.2.1 side u ≠ 0 ∧ m + 1 - κ₀ ≤ (condPolyK p.1.1 p.2.1 side u).natDegree ∧
          (condPolyK p.1.1 p.2.1 side u).natDegree ≤ m := by
        intro side u hu
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu
        cases side
        · have h1 := (hg1a _ hu).1
          have hle : (p.1.1 + split0K (h j)).natDegree ≤ m :=
            (Polynomial.natDegree_add_le _ _).trans (max_le (le_of_eq p.1.2.2) (hdeg j).1)
          simp only [condPolyK, Bool.false_eq_true, ↓reduceIte]
          exact ⟨h1.1, by have := h1.2; omega, hle⟩
        · have h2 := (hg2a _ hu).1
          have hle : (p.2.1 + split0K (h j)).natDegree ≤ m :=
            (Polynomial.natDegree_add_le _ _).trans (max_le (le_of_eq p.2.2.2) (hdeg j).1)
          simp only [condPolyK, ↓reduceIte]
          exact ⟨h2.1, by have := h2.2; omega, hle⟩
      set mBox := m - 2 * κ₀
      obtain ⟨S, hS_le⟩ := build_unifTDualSplit_and_bound_30e (E₂ := E₂) (m := m) (d_min := m + 1 - κ₀) (mBox := mBox)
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
      have havg : |(gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ)| / (qK K : ℝ) ^ m ≤ unifTDualVdCRhsK S := by
        set α := (mBox + 1) / 2; set β := mBox / 2
        have hαβ : α + β = mBox := by dsimp only [α, β]; omega
        have hbal : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
        have hdim : (2 * κ₀ - 1) + 1 + mBox = m := by dsimp only [mBox]; omega
        have hpart := sum_degreeLT_eq_sum_top_const_subBoxK (K := K) (D_top := 2 * κ₀ - 1) (m_box := mBox)
          (fun F₁ => (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h j)) *
            (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h j)) *
            signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * F₁ ^ 2) + Φ (p.2.1 ^ 2 + Polynomial.X * F₁ ^ 2)))
        have hgram_eq : gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 =
            ∑ top : Polynomial.degreeLT K (2 * κ₀ - 1), ∑ a₀ : K,
              ∑ x ∈ subBoxK α β 0,
                (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X *
                  ((top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
                (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X *
                  ((top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
                signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X *
                  ((top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2) +
                        Φ (p.2.1 ^ 2 + Polynomial.X *
                  ((top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2)) := by
          unfold gramInnerTwistedEvenK
          have hcast : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (g : K[X] → ℤ),
              (letI : Fintype (Polynomial.degreeLT K d₁) := fintypeDegreeLTK K d₁
               ∑ F : Polynomial.degreeLT K d₁, g F.1) =
              (letI : Fintype (Polynomial.degreeLT K d₂) := fintypeDegreeLTK K d₂
               ∑ F : Polynomial.degreeLT K d₂, g F.1) := by
            intro d₁ d₂ hd g; subst hd; rfl
          exact (hcast m ((2 * κ₀ - 1) + 1 + mBox) hdim.symm
            (fun F₁ =>
              (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h j)) *
              (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X * F₁ ^ 2 + h j)) *
              signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X * F₁ ^ 2) + Φ (p.2.1 ^ 2 + Polynomial.X * F₁ ^ 2)))).trans hpart
        have hgramR : (gramInnerTwistedEvenK h m Φ p.1.1 p.2.1 : ℝ) =
            ∑ top : Polynomial.degreeLT K (2 * κ₀ - 1), ∑ a₀ : K, ((∑ x ∈ subBoxK α β 0,
              (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X *
                ((top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
              (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X *
                ((top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
              signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X *
                ((top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2) +
                      Φ (p.2.1 ^ 2 + Polynomial.X *
                ((top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2)) : ℤ) : ℝ) := by
          rw [hgram_eq, Int.cast_sum]
          exact Finset.sum_congr rfl (fun _ _ => Int.cast_sum _ _)
        rw [hgramR, div_le_iff₀ (by positivity)]
        calc _ ≤ ∑ top : Polynomial.degreeLT K (2 * κ₀ - 1), ∑ a₀ : K, |((∑ x ∈ subBoxK α β 0,
                (∏ j : Fin L, muK (p.1.1 ^ 2 + Polynomial.X *
                  ((top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
                (∏ j : Fin L, muK (p.2.1 ^ 2 + Polynomial.X *
                  ((top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2 + h j)) *
                signZ2 (Φ (p.1.1 ^ 2 + Polynomial.X *
                  ((top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2) +
                        Φ (p.2.1 ^ 2 + Polynomial.X *
                  ((top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀) + Polynomial.X * frobNormMapK x) ^ 2)) : ℤ) : ℝ)| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
          _ ≤ ∑ _top : Polynomial.degreeLT K (2 * κ₀ - 1), ∑ _a₀ : K, unifTDualVdCRhsK S * (qK K : ℝ) ^ mBox :=
              Finset.sum_le_sum (fun top _ => Finset.sum_le_sum (fun a₀ _ => by
                set F₁_base := top.1 * Polynomial.X ^ (mBox + 1) + Polynomial.C a₀
                have hF1b_deg : F₁_base.natDegree ≤ m := by
                  dsimp only [F₁_base]
                  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
                  by_cases h0 : top.1 = 0
                  · rw [h0, zero_mul, Polynomial.natDegree_zero]; omega
                  · exact Polynomial.natDegree_mul_le.trans (by
                      rw [Polynomial.natDegree_X_pow]
                      have := natDegree_lt_of_mem_degreeLTK top.2 h0; dsimp only [mBox]; omega)
                refine tdual_unif_subBox_twisted_avg_le_vdc hinj (fun side u hu => (hG_props side u hu).1) S
                  (fun side u v => tdualInfSignK F₁_base (condPolyK p.1.1 p.2.1 side u) v)
                  (fun side u v => abs_tdualInfSignK _ _ _)
                  (fun _ x hx side u hu v hv => ?_)
                  (quad_step2_pair_pullback_anf2 hΦ p.1.1 p.2.1 F₁_base)
                obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
                have hfx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 2 * κ₀) := by
                  have := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal x).mp hx; rwa [hαβ] at this
                exact tdual_general_single_crt_K hκ1 (by omega) hF1b_deg
                  (hG_props side u hu).1 (hG_props side u hu).2.1 (hG_props side u hu).2.2
                  (le_of_lt (hdeg j).2) hfx))
          _ = unifTDualVdCRhsK S * (qK K : ℝ) ^ m := by
              simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              rw [card_degreeLTK]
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

/-- **Boundary-Degree Odd (`n = 2m + 1`) T-Dual Gram `L²` Bound (`O(1 / m^4)`)**:
holds for ANY injective `h` with `∀ j, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree ≤ m`
and ANY `HasANFDegLeTwoK Φ`. -/
theorem gram_l2_deg_le_twisted_odd_le_pow {L E₂ m κ₀ j₂ K_gap D_cr hstar D₀ : ℕ}
    {h : Fin L → K[X]} (hinj : Function.Injective h)
    (hL : 1 ≤ L) (hκ1 : 1 ≤ κ₀) (hj2_1 : 1 ≤ j₂) (hm_box48 : 48 + 2 * κ₀ ≤ m)
    (hdeg : ∀ j : Fin L, (split0K (h j)).natDegree ≤ m ∧ (split1K (h j)).natDegree ≤ m)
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
      have hcardR : (Pbad.card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2 ≤
          (((Finset.univ : Finset (Polynomial.degreeLT K (m + 1) × Polynomial.degreeLT K (m + 1))).filter
            (fun p => ¬ isBadColOddUnifK h m κ₀ j₂ K_gap hstar D₀ p.1.1 ∧
              ¬ isBadColOddUnifK h m κ₀ j₂ K_gap hstar D₀ p.2.1 ∧
              HasBadCrossGcdK (fun j => split0K (h j)) D_cr p.1.1 p.2.1)).card : ℝ) / ((qK K : ℝ) ^ (m + 1)) ^ 2 :=
        div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card hPsub) (by positivity)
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
      obtain ⟨S, hS_le⟩ := build_unifTDualSplit_and_bound_30e (E₂ := E₂) (m := m) (d_min := m + 1 - κ₀) (mBox := mBox)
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
                have hF1b_deg : F₁_base.natDegree ≤ m := by
                  dsimp only [F₁_base]
                  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
                  exact Polynomial.natDegree_mul_le.trans (by
                    rw [top.2.2, Polynomial.natDegree_X_pow]; dsimp only [mBox]; omega)
                refine tdual_unif_subBox_twisted_avg_le_vdc hinj (fun side u hu => (hG_props side u hu).1) S
                  (fun side u v => tdualInfSignK F₁_base (condPolyK p.1.1 p.2.1 side u) v)
                  (fun side u v => abs_tdualInfSignK _ _ _)
                  (fun _ x hx side u hu v hv => ?_)
                  (quad_step2_pair_pullback_anf2 hΦ p.1.1 p.2.1 F₁_base)
                obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
                have hfx : frobNormMapK x ∈ Polynomial.degreeLT K (m - 2 * κ₀) := by
                  have := (mem_subBoxK_zero_iff_frobNormMapK_mem hbal x).mp hx; rwa [hαβ] at this
                exact tdual_general_single_crt_K hκ1 (by omega) hF1b_deg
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

end GoldbachF2tExp2MovingShiftAux.Part30e
