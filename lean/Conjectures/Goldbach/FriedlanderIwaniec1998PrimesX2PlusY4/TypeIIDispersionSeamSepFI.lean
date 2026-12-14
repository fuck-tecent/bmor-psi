import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionSeamSepDiffFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionSeamSepQLSFI

/-!
# Type II Dispersion Seam Separation Main Single-`t₀` QLS Theorem (`TypeIIDispersionSeamSepFI`)

Proves `seam_main_sep_single_t0_qls_bound`, aggregating `seam_single_hmk_qls_bound` over
`(g, ℓ, e)` via Möbius inclusion-exclusion on `g * ℓ ∣ gcd(a₁, a₂)` and `2^e ∥ Δ'`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical
open Complex Real

set_option maxHeartbeats 600000 in
/-- Complete single-`t₀` QLS bound on `seamMainSepSum` for a fixed good `t₀` slice `S` with uniform
`z.1 % 4 = c₄` and `(0 < z.1) = s_pos`. -/
theorem seam_main_sep_single_t0_qls_bound {C_hb ε : ℝ} (hC_hb : 0 < C_hb) (hε : 0 < ε)
    (hPrimal : ∀ {M' R' T_τ' D₀' : ℕ}, 1 ≤ M' → 1 ≤ R' → 1 ≤ D₀' → D₀' ≤ 2 * R' →
      ∀ (α : ℤ × ℤ → ℂ),
        let Dset := oddSqfDyadicDiv R' T_τ'
        let L_f := 2 * M' + 2
        let K : ℝ := ((M' : ℝ) * (2 * (R' : ℝ))) ^ ε
        let M_qls : ℝ := (D₀' : ℝ) +
          4 * C_hb * K * (4 * (D₀' : ℝ) * (M' : ℝ) +
            ((Nat.log 2 M' + 1 : ℕ) : ℝ) * Real.sqrt (M' : ℝ) * (2 * (R' : ℝ)))
        let B_tot : ℝ :=
          8 * (T_τ' : ℝ) * ((2 / (D₀' : ℝ)) * ((L_f : ℝ) + 12 * (R' : ℝ)) ^ 2 +
              48 * (R' : ℝ) * ((L_f : ℝ) + 12 * (R' : ℝ))) +
          4 * ((L_f : ℝ) + (D₀' : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_τ' : ℝ) / (R' : ℝ)) * M_qls
        (∑ r ∈ Dset, ∑ t ∈ Finset.range r,
            ‖∑ ab ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ),
                if (r : ℤ) ∣ (ab.2 - (t : ℤ) * ab.1) then α ab * (jacobiSym ab.1 r : ℂ) else 0‖ ^ 2) ≤
          B_tot * ∑ ab ∈ Finset.Icc (-(M' : ℤ)) (M' : ℤ) ×ˢ Finset.Icc (-(M' : ℤ)) (M' : ℤ), ‖α ab‖ ^ 2)
    {L D p K_bad G_bad E_bad B_sq T_bad R_small R_hi B_u M D₀ J N t₀ : ℕ}
    (hL : 1 ≤ L) (hD : 1 ≤ D) (hp : p.Prime)
    (hK : 2 ≤ K_bad) (hKp : 2 * K_bad ≤ p) (hKL : 3 * K_bad * p ≤ L)
    (hG : 1 ≤ G_bad) (hBsq : 1 ≤ B_sq) (hT : 1 ≤ T_bad)
    (hRsmall : 1 ≤ R_small) (hBu : 1 ≤ B_u)
    (hM_ge : 4 * K_bad * L / p + 2 ≤ M)
    (hD₀ : 1 ≤ D₀) (hD₀_le : (D₀ + 1) * (G_bad * B_sq ^ 4 * B_u) ≤ R_small)
    (hJ : 9 * (2 * M + 1) * M ^ 2 < 2 ^ J)
    {T_ξ B_max : ℝ} (hTξ : 1 ≤ T_ξ) (hBmax_nn : 0 ≤ B_max)
    (hBmax : ∀ R : ℕ, R_small / (2 * (G_bad * B_sq ^ 4 * B_u)) ≤ R → R ≤ R_hi → 1 ≤ R →
      let L_f := 2 * M + 2
      let K : ℝ := ((M : ℝ) * (2 * (R : ℝ))) ^ ε
      let M_qls : ℝ := (D₀ : ℝ) +
        4 * C_hb * K * (4 * (D₀ : ℝ) * (M : ℝ) +
          ((Nat.log 2 M + 1 : ℕ) : ℝ) * Real.sqrt (M : ℝ) * (2 * (R : ℝ)))
      8 * (T_bad : ℝ) * ((2 / (D₀ : ℝ)) * ((L_f : ℝ) + 12 * (R : ℝ)) ^ 2 +
          48 * (R : ℝ) * ((L_f : ℝ) + 12 * (R : ℝ))) +
      4 * ((L_f : ℝ) + (D₀ : ℝ) ^ 6 / (4 * (L_f : ℝ))) * ((T_bad : ℝ) / (R : ℝ)) * M_qls ≤ B_max)
    (hgood_t0 : ((p / K_bad : ℕ) : ℤ) ^ 2 ≤ z2NormSq (seamBasis p t₀ hp.one_le).1)
    {c₄ : ℤ} {s_pos : Bool}
    {S : Finset (ℤ × ℤ)}
    (hS : S ⊆ (((boxPrimOdd L).filter (fun ab => ¬ (p : ℤ) ∣ ab.1)).filter (fun ab => InCongLattice (p ^ 2) t₀ ab)).filter
      (fun ab => ab.1 % 4 = c₄ ∧ (0 < ab.1) = s_pos))
    {α : ℤ × ℤ → ℂ} (hα : ∀ z, ‖α z‖ ≤ 1) :
    ‖seamMainSepSum D p G_bad E_bad B_sq T_bad R_small R_hi B_u t₀ hp.one_le S α‖ ≤
      2 * (G_bad : ℝ) ^ 4 * (B_sq : ℝ) ^ 4 * ((Nat.log 2 E_bad + 1 : ℕ) : ℝ) *
        (Real.log (B_u : ℝ) + 2) *
        (48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) +
         6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
           (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)) := by
  have hp1 : 1 ≤ p := hp.one_le
  have hb := seamBasis_spec p t₀ hp1
  set v₁ := (seamBasis p t₀ hp1).1
  set v₂ := (seamBasis p t₀ hp1).2
  have hS_lat : S ⊆ (boxPrimOdd L).filter (fun z => InCongLattice (p ^ 2) t₀ z) := by
    intro z hz
    have h1 := Finset.mem_filter.mp (Finset.mem_filter.mp (hS hz)).1
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1.1).1, h1.2⟩
  have hM_pos : 1 ≤ M := by
    have : 2 ≤ M := (Nat.le_add_left 2 (4 * K_bad * L / p)).trans hM_ge
    omega
  have hlogBu_nn : 0 ≤ Real.log (B_u : ℝ) + 2 := by
    have : (1 : ℝ) ≤ (B_u : ℝ) := by exact_mod_cast hBu
    linarith [Real.log_nonneg this]
  have herr_nn : 0 ≤ 4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N := by
    exact add_nonneg (mul_nonneg (by norm_num) (Real.exp_nonneg _))
      (mul_nonneg (by norm_num) (pow_nonneg (by norm_num) _))
  set B_unit : ℝ :=
    48384 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * (J : ℝ) * B_max * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) +
    6272 * ((Nat.log 2 R_hi + 1 : ℕ) : ℝ) * ((L : ℝ) ^ 2 / ((p ^ 2 : ℕ) : ℝ)) ^ 2 * (R_hi : ℝ) *
      (4 * Real.exp (-(T_ξ ^ 2 / 4)) + 24 * (1 / 2 : ℝ) ^ N)
  have hBunit_nn : 0 ≤ B_unit := by positivity
  -- Coordinate bound `|u|, |v| ≤ M` for all `z ∈ S`
  have hcoord_M : ∀ z ∈ S, |seamUCoord p t₀ hp1 z| ≤ (M : ℤ) ∧ |seamVCoord p t₀ hp1 z| ≤ (M : ℤ) := by
    intro z hz
    rcases Finset.mem_filter.mp (hS_lat hz) with ⟨hzB, hzL⟩
    have hc := seamCoord_spec hp1 hzL
    have hzn : z2NormSq z ≤ 2 * (L : ℤ) ^ 2 := by
      have hpr := Finset.mem_product.mp (Finset.mem_filter.mp hzB).1
      have ha := abs_le.mp (abs_le.mpr (Finset.mem_Icc.mp hpr.1))
      have hb' := abs_le.mp (abs_le.mpr (Finset.mem_Icc.mp hpr.2))
      unfold z2NormSq; nlinarith
    have hv2_le : (z2NormSq v₂ : ℝ) ≤ (16 / 3 : ℝ) * (K_bad : ℝ) ^ 2 * (p : ℝ) ^ 2 := by
      have hpK : (p : ℝ) / (2 * (K_bad : ℝ)) ≤ ((p / K_bad : ℕ) : ℝ) := by
        have hdm := Nat.div_add_mod p K_bad
        have hml := Nat.mod_lt p (by omega : 0 < K_bad)
        have hge1 : 1 ≤ p / K_bad := Nat.div_pos (by omega) (by omega)
        have h1R : (p : ℝ) ≤ 2 * ((p / K_bad : ℕ) : ℝ) * (K_bad : ℝ) := by exact_mod_cast (by nlinarith : p ≤ 2 * (p / K_bad) * K_bad)
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (K_bad : ℝ))]; linarith
      have hv1_lb : ((p : ℝ) / (2 * (K_bad : ℝ))) ^ 2 ≤ (z2NormSq v₁ : ℝ) := by
        have h1 : (((p / K_bad : ℕ) : ℝ)) ^ 2 ≤ (z2NormSq v₁ : ℝ) := by
          have h1R := Int.cast_le (R := ℝ).mpr hgood_t0
          push_cast at h1R; exact h1R
        exact (pow_le_pow_left₀ (by positivity) hpK 2).trans h1
      have hprodR : 3 * (z2NormSq v₁ : ℝ) * (z2NormSq v₂ : ℝ) ≤ 4 * (p : ℝ) ^ 4 := by
        have h1 : 3 * (z2NormSq v₁ : ℝ) * (z2NormSq v₂ : ℝ) ≤ 4 * (((p ^ 2 : ℕ) : ℝ)) ^ 2 := by
          exact_mod_cast hb.2.2.2.2.2.2
        push_cast at h1; linarith
      have hv2_nn : 0 ≤ (z2NormSq v₂ : ℝ) := by exact_mod_cast (by linarith [hb.2.2.2.1, hb.2.2.2.2.1] : (0 : ℤ) ≤ z2NormSq v₂)
      have h3 : 3 * ((p : ℝ) / (2 * (K_bad : ℝ))) ^ 2 * (z2NormSq v₂ : ℝ) ≤ 4 * (p : ℝ) ^ 4 :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv1_lb (by norm_num)) hv2_nn).trans hprodR
      have h4K2 : (0 : ℝ) < 4 * (K_bad : ℝ) ^ 2 := by positivity
      have hrew : 3 * ((p : ℝ) / (2 * (K_bad : ℝ))) ^ 2 * (z2NormSq v₂ : ℝ) =
          (3 * (p : ℝ) ^ 2 * (z2NormSq v₂ : ℝ)) / (4 * (K_bad : ℝ) ^ 2) := by ring
      rw [hrew, div_le_iff₀ h4K2] at h3
      have hp2_pos : (0 : ℝ) < 3 * (p : ℝ) ^ 2 := by positivity
      nlinarith
    have hv1_le : (z2NormSq v₁ : ℝ) ≤ (16 / 3 : ℝ) * (K_bad : ℝ) ^ 2 * (p : ℝ) ^ 2 :=
      (by exact_mod_cast hb.2.2.2.2.1 : (z2NormSq v₁ : ℝ) ≤ (z2NormSq v₂ : ℝ)).trans hv2_le
    have h4KL : (4 * (K_bad : ℝ) * (L : ℝ) / (p : ℝ)) ≤ (M : ℝ) := by
      have hdiv : 4 * K_bad * L < (4 * K_bad * L / p + 1) * p := by
        have hlt := Nat.lt_mul_div_succ (4 * K_bad * L) hp.pos
        rw [mul_comm p] at hlt; exact hlt
      have h1R : 4 * (K_bad : ℝ) * (L : ℝ) ≤ ((4 * K_bad * L / p + 1 : ℕ) : ℝ) * (p : ℝ) := by exact_mod_cast hdiv.le
      have h2R : ((4 * K_bad * L / p + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 4 * K_bad * L / p + 1 ≤ M)
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < (p : ℝ))]
      exact h1R.trans (mul_le_mul_of_nonneg_right h2R (by positivity))
    have hbd : ∀ (c : ℤ) (Nsq : ℤ), 0 ≤ Nsq → (Nsq : ℝ) ≤ (16 / 3 : ℝ) * (K_bad : ℝ) ^ 2 * (p : ℝ) ^ 2 →
        c ^ 2 * ((p ^ 2 : ℕ) : ℤ) ^ 2 ≤ z2NormSq z * Nsq → |c| ≤ (M : ℤ) := by
      intro c Nsq hN hNR hc2
      have h1 : (c : ℝ) ^ 2 * (p : ℝ) ^ 4 ≤ 2 * (L : ℝ) ^ 2 * ((16 / 3 : ℝ) * (K_bad : ℝ) ^ 2 * (p : ℝ) ^ 2) := by
        have hZ : c ^ 2 * ((p ^ 2 : ℕ) : ℤ) ^ 2 ≤ 2 * (L : ℤ) ^ 2 * Nsq := hc2.trans (mul_le_mul_of_nonneg_right hzn hN)
        have hR : (c : ℝ) ^ 2 * (((p ^ 2 : ℕ) : ℝ)) ^ 2 ≤ 2 * (L : ℝ) ^ 2 * (Nsq : ℝ) := by exact_mod_cast hZ
        have hp4 : (((p ^ 2 : ℕ) : ℝ)) ^ 2 = (p : ℝ) ^ 4 := by push_cast; ring
        rw [hp4] at hR
        exact hR.trans (mul_le_mul_of_nonneg_left hNR (by positivity))
      have h2 : (c : ℝ) ^ 2 ≤ (4 * (K_bad : ℝ) * (L : ℝ) / (p : ℝ)) ^ 2 := by
        rw [div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < (p : ℝ) ^ 2)]
        have hstep : (c : ℝ) ^ 2 * (p : ℝ) ^ 2 * (p : ℝ) ^ 2 ≤ (16 * (K_bad : ℝ) ^ 2 * (L : ℝ) ^ 2) * (p : ℝ) ^ 2 := by
          calc (c : ℝ) ^ 2 * (p : ℝ) ^ 2 * (p : ℝ) ^ 2 = (c : ℝ) ^ 2 * (p : ℝ) ^ 4 := by ring
            _ ≤ 2 * (L : ℝ) ^ 2 * ((16 / 3 : ℝ) * (K_bad : ℝ) ^ 2 * (p : ℝ) ^ 2) := h1
            _ ≤ (16 * (K_bad : ℝ) ^ 2 * (L : ℝ) ^ 2) * (p : ℝ) ^ 2 := by
                have : 0 ≤ (K_bad : ℝ) ^ 2 * (L : ℝ) ^ 2 * (p : ℝ) ^ 2 := by positivity
                linarith
        have hrew : (4 * (K_bad : ℝ) * (L : ℝ)) ^ 2 = 16 * (K_bad : ℝ) ^ 2 * (L : ℝ) ^ 2 := by ring
        rw [hrew]
        exact le_of_mul_le_mul_right hstep (by positivity : (0 : ℝ) < (p : ℝ) ^ 2)
      have h3 : |(c : ℝ)| ≤ (M : ℝ) := by
        have : |(c : ℝ)| ≤ 4 * (K_bad : ℝ) * (L : ℝ) / (p : ℝ) := by
          rw [← sq_abs] at h2; nlinarith [abs_nonneg (c : ℝ), show (0 : ℝ) ≤ 4 * (K_bad : ℝ) * (L : ℝ) / (p : ℝ) by positivity]
        exact this.trans h4KL
      exact_mod_cast h3
    exact ⟨hbd _ _ (by linarith [hb.2.2.2.1, hb.2.2.2.2.1]) hv2_le hc.2.2.2.1,
      hbd _ _ (by linarith [hb.2.2.2.1]) hv1_le hc.2.2.2.2⟩
  unfold seamMainSepSum
  refine (norm_sum_le _ _).trans ?_
  have hper_g : ∀ g ∈ (Finset.Icc 1 G_bad).filter Odd,
      ‖∑ ℓ ∈ (Finset.Icc 1 G_bad).filter Odd, (ArithmeticFunction.moebius ℓ : ℂ) *
        ∑ e ∈ Finset.range (Nat.log 2 E_bad + 1),
          if 2 ^ e ≤ E_bad then
            ∑ z ∈ (S ×ˢ S).filter (fun z =>
                z2Det z.1 z.2 ≠ 0 ∧ seamUCoord p t₀ hp1 z.1 ≠ 0 ∧ seamUCoord p t₀ hp1 z.2 ≠ 0 ∧
                ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs),
              α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
          else 0‖ ≤
        2 * (G_bad : ℝ) ^ 3 * (B_sq : ℝ) ^ 4 * ((Nat.log 2 E_bad + 1 : ℕ) : ℝ) *
          (Real.log (B_u : ℝ) + 2) * B_unit := by
    intro g hg
    have hg1 : 1 ≤ g := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).1
    have hg_le : g ≤ G_bad := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).2
    have hg_odd : Odd g := (Finset.mem_filter.mp hg).2
    refine (norm_sum_le _ _).trans ?_
    have hper_l : ∀ ℓ ∈ (Finset.Icc 1 G_bad).filter Odd,
        ‖(ArithmeticFunction.moebius ℓ : ℂ) *
          ∑ e ∈ Finset.range (Nat.log 2 E_bad + 1),
            if 2 ^ e ≤ E_bad then
              ∑ z ∈ (S ×ˢ S).filter (fun z =>
                  z2Det z.1 z.2 ≠ 0 ∧ seamUCoord p t₀ hp1 z.1 ≠ 0 ∧ seamUCoord p t₀ hp1 z.2 ≠ 0 ∧
                  ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                  (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                  ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs),
                α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
            else 0‖ ≤
          2 * (G_bad : ℝ) ^ 2 * (B_sq : ℝ) ^ 4 * ((Nat.log 2 E_bad + 1 : ℕ) : ℝ) *
            (Real.log (B_u : ℝ) + 2) * B_unit := by
      intro ℓ _
      rw [norm_mul, Complex.norm_intCast]
      have hmu_l : |(ArithmeticFunction.moebius ℓ : ℝ)| ≤ 1 := by
        by_cases hs : Squarefree ℓ
        · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; push_cast; simp
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
      have hsum_e_le : ‖∑ e ∈ Finset.range (Nat.log 2 E_bad + 1),
            if 2 ^ e ≤ E_bad then
              ∑ z ∈ (S ×ˢ S).filter (fun z =>
                  z2Det z.1 z.2 ≠ 0 ∧ seamUCoord p t₀ hp1 z.1 ≠ 0 ∧ seamUCoord p t₀ hp1 z.2 ≠ 0 ∧
                  ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                  (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                  ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs),
                α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
            else 0‖ ≤
          2 * (G_bad : ℝ) ^ 2 * (B_sq : ℝ) ^ 4 * ((Nat.log 2 E_bad + 1 : ℕ) : ℝ) *
            (Real.log (B_u : ℝ) + 2) * B_unit := by
        refine (norm_sum_le _ _).trans ?_
        have hper_e : ∀ e ∈ Finset.range (Nat.log 2 E_bad + 1),
            ‖if 2 ^ e ≤ E_bad then
                ∑ z ∈ (S ×ˢ S).filter (fun z =>
                    z2Det z.1 z.2 ≠ 0 ∧ seamUCoord p t₀ hp1 z.1 ≠ 0 ∧ seamUCoord p t₀ hp1 z.2 ≠ 0 ∧
                    ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                    (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                    ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs),
                  α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
              else 0‖ ≤
            2 * (G_bad : ℝ) ^ 2 * (B_sq : ℝ) ^ 4 * (Real.log (B_u : ℝ) + 2) * B_unit := by
          intro e _
          by_cases he : 2 ^ e ≤ E_bad
          · rw [if_pos he]
            set S_gl := S.filter (fun z => seamUCoord p t₀ hp1 z ≠ 0 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.1)
            set coord : ℤ × ℤ → ℤ × ℤ := fun z => (seamUCoord p t₀ hp1 z, seamVCoord p t₀ hp1 z)
            set z_of : ℤ × ℤ → ℤ × ℤ := fun uv => (uv.1 * v₁.1 + uv.2 * v₂.1, uv.1 * v₁.2 + uv.2 * v₂.2)
            have hcoord_left : ∀ z ∈ S_gl, z_of (coord z) = z := fun z hz =>
              (seamCoord_spec hp1 (Finset.mem_filter.mp (hS_lat (Finset.mem_filter.mp hz).1)).2).1.symm
            have hcoord_inj : Set.InjOn coord (S_gl : Set (ℤ × ℤ)) := fun z₁ hz₁ z₂ hz₂ h => by
              rw [← hcoord_left z₁ hz₁, ← hcoord_left z₂ hz₂, h]
            set P_uv := S_gl.image coord
            have hP_uv_mem : ∀ uv ∈ P_uv, z_of uv ∈ S_gl ∧ coord (z_of uv) = uv := by
              intro uv huv
              rcases Finset.mem_image.mp huv with ⟨z, hz, rfl⟩
              exact ⟨(hcoord_left z hz).symm ▸ hz, congr_arg coord (hcoord_left z hz)⟩
            have hP_uv_ok : ∀ uv ∈ P_uv,
                let z := z_of uv
                z ∈ S ∧ seamUCoord p t₀ hp1 z = uv.1 ∧ seamVCoord p t₀ hp1 z = uv.2 ∧
                uv.1 ≠ 0 ∧ |uv.1| ≤ (M : ℤ) ∧ |uv.2| ≤ (M : ℤ) ∧ Int.gcd uv.1 uv.2 = 1 ∧ (g : ℤ) ∣ z.1 := by
              intro uv huv
              obtain ⟨hz_sgl, hrec⟩ := hP_uv_mem uv huv
              have hz_S := (Finset.mem_filter.mp hz_sgl).1
              have hz_lat := Finset.mem_filter.mp (hS_lat hz_S)
              have hu_eq : seamUCoord p t₀ hp1 (z_of uv) = uv.1 := congr_arg Prod.fst hrec
              have hv_eq : seamVCoord p t₀ hp1 (z_of uv) = uv.2 := congr_arg Prod.snd hrec
              have hM_bd := hcoord_M (z_of uv) hz_S
              have hprim := seamCoord_prim hp1 hz_lat.2 (Finset.mem_filter.mp hz_lat.1).2.1
              have hgd : (g : ℤ) ∣ (z_of uv).1 :=
                (Int.natCast_dvd.mpr (dvd_mul_right g ℓ)).trans (Finset.mem_filter.mp hz_sgl).2.2
              refine ⟨hz_S, hu_eq, hv_eq, hu_eq ▸ (Finset.mem_filter.mp hz_sgl).2.1,
                hu_eq ▸ hM_bd.1, hv_eq ▸ hM_bd.2, hu_eq ▸ hv_eq ▸ hprim, hgd⟩
            by_cases hSgl_ne : S_gl.Nonempty
            · obtain ⟨z₀, hz₀⟩ := hSgl_ne
              have hnp_g : ¬ p ∣ g := by
                intro hpg
                have hnd0 : ¬ (p : ℤ) ∣ z₀.1 :=
                  (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (hS (Finset.mem_filter.mp hz₀).1)).1).1).2
                have hgd0 : (g : ℤ) ∣ z₀.1 := (Int.natCast_dvd.mpr (dvd_mul_right g ℓ)).trans (Finset.mem_filter.mp hz₀).2.2
                exact hnd0 ((Int.natCast_dvd.mpr hpg).trans hgd0)
              have hcop_gp2 : Nat.Coprime g (p ^ 2) := (hp.coprime_iff_not_dvd.mpr hnp_g).symm.pow_right 2
              have hdet_uv : ∀ uv₁ ∈ P_uv, ∀ uv₂ ∈ P_uv,
                  z2Det (z_of uv₁) (z_of uv₂) = ((p ^ 2 : ℕ) : ℤ) * z2Det uv₁ uv₂ := fun _ _ _ _ => by
                dsimp only [z_of]; rw [z2Det_basis_mul, hb.2.2.1]; unfold z2Det; ring
              have hΔ'_uv : ∀ uv₁ ∈ P_uv, ∀ uv₂ ∈ P_uv,
                  (g : ℤ) ∣ z2Det uv₁ uv₂ ∧
                  (gImDet ⟨(z_of uv₁).1 / (g : ℤ), (z_of uv₁).2⟩ ⟨(z_of uv₂).1 / (g : ℤ), (z_of uv₂).2⟩).natAbs =
                    p ^ 2 * ((z2Det uv₁ uv₂).natAbs / g) := by
                intro uv₁ h1 uv₂ h2
                have hd1 := (hP_uv_ok uv₁ h1).2.2.2.2.2.2.2
                have hd2 := (hP_uv_ok uv₂ h2).2.2.2.2.2.2.2
                have hmul : (g : ℤ) * gImDet ⟨(z_of uv₁).1 / (g : ℤ), (z_of uv₁).2⟩
                    ⟨(z_of uv₂).1 / (g : ℤ), (z_of uv₂).2⟩ = ((p ^ 2 : ℕ) : ℤ) * z2Det uv₁ uv₂ := by
                  rw [← hdet_uv uv₁ h1 uv₂ h2]; unfold gImDet z2Det
                  simp only [Zsqrtd.im_mul, Zsqrtd.star_mk]
                  have ha1 : (g : ℤ) * ((z_of uv₁).1 / (g : ℤ)) = (z_of uv₁).1 := Int.mul_ediv_cancel' hd1
                  have ha2 : (g : ℤ) * ((z_of uv₂).1 / (g : ℤ)) = (z_of uv₂).1 := Int.mul_ediv_cancel' hd2
                  have h3 : (g : ℤ) * (((z_of uv₁).1 / (g : ℤ)) * (z_of uv₂).2 + -(z_of uv₁).2 * ((z_of uv₂).1 / (g : ℤ))) =
                      ((g : ℤ) * ((z_of uv₁).1 / (g : ℤ))) * (z_of uv₂).2 - (z_of uv₁).2 * ((g : ℤ) * ((z_of uv₂).1 / (g : ℤ))) := by ring
                  rw [h3, ha1, ha2]
                have hg_dvd_prod : g ∣ p ^ 2 * (z2Det uv₁ uv₂).natAbs := by
                  have := congr_arg Int.natAbs hmul; simp only [Int.natAbs_mul, Int.natAbs_natCast] at this
                  exact ⟨_, this.symm⟩
                have hg_dvd_det : g ∣ (z2Det uv₁ uv₂).natAbs := hcop_gp2.dvd_of_dvd_mul_left hg_dvd_prod
                have hnat : (gImDet ⟨(z_of uv₁).1 / (g : ℤ), (z_of uv₁).2⟩ ⟨(z_of uv₂).1 / (g : ℤ), (z_of uv₂).2⟩).natAbs =
                    p ^ 2 * ((z2Det uv₁ uv₂).natAbs / g) := by
                  have h1' := congr_arg Int.natAbs hmul
                  simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1'
                  have h2' := congr_arg (· / g) h1'
                  rw [Nat.mul_div_cancel_left _ (by omega : 0 < g), Nat.mul_div_assoc _ hg_dvd_det] at h2'
                  exact h2'
                exact ⟨Int.natCast_dvd.mpr hg_dvd_det, hnat⟩
              let E_slice : ℕ → ℂ := fun e' =>
                ∑ h ∈ g.divisors, (ArithmeticFunction.moebius h : ℂ) *
                  ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
                    ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
                      ∑ uv₁ ∈ P_uv, ∑ uv₂ ∈ P_uv,
                        if z2Det uv₁ uv₂ ≠ 0 then
                          let z₁ := z_of uv₁; let z₂ := z_of uv₂
                          (α z₁ * (seamSpinF1 g e z₁ : ℂ)) * (starRingEnd ℂ (α z₂) * (seamSpinF2 g e z₂ : ℂ)) *
                            ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                                r.divisors.card ≤ T_bad ∧
                                Nat.gcd (r / Nat.gcd r (g * (Nat.lcm (k ^ 2) h * m' ^ 2))) uv₁.1.natAbs ≤ B_u),
                              if ((g * 2 ^ e' * (Nat.lcm (k ^ 2) h * m' ^ 2) * r_sf : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ then
                                ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) /
                                    (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * (r_sf : ℝ))) ^ 2)) : ℝ) : ℂ) *
                                (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) r_sf : ℂ)
                              else 0
                        else 0
              have hdiff_e : (∑ z ∈ (S ×ˢ S).filter (fun z =>
                    z2Det z.1 z.2 ≠ 0 ∧ seamUCoord p t₀ hp1 z.1 ≠ 0 ∧ seamUCoord p t₀ hp1 z.2 ≠ 0 ∧
                    ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                    (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                    ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs),
                  α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2) =
                  E_slice e - E_slice (e + 1) := by
                have hLHS_uv : (∑ z ∈ (S ×ˢ S).filter (fun z =>
                      z2Det z.1 z.2 ≠ 0 ∧ seamUCoord p t₀ hp1 z.1 ≠ 0 ∧ seamUCoord p t₀ hp1 z.2 ≠ 0 ∧
                      ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                      (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                      ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs),
                    α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2) =
                    ∑ uv₁ ∈ P_uv, ∑ uv₂ ∈ P_uv,
                      if z2Det uv₁ uv₂ ≠ 0 ∧
                          ((g * 2 ^ e : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ ∧ ¬ ((g * 2 ^ (e + 1) : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ then
                        α (z_of uv₁) * starRingEnd ℂ (α (z_of uv₂)) *
                          seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 (z_of uv₁) (z_of uv₂)
                      else 0 := by
                  rw [← Finset.sum_product']
                  have hsub_sgl : (S ×ˢ S).filter (fun z =>
                        z2Det z.1 z.2 ≠ 0 ∧ seamUCoord p t₀ hp1 z.1 ≠ 0 ∧ seamUCoord p t₀ hp1 z.2 ≠ 0 ∧
                        ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                        (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                        ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs) =
                      (S_gl ×ˢ S_gl).filter (fun z =>
                        z2Det z.1 z.2 ≠ 0 ∧
                        (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                        ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs) := by
                    ext z; simp only [S_gl, Finset.mem_filter, Finset.mem_product]; tauto
                  rw [hsub_sgl, Finset.sum_filter]
                  have hbij : P_uv ×ˢ P_uv = (S_gl ×ˢ S_gl).image (fun z => (coord z.1, coord z.2)) := by
                    ext ⟨u₁, u₂⟩; simp only [P_uv, Finset.mem_product, Finset.mem_image]
                    exact ⟨fun ⟨⟨z₁, hz1, h1⟩, ⟨z₂, hz2, h2⟩⟩ => ⟨(z₁, z₂), ⟨hz1, hz2⟩, Prod.ext h1 h2⟩,
                      fun ⟨⟨z₁, z₂⟩, ⟨hz1, hz2⟩, h⟩ => ⟨⟨z₁, hz1, congr_arg Prod.fst h⟩, ⟨z₂, hz2, congr_arg Prod.snd h⟩⟩⟩
                  rw [hbij, Finset.sum_image (fun a ha b hb h => Prod.ext
                    (hcoord_inj (Finset.mem_product.mp ha).1 (Finset.mem_product.mp hb).1 (congr_arg Prod.fst h))
                    (hcoord_inj (Finset.mem_product.mp ha).2 (Finset.mem_product.mp hb).2 (congr_arg Prod.snd h)))]
                  refine Finset.sum_congr rfl (fun z hz => ?_)
                  rcases Finset.mem_product.mp hz with ⟨hz1, hz2⟩
                  have hu1 : coord z.1 ∈ P_uv := Finset.mem_image_of_mem coord hz1
                  have hu2 : coord z.2 ∈ P_uv := Finset.mem_image_of_mem coord hz2
                  have hrec1 := hcoord_left z.1 hz1; have hrec2 := hcoord_left z.2 hz2
                  have hdet0 := hdet_uv (coord z.1) hu1 (coord z.2) hu2; rw [hrec1, hrec2] at hdet0
                  have hne_iff : z2Det z.1 z.2 ≠ 0 ↔ z2Det (coord z.1) (coord z.2) ≠ 0 := by
                    rw [hdet0, mul_ne_zero_iff]; simp [hp.ne_zero]
                  have hΔ'0 := hΔ'_uv (coord z.1) hu1 (coord z.2) hu2; rw [hrec1, hrec2] at hΔ'0
                  have h2_iff : ∀ k : ℕ, (2 ^ k * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ↔
                      ((g * 2 ^ k : ℕ) : ℤ) ∣ z2Det (coord z.1) (coord z.2) := by
                    intro k
                    rw [hΔ'0.2, mul_comm (2 ^ k) (p ^ 2), mul_dvd_mul_iff_left (by positivity : p ^ 2 ≠ 0), Int.natCast_dvd]
                    have hg_nat : g ∣ (z2Det (coord z.1) (coord z.2)).natAbs := Int.natCast_dvd.mp hΔ'0.1
                    constructor
                    · rintro ⟨m, hm⟩; refine ⟨m, ?_⟩
                      calc (z2Det (coord z.1) (coord z.2)).natAbs = g * ((z2Det (coord z.1) (coord z.2)).natAbs / g) :=
                            (Nat.mul_div_cancel' hg_nat).symm
                        _ = g * (2 ^ k * m) := by rw [hm]
                        _ = g * 2 ^ k * m := by ring
                    · rintro ⟨m, hm⟩; refine ⟨m, ?_⟩
                      have := congr_arg (· / g) hm
                      rw [mul_assoc, Nat.mul_div_cancel_left _ (by omega : 0 < g)] at this; exact this
                  have h2e_iff := h2_iff e
                  have h2e1_iff := h2_iff (e + 1)
                  by_cases ha' : z2Det z.1 z.2 ≠ 0 ∧
                      (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                      ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs
                  · have hb' : z2Det (coord z.1) (coord z.2) ≠ 0 ∧
                        ((g * 2 ^ e : ℕ) : ℤ) ∣ z2Det (coord z.1) (coord z.2) ∧
                        ¬ ((g * 2 ^ (e + 1) : ℕ) : ℤ) ∣ z2Det (coord z.1) (coord z.2) :=
                      ⟨hne_iff.mp ha'.1, h2e_iff.mp ha'.2.1, mt h2e1_iff.mpr ha'.2.2⟩
                    rw [if_pos ha', if_pos hb', hrec1, hrec2]
                  · have hnb' : ¬ (z2Det (coord z.1) (coord z.2) ≠ 0 ∧
                        ((g * 2 ^ e : ℕ) : ℤ) ∣ z2Det (coord z.1) (coord z.2) ∧
                        ¬ ((g * 2 ^ (e + 1) : ℕ) : ℤ) ∣ z2Det (coord z.1) (coord z.2)) :=
                      fun hb' => ha' ⟨hne_iff.mpr hb'.1, h2e_iff.mpr hb'.2.1, mt h2e1_iff.mp hb'.2.2⟩
                    rw [if_neg ha', if_neg hnb']
                rw [hLHS_uv]
                have hE_pull : ∀ e' : ℕ, E_slice e' =
                    ∑ uv₁ ∈ P_uv, ∑ uv₂ ∈ P_uv,
                      if z2Det uv₁ uv₂ ≠ 0 then
                        let z₁ := z_of uv₁; let z₂ := z_of uv₂
                        (α z₁ * (seamSpinF1 g e z₁ : ℂ)) * (starRingEnd ℂ (α z₂) * (seamSpinF2 g e z₂ : ℂ)) *
                          ∑ h ∈ g.divisors, (ArithmeticFunction.moebius h : ℂ) *
                            ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
                              ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
                                ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                                    r.divisors.card ≤ T_bad ∧
                                    Nat.gcd (r / Nat.gcd r (g * (Nat.lcm (k ^ 2) h * m' ^ 2))) uv₁.1.natAbs ≤ B_u),
                                  if ((g * 2 ^ e' * (Nat.lcm (k ^ 2) h * m' ^ 2) * r_sf : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ then
                                    ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) /
                                        (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * (r_sf : ℝ))) ^ 2)) : ℝ) : ℂ) *
                                    (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) r_sf : ℂ)
                                  else 0
                      else 0 := by
                  intro e'; dsimp only [E_slice]
                  simp_rw [← Finset.sum_product' (s := P_uv) (t := P_uv)]
                  have h1 : ∀ h ∈ g.divisors, ∀ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
                      (∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
                        ∑ uv ∈ P_uv ×ˢ P_uv,
                          if z2Det uv.1 uv.2 ≠ 0 then
                            let z₁ := z_of uv.1; let z₂ := z_of uv.2
                            (α z₁ * (seamSpinF1 g e z₁ : ℂ)) * (starRingEnd ℂ (α z₂) * (seamSpinF2 g e z₂ : ℂ)) *
                              ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                                  r.divisors.card ≤ T_bad ∧
                                  Nat.gcd (r / Nat.gcd r (g * (Nat.lcm (k ^ 2) h * m' ^ 2))) uv.1.1.natAbs ≤ B_u),
                                if ((g * 2 ^ e' * (Nat.lcm (k ^ 2) h * m' ^ 2) * r_sf : ℕ) : ℤ) ∣ z2Det uv.1 uv.2 then
                                  ((Real.exp (-(Real.log (((z2Det uv.1 uv.2).natAbs : ℝ) /
                                      (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * (r_sf : ℝ))) ^ 2)) : ℝ) : ℂ) *
                                  (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) r_sf : ℂ)
                                else 0
                          else 0) =
                      ∑ uv ∈ P_uv ×ˢ P_uv,
                        if z2Det uv.1 uv.2 ≠ 0 then
                          let z₁ := z_of uv.1; let z₂ := z_of uv.2
                          (α z₁ * (seamSpinF1 g e z₁ : ℂ)) * (starRingEnd ℂ (α z₂) * (seamSpinF2 g e z₂ : ℂ)) *
                            ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
                              ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                                  r.divisors.card ≤ T_bad ∧
                                  Nat.gcd (r / Nat.gcd r (g * (Nat.lcm (k ^ 2) h * m' ^ 2))) uv.1.1.natAbs ≤ B_u),
                                if ((g * 2 ^ e' * (Nat.lcm (k ^ 2) h * m' ^ 2) * r_sf : ℕ) : ℤ) ∣ z2Det uv.1 uv.2 then
                                  ((Real.exp (-(Real.log (((z2Det uv.1 uv.2).natAbs : ℝ) /
                                      (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * (r_sf : ℝ))) ^ 2)) : ℝ) : ℂ) *
                                  (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) r_sf : ℂ)
                                else 0
                        else 0 := by
                    intro h _ m' _; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
                    refine Finset.sum_congr rfl (fun uv _ => ?_)
                    by_cases hc : z2Det uv.1 uv.2 ≠ 0
                    · rw [if_pos hc]
                      refine Finset.sum_congr rfl (fun k _ => by
                        rw [if_pos hc, Finset.mul_sum]
                        exact Finset.sum_congr rfl (fun _ _ => by ring))
                    · rw [if_neg hc]
                      exact Finset.sum_eq_zero (fun k _ => by rw [if_neg hc, mul_zero])
                  rw [Finset.sum_congr rfl (fun h hh => congr_arg _ (Finset.sum_congr rfl (fun m' hm' => h1 h hh m' hm')))]
                  have h2 : ∀ h ∈ g.divisors,
                      ((ArithmeticFunction.moebius h : ℂ) *
                        ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
                          ∑ uv ∈ P_uv ×ˢ P_uv,
                            if z2Det uv.1 uv.2 ≠ 0 then
                              let z₁ := z_of uv.1; let z₂ := z_of uv.2
                              (α z₁ * (seamSpinF1 g e z₁ : ℂ)) * (starRingEnd ℂ (α z₂) * (seamSpinF2 g e z₂ : ℂ)) *
                                ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
                                  ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                                      r.divisors.card ≤ T_bad ∧
                                      Nat.gcd (r / Nat.gcd r (g * (Nat.lcm (k ^ 2) h * m' ^ 2))) uv.1.1.natAbs ≤ B_u),
                                    if ((g * 2 ^ e' * (Nat.lcm (k ^ 2) h * m' ^ 2) * r_sf : ℕ) : ℤ) ∣ z2Det uv.1 uv.2 then
                                      ((Real.exp (-(Real.log (((z2Det uv.1 uv.2).natAbs : ℝ) /
                                          (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * (r_sf : ℝ))) ^ 2)) : ℝ) : ℂ) *
                                      (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) r_sf : ℂ)
                                    else 0
                            else 0) =
                      ∑ uv ∈ P_uv ×ˢ P_uv,
                        if z2Det uv.1 uv.2 ≠ 0 then
                          let z₁ := z_of uv.1; let z₂ := z_of uv.2
                          (α z₁ * (seamSpinF1 g e z₁ : ℂ)) * (starRingEnd ℂ (α z₂) * (seamSpinF2 g e z₂ : ℂ)) *
                            ((ArithmeticFunction.moebius h : ℂ) *
                              ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
                                ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
                                  ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                                      r.divisors.card ≤ T_bad ∧
                                      Nat.gcd (r / Nat.gcd r (g * (Nat.lcm (k ^ 2) h * m' ^ 2))) uv.1.1.natAbs ≤ B_u),
                                    if ((g * 2 ^ e' * (Nat.lcm (k ^ 2) h * m' ^ 2) * r_sf : ℕ) : ℤ) ∣ z2Det uv.1 uv.2 then
                                      ((Real.exp (-(Real.log (((z2Det uv.1 uv.2).natAbs : ℝ) /
                                          (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * (r_sf : ℝ))) ^ 2)) : ℝ) : ℂ) *
                                      (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) r_sf : ℂ)
                                    else 0)
                        else 0 := by
                    intro h _; rw [Finset.sum_comm, Finset.mul_sum]
                    refine Finset.sum_congr rfl (fun uv _ => ?_)
                    by_cases hc : z2Det uv.1 uv.2 ≠ 0
                    · rw [if_pos hc]
                      have hsum : (∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
                          if z2Det uv.1 uv.2 ≠ 0 then
                            let z₁ := z_of uv.1; let z₂ := z_of uv.2
                            (α z₁ * (seamSpinF1 g e z₁ : ℂ)) * (starRingEnd ℂ (α z₂) * (seamSpinF2 g e z₂ : ℂ)) *
                              ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
                                ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                                    r.divisors.card ≤ T_bad ∧
                                    Nat.gcd (r / Nat.gcd r (g * (Nat.lcm (k ^ 2) h * m' ^ 2))) uv.1.1.natAbs ≤ B_u),
                                  if ((g * 2 ^ e' * (Nat.lcm (k ^ 2) h * m' ^ 2) * r_sf : ℕ) : ℤ) ∣ z2Det uv.1 uv.2 then
                                    ((Real.exp (-(Real.log (((z2Det uv.1 uv.2).natAbs : ℝ) /
                                        (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * (r_sf : ℝ))) ^ 2)) : ℝ) : ℂ) *
                                    (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) r_sf : ℂ)
                                  else 0
                          else 0) =
                          (α (z_of uv.1) * (seamSpinF1 g e (z_of uv.1) : ℂ)) *
                            (starRingEnd ℂ (α (z_of uv.2)) * (seamSpinF2 g e (z_of uv.2) : ℂ)) *
                            ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
                              ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
                                ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                                    r.divisors.card ≤ T_bad ∧
                                    Nat.gcd (r / Nat.gcd r (g * (Nat.lcm (k ^ 2) h * m' ^ 2))) uv.1.1.natAbs ≤ B_u),
                                  if ((g * 2 ^ e' * (Nat.lcm (k ^ 2) h * m' ^ 2) * r_sf : ℕ) : ℤ) ∣ z2Det uv.1 uv.2 then
                                    ((Real.exp (-(Real.log (((z2Det uv.1 uv.2).natAbs : ℝ) /
                                        (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * (r_sf : ℝ))) ^ 2)) : ℝ) : ℂ) *
                                    (jacobiSym (((z_of uv.1).1 / (g : ℤ)) * ((z_of uv.2).1 / (g : ℤ))) r_sf : ℂ)
                                  else 0 := by
                        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun m' _ => by rw [if_pos hc])
                      rw [hsum]; ring
                    · rw [if_neg hc]
                      have h0 : (∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
                          if z2Det uv.1 uv.2 ≠ 0 then
                            let z₁ := z_of uv.1; let z₂ := z_of uv.2
                            (α z₁ * (seamSpinF1 g e z₁ : ℂ)) * (starRingEnd ℂ (α z₂) * (seamSpinF2 g e z₂ : ℂ)) *
                              ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
                                ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                                    r.divisors.card ≤ T_bad ∧
                                    Nat.gcd (r / Nat.gcd r (g * (Nat.lcm (k ^ 2) h * m' ^ 2))) uv.1.1.natAbs ≤ B_u),
                                  if ((g * 2 ^ e' * (Nat.lcm (k ^ 2) h * m' ^ 2) * r_sf : ℕ) : ℤ) ∣ z2Det uv.1 uv.2 then
                                    ((Real.exp (-(Real.log (((z2Det uv.1 uv.2).natAbs : ℝ) /
                                        (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * (r_sf : ℝ))) ^ 2)) : ℝ) : ℂ) *
                                    (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) r_sf : ℂ)
                                  else 0
                          else 0) = 0 := Finset.sum_eq_zero (fun _ _ => if_neg hc)
                      rw [h0, mul_zero]
                  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
                  refine Finset.sum_congr rfl (fun uv _ => ?_)
                  by_cases hc : z2Det uv.1 uv.2 ≠ 0
                  · rw [if_pos hc, Finset.mul_sum]
                    exact Finset.sum_congr rfl (fun h _ => by rw [if_pos hc])
                  · rw [if_neg hc]; exact Finset.sum_eq_zero (fun _ _ => if_neg hc)
                rw [hE_pull e, hE_pull (e + 1), ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl (fun uv₁ huv₁ => ?_)
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl (fun uv₂ huv₂ => ?_)
                by_cases hne : z2Det uv₁ uv₂ ≠ 0
                · rw [if_pos hne, if_pos hne]
                  set z₁ := z_of uv₁; set z₂ := z_of uv₂
                  have h1_ok := hP_uv_ok uv₁ huv₁; have h2_ok := hP_uv_ok uv₂ huv₂
                  have hz1_f := Finset.mem_filter.mp (hS h1_ok.1); have hz2_f := Finset.mem_filter.mp (hS h2_ok.1)
                  have hz1_B := (Finset.mem_filter.mp (Finset.mem_filter.mp hz1_f.1).1).1
                  have hz2_B := (Finset.mem_filter.mp (Finset.mem_filter.mp hz2_f.1).1).1
                  have hspin_eq : seamSpinFac g e z₁ z₂ = seamSpinF1 g e z₁ * seamSpinF2 g e z₂ :=
                    seamSpinFac_rank1_of_same_mod4_sign hg_odd (Finset.mem_filter.mp hz1_B).2.2 (Finset.mem_filter.mp hz2_B).2.2
                      h1_ok.2.2.2.2.2.2.2 h2_ok.2.2.2.2.2.2.2 (hz1_f.2.1.trans hz2_f.2.1.symm) (hz1_f.2.2.trans hz2_f.2.2.symm)
                  have hΔ'0 := hΔ'_uv uv₁ huv₁ uv₂ huv₂
                  have hdvd_split : ∀ (e' M_odd : ℕ), e' = e ∨ e' = e + 1 → Odd M_odd →
                      (((g * 2 ^ e' * M_odd : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ ↔
                        ((g * 2 ^ e' : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ ∧
                        M_odd ∣ ((gImDet ⟨z₁.1 / (g : ℤ), z₁.2⟩ ⟨z₂.1 / (g : ℤ), z₂.2⟩).natAbs / (2 ^ e * p ^ 2))) := by
                    intro e' M_odd he' hModd
                    have hq_eq : (gImDet ⟨z₁.1 / (g : ℤ), z₁.2⟩ ⟨z₂.1 / (g : ℤ), z₂.2⟩).natAbs / (2 ^ e * p ^ 2) =
                        (z2Det uv₁ uv₂).natAbs / (g * 2 ^ e) := by
                      rw [hΔ'0.2, mul_comm (2 ^ e) (p ^ 2), Nat.mul_div_mul_left _ _ (by positivity : 0 < p ^ 2),
                        Nat.div_div_eq_div_mul]
                    rw [hq_eq, Int.natCast_dvd, Int.natCast_dvd]
                    constructor
                    · intro hd
                      have h1 : g * 2 ^ e' ∣ (z2Det uv₁ uv₂).natAbs := (dvd_mul_right _ _).trans hd
                      have h2 : g * 2 ^ e * M_odd ∣ (z2Det uv₁ uv₂).natAbs := by
                        rcases he' with he'0 | he'1
                        · rwa [he'0] at hd
                        · rw [he'1] at hd
                          exact (mul_dvd_mul_right (mul_dvd_mul_left g (pow_dvd_pow 2 (Nat.le_succ e))) M_odd).trans hd
                      rcases h2 with ⟨t, ht⟩
                      refine ⟨h1, ⟨t, ?_⟩⟩
                      have := congr_arg (· / (g * 2 ^ e)) ht
                      rw [mul_assoc, Nat.mul_div_cancel_left _ (by positivity : 0 < g * 2 ^ e)] at this; exact this
                    · rintro ⟨h1, hM⟩
                      have hge : g * 2 ^ e ∣ (z2Det uv₁ uv₂).natAbs := by
                        rcases he' with he'0 | he'1
                        · rwa [he'0] at h1
                        · rw [he'1] at h1
                          exact (mul_dvd_mul_left g (pow_dvd_pow 2 (Nat.le_succ e))).trans h1
                      rcases he' with he'0 | he'1
                      · rw [he'0]
                        rcases hM with ⟨t, ht⟩; refine ⟨t, ?_⟩
                        calc (z2Det uv₁ uv₂).natAbs = g * 2 ^ e * ((z2Det uv₁ uv₂).natAbs / (g * 2 ^ e)) :=
                              (Nat.mul_div_cancel' hge).symm
                          _ = g * 2 ^ e * (M_odd * t) := by rw [ht]
                          _ = g * 2 ^ e * M_odd * t := by ring
                      · rw [he'1] at h1 ⊢
                        have h2d : 2 ∣ ((z2Det uv₁ uv₂).natAbs / (g * 2 ^ e)) := by
                          rcases h1 with ⟨t, ht⟩; refine ⟨t, ?_⟩
                          have hrew : g * 2 ^ (e + 1) * t = g * 2 ^ e * (2 * t) := by rw [pow_succ]; ring
                          rw [hrew] at ht
                          have := congr_arg (· / (g * 2 ^ e)) ht
                          rw [Nat.mul_div_cancel_left _ (by positivity : 0 < g * 2 ^ e)] at this; exact this
                        rcases (Nat.coprime_two_left.mpr hModd).mul_dvd_of_dvd_of_dvd h2d hM with ⟨t, ht⟩
                        refine ⟨t, ?_⟩
                        calc (z2Det uv₁ uv₂).natAbs = g * 2 ^ e * ((z2Det uv₁ uv₂).natAbs / (g * 2 ^ e)) :=
                              (Nat.mul_div_cancel' hge).symm
                          _ = g * 2 ^ e * (2 * M_odd * t) := by rw [ht]
                          _ = g * 2 ^ (e + 1) * M_odd * t := by rw [pow_succ]; ring
                  dsimp only
                  change (if z2Det uv₁ uv₂ ≠ 0 ∧ ((g * 2 ^ e : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ ∧
                      ¬ ((g * 2 ^ (e + 1) : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ then
                    α z₁ * starRingEnd ℂ (α z₂) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z₁ z₂
                  else 0) =
                  (α z₁ * (seamSpinF1 g e z₁ : ℂ)) * (starRingEnd ℂ (α z₂) * (seamSpinF2 g e z₂ : ℂ)) *
                    (∑ h ∈ g.divisors, (ArithmeticFunction.moebius h : ℂ) *
                      ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
                        ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
                          ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                              r.divisors.card ≤ T_bad ∧
                              Nat.gcd (r / Nat.gcd r (g * (Nat.lcm (k ^ 2) h * m' ^ 2))) uv₁.1.natAbs ≤ B_u),
                            if ((g * 2 ^ e * (Nat.lcm (k ^ 2) h * m' ^ 2) * r_sf : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ then
                              ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) /
                                  (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * (r_sf : ℝ))) ^ 2)) : ℝ) : ℂ) *
                              (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) r_sf : ℂ)
                            else 0) -
                  (α z₁ * (seamSpinF1 g e z₁ : ℂ)) * (starRingEnd ℂ (α z₂) * (seamSpinF2 g e z₂ : ℂ)) *
                    (∑ h ∈ g.divisors, (ArithmeticFunction.moebius h : ℂ) *
                      ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
                        ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
                          ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                              r.divisors.card ≤ T_bad ∧
                              Nat.gcd (r / Nat.gcd r (g * (Nat.lcm (k ^ 2) h * m' ^ 2))) uv₁.1.natAbs ≤ B_u),
                            if ((g * 2 ^ (e + 1) * (Nat.lcm (k ^ 2) h * m' ^ 2) * r_sf : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ then
                              ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) /
                                  (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * (r_sf : ℝ))) ^ 2)) : ℝ) : ℂ) *
                              (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) r_sf : ℂ)
                            else 0)
                  by_cases h2e : ((g * 2 ^ e : ℕ) : ℤ) ∣ z2Det uv₁ uv₂
                  · by_cases h2e1 : ((g * 2 ^ (e + 1) : ℕ) : ℤ) ∣ z2Det uv₁ uv₂
                    · rw [if_neg (fun hc => hc.2.2 h2e1)]
                      suffices hsame : (∑ h ∈ g.divisors, (ArithmeticFunction.moebius h : ℂ) *
                            ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
                              ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
                                ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                                    r.divisors.card ≤ T_bad ∧
                                    Nat.gcd (r / Nat.gcd r (g * (Nat.lcm (k ^ 2) h * m' ^ 2))) uv₁.1.natAbs ≤ B_u),
                                  if ((g * 2 ^ e * (Nat.lcm (k ^ 2) h * m' ^ 2) * r_sf : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ then
                                    ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) /
                                        (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * (r_sf : ℝ))) ^ 2)) : ℝ) : ℂ) *
                                    (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) r_sf : ℂ)
                                  else 0) =
                          ∑ h ∈ g.divisors, (ArithmeticFunction.moebius h : ℂ) *
                            ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
                              ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
                                ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                                    r.divisors.card ≤ T_bad ∧
                                    Nat.gcd (r / Nat.gcd r (g * (Nat.lcm (k ^ 2) h * m' ^ 2))) uv₁.1.natAbs ≤ B_u),
                                  if ((g * 2 ^ (e + 1) * (Nat.lcm (k ^ 2) h * m' ^ 2) * r_sf : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ then
                                    ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) /
                                        (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * (r_sf : ℝ))) ^ 2)) : ℝ) : ℂ) *
                                    (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) r_sf : ℂ)
                                  else 0 by rw [hsame, sub_self]
                      refine Finset.sum_congr rfl (fun h hh => congr_arg _ (Finset.sum_congr rfl (fun m' hm' =>
                        Finset.sum_congr rfl (fun k hk => congr_arg _ (Finset.sum_congr
                          (by ext r; simp only [Finset.mem_filter]) (fun r_sf hr_sf => ?_))))))
                      have hh_odd : Odd h := by rcases (Nat.mem_divisors.mp hh).1 with ⟨t, ht⟩; exact (Nat.odd_mul.mp (ht ▸ hg_odd)).1
                      have hm'_odd : Odd m' := (Finset.mem_filter.mp hm').2
                      have hk_odd : Odd k := by simp only [oddSqf, Finset.mem_filter] at hk; exact hk.2.1
                      have hr_odd : Odd r_sf := by
                        have h1 := (Finset.mem_filter.mp hr_sf).1
                        simp only [oddSqf, Finset.mem_filter] at h1; exact h1.2.1
                      have hModd : Odd (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) := by
                        have hlcm : Odd (Nat.lcm (k ^ 2) h) := by
                          rcases Nat.lcm_dvd_mul (k ^ 2) h with ⟨t, ht⟩
                          exact (Nat.odd_mul.mp (ht ▸ (hk_odd.pow.mul hh_odd))).1
                        exact (hlcm.mul hm'_odd.pow).mul hr_odd
                      have h1 := hdvd_split e (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) (Or.inl rfl) hModd
                      have h2 := hdvd_split (e + 1) (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) (Or.inr rfl) hModd
                      have hr1 : g * 2 ^ e * (Nat.lcm (k ^ 2) h * m' ^ 2) * r_sf =
                          g * 2 ^ e * (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) := by ring
                      have hr2 : g * 2 ^ (e + 1) * (Nat.lcm (k ^ 2) h * m' ^ 2) * r_sf =
                          g * 2 ^ (e + 1) * (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) := by ring
                      rw [hr1, hr2]
                      by_cases hdq : (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣
                          ((gImDet ⟨z₁.1 / (g : ℤ), z₁.2⟩ ⟨z₂.1 / (g : ℤ), z₂.2⟩).natAbs / (2 ^ e * p ^ 2))
                      · rw [if_pos (h1.mpr ⟨h2e, hdq⟩), if_pos (h2.mpr ⟨h2e1, hdq⟩)]
                      · rw [if_neg (fun hc => hdq (h1.mp hc).2), if_neg (fun hc => hdq (h2.mp hc).2)]
                    · rw [if_pos ⟨hne, h2e, h2e1⟩]
                      have hE1_zero : (∑ h ∈ g.divisors, (ArithmeticFunction.moebius h : ℂ) *
                            ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
                              ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
                                ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                                    r.divisors.card ≤ T_bad ∧
                                    Nat.gcd (r / Nat.gcd r (g * (Nat.lcm (k ^ 2) h * m' ^ 2))) uv₁.1.natAbs ≤ B_u),
                                  if ((g * 2 ^ (e + 1) * (Nat.lcm (k ^ 2) h * m' ^ 2) * r_sf : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ then
                                    ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) /
                                        (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * (r_sf : ℝ))) ^ 2)) : ℝ) : ℂ) *
                                    (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) r_sf : ℂ)
                                  else 0) = 0 := by
                        refine Finset.sum_eq_zero (fun h _ => ?_)
                        have h0 : (∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
                            ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
                              ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                                  r.divisors.card ≤ T_bad ∧
                                  Nat.gcd (r / Nat.gcd r (g * (Nat.lcm (k ^ 2) h * m' ^ 2))) uv₁.1.natAbs ≤ B_u),
                                if ((g * 2 ^ (e + 1) * (Nat.lcm (k ^ 2) h * m' ^ 2) * r_sf : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ then
                                  ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) /
                                      (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * (r_sf : ℝ))) ^ 2)) : ℝ) : ℂ) *
                                  (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) r_sf : ℂ)
                                else 0) = 0 := Finset.sum_eq_zero (fun m' _ => Finset.sum_eq_zero (fun k _ => by
                          have hi0 : (∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                                r.divisors.card ≤ T_bad ∧
                                Nat.gcd (r / Nat.gcd r (g * (Nat.lcm (k ^ 2) h * m' ^ 2))) uv₁.1.natAbs ≤ B_u),
                              if ((g * 2 ^ (e + 1) * (Nat.lcm (k ^ 2) h * m' ^ 2) * r_sf : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ then
                                ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) /
                                    (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * (r_sf : ℝ))) ^ 2)) : ℝ) : ℂ) *
                                (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) r_sf : ℂ)
                              else 0) = 0 := Finset.sum_eq_zero (fun r_sf _ => if_neg (fun hd => h2e1
                            ((Int.natCast_dvd.mpr ((dvd_mul_right _ _).trans (dvd_mul_right _ _))).trans hd)))
                          rw [hi0, mul_zero]))
                        rw [h0, mul_zero]
                      rw [hE1_zero, mul_zero, sub_zero]
                      unfold seamFSwapTrunc seamFSwapGen; dsimp only
                      rw [hspin_eq, h1_ok.2.1, Int.cast_mul]
                      have hfac : α z₁ * starRingEnd ℂ (α z₂) * ((seamSpinF1 g e z₁ : ℂ) * (seamSpinF2 g e z₂ : ℂ)) =
                          (α z₁ * (seamSpinF1 g e z₁ : ℂ)) * (starRingEnd ℂ (α z₂) * (seamSpinF2 g e z₂ : ℂ)) := by ring
                      rw [← mul_assoc, hfac]
                      apply congrArg (fun x => (α z₁ * (seamSpinF1 g e z₁ : ℂ)) * (starRingEnd ℂ (α z₂) * (seamSpinF2 g e z₂ : ℂ)) * x)
                      refine Finset.sum_congr rfl (fun h hh => congr_arg _ (Finset.sum_congr rfl (fun m' hm' =>
                        Finset.sum_congr rfl (fun k hk => congr_arg _ (Finset.sum_congr
                          (by ext r; simp only [Finset.mem_filter]) (fun r_sf hr_sf => ?_))))))
                      have hh_odd : Odd h := by rcases (Nat.mem_divisors.mp hh).1 with ⟨t, ht⟩; exact (Nat.odd_mul.mp (ht ▸ hg_odd)).1
                      have hm'_odd : Odd m' := (Finset.mem_filter.mp hm').2
                      have hk_odd : Odd k := by simp only [oddSqf, Finset.mem_filter] at hk; exact hk.2.1
                      have hr_odd : Odd r_sf := by
                        have h1 := (Finset.mem_filter.mp hr_sf).1
                        simp only [oddSqf, Finset.mem_filter] at h1; exact h1.2.1
                      have hModd : Odd (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) := by
                        have hlcm : Odd (Nat.lcm (k ^ 2) h) := by
                          rcases Nat.lcm_dvd_mul (k ^ 2) h with ⟨t, ht⟩
                          exact (Nat.odd_mul.mp (ht ▸ (hk_odd.pow.mul hh_odd))).1
                        exact (hlcm.mul hm'_odd.pow).mul hr_odd
                      have h1 := hdvd_split e (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) (Or.inl rfl) hModd
                      have hr1 : g * 2 ^ e * (Nat.lcm (k ^ 2) h * m' ^ 2) * r_sf =
                          g * 2 ^ e * (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) := by ring
                      rw [hr1]
                      by_cases hdv : (Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf) ∣
                          ((gImDet ⟨z₁.1 / (g : ℤ), z₁.2⟩ ⟨z₂.1 / (g : ℤ), z₂.2⟩).natAbs / (2 ^ e * p ^ 2))
                      · rw [if_pos hdv, if_pos (h1.mpr ⟨h2e, hdv⟩)]
                        have hq_eq : (gImDet ⟨z₁.1 / (g : ℤ), z₁.2⟩ ⟨z₂.1 / (g : ℤ), z₂.2⟩).natAbs / (2 ^ e * p ^ 2) =
                            (z2Det uv₁ uv₂).natAbs / (g * 2 ^ e) := by
                          rw [hΔ'0.2, mul_comm (2 ^ e) (p ^ 2), Nat.mul_div_mul_left _ _ (by positivity : 0 < p ^ 2),
                            Nat.div_div_eq_div_mul]
                        have hdiv_exact : (g * 2 ^ e * m' ^ 2 * r_sf) ∣ (z2Det uv₁ uv₂).natAbs := by
                          have h1' : (m' ^ 2 * r_sf) ∣ ((z2Det uv₁ uv₂).natAbs / (g * 2 ^ e)) := by
                            rw [← hq_eq]
                            have hid : Nat.lcm (k ^ 2) h * m' ^ 2 * r_sf = Nat.lcm (k ^ 2) h * (m' ^ 2 * r_sf) := by ring
                            rw [hid] at hdv; exact (dvd_mul_left _ _).trans hdv
                          rcases h1' with ⟨t, ht⟩; refine ⟨t, ?_⟩
                          calc (z2Det uv₁ uv₂).natAbs = g * 2 ^ e * ((z2Det uv₁ uv₂).natAbs / (g * 2 ^ e)) :=
                                (Nat.mul_div_cancel' (Int.natCast_dvd.mp h2e)).symm
                            _ = g * 2 ^ e * (m' ^ 2 * r_sf * t) := by rw [ht]
                            _ = g * 2 ^ e * m' ^ 2 * r_sf * t := by ring
                        have harg : (((gImDet ⟨z₁.1 / (g : ℤ), z₁.2⟩ ⟨z₂.1 / (g : ℤ), z₂.2⟩).natAbs / (2 ^ e * p ^ 2) /
                            (m' ^ 2 * r_sf) : ℕ) : ℝ) / (D : ℝ) =
                            ((z2Det uv₁ uv₂).natAbs : ℝ) / (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * (r_sf : ℝ)) := by
                          rw [hq_eq, Nat.div_div_eq_div_mul,
                            show g * 2 ^ e * (m' ^ 2 * r_sf) = g * 2 ^ e * m' ^ 2 * r_sf by ring]
                          have hcast : (((z2Det uv₁ uv₂).natAbs / (g * 2 ^ e * m' ^ 2 * r_sf) : ℕ) : ℝ) =
                              ((z2Det uv₁ uv₂).natAbs : ℝ) / ((g * 2 ^ e * m' ^ 2 * r_sf : ℕ) : ℝ) := by
                            have hpos_d : (0 : ℝ) < ((g * 2 ^ e * m' ^ 2 * r_sf : ℕ) : ℝ) := by
                              have hm1 : 1 ≤ m' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1).1
                              have hr1' : 1 ≤ r_sf := by
                                have := (Finset.mem_filter.mp hr_sf).1
                                simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at this; exact this.1.1
                              positivity
                            rw [eq_div_iff hpos_d.ne']
                            exact_mod_cast Nat.div_mul_cancel hdiv_exact
                          rw [hcast, div_div]; congr 1; push_cast; ring
                        rw [harg]
                      · rw [if_neg hdv, if_neg (fun hc => hdv (h1.mp hc).2)]
                  · rw [if_neg (fun hc => h2e hc.2.1)]
                    have hzero_slice : ∀ e' : ℕ, e' = e ∨ e' = e + 1 →
                        (∑ h ∈ g.divisors, (ArithmeticFunction.moebius h : ℂ) *
                          ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
                            ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
                              ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                                  r.divisors.card ≤ T_bad ∧
                                  Nat.gcd (r / Nat.gcd r (g * (Nat.lcm (k ^ 2) h * m' ^ 2))) uv₁.1.natAbs ≤ B_u),
                                if ((g * 2 ^ e' * (Nat.lcm (k ^ 2) h * m' ^ 2) * r_sf : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ then
                                  ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) /
                                      (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * (r_sf : ℝ))) ^ 2)) : ℝ) : ℂ) *
                                  (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) r_sf : ℂ)
                                else 0) = 0 := by
                      intro e' he'
                      refine Finset.sum_eq_zero (fun h _ => ?_)
                      have h0 : (∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
                          ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
                            ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                                r.divisors.card ≤ T_bad ∧
                                Nat.gcd (r / Nat.gcd r (g * (Nat.lcm (k ^ 2) h * m' ^ 2))) uv₁.1.natAbs ≤ B_u),
                              if ((g * 2 ^ e' * (Nat.lcm (k ^ 2) h * m' ^ 2) * r_sf : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ then
                                ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) /
                                    (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * (r_sf : ℝ))) ^ 2)) : ℝ) : ℂ) *
                                (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) r_sf : ℂ)
                              else 0) = 0 := Finset.sum_eq_zero (fun m' _ => Finset.sum_eq_zero (fun k _ => by
                        have hi0 : (∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                              r.divisors.card ≤ T_bad ∧
                              Nat.gcd (r / Nat.gcd r (g * (Nat.lcm (k ^ 2) h * m' ^ 2))) uv₁.1.natAbs ≤ B_u),
                            if ((g * 2 ^ e' * (Nat.lcm (k ^ 2) h * m' ^ 2) * r_sf : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ then
                              ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) /
                                  (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * (r_sf : ℝ))) ^ 2)) : ℝ) : ℂ) *
                              (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) r_sf : ℂ)
                            else 0) = 0 := Finset.sum_eq_zero (fun r_sf _ => if_neg (fun hd => h2e (by
                          have h2le : g * 2 ^ e ∣ g * 2 ^ e' := by
                            rcases he' with rfl | rfl
                            · exact dvd_refl _
                            · exact mul_dvd_mul_left g (pow_dvd_pow 2 (Nat.le_succ e))
                          exact (Int.natCast_dvd.mpr (h2le.trans ((dvd_mul_right _ _).trans (dvd_mul_right _ _)))).trans hd)))
                        rw [hi0, mul_zero]))
                      rw [h0, mul_zero]
                    rw [hzero_slice e (Or.inl rfl), hzero_slice (e + 1) (Or.inr rfl), mul_zero, sub_self]
                · rw [if_neg (fun hc => hne hc.1), if_neg hne, if_neg hne, sub_self]
              -- Bound `‖E_slice e'‖` via `seam_single_hmk_qls_bound`!
              have hE_slice_bound : ∀ e' : ℕ,
                  ‖E_slice e'‖ ≤ (G_bad : ℝ) ^ 2 * (B_sq : ℝ) ^ 4 * (Real.log (B_u : ℝ) + 2) * B_unit := by
                intro e'; dsimp only [E_slice]
                refine (norm_sum_le _ _).trans ?_
                have hper_h : ∀ h ∈ g.divisors,
                    ‖(ArithmeticFunction.moebius h : ℂ) *
                      ∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
                        ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
                          ∑ uv₁ ∈ P_uv, ∑ uv₂ ∈ P_uv,
                            if z2Det uv₁ uv₂ ≠ 0 then
                              let z₁ := z_of uv₁; let z₂ := z_of uv₂
                              (α z₁ * (seamSpinF1 g e z₁ : ℂ)) * (starRingEnd ℂ (α z₂) * (seamSpinF2 g e z₂ : ℂ)) *
                                ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                                    r.divisors.card ≤ T_bad ∧
                                    Nat.gcd (r / Nat.gcd r (g * (Nat.lcm (k ^ 2) h * m' ^ 2))) uv₁.1.natAbs ≤ B_u),
                                  if ((g * 2 ^ e' * (Nat.lcm (k ^ 2) h * m' ^ 2) * r_sf : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ then
                                    ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) /
                                        (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * (r_sf : ℝ))) ^ 2)) : ℝ) : ℂ) *
                                    (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) r_sf : ℂ)
                                  else 0
                            else 0‖ ≤
                      (G_bad : ℝ) * (B_sq : ℝ) ^ 4 * (Real.log (B_u : ℝ) + 2) * B_unit := by
                  intro h hh
                  rw [norm_mul, Complex.norm_intCast]
                  have hmu_h : |(ArithmeticFunction.moebius h : ℝ)| ≤ 1 := by
                    by_cases hs : Squarefree h
                    · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; push_cast; simp
                    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
                  have hm_card : (((Finset.Icc 1 B_sq).filter Odd).card : ℝ) ≤ (B_sq : ℝ) := by
                    have h1 : ((Finset.Icc 1 B_sq).filter Odd).card ≤ (Finset.Icc 1 B_sq).card :=
                      Finset.card_le_card (fun n hn => (Finset.mem_filter.mp hn).1)
                    rw [Nat.card_Icc] at h1; exact_mod_cast (by omega : ((Finset.Icc 1 B_sq).filter Odd).card ≤ B_sq)
                  have hk_card : ((oddSqf B_sq).card : ℝ) ≤ (B_sq : ℝ) := by
                    have hsub : oddSqf B_sq ⊆ Finset.Icc 1 B_sq := fun r hr => by
                      simp only [oddSqf, Finset.mem_filter] at hr; exact hr.1
                    have h1 := Finset.card_le_card hsub
                    rw [Nat.card_Icc] at h1; exact_mod_cast (by omega : (oddSqf B_sq).card ≤ B_sq)
                  have hsum_mk : ‖∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
                        ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
                          ∑ uv₁ ∈ P_uv, ∑ uv₂ ∈ P_uv,
                            if z2Det uv₁ uv₂ ≠ 0 then
                              let z₁ := z_of uv₁; let z₂ := z_of uv₂
                              (α z₁ * (seamSpinF1 g e z₁ : ℂ)) * (starRingEnd ℂ (α z₂) * (seamSpinF2 g e z₂ : ℂ)) *
                                ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                                    r.divisors.card ≤ T_bad ∧
                                    Nat.gcd (r / Nat.gcd r (g * (Nat.lcm (k ^ 2) h * m' ^ 2))) uv₁.1.natAbs ≤ B_u),
                                  if ((g * 2 ^ e' * (Nat.lcm (k ^ 2) h * m' ^ 2) * r_sf : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ then
                                    ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) /
                                        (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * (r_sf : ℝ))) ^ 2)) : ℝ) : ℂ) *
                                    (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) r_sf : ℂ)
                                  else 0
                            else 0‖ ≤ (G_bad : ℝ) * (B_sq : ℝ) ^ 4 * (Real.log (B_u : ℝ) + 2) * B_unit := by
                    refine (norm_sum_le _ _).trans ?_
                    have hper_m : ∀ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
                        ‖∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
                          ∑ uv₁ ∈ P_uv, ∑ uv₂ ∈ P_uv,
                            if z2Det uv₁ uv₂ ≠ 0 then
                              let z₁ := z_of uv₁; let z₂ := z_of uv₂
                              (α z₁ * (seamSpinF1 g e z₁ : ℂ)) * (starRingEnd ℂ (α z₂) * (seamSpinF2 g e z₂ : ℂ)) *
                                ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                                    r.divisors.card ≤ T_bad ∧
                                    Nat.gcd (r / Nat.gcd r (g * (Nat.lcm (k ^ 2) h * m' ^ 2))) uv₁.1.natAbs ≤ B_u),
                                  if ((g * 2 ^ e' * (Nat.lcm (k ^ 2) h * m' ^ 2) * r_sf : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ then
                                    ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) /
                                        (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * (r_sf : ℝ))) ^ 2)) : ℝ) : ℂ) *
                                    (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) r_sf : ℂ)
                                  else 0
                            else 0‖ ≤ (G_bad : ℝ) * (B_sq : ℝ) ^ 3 * (Real.log (B_u : ℝ) + 2) * B_unit := by
                      intro m' hm'
                      have hm1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1).1
                      have hmle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1).2
                      refine (norm_sum_le _ _).trans ?_
                      have hper_k : ∀ k ∈ oddSqf B_sq,
                          ‖(ArithmeticFunction.moebius k : ℂ) *
                            ∑ uv₁ ∈ P_uv, ∑ uv₂ ∈ P_uv,
                              if z2Det uv₁ uv₂ ≠ 0 then
                                let z₁ := z_of uv₁; let z₂ := z_of uv₂
                                (α z₁ * (seamSpinF1 g e z₁ : ℂ)) * (starRingEnd ℂ (α z₂) * (seamSpinF2 g e z₂ : ℂ)) *
                                  ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                                      r.divisors.card ≤ T_bad ∧
                                      Nat.gcd (r / Nat.gcd r (g * (Nat.lcm (k ^ 2) h * m' ^ 2))) uv₁.1.natAbs ≤ B_u),
                                    if ((g * 2 ^ e' * (Nat.lcm (k ^ 2) h * m' ^ 2) * r_sf : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ then
                                      ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) /
                                          (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * (r_sf : ℝ))) ^ 2)) : ℝ) : ℂ) *
                                      (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) r_sf : ℂ)
                                    else 0
                              else 0‖ ≤ (G_bad : ℝ) * (B_sq : ℝ) ^ 2 * (Real.log (B_u : ℝ) + 2) * B_unit := by
                        intro k hk
                        rw [norm_mul, Complex.norm_intCast]
                        have hmu_k : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
                          by_cases hs : Squarefree k
                          · rw [ArithmeticFunction.moebius_apply_of_squarefree hs]; push_cast; simp
                          · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
                        have hk1 : 1 ≤ k := by simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hk; exact hk.1.1
                        have hkle : k ≤ B_sq := by simp only [oddSqf, Finset.mem_filter, Finset.mem_Icc] at hk; exact hk.1.2
                        have hb_hmk := seam_single_hmk_qls_bound (e := e) (e' := e') (N := N)
                          hC_hb hε hPrimal hL hD hp hK hKp hKL hG hBsq hT hRsmall hBu hM_pos hD₀ hD₀_le hJ
                          hg1 hg_le (Nat.mem_divisors.mp hh).1 hm1 hmle hk1 hkle hTξ hBmax_nn hBmax hgood_t0
                          hS_lat hP_uv_ok hα
                        nlinarith [norm_nonneg (∑ uv₁ ∈ P_uv, ∑ uv₂ ∈ P_uv,
                              if z2Det uv₁ uv₂ ≠ 0 then
                                let z₁ := z_of uv₁; let z₂ := z_of uv₂
                                (α z₁ * (seamSpinF1 g e z₁ : ℂ)) * (starRingEnd ℂ (α z₂) * (seamSpinF2 g e z₂ : ℂ)) *
                                  ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                                      r.divisors.card ≤ T_bad ∧
                                      Nat.gcd (r / Nat.gcd r (g * (Nat.lcm (k ^ 2) h * m' ^ 2))) uv₁.1.natAbs ≤ B_u),
                                    if ((g * 2 ^ e' * (Nat.lcm (k ^ 2) h * m' ^ 2) * r_sf : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ then
                                      ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) /
                                          (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * (r_sf : ℝ))) ^ 2)) : ℝ) : ℂ) *
                                      (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) r_sf : ℂ)
                                    else 0
                              else 0), abs_nonneg (ArithmeticFunction.moebius k : ℝ)]
                      calc (∑ k ∈ oddSqf B_sq, _)
                          ≤ ∑ _k ∈ oddSqf B_sq, (G_bad : ℝ) * (B_sq : ℝ) ^ 2 * (Real.log (B_u : ℝ) + 2) * B_unit :=
                            Finset.sum_le_sum hper_k
                        _ = ((oddSqf B_sq).card : ℝ) * ((G_bad : ℝ) * (B_sq : ℝ) ^ 2 * (Real.log (B_u : ℝ) + 2) * B_unit) := by
                            rw [Finset.sum_const, nsmul_eq_mul]
                        _ ≤ (B_sq : ℝ) * ((G_bad : ℝ) * (B_sq : ℝ) ^ 2 * (Real.log (B_u : ℝ) + 2) * B_unit) :=
                            mul_le_mul_of_nonneg_right hk_card (by positivity)
                        _ = (G_bad : ℝ) * (B_sq : ℝ) ^ 3 * (Real.log (B_u : ℝ) + 2) * B_unit := by ring
                    calc (∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd, _)
                        ≤ ∑ _m' ∈ (Finset.Icc 1 B_sq).filter Odd, (G_bad : ℝ) * (B_sq : ℝ) ^ 3 * (Real.log (B_u : ℝ) + 2) * B_unit :=
                          Finset.sum_le_sum hper_m
                      _ = (((Finset.Icc 1 B_sq).filter Odd).card : ℝ) * ((G_bad : ℝ) * (B_sq : ℝ) ^ 3 * (Real.log (B_u : ℝ) + 2) * B_unit) := by
                          rw [Finset.sum_const, nsmul_eq_mul]
                      _ ≤ (B_sq : ℝ) * ((G_bad : ℝ) * (B_sq : ℝ) ^ 3 * (Real.log (B_u : ℝ) + 2) * B_unit) :=
                          mul_le_mul_of_nonneg_right hm_card (by positivity)
                      _ = (G_bad : ℝ) * (B_sq : ℝ) ^ 4 * (Real.log (B_u : ℝ) + 2) * B_unit := by ring
                  nlinarith [norm_nonneg (∑ m' ∈ (Finset.Icc 1 B_sq).filter Odd,
                        ∑ k ∈ oddSqf B_sq, (ArithmeticFunction.moebius k : ℂ) *
                          ∑ uv₁ ∈ P_uv, ∑ uv₂ ∈ P_uv,
                            if z2Det uv₁ uv₂ ≠ 0 then
                              let z₁ := z_of uv₁; let z₂ := z_of uv₂
                              (α z₁ * (seamSpinF1 g e z₁ : ℂ)) * (starRingEnd ℂ (α z₂) * (seamSpinF2 g e z₂ : ℂ)) *
                                ∑ r_sf ∈ (oddSqf R_hi).filter (fun r => R_small ≤ m' ^ 2 * r ∧ m' ^ 2 * r ≤ R_hi ∧
                                    r.divisors.card ≤ T_bad ∧
                                    Nat.gcd (r / Nat.gcd r (g * (Nat.lcm (k ^ 2) h * m' ^ 2))) uv₁.1.natAbs ≤ B_u),
                                  if ((g * 2 ^ e' * (Nat.lcm (k ^ 2) h * m' ^ 2) * r_sf : ℕ) : ℤ) ∣ z2Det uv₁ uv₂ then
                                    ((Real.exp (-(Real.log (((z2Det uv₁ uv₂).natAbs : ℝ) /
                                        (((g * 2 ^ e * m' ^ 2 : ℕ) : ℝ) * (D : ℝ) * (r_sf : ℝ))) ^ 2)) : ℝ) : ℂ) *
                                    (jacobiSym ((z₁.1 / (g : ℤ)) * (z₂.1 / (g : ℤ))) r_sf : ℂ)
                                  else 0
                            else 0), abs_nonneg (ArithmeticFunction.moebius h : ℝ)]
                have hg_div_card : (g.divisors.card : ℝ) ≤ (G_bad : ℝ) := by
                  have h1 : g.divisors ⊆ Finset.Icc 1 g := fun d hd =>
                    Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (by omega),
                      Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1⟩
                  have h2 : g.divisors.card ≤ g := by
                    have hle := Finset.card_le_card h1
                    rw [Nat.card_Icc] at hle; omega
                  exact_mod_cast h2.trans hg_le
                calc (∑ h ∈ g.divisors, _)
                    ≤ ∑ _h ∈ g.divisors, (G_bad : ℝ) * (B_sq : ℝ) ^ 4 * (Real.log (B_u : ℝ) + 2) * B_unit :=
                      Finset.sum_le_sum hper_h
                  _ = (g.divisors.card : ℝ) * ((G_bad : ℝ) * (B_sq : ℝ) ^ 4 * (Real.log (B_u : ℝ) + 2) * B_unit) := by
                      rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ (G_bad : ℝ) * ((G_bad : ℝ) * (B_sq : ℝ) ^ 4 * (Real.log (B_u : ℝ) + 2) * B_unit) :=
                      mul_le_mul_of_nonneg_right hg_div_card (by positivity)
                  _ = (G_bad : ℝ) ^ 2 * (B_sq : ℝ) ^ 4 * (Real.log (B_u : ℝ) + 2) * B_unit := by ring
              rw [hdiff_e]
              calc ‖E_slice e - E_slice (e + 1)‖ ≤ ‖E_slice e‖ + ‖E_slice (e + 1)‖ := norm_sub_le _ _
                _ ≤ (G_bad : ℝ) ^ 2 * (B_sq : ℝ) ^ 4 * (Real.log (B_u : ℝ) + 2) * B_unit +
                    (G_bad : ℝ) ^ 2 * (B_sq : ℝ) ^ 4 * (Real.log (B_u : ℝ) + 2) * B_unit :=
                  by exact add_le_add (hE_slice_bound e) (hE_slice_bound (e + 1))
                _ = 2 * (G_bad : ℝ) ^ 2 * (B_sq : ℝ) ^ 4 * (Real.log (B_u : ℝ) + 2) * B_unit := by ring
            · have h0 : (∑ z ∈ (S ×ˢ S).filter (fun z =>
                    z2Det z.1 z.2 ≠ 0 ∧ seamUCoord p t₀ hp1 z.1 ≠ 0 ∧ seamUCoord p t₀ hp1 z.2 ≠ 0 ∧
                    ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                    (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                    ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs),
                  α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2) = 0 := by
                refine Finset.sum_eq_zero (fun z hz => ?_)
                exfalso; apply hSgl_ne
                have hm := Finset.mem_filter.mp hz
                exact ⟨z.1, Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hm.1).1, hm.2.2.1, hm.2.2.2.2.1⟩⟩
              rw [h0, norm_zero]; positivity
          · rw [if_neg he, norm_zero]; positivity
        calc (∑ e ∈ Finset.range (Nat.log 2 E_bad + 1), _)
            ≤ ∑ _e ∈ Finset.range (Nat.log 2 E_bad + 1),
                2 * (G_bad : ℝ) ^ 2 * (B_sq : ℝ) ^ 4 * (Real.log (B_u : ℝ) + 2) * B_unit :=
              Finset.sum_le_sum hper_e
          _ = ((Nat.log 2 E_bad + 1 : ℕ) : ℝ) * (2 * (G_bad : ℝ) ^ 2 * (B_sq : ℝ) ^ 4 * (Real.log (B_u : ℝ) + 2) * B_unit) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          _ = 2 * (G_bad : ℝ) ^ 2 * (B_sq : ℝ) ^ 4 * ((Nat.log 2 E_bad + 1 : ℕ) : ℝ) * (Real.log (B_u : ℝ) + 2) * B_unit := by ring
      nlinarith [norm_nonneg (∑ e ∈ Finset.range (Nat.log 2 E_bad + 1),
            if 2 ^ e ≤ E_bad then
              ∑ z ∈ (S ×ˢ S).filter (fun z =>
                  z2Det z.1 z.2 ≠ 0 ∧ seamUCoord p t₀ hp1 z.1 ≠ 0 ∧ seamUCoord p t₀ hp1 z.2 ≠ 0 ∧
                  ((g * ℓ : ℕ) : ℤ) ∣ z.1.1 ∧ ((g * ℓ : ℕ) : ℤ) ∣ z.2.1 ∧
                  (2 ^ e * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs ∧
                  ¬ (2 ^ (e + 1) * p ^ 2) ∣ (gImDet ⟨z.1.1 / (g : ℤ), z.1.2⟩ ⟨z.2.1 / (g : ℤ), z.2.2⟩).natAbs),
                α z.1 * starRingEnd ℂ (α z.2) * seamFSwapTrunc D p B_sq T_bad R_small R_hi B_u t₀ g e hp1 z.1 z.2
            else 0), abs_nonneg (ArithmeticFunction.moebius ℓ : ℝ)]
    have hgl_card : (((Finset.Icc 1 G_bad).filter Odd).card : ℝ) ≤ (G_bad : ℝ) := by
      have h1 : ((Finset.Icc 1 G_bad).filter Odd).card ≤ (Finset.Icc 1 G_bad).card :=
        Finset.card_le_card (fun n hn => (Finset.mem_filter.mp hn).1)
      rw [Nat.card_Icc] at h1; exact_mod_cast (by omega : ((Finset.Icc 1 G_bad).filter Odd).card ≤ G_bad)
    calc (∑ ℓ ∈ (Finset.Icc 1 G_bad).filter Odd, _)
        ≤ ∑ _ℓ ∈ (Finset.Icc 1 G_bad).filter Odd,
            2 * (G_bad : ℝ) ^ 2 * (B_sq : ℝ) ^ 4 * ((Nat.log 2 E_bad + 1 : ℕ) : ℝ) * (Real.log (B_u : ℝ) + 2) * B_unit :=
          Finset.sum_le_sum hper_l
      _ = (((Finset.Icc 1 G_bad).filter Odd).card : ℝ) *
            (2 * (G_bad : ℝ) ^ 2 * (B_sq : ℝ) ^ 4 * ((Nat.log 2 E_bad + 1 : ℕ) : ℝ) * (Real.log (B_u : ℝ) + 2) * B_unit) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (G_bad : ℝ) *
            (2 * (G_bad : ℝ) ^ 2 * (B_sq : ℝ) ^ 4 * ((Nat.log 2 E_bad + 1 : ℕ) : ℝ) * (Real.log (B_u : ℝ) + 2) * B_unit) :=
          mul_le_mul_of_nonneg_right hgl_card (by positivity)
      _ = 2 * (G_bad : ℝ) ^ 3 * (B_sq : ℝ) ^ 4 * ((Nat.log 2 E_bad + 1 : ℕ) : ℝ) * (Real.log (B_u : ℝ) + 2) * B_unit := by ring
  have hg_card : (((Finset.Icc 1 G_bad).filter Odd).card : ℝ) ≤ (G_bad : ℝ) := by
    have h1 : ((Finset.Icc 1 G_bad).filter Odd).card ≤ (Finset.Icc 1 G_bad).card :=
      Finset.card_le_card (fun n hn => (Finset.mem_filter.mp hn).1)
    rw [Nat.card_Icc] at h1; exact_mod_cast (by omega : ((Finset.Icc 1 G_bad).filter Odd).card ≤ G_bad)
  calc (∑ g ∈ (Finset.Icc 1 G_bad).filter Odd, _)
      ≤ ∑ _g ∈ (Finset.Icc 1 G_bad).filter Odd,
          2 * (G_bad : ℝ) ^ 3 * (B_sq : ℝ) ^ 4 * ((Nat.log 2 E_bad + 1 : ℕ) : ℝ) * (Real.log (B_u : ℝ) + 2) * B_unit :=
        Finset.sum_le_sum hper_g
    _ = (((Finset.Icc 1 G_bad).filter Odd).card : ℝ) *
          (2 * (G_bad : ℝ) ^ 3 * (B_sq : ℝ) ^ 4 * ((Nat.log 2 E_bad + 1 : ℕ) : ℝ) * (Real.log (B_u : ℝ) + 2) * B_unit) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (G_bad : ℝ) *
          (2 * (G_bad : ℝ) ^ 3 * (B_sq : ℝ) ^ 4 * ((Nat.log 2 E_bad + 1 : ℕ) : ℝ) * (Real.log (B_u : ℝ) + 2) * B_unit) :=
        mul_le_mul_of_nonneg_right hg_card (by positivity)
    _ = 2 * (G_bad : ℝ) ^ 4 * (B_sq : ℝ) ^ 4 * ((Nat.log 2 E_bad + 1 : ℕ) : ℝ) * (Real.log (B_u : ℝ) + 2) * B_unit := by ring

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
