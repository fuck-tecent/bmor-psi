import Mathlib
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibWTwoFactorOffDiagCS2

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.WeakChen17693SmallFactorTail.Dispersion.TwoFactorWoff
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

open Finset BigOperators
open scoped FourierTransform ComplexConjugate Classical

namespace WeakChen17693

/-! ### Off-Diagonal Assembly: Reindexing `(d₁, r₂)` to `(s, d₁)` and `two_factor_Woff_bound` -/

lemma sum_filter_coprime_pair_eq_product (S₂ : Finset ℕ) (d₁ : ℕ) (G : ℕ → ℕ → ℂ) :
    (∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁), G d₂ d₃) =
    ∑ pa ∈ S₂ ×ˢ S₂,
      if Nat.Coprime d₁ pa.1 ∧ Nat.Coprime d₁ pa.2 then G pa.1 pa.2 else 0 := by
  rw [Finset.sum_product, Finset.sum_filter]
  apply Finset.sum_congr rfl; intro d₂ _
  by_cases hc2 : Nat.Coprime d₁ d₂
  · split_ifs
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro d₃ _; split_ifs <;> tauto
  · split_ifs
    symm; apply Finset.sum_eq_zero; intro d₃ _; split_ifs <;> tauto

set_option maxHeartbeats 1200000 in
lemma offdiag_pair_reindex_eq
    {N R₁ R₂ D₁ L_Q r₁ d₂ d₃ : ℕ} {Q₀ : ℝ} {h_a : ℤ} {β : ℕ → ℝ}
    (hD₁ : 4 ≤ D₁) (hd₂ : 1 ≤ d₂) (hd₃ : 1 ≤ d₃)
    (h6D_R1 : 6 * D₁ < R₁) (hd₂_R1 : d₂ < R₁) (hd₃_R1 : d₃ < R₁)
    (hsq2 : Squarefree d₂) (hsq3 : Squarefree d₃) (hN2 : Nat.Coprime d₂ N)
    (hr₁_pr : r₁.Prime) (hr₁_lo : R₁ < r₁) (hr₁_hi : r₁ ≤ R₂) :
    let Ip := (Finset.Ioc R₁ R₂).filter Nat.Prime
    let S_max := 2 * (R₂ - R₁) / D₁
    let Sset := (Finset.Icc (-(S_max : ℤ)) (S_max : ℤ)).filter (fun s : ℤ => s ≠ 0)
    let D₁_active := (Finset.Icc (D₁ / 2 + 1) (3 * D₁)).filter
      (fun d₁ : ℕ => Odd d₁ ∧ Nat.Coprime d₁ N)
    let g := Nat.gcd d₂ d₃
    let d₂p := d₂ / g
    let d₃p := d₃ / g
    let m_L := g * d₂p * d₃p
    (∑ d₁ ∈ D₁_active,
      if Nat.Coprime d₁ d₂ ∧ Nat.Coprime d₁ d₃ then
        ∑ r₂ ∈ Ip.filter (fun r₂ => r₂ ≠ r₁ ∧ r₁ % (d₁ * g) = r₂ % (d₁ * g)),
          ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
            (((β d₂ * β d₃ : ℝ) : ℂ) *
              ((((L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
                (SwitchSqrt.bumpHat ((h_a : ℝ) * (L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ)) *
                  SwitchSqrt.eC (-(h_a : ℝ) * Q₀ / ((d₁ * m_L : ℕ) : ℝ)) *
                  SwitchSqrt.eC (((h_a : ℝ) *
                    (crtPairSol (d₁ * g) d₂p d₃p N r₁ r₂ : ℝ)) / ((d₁ * m_L : ℕ) : ℝ)))))
      else 0) =
    ∑ s ∈ Sset,
      ∑ d₁ ∈ (Finset.Icc (D₁ / 2 + 1) (offDiagD1Hi R₁ R₂ D₁ r₁ s)).filter
          (fun d₁ : ℕ => Odd d₁ ∧ Nat.Coprime d₁ N ∧ ((r₁ : ℤ) + s * (d₁ : ℤ)).toNat.Prime),
        (let Q_a := d₃p * r₁
         let C_a : ℤ := - h_a * (N : ℤ) * (s / (g : ℤ)) * (zmodInvNat Q_a d₂p : ℤ)
         if ((g : ℤ) ∣ s) ∧ Nat.Coprime d₁ d₂ ∧ Nat.Coprime d₁ d₃ ∧
             IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q_a) then
           ((β d₂ * β d₃ : ℝ) : ℂ) *
             (((L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
             SwitchSqrt.weightKernel
               ((h_a : ℝ) * (L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ))
               ((h_a : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * m_L : ℕ) : ℝ))
               ((d₁ : ℝ) / (D₁ : ℝ)) *
             SwitchSqrt.eC (((C_a : ℝ) *
               (zmodInvInt Q_a ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q_a : ℝ))
         else 0) := by
  intro Ip S_max Sset D₁_active g d₂p d₃p m_L
  have hD₁_1 : 1 ≤ D₁ := by omega
  have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left d₃ hd₂
  let D1_pa := D₁_active.filter (fun d₁ : ℕ => Nat.Coprime d₁ d₂ ∧ Nat.Coprime d₁ d₃)
  let R2_set (d₁ : ℕ) := Ip.filter (fun r₂ => r₂ ≠ r₁ ∧ r₁ % (d₁ * g) = r₂ % (d₁ * g))
  let rawT (d₁ r₂ : ℕ) : ℂ :=
    ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
      (((β d₂ * β d₃ : ℝ) : ℂ) *
        ((((L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
          (SwitchSqrt.bumpHat ((h_a : ℝ) * (L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ)) *
            SwitchSqrt.eC (-(h_a : ℝ) * Q₀ / ((d₁ * m_L : ℕ) : ℝ)) *
            SwitchSqrt.eC (((h_a : ℝ) *
              (crtPairSol (d₁ * g) d₂p d₃p N r₁ r₂ : ℝ)) / ((d₁ * m_L : ℕ) : ℝ)))))
  let D1_pr (s : ℤ) := (Finset.Icc (D₁ / 2 + 1) (offDiagD1Hi R₁ R₂ D₁ r₁ s)).filter
    (fun d₁ : ℕ => Odd d₁ ∧ Nat.Coprime d₁ N ∧ ((r₁ : ℤ) + s * (d₁ : ℤ)).toNat.Prime)
  let Sset_g := Sset.filter (fun s : ℤ => (g : ℤ) ∣ s)
  let D1_ps (s : ℤ) := (D1_pr s).filter (fun d₁ : ℕ => Nat.Coprime d₁ d₂ ∧ Nat.Coprime d₁ d₃)
  let tupT (s : ℤ) (d₁ : ℕ) : ℂ :=
    let Q_a := d₃p * r₁
    let C_a : ℤ := - h_a * (N : ℤ) * (s / (g : ℤ)) * (zmodInvNat Q_a d₂p : ℤ)
    if IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q_a) then
      ((β d₂ * β d₃ : ℝ) : ℂ) *
        (((L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
        SwitchSqrt.weightKernel
          ((h_a : ℝ) * (L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ))
          ((h_a : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * m_L : ℕ) : ℝ))
          ((d₁ : ℝ) / (D₁ : ℝ)) *
        SwitchSqrt.eC (((C_a : ℝ) *
          (zmodInvInt Q_a ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q_a : ℝ))
    else 0
  have hlhs_eq :
      (∑ d₁ ∈ D₁_active,
        if Nat.Coprime d₁ d₂ ∧ Nat.Coprime d₁ d₃ then ∑ r₂ ∈ R2_set d₁, rawT d₁ r₂ else 0) =
      ∑ x ∈ D1_pa.sigma R2_set, rawT x.1 x.2 := by
    rw [← Finset.sum_filter, Finset.sum_sigma']
  have hrhs_eq :
      (∑ s ∈ Sset, ∑ d₁ ∈ D1_pr s,
        (let Q_a := d₃p * r₁
         let C_a : ℤ := - h_a * (N : ℤ) * (s / (g : ℤ)) * (zmodInvNat Q_a d₂p : ℤ)
         if ((g : ℤ) ∣ s) ∧ Nat.Coprime d₁ d₂ ∧ Nat.Coprime d₁ d₃ ∧
             IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q_a) then
           ((β d₂ * β d₃ : ℝ) : ℂ) *
             (((L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
             SwitchSqrt.weightKernel
               ((h_a : ℝ) * (L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ))
               ((h_a : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * m_L : ℕ) : ℝ))
               ((d₁ : ℝ) / (D₁ : ℝ)) *
             SwitchSqrt.eC (((C_a : ℝ) *
               (zmodInvInt Q_a ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q_a : ℝ))
         else 0)) =
      ∑ y ∈ Sset_g.sigma D1_ps, tupT y.1 y.2 := by
    rw [← Finset.sum_sigma']
    rw [Finset.sum_filter (s := Sset)]
    apply Finset.sum_congr rfl; intro s _
    by_cases hgs : (g : ℤ) ∣ s
    · simp only [hgs, true_and, ↓reduceIte]
      rw [Finset.sum_filter (s := D1_pr s)]
      apply Finset.sum_congr rfl; intro d₁ _
      by_cases hc : Nat.Coprime d₁ d₂ ∧ Nat.Coprime d₁ d₃
      · dsimp only [tupT]; split_ifs <;> tauto
      · have hnot : ¬ (Nat.Coprime d₁ d₂ ∧ Nat.Coprime d₁ d₃ ∧
            IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod (d₃p * r₁))) :=
          fun h => hc ⟨h.1, h.2.1⟩
        simp only [hc, hnot, ↓reduceIte]
    · simp only [hgs, false_and, ↓reduceIte, Finset.sum_const_zero]
  change (∑ d₁ ∈ D₁_active,
      if Nat.Coprime d₁ d₂ ∧ Nat.Coprime d₁ d₃ then ∑ r₂ ∈ R2_set d₁, rawT d₁ r₂ else 0) = _
  rw [hlhs_eq, hrhs_eq]
  symm
  refine Finset.sum_bij
    (fun (y : (s : ℤ) × ℕ) _ => (⟨y.2, ((r₁ : ℤ) + y.1 * (y.2 : ℤ)).toNat⟩ : (_ : ℕ) × ℕ))
    ?_ ?_ ?_ ?_
  · rintro ⟨s, d₁⟩ hy
    rcases Finset.mem_sigma.mp hy with ⟨hs_g, hd₁_ps⟩
    dsimp only at *
    have hs_S := (Finset.mem_filter.mp hs_g).1
    have hgs : (g : ℤ) ∣ s := (Finset.mem_filter.mp hs_g).2
    have hs_ne : s ≠ 0 := (Finset.mem_filter.mp hs_S).2
    have hd₁_pr := (Finset.mem_filter.mp hd₁_ps).1
    have hcop123 := (Finset.mem_filter.mp hd₁_ps).2
    have hd₁_I := (Finset.mem_filter.mp hd₁_pr).1
    have hd₁_prop := (Finset.mem_filter.mp hd₁_pr).2
    obtain ⟨hd₁_1, hd₁_3D, _, hgt_R1, hle_R2⟩ :=
      (offDiagD1Hi_mem_iff hr₁_lo hr₁_hi hs_ne).mpr hd₁_I
    set r₂ := ((r₁ : ℤ) + s * (d₁ : ℤ)).toNat
    have hrs_pos : 0 < (r₁ : ℤ) + s * (d₁ : ℤ) := by omega
    have hrs_eq : (r₂ : ℤ) = (r₁ : ℤ) + s * (d₁ : ℤ) := Int.toNat_of_nonneg hrs_pos.le
    refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hd₁_I).1, hd₁_3D⟩, hd₁_prop.1, hd₁_prop.2.1⟩,
        hcop123⟩
    · dsimp only
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, hd₁_prop.2.2⟩, ?_, ?_⟩
      · intro heq
        have h0 : s * (d₁ : ℤ) = 0 := by omega
        rcases mul_eq_zero.mp h0 with h1 | h2
        · exact hs_ne h1
        · omega
      · rw [← Int.natCast_inj, Int.natCast_emod, Int.natCast_emod]
        obtain ⟨k, hk⟩ := hgs
        have hmul : (r₂ : ℤ) = (r₁ : ℤ) + ((d₁ * g : ℕ) : ℤ) * k := by
          rw [hrs_eq, hk]; push_cast; ring
        rw [hmul, Int.add_mul_emod_self_left]
  · rintro ⟨s₁, d₁⟩ hy₁ ⟨s₂, d₁'⟩ hy₂ heq
    have hd_eq : d₁ = d₁' := (Sigma.mk.inj_iff.mp heq).1
    subst hd_eq
    have hr_eq : ((r₁ : ℤ) + s₁ * (d₁ : ℤ)).toNat = ((r₁ : ℤ) + s₂ * (d₁ : ℤ)).toNat :=
      eq_of_heq (Sigma.mk.inj_iff.mp heq).2
    rcases Finset.mem_sigma.mp hy₁ with ⟨hs1_g, hd1_ps⟩
    rcases Finset.mem_sigma.mp hy₂ with ⟨hs2_g, hd2_ps⟩
    dsimp only at *
    have hs1_ne : s₁ ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs1_g).1).2
    have hs2_ne : s₂ ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs2_g).1).2
    have hI1 := (offDiagD1Hi_mem_iff hr₁_lo hr₁_hi hs1_ne).mpr
      (Finset.mem_filter.mp (Finset.mem_filter.mp hd1_ps).1).1
    have hI2 := (offDiagD1Hi_mem_iff hr₁_lo hr₁_hi hs2_ne).mpr
      (Finset.mem_filter.mp (Finset.mem_filter.mp hd2_ps).1).1
    have hp1 : 0 ≤ (r₁ : ℤ) + s₁ * (d₁ : ℤ) := by omega
    have hp2 : 0 ≤ (r₁ : ℤ) + s₂ * (d₁ : ℤ) := by omega
    have hlin : (r₁ : ℤ) + s₁ * (d₁ : ℤ) = (r₁ : ℤ) + s₂ * (d₁ : ℤ) := by
      have h1 := Int.toNat_of_nonneg hp1
      have h2 := Int.toNat_of_nonneg hp2
      omega
    have hd1_ne : (d₁ : ℤ) ≠ 0 := by omega
    have hs_eq : s₁ = s₂ := mul_right_cancel₀ hd1_ne (by linarith)
    subst hs_eq; rfl
  · rintro ⟨d₁, r₂⟩ hx
    rcases Finset.mem_sigma.mp hx with ⟨hd₁_pa, hr₂_set⟩
    dsimp only at *
    have hd₁_act := (Finset.mem_filter.mp hd₁_pa).1
    have hcop123 := (Finset.mem_filter.mp hd₁_pa).2
    have hd₁_I := Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁_act).1
    have hd₁_prop := (Finset.mem_filter.mp hd₁_act).2
    have hr₂_Ip := (Finset.mem_filter.mp hr₂_set).1
    have hr₂_ne : r₂ ≠ r₁ := (Finset.mem_filter.mp hr₂_set).2.1
    have hr₂_mod : r₁ % (d₁ * g) = r₂ % (d₁ * g) := (Finset.mem_filter.mp hr₂_set).2.2
    have hr₂_I := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₂_Ip).1
    have hr₂_pr : r₂.Prime := (Finset.mem_filter.mp hr₂_Ip).2
    obtain ⟨k, hk⟩ := nat_mod_eq_imp_int_sub_dvd hr₂_mod.symm
    set s : ℤ := (g : ℤ) * k
    have hrs_eq : (r₂ : ℤ) = (r₁ : ℤ) + s * (d₁ : ℤ) := by
      dsimp only [s]; push_cast at hk; linarith
    have hs_ne : s ≠ 0 := by
      intro h0; rw [h0, zero_mul, add_zero] at hrs_eq; exact hr₂_ne (by omega)
    have hgs : (g : ℤ) ∣ s := ⟨k, rfl⟩
    have hs_abs_le : s.natAbs ≤ S_max := by
      dsimp only [S_max]
      refine (Nat.le_div_iff_mul_le hD₁_1).mpr ?_
      have hdiff_eq : ((r₂ : ℤ) - (r₁ : ℤ)).natAbs = s.natAbs * d₁ := by
        have : (r₂ : ℤ) - (r₁ : ℤ) = s * (d₁ : ℤ) := by linarith
        rw [this, Int.natAbs_mul, Int.natAbs_natCast]
      have hdiff_le : ((r₂ : ℤ) - (r₁ : ℤ)).natAbs ≤ R₂ - R₁ := by omega
      have h2d : D₁ < 2 * d₁ := by omega
      nlinarith
    have hs_mem : s ∈ Sset_g := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ?_, hs_ne⟩, hgs⟩
      rcases Int.natAbs_eq s with hq | hq <;> omega
    have htoNat : ((r₁ : ℤ) + s * (d₁ : ℤ)).toNat = r₂ := by
      rw [← hrs_eq]; exact Int.toNat_natCast r₂
    have hd₁_hi : d₁ ∈ Finset.Icc (D₁ / 2 + 1) (offDiagD1Hi R₁ R₂ D₁ r₁ s) :=
      (offDiagD1Hi_mem_iff hr₁_lo hr₁_hi hs_ne).mp
        ⟨by omega, hd₁_I.2, by omega, by omega, by omega⟩
    have hd₁_mem : d₁ ∈ D1_ps s :=
      Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨hd₁_hi, hd₁_prop.1, hd₁_prop.2, htoNat.symm ▸ hr₂_pr⟩, hcop123⟩
    exact ⟨⟨s, d₁⟩, Finset.mem_sigma.mpr ⟨hs_mem, hd₁_mem⟩, Sigma.ext rfl (heq_of_eq htoNat)⟩
  · rintro ⟨s, d₁⟩ hy
    rcases Finset.mem_sigma.mp hy with ⟨hs_g, hd₁_ps⟩
    dsimp only at *
    have hs_ne : s ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hs_g).1).2
    have hgs : (g : ℤ) ∣ s := (Finset.mem_filter.mp hs_g).2
    have hd₁_pr := (Finset.mem_filter.mp hd₁_ps).1
    have hcop123 := (Finset.mem_filter.mp hd₁_ps).2
    have hd₁_I := (Finset.mem_filter.mp hd₁_pr).1
    have hd₁_prop := (Finset.mem_filter.mp hd₁_pr).2
    obtain ⟨hd₁_1, hd₁_3D, _, hgt_R1, hle_R2⟩ :=
      (offDiagD1Hi_mem_iff hr₁_lo hr₁_hi hs_ne).mpr hd₁_I
    set r₂ := ((r₁ : ℤ) + s * (d₁ : ℤ)).toNat
    have hrs_pos : 0 < (r₁ : ℤ) + s * (d₁ : ℤ) := by omega
    have hrs_eq : (r₂ : ℤ) = (r₁ : ℤ) + s * (d₁ : ℤ) := Int.toNat_of_nonneg hrs_pos.le
    have hr₂_lo : R₁ < r₂ := by omega
    have hr₂_pr : r₂.Prime := hd₁_prop.2.2
    have hr₂_ne : r₂ ≠ r₁ := by
      intro heq
      have h0 : s * (d₁ : ℤ) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h1 | h2
      · exact hs_ne h1
      · omega
    have hphase := offdiag_single_tuple_phase_eq (N := N) (D₁ := D₁) (L_Q := L_Q)
      (d₁ := d₁) (d₂ := d₂) (d₃ := d₃) (r₁ := r₁) (r₂ := r₂) (Q₀ := Q₀) (h := h_a) (s := s)
      hD₁_1 hd₁_1 hd₂ hd₃ hr₁_pr hr₂_pr hr₂_ne
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hcop123.1 hcop123.2 hsq2 hsq3 hd₁_prop.2.1 hN2 hgs hrs_eq
    dsimp only at hphase
    dsimp only [tupT, rawT]
    have hraw_rearr :
        ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
          (((β d₂ * β d₃ : ℝ) : ℂ) *
            ((((L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
              (SwitchSqrt.bumpHat ((h_a : ℝ) * (L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ)) *
                SwitchSqrt.eC (-(h_a : ℝ) * Q₀ / ((d₁ * m_L : ℕ) : ℝ)) *
                SwitchSqrt.eC (((h_a : ℝ) *
                  (crtPairSol (d₁ * g) d₂p d₃p N r₁ r₂ : ℝ)) / ((d₁ * m_L : ℕ) : ℝ))))) =
        ((β d₂ * β d₃ : ℝ) : ℂ) *
          (((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
            (((L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
            SwitchSqrt.bumpHat ((h_a : ℝ) * (L_Q : ℝ) / ((d₁ * m_L : ℕ) : ℝ)) *
            SwitchSqrt.eC (-(h_a : ℝ) * Q₀ / ((d₁ * m_L : ℕ) : ℝ)) *
            SwitchSqrt.eC (((h_a : ℝ) *
              (crtPairSol (d₁ * g) d₂p d₃p N r₁ r₂ : ℝ)) / ((d₁ * m_L : ℕ) : ℝ))) := by
      ring
    rw [hraw_rearr, hphase]
    by_cases hu : IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod (d₃p * r₁))
    · simp only [hu, ↓reduceIte]; ring
    · simp only [hu, ↓reduceIte, mul_zero]

set_option maxHeartbeats 1600000 in
/-- Full `T_Woff` (`r₁ ≠ r₂`, `h ≠ 0`) bound combining `offdiag_divN_part_le` (`r₁ ∣ N`),
reindexing `(d₁, r₂) ↔ (s, d₁)`, and Cauchy-Schwarz #2 (`offdiag_coprime_rs_cs2_le`). -/
theorem two_factor_Woff_bound :
    ∃ C_Wo : ℝ, 0 < C_Wo ∧
    ∀ (N R₁ R₂ Q₁ Q₂ D₁ B : ℕ) (S₂ : Finset ℕ) (Hfn : ℕ → ℕ)
      (β : ℕ → ℝ) (Q₀ M_β M_τ4 X_scale W_osc : ℝ),
      1 ≤ N → N < R₁ ^ 3 → 4 ≤ D₁ → 1 ≤ B → 6 * D₁ < R₁ → B < R₁ →
      R₁ < R₂ → R₂ ≤ 2 * R₁ → Q₁ < Q₂ → 1 ≤ X_scale → 1 ≤ W_osc →
      0 ≤ M_β → (∀ d₂ ∈ S₂, |β d₂| ≤ M_β) →
      S₂ ⊆ (Finset.Icc 1 B).filter (fun d => Odd d ∧ Squarefree d ∧ Nat.Coprime d N) →
      1 ≤ M_τ4 →
      (∀ n ∈ Finset.Icc 1 (max R₂ (N * B ^ 4)), (n.divisors.card : ℝ) ≤ M_τ4) →
      (∀ m_L ∈ Finset.Icc 1 (B ^ 2),
        (Hfn m_L : ℝ) ≤ (3 * (D₁ : ℝ) * (m_L : ℝ) / ((Q₂ - Q₁ : ℕ) : ℝ)) * X_scale ∧
        2 * Hfn m_L * B ^ 2 < R₁) →
      (∀ r₁ ∈ (Finset.Ioc R₁ R₂).filter Nat.Prime,
        |Q₀ - (N : ℝ) / (r₁ : ℝ)| ≤ ((Q₂ - Q₁ : ℕ) : ℝ) * W_osc) →
      let Ip := (Finset.Ioc R₁ R₂).filter Nat.Prime
      let L_Q := Q₂ - Q₁
      let D₁_supp := (Finset.Icc 1 (3 * D₁)).filter (fun d₁ => Odd d₁ ∧ Nat.Coprime d₁ N)
      ‖∑ d₁ ∈ D₁_supp, ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
        ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
          ((β d₂ * β d₃ : ℝ) : ℂ) *
          (let g := Nat.gcd d₂ d₃
           let d₂p := d₂ / g
           let d₃p := d₃ / g
           let m_L := g * d₂p * d₃p
           let L := d₁ * m_L
           let Hset := (Finset.Icc (-(Hfn m_L : ℤ)) (Hfn m_L : ℤ)).filter (fun h : ℤ => h ≠ 0)
           (((L_Q : ℝ) / (L : ℝ) : ℝ) : ℂ) *
             ∑ h ∈ Hset,
               SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / (L : ℝ)) *
                 SwitchSqrt.eC (-(h : ℝ) * Q₀ / (L : ℝ)) *
                 ∑ r₁ ∈ Ip,
                   ∑ r₂ ∈ Ip.filter (fun r₂ => r₂ ≠ r₁ ∧ r₁ % (d₁ * g) = r₂ % (d₁ * g)),
                     SwitchSqrt.eC (((h : ℝ) *
                       (crtPairSol (d₁ * g) d₂p d₃p N r₁ r₂ : ℝ)) / (L : ℝ)))‖ ≤
        C_Wo * M_β ^ 2 * M_τ4 ^ 4 * X_scale ^ 3 * W_osc ^ 2 *
          (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) ^ 2 *
          ((B : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) +
           ((R₂ - R₁ : ℕ) : ℝ) ^ 2 * Real.sqrt (((Q₂ - Q₁ : ℕ) : ℝ) / (D₁ : ℝ)) +
           (((R₂ - R₁ : ℕ) : ℝ) ^ 2 / Real.sqrt (D₁ : ℝ)) *
             (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt (Real.sqrt (R₂ : ℝ))) := by
  obtain ⟨C_divN, hCdivN, hdivN⟩ := offdiag_divN_part_le
  obtain ⟨C_sm2, hCsm2, hsm2⟩ := smooth_d1_pair_kloosterman_Icc_le
  obtain ⟨M_hat, hM_hat, _, hhat0, _, _⟩ := SwitchSqrt.bumpHat_deriv_bounds
  refine ⟨C_divN + 10 * M_hat + 6600 * Real.sqrt C_sm2, by positivity, ?_⟩
  intro N R₁ R₂ Q₁ Q₂ D₁ B S₂ Hfn β Q₀ M_β M_τ4 X_scale W_osc
    hN hcube hD₁ hB h6D_R1 hB_R1 hR hR2_2R1 hQ hX hWosc hMβ hβ_bd hS₂_sub hMτ4 hτ_bd hH_bd hQ0_bd
    Ip L_Q D₁_supp
  have hD₁_1 : 1 ≤ D₁ := by omega
  have hLQ : 1 ≤ L_Q := by dsimp only [L_Q]; omega
  have hR₂_1 : 1 ≤ R₂ := by omega
  let Ip_div := Ip.filter (fun r₁ => r₁ ∣ N)
  let Ip_cop := Ip.filter (fun r₁ => ¬ r₁ ∣ N)
  let mL_fn (d₂ d₃ : ℕ) : ℕ := Nat.gcd d₂ d₃ * (d₂ / Nat.gcd d₂ d₃) * (d₃ / Nat.gcd d₂ d₃)
  let Hset_fn (d₂ d₃ : ℕ) : Finset ℤ :=
    (Finset.Icc (-(Hfn (mL_fn d₂ d₃) : ℤ)) (Hfn (mL_fn d₂ d₃) : ℤ)).filter (fun h : ℤ => h ≠ 0)
  let r2Sum (d₁ d₂ d₃ : ℕ) (h : ℤ) (r₁ : ℕ) : ℂ :=
    let g := Nat.gcd d₂ d₃
    ∑ r₂ ∈ Ip.filter (fun r₂ => r₂ ≠ r₁ ∧ r₁ % (d₁ * g) = r₂ % (d₁ * g)),
      SwitchSqrt.eC (((h : ℝ) *
        (crtPairSol (d₁ * g) (d₂ / g) (d₃ / g) N r₁ r₂ : ℝ)) / ((d₁ * mL_fn d₂ d₃ : ℕ) : ℝ))
  let blockTerm (I_sub : Finset ℕ) : ℂ :=
    ∑ d₁ ∈ D₁_supp, ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
      ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
        ((β d₂ * β d₃ : ℝ) : ℂ) *
        ((((L_Q : ℝ) / ((d₁ * mL_fn d₂ d₃ : ℕ) : ℝ) : ℝ) : ℂ) *
          ∑ h ∈ Hset_fn d₂ d₃,
            SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / ((d₁ * mL_fn d₂ d₃ : ℕ) : ℝ)) *
              SwitchSqrt.eC (-(h : ℝ) * Q₀ / ((d₁ * mL_fn d₂ d₃ : ℕ) : ℝ)) *
              ∑ r₁ ∈ I_sub, r2Sum d₁ d₂ d₃ h r₁)
  have hsplit_Ip : blockTerm Ip = blockTerm Ip_div + blockTerm Ip_cop := by
    dsimp only [blockTerm]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro d₁ _
    rw [← mul_add]
    refine congrArg₂ (· * ·) rfl ?_
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro d₂ _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro d₃ _
    rw [← mul_add]
    refine congrArg₂ (· * ·) rfl ?_
    rw [← mul_add]
    refine congrArg₂ (· * ·) rfl ?_
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro h _
    rw [← mul_add]
    refine congrArg₂ (· * ·) rfl ?_
    exact (Finset.sum_filter_add_sum_filter_not Ip (fun r₁ => r₁ ∣ N)
      (fun r₁ => r2Sum d₁ d₂ d₃ h r₁)).symm
  have hdiv_le : ‖blockTerm Ip_div‖ ≤
      C_divN * M_β ^ 2 * X_scale * (B : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) :=
    hdivN N R₁ R₂ Q₁ Q₂ D₁ B S₂ Hfn β Q₀ M_β X_scale
      hN hcube hD₁_1 hB hR hQ hX hMβ hβ_bd hS₂_sub (fun m hm => (hH_bd m hm).1)
  -- Now bound blockTerm Ip_cop:
  let D₁_active := (Finset.Icc (D₁ / 2 + 1) (3 * D₁)).filter
    (fun d₁ : ℕ => Odd d₁ ∧ Nat.Coprime d₁ N)
  set S_max : ℕ := 2 * (R₂ - R₁) / D₁
  let Sset := (Finset.Icc (-(S_max : ℤ)) (S_max : ℤ)).filter (fun s : ℤ => s ≠ 0)
  have hSmax_lt_R1 : S_max < R₁ := by
    dsimp only [S_max]
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < D₁)]
    have hsub : R₂ - R₁ ≤ R₁ := by omega
    nlinarith
  have hSmax_le_R2 : S_max ≤ R₂ := by omega
  have hcop_active :
      blockTerm Ip_cop =
      ∑ r₁ ∈ Ip_cop, ∑ s ∈ Sset,
        ∑ d₁ ∈ (Finset.Icc (D₁ / 2 + 1) (offDiagD1Hi R₁ R₂ D₁ r₁ s)).filter
            (fun d₁ : ℕ => Odd d₁ ∧ Nat.Coprime d₁ N ∧ ((r₁ : ℤ) + s * (d₁ : ℤ)).toNat.Prime),
          ∑ pa ∈ S₂ ×ˢ S₂, ∑ h_a ∈ Hset_fn pa.1 pa.2,
            (let g := Nat.gcd pa.1 pa.2
             let d₂p := pa.1 / g
             let d₃p := pa.2 / g
             let m_L := mL_fn pa.1 pa.2
             let Q_a := d₃p * r₁
             let C_a : ℤ := - h_a * (N : ℤ) * (s / (g : ℤ)) * (zmodInvNat Q_a d₂p : ℤ)
             if ((g : ℤ) ∣ s) ∧ Nat.Coprime d₁ pa.1 ∧ Nat.Coprime d₁ pa.2 ∧
                 IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q_a) then
               ((β pa.1 * β pa.2 : ℝ) : ℂ) *
                 (((L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
                 SwitchSqrt.weightKernel
                   ((h_a : ℝ) * (L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ))
                   ((h_a : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * m_L : ℕ) : ℝ))
                   ((d₁ : ℝ) / (D₁ : ℝ)) *
                 SwitchSqrt.eC (((C_a : ℝ) *
                   (zmodInvInt Q_a ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q_a : ℝ))
             else 0) := by
    have hD_sub : D₁_active ⊆ D₁_supp := by
      intro d₁ hd₁
      have hf := Finset.mem_filter.mp hd₁
      have hI := Finset.mem_Icc.mp hf.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hI.2⟩, hf.2⟩
    have hstep1 :
        blockTerm Ip_cop =
        ∑ d₁ ∈ D₁_active, ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
          ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
            ((β d₂ * β d₃ : ℝ) : ℂ) *
            ((((L_Q : ℝ) / ((d₁ * mL_fn d₂ d₃ : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ h ∈ Hset_fn d₂ d₃,
                SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / ((d₁ * mL_fn d₂ d₃ : ℕ) : ℝ)) *
                  SwitchSqrt.eC (-(h : ℝ) * Q₀ / ((d₁ * mL_fn d₂ d₃ : ℕ) : ℝ)) *
                  ∑ r₁ ∈ Ip_cop, r2Sum d₁ d₂ d₃ h r₁) := by
      dsimp only [blockTerm]
      symm
      refine Finset.sum_subset hD_sub ?_
      intro d₁ hd₁ hnot
      have hf := Finset.mem_filter.mp hd₁
      have hsmall : 2 * d₁ ≤ D₁ := by
        by_contra hgt
        exact hnot (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Icc.mp hf.1).2⟩, hf.2⟩)
      have hb0 : SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) = 0 := by
        apply SwitchSqrt.bumpFun_eq_zero_of_le
        rw [div_le_iff₀ (by exact_mod_cast hD₁_1 : (0 : ℝ) < (D₁ : ℝ))]
        have : (2 : ℝ) * (d₁ : ℝ) ≤ (D₁ : ℝ) := by exact_mod_cast hsmall
        linarith
      rw [hb0, Complex.ofReal_zero, zero_mul]
    rw [hstep1]
    have hstep2 :
        (∑ d₁ ∈ D₁_active, ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
          ∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
            ((β d₂ * β d₃ : ℝ) : ℂ) *
            ((((L_Q : ℝ) / ((d₁ * mL_fn d₂ d₃ : ℕ) : ℝ) : ℝ) : ℂ) *
              ∑ h ∈ Hset_fn d₂ d₃,
                SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / ((d₁ * mL_fn d₂ d₃ : ℕ) : ℝ)) *
                  SwitchSqrt.eC (-(h : ℝ) * Q₀ / ((d₁ * mL_fn d₂ d₃ : ℕ) : ℝ)) *
                  ∑ r₁ ∈ Ip_cop, r2Sum d₁ d₂ d₃ h r₁)) =
        ∑ r₁ ∈ Ip_cop, ∑ pa ∈ S₂ ×ˢ S₂, ∑ h_a ∈ Hset_fn pa.1 pa.2,
          ∑ d₁ ∈ D₁_active,
            if Nat.Coprime d₁ pa.1 ∧ Nat.Coprime d₁ pa.2 then
              ∑ r₂ ∈ Ip.filter
                  (fun r₂ => r₂ ≠ r₁ ∧ r₁ % (d₁ * Nat.gcd pa.1 pa.2) = r₂ % (d₁ * Nat.gcd pa.1 pa.2)),
                ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
                  (((β pa.1 * β pa.2 : ℝ) : ℂ) *
                    ((((L_Q : ℝ) / ((d₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ) : ℝ) : ℂ) *
                      (SwitchSqrt.bumpHat
                        ((h_a : ℝ) * (L_Q : ℝ) / ((d₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
                        SwitchSqrt.eC (-(h_a : ℝ) * Q₀ / ((d₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
                        SwitchSqrt.eC (((h_a : ℝ) *
                          (crtPairSol (d₁ * Nat.gcd pa.1 pa.2)
                            (pa.1 / Nat.gcd pa.1 pa.2) (pa.2 / Nat.gcd pa.1 pa.2) N r₁ r₂ : ℝ)) /
                          ((d₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)))))
            else 0 := by
      have h1 : ∀ d₁ ∈ D₁_active,
          ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
            (∑ d₂ ∈ S₂.filter (Nat.Coprime d₁), ∑ d₃ ∈ S₂.filter (Nat.Coprime d₁),
              ((β d₂ * β d₃ : ℝ) : ℂ) *
              ((((L_Q : ℝ) / ((d₁ * mL_fn d₂ d₃ : ℕ) : ℝ) : ℝ) : ℂ) *
                ∑ h ∈ Hset_fn d₂ d₃,
                  SwitchSqrt.bumpHat ((h : ℝ) * (L_Q : ℝ) / ((d₁ * mL_fn d₂ d₃ : ℕ) : ℝ)) *
                    SwitchSqrt.eC (-(h : ℝ) * Q₀ / ((d₁ * mL_fn d₂ d₃ : ℕ) : ℝ)) *
                    ∑ r₁ ∈ Ip_cop, r2Sum d₁ d₂ d₃ h r₁)) =
          ∑ r₁ ∈ Ip_cop, ∑ pa ∈ S₂ ×ˢ S₂, ∑ h_a ∈ Hset_fn pa.1 pa.2,
            if Nat.Coprime d₁ pa.1 ∧ Nat.Coprime d₁ pa.2 then
              ∑ r₂ ∈ Ip.filter
                  (fun r₂ => r₂ ≠ r₁ ∧ r₁ % (d₁ * Nat.gcd pa.1 pa.2) = r₂ % (d₁ * Nat.gcd pa.1 pa.2)),
                ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
                  (((β pa.1 * β pa.2 : ℝ) : ℂ) *
                    ((((L_Q : ℝ) / ((d₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ) : ℝ) : ℂ) *
                      (SwitchSqrt.bumpHat
                        ((h_a : ℝ) * (L_Q : ℝ) / ((d₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
                        SwitchSqrt.eC (-(h_a : ℝ) * Q₀ / ((d₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
                        SwitchSqrt.eC (((h_a : ℝ) *
                          (crtPairSol (d₁ * Nat.gcd pa.1 pa.2)
                            (pa.1 / Nat.gcd pa.1 pa.2) (pa.2 / Nat.gcd pa.1 pa.2) N r₁ r₂ : ℝ)) /
                          ((d₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)))))
            else 0 := by
        intro d₁ _
        rw [sum_filter_coprime_pair_eq_product, Finset.mul_sum]
        have hswap_r :
            (∑ pa ∈ S₂ ×ˢ S₂,
              ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
                if Nat.Coprime d₁ pa.1 ∧ Nat.Coprime d₁ pa.2 then
                  ((β pa.1 * β pa.2 : ℝ) : ℂ) *
                    ((((L_Q : ℝ) / ((d₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ) : ℝ) : ℂ) *
                      ∑ h_a ∈ Hset_fn pa.1 pa.2,
                        SwitchSqrt.bumpHat
                          ((h_a : ℝ) * (L_Q : ℝ) / ((d₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
                          SwitchSqrt.eC (-(h_a : ℝ) * Q₀ / ((d₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
                          ∑ r₁ ∈ Ip_cop, r2Sum d₁ pa.1 pa.2 h_a r₁)
                else 0) =
            ∑ pa ∈ S₂ ×ˢ S₂, ∑ r₁ ∈ Ip_cop, ∑ h_a ∈ Hset_fn pa.1 pa.2,
              if Nat.Coprime d₁ pa.1 ∧ Nat.Coprime d₁ pa.2 then
                ∑ r₂ ∈ Ip.filter
                    (fun r₂ => r₂ ≠ r₁ ∧ r₁ % (d₁ * Nat.gcd pa.1 pa.2) = r₂ % (d₁ * Nat.gcd pa.1 pa.2)),
                  ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
                    (((β pa.1 * β pa.2 : ℝ) : ℂ) *
                      ((((L_Q : ℝ) / ((d₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ) : ℝ) : ℂ) *
                        (SwitchSqrt.bumpHat
                          ((h_a : ℝ) * (L_Q : ℝ) / ((d₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
                          SwitchSqrt.eC (-(h_a : ℝ) * Q₀ / ((d₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
                          SwitchSqrt.eC (((h_a : ℝ) *
                            (crtPairSol (d₁ * Nat.gcd pa.1 pa.2)
                              (pa.1 / Nat.gcd pa.1 pa.2) (pa.2 / Nat.gcd pa.1 pa.2) N r₁ r₂ : ℝ)) /
                            ((d₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)))))
              else 0 := by
          apply Finset.sum_congr rfl; intro pa _
          by_cases hc : Nat.Coprime d₁ pa.1 ∧ Nat.Coprime d₁ pa.2
          · rw [ite_eq_left hc]
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            trans (∑ h_a ∈ Hset_fn pa.1 pa.2, ∑ r₁ ∈ Ip_cop,
              if Nat.Coprime d₁ pa.1 ∧ Nat.Coprime d₁ pa.2 then
                ∑ r₂ ∈ Ip.filter
                    (fun r₂ => r₂ ≠ r₁ ∧ r₁ % (d₁ * Nat.gcd pa.1 pa.2) = r₂ % (d₁ * Nat.gcd pa.1 pa.2)),
                  ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
                    (((β pa.1 * β pa.2 : ℝ) : ℂ) *
                      ((((L_Q : ℝ) / ((d₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ) : ℝ) : ℂ) *
                        (SwitchSqrt.bumpHat
                          ((h_a : ℝ) * (L_Q : ℝ) / ((d₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
                          SwitchSqrt.eC (-(h_a : ℝ) * Q₀ / ((d₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
                          SwitchSqrt.eC (((h_a : ℝ) *
                            (crtPairSol (d₁ * Nat.gcd pa.1 pa.2)
                              (pa.1 / Nat.gcd pa.1 pa.2) (pa.2 / Nat.gcd pa.1 pa.2) N r₁ r₂ : ℝ)) /
                            ((d₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)))))
              else 0)
            · apply Finset.sum_congr rfl; intro h_a _
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro r₁ _
              rw [ite_eq_left hc]
              dsimp only [r2Sum]
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            · exact Finset.sum_comm
          · simp only [hc, ↓reduceIte, mul_zero, Finset.sum_const_zero]
        rw [hswap_r, Finset.sum_comm (s := S₂ ×ˢ S₂)]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm (s := D₁_active)]
      apply Finset.sum_congr rfl; intro r₁ _
      rw [Finset.sum_comm (s := D₁_active)]
      apply Finset.sum_congr rfl; intro pa _
      rw [Finset.sum_comm (s := D₁_active)]
    rw [hstep2]
    apply Finset.sum_congr rfl; intro r₁ hr₁
    have hr₁_Ip := (Finset.mem_filter.mp hr₁).1
    have hr₁_pr : r₁.Prime := (Finset.mem_filter.mp hr₁_Ip).2
    have hr₁_I := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₁_Ip).1
    have hreidx_pa : ∀ pa ∈ S₂ ×ˢ S₂, ∀ h_a ∈ Hset_fn pa.1 pa.2,
        (∑ d₁ ∈ D₁_active,
          if Nat.Coprime d₁ pa.1 ∧ Nat.Coprime d₁ pa.2 then
            ∑ r₂ ∈ Ip.filter
                (fun r₂ => r₂ ≠ r₁ ∧ r₁ % (d₁ * Nat.gcd pa.1 pa.2) = r₂ % (d₁ * Nat.gcd pa.1 pa.2)),
              ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
                (((β pa.1 * β pa.2 : ℝ) : ℂ) *
                  ((((L_Q : ℝ) / ((d₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ) : ℝ) : ℂ) *
                    (SwitchSqrt.bumpHat
                      ((h_a : ℝ) * (L_Q : ℝ) / ((d₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
                      SwitchSqrt.eC (-(h_a : ℝ) * Q₀ / ((d₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
                      SwitchSqrt.eC (((h_a : ℝ) *
                        (crtPairSol (d₁ * Nat.gcd pa.1 pa.2)
                          (pa.1 / Nat.gcd pa.1 pa.2) (pa.2 / Nat.gcd pa.1 pa.2) N r₁ r₂ : ℝ)) /
                        ((d₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)))))
          else 0) =
        ∑ s ∈ Sset,
          ∑ d₁ ∈ (Finset.Icc (D₁ / 2 + 1) (offDiagD1Hi R₁ R₂ D₁ r₁ s)).filter
              (fun d₁ : ℕ => Odd d₁ ∧ Nat.Coprime d₁ N ∧ ((r₁ : ℤ) + s * (d₁ : ℤ)).toNat.Prime),
            (let g := Nat.gcd pa.1 pa.2
             let d₂p := pa.1 / g
             let d₃p := pa.2 / g
             let m_L := mL_fn pa.1 pa.2
             let Q_a := d₃p * r₁
             let C_a : ℤ := - h_a * (N : ℤ) * (s / (g : ℤ)) * (zmodInvNat Q_a d₂p : ℤ)
             if ((g : ℤ) ∣ s) ∧ Nat.Coprime d₁ pa.1 ∧ Nat.Coprime d₁ pa.2 ∧
                 IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q_a) then
               ((β pa.1 * β pa.2 : ℝ) : ℂ) *
                 (((L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
                 SwitchSqrt.weightKernel
                   ((h_a : ℝ) * (L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ))
                   ((h_a : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * m_L : ℕ) : ℝ))
                   ((d₁ : ℝ) / (D₁ : ℝ)) *
                 SwitchSqrt.eC (((C_a : ℝ) *
                   (zmodInvInt Q_a ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q_a : ℝ))
             else 0) := by
      intro pa hpa h_a _
      have ha2_f := Finset.mem_filter.mp (hS₂_sub (Finset.mem_product.mp hpa).1)
      have ha3_f := Finset.mem_filter.mp (hS₂_sub (Finset.mem_product.mp hpa).2)
      have ha2_I := Finset.mem_Icc.mp ha2_f.1
      have ha3_I := Finset.mem_Icc.mp ha3_f.1
      exact offdiag_pair_reindex_eq hD₁ ha2_I.1 ha3_I.1 h6D_R1
        (lt_of_le_of_lt ha2_I.2 hB_R1) (lt_of_le_of_lt ha3_I.2 hB_R1)
        ha2_f.2.2.1 ha3_f.2.2.1 ha2_f.2.2.2 hr₁_pr hr₁_I.1 hr₁_I.2
    have hcongr_pa :
        (∑ pa ∈ S₂ ×ˢ S₂, ∑ h_a ∈ Hset_fn pa.1 pa.2,
          ∑ d₁ ∈ D₁_active,
            if Nat.Coprime d₁ pa.1 ∧ Nat.Coprime d₁ pa.2 then
              ∑ r₂ ∈ Ip.filter
                  (fun r₂ => r₂ ≠ r₁ ∧ r₁ % (d₁ * Nat.gcd pa.1 pa.2) = r₂ % (d₁ * Nat.gcd pa.1 pa.2)),
                ((SwitchSqrt.bumpFun ((d₁ : ℝ) / (D₁ : ℝ)) : ℝ) : ℂ) *
                  (((β pa.1 * β pa.2 : ℝ) : ℂ) *
                    ((((L_Q : ℝ) / ((d₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ) : ℝ) : ℂ) *
                      (SwitchSqrt.bumpHat
                        ((h_a : ℝ) * (L_Q : ℝ) / ((d₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
                        SwitchSqrt.eC (-(h_a : ℝ) * Q₀ / ((d₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)) *
                        SwitchSqrt.eC (((h_a : ℝ) *
                          (crtPairSol (d₁ * Nat.gcd pa.1 pa.2)
                            (pa.1 / Nat.gcd pa.1 pa.2) (pa.2 / Nat.gcd pa.1 pa.2) N r₁ r₂ : ℝ)) /
                          ((d₁ * mL_fn pa.1 pa.2 : ℕ) : ℝ)))))
            else 0) =
        ∑ pa ∈ S₂ ×ˢ S₂, ∑ h_a ∈ Hset_fn pa.1 pa.2,
          ∑ s ∈ Sset,
            ∑ d₁ ∈ (Finset.Icc (D₁ / 2 + 1) (offDiagD1Hi R₁ R₂ D₁ r₁ s)).filter
                (fun d₁ : ℕ => Odd d₁ ∧ Nat.Coprime d₁ N ∧ ((r₁ : ℤ) + s * (d₁ : ℤ)).toNat.Prime),
              (let g := Nat.gcd pa.1 pa.2
               let d₂p := pa.1 / g
               let d₃p := pa.2 / g
               let m_L := mL_fn pa.1 pa.2
               let Q_a := d₃p * r₁
               let C_a : ℤ := - h_a * (N : ℤ) * (s / (g : ℤ)) * (zmodInvNat Q_a d₂p : ℤ)
               if ((g : ℤ) ∣ s) ∧ Nat.Coprime d₁ pa.1 ∧ Nat.Coprime d₁ pa.2 ∧
                   IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q_a) then
                 ((β pa.1 * β pa.2 : ℝ) : ℂ) *
                   (((L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
                   SwitchSqrt.weightKernel
                     ((h_a : ℝ) * (L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ))
                     ((h_a : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * m_L : ℕ) : ℝ))
                     ((d₁ : ℝ) / (D₁ : ℝ)) *
                   SwitchSqrt.eC (((C_a : ℝ) *
                     (zmodInvInt Q_a ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q_a : ℝ))
               else 0) :=
      Finset.sum_congr rfl fun pa hpa => Finset.sum_congr rfl (hreidx_pa pa hpa)
    rw [hcongr_pa]
    trans (∑ pa ∈ S₂ ×ˢ S₂, ∑ s ∈ Sset,
      ∑ d₁ ∈ (Finset.Icc (D₁ / 2 + 1) (offDiagD1Hi R₁ R₂ D₁ r₁ s)).filter
          (fun d₁ : ℕ => Odd d₁ ∧ Nat.Coprime d₁ N ∧ ((r₁ : ℤ) + s * (d₁ : ℤ)).toNat.Prime),
        ∑ h_a ∈ Hset_fn pa.1 pa.2,
          (let g := Nat.gcd pa.1 pa.2
           let d₂p := pa.1 / g
           let d₃p := pa.2 / g
           let m_L := mL_fn pa.1 pa.2
           let Q_a := d₃p * r₁
           let C_a : ℤ := - h_a * (N : ℤ) * (s / (g : ℤ)) * (zmodInvNat Q_a d₂p : ℤ)
           if ((g : ℤ) ∣ s) ∧ Nat.Coprime d₁ pa.1 ∧ Nat.Coprime d₁ pa.2 ∧
               IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q_a) then
             ((β pa.1 * β pa.2 : ℝ) : ℂ) *
               (((L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
               SwitchSqrt.weightKernel
                 ((h_a : ℝ) * (L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ))
                 ((h_a : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * m_L : ℕ) : ℝ))
                 ((d₁ : ℝ) / (D₁ : ℝ)) *
               SwitchSqrt.eC (((C_a : ℝ) *
                 (zmodInvInt Q_a ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q_a : ℝ))
           else 0))
    · apply Finset.sum_congr rfl; intro pa _
      rw [Finset.sum_comm (s := Hset_fn pa.1 pa.2)]
      apply Finset.sum_congr rfl; intro s _
      rw [Finset.sum_comm (s := Hset_fn pa.1 pa.2)]
    · rw [Finset.sum_comm (s := S₂ ×ˢ S₂)]
      apply Finset.sum_congr rfl; intro s _
      rw [Finset.sum_comm (s := S₂ ×ˢ S₂)]
  -- Sum offdiag_coprime_rs_cs2_le over s ∈ Sset and r₁ ∈ Ip_cop:
  have hlog_BR_nn : 0 ≤ Real.log ((B ^ 4 * R₂ : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Nat.mul_pos (Nat.one_le_pow 4 B hB) hR₂_1)
  have hsum_s_inv :
      (∑ s ∈ Sset, (1 : ℝ) / (s.natAbs : ℝ)) ≤
      2 * (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) := by
    have h1 := sum_inv_natAbs_Icc_le S_max R₂ hR₂_1 hSmax_le_R2
    have h2 : Real.log (R₂ : ℝ) ≤ Real.log ((B ^ 4 * R₂ : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hR₂_1)
        (by exact_mod_cast Nat.le_mul_of_pos_left R₂ (Nat.one_le_pow 4 B hB))
    linarith
  have hsum_s_sqrt :
      (∑ s ∈ Sset, (1 : ℝ) / Real.sqrt (s.natAbs : ℝ)) ≤
      6 * (Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) / Real.sqrt (D₁ : ℝ)) := by
    have h1 := sum_inv_sqrt_natAbs_Icc_le S_max
    have hD1_pos : (0 : ℝ) < (D₁ : ℝ) := by exact_mod_cast hD₁_1
    have hS_le : (S_max : ℝ) ≤ 2 * ((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ) := by
      rw [le_div_iff₀ hD1_pos]
      have hmul : S_max * D₁ ≤ 2 * (R₂ - R₁) := Nat.div_mul_le_self _ _
      have hmulR : ((S_max * D₁ : ℕ) : ℝ) ≤ ((2 * (R₂ - R₁) : ℕ) : ℝ) := Nat.cast_le.mpr hmul
      push_cast at hmulR; linarith
    have hsqrt_le : 4 * Real.sqrt (S_max : ℝ) ≤
        6 * (Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) / Real.sqrt (D₁ : ℝ)) := by
      have hsq : (4 * Real.sqrt (S_max : ℝ)) ^ 2 ≤
          (6 * (Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) / Real.sqrt (D₁ : ℝ))) ^ 2 := by
        rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
          Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hD1_pos.le]
        have : 16 * (S_max : ℝ) ≤ 36 * (((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ)) := by
          have : 16 * (2 * ((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ)) ≤
              36 * (((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ)) := by
            have hq_nn : 0 ≤ ((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ) := by positivity
            have heq32 : 16 * (2 * ((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ)) =
                32 * (((R₂ - R₁ : ℕ) : ℝ) / (D₁ : ℝ)) := by ring
            linarith
          linarith
        linarith
      have hrhs_nn : 0 ≤ 6 * (Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) / Real.sqrt (D₁ : ℝ)) := by positivity
      nlinarith [Real.sqrt_nonneg (S_max : ℝ)]
    exact h1.trans hsqrt_le
  set B_r1 : ℝ :=
    (10 * M_hat * M_β ^ 2 * M_τ4 ^ 4 * X_scale ^ 3 * W_osc ^ 2 *
      (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) ^ 2 *
      ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((L_Q : ℝ) / (D₁ : ℝ))) +
    (6600 * Real.sqrt C_sm2 * M_β ^ 2 * M_τ4 ^ 4 * X_scale ^ 3 * W_osc ^ 2 *
      (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) ^ 2 *
      (((R₂ - R₁ : ℕ) : ℝ) / Real.sqrt (D₁ : ℝ)) *
      (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt (Real.sqrt (R₂ : ℝ)))
  have hBr1_nn : 0 ≤ B_r1 := by dsimp only [B_r1]; positivity
  have hcop_le : ‖blockTerm Ip_cop‖ ≤ ((R₂ - R₁ : ℕ) : ℝ) * B_r1 := by
    rw [hcop_active]
    have hper_r1 : ∀ r₁ ∈ Ip_cop,
        ‖∑ s ∈ Sset,
          ∑ d₁ ∈ (Finset.Icc (D₁ / 2 + 1) (offDiagD1Hi R₁ R₂ D₁ r₁ s)).filter
              (fun d₁ : ℕ => Odd d₁ ∧ Nat.Coprime d₁ N ∧ ((r₁ : ℤ) + s * (d₁ : ℤ)).toNat.Prime),
            ∑ pa ∈ S₂ ×ˢ S₂, ∑ h_a ∈ Hset_fn pa.1 pa.2,
              (let g := Nat.gcd pa.1 pa.2
               let d₂p := pa.1 / g
               let d₃p := pa.2 / g
               let m_L := mL_fn pa.1 pa.2
               let Q_a := d₃p * r₁
               let C_a : ℤ := - h_a * (N : ℤ) * (s / (g : ℤ)) * (zmodInvNat Q_a d₂p : ℤ)
               if ((g : ℤ) ∣ s) ∧ Nat.Coprime d₁ pa.1 ∧ Nat.Coprime d₁ pa.2 ∧
                   IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q_a) then
                 ((β pa.1 * β pa.2 : ℝ) : ℂ) *
                   (((L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
                   SwitchSqrt.weightKernel
                     ((h_a : ℝ) * (L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ))
                     ((h_a : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * m_L : ℕ) : ℝ))
                     ((d₁ : ℝ) / (D₁ : ℝ)) *
                   SwitchSqrt.eC (((C_a : ℝ) *
                     (zmodInvInt Q_a ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q_a : ℝ))
               else 0)‖ ≤ B_r1 := by
      intro r₁ hr₁
      have hr₁_Ip := (Finset.mem_filter.mp hr₁).1
      have hr₁_N : ¬ r₁ ∣ N := (Finset.mem_filter.mp hr₁).2
      have hr₁_pr : r₁.Prime := (Finset.mem_filter.mp hr₁_Ip).2
      have hr₁_I := Finset.mem_Ioc.mp (Finset.mem_filter.mp hr₁_Ip).1
      set KZ : ℝ := 5 * M_hat * M_β ^ 2 * M_τ4 ^ 2 * X_scale ^ 3 * W_osc ^ 2 *
        (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) *
        ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((L_Q : ℝ) / (D₁ : ℝ))
      set KNZ : ℝ := 1100 * Real.sqrt C_sm2 * M_β ^ 2 * M_τ4 ^ 4 * X_scale ^ 3 * W_osc ^ 2 *
        (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) *
        Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) *
        (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt (Real.sqrt (R₂ : ℝ))
      have hper_s : ∀ s ∈ Sset,
          ‖∑ d₁ ∈ (Finset.Icc (D₁ / 2 + 1) (offDiagD1Hi R₁ R₂ D₁ r₁ s)).filter
              (fun d₁ : ℕ => Odd d₁ ∧ Nat.Coprime d₁ N ∧ ((r₁ : ℤ) + s * (d₁ : ℤ)).toNat.Prime),
            ∑ pa ∈ S₂ ×ˢ S₂, ∑ h_a ∈ Hset_fn pa.1 pa.2,
              (let g := Nat.gcd pa.1 pa.2
               let d₂p := pa.1 / g
               let d₃p := pa.2 / g
               let m_L := mL_fn pa.1 pa.2
               let Q_a := d₃p * r₁
               let C_a : ℤ := - h_a * (N : ℤ) * (s / (g : ℤ)) * (zmodInvNat Q_a d₂p : ℤ)
               if ((g : ℤ) ∣ s) ∧ Nat.Coprime d₁ pa.1 ∧ Nat.Coprime d₁ pa.2 ∧
                   IsUnit (((r₁ : ℤ) + s * (d₁ : ℤ) : ℤ) : ZMod Q_a) then
                 ((β pa.1 * β pa.2 : ℝ) : ℂ) *
                   (((L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ) : ℝ) : ℂ) *
                   SwitchSqrt.weightKernel
                     ((h_a : ℝ) * (L_Q : ℝ) / ((D₁ * m_L : ℕ) : ℝ))
                     ((h_a : ℝ) * (Q₀ - (N : ℝ) / (r₁ : ℝ)) / ((D₁ * m_L : ℕ) : ℝ))
                     ((d₁ : ℝ) / (D₁ : ℝ)) *
                   SwitchSqrt.eC (((C_a : ℝ) *
                     (zmodInvInt Q_a ((r₁ : ℤ) + s * (d₁ : ℤ)) : ℝ)) / (Q_a : ℝ))
               else 0)‖ ≤
          KZ * ((1 : ℝ) / (s.natAbs : ℝ)) + KNZ * ((1 : ℝ) / Real.sqrt (s.natAbs : ℝ)) := by
        intro s hs
        have hs_I := Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
        have hs_ne : s ≠ 0 := (Finset.mem_filter.mp hs).2
        have hs_lt_R1 : s.natAbs < R₁ := by omega
        have hcs2 := offdiag_coprime_rs_cs2_le hCsm2 hM_hat hhat0 hsm2
          hN hD₁ hB h6D_R1 hB_R1 hR hLQ hX hWosc hMβ hβ_bd hS₂_sub hMτ4 hτ_bd hH_bd
          hr₁_pr hr₁_I.1 hr₁_I.2 hr₁_N (hQ0_bd r₁ hr₁_Ip) hs_ne hs_lt_R1
        dsimp only at hcs2
        refine hcs2.trans_eq ?_
        dsimp only [KZ, KNZ]; ring
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hper_s).trans ?_)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hZ_s : KZ * (∑ s ∈ Sset, (1 : ℝ) / (s.natAbs : ℝ)) ≤
          10 * M_hat * M_β ^ 2 * M_τ4 ^ 4 * X_scale ^ 3 * W_osc ^ 2 *
            (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) ^ 2 *
            ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((L_Q : ℝ) / (D₁ : ℝ)) := by
        refine (mul_le_mul_of_nonneg_left hsum_s_inv (by dsimp only [KZ]; positivity)).trans ?_
        dsimp only [KZ]
        have hM24 : M_τ4 ^ 2 ≤ M_τ4 ^ 4 := pow_le_pow_right₀ hMτ4 (by omega)
        have hbase : 0 ≤ 10 * M_hat * M_β ^ 2 * X_scale ^ 3 * W_osc ^ 2 *
            (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) ^ 2 *
            ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((L_Q : ℝ) / (D₁ : ℝ)) := by positivity
        have h1 := mul_le_mul_of_nonneg_left hM24 hbase
        linarith
      have hNZ_s : KNZ * (∑ s ∈ Sset, (1 : ℝ) / Real.sqrt (s.natAbs : ℝ)) ≤
          6600 * Real.sqrt C_sm2 * M_β ^ 2 * M_τ4 ^ 4 * X_scale ^ 3 * W_osc ^ 2 *
            (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) ^ 2 *
            (((R₂ - R₁ : ℕ) : ℝ) / Real.sqrt (D₁ : ℝ)) *
            (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt (Real.sqrt (R₂ : ℝ)) := by
        refine (mul_le_mul_of_nonneg_left hsum_s_sqrt (by dsimp only [KNZ]; positivity)).trans ?_
        dsimp only [KNZ]
        have hsq_R : Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) =
            ((R₂ - R₁ : ℕ) : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
        have hlog12 : 1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ) ≤
            (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) ^ 2 := by nlinarith
        have hre : (1100 * Real.sqrt C_sm2 * M_β ^ 2 * M_τ4 ^ 4 * X_scale ^ 3 * W_osc ^ 2 *
            (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) *
            (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt (Real.sqrt (R₂ : ℝ))) *
            (6 * (Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) / Real.sqrt (D₁ : ℝ))) =
          (6600 * Real.sqrt C_sm2 * M_β ^ 2 * M_τ4 ^ 4 * X_scale ^ 3 * W_osc ^ 2 *
            (((R₂ - R₁ : ℕ) : ℝ) / Real.sqrt (D₁ : ℝ)) *
            (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt (Real.sqrt (R₂ : ℝ))) *
            (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) := by
          calc _ = 6600 * Real.sqrt C_sm2 * M_β ^ 2 * M_τ4 ^ 4 * X_scale ^ 3 * W_osc ^ 2 *
              ((Real.sqrt ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt ((R₂ - R₁ : ℕ) : ℝ)) /
                Real.sqrt (D₁ : ℝ)) *
              (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt (Real.sqrt (R₂ : ℝ)) *
              (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) := by ring
            _ = _ := by rw [hsq_R]
        rw [hre]
        have hbase2 : 0 ≤ 6600 * Real.sqrt C_sm2 * M_β ^ 2 * M_τ4 ^ 4 * X_scale ^ 3 * W_osc ^ 2 *
            (((R₂ - R₁ : ℕ) : ℝ) / Real.sqrt (D₁ : ℝ)) *
            (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt (Real.sqrt (R₂ : ℝ)) := by positivity
        have h1 := mul_le_mul_of_nonneg_left hlog12 hbase2
        linarith
      dsimp only [B_r1]
      exact add_le_add hZ_s hNZ_s
    have hcard_cop : (Ip_cop.card : ℝ) ≤ ((R₂ - R₁ : ℕ) : ℝ) := by
      have h1 : Ip_cop.card ≤ R₂ - R₁ :=
        ((Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)).trans
          (by simp [Nat.card_Ioc])
      exact_mod_cast h1
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hper_r1).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard_cop hBr1_nn
  change ‖blockTerm Ip‖ ≤ _
  rw [hsplit_Ip]
  refine (norm_add_le _ _).trans ((add_le_add hdiv_le hcop_le).trans ?_)
  dsimp only [B_r1, L_Q]
  set F_common : ℝ := M_β ^ 2 * M_τ4 ^ 4 * X_scale ^ 3 * W_osc ^ 2 *
    (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) ^ 2
  have hF_nn : 0 ≤ F_common := by dsimp only [F_common]; positivity
  have hdiv_up :
      C_divN * M_β ^ 2 * X_scale * (B : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) ≤
      C_divN * F_common * ((B : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ)) := by
    dsimp only [F_common]
    have hmult1 : 1 ≤ M_τ4 ^ 4 * X_scale ^ 2 * W_osc ^ 2 *
        (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) ^ 2 := by
      have h1 : 1 ≤ M_τ4 ^ 4 := one_le_pow₀ hMτ4
      have h2 : 1 ≤ X_scale ^ 2 := one_le_pow₀ hX
      have h3 : 1 ≤ W_osc ^ 2 := one_le_pow₀ hWosc
      have h4 : 1 ≤ (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) ^ 2 := by nlinarith
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4
    have hbase : 0 ≤ C_divN * M_β ^ 2 * X_scale * (B : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ) := by positivity
    have hm := mul_le_mul_of_nonneg_left hmult1 hbase
    linarith
  set T1 : ℝ := (B : ℝ) ^ 2 * ((R₂ - R₁ : ℕ) : ℝ)
  set T2 : ℝ := ((R₂ - R₁ : ℕ) : ℝ) ^ 2 * Real.sqrt (((Q₂ - Q₁ : ℕ) : ℝ) / (D₁ : ℝ))
  set T3 : ℝ := (((R₂ - R₁ : ℕ) : ℝ) ^ 2 / Real.sqrt (D₁ : ℝ)) *
    (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt (Real.sqrt (R₂ : ℝ))
  have hT1 : 0 ≤ T1 := by dsimp only [T1]; positivity
  have hT2 : 0 ≤ T2 := by dsimp only [T2]; positivity
  have hT3 : 0 ≤ T3 := by dsimp only [T3]; positivity
  have hcop_eq :
      ((R₂ - R₁ : ℕ) : ℝ) *
        ((10 * M_hat * M_β ^ 2 * M_τ4 ^ 4 * X_scale ^ 3 * W_osc ^ 2 *
          (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) ^ 2 *
          ((R₂ - R₁ : ℕ) : ℝ) * Real.sqrt (((Q₂ - Q₁ : ℕ) : ℝ) / (D₁ : ℝ))) +
        (6600 * Real.sqrt C_sm2 * M_β ^ 2 * M_τ4 ^ 4 * X_scale ^ 3 * W_osc ^ 2 *
          (1 + Real.log ((B ^ 4 * R₂ : ℕ) : ℝ)) ^ 2 *
          (((R₂ - R₁ : ℕ) : ℝ) / Real.sqrt (D₁ : ℝ)) *
          (B : ℝ) ^ 2 * Real.sqrt (B : ℝ) * Real.sqrt (Real.sqrt (R₂ : ℝ)))) =
      (10 * M_hat) * F_common * T2 + (6600 * Real.sqrt C_sm2) * F_common * T3 := by
    dsimp only [F_common, T2, T3]; ring
  rw [hcop_eq]
  have h01 : 0 ≤ (10 * M_hat + 6600 * Real.sqrt C_sm2) * F_common * T1 := by positivity
  have h02 : 0 ≤ (C_divN + 6600 * Real.sqrt C_sm2) * F_common * T2 := by positivity
  have h03 : 0 ≤ (C_divN + 10 * M_hat) * F_common * T3 := by positivity
  linarith

end WeakChen17693
