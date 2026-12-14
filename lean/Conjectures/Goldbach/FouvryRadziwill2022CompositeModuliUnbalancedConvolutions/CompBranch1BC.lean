import Mathlib
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions
import Conjectures.Goldbach.BettinChandee2018TrilinearKloostermanFractions.Common
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.DivisorMoments
import Conjectures.Goldbach.FouvryRadziwill2022PrimeModuliUnbalancedConvolutions.PhaseTransform
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.Defs
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.CompPhaseTransform
import Conjectures.Goldbach.FouvryRadziwill2022CompositeModuliUnbalancedConvolutions.CompBranch1BCHelpers

open Finset BigOperators

namespace FouvryRadziwillComp

private lemma comp_one_le_sq {D : ℝ} (hD1 : 1 ≤ D) : 1 ≤ D ^ (2 : ℕ) := by
  nlinarith only [hD1]

private lemma comp_sq_le_cube {D : ℝ} (hD1 : 1 ≤ D) : D ^ (2 : ℕ) ≤ D ^ (3 : ℕ) := by
  nlinarith only [hD1]

private lemma comp_N_le_x {M N x : ℝ} (hN2 : 2 ≤ N) (hNM : N ≤ M) (hx_lo : M * N / 2 ≤ x) :
    N ≤ x := by
  nlinarith only [hN2, hNM, hx_lo]

private lemma comp_delta_mul_lt_Q {Q D : ℝ} {a b : ℕ} (hD1 : 1 ≤ D) (hD3Q : D ^ (3 : ℕ) < Q)
    (ha : a ∈ Finset.Icc 1 ⌊D⌋₊) (hb : b ∈ Finset.Icc 1 ⌊D⌋₊) :
    ((a * b : ℕ) : ℝ) < Q := by
  have hD_pos : 0 < D := by linarith only [hD1]
  have ha_le : (a : ℝ) ≤ D :=
    (by exact_mod_cast (Finset.mem_Icc.mp ha).2 : (a : ℝ) ≤ (⌊D⌋₊ : ℝ)).trans (Nat.floor_le hD_pos.le)
  have hb_le : (b : ℝ) ≤ D :=
    (by exact_mod_cast (Finset.mem_Icc.mp hb).2 : (b : ℝ) ≤ (⌊D⌋₊ : ℝ)).trans (Nat.floor_le hD_pos.le)
  have h1 : ((a * b : ℕ) : ℝ) ≤ D ^ (2 : ℕ) := by
    rw [Nat.cast_mul, sq]; exact mul_le_mul ha_le hb_le (Nat.cast_nonneg _) hD_pos.le
  have h2 : D ^ (2 : ℕ) ≤ D ^ (3 : ℕ) := comp_sq_le_cube hD1
  linarith only [h1, h2, hD3Q]

private lemma comp_subbox_sum_eq_bc
    {Q : ℝ} {H : ℕ} {a sgn : ℤ} {c : ℕ → ℂ} {n₁ n₂ δ δ₁ δ₂ r₁ r₂ j_h j₁ j₂ H' K' L' : ℕ}
    (hQ1 : 1 ≤ Q) (hn1_pos : 1 ≤ n₁) (hn2_pos : 1 ≤ n₂)
    (hδ : 1 ≤ δ) (hδ1 : 1 ≤ δ₁) (hδ2 : 1 ≤ δ₂)
    (hS1_lt : ((δ * δ₁ : ℕ) : ℝ) < Q) (hS2_lt : ((δ * δ₂ : ℕ) : ℝ) < Q)
    (hv : compValidDelta n₁ n₂ δ δ₁ δ₂)
    (hj₁ : j₁ ∈ Finset.Icc (Nat.log 2 (compKMin Q (δ * δ₁))) (Nat.log 2 (compKMin Q (δ * δ₁)) + 3))
    (hj₂ : j₂ ∈ Finset.Icc (Nat.log 2 (compKMin Q (δ * δ₂))) (Nat.log 2 (compKMin Q (δ * δ₂)) + 3))
    (hH' : H' ∈ Finset.Icc (compHLo j_h) (compHHi H j_h))
    (hK' : K' ∈ Finset.Icc (compKLo Q (δ * δ₁) j₁) (compKHi Q (δ * δ₁) j₁))
    (hL' : L' ∈ Finset.Icc (compKLo Q (δ * δ₂) j₂) (compKHi Q (δ * δ₂) j₂)) :
    let γ := δ * δ₁ * δ₂
    let d := FouvryRadziwill.nGcd n₁ n₂
    let d₁ := FouvryRadziwill.nSmooth n₁ n₂
    let ν₁' := FouvryRadziwill.nPrime1 n₁ n₂
    let ν₂ := FouvryRadziwill.nRed2 n₁ n₂
    let s₁ := γ * d * d₁ * ν₂
    let s₂ := ν₁'
    let ϑ : ℤ := sgn * (a * (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)))
    ∑ u ∈ Finset.Icc (compHLo j_h) H',
      ∑ k₁ ∈ Finset.Icc (compKLo Q (δ * δ₁) j₁) K',
        ∑ k₂ ∈ Finset.Icc (compKLo Q (δ * δ₂) j₂) L',
          compCoreF Q a c n₁ n₂ δ δ₁ δ₂ r₁ r₂ (sgn * (u : ℤ)) k₁ k₂ =
    ∑ u ∈ BettinChandee.dyadic ((2 ^ j_h : ℕ) : ℝ),
      ∑ m ∈ BettinChandee.dyadic ((s₁ * 2 ^ j₁ : ℕ) : ℝ),
        ∑ n ∈ (BettinChandee.dyadic ((s₂ * 2 ^ j₂ : ℕ) : ℝ)).filter (fun n : ℕ => Nat.Coprime m n),
          compBcNu a sgn n₁ n₂ δ δ₁ δ₂ r₁ r₂ j_h H' u *
          compBcWt1 Q a c n₁ n₂ δ δ₁ δ₂ r₁ j₁ K' m *
          compBcWt2 Q a c n₁ n₂ δ δ₁ δ₂ r₂ j₂ L' n *
          BettinChandee.eC
            ((((ϑ * (u : ℤ) * (BettinChandee.invVal m n : ℤ) : ℤ) : ℝ)) / (n : ℝ)) := by
  dsimp only
  set γ := δ * δ₁ * δ₂
  set d := FouvryRadziwill.nGcd n₁ n₂
  set d₁ := FouvryRadziwill.nSmooth n₁ n₂
  set ν₁' := FouvryRadziwill.nPrime1 n₁ n₂
  set ν₂ := FouvryRadziwill.nRed2 n₁ n₂
  set s₁ := γ * d * d₁ * ν₂
  set s₂ := ν₁'
  set ϑ : ℤ := sgn * (a * (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)))
  have hγ_pos : 1 ≤ γ := Nat.mul_pos (Nat.mul_pos hδ hδ1) hδ2
  have hs1_pos : 1 ≤ s₁ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hγ_pos (FouvryRadziwill.nGcd_pos hn1_pos))
      (FouvryRadziwill.nSmooth_pos hn1_pos)) (FouvryRadziwill.nRed2_pos hn2_pos)
  have hs2_pos : 1 ≤ s₂ := FouvryRadziwill.nPrime1_pos hn1_pos
  have hS1_pos : 1 ≤ δ * δ₁ := Nat.mul_pos hδ hδ1
  have hS2_pos : 1 ≤ δ * δ₂ := Nat.mul_pos hδ hδ2
  obtain ⟨_, _, _, hkLo1_pos, _, hK_sub⟩ := compKBlock_props hQ1 hS1_pos hS1_lt hj₁
  obtain ⟨_, _, _, hkLo2_pos, _, hL_sub⟩ := compKBlock_props hQ1 hS2_pos hS2_lt hj₂
  symm
  rw [comp_sum_dyadic_pow2_eq (comp_hIcc_subset_dyadic hH')]
  · refine Finset.sum_congr rfl fun u hu => ?_
    rw [comp_sum_dyadic_mul_eq hs1_pos (hK_sub s₁ hs1_pos K' hK')]
    · refine Finset.sum_congr rfl fun k₁ hk₁ => ?_
      rw [Finset.sum_filter, comp_sum_dyadic_mul_eq hs2_pos (hL_sub s₂ hs2_pos L' hL')]
      · refine Finset.sum_congr rfl fun k₂ hk₂ => ?_
        have hk1_pos : 1 ≤ k₁ := hkLo1_pos.trans (Finset.mem_Icc.mp hk₁).1
        have hk2_pos : 1 ≤ k₂ := hkLo2_pos.trans (Finset.mem_Icc.mp hk₂).1
        have hdiv1 : s₁ * k₁ / s₁ = k₁ := Nat.mul_div_cancel_left k₁ (by omega)
        have hdiv2 : s₂ * k₂ / s₂ = k₂ := Nat.mul_div_cancel_left k₂ (by omega)
        dsimp only [compBcNu, compBcWt1, compBcWt2, compCoreF]
        rw [ite_eq_left_iff.mpr fun h => absurd hu h, hdiv1, hdiv2]
        by_cases hcond :
            δ * δ₁ * k₁ ∈ compSet Q a ∧ δ * δ₂ * k₂ ∈ compSet Q a ∧
            k₁ % (γ * d * d₁) = r₁ ∧ k₂ % (γ * d * d₁) = r₂ ∧
            Nat.Coprime k₁ δ ∧ Nat.Coprime k₂ δ ∧ Nat.Coprime n₁ k₁ ∧ Nat.Coprime n₂ k₂
        · obtain ⟨hc1, hc2, hr1, hr2, hck1d, hck2d, hcn1k1, hcn2k2⟩ := hcond
          have hcop_iff := comp_coprime_bc_iff hn1_pos hn2_pos hδ hδ1 hδ2 hk1_pos hk2_pos
            hv hck1d hck2d hcn1k1 hcn2k2
          have hcond1 : s₁ ∣ s₁ * k₁ ∧ k₁ ∈ Finset.Icc (compKLo Q (δ * δ₁) j₁) K' ∧
              δ * δ₁ * k₁ ∈ compSet Q a ∧ k₁ % (γ * d * d₁) = r₁ ∧
              Nat.Coprime k₁ δ ∧ Nat.Coprime n₁ k₁ :=
            ⟨dvd_mul_right _ _, hk₁, hc1, hr1, hck1d, hcn1k1⟩
          have hcond2 : s₂ ∣ s₂ * k₂ ∧ k₂ ∈ Finset.Icc (compKLo Q (δ * δ₂) j₂) L' ∧
              δ * δ₂ * k₂ ∈ compSet Q a ∧ k₂ % (γ * d * d₁) = r₂ ∧
              Nat.Coprime k₂ δ ∧ Nat.Coprime n₂ k₂ :=
            ⟨dvd_mul_right _ _, hk₂, hc2, hr2, hck2d, hcn2k2⟩
          rw [ite_eq_left_iff.mpr fun h => absurd hcond1 h,
            ite_eq_left_iff.mpr fun h => absurd hcond2 h]
          by_cases hck12 : Nat.Coprime k₁ k₂
          · rw [ite_eq_left_iff.mpr fun h => absurd (hcop_iff.mpr hck12) h,
              ite_eq_left_iff.mpr fun h =>
                absurd ⟨hc1, hc2, hr1, hr2, hck1d, hck2d, hck12, hcn1k1, hcn2k2⟩ h]
            have hZ : ϑ * (u : ℤ) = a * (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)) * (sgn * (u : ℤ)) := by
              dsimp [ϑ]; ring
            have harg_eq :
                (((ϑ * (u : ℤ) * (BettinChandee.invVal (s₁ * k₁) (s₂ * k₂) : ℤ) : ℤ) : ℝ) /
                  ((s₂ * k₂ : ℕ) : ℝ)) =
                (((a * (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)) * (sgn * (u : ℤ)) *
                  (BettinChandee.invVal (γ * d * d₁ * ν₂ * k₁) (ν₁' * k₂) : ℤ) : ℤ) : ℝ) /
                  ((ν₁' * k₂ : ℕ) : ℝ)) := by congr 1; rw [hZ]
            rw [harg_eq, show (((γ * k₁ * k₂ : ℕ) : ℝ) : ℂ) =
                ((γ * k₁ : ℕ) : ℂ) * ((k₂ : ℕ) : ℂ) by push_cast; ring]
            ring
          · rw [ite_eq_right_iff.mpr fun h => absurd (hcop_iff.mp h) hck12,
              ite_eq_right_iff.mpr fun h => absurd h.2.2.2.2.2.2.1 hck12]
        · have hfalse : ¬ (δ * δ₁ * k₁ ∈ compSet Q a ∧ δ * δ₂ * k₂ ∈ compSet Q a ∧
              k₁ % (γ * d * d₁) = r₁ ∧ k₂ % (γ * d * d₁) = r₂ ∧
              Nat.Coprime k₁ δ ∧ Nat.Coprime k₂ δ ∧ Nat.Coprime k₁ k₂ ∧
              Nat.Coprime n₁ k₁ ∧ Nat.Coprime n₂ k₂) := by
            rintro ⟨a1, a2, a3, a4, a5, a6, _, a8, a9⟩; exact hcond ⟨a1, a2, a3, a4, a5, a6, a8, a9⟩
          rw [ite_eq_right_iff.mpr fun h => absurd h hfalse]
          by_cases h1 : s₁ ∣ s₁ * k₁ ∧ k₁ ∈ Finset.Icc (compKLo Q (δ * δ₁) j₁) K' ∧
              δ * δ₁ * k₁ ∈ compSet Q a ∧ k₁ % (γ * d * d₁) = r₁ ∧
              Nat.Coprime k₁ δ ∧ Nat.Coprime n₁ k₁
          · have h2 : ¬ (s₂ ∣ s₂ * k₂ ∧ k₂ ∈ Finset.Icc (compKLo Q (δ * δ₂) j₂) L' ∧
                δ * δ₂ * k₂ ∈ compSet Q a ∧ k₂ % (γ * d * d₁) = r₂ ∧
                Nat.Coprime k₂ δ ∧ Nat.Coprime n₂ k₂) := fun h2 =>
              hcond ⟨h1.2.2.1, h2.2.2.1, h1.2.2.2.1, h2.2.2.2.1,
                h1.2.2.2.2.1, h2.2.2.2.2.1, h1.2.2.2.2.2, h2.2.2.2.2.2⟩
            rw [ite_eq_right_iff.mpr fun h => absurd h h2]; simp
          · rw [ite_eq_right_iff.mpr fun h => absurd h h1]; simp
      · intro n hn
        have h0 : compBcWt2 Q a c n₁ n₂ δ δ₁ δ₂ r₂ j₂ L' n = 0 := by
          dsimp only [compBcWt2]; exact ite_eq_right_iff.mpr fun h => absurd ⟨h.1, h.2.1⟩ hn
        simp [h0]
    · intro m hm
      have h0 : compBcWt1 Q a c n₁ n₂ δ δ₁ δ₂ r₁ j₁ K' m = 0 := by
        dsimp only [compBcWt1]; exact ite_eq_right_iff.mpr fun h => absurd ⟨h.1, h.2.1⟩ hm
      refine Finset.sum_eq_zero fun n _ => by simp [h0]
  · intro u hu
    have h0 : compBcNu a sgn n₁ n₂ δ δ₁ δ₂ r₁ r₂ j_h H' u = 0 := by
      dsimp only [compBcNu]; exact ite_eq_right_iff.mpr fun h => absurd h hu
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun n _ => by simp [h0]

private lemma comp_bcWt1_l2_le
    {Q : ℝ} {a : ℤ} {c : ℕ → ℂ} {n₁ n₂ δ δ₁ δ₂ r₁ j₁ K' : ℕ}
    (hQ1 : 1 ≤ Q) (hn1_pos : 1 ≤ n₁) (hn2_pos : 1 ≤ n₂)
    (hδ : 1 ≤ δ) (hδ1 : 1 ≤ δ₁) (hδ2 : 1 ≤ δ₂)
    (hS1_lt : ((δ * δ₁ : ℕ) : ℝ) < Q) (hc : ∀ q : ℕ, ‖c q‖ ≤ 1)
    (hj₁ : j₁ ∈ Finset.Icc (Nat.log 2 (compKMin Q (δ * δ₁))) (Nat.log 2 (compKMin Q (δ * δ₁)) + 3))
    (hK' : K' ∈ Finset.Icc (compKLo Q (δ * δ₁) j₁) (compKHi Q (δ * δ₁) j₁)) :
    let γ := δ * δ₁ * δ₂
    let s₁ := γ * FouvryRadziwill.nGcd n₁ n₂ * FouvryRadziwill.nSmooth n₁ n₂ *
      FouvryRadziwill.nRed2 n₁ n₂
    Real.sqrt (∑ m ∈ BettinChandee.dyadic ((s₁ * 2 ^ j₁ : ℕ) : ℝ),
        ‖compBcWt1 Q a c n₁ n₂ δ δ₁ δ₂ r₁ j₁ K' m‖ ^ 2) ≤
      Real.sqrt (8 * ((δ * δ₁ : ℕ) : ℝ) / (((γ : ℝ) ^ 2) * Q)) := by
  dsimp only
  set γ := δ * δ₁ * δ₂
  set S₁ := δ * δ₁
  set s₁ := γ * FouvryRadziwill.nGcd n₁ n₂ * FouvryRadziwill.nSmooth n₁ n₂ *
    FouvryRadziwill.nRed2 n₁ n₂
  have hQ_pos : 0 < Q := by linarith
  have hγ_pos : 1 ≤ γ := Nat.mul_pos (Nat.mul_pos hδ hδ1) hδ2
  have hγ_posR : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast hγ_pos
  have hS1_pos : 1 ≤ S₁ := Nat.mul_pos hδ hδ1
  have hS1_posR : (0 : ℝ) < (S₁ : ℝ) := by exact_mod_cast hS1_pos
  have hs1_pos : 1 ≤ s₁ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hγ_pos (FouvryRadziwill.nGcd_pos hn1_pos))
      (FouvryRadziwill.nSmooth_pos hn1_pos)) (FouvryRadziwill.nRed2_pos hn2_pos)
  obtain ⟨_, _, _, hkLo1_pos, _, hK_sub⟩ := compKBlock_props hQ1 hS1_pos hS1_lt hj₁
  obtain ⟨_, _, _, hKMin_ge, hKMax_le⟩ := compKMin_compKMax_bounds hQ1 hS1_pos hS1_lt
  refine Real.sqrt_le_sqrt ?_
  rw [comp_sum_dyadic_mul_eq hs1_pos (hK_sub s₁ hs1_pos K' hK')]
  · have hsubK : Finset.Icc (compKLo Q S₁ j₁) K' ⊆ Finset.Icc 1 (compKMax Q S₁) := by
      intro k hk; have hkI := Finset.mem_Icc.mp hk
      have hK'le : K' ≤ compKMax Q S₁ := (Finset.mem_Icc.mp hK').2.trans (min_le_left _ _)
      exact Finset.mem_Icc.mpr ⟨hkLo1_pos.trans hkI.1, hkI.2.trans hK'le⟩
    have hterm : ∀ k ∈ Finset.Icc (compKLo Q S₁ j₁) K',
        ‖compBcWt1 Q a c n₁ n₂ δ δ₁ δ₂ r₁ j₁ K' (s₁ * k)‖ ^ 2 ≤
          4 * (S₁ : ℝ) ^ 2 / (((γ : ℝ) ^ 2) * Q ^ 2) := by
      intro k hk; dsimp only [compBcWt1]; rw [Nat.mul_div_cancel_left k (by omega)]
      split_ifs with hcond
      · have hk_ge : Q / (2 * (S₁ : ℝ)) ≤ (k : ℝ) := by
          have h1 : compKMin Q S₁ ≤ k := (le_max_left _ _).trans (Finset.mem_Icc.mp hk).1
          exact hKMin_ge.trans (by exact_mod_cast h1)
        have hden_ge : (γ : ℝ) * Q / (2 * (S₁ : ℝ)) ≤ ((γ * k : ℕ) : ℝ) := by
          have h := mul_le_mul_of_nonneg_left hk_ge hγ_posR.le
          have hcast : ((γ * k : ℕ) : ℝ) = (γ : ℝ) * (k : ℝ) := Nat.cast_mul γ k
          rw [hcast]
          linarith only [h, show (γ : ℝ) * (Q / (2 * (S₁ : ℝ))) = (γ : ℝ) * Q / (2 * (S₁ : ℝ)) by ring]
        have hnorm : ‖c (S₁ * k) / ((γ * k : ℕ) : ℂ)‖ ≤ 2 * (S₁ : ℝ) / ((γ : ℝ) * Q) := by
          rw [norm_div, Complex.norm_natCast]
          calc ‖c (S₁ * k)‖ / ((γ * k : ℕ) : ℝ) ≤ 1 / ((γ * k : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right (hc _) (by positivity)
            _ ≤ 1 / ((γ : ℝ) * Q / (2 * (S₁ : ℝ))) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge
            _ = 2 * (S₁ : ℝ) / ((γ : ℝ) * Q) := by field_simp [hγ_posR.ne', hQ_pos.ne', hS1_posR.ne']
        calc ‖c (S₁ * k) / ((γ * k : ℕ) : ℂ)‖ ^ 2 ≤ (2 * (S₁ : ℝ) / ((γ : ℝ) * Q)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm 2
          _ = 4 * (S₁ : ℝ) ^ 2 / (((γ : ℝ) ^ 2) * Q ^ 2) := by ring
      · rw [norm_zero, zero_pow (by norm_num)]; positivity
    calc ∑ k ∈ Finset.Icc (compKLo Q S₁ j₁) K',
          ‖compBcWt1 Q a c n₁ n₂ δ δ₁ δ₂ r₁ j₁ K' (s₁ * k)‖ ^ 2
        ≤ ∑ _k ∈ Finset.Icc (compKLo Q S₁ j₁) K', (4 * (S₁ : ℝ) ^ 2 / (((γ : ℝ) ^ 2) * Q ^ 2)) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc (compKLo Q S₁ j₁) K').card : ℝ) *
            (4 * (S₁ : ℝ) ^ 2 / (((γ : ℝ) ^ 2) * Q ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Finset.Icc 1 (compKMax Q S₁)).card : ℝ) *
            (4 * (S₁ : ℝ) ^ 2 / (((γ : ℝ) ^ 2) * Q ^ 2)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsubK) (by positivity)
      _ = (compKMax Q S₁ : ℝ) * (4 * (S₁ : ℝ) ^ 2 / (((γ : ℝ) ^ 2) * Q ^ 2)) := by simp
      _ ≤ (2 * Q / (S₁ : ℝ)) * (4 * (S₁ : ℝ) ^ 2 / (((γ : ℝ) ^ 2) * Q ^ 2)) :=
          mul_le_mul_of_nonneg_right hKMax_le (by positivity)
      _ = 8 * (S₁ : ℝ) / (((γ : ℝ) ^ 2) * Q) := by
          field_simp [hS1_posR.ne', hγ_posR.ne', hQ_pos.ne']; ring
  · intro m hm; dsimp only [compBcWt1]
    rw [ite_eq_right_iff.mpr fun h => absurd ⟨h.1, h.2.1⟩ hm, norm_zero, zero_pow (by norm_num)]

private lemma comp_bcWt2_l2_le
    {Q : ℝ} {a : ℤ} {c : ℕ → ℂ} {n₁ n₂ δ δ₁ δ₂ r₂ j₂ L' : ℕ}
    (hQ1 : 1 ≤ Q) (hn1_pos : 1 ≤ n₁) (hδ : 1 ≤ δ) (hδ2 : 1 ≤ δ₂)
    (hS2_lt : ((δ * δ₂ : ℕ) : ℝ) < Q) (hc : ∀ q : ℕ, ‖c q‖ ≤ 1)
    (hj₂ : j₂ ∈ Finset.Icc (Nat.log 2 (compKMin Q (δ * δ₂))) (Nat.log 2 (compKMin Q (δ * δ₂)) + 3))
    (hL' : L' ∈ Finset.Icc (compKLo Q (δ * δ₂) j₂) (compKHi Q (δ * δ₂) j₂)) :
    let s₂ := FouvryRadziwill.nPrime1 n₁ n₂
    Real.sqrt (∑ n ∈ BettinChandee.dyadic ((s₂ * 2 ^ j₂ : ℕ) : ℝ),
        ‖compBcWt2 Q a c n₁ n₂ δ δ₁ δ₂ r₂ j₂ L' n‖ ^ 2) ≤
      Real.sqrt (8 * ((δ * δ₂ : ℕ) : ℝ) / Q) := by
  dsimp only
  set S₂ := δ * δ₂
  set s₂ := FouvryRadziwill.nPrime1 n₁ n₂
  have hQ_pos : 0 < Q := by linarith
  have hS2_pos : 1 ≤ S₂ := Nat.mul_pos hδ hδ2
  have hS2_posR : (0 : ℝ) < (S₂ : ℝ) := by exact_mod_cast hS2_pos
  have hs2_pos : 1 ≤ s₂ := FouvryRadziwill.nPrime1_pos hn1_pos
  obtain ⟨_, _, _, hkLo2_pos, _, hL_sub⟩ := compKBlock_props hQ1 hS2_pos hS2_lt hj₂
  obtain ⟨_, _, _, hKMin_ge, hKMax_le⟩ := compKMin_compKMax_bounds hQ1 hS2_pos hS2_lt
  refine Real.sqrt_le_sqrt ?_
  rw [comp_sum_dyadic_mul_eq hs2_pos (hL_sub s₂ hs2_pos L' hL')]
  · have hsubL : Finset.Icc (compKLo Q S₂ j₂) L' ⊆ Finset.Icc 1 (compKMax Q S₂) := by
      intro k hk; have hkI := Finset.mem_Icc.mp hk
      have hL'le : L' ≤ compKMax Q S₂ := (Finset.mem_Icc.mp hL').2.trans (min_le_left _ _)
      exact Finset.mem_Icc.mpr ⟨hkLo2_pos.trans hkI.1, hkI.2.trans hL'le⟩
    have hterm : ∀ k ∈ Finset.Icc (compKLo Q S₂ j₂) L',
        ‖compBcWt2 Q a c n₁ n₂ δ δ₁ δ₂ r₂ j₂ L' (s₂ * k)‖ ^ 2 ≤ 4 * (S₂ : ℝ) ^ 2 / Q ^ 2 := by
      intro k hk; dsimp only [compBcWt2]; rw [Nat.mul_div_cancel_left k (by omega)]
      split_ifs with hcond
      · have hk_ge : Q / (2 * (S₂ : ℝ)) ≤ (k : ℝ) := by
          have h1 : compKMin Q S₂ ≤ k := (le_max_left _ _).trans (Finset.mem_Icc.mp hk).1
          exact hKMin_ge.trans (by exact_mod_cast h1)
        have hnorm : ‖starRingEnd ℂ (c (S₂ * k)) / ((k : ℕ) : ℂ)‖ ≤ 2 * (S₂ : ℝ) / Q := by
          rw [norm_div, Complex.norm_conj, Complex.norm_natCast]
          calc ‖c (S₂ * k)‖ / (k : ℝ) ≤ 1 / (k : ℝ) :=
                div_le_div_of_nonneg_right (hc _) (by positivity)
            _ ≤ 1 / (Q / (2 * (S₂ : ℝ))) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) hk_ge
            _ = 2 * (S₂ : ℝ) / Q := by field_simp [hQ_pos.ne', hS2_posR.ne']
        calc ‖starRingEnd ℂ (c (S₂ * k)) / ((k : ℕ) : ℂ)‖ ^ 2 ≤ (2 * (S₂ : ℝ) / Q) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm 2
          _ = 4 * (S₂ : ℝ) ^ 2 / Q ^ 2 := by ring
      · rw [norm_zero, zero_pow (by norm_num)]; positivity
    calc ∑ k ∈ Finset.Icc (compKLo Q S₂ j₂) L',
          ‖compBcWt2 Q a c n₁ n₂ δ δ₁ δ₂ r₂ j₂ L' (s₂ * k)‖ ^ 2
        ≤ ∑ _k ∈ Finset.Icc (compKLo Q S₂ j₂) L', (4 * (S₂ : ℝ) ^ 2 / Q ^ 2) :=
          Finset.sum_le_sum hterm
      _ = ((Finset.Icc (compKLo Q S₂ j₂) L').card : ℝ) * (4 * (S₂ : ℝ) ^ 2 / Q ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Finset.Icc 1 (compKMax Q S₂)).card : ℝ) * (4 * (S₂ : ℝ) ^ 2 / Q ^ 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsubL) (by positivity)
      _ = (compKMax Q S₂ : ℝ) * (4 * (S₂ : ℝ) ^ 2 / Q ^ 2) := by simp
      _ ≤ (2 * Q / (S₂ : ℝ)) * (4 * (S₂ : ℝ) ^ 2 / Q ^ 2) :=
          mul_le_mul_of_nonneg_right hKMax_le (by positivity)
      _ = 8 * (S₂ : ℝ) / Q := by field_simp [hS2_posR.ne', hQ_pos.ne']; ring
  · intro n hn; dsimp only [compBcWt2]
    rw [ite_eq_right_iff.mpr fun h => absurd ⟨h.1, h.2.1⟩ hn, norm_zero, zero_pow (by norm_num)]

private lemma comp_subbox_l2_prod_bound
    {Q : ℝ} {H : ℕ} {a sgn : ℤ} {c : ℕ → ℂ} {n₁ n₂ δ δ₁ δ₂ r₁ r₂ j_h j₁ j₂ H' K' L' : ℕ}
    (hQ1 : 1 ≤ Q) (hn1_pos : 1 ≤ n₁) (hn2_pos : 1 ≤ n₂)
    (hδ : 1 ≤ δ) (hδ1 : 1 ≤ δ₁) (hδ2 : 1 ≤ δ₂)
    (hS1_lt : ((δ * δ₁ : ℕ) : ℝ) < Q) (hS2_lt : ((δ * δ₂ : ℕ) : ℝ) < Q)
    (hc : ∀ q : ℕ, ‖c q‖ ≤ 1)
    (hj₁ : j₁ ∈ Finset.Icc (Nat.log 2 (compKMin Q (δ * δ₁))) (Nat.log 2 (compKMin Q (δ * δ₁)) + 3))
    (hj₂ : j₂ ∈ Finset.Icc (Nat.log 2 (compKMin Q (δ * δ₂))) (Nat.log 2 (compKMin Q (δ * δ₂)) + 3))
    (hH' : H' ∈ Finset.Icc (compHLo j_h) (compHHi H j_h))
    (hK' : K' ∈ Finset.Icc (compKLo Q (δ * δ₁) j₁) (compKHi Q (δ * δ₁) j₁))
    (hL' : L' ∈ Finset.Icc (compKLo Q (δ * δ₂) j₂) (compKHi Q (δ * δ₂) j₂)) :
    let s₁ := (δ * δ₁ * δ₂) * FouvryRadziwill.nGcd n₁ n₂ * FouvryRadziwill.nSmooth n₁ n₂ *
      FouvryRadziwill.nRed2 n₁ n₂
    let s₂ := FouvryRadziwill.nPrime1 n₁ n₂
    Real.sqrt (∑ u ∈ BettinChandee.dyadic ((2 ^ j_h : ℕ) : ℝ),
        ‖compBcNu a sgn n₁ n₂ δ δ₁ δ₂ r₁ r₂ j_h H' u‖ ^ 2) *
    Real.sqrt (∑ m ∈ BettinChandee.dyadic ((s₁ * 2 ^ j₁ : ℕ) : ℝ),
        ‖compBcWt1 Q a c n₁ n₂ δ δ₁ δ₂ r₁ j₁ K' m‖ ^ 2) *
    Real.sqrt (∑ n ∈ BettinChandee.dyadic ((s₂ * 2 ^ j₂ : ℕ) : ℝ),
        ‖compBcWt2 Q a c n₁ n₂ δ δ₁ δ₂ r₂ j₂ L' n‖ ^ 2) ≤
      (8 / Q) * Real.sqrt (H : ℝ) := by
  dsimp only
  set γ := δ * δ₁ * δ₂
  set s₁ := γ * FouvryRadziwill.nGcd n₁ n₂ * FouvryRadziwill.nSmooth n₁ n₂ *
    FouvryRadziwill.nRed2 n₁ n₂
  set s₂ := FouvryRadziwill.nPrime1 n₁ n₂
  have hQ_pos : 0 < Q := by linarith
  have hδ_posR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ
  have hδ1_posR : (0 : ℝ) < (δ₁ : ℝ) := by exact_mod_cast hδ1
  have hδ2_posR : (0 : ℝ) < (δ₂ : ℝ) := by exact_mod_cast hδ2
  have hl2_ν :
      Real.sqrt (∑ u ∈ BettinChandee.dyadic ((2 ^ j_h : ℕ) : ℝ),
          ‖compBcNu a sgn n₁ n₂ δ δ₁ δ₂ r₁ r₂ j_h H' u‖ ^ 2) ≤ Real.sqrt (H : ℝ) := by
    refine Real.sqrt_le_sqrt ?_
    rw [comp_sum_dyadic_pow2_eq (comp_hIcc_subset_dyadic hH')]
    · have hle : ∑ u ∈ Finset.Icc (compHLo j_h) H',
          ‖compBcNu a sgn n₁ n₂ δ δ₁ δ₂ r₁ r₂ j_h H' u‖ ^ 2 ≤
          ∑ _u ∈ Finset.Icc (compHLo j_h) H', (1 : ℝ) :=
        Finset.sum_le_sum fun u hu => by
          dsimp only [compBcNu]
          rw [ite_eq_left_iff.mpr fun h => absurd hu h, norm_mul,
            BettinChandee.norm_eC, BettinChandee.norm_eC]
          norm_num
      have hsubH : Finset.Icc (compHLo j_h) H' ⊆ Finset.Icc 1 H := fun u hu => by
        have huI := Finset.mem_Icc.mp hu
        exact Finset.mem_Icc.mpr ⟨(compHLo_pos j_h).trans huI.1,
          huI.2.trans ((Finset.mem_Icc.mp hH').2.trans (min_le_left _ _))⟩
      calc ∑ u ∈ Finset.Icc (compHLo j_h) H',
            ‖compBcNu a sgn n₁ n₂ δ δ₁ δ₂ r₁ r₂ j_h H' u‖ ^ 2
          ≤ ((Finset.Icc (compHLo j_h) H').card : ℝ) := by simpa using hle
        _ ≤ ((Finset.Icc 1 H).card : ℝ) := by exact_mod_cast Finset.card_le_card hsubH
        _ = (H : ℝ) := by simp
    · intro u hu; dsimp only [compBcNu]
      rw [ite_eq_right_iff.mpr fun h => absurd h hu, norm_zero, zero_pow (by norm_num)]
  have hl2_α := comp_bcWt1_l2_le (a := a) (r₁ := r₁) hQ1 hn1_pos hn2_pos hδ hδ1 hδ2 hS1_lt hc hj₁ hK'
  have hl2_β := comp_bcWt2_l2_le (a := a) (n₂ := n₂) (δ₁ := δ₁) (r₂ := r₂) hQ1 hn1_pos hδ hδ2 hS2_lt hc hj₂ hL'
  have hαβ_sq :
      Real.sqrt (8 * ((δ * δ₁ : ℕ) : ℝ) / (((γ : ℝ) ^ 2) * Q)) *
        Real.sqrt (8 * ((δ * δ₂ : ℕ) : ℝ) / Q) ≤ 8 / Q := by
    rw [← Real.sqrt_mul (by positivity)]
    have hle : (8 * ((δ * δ₁ : ℕ) : ℝ) / (((γ : ℝ) ^ 2) * Q)) *
        (8 * ((δ * δ₂ : ℕ) : ℝ) / Q) ≤ (8 / Q) ^ 2 := by
      have hprod_eq :
          (8 * ((δ * δ₁ : ℕ) : ℝ) / (((γ : ℝ) ^ 2) * Q)) * (8 * ((δ * δ₂ : ℕ) : ℝ) / Q) =
          (8 / Q) ^ 2 / ((δ₁ : ℝ) * (δ₂ : ℝ)) := by
        have hγR : (γ : ℝ) = (δ : ℝ) * (δ₁ : ℝ) * (δ₂ : ℝ) := by dsimp [γ]; push_cast; ring
        rw [hγR]; push_cast; field_simp [hδ_posR.ne', hδ1_posR.ne', hδ2_posR.ne', hQ_pos.ne']
      rw [hprod_eq]
      exact div_le_self (by positivity) (by
        have h1 : (1 : ℝ) ≤ (δ₁ : ℝ) := by exact_mod_cast hδ1
        have h2 : (1 : ℝ) ≤ (δ₂ : ℝ) := by exact_mod_cast hδ2
        nlinarith only [h1, h2])
    exact (Real.sqrt_le_sqrt hle).trans (le_of_eq (Real.sqrt_sq (by positivity)))
  have h1 := mul_le_mul (mul_le_mul hl2_ν hl2_α (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    hl2_β (Real.sqrt_nonneg _) (by positivity)
  have h2 :
      Real.sqrt (H : ℝ) * Real.sqrt (8 * ((δ * δ₁ : ℕ) : ℝ) / (((γ : ℝ) ^ 2) * Q)) *
        Real.sqrt (8 * ((δ * δ₂ : ℕ) : ℝ) / Q) ≤ (8 / Q) * Real.sqrt (H : ℝ) := by
    rw [mul_assoc]
    calc Real.sqrt (H : ℝ) *
          (Real.sqrt (8 * ((δ * δ₁ : ℕ) : ℝ) / (((γ : ℝ) ^ 2) * Q)) *
            Real.sqrt (8 * ((δ * δ₂ : ℕ) : ℝ) / Q))
        ≤ Real.sqrt (H : ℝ) * (8 / Q) := mul_le_mul_of_nonneg_left hαβ_sq (Real.sqrt_nonneg _)
      _ = (8 / Q) * Real.sqrt (H : ℝ) := by ring
  exact h1.trans h2

private lemma comp_rpow_le_self_of_ge_one {u p : ℝ} (hu : 1 ≤ u) (hp : p ≤ 1) : u ^ p ≤ u :=
  (Real.rpow_le_rpow_of_exponent_le hu hp).trans (le_of_eq (Real.rpow_one u))

private lemma comp_bracket_bound_aux {A_bc M_bc N_bc N Q D : ℝ} {H : ℕ}
    (hA_nn : 0 ≤ A_bc) (hM_nn : 0 ≤ M_bc) (hN_nn : 0 ≤ N_bc)
    (hN_pos : 0 < N) (hQ_pos : 0 < Q) (hD1 : 1 ≤ D)
    (hA_le : A_bc ≤ 2 * (H : ℝ))
    (hMN_sum_le : M_bc + N_bc ≤ 64 * D ^ (2 : ℕ) * N * Q)
    (hAMN_le : A_bc * M_bc * N_bc ≤ 2048 * (H : ℝ) * N ^ 2 * Q ^ 2) :
    ((A_bc * M_bc * N_bc) ^ ((7 : ℝ) / 20)) * ((M_bc + N_bc) ^ ((1 : ℝ) / 4)) +
    ((A_bc * M_bc * N_bc) ^ ((3 : ℝ) / 8)) * ((A_bc * N_bc + A_bc * M_bc) ^ ((1 : ℝ) / 8)) ≤
      262144 * D ^ (2 : ℕ) * compBCBracket H N Q := by
  unfold compBCBracket
  have hD_pos : 0 < D := by linarith only [hD1]
  have hD2_ge1 : (1 : ℝ) ≤ D ^ (2 : ℕ) := comp_one_le_sq hD1
  have hterm1 :
      ((A_bc * M_bc * N_bc) ^ ((7 : ℝ) / 20)) * ((M_bc + N_bc) ^ ((1 : ℝ) / 4)) ≤
        262144 * D ^ (2 : ℕ) *
          ((((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((7 : ℝ) / 20)) * ((N * Q) ^ ((1 : ℝ) / 4))) := by
    have ha : (A_bc * M_bc * N_bc) ^ ((7 : ℝ) / 20) ≤
        2048 * ((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((7 : ℝ) / 20) := by
      calc _ ≤ (2048 * ((H : ℝ) * N ^ 2 * Q ^ 2)) ^ ((7 : ℝ) / 20) :=
            Real.rpow_le_rpow (by positivity) (by linarith only [hAMN_le]) (by norm_num)
        _ = (2048 : ℝ) ^ ((7 : ℝ) / 20) * ((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((7 : ℝ) / 20) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2048 * ((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((7 : ℝ) / 20) :=
            mul_le_mul_of_nonneg_right
              (comp_rpow_le_self_of_ge_one (by norm_num) (by norm_num)) (by positivity)
    have hb : (M_bc + N_bc) ^ ((1 : ℝ) / 4) ≤ 128 * D ^ (2 : ℕ) * (N * Q) ^ ((1 : ℝ) / 4) := by
      calc _ ≤ ((64 * D ^ (2 : ℕ)) * (N * Q)) ^ ((1 : ℝ) / 4) :=
            Real.rpow_le_rpow (by positivity) (by linarith only [hMN_sum_le]) (by norm_num)
        _ = ((64 : ℝ) ^ ((1 : ℝ) / 4) * (D ^ (2 : ℕ)) ^ ((1 : ℝ) / 4)) *
              (N * Q) ^ ((1 : ℝ) / 4) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by norm_num) (by positivity)]
        _ ≤ (128 * D ^ (2 : ℕ)) * (N * Q) ^ ((1 : ℝ) / 4) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul
                ((comp_rpow_le_self_of_ge_one (by norm_num) (by norm_num)).trans (by norm_num))
                (comp_rpow_le_self_of_ge_one hD2_ge1 (by norm_num)) (by positivity) (by norm_num))
              (by positivity)
    have hm := mul_le_mul ha hb (by positivity) (by positivity)
    linarith only [hm, show (2048 * ((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((7 : ℝ) / 20)) *
        (128 * D ^ (2 : ℕ) * (N * Q) ^ ((1 : ℝ) / 4)) =
      262144 * D ^ (2 : ℕ) *
        ((((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((7 : ℝ) / 20)) * ((N * Q) ^ ((1 : ℝ) / 4))) by ring]
  have hterm2 :
      ((A_bc * M_bc * N_bc) ^ ((3 : ℝ) / 8)) * ((A_bc * N_bc + A_bc * M_bc) ^ ((1 : ℝ) / 8)) ≤
        262144 * D ^ (2 : ℕ) *
          ((((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((3 : ℝ) / 8)) * (((H : ℝ) * N * Q) ^ ((1 : ℝ) / 8))) := by
    have ha : (A_bc * M_bc * N_bc) ^ ((3 : ℝ) / 8) ≤
        2048 * ((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((3 : ℝ) / 8) := by
      calc _ ≤ (2048 * ((H : ℝ) * N ^ 2 * Q ^ 2)) ^ ((3 : ℝ) / 8) :=
            Real.rpow_le_rpow (by positivity) (by linarith only [hAMN_le]) (by norm_num)
        _ = (2048 : ℝ) ^ ((3 : ℝ) / 8) * ((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((3 : ℝ) / 8) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2048 * ((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((3 : ℝ) / 8) :=
            mul_le_mul_of_nonneg_right
              (comp_rpow_le_self_of_ge_one (by norm_num) (by norm_num)) (by positivity)
    have hANAM : A_bc * N_bc + A_bc * M_bc ≤ (128 * D ^ (2 : ℕ)) * ((H : ℝ) * N * Q) := by
      rw [show A_bc * N_bc + A_bc * M_bc = A_bc * (M_bc + N_bc) by ring]
      have hm := mul_le_mul hA_le hMN_sum_le (by positivity) (by positivity)
      linarith only [hm]
    have hb : (A_bc * N_bc + A_bc * M_bc) ^ ((1 : ℝ) / 8) ≤
        128 * D ^ (2 : ℕ) * ((H : ℝ) * N * Q) ^ ((1 : ℝ) / 8) := by
      calc _ ≤ ((128 * D ^ (2 : ℕ)) * ((H : ℝ) * N * Q)) ^ ((1 : ℝ) / 8) :=
            Real.rpow_le_rpow (by positivity) hANAM (by norm_num)
        _ = ((128 : ℝ) ^ ((1 : ℝ) / 8) * (D ^ (2 : ℕ)) ^ ((1 : ℝ) / 8)) *
              ((H : ℝ) * N * Q) ^ ((1 : ℝ) / 8) := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by norm_num) (by positivity)]
        _ ≤ (128 * D ^ (2 : ℕ)) * ((H : ℝ) * N * Q) ^ ((1 : ℝ) / 8) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (comp_rpow_le_self_of_ge_one (by norm_num) (by norm_num))
                (comp_rpow_le_self_of_ge_one hD2_ge1 (by norm_num)) (by positivity) (by norm_num))
              (by positivity)
    have hm := mul_le_mul ha hb (by positivity) (by positivity)
    linarith only [hm, show (2048 * ((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((3 : ℝ) / 8)) *
        (128 * D ^ (2 : ℕ) * ((H : ℝ) * N * Q) ^ ((1 : ℝ) / 8)) =
      262144 * D ^ (2 : ℕ) *
        ((((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((3 : ℝ) / 8)) * (((H : ℝ) * N * Q) ^ ((1 : ℝ) / 8))) by
      ring]
  linarith only [hterm1, hterm2]

private lemma comp_subbox_param_bounds
    {ε_bc M N x Q D : ℝ} {H : ℕ} {a sgn : ℤ} {n₁ n₂ δ δ₁ δ₂ j_h j₁ j₂ : ℕ}
    (hε_bc : 0 < ε_bc) (hN2 : 2 ≤ N) (hNM : N ≤ M) (hx_lo : M * N / 2 ≤ x) (hx_hi : x ≤ 4 * M * N)
    (hQ1 : 1 ≤ Q) (hQx : Q ≤ x) (hD1 : 1 ≤ D) (hDN : D < N) (hD3Q : D ^ (3 : ℕ) < Q)
    (hH1 : 1 ≤ H) (hHx : (H : ℝ) ≤ x ^ (2 : ℕ))
    (ha1 : 1 ≤ a.natAbs) (ha_hi : (a.natAbs : ℝ) ≤ x / 12)
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hn1 : n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊) (hn2 : n₂ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊)
    (hd_le : (FouvryRadziwill.nGcd n₁ n₂ : ℝ) ≤ D)
    (hd1_le : (FouvryRadziwill.nSmooth n₁ n₂ : ℝ) ≤ D)
    (hδ : δ ∈ Finset.Icc 1 ⌊D⌋₊) (hδ1 : δ₁ ∈ Finset.Icc 1 ⌊D⌋₊) (hδ2 : δ₂ ∈ Finset.Icc 1 ⌊D⌋₊)
    (hjh : j_h ∈ Finset.range (Nat.log 2 H + 2))
    (hj₁ : j₁ ∈ Finset.Icc (Nat.log 2 (compKMin Q (δ * δ₁))) (Nat.log 2 (compKMin Q (δ * δ₁)) + 3))
    (hj₂ : j₂ ∈ Finset.Icc (Nat.log 2 (compKMin Q (δ * δ₂))) (Nat.log 2 (compKMin Q (δ * δ₂)) + 3)) :
    let γ := δ * δ₁ * δ₂
    let d := FouvryRadziwill.nGcd n₁ n₂
    let d₁ := FouvryRadziwill.nSmooth n₁ n₂
    let ν₁' := FouvryRadziwill.nPrime1 n₁ n₂
    let ν₂ := FouvryRadziwill.nRed2 n₁ n₂
    let A_bc : ℝ := ((2 ^ j_h : ℕ) : ℝ)
    let M_bc : ℝ := ((γ * d * d₁ * ν₂ * 2 ^ j₁ : ℕ) : ℝ)
    let N_bc : ℝ := ((ν₁' * 2 ^ j₂ : ℕ) : ℝ)
    let ϑ : ℤ := sgn * (a * (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ)))
    1 ≤ A_bc ∧ 1 ≤ M_bc ∧ 1 ≤ N_bc ∧ ϑ ≠ 0 ∧
    ((((Int.natAbs ϑ : ℝ) + A_bc * M_bc * N_bc) * (M_bc + N_bc)) ^ ε_bc ≤
      (131200 : ℝ) ^ ε_bc * x ^ (10 * ε_bc)) ∧
    (Real.sqrt (1 + ((Int.natAbs ϑ : ℝ) * A_bc) / (M_bc * N_bc)) ≤
      5 * D * (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2)) ∧
    (((A_bc * M_bc * N_bc) ^ ((7 : ℝ) / 20)) * ((M_bc + N_bc) ^ ((1 : ℝ) / 4)) +
     ((A_bc * M_bc * N_bc) ^ ((3 : ℝ) / 8)) * ((A_bc * N_bc + A_bc * M_bc) ^ ((1 : ℝ) / 8)) ≤
      262144 * D ^ (2 : ℕ) * compBCBracket H N Q) := by
  dsimp only
  have hN_pos : 0 < N := by linarith only [hN2]
  have hM_pos : 0 < M := by linarith only [hN2, hNM]
  have hQ_pos : 0 < Q := by linarith only [hQ1]
  have hD_pos : 0 < D := by linarith only [hD1]
  have hNx : N ≤ x := comp_N_le_x hN2 hNM hx_lo
  have hx2 : 2 ≤ x := by linarith only [hN2, hNx]
  have hx_pos : 0 < x := by linarith only [hx2]
  have hDx : D ≤ x := hDN.le.trans hNx
  have hn1_pos : 1 ≤ n₁ := FouvryRadziwill.dyadic2_pos (by linarith only [hN2]) hn1
  have hn2_pos : 1 ≤ n₂ := FouvryRadziwill.dyadic2_pos (by linarith only [hN2]) hn2
  have hn1_gt : N < (n₁ : ℝ) := FouvryRadziwill.dyadic2_gt (by linarith only [hN2]) hn1
  have hn2_gt : N < (n₂ : ℝ) := FouvryRadziwill.dyadic2_gt (by linarith only [hN2]) hn2
  have hn1_le : (n₁ : ℝ) ≤ 2 * N := FouvryRadziwill.dyadic2_le (by linarith only [hN2]) hn1
  have hn2_le : (n₂ : ℝ) ≤ 2 * N := FouvryRadziwill.dyadic2_le (by linarith only [hN2]) hn2
  have hδI := Finset.mem_Icc.mp hδ
  have hδ1I := Finset.mem_Icc.mp hδ1
  have hδ2I := Finset.mem_Icc.mp hδ2
  have hδ_pos : 1 ≤ δ := hδI.1
  have hδ1_pos : 1 ≤ δ₁ := hδ1I.1
  have hδ2_pos : 1 ≤ δ₂ := hδ2I.1
  have hδ_leD : (δ : ℝ) ≤ D :=
    (by exact_mod_cast hδI.2 : (δ : ℝ) ≤ (⌊D⌋₊ : ℝ)).trans (Nat.floor_le hD_pos.le)
  have hδ1_leD : (δ₁ : ℝ) ≤ D :=
    (by exact_mod_cast hδ1I.2 : (δ₁ : ℝ) ≤ (⌊D⌋₊ : ℝ)).trans (Nat.floor_le hD_pos.le)
  have hδ2_leD : (δ₂ : ℝ) ≤ D :=
    (by exact_mod_cast hδ2I.2 : (δ₂ : ℝ) ≤ (⌊D⌋₊ : ℝ)).trans (Nat.floor_le hD_pos.le)
  have hS1_pos : 1 ≤ δ * δ₁ := Nat.mul_pos hδ_pos hδ1_pos
  have hS2_pos : 1 ≤ δ * δ₂ := Nat.mul_pos hδ_pos hδ2_pos
  have hS1_lt : ((δ * δ₁ : ℕ) : ℝ) < Q := comp_delta_mul_lt_Q hD1 hD3Q hδ hδ1
  have hS2_lt : ((δ * δ₂ : ℕ) : ℝ) < Q := comp_delta_mul_lt_Q hD1 hD3Q hδ hδ2
  set γ := δ * δ₁ * δ₂
  set d := FouvryRadziwill.nGcd n₁ n₂
  set d₁ := FouvryRadziwill.nSmooth n₁ n₂
  set ν₁' := FouvryRadziwill.nPrime1 n₁ n₂
  set ν₂ := FouvryRadziwill.nRed2 n₁ n₂
  set s₁ : ℕ := γ * d * d₁ * ν₂
  set s₂ : ℕ := ν₁'
  have hγ_pos : 1 ≤ γ := Nat.mul_pos (Nat.mul_pos hδ_pos hδ1_pos) hδ2_pos
  have hd_pos : 1 ≤ d := FouvryRadziwill.nGcd_pos hn1_pos
  have hd1_pos : 1 ≤ d₁ := FouvryRadziwill.nSmooth_pos hn1_pos
  have hs1_pos : 1 ≤ s₁ :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hγ_pos hd_pos) hd1_pos) (FouvryRadziwill.nRed2_pos hn2_pos)
  have hs2_pos : 1 ≤ s₂ := FouvryRadziwill.nPrime1_pos hn1_pos
  obtain ⟨hKd_lo, hKd_hi, _, _, _, _⟩ := compKBlock_props hQ1 hS1_pos hS1_lt hj₁
  obtain ⟨hLd_lo, hLd_hi, _, _, _, _⟩ := compKBlock_props hQ1 hS2_pos hS2_lt hj₂
  have h2jh_le : ((2 ^ j_h : ℕ) : ℝ) ≤ 2 * (H : ℝ) := by
    exact_mod_cast comp_two_pow_le_two_mul_of_mem_range_log hH1 hjh
  set A_bc : ℝ := ((2 ^ j_h : ℕ) : ℝ)
  set M_bc : ℝ := ((s₁ * 2 ^ j₁ : ℕ) : ℝ)
  set N_bc : ℝ := ((s₂ * 2 ^ j₂ : ℕ) : ℝ)
  set ϑ₀ : ℤ := a * (((d₁ * ν₁' : ℕ) : ℤ) - (ν₂ : ℤ))
  set ϑ : ℤ := sgn * ϑ₀
  have hA1 : 1 ≤ A_bc := by dsimp only [A_bc]; exact_mod_cast Nat.one_le_pow j_h 2 (by norm_num)
  have hM1 : 1 ≤ M_bc := by
    dsimp only [M_bc]; exact_mod_cast Nat.mul_pos hs1_pos (Nat.one_le_pow j₁ 2 (by norm_num))
  have hN1 : 1 ≤ N_bc := by
    dsimp only [N_bc]; exact_mod_cast Nat.mul_pos hs2_pos (Nat.one_le_pow j₂ 2 (by norm_num))
  obtain ⟨hϑ0_ne, hϑ0_abs⟩ := comp_natAbs_theta_bc_bounds hN2 hDN ha1 hn1 hn2 hd_le
  have hsgn_abs : sgn.natAbs = 1 := by rcases hsgn with rfl | rfl <;> rfl
  have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> omega
  have hϑ_ne : ϑ ≠ 0 := mul_ne_zero hsgn_ne hϑ0_ne
  have hϑ_abs_eq : ϑ.natAbs = ϑ₀.natAbs := by dsimp [ϑ]; rw [Int.natAbs_mul, hsgn_abs, one_mul]
  have hδ_posR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ_pos
  have hδ1_posR : (0 : ℝ) < (δ₁ : ℝ) := by exact_mod_cast hδ1_pos
  have hδ2_posR : (0 : ℝ) < (δ₂ : ℝ) := by exact_mod_cast hδ2_pos
  have hγ_posR : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast hγ_pos
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
  have hS1_posR : (0 : ℝ) < ((δ * δ₁ : ℕ) : ℝ) := by exact_mod_cast hS1_pos
  have hS2_posR : (0 : ℝ) < ((δ * δ₂ : ℕ) : ℝ) := by exact_mod_cast hS2_pos
  have hM_bc_le : M_bc ≤ 32 * D ^ (2 : ℕ) * N * Q := by
    have hs1_eq : s₁ = (δ * δ₁) * (δ₂ * d₁ * n₂) := by
      rw [show n₂ = d * ν₂ from FouvryRadziwill.n2_eq_decomp]; dsimp [s₁, γ]; ring
    have hM_eq : M_bc = ((δ * δ₁ : ℕ) : ℝ) * ((δ₂ : ℝ) * (d₁ : ℝ) * (n₂ : ℝ)) *
        ((2 ^ j₁ : ℕ) : ℝ) := by
      dsimp [M_bc]; rw [hs1_eq]; push_cast; ring
    have hδ2d1 : (δ₂ : ℝ) * (d₁ : ℝ) ≤ D ^ (2 : ℕ) := by
      rw [sq]; exact mul_le_mul hδ2_leD hd1_le (Nat.cast_nonneg _) hD_pos.le
    have hprod1 : (δ₂ : ℝ) * (d₁ : ℝ) * (n₂ : ℝ) ≤ D ^ (2 : ℕ) * (2 * N) :=
      mul_le_mul hδ2d1 hn2_le (Nat.cast_nonneg _) (by positivity)
    rw [hM_eq]
    calc ((δ * δ₁ : ℕ) : ℝ) * ((δ₂ : ℝ) * (d₁ : ℝ) * (n₂ : ℝ)) * ((2 ^ j₁ : ℕ) : ℝ)
        ≤ ((δ * δ₁ : ℕ) : ℝ) * ((δ₂ : ℝ) * (d₁ : ℝ) * (n₂ : ℝ)) *
            (16 * Q / ((δ * δ₁ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hKd_hi (by positivity)
      _ = 16 * ((δ₂ : ℝ) * (d₁ : ℝ) * (n₂ : ℝ)) * Q := by
          field_simp [hS1_posR.ne']
      _ ≤ 16 * (D ^ (2 : ℕ) * (2 * N)) * Q :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod1 (by norm_num)) hQ_pos.le
      _ = 32 * D ^ (2 : ℕ) * N * Q := by ring
  have hN_bc_le : N_bc ≤ 32 * N * Q := by
    have hs2_le : (s₂ : ℝ) ≤ 2 * N := by
      have hle : s₂ ≤ n₁ := by
        calc s₂ = 1 * s₂ := (one_mul s₂).symm
          _ ≤ d * d₁ * s₂ := Nat.mul_le_mul_right s₂ (Nat.mul_pos hd_pos hd1_pos)
          _ = n₁ := (FouvryRadziwill.n1_eq_decomp hn1_pos).symm
      exact (by exact_mod_cast hle : (s₂ : ℝ) ≤ (n₁ : ℝ)).trans hn1_le
    have h2j2_le : ((2 ^ j₂ : ℕ) : ℝ) ≤ 16 * Q :=
      hLd_hi.trans (div_le_self (by positivity) (by exact_mod_cast hS2_pos))
    rw [show N_bc = (s₂ : ℝ) * ((2 ^ j₂ : ℕ) : ℝ) by dsimp [N_bc]; push_cast; rfl]
    have hm := mul_le_mul hs2_le h2j2_le (Nat.cast_nonneg _) (by positivity)
    linarith only [hm]
  have hMN_sum_le : M_bc + N_bc ≤ 64 * D ^ (2 : ℕ) * N * Q := by
    have h1 : (1 : ℝ) ≤ D ^ (2 : ℕ) := comp_one_le_sq hD1
    have h2 : 32 * N * Q ≤ 32 * D ^ (2 : ℕ) * N * Q := by
      have hm := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 32 * N * Q)
      linarith only [hm]
    linarith only [hM_bc_le, hN_bc_le, h2]
  have hs12_eq : (d : ℝ) * ((s₁ * s₂ : ℕ) : ℝ) = (γ : ℝ) * (n₁ : ℝ) * (n₂ : ℝ) := by
    have hnat : d * (s₁ * s₂) = γ * n₁ * n₂ := by
      have h1 : n₁ = d * d₁ * ν₁' := FouvryRadziwill.n1_eq_decomp hn1_pos
      have h2 : n₂ = d * ν₂ := FouvryRadziwill.n2_eq_decomp
      dsimp [s₁, s₂]; rw [h1, h2]; ring
    exact_mod_cast hnat
  have hs12_le : ((s₁ * s₂ : ℕ) : ℝ) ≤ 4 * (γ : ℝ) * N ^ 2 := by
    have h1 : ((s₁ * s₂ : ℕ) : ℝ) ≤ (d : ℝ) * ((s₁ * s₂ : ℕ) : ℝ) :=
      le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hd_pos)
    rw [hs12_eq] at h1
    have hn12 : (n₁ : ℝ) * (n₂ : ℝ) ≤ 4 * N ^ 2 := by
      linarith [mul_le_mul hn1_le hn2_le (Nat.cast_nonneg _) (by linarith)]
    have h2 := mul_le_mul_of_nonneg_left hn12 hγ_posR.le
    linarith [show (γ : ℝ) * (n₁ : ℝ) * (n₂ : ℝ) = (γ : ℝ) * ((n₁ : ℝ) * (n₂ : ℝ)) by ring,
      show (γ : ℝ) * (4 * N ^ 2) = 4 * (γ : ℝ) * N ^ 2 by ring]
  have hs12_ge : (γ : ℝ) * N ^ 2 / (d : ℝ) ≤ ((s₁ * s₂ : ℕ) : ℝ) := by
    rw [div_le_iff₀ hdR_pos, mul_comm ((s₁ * s₂ : ℕ) : ℝ), hs12_eq]
    have hn12 : N ^ 2 ≤ (n₁ : ℝ) * (n₂ : ℝ) := by
      have hm := mul_le_mul hn1_gt.le hn2_gt.le hN_pos.le (by linarith only [hN_pos, hn1_gt])
      linarith only [hm]
    have h2 := mul_le_mul_of_nonneg_left hn12 hγ_posR.le
    linarith only [h2, show (γ : ℝ) * (n₁ : ℝ) * (n₂ : ℝ) = (γ : ℝ) * ((n₁ : ℝ) * (n₂ : ℝ)) by ring]
  have hMN_eq : M_bc * N_bc = ((s₁ * s₂ : ℕ) : ℝ) * (((2 ^ j₁ : ℕ) : ℝ) * ((2 ^ j₂ : ℕ) : ℝ)) := by
    dsimp [M_bc, N_bc]; push_cast; ring
  have hS1S2_eq : ((δ * δ₁ : ℕ) : ℝ) * ((δ * δ₂ : ℕ) : ℝ) = (δ : ℝ) * (γ : ℝ) := by
    dsimp [γ]; push_cast; ring
  have hMN_prod_le : M_bc * N_bc ≤ 1024 * N ^ 2 * Q ^ 2 := by
    rw [hMN_eq]
    have hKL : ((2 ^ j₁ : ℕ) : ℝ) * ((2 ^ j₂ : ℕ) : ℝ) ≤ 256 * Q ^ 2 / ((δ : ℝ) * (γ : ℝ)) := by
      have h1 := mul_le_mul hKd_hi hLd_hi (Nat.cast_nonneg _) (by positivity)
      have h2 : (16 * Q / ((δ * δ₁ : ℕ) : ℝ)) * (16 * Q / ((δ * δ₂ : ℕ) : ℝ)) =
          256 * Q ^ 2 / ((δ : ℝ) * (γ : ℝ)) := by
        rw [div_mul_div_comm, hS1S2_eq]; ring
      linarith
    have h1 := mul_le_mul hs12_le hKL (by positivity) (by positivity)
    have h2 : (4 * (γ : ℝ) * N ^ 2) * (256 * Q ^ 2 / ((δ : ℝ) * (γ : ℝ))) =
        (1024 * N ^ 2 * Q ^ 2) / (δ : ℝ) := by
      field_simp [hγ_posR.ne', hδ_posR.ne']; ring
    have h3 : (1024 * N ^ 2 * Q ^ 2) / (δ : ℝ) ≤ 1024 * N ^ 2 * Q ^ 2 :=
      div_le_self (by positivity) (by exact_mod_cast hδ_pos)
    linarith
  have hMN_prod_ge : N ^ 2 * Q ^ 2 / (16 * (δ : ℝ) * (d : ℝ)) ≤ M_bc * N_bc := by
    rw [hMN_eq]
    have hKL : Q ^ 2 / (16 * (δ : ℝ) * (γ : ℝ)) ≤ ((2 ^ j₁ : ℕ) : ℝ) * ((2 ^ j₂ : ℕ) : ℝ) := by
      have h1 := mul_le_mul hKd_lo hLd_lo (by positivity) (by positivity)
      have h2 : (Q / (4 * ((δ * δ₁ : ℕ) : ℝ))) * (Q / (4 * ((δ * δ₂ : ℕ) : ℝ))) =
          Q ^ 2 / (16 * (δ : ℝ) * (γ : ℝ)) := by
        rw [div_mul_div_comm]
        have hden : (4 * ((δ * δ₁ : ℕ) : ℝ)) * (4 * ((δ * δ₂ : ℕ) : ℝ)) =
            16 * (δ : ℝ) * (γ : ℝ) := by
          have := hS1S2_eq; linarith [show (4 * ((δ * δ₁ : ℕ) : ℝ)) * (4 * ((δ * δ₂ : ℕ) : ℝ)) =
            16 * (((δ * δ₁ : ℕ) : ℝ) * ((δ * δ₂ : ℕ) : ℝ)) by ring]
        rw [hden]; ring
      linarith
    have h1 := mul_le_mul hs12_ge hKL (by positivity) (by positivity)
    have h2 : ((γ : ℝ) * N ^ 2 / (d : ℝ)) * (Q ^ 2 / (16 * (δ : ℝ) * (γ : ℝ))) =
        N ^ 2 * Q ^ 2 / (16 * (δ : ℝ) * (d : ℝ)) := by
      field_simp [hγ_posR.ne', hdR_pos.ne', hδ_posR.ne']
    linarith
  have hAMN_le : A_bc * M_bc * N_bc ≤ 2048 * (H : ℝ) * N ^ 2 * Q ^ 2 := by
    rw [mul_assoc]; linarith [mul_le_mul h2jh_le hMN_prod_le (by positivity) (by positivity)]
  have hϑ_le_x2 : (Int.natAbs ϑ : ℝ) ≤ 2 * x ^ (2 : ℕ) := by
    rw [hϑ_abs_eq]
    have h1 : 2 * N / (d : ℝ) ≤ 2 * N := div_le_self (by linarith) (by exact_mod_cast hd_pos)
    have h2 : (a.natAbs : ℝ) * (2 * N / (d : ℝ)) ≤ x * (2 * x) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) hx_pos.le
    linarith only [hϑ0_abs, h2, show x * (2 * x) = 2 * x ^ (2 : ℕ) by ring]
  have hbase_le : ((Int.natAbs ϑ : ℝ) + A_bc * M_bc * N_bc) * (M_bc + N_bc) ≤
      131200 * x ^ (10 : ℕ) := by
    have h1 : A_bc * M_bc * N_bc ≤ 2048 * x ^ (6 : ℕ) := by
      have hN2Q2 : N ^ 2 * Q ^ 2 ≤ x ^ (4 : ℕ) := by
        have hmul := mul_le_mul (pow_le_pow_left₀ hN_pos.le hNx 2)
          (pow_le_pow_left₀ hQ_pos.le hQx 2) (sq_nonneg Q) (sq_nonneg x)
        linarith only [hmul, show x ^ (4 : ℕ) = x ^ (2 : ℕ) * x ^ (2 : ℕ) by ring]
      have hH6 := mul_le_mul hHx hN2Q2 (by positivity) (by positivity)
      linarith only [hAMN_le, hH6, show x ^ (2 : ℕ) * x ^ (4 : ℕ) = x ^ (6 : ℕ) by ring]
    have h2 : 2 * x ^ (2 : ℕ) ≤ 2 * x ^ (6 : ℕ) := by
      linarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ x) (by norm_num : 2 ≤ 6)]
    have h3 : M_bc + N_bc ≤ 64 * x ^ (4 : ℕ) := by
      have hD2x2 : D ^ (2 : ℕ) ≤ x ^ (2 : ℕ) := pow_le_pow_left₀ hD_pos.le hDx 2
      have hNQ : N * Q ≤ x ^ (2 : ℕ) := by
        linarith [mul_le_mul hNx hQx hQ_pos.le hx_pos.le, show x * x = x ^ (2 : ℕ) by ring]
      have hD2NQ := mul_le_mul hD2x2 hNQ (by positivity) (by positivity)
      linarith only [hMN_sum_le, hD2NQ, show x ^ (2 : ℕ) * x ^ (2 : ℕ) = x ^ (4 : ℕ) by ring]
    have hprod := mul_le_mul
      (by linarith : (Int.natAbs ϑ : ℝ) + A_bc * M_bc * N_bc ≤ 2050 * x ^ (6 : ℕ))
      h3 (by positivity) (by positivity)
    linarith only [hprod, show (2050 * x ^ (6 : ℕ)) * (64 * x ^ (4 : ℕ)) =
      131200 * x ^ (10 : ℕ) by ring]
  have hfac_eps :
      (((Int.natAbs ϑ : ℝ) + A_bc * M_bc * N_bc) * (M_bc + N_bc)) ^ ε_bc ≤
        (131200 : ℝ) ^ ε_bc * x ^ (10 * ε_bc) := by
    calc _ ≤ (131200 * x ^ (10 : ℕ)) ^ ε_bc := Real.rpow_le_rpow (by positivity) hbase_le hε_bc.le
      _ = (131200 : ℝ) ^ ε_bc * (x ^ (10 : ℕ)) ^ ε_bc := Real.mul_rpow (by norm_num) (by positivity)
      _ = (131200 : ℝ) ^ ε_bc * x ^ (10 * ε_bc) := by
          rw [← Real.rpow_natCast x 10, ← Real.rpow_mul hx_pos.le]; norm_num
  have hfac_sqrt :
      Real.sqrt (1 + ((Int.natAbs ϑ : ℝ) * A_bc) / (M_bc * N_bc)) ≤
        5 * D * (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2) := by
    have hnum : (Int.natAbs ϑ : ℝ) * A_bc ≤ (a.natAbs : ℝ) * (2 * N / (d : ℝ)) * (2 * (H : ℝ)) := by
      rw [hϑ_abs_eq]; exact mul_le_mul hϑ0_abs h2jh_le (by positivity) (by positivity)
    have hrat : ((Int.natAbs ϑ : ℝ) * A_bc) / (M_bc * N_bc) ≤ 25 * D * ((H : ℝ) * M / Q ^ 2) := by
      have ha_mn : (a.natAbs : ℝ) ≤ M * N / 3 := by linarith
      calc ((Int.natAbs ϑ : ℝ) * A_bc) / (M_bc * N_bc)
          ≤ ((a.natAbs : ℝ) * (2 * N / (d : ℝ)) * (2 * (H : ℝ))) /
              (N ^ 2 * Q ^ 2 / (16 * (δ : ℝ) * (d : ℝ))) :=
            div_le_div₀ (by positivity) hnum (by positivity) hMN_prod_ge
        _ = 64 * (δ : ℝ) * (a.natAbs : ℝ) * (H : ℝ) / (N * Q ^ 2) := by
            field_simp [hdR_pos.ne', hδ_posR.ne', hN_pos.ne', hQ_pos.ne']; ring
        _ ≤ 64 * (δ : ℝ) * (M * N / 3) * (H : ℝ) / (N * Q ^ 2) :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left ha_mn (by positivity))
                (Nat.cast_nonneg H)) (by positivity)
        _ = (64 / 3) * (δ : ℝ) * ((H : ℝ) * M / Q ^ 2) := by
            field_simp [hN_pos.ne', hQ_pos.ne']
        _ ≤ 25 * D * ((H : ℝ) * M / Q ^ 2) := by
            have h1 : (64 / 3 : ℝ) * (δ : ℝ) ≤ 25 * D := by linarith
            exact mul_le_mul_of_nonneg_right h1 (by positivity)
    have hsqrtD : Real.sqrt D ≤ D := by
      calc Real.sqrt D ≤ Real.sqrt (D ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hD1])
        _ = D := Real.sqrt_sq hD_pos.le
    calc Real.sqrt (1 + ((Int.natAbs ϑ : ℝ) * A_bc) / (M_bc * N_bc))
        ≤ Real.sqrt (25 * D * (1 + (H : ℝ) * M / Q ^ 2)) :=
          Real.sqrt_le_sqrt (by linarith only [hrat, hD1])
      _ = Real.sqrt (25 * D) * Real.sqrt (1 + (H : ℝ) * M / Q ^ 2) :=
          Real.sqrt_mul (by positivity) _
      _ = (Real.sqrt 25 * Real.sqrt D) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (1 + (H : ℝ) * M / Q ^ 2)]
      _ = (5 * Real.sqrt D) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2) := by
          rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ ≤ (5 * D) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (by linarith only [hsqrtD]) (by positivity)
  have hbracket :
      ((A_bc * M_bc * N_bc) ^ ((7 : ℝ) / 20)) * ((M_bc + N_bc) ^ ((1 : ℝ) / 4)) +
      ((A_bc * M_bc * N_bc) ^ ((3 : ℝ) / 8)) * ((A_bc * N_bc + A_bc * M_bc) ^ ((1 : ℝ) / 8)) ≤
        262144 * D ^ (2 : ℕ) * compBCBracket H N Q :=
    comp_bracket_bound_aux (by linarith only [hA1]) (by linarith only [hM1]) (by linarith only [hN1])
      hN_pos hQ_pos hD1 h2jh_le hMN_sum_le hAMN_le
  exact ⟨hA1, hM1, hN1, hϑ_ne, hfac_eps, hfac_sqrt, hbracket⟩

private lemma comp_subbox_bc_bound
    {ε_bc C_bc : ℝ} (hε_bc : 0 < ε_bc) (hC_bc : 0 < C_bc) (hBC : CompBC2Bound ε_bc C_bc)
    {M N x Q D : ℝ} {H : ℕ} {a : ℤ} {c : ℕ → ℂ}
    (hN2 : 2 ≤ N) (hNM : N ≤ M) (hx_lo : M * N / 2 ≤ x) (hx_hi : x ≤ 4 * M * N)
    (hQ1 : 1 ≤ Q) (hQx : Q ≤ x) (hD1 : 1 ≤ D) (hDN : D < N) (hD3Q : D ^ (3 : ℕ) < Q)
    (hH1 : 1 ≤ H) (hHx : (H : ℝ) ≤ x ^ (2 : ℕ))
    (ha1 : 1 ≤ a.natAbs) (ha_hi : (a.natAbs : ℝ) ≤ x / 12)
    (hc : ∀ q : ℕ, ‖c q‖ ≤ 1)
    {n₁ n₂ δ δ₁ δ₂ r₁ r₂ j_h j₁ j₂ H' K' L' : ℕ} {sgn : ℤ}
    (hsgn : sgn = 1 ∨ sgn = -1)
    (hn1 : n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊) (hn2 : n₂ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊)
    (hd_le : (FouvryRadziwill.nGcd n₁ n₂ : ℝ) ≤ D)
    (hd1_le : (FouvryRadziwill.nSmooth n₁ n₂ : ℝ) ≤ D)
    (hδ : δ ∈ Finset.Icc 1 ⌊D⌋₊) (hδ1 : δ₁ ∈ Finset.Icc 1 ⌊D⌋₊) (hδ2 : δ₂ ∈ Finset.Icc 1 ⌊D⌋₊)
    (hv : compValidDelta n₁ n₂ δ δ₁ δ₂)
    (hjh : j_h ∈ Finset.range (Nat.log 2 H + 2))
    (hj₁ : j₁ ∈ Finset.Icc (Nat.log 2 (compKMin Q (δ * δ₁))) (Nat.log 2 (compKMin Q (δ * δ₁)) + 3))
    (hj₂ : j₂ ∈ Finset.Icc (Nat.log 2 (compKMin Q (δ * δ₂))) (Nat.log 2 (compKMin Q (δ * δ₂)) + 3))
    (hH' : H' ∈ Finset.Icc (compHLo j_h) (compHHi H j_h))
    (hK' : K' ∈ Finset.Icc (compKLo Q (δ * δ₁) j₁) (compKHi Q (δ * δ₁) j₁))
    (hL' : L' ∈ Finset.Icc (compKLo Q (δ * δ₂) j₂) (compKHi Q (δ * δ₂) j₂)) :
    ‖∑ u ∈ Finset.Icc (compHLo j_h) H',
      ∑ k₁ ∈ Finset.Icc (compKLo Q (δ * δ₁) j₁) K',
        ∑ k₂ ∈ Finset.Icc (compKLo Q (δ * δ₂) j₂) L',
          compCoreF Q a c n₁ n₂ δ δ₁ δ₂ r₁ r₂ (sgn * (u : ℤ)) k₁ k₂‖ ≤
      C_bc * (131200 : ℝ) ^ ε_bc * (x ^ (10 * ε_bc)) * ((8 / Q) * Real.sqrt (H : ℝ)) *
        (5 * D * (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2)) *
        (262144 * D ^ (2 : ℕ) * compBCBracket H N Q) := by
  have hN_pos : 0 < N := by linarith only [hN2]
  have hM_pos : 0 < M := by linarith only [hN2, hNM]
  have hQ_pos : 0 < Q := by linarith only [hQ1]
  have hD_pos : 0 < D := by linarith only [hD1]
  have hNx : N ≤ x := comp_N_le_x hN2 hNM hx_lo
  have hx_pos : 0 < x := by linarith only [hN2, hNx]
  have hn1_pos : 1 ≤ n₁ := FouvryRadziwill.dyadic2_pos (by linarith only [hN2]) hn1
  have hn2_pos : 1 ≤ n₂ := FouvryRadziwill.dyadic2_pos (by linarith only [hN2]) hn2
  have hδI := Finset.mem_Icc.mp hδ
  have hδ1I := Finset.mem_Icc.mp hδ1
  have hδ2I := Finset.mem_Icc.mp hδ2
  have hS1_lt : ((δ * δ₁ : ℕ) : ℝ) < Q := comp_delta_mul_lt_Q hD1 hD3Q hδ hδ1
  have hS2_lt : ((δ * δ₂ : ℕ) : ℝ) < Q := comp_delta_mul_lt_Q hD1 hD3Q hδ hδ2
  have hsum_eq := comp_subbox_sum_eq_bc (H := H) (a := a) (sgn := sgn) (c := c)
    (r₁ := r₁) (r₂ := r₂) hQ1 hn1_pos hn2_pos hδI.1 hδ1I.1 hδ2I.1 hS1_lt hS2_lt hv
    hj₁ hj₂ hH' hK' hL'
  have hl2_prod := comp_subbox_l2_prod_bound (H := H) (a := a) (sgn := sgn)
    (r₁ := r₁) (r₂ := r₂) hQ1 hn1_pos hn2_pos hδI.1 hδ1I.1 hδ2I.1 hS1_lt hS2_lt hc
    hj₁ hj₂ hH' hK' hL'
  obtain ⟨hA1, hM1, hN1, hϑ_ne, hfac_eps, hfac_sqrt, hbracket⟩ :=
    comp_subbox_param_bounds hε_bc hN2 hNM hx_lo hx_hi hQ1 hQx hD1 hDN hD3Q hH1 hHx ha1 ha_hi
      hsgn hn1 hn2 hd_le hd1_le hδ hδ1 hδ2 hjh hj₁ hj₂
  rw [hsum_eq]
  set s₁ := (δ * δ₁ * δ₂) * FouvryRadziwill.nGcd n₁ n₂ * FouvryRadziwill.nSmooth n₁ n₂ *
    FouvryRadziwill.nRed2 n₁ n₂
  set s₂ := FouvryRadziwill.nPrime1 n₁ n₂
  set A_bc : ℝ := ((2 ^ j_h : ℕ) : ℝ)
  set M_bc : ℝ := ((s₁ * 2 ^ j₁ : ℕ) : ℝ)
  set N_bc : ℝ := ((s₂ * 2 ^ j₂ : ℕ) : ℝ)
  set ϑ : ℤ := sgn * (a * (((FouvryRadziwill.nSmooth n₁ n₂ * FouvryRadziwill.nPrime1 n₁ n₂ : ℕ) : ℤ) -
    (FouvryRadziwill.nRed2 n₁ n₂ : ℤ)))
  have hbc := hBC A_bc M_bc N_bc ϑ
    (compBcNu a sgn n₁ n₂ δ δ₁ δ₂ r₁ r₂ j_h H')
    (compBcWt1 Q a c n₁ n₂ δ δ₁ δ₂ r₁ j₁ K')
    (compBcWt2 Q a c n₁ n₂ δ δ₁ δ₂ r₂ j₂ L') hA1 hM1 hN1 hϑ_ne
  have hstep1 :
      C_bc * ((((Int.natAbs ϑ : ℝ) + A_bc * M_bc * N_bc) * (M_bc + N_bc)) ^ ε_bc) *
        Real.sqrt (∑ u ∈ BettinChandee.dyadic A_bc,
          ‖compBcNu a sgn n₁ n₂ δ δ₁ δ₂ r₁ r₂ j_h H' u‖ ^ 2) *
        Real.sqrt (∑ m ∈ BettinChandee.dyadic M_bc,
          ‖compBcWt1 Q a c n₁ n₂ δ δ₁ δ₂ r₁ j₁ K' m‖ ^ 2) *
        Real.sqrt (∑ n ∈ BettinChandee.dyadic N_bc,
          ‖compBcWt2 Q a c n₁ n₂ δ δ₁ δ₂ r₂ j₂ L' n‖ ^ 2) ≤
      C_bc * (131200 : ℝ) ^ ε_bc * x ^ (10 * ε_bc) * ((8 / Q) * Real.sqrt (H : ℝ)) := by
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hfac_eps hC_bc.le) hl2_prod
      (by positivity) (by positivity)
    linarith [show C_bc * ((((Int.natAbs ϑ : ℝ) + A_bc * M_bc * N_bc) * (M_bc + N_bc)) ^ ε_bc) *
          Real.sqrt (∑ u ∈ BettinChandee.dyadic A_bc,
            ‖compBcNu a sgn n₁ n₂ δ δ₁ δ₂ r₁ r₂ j_h H' u‖ ^ 2) *
          Real.sqrt (∑ m ∈ BettinChandee.dyadic M_bc,
            ‖compBcWt1 Q a c n₁ n₂ δ δ₁ δ₂ r₁ j₁ K' m‖ ^ 2) *
          Real.sqrt (∑ n ∈ BettinChandee.dyadic N_bc,
            ‖compBcWt2 Q a c n₁ n₂ δ δ₁ δ₂ r₂ j₂ L' n‖ ^ 2) =
        (C_bc * ((((Int.natAbs ϑ : ℝ) + A_bc * M_bc * N_bc) * (M_bc + N_bc)) ^ ε_bc)) *
          (Real.sqrt (∑ u ∈ BettinChandee.dyadic A_bc,
            ‖compBcNu a sgn n₁ n₂ δ δ₁ δ₂ r₁ r₂ j_h H' u‖ ^ 2) *
           Real.sqrt (∑ m ∈ BettinChandee.dyadic M_bc,
            ‖compBcWt1 Q a c n₁ n₂ δ δ₁ δ₂ r₁ j₁ K' m‖ ^ 2) *
           Real.sqrt (∑ n ∈ BettinChandee.dyadic N_bc,
            ‖compBcWt2 Q a c n₁ n₂ δ δ₁ δ₂ r₂ j₂ L' n‖ ^ 2)) by ring]
  exact hbc.trans (mul_le_mul
    (mul_le_mul hstep1 hfac_sqrt (Real.sqrt_nonneg _) (by positivity))
    hbracket (by positivity) (by positivity))

private lemma comp_fixed_n_delta_block_bound
    {ε_bc C_bc : ℝ} (hε_bc : 0 < ε_bc) (hC_bc : 0 < C_bc) (hBC : CompBC2Bound ε_bc C_bc)
    {M N x Q D t : ℝ} {H : ℕ} {a : ℤ} {c : ℕ → ℂ}
    (hN2 : 2 ≤ N) (hNM : N ≤ M) (hx_lo : M * N / 2 ≤ x) (hx_hi : x ≤ 4 * M * N)
    (hQ1 : 1 ≤ Q) (hQx : Q ≤ x) (hD1 : 1 ≤ D) (hDN : D < N) (hD3Q : D ^ (3 : ℕ) < Q)
    (hH1 : 1 ≤ H) (hHx : (H : ℝ) ≤ x ^ (2 : ℕ))
    (ha1 : 1 ≤ a.natAbs) (ha_hi : (a.natAbs : ℝ) ≤ x / 12)
    (ht_lo : 1 / 2 ≤ t) (ht_hi : t ≤ 5 / 2)
    (hc : ∀ q : ℕ, ‖c q‖ ≤ 1)
    {n₁ n₂ δ δ₁ δ₂ r₁ r₂ j_h j₁ j₂ : ℕ}
    (hn1 : n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊) (hn2 : n₂ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊)
    (hd_le : (FouvryRadziwill.nGcd n₁ n₂ : ℝ) ≤ D)
    (hd1_le : (FouvryRadziwill.nSmooth n₁ n₂ : ℝ) ≤ D)
    (hδ : δ ∈ Finset.Icc 1 ⌊D⌋₊) (hδ1 : δ₁ ∈ Finset.Icc 1 ⌊D⌋₊) (hδ2 : δ₂ ∈ Finset.Icc 1 ⌊D⌋₊)
    (hv : compValidDelta n₁ n₂ δ δ₁ δ₂)
    (hjh : j_h ∈ Finset.range (Nat.log 2 H + 2))
    (hj₁ : j₁ ∈ Finset.Icc (Nat.log 2 (compKMin Q (δ * δ₁))) (Nat.log 2 (compKMin Q (δ * δ₁)) + 3))
    (hj₂ : j₂ ∈ Finset.Icc (Nat.log 2 (compKMin Q (δ * δ₂))) (Nat.log 2 (compKMin Q (δ * δ₂)) + 3)) :
    let γ := δ * δ₁ * δ₂
    let θ : ℝ := ((a : ℝ) / ((FouvryRadziwill.nGcd n₁ n₂ * FouvryRadziwill.nSmooth n₁ n₂ *
      FouvryRadziwill.nPrime1 n₁ n₂ : ℕ) : ℝ) - t * M) / (γ : ℝ)
    ‖∑ h ∈ compHBlock H j_h,
      ∑ k₁ ∈ Finset.Icc (compKLo Q (δ * δ₁) j₁) (compKHi Q (δ * δ₁) j₁),
        ∑ k₂ ∈ Finset.Icc (compKLo Q (δ * δ₂) j₂) (compKHi Q (δ * δ₂) j₂),
          compCoreF Q a c n₁ n₂ δ δ₁ δ₂ r₁ r₂ h k₁ k₂ *
            BettinChandee.eC (θ * (h : ℝ) / ((k₁ : ℝ) * (k₂ : ℝ)))‖ ≤
      (128 * (96 : ℝ) ^ 3 * C_bc * (131200 : ℝ) ^ ε_bc * 8 * 5 * 262144) *
        (D ^ (6 : ℕ)) * (x ^ (10 * ε_bc)) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) *
        (1 / Q) * Real.sqrt (H : ℝ) * compBCBracket H N Q := by
  dsimp only
  set γ := δ * δ₁ * δ₂
  set θ : ℝ := ((a : ℝ) / ((FouvryRadziwill.nGcd n₁ n₂ * FouvryRadziwill.nSmooth n₁ n₂ *
    FouvryRadziwill.nPrime1 n₁ n₂ : ℕ) : ℝ) - t * M) / (γ : ℝ)
  have hN_pos : 0 < N := by linarith only [hN2]
  have hM_pos : 0 < M := by linarith only [hN2, hNM]
  have hQ_pos : 0 < Q := by linarith only [hQ1]
  have hD_pos : 0 < D := by linarith only [hD1]
  have hNx : N ≤ x := comp_N_le_x hN2 hNM hx_lo
  have hx_pos : 0 < x := by linarith only [hN2, hNx]
  have hδI := Finset.mem_Icc.mp hδ
  have hδ1I := Finset.mem_Icc.mp hδ1
  have hδ2I := Finset.mem_Icc.mp hδ2
  have hδ_pos : 1 ≤ δ := hδI.1
  have hδ1_pos : 1 ≤ δ₁ := hδ1I.1
  have hδ2_pos : 1 ≤ δ₂ := hδ2I.1
  have hγ_pos : 1 ≤ γ := Nat.mul_pos (Nat.mul_pos hδ_pos hδ1_pos) hδ2_pos
  have hδ_posR : (0 : ℝ) < (δ : ℝ) := by exact_mod_cast hδ_pos
  have hγ_posR : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast hγ_pos
  have hδ_leD : (δ : ℝ) ≤ D :=
    (by exact_mod_cast hδI.2 : (δ : ℝ) ≤ (⌊D⌋₊ : ℝ)).trans (Nat.floor_le hD_pos.le)
  have hS1_pos : 1 ≤ δ * δ₁ := Nat.mul_pos hδ_pos hδ1_pos
  have hS2_pos : 1 ≤ δ * δ₂ := Nat.mul_pos hδ_pos hδ2_pos
  have hS1_lt : ((δ * δ₁ : ℕ) : ℝ) < Q := comp_delta_mul_lt_Q hD1 hD3Q hδ hδ1
  have hS2_lt : ((δ * δ₂ : ℕ) : ℝ) < Q := comp_delta_mul_lt_Q hD1 hD3Q hδ hδ2
  have hbr_nn : 0 ≤ compBCBracket H N Q := compBCBracket_nonneg hN_pos.le hQ_pos.le
  have hRHS_nn :
      0 ≤ (128 * (96 : ℝ) ^ 3 * C_bc * (131200 : ℝ) ^ ε_bc * 8 * 5 * 262144) *
        (D ^ (6 : ℕ)) * (x ^ (10 * ε_bc)) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) *
        (1 / Q) * Real.sqrt (H : ℝ) * compBCBracket H N Q := by positivity
  by_cases hH_ne : compHLo j_h ≤ compHHi H j_h
  · by_cases hK_ne : compKLo Q (δ * δ₁) j₁ ≤ compKHi Q (δ * δ₁) j₁
    · by_cases hL_ne : compKLo Q (δ * δ₂) j₂ ≤ compKHi Q (δ * δ₂) j₂
      · obtain ⟨_, _, hkLo1_ge, hkLo1_pos, hkHi1_le, _⟩ := compKBlock_props hQ1 hS1_pos hS1_lt hj₁
        obtain ⟨_, _, hkLo2_ge, hkLo2_pos, hkHi2_le, _⟩ := compKBlock_props hQ1 hS2_pos hS2_lt hj₂
        set B_bc : ℝ :=
          C_bc * (131200 : ℝ) ^ ε_bc * (x ^ (10 * ε_bc)) * ((8 / Q) * Real.sqrt (H : ℝ)) *
            (5 * D * (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2)) *
            (262144 * D ^ (2 : ℕ) * compBCBracket H N Q)
        have hB_nn : 0 ≤ B_bc := by positivity
        have hpos : ∀ H' ∈ Finset.Icc (compHLo j_h) (compHHi H j_h),
            ∀ K' ∈ Finset.Icc (compKLo Q (δ * δ₁) j₁) (compKHi Q (δ * δ₁) j₁),
              ∀ L' ∈ Finset.Icc (compKLo Q (δ * δ₂) j₂) (compKHi Q (δ * δ₂) j₂),
                ‖∑ u ∈ Finset.Icc (compHLo j_h) H',
                  ∑ k₁ ∈ Finset.Icc (compKLo Q (δ * δ₁) j₁) K',
                    ∑ k₂ ∈ Finset.Icc (compKLo Q (δ * δ₂) j₂) L',
                      compCoreF Q a c n₁ n₂ δ δ₁ δ₂ r₁ r₂ (u : ℤ) k₁ k₂‖ ≤ B_bc :=
          fun H' hH' K' hK' L' hL' => by
            simpa only [one_mul] using comp_subbox_bc_bound (r₁ := r₁) (r₂ := r₂)
              hε_bc hC_bc hBC hN2 hNM hx_lo hx_hi hQ1 hQx hD1 hDN hD3Q hH1 hHx ha1 ha_hi hc
              (Or.inl rfl) hn1 hn2 hd_le hd1_le hδ hδ1 hδ2 hv hjh hj₁ hj₂ hH' hK' hL'
        have hneg : ∀ H' ∈ Finset.Icc (compHLo j_h) (compHHi H j_h),
            ∀ K' ∈ Finset.Icc (compKLo Q (δ * δ₁) j₁) (compKHi Q (δ * δ₁) j₁),
              ∀ L' ∈ Finset.Icc (compKLo Q (δ * δ₂) j₂) (compKHi Q (δ * δ₂) j₂),
                ‖∑ u ∈ Finset.Icc (compHLo j_h) H',
                  ∑ k₁ ∈ Finset.Icc (compKLo Q (δ * δ₁) j₁) K',
                    ∑ k₂ ∈ Finset.Icc (compKLo Q (δ * δ₂) j₂) L',
                      compCoreF Q a c n₁ n₂ δ δ₁ δ₂ r₁ r₂ (-(u : ℤ)) k₁ k₂‖ ≤ B_bc :=
          fun H' hH' K' hK' L' hL' => by
            simpa only [neg_one_mul] using comp_subbox_bc_bound (r₁ := r₁) (r₂ := r₂)
              hε_bc hC_bc hBC hN2 hNM hx_lo hx_hi hQ1 hQx hD1 hDN hD3Q hH1 hHx ha1 ha_hi hc
              (Or.inr rfl) hn1 hn2 hd_le hd1_le hδ hδ1 hδ2 hv hjh hj₁ hj₂ hH' hK' hL'
        have habel := FouvryRadziwill.abel_3d_eC_dyadic_signed
          (compHLo_pos j_h) hH_ne hkLo1_pos hK_ne hkHi1_le hkLo2_pos hL_ne hkHi2_le
          θ (compCoreF Q a c n₁ n₂ δ δ₁ δ₂ r₁ r₂) hB_nn hpos hneg
        have hθ_le : |θ| ≤ 3 * M / (γ : ℝ) :=
          comp_abs_theta_le hN2 hNM hx_hi ha_hi ht_lo ht_hi hγ_pos hn1
        have hH2_le : (compHHi H j_h : ℝ) ≤ (H : ℝ) := by exact_mod_cast min_le_left H (2 ^ j_h)
        have hS1S2_eq : ((δ * δ₁ : ℕ) : ℝ) * ((δ * δ₂ : ℕ) : ℝ) = (δ : ℝ) * (γ : ℝ) := by
          dsimp [γ]; push_cast; ring
        have htv :
            1 + 2 * Real.pi * |θ| * (compHHi H j_h : ℝ) /
                ((compKLo Q (δ * δ₁) j₁ : ℝ) * (compKLo Q (δ * δ₂) j₂ : ℝ)) ≤
              96 * D * (1 + (H : ℝ) * M / Q ^ 2) := by
          have hnum : 2 * Real.pi * |θ| * (compHHi H j_h : ℝ) ≤ 24 * M * (H : ℝ) / (γ : ℝ) := by
            have h1 : 2 * Real.pi * |θ| ≤ 2 * 4 * (3 * M / (γ : ℝ)) :=
              mul_le_mul (by linarith [Real.pi_lt_four]) hθ_le (abs_nonneg _) (by positivity)
            have h2 := mul_le_mul h1 hH2_le (Nat.cast_nonneg _) (by positivity)
            linarith [show 2 * 4 * (3 * M / (γ : ℝ)) * (H : ℝ) = 24 * M * (H : ℝ) / (γ : ℝ) by ring]
          have hden : Q ^ 2 / (4 * (δ : ℝ) * (γ : ℝ)) ≤
              (compKLo Q (δ * δ₁) j₁ : ℝ) * (compKLo Q (δ * δ₂) j₂ : ℝ) := by
            have h1 := mul_le_mul hkLo1_ge hkLo2_ge (by positivity) (by positivity)
            have h2 : (Q / (2 * ((δ * δ₁ : ℕ) : ℝ))) * (Q / (2 * ((δ * δ₂ : ℕ) : ℝ))) =
                Q ^ 2 / (4 * (δ : ℝ) * (γ : ℝ)) := by
              rw [div_mul_div_comm]
              have hd4 : (2 * ((δ * δ₁ : ℕ) : ℝ)) * (2 * ((δ * δ₂ : ℕ) : ℝ)) =
                  4 * (δ : ℝ) * (γ : ℝ) := by
                have := hS1S2_eq; linarith [show (2 * ((δ * δ₁ : ℕ) : ℝ)) *
                  (2 * ((δ * δ₂ : ℕ) : ℝ)) = 4 * (((δ * δ₁ : ℕ) : ℝ) * ((δ * δ₂ : ℕ) : ℝ)) by ring]
              rw [hd4]; ring
            linarith
          have hrat :
              2 * Real.pi * |θ| * (compHHi H j_h : ℝ) /
                  ((compKLo Q (δ * δ₁) j₁ : ℝ) * (compKLo Q (δ * δ₂) j₂ : ℝ)) ≤
                96 * D * ((H : ℝ) * M / Q ^ 2) := by
            calc _ ≤ (24 * M * (H : ℝ) / (γ : ℝ)) / (Q ^ 2 / (4 * (δ : ℝ) * (γ : ℝ))) :=
                  div_le_div₀ (by positivity) hnum (by positivity) hden
              _ = 96 * (δ : ℝ) * ((H : ℝ) * M / Q ^ 2) := by
                  field_simp [hγ_posR.ne', hδ_posR.ne', hQ_pos.ne']; ring
              _ ≤ 96 * D * ((H : ℝ) * M / Q ^ 2) :=
                  mul_le_mul_of_nonneg_right (by linarith only [hδ_leD]) (by positivity)
          linarith only [hrat, hD1]
        have htv3 :
            (1 + 2 * Real.pi * |θ| * (compHHi H j_h : ℝ) /
                ((compKLo Q (δ * δ₁) j₁ : ℝ) * (compKLo Q (δ * δ₂) j₂ : ℝ))) ^ 3 ≤
              (96 : ℝ) ^ 3 * (D ^ (3 : ℕ)) * (1 + (H : ℝ) * M / Q ^ 2) ^ 3 := by
          have h1 : (1 + 2 * Real.pi * |θ| * (compHHi H j_h : ℝ) /
              ((compKLo Q (δ * δ₁) j₁ : ℝ) * (compKLo Q (δ * δ₂) j₂ : ℝ))) ^ 3 ≤
              (96 * D * (1 + (H : ℝ) * M / Q ^ 2)) ^ 3 :=
            pow_le_pow_left₀ (by positivity) htv 3
          linarith only [h1, show (96 * D * (1 + (H : ℝ) * M / Q ^ 2)) ^ 3 =
            (96 : ℝ) ^ 3 * (D ^ (3 : ℕ)) * (1 + (H : ℝ) * M / Q ^ 2) ^ 3 by ring]
        have hcomb :
            (1 + (H : ℝ) * M / Q ^ 2) ^ (3 : ℕ) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2) =
              (1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) := by
          have hu : 0 < 1 + (H : ℝ) * M / Q ^ 2 := by positivity
          rw [← Real.rpow_natCast (1 + (H : ℝ) * M / Q ^ 2) 3, ← Real.rpow_add hu]; norm_num
        calc _ ≤ 128 * (1 + 2 * Real.pi * |θ| * (compHHi H j_h : ℝ) /
                ((compKLo Q (δ * δ₁) j₁ : ℝ) * (compKLo Q (δ * δ₂) j₂ : ℝ))) ^ 3 * B_bc := habel
          _ ≤ 128 * ((96 : ℝ) ^ 3 * (D ^ (3 : ℕ)) * (1 + (H : ℝ) * M / Q ^ 2) ^ 3) * B_bc :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htv3 (by norm_num)) hB_nn
          _ = (128 * (96 : ℝ) ^ 3 * C_bc * (131200 : ℝ) ^ ε_bc * 8 * 5 * 262144) *
                (D ^ (6 : ℕ)) * (x ^ (10 * ε_bc)) *
                ((1 + (H : ℝ) * M / Q ^ 2) ^ (3 : ℕ) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((1 : ℝ) / 2)) *
                (1 / Q) * Real.sqrt (H : ℝ) * compBCBracket H N Q := by dsimp [B_bc]; ring
          _ = _ := by rw [hcomb]
      · have hemp : Finset.Icc (compKLo Q (δ * δ₂) j₂) (compKHi Q (δ * δ₂) j₂) = ∅ :=
          Finset.Icc_eq_empty hL_ne
        simp_rw [hemp, Finset.sum_empty, Finset.sum_const_zero, norm_zero]; exact hRHS_nn
    · have hemp : Finset.Icc (compKLo Q (δ * δ₁) j₁) (compKHi Q (δ * δ₁) j₁) = ∅ :=
        Finset.Icc_eq_empty hK_ne
      simp_rw [hemp, Finset.sum_empty, Finset.sum_const_zero, norm_zero]; exact hRHS_nn
  · have hemp : compHBlock H j_h = ∅ := compHBlock_empty_of_gt (by omega)
    rw [hemp, Finset.sum_empty, norm_zero]; exact hRHS_nn

private lemma comp_fixed_n_delta_inner_bound
    {ε_bc C_bc : ℝ} (hε_bc : 0 < ε_bc) (hC_bc : 0 < C_bc) (hBC : CompBC2Bound ε_bc C_bc)
    {M N x Q D t : ℝ} {H : ℕ} {a : ℤ} {c : ℕ → ℂ}
    (hN2 : 2 ≤ N) (hNM : N ≤ M) (hx_lo : M * N / 2 ≤ x) (hx_hi : x ≤ 4 * M * N)
    (hQ1 : 1 ≤ Q) (hQx : Q ≤ x) (hD1 : 1 ≤ D) (hDN : D < N) (hD3Q : D ^ (3 : ℕ) < Q)
    (hH1 : 1 ≤ H) (hHx : (H : ℝ) ≤ x ^ (2 : ℕ))
    (ha1 : 1 ≤ a.natAbs) (ha_hi : (a.natAbs : ℝ) ≤ x / 12)
    (ht_lo : 1 / 2 ≤ t) (ht_hi : t ≤ 5 / 2)
    (hc : ∀ q : ℕ, ‖c q‖ ≤ 1)
    {n₁ n₂ δ δ₁ δ₂ : ℕ}
    (hn1 : n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊) (hn2 : n₂ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊)
    (hd_le : (FouvryRadziwill.nGcd n₁ n₂ : ℝ) ≤ D)
    (hd1_le : (FouvryRadziwill.nSmooth n₁ n₂ : ℝ) ≤ D)
    (hδ : δ ∈ Finset.Icc 1 ⌊D⌋₊) (hδ1 : δ₁ ∈ Finset.Icc 1 ⌊D⌋₊) (hδ2 : δ₂ ∈ Finset.Icc 1 ⌊D⌋₊)
    (hv : compValidDelta n₁ n₂ δ δ₁ δ₂) :
    ‖∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
      ∑ k₁ ∈ Finset.Icc (compKMin Q (δ * δ₁)) (compKMax Q (δ * δ₁)),
        ∑ k₂ ∈ Finset.Icc (compKMin Q (δ * δ₂)) (compKMax Q (δ * δ₂)),
          compKTerm M Q a h t c n₁ n₂ δ δ₁ δ₂ k₁ k₂‖ ≤
      (16 * 128 * (96 : ℝ) ^ 3 * C_bc * (131200 : ℝ) ^ ε_bc * 8 * 5 * 262144) *
        (D ^ (16 : ℕ)) * ((Nat.log 2 H + 2 : ℕ) : ℝ) *
        (x ^ (10 * ε_bc)) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) *
        (1 / Q) * Real.sqrt (H : ℝ) * compBCBracket H N Q := by
  have hN_pos : 0 < N := by linarith only [hN2]
  have hM_pos : 0 < M := by linarith only [hN2, hNM]
  have hQ_pos : 0 < Q := by linarith only [hQ1]
  have hD_pos : 0 < D := by linarith only [hD1]
  have hNx : N ≤ x := comp_N_le_x hN2 hNM hx_lo
  have hx_pos : 0 < x := by linarith only [hN2, hNx]
  have hbr_nn : 0 ≤ compBCBracket H N Q := compBCBracket_nonneg hN_pos.le hQ_pos.le
  have hn1_pos : 1 ≤ n₁ := FouvryRadziwill.dyadic2_pos (by linarith only [hN2]) hn1
  have hδI := Finset.mem_Icc.mp hδ
  have hδ1I := Finset.mem_Icc.mp hδ1
  have hδ2I := Finset.mem_Icc.mp hδ2
  have hδ_pos : 1 ≤ δ := hδI.1
  have hδ1_pos : 1 ≤ δ₁ := hδ1I.1
  have hδ2_pos : 1 ≤ δ₂ := hδ2I.1
  have hδ_leD : (δ : ℝ) ≤ D :=
    (by exact_mod_cast hδI.2 : (δ : ℝ) ≤ (⌊D⌋₊ : ℝ)).trans (Nat.floor_le hD_pos.le)
  have hδ1_leD : (δ₁ : ℝ) ≤ D :=
    (by exact_mod_cast hδ1I.2 : (δ₁ : ℝ) ≤ (⌊D⌋₊ : ℝ)).trans (Nat.floor_le hD_pos.le)
  have hδ2_leD : (δ₂ : ℝ) ≤ D :=
    (by exact_mod_cast hδ2I.2 : (δ₂ : ℝ) ≤ (⌊D⌋₊ : ℝ)).trans (Nat.floor_le hD_pos.le)
  have hS1_pos : 1 ≤ δ * δ₁ := Nat.mul_pos hδ_pos hδ1_pos
  have hS2_pos : 1 ≤ δ * δ₂ := Nat.mul_pos hδ_pos hδ2_pos
  have hS1_lt : ((δ * δ₁ : ℕ) : ℝ) < Q := comp_delta_mul_lt_Q hD1 hD3Q hδ hδ1
  have hS2_lt : ((δ * δ₂ : ℕ) : ℝ) < Q := comp_delta_mul_lt_Q hD1 hD3Q hδ hδ2
  set γ := δ * δ₁ * δ₂
  set d := FouvryRadziwill.nGcd n₁ n₂
  set d₁ := FouvryRadziwill.nSmooth n₁ n₂
  set m : ℕ := γ * d * d₁
  have hγ_pos : 1 ≤ γ := Nat.mul_pos (Nat.mul_pos hδ_pos hδ1_pos) hδ2_pos
  have hm_pos : 0 < m :=
    Nat.mul_pos (Nat.mul_pos hγ_pos (FouvryRadziwill.nGcd_pos hn1_pos))
      (FouvryRadziwill.nSmooth_pos hn1_pos)
  set θ : ℝ := ((a : ℝ) / ((d * d₁ * FouvryRadziwill.nPrime1 n₁ n₂ : ℕ) : ℝ) - t * M) / (γ : ℝ)
  set j₀₁ : ℕ := Nat.log 2 (compKMin Q (δ * δ₁))
  set j₀₂ : ℕ := Nat.log 2 (compKMin Q (δ * δ₂))
  let G : ℕ → ℕ → ℤ → ℕ → ℕ → ℂ := fun r₁ r₂ h k₁ k₂ =>
    compCoreF Q a c n₁ n₂ δ δ₁ δ₂ r₁ r₂ h k₁ k₂ *
      BettinChandee.eC (θ * (h : ℝ) / ((k₁ : ℝ) * (k₂ : ℝ)))
  have hpt : ∀ h k₁ k₂,
      k₁ ∈ Finset.Icc (compKMin Q (δ * δ₁)) (compKMax Q (δ * δ₁)) →
      k₂ ∈ Finset.Icc (compKMin Q (δ * δ₂)) (compKMax Q (δ * δ₂)) →
      compKTerm M Q a h t c n₁ n₂ δ δ₁ δ₂ k₁ k₂ =
        ∑ r₁ ∈ Finset.range m, ∑ r₂ ∈ Finset.range m, G r₁ r₂ h k₁ k₂ := by
    intro h k₁ k₂ hk₁ hk₂
    have hk1_pos : 1 ≤ k₁ := (compKMin_pos Q (δ * δ₁)).trans (Finset.mem_Icc.mp hk₁).1
    have hk2_pos : 1 ≤ k₂ := (compKMin_pos Q (δ * δ₂)).trans (Finset.mem_Icc.mp hk₂).1
    rw [Finset.sum_eq_single (k₁ % m)]
    · rw [Finset.sum_eq_single (k₂ % m)]
      · dsimp only [G, compKTerm, compCoreF]
        by_cases hcnd :
            δ * δ₁ * k₁ ∈ compSet Q a ∧ δ * δ₂ * k₂ ∈ compSet Q a ∧
            Nat.Coprime k₁ δ ∧ Nat.Coprime k₂ δ ∧ Nat.Coprime k₁ k₂ ∧
            Nat.Coprime n₁ k₁ ∧ Nat.Coprime n₂ k₂
        · obtain ⟨hc1, hc2, hck1d, hck2d, hck12, hcn1k1, hcn2k2⟩ := hcnd
          rw [ite_eq_left_iff.mpr fun hx =>
                absurd ⟨hc1, hc2, hck1d, hck2d, hck12, hcn1k1, hcn2k2⟩ hx,
            ite_eq_left_iff.mpr fun hx =>
                absurd ⟨hc1, hc2, rfl, rfl, hck1d, hck2d, hck12, hcn1k1, hcn2k2⟩ hx]
          have hph := compWErr1Phase_eq_split (M := M) (t := t) (a := a) (h := h)
            (n₁ := n₁) (n₂ := n₂) (δ := δ) (δ₁ := δ₁) (δ₂ := δ₂)
            (k₁ := k₁) (k₂ := k₂) (r₁ := k₁ % m) (r₂ := k₂ % m)
            hn1_pos hδ_pos hδ1_pos hδ2_pos hk1_pos hk2_pos hv.1 hv.2.1 hv.2.2.1
            hck1d hck2d hck12 rfl rfl
          rw [hph]; ring
        · have hf2 : ¬ (δ * δ₁ * k₁ ∈ compSet Q a ∧ δ * δ₂ * k₂ ∈ compSet Q a ∧
              k₁ % m = k₁ % m ∧ k₂ % m = k₂ % m ∧
              Nat.Coprime k₁ δ ∧ Nat.Coprime k₂ δ ∧ Nat.Coprime k₁ k₂ ∧
              Nat.Coprime n₁ k₁ ∧ Nat.Coprime n₂ k₂) := by
            rintro ⟨a1, a2, _, _, a5, a6, a7, a8, a9⟩; exact hcnd ⟨a1, a2, a5, a6, a7, a8, a9⟩
          rw [ite_eq_right_iff.mpr fun hx => absurd hx hcnd,
            ite_eq_right_iff.mpr fun hx => absurd hx hf2, zero_mul]
      · intro r₂ _ hr2; dsimp only [G, compCoreF]
        have hnot2 : ¬ (δ * δ₁ * k₁ ∈ compSet Q a ∧ δ * δ₂ * k₂ ∈ compSet Q a ∧
            k₁ % (γ * d * d₁) = k₁ % m ∧ k₂ % (γ * d * d₁) = r₂ ∧
            Nat.Coprime k₁ δ ∧ Nat.Coprime k₂ δ ∧ Nat.Coprime k₁ k₂ ∧
            Nat.Coprime n₁ k₁ ∧ Nat.Coprime n₂ k₂) :=
          fun hx => hr2 hx.2.2.2.1.symm
        rw [ite_eq_right_iff.mpr fun hx => absurd hx hnot2, zero_mul]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.mod_lt k₂ hm_pos)) hnot
    · intro r₁ _ hr1; refine Finset.sum_eq_zero fun r₂ _ => ?_; dsimp only [G, compCoreF]
      have hnot1 : ¬ (δ * δ₁ * k₁ ∈ compSet Q a ∧ δ * δ₂ * k₂ ∈ compSet Q a ∧
          k₁ % (γ * d * d₁) = r₁ ∧ k₂ % (γ * d * d₁) = r₂ ∧
          Nat.Coprime k₁ δ ∧ Nat.Coprime k₂ δ ∧ Nat.Coprime k₁ k₂ ∧
          Nat.Coprime n₁ k₁ ∧ Nat.Coprime n₂ k₂) :=
        fun hx => hr1 hx.2.2.1.symm
      rw [ite_eq_right_iff.mpr fun hx => absurd hx hnot1, zero_mul]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.mod_lt k₁ hm_pos)) hnot
  have hres_split :
      ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
        ∑ k₁ ∈ Finset.Icc (compKMin Q (δ * δ₁)) (compKMax Q (δ * δ₁)),
          ∑ k₂ ∈ Finset.Icc (compKMin Q (δ * δ₂)) (compKMax Q (δ * δ₂)),
            compKTerm M Q a h t c n₁ n₂ δ δ₁ δ₂ k₁ k₂ =
      ∑ r₁ ∈ Finset.range m, ∑ r₂ ∈ Finset.range m,
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
          ∑ k₁ ∈ Finset.Icc (compKMin Q (δ * δ₁)) (compKMax Q (δ * δ₁)),
            ∑ k₂ ∈ Finset.Icc (compKMin Q (δ * δ₂)) (compKMax Q (δ * δ₂)), G r₁ r₂ h k₁ k₂ := by
    calc _ = ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
          ∑ k₁ ∈ Finset.Icc (compKMin Q (δ * δ₁)) (compKMax Q (δ * δ₁)),
            ∑ k₂ ∈ Finset.Icc (compKMin Q (δ * δ₂)) (compKMax Q (δ * δ₂)),
              ∑ r₁ ∈ Finset.range m, ∑ r₂ ∈ Finset.range m, G r₁ r₂ h k₁ k₂ :=
          Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun k₁ hk₁ =>
            Finset.sum_congr rfl fun k₂ hk₂ => hpt h k₁ k₂ hk₁ hk₂
      _ = ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
            ∑ k₁ ∈ Finset.Icc (compKMin Q (δ * δ₁)) (compKMax Q (δ * δ₁)),
              ∑ r₁ ∈ Finset.range m, ∑ r₂ ∈ Finset.range m,
                ∑ k₂ ∈ Finset.Icc (compKMin Q (δ * δ₂)) (compKMax Q (δ * δ₂)), G r₁ r₂ h k₁ k₂ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
            ∑ r₁ ∈ Finset.range m, ∑ r₂ ∈ Finset.range m,
              ∑ k₁ ∈ Finset.Icc (compKMin Q (δ * δ₁)) (compKMax Q (δ * δ₁)),
                ∑ k₂ ∈ Finset.Icc (compKMin Q (δ * δ₂)) (compKMax Q (δ * δ₂)), G r₁ r₂ h k₁ k₂ :=
          Finset.sum_congr rfl fun _ _ => by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  set B_blk : ℝ :=
    (128 * (96 : ℝ) ^ 3 * C_bc * (131200 : ℝ) ^ ε_bc * 8 * 5 * 262144) *
      (D ^ (6 : ℕ)) * (x ^ (10 * ε_bc)) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) *
      (1 / Q) * Real.sqrt (H : ℝ) * compBCBracket H N Q
  have hB_blk_nn : 0 ≤ B_blk := by positivity
  have hpair : ∀ r₁ ∈ Finset.range m, ∀ r₂ ∈ Finset.range m,
      ‖∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
        ∑ k₁ ∈ Finset.Icc (compKMin Q (δ * δ₁)) (compKMax Q (δ * δ₁)),
          ∑ k₂ ∈ Finset.Icc (compKMin Q (δ * δ₂)) (compKMax Q (δ * δ₂)), G r₁ r₂ h k₁ k₂‖ ≤
        16 * ((Nat.log 2 H + 2 : ℕ) : ℝ) * B_blk := by
    intro r₁ _ r₂ _
    have hdyad :
        ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
          ∑ k₁ ∈ Finset.Icc (compKMin Q (δ * δ₁)) (compKMax Q (δ * δ₁)),
            ∑ k₂ ∈ Finset.Icc (compKMin Q (δ * δ₂)) (compKMax Q (δ * δ₂)), G r₁ r₂ h k₁ k₂ =
        ∑ j_h ∈ Finset.range (Nat.log 2 H + 2), ∑ j₁ ∈ Finset.Icc j₀₁ (j₀₁ + 3),
          ∑ j₂ ∈ Finset.Icc j₀₂ (j₀₂ + 3), ∑ h ∈ compHBlock H j_h,
            ∑ k₁ ∈ Finset.Icc (compKLo Q (δ * δ₁) j₁) (compKHi Q (δ * δ₁) j₁),
              ∑ k₂ ∈ Finset.Icc (compKLo Q (δ * δ₂) j₂) (compKHi Q (δ * δ₂) j₂),
                G r₁ r₂ h k₁ k₂ := by
      rw [comp_signed_Icc_eq_biUnion_hBlock hH1, Finset.sum_biUnion (compHBlock_disjoint H)]
      refine Finset.sum_congr rfl fun j_h _ => ?_
      have hinner1 :
          ∑ h ∈ compHBlock H j_h,
            ∑ k₁ ∈ Finset.Icc (compKMin Q (δ * δ₁)) (compKMax Q (δ * δ₁)),
              ∑ k₂ ∈ Finset.Icc (compKMin Q (δ * δ₂)) (compKMax Q (δ * δ₂)), G r₁ r₂ h k₁ k₂ =
          ∑ h ∈ compHBlock H j_h, ∑ j₁ ∈ Finset.Icc j₀₁ (j₀₁ + 3),
            ∑ j₂ ∈ Finset.Icc j₀₂ (j₀₂ + 3),
              ∑ k₁ ∈ Finset.Icc (compKLo Q (δ * δ₁) j₁) (compKHi Q (δ * δ₁) j₁),
                ∑ k₂ ∈ Finset.Icc (compKLo Q (δ * δ₂) j₂) (compKHi Q (δ * δ₂) j₂),
                  G r₁ r₂ h k₁ k₂ := by
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [compKIcc_eq_biUnion hQ1 hS1_pos hS1_lt,
          Finset.sum_biUnion (compKBlock_disjoint Q (δ * δ₁) j₀₁)]
        refine Finset.sum_congr rfl fun j₁ _ => ?_
        have hk2_sp :
            ∑ k₁ ∈ Finset.Icc (compKLo Q (δ * δ₁) j₁) (compKHi Q (δ * δ₁) j₁),
              ∑ k₂ ∈ Finset.Icc (compKMin Q (δ * δ₂)) (compKMax Q (δ * δ₂)), G r₁ r₂ h k₁ k₂ =
            ∑ k₁ ∈ Finset.Icc (compKLo Q (δ * δ₁) j₁) (compKHi Q (δ * δ₁) j₁),
              ∑ j₂ ∈ Finset.Icc j₀₂ (j₀₂ + 3),
                ∑ k₂ ∈ Finset.Icc (compKLo Q (δ * δ₂) j₂) (compKHi Q (δ * δ₂) j₂),
                  G r₁ r₂ h k₁ k₂ :=
          Finset.sum_congr rfl fun k₁ _ => by
            rw [compKIcc_eq_biUnion hQ1 hS2_pos hS2_lt,
              Finset.sum_biUnion (compKBlock_disjoint Q (δ * δ₂) j₀₂)]
        rw [hk2_sp, Finset.sum_comm]
      rw [hinner1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hdyad]
    calc _ ≤ ∑ j_h ∈ Finset.range (Nat.log 2 H + 2), ∑ j₁ ∈ Finset.Icc j₀₁ (j₀₁ + 3),
          ∑ j₂ ∈ Finset.Icc j₀₂ (j₀₂ + 3),
            ‖∑ h ∈ compHBlock H j_h,
              ∑ k₁ ∈ Finset.Icc (compKLo Q (δ * δ₁) j₁) (compKHi Q (δ * δ₁) j₁),
                ∑ k₂ ∈ Finset.Icc (compKLo Q (δ * δ₂) j₂) (compKHi Q (δ * δ₂) j₂),
                  G r₁ r₂ h k₁ k₂‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
      _ ≤ ∑ _j_h ∈ Finset.range (Nat.log 2 H + 2), ∑ _j₁ ∈ Finset.Icc j₀₁ (j₀₁ + 3),
          ∑ _j₂ ∈ Finset.Icc j₀₂ (j₀₂ + 3), B_blk :=
          Finset.sum_le_sum fun j_h hjh => Finset.sum_le_sum fun j₁ hj₁ =>
            Finset.sum_le_sum fun j₂ hj₂ =>
              comp_fixed_n_delta_block_bound hε_bc hC_bc hBC hN2 hNM hx_lo hx_hi hQ1 hQx hD1 hDN
                hD3Q hH1 hHx ha1 ha_hi ht_lo ht_hi hc hn1 hn2 hd_le hd1_le hδ hδ1 hδ2 hv hjh hj₁ hj₂
      _ = 16 * ((Nat.log 2 H + 2 : ℕ) : ℝ) * B_blk := by
          have hc1 : (Finset.Icc j₀₁ (j₀₁ + 3)).card = 4 := by rw [Nat.card_Icc]; omega
          have hc2 : (Finset.Icc j₀₂ (j₀₂ + 3)).card = 4 := by rw [Nat.card_Icc]; omega
          simp only [Finset.sum_const, Finset.card_range, hc1, hc2, nsmul_eq_mul]; push_cast; ring
  have hm_le : (m : ℝ) ≤ D ^ (5 : ℕ) := by
    have hγ_le : (γ : ℝ) ≤ D ^ (3 : ℕ) := by
      have h1 : (δ : ℝ) * (δ₁ : ℝ) ≤ D * D :=
        mul_le_mul hδ_leD hδ1_leD (Nat.cast_nonneg _) hD_pos.le
      have h2 : ((δ : ℝ) * (δ₁ : ℝ)) * (δ₂ : ℝ) ≤ (D * D) * D :=
        mul_le_mul h1 hδ2_leD (Nat.cast_nonneg _) (by positivity)
      rw [show (γ : ℝ) = ((δ : ℝ) * (δ₁ : ℝ)) * (δ₂ : ℝ) by dsimp [γ]; push_cast; ring]
      linarith [show (D * D) * D = D ^ (3 : ℕ) by ring]
    have hdd1_le : (d : ℝ) * (d₁ : ℝ) ≤ D ^ (2 : ℕ) := by
      rw [sq]; exact mul_le_mul hd_le hd1_le (Nat.cast_nonneg _) hD_pos.le
    rw [show (m : ℝ) = (γ : ℝ) * ((d : ℝ) * (d₁ : ℝ)) by dsimp [m]; push_cast; ring]
    linarith [mul_le_mul hγ_le hdd1_le (by positivity) (by positivity),
      show D ^ (3 : ℕ) * D ^ (2 : ℕ) = D ^ (5 : ℕ) by ring]
  have hm2_le : ((m : ℝ) * (m : ℝ)) ≤ D ^ (10 : ℕ) := by
    linarith [mul_le_mul hm_le hm_le (Nat.cast_nonneg _) (by positivity),
      show D ^ (5 : ℕ) * D ^ (5 : ℕ) = D ^ (10 : ℕ) by ring]
  rw [hres_split]
  calc _ ≤ ∑ r₁ ∈ Finset.range m, ∑ r₂ ∈ Finset.range m,
          ‖∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
            ∑ k₁ ∈ Finset.Icc (compKMin Q (δ * δ₁)) (compKMax Q (δ * δ₁)),
              ∑ k₂ ∈ Finset.Icc (compKMin Q (δ * δ₂)) (compKMax Q (δ * δ₂)),
                G r₁ r₂ h k₁ k₂‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _r₁ ∈ Finset.range m, ∑ _r₂ ∈ Finset.range m,
          (16 * ((Nat.log 2 H + 2 : ℕ) : ℝ) * B_blk) :=
        Finset.sum_le_sum fun r₁ hr₁ => Finset.sum_le_sum fun r₂ hr₂ => hpair r₁ hr₁ r₂ hr₂
    _ = ((m : ℝ) * (m : ℝ)) * (16 * ((Nat.log 2 H + 2 : ℕ) : ℝ) * B_blk) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ ≤ D ^ (10 : ℕ) * (16 * ((Nat.log 2 H + 2 : ℕ) : ℝ) * B_blk) :=
        mul_le_mul_of_nonneg_right hm2_le (by positivity)
    _ = _ := by dsimp [B_blk]; ring

private lemma comp_log2_add_two_le_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C_log : ℝ, 0 < C_log ∧
      ∀ (x : ℝ) (H : ℕ), 2 ≤ x → 1 ≤ H → (H : ℝ) ≤ x ^ (2 : ℕ) →
        ((Nat.log 2 H + 2 : ℕ) : ℝ) ≤ C_log * x ^ δ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 / (Real.log 2 * δ) + 2, by positivity, fun x H hx hH hHx => ?_⟩
  have hx_pos : 0 < x := by linarith
  have h2log : (2 : ℝ) ^ (Nat.log 2 H) ≤ x ^ (2 : ℕ) := by
    have h1 : ((2 ^ Nat.log 2 H : ℕ) : ℝ) ≤ (H : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    push_cast at h1; linarith
  have hlog_le : (Nat.log 2 H : ℝ) * Real.log 2 ≤ 2 * Real.log x := by
    have h1 := Real.log_le_log (by positivity) h2log
    rw [Real.log_pow, Real.log_pow] at h1; simpa using h1
  have hlogx_le : Real.log x ≤ (1 / δ) * x ^ δ := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos δ)
    rw [Real.log_rpow hx_pos] at h1
    rw [one_div_mul_eq_div, le_div_iff₀ hδ]; linarith
  have hnatlog_le : (Nat.log 2 H : ℝ) ≤ (2 / (Real.log 2 * δ)) * x ^ δ := by
    have h1 : (Nat.log 2 H : ℝ) ≤ 2 * Real.log x / Real.log 2 := by
      rw [le_div_iff₀ hlog2_pos]; linarith
    have h2 : 2 * Real.log x / Real.log 2 ≤ 2 * ((1 / δ) * x ^ δ) / Real.log 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogx_le (by norm_num)) hlog2_pos.le
    have h3 : 2 * ((1 / δ) * x ^ δ) / Real.log 2 = (2 / (Real.log 2 * δ)) * x ^ δ := by
      field_simp [hlog2_pos.ne', hδ.ne']
    linarith
  have h1le : (1 : ℝ) ≤ x ^ δ := Real.one_le_rpow (by linarith) hδ.le
  push_cast; linarith

private lemma comp_divisor_pow_pair_bound (k : ℕ) (η : ℝ) (hk : 1 ≤ k) (hη : 0 < η) :
    ∃ C_d : ℝ, 0 < C_d ∧
      ∀ (N x : ℝ) (n₁ n₂ : ℕ), 2 ≤ N → N ≤ x →
        n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ → n₂ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊ →
        ((n₁.divisors.card : ℝ) ^ k) * ((n₂.divisors.card : ℝ) ^ k) ≤ C_d * x ^ (η / 4) := by
  set ε_div : ℝ := η / (8 * (k : ℝ))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨C₀, hC₀, hdiv⟩ := BettinChandee.divisor_bound ε_div (by positivity)
  refine ⟨C₀ ^ (2 * k) * (2 : ℝ) ^ (η / 4), by positivity, fun N x n₁ n₂ hN2 hNx hn1 hn2 => ?_⟩
  have hx_pos : 0 < x := by linarith
  have hsingle : ∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
      (n.divisors.card : ℝ) ^ k ≤ C₀ ^ k * (2 : ℝ) ^ (η / 8) * x ^ (η / 8) := by
    intro n hn
    have h1 : (n.divisors.card : ℝ) ^ k ≤ (C₀ * (n : ℝ) ^ ε_div) ^ k :=
      pow_le_pow_left₀ (Nat.cast_nonneg _)
        (hdiv n (FouvryRadziwill.dyadic2_pos (by linarith) hn)) k
    have hpow : ((n : ℝ) ^ ε_div) ^ k = (n : ℝ) ^ (η / 8) := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ε_div) k, ← Real.rpow_mul (Nat.cast_nonneg n)]
      congr 1; dsimp [ε_div]; field_simp [hk_pos.ne']
    have h2 : (n : ℝ) ^ (η / 8) ≤ (2 * x) ^ (η / 8) :=
      Real.rpow_le_rpow (Nat.cast_nonneg n)
        ((FouvryRadziwill.dyadic2_le (by linarith) hn).trans (by linarith)) (by linarith)
    rw [mul_pow, hpow] at h1; rw [Real.mul_rpow (by norm_num) hx_pos.le] at h2
    calc (n.divisors.card : ℝ) ^ k ≤ C₀ ^ k * (n : ℝ) ^ (η / 8) := h1
      _ ≤ C₀ ^ k * ((2 : ℝ) ^ (η / 8) * x ^ (η / 8)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = C₀ ^ k * (2 : ℝ) ^ (η / 8) * x ^ (η / 8) := by ring
  have hC : C₀ ^ k * C₀ ^ k = C₀ ^ (2 * k) := by rw [← pow_add, two_mul]
  have h2pow : (2 : ℝ) ^ (η / 8) * (2 : ℝ) ^ (η / 8) = (2 : ℝ) ^ (η / 4) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  have hxpow : x ^ (η / 8) * x ^ (η / 8) = x ^ (η / 4) := by
    rw [← Real.rpow_add hx_pos]; congr 1; ring
  calc ((n₁.divisors.card : ℝ) ^ k) * ((n₂.divisors.card : ℝ) ^ k)
      ≤ (C₀ ^ k * (2 : ℝ) ^ (η / 8) * x ^ (η / 8)) *
          (C₀ ^ k * (2 : ℝ) ^ (η / 8) * x ^ (η / 8)) :=
        mul_le_mul (hsingle n₁ hn1) (hsingle n₂ hn2) (by positivity) (by positivity)
    _ = (C₀ ^ k * C₀ ^ k) * ((2 : ℝ) ^ (η / 8) * (2 : ℝ) ^ (η / 8)) *
          (x ^ (η / 8) * x ^ (η / 8)) := by ring
    _ = C₀ ^ (2 * k) * (2 : ℝ) ^ (η / 4) * x ^ (η / 4) := by rw [hC, h2pow, hxpow]

theorem compWErr1Core_bettin_chandee_bound (k : ℕ) (η : ℝ) (hk : 1 ≤ k) (hη : 0 < η) :
    ∃ (C : ℝ) (E_D : ℕ), 0 < C ∧
    ∀ (M N x Q D : ℝ) (H : ℕ) (a : ℤ) (t : ℝ) (c β : ℕ → ℂ),
      2 ≤ N → N ≤ M → M * N / 2 ≤ x → x ≤ 4 * M * N →
      1 ≤ Q → Q ≤ x →
      1 ≤ D → D < N → D ^ (3 : ℕ) < Q →
      1 ≤ H → (H : ℝ) ≤ x ^ (2 : ℕ) →
      1 ≤ a.natAbs → (a.natAbs : ℝ) ≤ x / 12 →
      1 / 2 ≤ t → t ≤ 5 / 2 →
      (∀ q : ℕ, ‖c q‖ ≤ 1) →
      (∀ n ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ‖β n‖ ≤ ((n.divisors.card : ℝ) ^ k)) →
      ‖compWErr1Core M N Q D H a t c β‖ ≤
        C * (D ^ E_D) * (x ^ η) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) *
        (N ^ 2 / Q) * Real.sqrt (H : ℝ) *
        ((((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((7 : ℝ) / 20)) * ((N * Q) ^ ((1 : ℝ) / 4)) +
         (((H : ℝ) * N ^ 2 * Q ^ 2) ^ ((3 : ℝ) / 8)) * (((H : ℝ) * N * Q) ^ ((1 : ℝ) / 8))) := by
  set ε_bc : ℝ := η / 20
  have hε_bc : 0 < ε_bc := by positivity
  obtain ⟨C_bc, hC_bc, hBC⟩ := comp_bettin_chandee_part2 ε_bc hε_bc
  obtain ⟨C_log, hC_log, hLog⟩ := comp_log2_add_two_le_rpow hε_bc
  obtain ⟨C_d, hC_d, hDiv⟩ := comp_divisor_pow_pair_bound k η hk hη
  set C₀ : ℝ := 16 * 128 * (96 : ℝ) ^ 3 * C_bc * (131200 : ℝ) ^ ε_bc * 8 * 5 * 262144
  refine ⟨4 * C_d * C_log * C₀, 19, by positivity, ?_⟩
  intro M N x Q D H a t c β hN2 hNM hx_lo hx_hi hQ1 hQx hD1 hDN hD3Q hH1 hHx ha1 ha_hi
    ht_lo ht_hi hc hβ
  have hN_pos : 0 < N := by linarith only [hN2]
  have hM_pos : 0 < M := by linarith only [hN2, hNM]
  have hQ_pos : 0 < Q := by linarith only [hQ1]
  have hD_pos : 0 < D := by linarith only [hD1]
  have hNx : N ≤ x := comp_N_le_x hN2 hNM hx_lo
  have hx2 : 2 ≤ x := by linarith only [hN2, hNx]
  have hx_pos : 0 < x := by linarith only [hx2]
  have hbr_nn : 0 ≤ compBCBracket H N Q := compBCBracket_nonneg hN_pos.le hQ_pos.le
  set B_in : ℝ :=
    C₀ * (D ^ (16 : ℕ)) * ((Nat.log 2 H + 2 : ℕ) : ℝ) *
      (x ^ (10 * ε_bc)) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) *
      (1 / Q) * Real.sqrt (H : ℝ) * compBCBracket H N Q
  have hB_in_nn : 0 ≤ B_in := by positivity
  have hcard_D : ((Finset.Icc 1 ⌊D⌋₊).card : ℝ) ≤ D := by
    simp only [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le hD_pos.le
  have hqsum_bound : ∀ n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
      ∀ n₂ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₂ : ℕ =>
          (FouvryRadziwill.nGcd n₁ n₂ : ℝ) ≤ D ∧ (FouvryRadziwill.nSmooth n₁ n₂ : ℝ) ≤ D),
        ‖∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, compQTerm M Q D H a t c n₁ n₂ q₁ q₂‖ ≤
          D ^ (3 : ℕ) * B_in := by
    intro n₁ hn1 n₂ hn2f
    obtain ⟨hn2, hd_le, hd1_le⟩ := Finset.mem_filter.mp hn2f
    rw [comp_sum_q_eq_sum_delta_k hQ1 hD1]
    have hdelta_term : ∀ δ ∈ Finset.Icc 1 ⌊D⌋₊, ∀ δ₁ ∈ Finset.Icc 1 ⌊D⌋₊,
        ∀ δ₂ ∈ Finset.Icc 1 ⌊D⌋₊,
          ‖if compValidDelta n₁ n₂ δ δ₁ δ₂ then
            ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
              ∑ k₁ ∈ Finset.Icc (compKMin Q (δ * δ₁)) (compKMax Q (δ * δ₁)),
                ∑ k₂ ∈ Finset.Icc (compKMin Q (δ * δ₂)) (compKMax Q (δ * δ₂)),
                  compKTerm M Q a h t c n₁ n₂ δ δ₁ δ₂ k₁ k₂
           else 0‖ ≤ B_in := by
      intro δ hδ δ₁ hδ1 δ₂ hδ2
      split_ifs with hv
      · exact comp_fixed_n_delta_inner_bound hε_bc hC_bc hBC hN2 hNM hx_lo hx_hi hQ1 hQx
          hD1 hDN hD3Q hH1 hHx ha1 ha_hi ht_lo ht_hi hc hn1 hn2 hd_le hd1_le hδ hδ1 hδ2 hv
      · rw [norm_zero]; exact hB_in_nn
    calc _ ≤ ∑ δ ∈ Finset.Icc 1 ⌊D⌋₊, ∑ δ₁ ∈ Finset.Icc 1 ⌊D⌋₊, ∑ δ₂ ∈ Finset.Icc 1 ⌊D⌋₊,
            ‖if compValidDelta n₁ n₂ δ δ₁ δ₂ then
              ∑ h ∈ (Finset.Icc (-(H : ℤ)) (H : ℤ)).filter (fun h : ℤ => h ≠ 0),
                ∑ k₁ ∈ Finset.Icc (compKMin Q (δ * δ₁)) (compKMax Q (δ * δ₁)),
                  ∑ k₂ ∈ Finset.Icc (compKMin Q (δ * δ₂)) (compKMax Q (δ * δ₂)),
                    compKTerm M Q a h t c n₁ n₂ δ δ₁ δ₂ k₁ k₂
             else 0‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _))
      _ ≤ ∑ _δ ∈ Finset.Icc 1 ⌊D⌋₊, ∑ _δ₁ ∈ Finset.Icc 1 ⌊D⌋₊, ∑ _δ₂ ∈ Finset.Icc 1 ⌊D⌋₊, B_in :=
          Finset.sum_le_sum fun δ hδ => Finset.sum_le_sum fun δ₁ hδ1 =>
            Finset.sum_le_sum fun δ₂ hδ2 => hdelta_term δ hδ δ₁ hδ1 δ₂ hδ2
      _ = ((Finset.Icc 1 ⌊D⌋₊).card : ℝ) ^ (3 : ℕ) * B_in := by
          simp only [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ D ^ (3 : ℕ) * B_in :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_D 3) hB_in_nn
  have hterm : ∀ n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
      ∀ n₂ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₂ : ℕ =>
          (FouvryRadziwill.nGcd n₁ n₂ : ℝ) ≤ D ∧ (FouvryRadziwill.nSmooth n₁ n₂ : ℝ) ≤ D),
        ‖β n₁ * starRingEnd ℂ (β n₂) *
          ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, compQTerm M Q D H a t c n₁ n₂ q₁ q₂‖ ≤
          (C_d * x ^ (η / 4)) * (D ^ (3 : ℕ) * B_in) := by
    intro n₁ hn1 n₂ hn2f
    have hn2 := (Finset.mem_filter.mp hn2f).1
    rw [norm_mul, norm_mul, Complex.norm_conj]
    have hβprod : ‖β n₁‖ * ‖β n₂‖ ≤ C_d * x ^ (η / 4) :=
      (mul_le_mul (hβ n₁ hn1) (hβ n₂ hn2) (norm_nonneg _) (by positivity)).trans
        (hDiv N x n₁ n₂ hN2 hNx hn1 hn2)
    exact mul_le_mul hβprod (hqsum_bound n₁ hn1 n₂ hn2f) (norm_nonneg _) (by positivity)
  have hcard_n : ((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).card : ℝ) ≤ 2 * N :=
    FouvryRadziwill.dyadic2_card_le (by linarith)
  have hlog_bound : ((Nat.log 2 H + 2 : ℕ) : ℝ) ≤ C_log * x ^ ε_bc := hLog x H hx2 hH1 hHx
  have hx_exp : x ^ (η / 4) * (x ^ ε_bc * x ^ (10 * ε_bc)) ≤ x ^ η := by
    rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_; dsimp [ε_bc]; linarith
  change ‖compWErr1Core M N Q D H a t c β‖ ≤
    (4 * C_d * C_log * C₀) * (D ^ (19 : ℕ)) * (x ^ η) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) *
      (N ^ 2 / Q) * Real.sqrt (H : ℝ) * compBCBracket H N Q
  rw [compWErr1Core_eq_sum_n_q]
  calc _ ≤ ∑ n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          ∑ n₂ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₂ : ℕ =>
              (FouvryRadziwill.nGcd n₁ n₂ : ℝ) ≤ D ∧ (FouvryRadziwill.nSmooth n₁ n₂ : ℝ) ≤ D),
            ‖β n₁ * starRingEnd ℂ (β n₂) *
              ∑ q₁ ∈ compSet Q a, ∑ q₂ ∈ compSet Q a, compQTerm M Q D H a t c n₁ n₂ q₁ q₂‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          ∑ _n₂ ∈ (Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).filter (fun n₂ : ℕ =>
              (FouvryRadziwill.nGcd n₁ n₂ : ℝ) ≤ D ∧ (FouvryRadziwill.nSmooth n₁ n₂ : ℝ) ≤ D),
            ((C_d * x ^ (η / 4)) * (D ^ (3 : ℕ) * B_in)) :=
        Finset.sum_le_sum fun n₁ hn1 => Finset.sum_le_sum fun n₂ hn2 => hterm n₁ hn1 n₂ hn2
    _ ≤ ∑ _n₁ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊, ∑ _n₂ ∈ Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊,
          ((C_d * x ^ (η / 4)) * (D ^ (3 : ℕ) * B_in)) :=
        Finset.sum_le_sum fun _ _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    _ = ((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).card : ℝ) * ((Finset.Ioc ⌊N⌋₊ ⌊2 * N⌋₊).card : ℝ) *
          ((C_d * x ^ (η / 4)) * (D ^ (3 : ℕ) * B_in)) := by
        simp only [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 * N) * (2 * N) * ((C_d * x ^ (η / 4)) * (D ^ (3 : ℕ) * B_in)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hcard_n hcard_n (Nat.cast_nonneg _) (by linarith)) (by positivity)
    _ ≤ (2 * N) * (2 * N) * ((C_d * x ^ (η / 4)) * (D ^ (3 : ℕ) *
          (C₀ * (D ^ (16 : ℕ)) * (C_log * x ^ ε_bc) *
            (x ^ (10 * ε_bc)) * (1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) *
            (1 / Q) * Real.sqrt (H : ℝ) * compBCBracket H N Q))) := by
        refine mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity))
          (by positivity)
        dsimp [B_in]; gcongr
    _ = (4 * C_d * C_log * C₀) * (D ^ (19 : ℕ)) * (x ^ (η / 4) * (x ^ ε_bc * x ^ (10 * ε_bc))) *
          (1 + (H : ℝ) * M / Q ^ 2) ^ ((7 : ℝ) / 2) *
          (N ^ 2 / Q) * Real.sqrt (H : ℝ) * compBCBracket H N Q := by ring
    _ ≤ _ := by gcongr

end FouvryRadziwillComp
