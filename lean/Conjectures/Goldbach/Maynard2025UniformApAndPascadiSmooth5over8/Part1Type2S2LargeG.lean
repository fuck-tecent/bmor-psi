import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1Type2S2L0

/-!
`Part1Type2S2`: Stage-2 Cauchy–Schwarz, smoothing in `n₂`, 1D Poisson summation in `n₂`,
and large-`G` Schwartz decay bound for Part 1 Type II dispersion.

Provides:
1. `part1_type2_stage2_largeG_bound`: direct Schwartz-tail bound on `type2S1OscBlock` when
   `H_G = 1` and `8 * D * R^2 / M * T_trunc ≤ G`.
2. `part1_type2_stage2_bound`: Stage-2 Cauchy–Schwarz + 1D Poisson in `n₂` reducing
   `‖type2S1OscBlock‖^2` to `W₂(ℓ = 0)` (`type2_s2_l0_bound`), the `|ℓ| > L_G` tail, and
   `‖type2S2OscBlock‖` (passed to Stage 3).
-/

namespace MaynardPascadi.Part1Type2S2

open Finset Filter MeasureTheory Set Real Complex
open scoped ContDiff SchwartzMap FourierTransform BigOperators Classical
open Goldbach.Dyadic2k.HighModulus
open MaynardPascadi
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Stage1A
open MaynardPascadi.Part2Stage1B
open MaynardPascadi.Part1Type1
open MaynardPascadi.Part1Type2S1Core
open MaynardPascadi.Part1Type2S1

noncomputable section

/-! ### 1. Large-`G` Schwartz-decay bound (`H_G = 1`, `8 D R² T_trunc / M ≤ G`) -/

/-- When `H_G = 1` and `8 * D * R² * T_trunc / M ≤ G`, every frequency `h * M / W` in
`type2S1OscBlock` satisfies `|h * M / W| ≥ 2 * T_trunc`, giving immediate `T_trunc⁻¹ ^ K_dec` decay. -/
theorem part1_type2_stage2_largeG_bound (K_dec : ℕ) (hKdec : 2 ≤ K_dec) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {D R G : ℕ} {M N T_trunc : ℝ}
        {D_set N_set : Finset ℕ} {R_set : ℕ → Finset ℕ}
        {β : ℕ → ℂ} {a : ℕ → ℕ → ℤ} {c : ℕ → ℕ → ℂ},
        1 ≤ D → 1 ≤ R → 1 ≤ G → 1 ≤ M → 1 ≤ N → 1 ≤ T_trunc →
        8 * (D : ℝ) * (R : ℝ) ^ 2 / M * T_trunc ≤ (G : ℝ) →
        D_set ⊆ Finset.Icc D (2 * D) →
        (∀ d ∈ D_set, R_set d ⊆ (Finset.Icc R (2 * R)).filter (fun r : ℕ => Squarefree r ∧ d.Coprime r)) →
        (∀ d ∈ D_set, ∀ r ∈ R_set d, (a d r).natAbs.Coprime (d * r) ∧ ‖c d r‖ ≤ 1) →
        (∀ n ∈ N_set, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ ‖β n‖ ≤ 1) →
        ‖type2S1OscBlock D_set N_set R_set β a c M G 1‖ ≤
          C * M * (R : ℝ) * N ^ 2 * T_trunc⁻¹ ^ K_dec := by
  obtain ⟨C_tr, hC_tr, hdecK⟩ := schwartz_fourier_decay dispPhiS K_dec
  refine ⟨128 * C_tr, by positivity, ?_⟩
  intro D R G M N T_trunc D_set N_set R_set β a c hD hR hG hM hN hT hG_big hDsub hRsub hac hNset
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hGpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG
  have hMpos : (0 : ℝ) < M := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hDcard : (D_set.card : ℝ) ≤ 2 * (D : ℝ) := by
    have : D_set.card ≤ 2 * D := (Finset.card_le_card hDsub).trans (by rw [Nat.card_Icc]; omega)
    exact_mod_cast this
  have hNcard : (N_set.card : ℝ) ≤ 2 * N := by
    have hsub : N_set ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := fun n hn =>
      Finset.mem_Icc.mpr ⟨by have : (1 : ℝ) ≤ (n : ℝ) := hN.trans (hNset n hn).1; exact_mod_cast this,
        Nat.le_floor (hNset n hn).2.1⟩
    have hcN : N_set.card ≤ ⌊2 * N⌋₊ := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    exact (by exact_mod_cast hcN : (N_set.card : ℝ) ≤ (⌊2 * N⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  unfold type2S1OscBlock
  let term : ℕ → ℕ → ℕ → ℕ → ℂ := fun d g r₁ r₂ =>
    let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
    c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) *
      ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
        ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
            ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
          β n₁ * starRingEnd ℂ (β n₂) *
            ∑ h ∈ (Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ)).filter (· ≠ 0),
              𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
                (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                  type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                  type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h)
  change ‖∑ d ∈ D_set, ∑ g ∈ Finset.Ico G (2 * G), ∑ r₁ ∈ (R_set d).filter (fun r₁ => g ∣ r₁),
    ∑ r₂ ∈ (R_set d).filter (fun r₂ => Nat.gcd r₁ r₂ = g), term d g r₁ r₂‖ ≤ _
  refine (norm_sum_le _ _).trans ?_
  have hper_d : ∀ d ∈ D_set,
      ‖∑ g ∈ Finset.Ico G (2 * G), ∑ r₁ ∈ (R_set d).filter (fun r₁ => g ∣ r₁),
        ∑ r₂ ∈ (R_set d).filter (fun r₂ => Nat.gcd r₁ r₂ = g), term d g r₁ r₂‖ ≤
      64 * C_tr * M * (R : ℝ) * N ^ 2 / (D : ℝ) * T_trunc⁻¹ ^ K_dec := by
    intro d hd
    have hdI := Finset.mem_Icc.mp (hDsub hd)
    have hd1 : 1 ≤ d := by omega
    refine (norm_sum_le _ _).trans ?_
    have hper_g : ∀ g ∈ Finset.Ico G (2 * G),
        ‖∑ r₁ ∈ (R_set d).filter (fun r₁ => g ∣ r₁),
          ∑ r₂ ∈ (R_set d).filter (fun r₂ => Nat.gcd r₁ r₂ = g), term d g r₁ r₂‖ ≤
        64 * C_tr * M * (R : ℝ) * N ^ 2 / ((D : ℝ) * (G : ℝ)) * T_trunc⁻¹ ^ K_dec := by
      intro g hg
      have hgI := Finset.mem_Ico.mp hg
      have hg1 : 1 ≤ g := by omega
      have hgpos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg1
      refine (norm_sum_le _ _).trans ?_
      have hcard_rg : (((R_set d).filter (fun r => g ∣ r)).card : ℝ) ≤ 2 * (R : ℝ) / (g : ℝ) := by
        have hsub : (R_set d).filter (fun r => g ∣ r) ⊆ (Finset.Icc 1 (2 * R / g)).image (fun k => g * k) := by
          intro r hr
          obtain ⟨hrm, hgr⟩ := Finset.mem_filter.mp hr
          have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hrm)).1
          refine Finset.mem_image.mpr ⟨r / g, Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hgr) hg1,
            (Nat.le_div_iff_mul_le hg1).mpr (by rw [mul_comm, Nat.mul_div_cancel' hgr]; exact hrI.2)⟩,
            Nat.mul_div_cancel' hgr⟩
        have hc : ((R_set d).filter (fun r => g ∣ r)).card ≤ 2 * R / g :=
          (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel]))
        exact (by exact_mod_cast hc : _ ≤ ((2 * R / g : ℕ) : ℝ)).trans
          (by simpa [Nat.cast_mul] using (Nat.cast_div_le (m := 2 * R) (n := g) (α := ℝ)))
      have hper_r12 : ∀ r₁ ∈ (R_set d).filter (fun r₁ => g ∣ r₁),
          ∀ r₂ ∈ (R_set d).filter (fun r₂ => Nat.gcd r₁ r₂ = g),
          ‖term d g r₁ r₂‖ ≤
          8 * C_tr * M * (g : ℝ) * N ^ 2 / ((D : ℝ) * (R : ℝ) ^ 2) * T_trunc⁻¹ ^ K_dec := by
        intro r₁ hr₁ r₂ hr₂
        dsimp only [term]
        obtain ⟨hr1m, hgr1⟩ := Finset.mem_filter.mp hr₁
        obtain ⟨hr2m, hgcd⟩ := Finset.mem_filter.mp hr₂
        have hgr2 : g ∣ r₂ := hgcd ▸ Nat.gcd_dvd_right r₁ r₂
        have hr1I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hr1m)).1
        have hr2I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hr2m)).1
        set s₁ := r₁ / g; set s₂ := r₂ / g; set W := d * g * s₁ * s₂
        have hWg : W * g = d * r₁ * r₂ := by
          calc W * g = d * (g * s₁) * (g * s₂) := by dsimp only [W]; ring
            _ = d * r₁ * r₂ := by rw [Nat.mul_div_cancel' hgr1, Nat.mul_div_cancel' hgr2]
        have hW_lo : (D : ℝ) * (R : ℝ) ^ 2 / (g : ℝ) ≤ (W : ℝ) := by
          rw [div_le_iff₀ hgpos]
          have h1 : D * R * R ≤ W * g := by rw [hWg]; exact Nat.mul_le_mul (Nat.mul_le_mul hdI.1 hr1I.1) hr2I.1
          have hcast : ((D * R * R : ℕ) : ℝ) ≤ ((W * g : ℕ) : ℝ) := by exact_mod_cast h1
          have hL : (D : ℝ) * (R : ℝ) ^ 2 = ((D * R * R : ℕ) : ℝ) := by push_cast; ring
          have hR' : (W : ℝ) * (g : ℝ) = ((W * g : ℕ) : ℝ) := by push_cast; ring
          linarith only [hcast, hL, hR']
        have hW_hi : (W : ℝ) ≤ 8 * (D : ℝ) * (R : ℝ) ^ 2 / (G : ℝ) := by
          have h1 : W * g ≤ (2 * D) * (2 * R) * (2 * R) := by
            rw [hWg]; exact Nat.mul_le_mul (Nat.mul_le_mul hdI.2 hr1I.2) hr2I.2
          have h2 : W * G ≤ W * g := Nat.mul_le_mul_left W hgI.1
          have hcast : ((W * G : ℕ) : ℝ) ≤ (((2 * D) * (2 * R) * (2 * R) : ℕ) : ℝ) := by
            exact_mod_cast (h2.trans h1)
          rw [le_div_iff₀ hGpos]
          have hL : (W : ℝ) * (G : ℝ) = ((W * G : ℕ) : ℝ) := by push_cast; ring
          have hR' : 8 * (D : ℝ) * (R : ℝ) ^ 2 = (((2 * D) * (2 * R) * (2 * R) : ℕ) : ℝ) := by push_cast; ring
          linarith only [hcast, hL, hR']
        have hWpos : (0 : ℝ) < (W : ℝ) := lt_of_lt_of_le (by positivity) hW_lo
        have hM_div_W_ge : T_trunc ≤ M / (W : ℝ) := by
          rw [le_div_iff₀ hWpos]
          have h1 := mul_le_mul_of_nonneg_left hW_hi (by positivity : 0 ≤ T_trunc)
          have h2 : T_trunc * (8 * (D : ℝ) * (R : ℝ) ^ 2 / (G : ℝ)) ≤ M := by
            have h3 := mul_le_mul_of_nonneg_left hG_big (by positivity : 0 ≤ M / (G : ℝ))
            have hL : M / (G : ℝ) * (8 * (D : ℝ) * (R : ℝ) ^ 2 / M * T_trunc) =
                T_trunc * (8 * (D : ℝ) * (R : ℝ) ^ 2 / (G : ℝ)) := by field_simp [hMpos.ne', hGpos.ne']
            have hR' : M / (G : ℝ) * (G : ℝ) = M := div_mul_cancel₀ M hGpos.ne'
            linarith only [h3, hL, hR']
          exact h1.trans h2
        rw [norm_mul, norm_mul, norm_mul, starRingEnd_apply, norm_star, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ M / (W : ℝ))]
        have hc12 : ‖c d r₁‖ * ‖c d r₂‖ ≤ 1 :=
          (mul_le_mul (hac d hd r₁ hr1m).2 (hac d hd r₂ hr2m).2 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
        have hMW_le : M / (W : ℝ) ≤ M * (g : ℝ) / ((D : ℝ) * (R : ℝ) ^ 2) := by
          calc M / (W : ℝ) ≤ M / ((D : ℝ) * (R : ℝ) ^ 2 / (g : ℝ)) :=
                div_le_div_of_nonneg_left hMpos.le (by positivity) hW_lo
            _ = M * (g : ℝ) / ((D : ℝ) * (R : ℝ) ^ 2) := by rw [div_div_eq_mul_div]
        have hsum_h : ∀ n₁ n₂,
            ‖∑ h ∈ (Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ)).filter (· ≠ 0),
              𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
                (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                  type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                  type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h)‖ ≤ 2 * C_tr * T_trunc⁻¹ ^ K_dec := fun n₁ n₂ => by
          refine (norm_sum_le _ _).trans ?_
          have hpt : ∀ h ∈ (Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ)).filter (· ≠ 0),
              ‖𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
                (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                  type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                  type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h)‖ ≤ C_tr * T_trunc⁻¹ ^ K_dec := fun h hh => by
            have hh0 : h ≠ 0 := (Finset.mem_filter.mp hh).2
            have habs_h : (1 : ℝ) ≤ |(h : ℝ)| := by
              have : 1 ≤ h.natAbs := Int.natAbs_pos.mpr hh0
              have hc : (h.natAbs : ℝ) = |(h : ℝ)| := by rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
              rw [← hc]; exact_mod_cast this
            have hξ_ge : T_trunc ≤ |(h : ℝ) * M / (W : ℝ)| := by
              rw [abs_div, abs_mul, abs_of_pos hMpos, abs_of_pos hWpos]
              calc T_trunc = 1 * T_trunc := (one_mul _).symm
                _ ≤ |(h : ℝ)| * (M / (W : ℝ)) := mul_le_mul habs_h hM_div_W_ge (by positivity) (by positivity)
                _ = |(h : ℝ)| * M / (W : ℝ) := by ring
            rw [norm_mul, norm_mul, norm_mul]
            have hph : ‖type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h‖ * ‖type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h‖ *
                ‖type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h‖ ≤ 1 := by
              have h1 := mul_le_mul (norm_type2PhaseDG_le d g s₁ s₂ n₁ (a d r₁) h)
                (norm_type2PhaseS1_le d g s₁ s₂ n₁ (a d r₁) h) (norm_nonneg _) zero_le_one
              exact (mul_le_mul (h1.trans_eq (mul_one 1)) (norm_type2PhaseS2_le d g s₁ s₂ n₂ (a d r₂) h)
                (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
            have hF : ‖𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ))‖ ≤ C_tr * T_trunc⁻¹ ^ K_dec := by
              calc ‖𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ))‖
                  ≤ C_tr / (1 + |(h : ℝ) * M / (W : ℝ)|) ^ K_dec := hdecK _
                _ ≤ C_tr / T_trunc ^ K_dec :=
                    div_le_div_of_nonneg_left hC_tr.le (by positivity)
                      (pow_le_pow_left₀ (by positivity) (by linarith) K_dec)
                _ = C_tr * T_trunc⁻¹ ^ K_dec := by rw [inv_pow, div_eq_mul_inv]
            exact (mul_le_mul hF hph (by positivity) (by positivity)).trans_eq (mul_one _)
          have hcard_h : (((Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ)).filter (· ≠ 0)).card : ℝ) ≤ 2 := by
            have hsub : (Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ)).filter (· ≠ 0) ⊆ {(-1 : ℤ), 1} := by
              intro h hh
              obtain ⟨hI, h0⟩ := Finset.mem_filter.mp hh
              have := Finset.mem_Icc.mp hI
              simp only [Finset.mem_insert, Finset.mem_singleton]; omega
            have hc : ((Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ)).filter (· ≠ 0)).card ≤ 2 :=
              (Finset.card_le_card hsub).trans (by decide)
            exact_mod_cast hc
          calc _ ≤ ∑ _h ∈ (Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ)).filter (· ≠ 0), (C_tr * T_trunc⁻¹ ^ K_dec) :=
                Finset.sum_le_sum hpt
            _ = (((Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ)).filter (· ≠ 0)).card : ℝ) * (C_tr * T_trunc⁻¹ ^ K_dec) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 2 * (C_tr * T_trunc⁻¹ ^ K_dec) := mul_le_mul_of_nonneg_right hcard_h (by positivity)
            _ = 2 * C_tr * T_trunc⁻¹ ^ K_dec := by ring
        have hsum_nn : ‖∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
              ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                β n₁ * starRingEnd ℂ (β n₂) *
                  ∑ h ∈ (Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ)).filter (· ≠ 0),
                    𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
                      (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                        type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                        type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h)‖ ≤
            8 * C_tr * N ^ 2 * T_trunc⁻¹ ^ K_dec := by
          refine (norm_sum_le _ _).trans ?_
          have h1 : ∀ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
              ‖∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                β n₁ * starRingEnd ℂ (β n₂) *
                  ∑ h ∈ (Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ)).filter (· ≠ 0),
                    𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
                      (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                        type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                        type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h)‖ ≤
              (2 * N) * (2 * C_tr * T_trunc⁻¹ ^ K_dec) := fun n₁ hn₁ => by
            refine (norm_sum_le _ _).trans ?_
            calc _ ≤ ∑ _n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                    ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                    (2 * C_tr * T_trunc⁻¹ ^ K_dec) := by
                  refine Finset.sum_le_sum fun n₂ hn₂ => ?_
                  rw [norm_mul, norm_mul, starRingEnd_apply, norm_star]
                  have hβ12 : ‖β n₁‖ * ‖β n₂‖ ≤ 1 :=
                    (mul_le_mul (hNset n₁ (Finset.mem_filter.mp hn₁).1).2.2
                      (hNset n₂ (Finset.mem_filter.mp hn₂).1).2.2 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
                  exact (mul_le_mul hβ12 (hsum_h n₁ n₂) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
              _ = ((N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                    ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ)))).card : ℝ) *
                    (2 * C_tr * T_trunc⁻¹ ^ K_dec) := by rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (2 * N) * (2 * C_tr * T_trunc⁻¹ ^ K_dec) := mul_le_mul_of_nonneg_right
                  ((by exact_mod_cast Finset.card_filter_le _ _ : _ ≤ (N_set.card : ℝ)).trans hNcard) (by positivity)
          calc _ ≤ ∑ _n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                  ((2 * N) * (2 * C_tr * T_trunc⁻¹ ^ K_dec)) := Finset.sum_le_sum h1
            _ = ((N_set.filter (fun n : ℕ => n.Coprime (d * r₁))).card : ℝ) *
                  ((2 * N) * (2 * C_tr * T_trunc⁻¹ ^ K_dec)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 * N) * ((2 * N) * (2 * C_tr * T_trunc⁻¹ ^ K_dec)) := mul_le_mul_of_nonneg_right
                ((by exact_mod_cast Finset.card_filter_le _ _ : _ ≤ (N_set.card : ℝ)).trans hNcard) (by positivity)
            _ = 8 * C_tr * N ^ 2 * T_trunc⁻¹ ^ K_dec := by ring
        calc ‖c d r₁‖ * ‖c d r₂‖ * (M / (W : ℝ)) * _
            ≤ 1 * (M * (g : ℝ) / ((D : ℝ) * (R : ℝ) ^ 2)) * (8 * C_tr * N ^ 2 * T_trunc⁻¹ ^ K_dec) :=
              mul_le_mul (mul_le_mul hc12 hMW_le (by positivity) zero_le_one) hsum_nn (norm_nonneg _) (by positivity)
          _ = 8 * C_tr * M * (g : ℝ) * N ^ 2 / ((D : ℝ) * (R : ℝ) ^ 2) * T_trunc⁻¹ ^ K_dec := by ring
      have hper_r1 : ∀ r₁ ∈ (R_set d).filter (fun r₁ => g ∣ r₁),
          ‖∑ r₂ ∈ (R_set d).filter (fun r₂ => Nat.gcd r₁ r₂ = g), term d g r₁ r₂‖ ≤
          16 * C_tr * M * N ^ 2 / ((D : ℝ) * (R : ℝ)) * T_trunc⁻¹ ^ K_dec := fun r₁ hr₁ => by
        refine (norm_sum_le _ _).trans ?_
        have hsub : (R_set d).filter (fun r₂ => Nat.gcd r₁ r₂ = g) ⊆ (R_set d).filter (fun r => g ∣ r) :=
          fun r₂ hr₂ => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr₂).1,
            (Finset.mem_filter.mp hr₂).2 ▸ Nat.gcd_dvd_right r₁ r₂⟩
        have hc2 : (((R_set d).filter (fun r₂ => Nat.gcd r₁ r₂ = g)).card : ℝ) ≤ 2 * (R : ℝ) / (g : ℝ) :=
          (by exact_mod_cast Finset.card_le_card hsub : _ ≤ (((R_set d).filter (fun r => g ∣ r)).card : ℝ)).trans hcard_rg
        calc _ ≤ ∑ _r₂ ∈ (R_set d).filter (fun r₂ => Nat.gcd r₁ r₂ = g),
                (8 * C_tr * M * (g : ℝ) * N ^ 2 / ((D : ℝ) * (R : ℝ) ^ 2) * T_trunc⁻¹ ^ K_dec) :=
              Finset.sum_le_sum (hper_r12 r₁ hr₁)
          _ = (((R_set d).filter (fun r₂ => Nat.gcd r₁ r₂ = g)).card : ℝ) *
                (8 * C_tr * M * (g : ℝ) * N ^ 2 / ((D : ℝ) * (R : ℝ) ^ 2) * T_trunc⁻¹ ^ K_dec) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (R : ℝ) / (g : ℝ)) *
                (8 * C_tr * M * (g : ℝ) * N ^ 2 / ((D : ℝ) * (R : ℝ) ^ 2) * T_trunc⁻¹ ^ K_dec) :=
              mul_le_mul_of_nonneg_right hc2 (by positivity)
          _ = 16 * C_tr * M * N ^ 2 / ((D : ℝ) * (R : ℝ)) * T_trunc⁻¹ ^ K_dec := by
              field_simp [hDpos.ne', hRpos.ne', hgpos.ne']; ring
      have hg_ge : (G : ℝ) ≤ (g : ℝ) := by exact_mod_cast hgI.1
      calc _ ≤ ∑ _r₁ ∈ (R_set d).filter (fun r₁ => g ∣ r₁),
              (16 * C_tr * M * N ^ 2 / ((D : ℝ) * (R : ℝ)) * T_trunc⁻¹ ^ K_dec) := Finset.sum_le_sum hper_r1
        _ = (((R_set d).filter (fun r₁ => g ∣ r₁)).card : ℝ) *
              (16 * C_tr * M * N ^ 2 / ((D : ℝ) * (R : ℝ)) * T_trunc⁻¹ ^ K_dec) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (R : ℝ) / (g : ℝ)) * (16 * C_tr * M * N ^ 2 / ((D : ℝ) * (R : ℝ)) * T_trunc⁻¹ ^ K_dec) :=
            mul_le_mul_of_nonneg_right hcard_rg (by positivity)
        _ = 32 * C_tr * M * N ^ 2 / ((D : ℝ) * (g : ℝ)) * T_trunc⁻¹ ^ K_dec := by
            field_simp [hDpos.ne', hRpos.ne', hgpos.ne']; ring
        _ ≤ 32 * C_tr * M * N ^ 2 / ((D : ℝ) * (G : ℝ)) * T_trunc⁻¹ ^ K_dec :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_left (by positivity) (by positivity)
                (mul_le_mul_of_nonneg_left hg_ge hDpos.le)) (by positivity)
        _ ≤ 64 * C_tr * M * (R : ℝ) * N ^ 2 / ((D : ℝ) * (G : ℝ)) * T_trunc⁻¹ ^ K_dec := by
            have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
            have h1 : 32 * C_tr * M * N ^ 2 / ((D : ℝ) * (G : ℝ)) * T_trunc⁻¹ ^ K_dec ≤
                32 * C_tr * M * (R : ℝ) * N ^ 2 / ((D : ℝ) * (G : ℝ)) * T_trunc⁻¹ ^ K_dec := by
              have hL : 32 * C_tr * M * N ^ 2 / ((D : ℝ) * (G : ℝ)) * T_trunc⁻¹ ^ K_dec =
                  (32 * C_tr * M * N ^ 2 / ((D : ℝ) * (G : ℝ)) * T_trunc⁻¹ ^ K_dec) * 1 := by ring
              have hR' : 32 * C_tr * M * (R : ℝ) * N ^ 2 / ((D : ℝ) * (G : ℝ)) * T_trunc⁻¹ ^ K_dec =
                  (32 * C_tr * M * N ^ 2 / ((D : ℝ) * (G : ℝ)) * T_trunc⁻¹ ^ K_dec) * (R : ℝ) := by ring
              rw [hL, hR']; exact mul_le_mul_of_nonneg_left hR1 (by positivity)
            have hnn : 0 ≤ 32 * C_tr * M * (R : ℝ) * N ^ 2 / ((D : ℝ) * (G : ℝ)) * T_trunc⁻¹ ^ K_dec := by positivity
            have h2 : 64 * C_tr * M * (R : ℝ) * N ^ 2 / ((D : ℝ) * (G : ℝ)) * T_trunc⁻¹ ^ K_dec =
                2 * (32 * C_tr * M * (R : ℝ) * N ^ 2 / ((D : ℝ) * (G : ℝ)) * T_trunc⁻¹ ^ K_dec) := by ring
            linarith only [h1, hnn, h2]
    have hGcard : ((Finset.Ico G (2 * G)).card : ℝ) = (G : ℝ) := by
      have : (Finset.Ico G (2 * G)).card = G := by rw [Nat.card_Ico]; omega
      exact_mod_cast this
    calc _ ≤ ∑ _g ∈ Finset.Ico G (2 * G),
            (64 * C_tr * M * (R : ℝ) * N ^ 2 / ((D : ℝ) * (G : ℝ)) * T_trunc⁻¹ ^ K_dec) := Finset.sum_le_sum hper_g
      _ = (G : ℝ) * (64 * C_tr * M * (R : ℝ) * N ^ 2 / ((D : ℝ) * (G : ℝ)) * T_trunc⁻¹ ^ K_dec) := by
          rw [Finset.sum_const, nsmul_eq_mul, hGcard]
      _ = 64 * C_tr * M * (R : ℝ) * N ^ 2 / (D : ℝ) * T_trunc⁻¹ ^ K_dec := by
          field_simp [hDpos.ne', hGpos.ne']
  calc _ ≤ ∑ _d ∈ D_set, (64 * C_tr * M * (R : ℝ) * N ^ 2 / (D : ℝ) * T_trunc⁻¹ ^ K_dec) := Finset.sum_le_sum hper_d
    _ = (D_set.card : ℝ) * (64 * C_tr * M * (R : ℝ) * N ^ 2 / (D : ℝ) * T_trunc⁻¹ ^ K_dec) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * (D : ℝ)) * (64 * C_tr * M * (R : ℝ) * N ^ 2 / (D : ℝ) * T_trunc⁻¹ ^ K_dec) :=
        mul_le_mul_of_nonneg_right hDcard (by positivity)
    _ = 128 * C_tr * M * (R : ℝ) * N ^ 2 * T_trunc⁻¹ ^ K_dec := by field_simp [hDpos.ne']; ring


end

end MaynardPascadi.Part1Type2S2
