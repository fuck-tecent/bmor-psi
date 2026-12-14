import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1Type2S1H0

/-!
`Part1Type2S1`: Stage-1 dispersion for Part 1 Type II (uniform in `a(d, r)`).

Combines Stage-1 Cauchy-Schwarz over `(d, m) ∈ D_set ×ˢ M_set`, exact main-term
cancellation of `M₀`, the `S₃`/`S₂`/`h = 0` bounds from `Part1Type2S1Aux`/`Part1Type2S1H0`,
and the Fourier tail bound `type2S1_tail_err` into `part1_type2_stage1_bound`.
-/

namespace MaynardPascadi.Part1Type2S1

open Finset Filter MeasureTheory Set Real Complex
open scoped ContDiff SchwartzMap FourierTransform BigOperators Classical
open Goldbach.Dyadic2k.HighModulus
open MaynardPascadi
open MaynardPascadi.Smooth
open MaynardPascadi.Part2Stage1A
open MaynardPascadi.Part2Stage1B
open MaynardPascadi.Part1Type1
open MaynardPascadi.Part1Type2S1Core

noncomputable section

/-- Stage-1 Fourier tail truncation bound `‖type2S1Sum1 - type2S1H0 - ∑_j type2S1OscBlock‖`. -/
theorem type2S1_tail_err {K_dec : ℕ} (hKdec : 2 ≤ K_dec) {C_tr : ℝ} (hC_tr : 0 < C_tr)
    (hdecK : ∀ ξ : ℝ, ‖𝓕 (dispPhiS : ℝ → ℂ) ξ‖ ≤ C_tr / (1 + |ξ|) ^ K_dec)
    {D R : ℕ} {M N T_trunc : ℝ} {D_set N_set : Finset ℕ} {R_set : ℕ → Finset ℕ}
    {β : ℕ → ℂ} {a : ℕ → ℕ → ℤ} {c : ℕ → ℕ → ℂ} {H_of : ℕ → ℕ}
    (hD : 1 ≤ D) (hR : 1 ≤ R) (hM : 1 ≤ M) (hN : 1 ≤ N) (hT : 1 ≤ T_trunc)
    (hDsub : D_set ⊆ Finset.Icc D (2 * D))
    (hRsub : ∀ d ∈ D_set, R_set d ⊆ (Finset.Icc R (2 * R)).filter (fun r : ℕ => Squarefree r ∧ d.Coprime r))
    (hac : ∀ d ∈ D_set, ∀ r ∈ R_set d, (a d r).natAbs.Coprime (d * r) ∧ ‖c d r‖ ≤ 1)
    (hNset : ∀ n ∈ N_set, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ ‖β n‖ ≤ 1)
    (hHof : ∀ j ∈ Finset.range (Nat.log 2 (2 * R) + 1),
      1 ≤ H_of j ∧ 8 * (D : ℝ) * (R : ℝ) ^ 2 / (((2 ^ j : ℕ) : ℝ) * M) * T_trunc ≤ (H_of j : ℝ)) :
    ‖type2S1Sum1 D_set N_set R_set β a c M ⌈3 * M⌉₊ -
      type2S1H0 D_set N_set R_set β a c M -
      ∑ j ∈ Finset.range (Nat.log 2 (2 * R) + 1),
        type2S1OscBlock D_set N_set R_set β a c M (2 ^ j) (H_of j)‖ ≤
      64 * C_tr * (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) := by
  set M_cap : ℕ := ⌈3 * M⌉₊
  set J_R : ℕ := Nat.log 2 (2 * R) + 1
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hMpos : (0 : ℝ) < M := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hDcard : (D_set.card : ℝ) ≤ 2 * (D : ℝ) := by
    have : D_set.card ≤ 2 * D := (Finset.card_le_card hDsub).trans (by rw [Nat.card_Icc]; omega)
    exact_mod_cast this
  have hRcard : ∀ d ∈ D_set, ((R_set d).card : ℝ) ≤ 2 * (R : ℝ) := fun d hd => by
    have : (R_set d).card ≤ 2 * R :=
      (Finset.card_le_card ((hRsub d hd).trans (Finset.filter_subset _ _))).trans (by rw [Nat.card_Icc]; omega)
    exact_mod_cast this
  have hNcard : (N_set.card : ℝ) ≤ 2 * N := by
    have hsub : N_set ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := fun n hn =>
      Finset.mem_Icc.mpr ⟨by have : (1 : ℝ) ≤ (n : ℝ) := hN.trans (hNset n hn).1; exact_mod_cast this,
        Nat.le_floor (hNset n hn).2.1⟩
    have hcN : N_set.card ≤ ⌊2 * N⌋₊ := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    exact (by exact_mod_cast hcN : (N_set.card : ℝ) ≤ (⌊2 * N⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  have hgoal : ‖type2S1Sum1 D_set N_set R_set β a c M M_cap -
      type2S1H0 D_set N_set R_set β a c M -
      ∑ j ∈ Finset.range J_R, type2S1OscBlock D_set N_set R_set β a c M (2 ^ j) (H_of j)‖ ≤
      64 * C_tr * (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) := by
    -- Express `∑ j ∈ range J_R, type2S1OscBlock` as `∑ d, ∑ r₁, ∑ r₂` with `H_of (Nat.log 2 (gcd r₁ r₂))`!
    have hosc_rew : (∑ j ∈ Finset.range J_R, type2S1OscBlock D_set N_set R_set β a c M (2 ^ j) (H_of j)) =
        ∑ d ∈ D_set, ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
          let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
          let H_g := H_of (Nat.log 2 g)
          c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) *
            ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
              ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                β n₁ * starRingEnd ℂ (β n₂) *
                  ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (· ≠ 0),
                    𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
                      (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                        type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                        type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h) := by
      unfold type2S1OscBlock
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d hd => ?_
      -- Pairwise disjoint `Ico (2^j) (2^(j+1))` cover `Icc 1 (2 * R)`!
      have hdisj : Set.PairwiseDisjoint (Finset.range J_R : Set ℕ) (fun j => Finset.Ico (2 ^ j) (2 * 2 ^ j)) := by
        intro i _ j _ hij; rw [Function.onFun, Finset.disjoint_left]; intro g hgi hgj
        obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hgi; obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hgj
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have : 2 * 2 ^ i ≤ 2 ^ j := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hlt
          omega
        · have : 2 * 2 ^ j ≤ 2 ^ i := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hgt
          omega
      have hlog_eq : ∀ j ∈ Finset.range J_R, ∀ g ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j), Nat.log 2 g = j := by
        intro j _ g hg; obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hg
        exact Nat.log_eq_of_pow_le_of_lt_pow h1 (by rwa [pow_succ'])
      calc ∑ j ∈ Finset.range J_R, ∑ g ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j), _
          = ∑ j ∈ Finset.range J_R, ∑ g ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j),
              ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => g ∣ r₁),
                ∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => Nat.gcd r₁ r₂ = g),
                  let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
                  let H_g := H_of (Nat.log 2 g)
                  c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) *
                    ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                      ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                          ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                        β n₁ * starRingEnd ℂ (β n₂) *
                          ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (· ≠ 0),
                            𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
                              (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                                type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                                type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h) :=
            Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun g hg => by rw [hlog_eq j hj g hg]
        _ = ∑ g ∈ (Finset.range J_R).biUnion (fun j => Finset.Ico (2 ^ j) (2 * 2 ^ j)),
              ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => g ∣ r₁),
                ∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => Nat.gcd r₁ r₂ = g), _ :=
            (Finset.sum_biUnion hdisj).symm
        _ = ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d, _ := by
            have hbi : (Finset.range J_R).biUnion (fun j => Finset.Ico (2 ^ j) (2 * 2 ^ j)) =
                Finset.Ico 1 (2 ^ J_R) := by
              ext g; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico]
              constructor
              · rintro ⟨j, hj, h1, h2⟩
                have h2j : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by norm_num)
                have hlt : 2 * 2 ^ j ≤ 2 ^ J_R := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hj
                omega
              · rintro ⟨h1, h2⟩
                refine ⟨Nat.log 2 g, ?_, Nat.pow_log_le_self 2 (by omega), ?_⟩
                · exact Nat.log_lt_of_lt_pow (by omega) h2
                · rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by norm_num) g
            rw [hbi]
            have hswap_g : (∑ g ∈ Finset.Ico 1 (2 ^ J_R),
                  ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => g ∣ r₁),
                    ∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => Nat.gcd r₁ r₂ = g),
                      let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
                      let H_g := H_of (Nat.log 2 g)
                      c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) *
                        ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                          ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                              ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                            β n₁ * starRingEnd ℂ (β n₂) *
                              ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (· ≠ 0),
                                𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
                                  (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                                    type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                                    type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h)) =
                ∑ r₁ ∈ R_set d, ∑ g ∈ Finset.Ico 1 (2 ^ J_R),
                  ∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => Nat.gcd r₁ r₂ = g),
                    let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
                    let H_g := H_of (Nat.log 2 g)
                    c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) *
                      ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                        ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                            ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                          β n₁ * starRingEnd ℂ (β n₂) *
                            ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (· ≠ 0),
                              𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
                                (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                                  type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                                  type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h) := by
              have h1 : ∀ g ∈ Finset.Ico 1 (2 ^ J_R),
                  (∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => g ∣ r₁),
                    ∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => Nat.gcd r₁ r₂ = g),
                      let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
                      let H_g := H_of (Nat.log 2 g)
                      c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) *
                        ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                          ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                              ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                            β n₁ * starRingEnd ℂ (β n₂) *
                              ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (· ≠ 0),
                                𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
                                  (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                                    type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                                    type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h)) =
                  ∑ r₁ ∈ R_set d,
                    ∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => Nat.gcd r₁ r₂ = g),
                      let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
                      let H_g := H_of (Nat.log 2 g)
                      c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) *
                        ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                          ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                              ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                            β n₁ * starRingEnd ℂ (β n₂) *
                              ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (· ≠ 0),
                                𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
                                  (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                                    type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                                    type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h) := by
                intro g _
                refine Finset.sum_subset (Finset.filter_subset _ _) fun r₁ hr₁ hnot => ?_
                have hnd : ¬ g ∣ r₁ := fun hdv => hnot (Finset.mem_filter.mpr ⟨hr₁, hdv⟩)
                exact Finset.sum_eq_zero fun r₂ hr₂ =>
                  absurd ((Finset.mem_filter.mp hr₂).2 ▸ Nat.gcd_dvd_left r₁ r₂) hnd
              rw [Finset.sum_congr rfl h1, Finset.sum_comm]
            rw [hswap_g]
            refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
            have hmaps : ∀ r₂ ∈ R_set d, Nat.gcd r₁ r₂ ∈ Finset.Ico 1 (2 ^ J_R) := fun r₂ _ => by
              have hr1I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hr₁)).1
              have hg1 : 1 ≤ Nat.gcd r₁ r₂ := Nat.gcd_pos_of_pos_left r₂ (by omega)
              have hgle : Nat.gcd r₁ r₂ ≤ 2 * R := (Nat.gcd_le_left r₂ (by omega)).trans hr1I.2
              have hlt : 2 * R < 2 ^ J_R := Nat.lt_pow_succ_log_self (by norm_num) (2 * R)
              exact Finset.mem_Ico.mpr ⟨hg1, by omega⟩
            have hfib := Finset.sum_fiberwise_of_maps_to (s := R_set d) (t := Finset.Ico 1 (2 ^ J_R))
              (g := fun r₂ => Nat.gcd r₁ r₂)
              (f := fun r₂ =>
                let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
                let H_g := H_of (Nat.log 2 g)
                c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) *
                  ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                    ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                        ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                      β n₁ * starRingEnd ℂ (β n₂) *
                        ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (· ≠ 0),
                          𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
                            (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                              type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                              type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h)) hmaps
            rw [← hfib]
            refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun r₂ hr₂ => ?_
            have hgeq : Nat.gcd r₁ r₂ = g := (Finset.mem_filter.mp hr₂).2
            simp only [hgeq]
    rw [hosc_rew]
    dsimp only [type2S1Sum1, type2S1H0]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    -- Bound per `d, r₁, r₂` using `type2_poisson_m_s1_eq` + `tsum_tail_inv_one_add_pow_le`!
    have hper_d : ∀ d ∈ D_set,
        ‖(∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
            let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
            c d r₁ * starRingEnd ℂ (c d r₂) *
              ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                ∑ n₂ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₂)),
                  β n₁ * starRingEnd ℂ (β n₂) *
                    ∑ m ∈ Finset.Icc 1 M_cap,
                      if m.Coprime W ∧ ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) ∧
                          ((d * r₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a d r₂) then
                        ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) -
          (∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
            let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
            c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
              ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                    ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                  β n₁ * starRingEnd ℂ (β n₂)) -
          (∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
            let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
            let H_g := H_of (Nat.log 2 g)
            c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) *
              ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                    ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                  β n₁ * starRingEnd ℂ (β n₂) *
                    ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (· ≠ 0),
                      𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
                        (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                          type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                          type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h))‖ ≤
        32 * C_tr * (R : ℝ) ^ 2 * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) := by
      intro d hd
      have hdI := Finset.mem_Icc.mp (hDsub hd)
      have hd1 : 1 ≤ d := by omega
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hper_r1 : ∀ r₁ ∈ R_set d,
          ‖(∑ r₂ ∈ R_set d,
              let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
              c d r₁ * starRingEnd ℂ (c d r₂) *
                ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                  ∑ n₂ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₂)),
                    β n₁ * starRingEnd ℂ (β n₂) *
                      ∑ m ∈ Finset.Icc 1 M_cap,
                        if m.Coprime W ∧ ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) ∧
                            ((d * r₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a d r₂) then
                          ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) -
            (∑ r₂ ∈ R_set d,
              let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
              c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                  ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                      ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                    β n₁ * starRingEnd ℂ (β n₂)) -
            (∑ r₂ ∈ R_set d,
              let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
              let H_g := H_of (Nat.log 2 g)
              c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) *
                ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                  ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                      ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                    β n₁ * starRingEnd ℂ (β n₂) *
                      ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (· ≠ 0),
                        𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
                          (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                            type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                            type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h))‖ ≤
          16 * C_tr * (R : ℝ) * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) := by
        intro r₁ hr₁
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine (norm_sum_le _ _).trans ?_
        have hper_r2 : ∀ r₂ ∈ R_set d,
            ‖(let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
              c d r₁ * starRingEnd ℂ (c d r₂) *
                ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                  ∑ n₂ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₂)),
                    β n₁ * starRingEnd ℂ (β n₂) *
                      ∑ m ∈ Finset.Icc 1 M_cap,
                        if m.Coprime W ∧ ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) ∧
                            ((d * r₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a d r₂) then
                          ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) -
             (let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
              c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                  ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                      ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                    β n₁ * starRingEnd ℂ (β n₂)) -
             (let g := Nat.gcd r₁ r₂; let s₁ := r₁ / g; let s₂ := r₂ / g; let W := d * g * s₁ * s₂
              let H_g := H_of (Nat.log 2 g)
              c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) *
                ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                  ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                      ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                    β n₁ * starRingEnd ℂ (β n₂) *
                      ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (· ≠ 0),
                        𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
                          (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                            type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                            type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h))‖ ≤
            8 * C_tr * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) := by
          intro r₂ hr₂
          obtain ⟨hr1I, hsq1, hdr1⟩ := Finset.mem_filter.mp (hRsub d hd hr₁)
          obtain ⟨hr2I, hsq2, hdr2⟩ := Finset.mem_filter.mp (hRsub d hd hr₂)
          have hr1_pos : 1 ≤ r₁ := by have := (Finset.mem_Icc.mp hr1I).1; omega
          have hr2_pos : 1 ≤ r₂ := by have := (Finset.mem_Icc.mp hr2I).1; omega
          have hdec := coprime_sqf_decomp hd1 hr1_pos hr2_pos hsq1 hsq2 hdr1 hdr2
          set g := Nat.gcd r₁ r₂; set s₁ := r₁ / g; set s₂ := r₂ / g; set W := d * g * s₁ * s₂
          set j_g := Nat.log 2 g; set H_g := H_of j_g
          have hg1 : 1 ≤ g := hdec.1
          have hW1 : 1 ≤ W := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd1 hg1) hdec.2.1) hdec.2.2.1
          have hj_mem : j_g ∈ Finset.range J_R := by
            refine Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right ?_))
            exact (Nat.gcd_le_left r₂ hr1_pos).trans (Finset.mem_Icc.mp hr1I).2
          have hHg_spec := hHof j_g hj_mem
          have hHg1 : 1 ≤ H_g := hHg_spec.1
          have hW_le : (W : ℝ) ≤ 8 * (D : ℝ) * (R : ℝ) ^ 2 / ((2 ^ j_g : ℕ) : ℝ) := by
            have hWg : W * g = d * r₁ * r₂ := by
              calc W * g = d * (g * s₁) * (g * s₂) := by dsimp only [W]; ring
                _ = d * r₁ * r₂ := by rw [hdec.2.2.2.1, hdec.2.2.2.2.1]
            have h2jg : 2 ^ j_g ≤ g := Nat.pow_log_le_self 2 (by omega)
            have h2jg_pos : (0 : ℝ) < ((2 ^ j_g : ℕ) : ℝ) := by positivity
            rw [le_div_iff₀ h2jg_pos]
            have h1 : W * 2 ^ j_g ≤ d * r₁ * r₂ := (Nat.mul_le_mul_left W h2jg).trans_eq hWg
            have h2 : d * r₁ * r₂ ≤ (2 * D) * (2 * R) * (2 * R) :=
              Nat.mul_le_mul (Nat.mul_le_mul hdI.2 (Finset.mem_Icc.mp hr1I).2) (Finset.mem_Icc.mp hr2I).2
            have h3 : (W : ℝ) * ((2 ^ j_g : ℕ) : ℝ) ≤ (2 * (D : ℝ)) * (2 * (R : ℝ)) * (2 * (R : ℝ)) := by
              exact_mod_cast h1.trans h2
            linarith only [h3]
          have hT_le : T_trunc ≤ (M / (W : ℝ)) * (H_g : ℝ) := by
            have h2jg_pos : (0 : ℝ) < ((2 ^ j_g : ℕ) : ℝ) := by positivity
            have hWpos : (0 : ℝ) < (W : ℝ) := Nat.cast_pos.mpr hW1
            have h1 : T_trunc ≤ (M / (8 * (D : ℝ) * (R : ℝ) ^ 2 / ((2 ^ j_g : ℕ) : ℝ))) * (H_g : ℝ) := by
              have hspec := hHg_spec.2
              have h4 : 8 * (D : ℝ) * (R : ℝ) ^ 2 * T_trunc ≤ ((2 ^ j_g : ℕ) : ℝ) * M * (H_g : ℝ) := by
                have := mul_le_mul_of_nonneg_left hspec (mul_pos h2jg_pos hMpos).le
                field_simp [h2jg_pos.ne', hMpos.ne'] at this; linarith only [this]
              rw [div_div_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
              linarith only [h4]
            have h2 : M / (8 * (D : ℝ) * (R : ℝ) ^ 2 / ((2 ^ j_g : ℕ) : ℝ)) ≤ M / (W : ℝ) :=
              div_le_div_of_nonneg_left hMpos.le hWpos hW_le
            exact h1.trans (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _))
          -- Restrict the `S₁` inner `n₂`-sum to compatible pairs `(d * g) ∣ (a₁ n₂ - a₂ n₁)`!
          have hcompat_restrict : ∀ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
              (∑ n₂ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₂)),
                β n₁ * starRingEnd ℂ (β n₂) *
                  ∑ m ∈ Finset.Icc 1 M_cap,
                    if m.Coprime W ∧ ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) ∧
                        ((d * r₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a d r₂) then
                      ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) =
              ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                β n₁ * starRingEnd ℂ (β n₂) *
                  ∑ m ∈ Finset.Icc 1 M_cap,
                    if m.Coprime W ∧ ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) ∧
                        ((d * r₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a d r₂) then
                      ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0 := by
            intro n₁ _
            symm
            refine Finset.sum_subset (fun n₂ hn₂ => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn₂).1, (Finset.mem_filter.mp hn₂).2.1⟩) fun n₂ hn₂ hnot => ?_
            have hnc : ¬ ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ)) := fun hc =>
              hnot (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn₂).1, (Finset.mem_filter.mp hn₂).2, hc⟩)
            have h0 : (∑ m ∈ Finset.Icc 1 M_cap,
                  if m.Coprime W ∧ ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) ∧
                      ((d * r₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a d r₂) then
                    ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) = 0 := by
              refine Finset.sum_eq_zero fun m _ => ite_eq_right fun ⟨_, h1, h2⟩ => hnc ?_
              have hdg1 : ((d * g : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) :=
                dvd_trans (by exact_mod_cast Nat.mul_dvd_mul_left d (Nat.gcd_dvd_left r₁ r₂)) h1
              have hdg2 : ((d * g : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a d r₂) :=
                dvd_trans (by exact_mod_cast Nat.mul_dvd_mul_left d (Nat.gcd_dvd_right r₁ r₂)) h2
              have hcomb : a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ) =
                  (n₁ : ℤ) * (((m * n₂ : ℕ) : ℤ) - a d r₂) - (n₂ : ℤ) * (((m * n₁ : ℕ) : ℤ) - a d r₁) := by
                push_cast; ring
              rw [hcomb]; exact dvd_sub (dvd_mul_of_dvd_right hdg2 _) (dvd_mul_of_dvd_right hdg1 _)
            rw [h0, mul_zero]
          dsimp only
          have hrew_diff :
              (c d r₁ * starRingEnd ℂ (c d r₂) *
                ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                  ∑ n₂ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₂)),
                    β n₁ * starRingEnd ℂ (β n₂) *
                      ∑ m ∈ Finset.Icc 1 M_cap,
                        if m.Coprime W ∧ ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) ∧
                            ((d * r₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a d r₂) then
                          ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) -
              (c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                  ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                      ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                    β n₁ * starRingEnd ℂ (β n₂)) -
              (c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) *
                ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                  ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                      ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                    β n₁ * starRingEnd ℂ (β n₂) *
                      ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (· ≠ 0),
                        𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
                          (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                            type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                            type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h)) =
              (c d r₁ * starRingEnd ℂ (c d r₂)) *
                ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                  ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                      ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                    β n₁ * starRingEnd ℂ (β n₂) *
                      ((∑ m ∈ Finset.Icc 1 M_cap,
                          if m.Coprime W ∧ ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) ∧
                              ((d * r₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a d r₂) then
                            ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) -
                        (((M / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 -
                        (((M / (W : ℝ)) : ℝ) : ℂ) *
                          ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (· ≠ 0),
                            𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
                              (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                                type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                                type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h)) := by
            rw [Finset.sum_congr rfl hcompat_restrict]
            simp_rw [mul_sub, Finset.sum_sub_distrib]
            have hF_pull : ∀ (S : ℂ) (x : ℂ), c d r₁ * starRingEnd ℂ (c d r₂) * (((M / (W : ℝ)) : ℝ) : ℂ) * x * S =
                c d r₁ * starRingEnd ℂ (c d r₂) * ((((M / (W : ℝ)) : ℝ) : ℂ) * x * S) := fun _ _ => by ring
            have h2eq : (∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                  ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                      ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                    β n₁ * starRingEnd ℂ (β n₂) * ((((M / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0)) =
                ((((M / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0) *
                  ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                    ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                        ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                      β n₁ * starRingEnd ℂ (β n₂) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n₁ _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n₂ _ => by ring
            have h3eq : (∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                  ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                      ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                    β n₁ * starRingEnd ℂ (β n₂) * ((((M / (W : ℝ)) : ℝ) : ℂ) *
                      ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (· ≠ 0),
                        𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
                          (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                            type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                            type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h))) =
                (((M / (W : ℝ)) : ℝ) : ℂ) *
                  ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                    ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                        ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                      β n₁ * starRingEnd ℂ (β n₂) *
                        ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (· ≠ 0),
                          𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
                            (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                              type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                              type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n₁ _ => ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n₂ _ => by ring
            rw [h2eq, h3eq]; ring
          rw [hrew_diff, norm_mul]
          have hc12 : ‖c d r₁ * starRingEnd ℂ (c d r₂)‖ ≤ 1 := by
            rw [norm_mul, starRingEnd_apply, norm_star]
            exact (mul_le_mul (hac d hd r₁ hr₁).2 (hac d hd r₂ hr₂).2 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
          -- Bound each `(n₁, n₂)` tail term by `2 * C_tr * T_trunc⁻¹ ^ (K_dec - 1)`!
          have hper_nn : ∀ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
              ∀ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                ‖β n₁ * starRingEnd ℂ (β n₂) *
                  ((∑ m ∈ Finset.Icc 1 M_cap,
                      if m.Coprime W ∧ ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) ∧
                          ((d * r₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a d r₂) then
                        ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) -
                    (((M / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 -
                    (((M / (W : ℝ)) : ℝ) : ℂ) *
                      ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (· ≠ 0),
                        𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
                          (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                            type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                            type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h))‖ ≤
                2 * C_tr * T_trunc⁻¹ ^ (K_dec - 1) := by
            intro n₁ hn₁ n₂ hn₂
            obtain ⟨hn1N, hn1c⟩ := Finset.mem_filter.mp hn₁
            obtain ⟨hn2N, hn2c, hcompat⟩ := Finset.mem_filter.mp hn₂
            rw [norm_mul, norm_mul, starRingEnd_apply, norm_star]
            have hβ12 : ‖β n₁‖ * ‖β n₂‖ ≤ 1 :=
              (mul_le_mul (hNset n₁ hn1N).2.2 (hNset n₂ hn2N).2.2 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
            refine (mul_le_mul_of_nonneg_right hβ12 (norm_nonneg _)).trans ?_
            rw [one_mul]
            have hdr1_eq : d * r₁ = d * g * s₁ := by rw [← hdec.2.2.2.1]; ring
            have hdr2_eq : d * r₂ = d * g * s₂ := by rw [← hdec.2.2.2.2.1]; ring
            have hpois := type2_poisson_m_s1_eq hd1 hg1 hdec.2.1 hdec.2.2.1
              hdec.2.2.2.2.2.1 hdec.2.2.2.2.2.2.1 hdec.2.2.2.2.2.2.2.1 hMpos (le_rfl : ⌈3 * M⌉₊ ≤ M_cap)
              (hdr1_eq ▸ hn1c) (hdr2_eq ▸ hn2c) (hdr1_eq ▸ (hac d hd r₁ hr₁).1) (hdr2_eq ▸ (hac d hd r₂ hr₂).1) hcompat
            rw [hdr1_eq, hdr2_eq, hpois]
            -- Express `tsum - h0 - ∑_{1 ≤ |h| ≤ H_g}` as `∑'_{H_g < h.natAbs}`!
            set f_h : ℤ → ℂ := fun h => 𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
              (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h)
            have hα : (0 : ℝ) < M / (W : ℝ) := div_pos hMpos (Nat.cast_pos.mpr hW1)
            obtain ⟨hs_tail, hbd_tail⟩ := tsum_tail_inv_one_add_pow_le hKdec hHg1 hα
            have hfh_bd : ∀ h : ℤ, ‖f_h h‖ ≤ C_tr * (1 / (1 + (M / (W : ℝ)) * |(h : ℝ)|) ^ K_dec) := fun h => by
              dsimp only [f_h]
              rw [norm_mul, norm_mul, norm_mul]
              have hp123 : ‖type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h‖ *
                  ‖type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h‖ * ‖type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h‖ ≤ 1 := by
                have h12 := (mul_le_mul (norm_type2PhaseDG_le d g s₁ s₂ n₁ (a d r₁) h)
                  (norm_type2PhaseS1_le d g s₁ s₂ n₁ (a d r₁) h) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
                exact (mul_le_mul h12 (norm_type2PhaseS2_le d g s₁ s₂ n₂ (a d r₂) h) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
              have hF := hdecK ((h : ℝ) * M / (W : ℝ))
              have habs : |(h : ℝ) * M / (W : ℝ)| = (M / (W : ℝ)) * |(h : ℝ)| := by
                rw [abs_div, abs_mul, abs_of_pos hMpos, abs_of_pos (Nat.cast_pos.mpr hW1 : (0 : ℝ) < (W : ℝ))]; ring
              rw [habs] at hF
              calc _ ≤ ‖𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ))‖ * 1 :=
                    mul_le_mul_of_nonneg_left hp123 (norm_nonneg _)
                _ = ‖𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ))‖ := mul_one _
                _ ≤ C_tr / (1 + M / (W : ℝ) * |(h : ℝ)|) ^ K_dec := hF
                _ = C_tr * (1 / (1 + (M / (W : ℝ)) * |(h : ℝ)|) ^ K_dec) := by ring
            have hsumm_fh : Summable f_h := by
              have hfin_s : Summable (fun h : ℤ => if h.natAbs ≤ H_g then C_tr else 0) :=
                summable_of_ne_finset_zero (s := Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)) fun h hh =>
                  ite_eq_right fun hle => hh (Finset.mem_Icc.mpr (by omega))
              refine Summable.of_norm_bounded ((hs_tail.mul_left C_tr).add hfin_s) fun h => ?_
              by_cases hgt : H_g < h.natAbs
              · rw [ite_eq_left hgt, ite_eq_right (by omega : ¬ h.natAbs ≤ H_g), add_zero]; exact hfh_bd h
              · rw [ite_eq_right hgt, ite_eq_left (by omega : h.natAbs ≤ H_g), mul_zero, zero_add]
                exact (hfh_bd h).trans ((mul_le_mul_of_nonneg_left
                  ((div_le_one (by positivity)).mpr (one_le_pow₀ (by linarith [mul_nonneg hα.le (abs_nonneg (h : ℝ))])))
                  hC_tr.le).trans_eq (mul_one C_tr))
            have hf0 : f_h 0 = 𝓕 (dispPhiS : ℝ → ℂ) 0 := by
              dsimp only [f_h, type2PhaseDG, type2PhaseS1, type2PhaseS2]
              have hc1 : 1 ≤ d * g ∧ (n₁ * s₁ * s₂).Coprime (d * g) :=
                ⟨Nat.mul_pos hd1 hg1, (((hdr1_eq ▸ hn1c).coprime_dvd_right (dvd_mul_right (d * g) s₁)).mul_left
                  hdec.2.2.2.2.2.1.symm).mul_left hdec.2.2.2.2.2.2.1.symm⟩
              have hc2 : 1 ≤ s₁ ∧ (n₁ * (d * g) * s₂).Coprime s₁ :=
                ⟨hdec.2.1, (((hdr1_eq ▸ hn1c).coprime_dvd_right (dvd_mul_left s₁ (d * g))).mul_left
                  hdec.2.2.2.2.2.1).mul_left hdec.2.2.2.2.2.2.2.1.symm⟩
              have hc3 : 1 ≤ s₂ ∧ (n₂ * (d * g) * s₁).Coprime s₂ :=
                ⟨hdec.2.2.1, (((hdr2_eq ▸ hn2c).coprime_dvd_right (dvd_mul_left s₂ (d * g))).mul_left
                  hdec.2.2.2.2.2.2.1).mul_left hdec.2.2.2.2.2.2.2.1⟩
              rw [dite_eq_left hc1, dite_eq_left hc2, dite_eq_left hc3]
              simp only [Int.cast_zero, zero_mul, zero_div, AddChar.map_zero_eq_one, mul_one]
            have htsum_split : (∑' h : ℤ, f_h h) - 𝓕 (dispPhiS : ℝ → ℂ) 0 -
                ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (· ≠ 0), f_h h =
                ∑' h : ℤ, if H_g < h.natAbs then f_h h else 0 := by
              have hfin_sum : ∑ h ∈ Finset.Icc (-(H_g : ℤ)) (H_g : ℤ), f_h h =
                  𝓕 (dispPhiS : ℝ → ℂ) 0 + ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (· ≠ 0), f_h h := by
                have h0mem : (0 : ℤ) ∈ Finset.Icc (-(H_g : ℤ)) (H_g : ℤ) := Finset.mem_Icc.mpr (by omega)
                have herase : (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (· ≠ 0) =
                    (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).erase 0 := by
                  ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
                rw [herase, ← hf0, Finset.add_sum_erase _ _ h0mem]
              have hs_in : Summable (fun h : ℤ => if h ∈ Finset.Icc (-(H_g : ℤ)) (H_g : ℤ) then f_h h else 0) :=
                summable_of_ne_finset_zero (s := Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)) fun h hh => ite_eq_right hh
              have hs_out : Summable (fun h : ℤ => if H_g < h.natAbs then f_h h else 0) :=
                Summable.of_norm_bounded (hs_tail.mul_left C_tr) fun h => by
                  by_cases hgt : H_g < h.natAbs
                  · rw [ite_eq_left hgt, ite_eq_left hgt]; exact hfh_bd h
                  · rw [ite_eq_right hgt, ite_eq_right hgt, norm_zero, mul_zero]
              have hpt_add : ∀ h : ℤ, f_h h =
                  (if h ∈ Finset.Icc (-(H_g : ℤ)) (H_g : ℤ) then f_h h else 0) +
                  (if H_g < h.natAbs then f_h h else 0) := fun h => by
                by_cases hh : h ∈ Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)
                · have hngt : ¬ H_g < h.natAbs := by have := Finset.mem_Icc.mp hh; omega
                  rw [ite_eq_left hh, ite_eq_right hngt, add_zero]
                · have hgt : H_g < h.natAbs := by simp only [Finset.mem_Icc] at hh; omega
                  rw [ite_eq_right hh, ite_eq_left hgt, zero_add]
              have htsum_in : (∑' h : ℤ, if h ∈ Finset.Icc (-(H_g : ℤ)) (H_g : ℤ) then f_h h else 0) =
                  ∑ h ∈ Finset.Icc (-(H_g : ℤ)) (H_g : ℤ), f_h h :=
                (tsum_eq_sum (s := Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)) fun h hh => ite_eq_right hh).trans
                  (Finset.sum_congr rfl fun h hh => ite_eq_left hh)
              have htot : (∑' h : ℤ, f_h h) =
                  (∑ h ∈ Finset.Icc (-(H_g : ℤ)) (H_g : ℤ), f_h h) +
                  ∑' h : ℤ, if H_g < h.natAbs then f_h h else 0 := by
                rw [tsum_congr hpt_add, hs_in.tsum_add hs_out, htsum_in]
              rw [htot, hfin_sum]; ring
            have hfact_sub : (((M / (W : ℝ)) : ℝ) : ℂ) * (∑' h : ℤ, f_h h) -
                (((M / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 -
                (((M / (W : ℝ)) : ℝ) : ℂ) * ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (· ≠ 0), f_h h =
                (((M / (W : ℝ)) : ℝ) : ℂ) * ∑' h : ℤ, if H_g < h.natAbs then f_h h else 0 := by
              rw [← htsum_split]; ring
            rw [hfact_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le]
            have htsum_le : ‖∑' h : ℤ, if H_g < h.natAbs then f_h h else 0‖ ≤
                C_tr * (2 / ((M / (W : ℝ)) * ((M / (W : ℝ)) * (H_g : ℝ)) ^ (K_dec - 1))) := by
              have hpt : ∀ h : ℤ, ‖if H_g < h.natAbs then f_h h else 0‖ ≤
                  C_tr * (if H_g < h.natAbs then 1 / (1 + (M / (W : ℝ)) * |(h : ℝ)|) ^ K_dec else 0) := fun h => by
                by_cases hgt : H_g < h.natAbs
                · rw [ite_eq_left hgt, ite_eq_left hgt]; exact hfh_bd h
                · rw [ite_eq_right hgt, ite_eq_right hgt, norm_zero, mul_zero]
              have hs_n := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hpt (hs_tail.mul_left C_tr)
              calc _ ≤ ∑' h : ℤ, ‖if H_g < h.natAbs then f_h h else 0‖ := norm_tsum_le_tsum_norm hs_n
                _ ≤ ∑' h : ℤ, C_tr * (if H_g < h.natAbs then 1 / (1 + (M / (W : ℝ)) * |(h : ℝ)|) ^ K_dec else 0) :=
                    Summable.tsum_le_tsum hpt hs_n (hs_tail.mul_left C_tr)
                _ = C_tr * ∑' h : ℤ, if H_g < h.natAbs then 1 / (1 + (M / (W : ℝ)) * |(h : ℝ)|) ^ K_dec else 0 :=
                    tsum_mul_left
                _ ≤ C_tr * (2 / ((M / (W : ℝ)) * ((M / (W : ℝ)) * (H_g : ℝ)) ^ (K_dec - 1))) :=
                    mul_le_mul_of_nonneg_left hbd_tail hC_tr.le
            calc (M / (W : ℝ)) * _
                ≤ (M / (W : ℝ)) * (C_tr * (2 / ((M / (W : ℝ)) * ((M / (W : ℝ)) * (H_g : ℝ)) ^ (K_dec - 1)))) :=
                  mul_le_mul_of_nonneg_left htsum_le hα.le
              _ = 2 * C_tr * ((M / (W : ℝ)) * (H_g : ℝ))⁻¹ ^ (K_dec - 1) := by
                  rw [inv_pow]; field_simp [hα.ne', (show (0 : ℝ) < (M / (W : ℝ)) * (H_g : ℝ) by positivity).ne']
              _ ≤ 2 * C_tr * T_trunc⁻¹ ^ (K_dec - 1) :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by linarith) hT_le) _) (by positivity)
          have hsum_nn : ‖∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                    ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                  β n₁ * starRingEnd ℂ (β n₂) *
                    ((∑ m ∈ Finset.Icc 1 M_cap,
                        if m.Coprime W ∧ ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) ∧
                            ((d * r₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a d r₂) then
                          ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) -
                      (((M / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 -
                      (((M / (W : ℝ)) : ℝ) : ℂ) *
                        ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (· ≠ 0),
                          𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
                            (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                              type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                              type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h))‖ ≤
              (2 * N) * ((2 * N) * (2 * C_tr * T_trunc⁻¹ ^ (K_dec - 1))) := by
            refine (norm_sum_le _ _).trans ?_
            have h1 : ∀ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                ‖∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                    ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                  β n₁ * starRingEnd ℂ (β n₂) *
                    ((∑ m ∈ Finset.Icc 1 M_cap,
                        if m.Coprime W ∧ ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) ∧
                            ((d * r₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a d r₂) then
                          ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) -
                      (((M / (W : ℝ)) : ℝ) : ℂ) * 𝓕 (dispPhiS : ℝ → ℂ) 0 -
                      (((M / (W : ℝ)) : ℝ) : ℂ) *
                        ∑ h ∈ (Finset.Icc (-(H_g : ℤ)) (H_g : ℤ)).filter (· ≠ 0),
                          𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / (W : ℝ)) *
                            (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                              type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                              type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h))‖ ≤
                (2 * N) * (2 * C_tr * T_trunc⁻¹ ^ (K_dec - 1)) := fun n₁ hn₁ => by
              refine (norm_sum_le _ _).trans ?_
              calc _ ≤ ∑ _n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                    ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))), (2 * C_tr * T_trunc⁻¹ ^ (K_dec - 1)) :=
                    Finset.sum_le_sum fun n₂ hn₂ => hper_nn n₁ hn₁ n₂ hn₂
                _ = ((N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
                    ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ)))).card : ℝ) * (2 * C_tr * T_trunc⁻¹ ^ (K_dec - 1)) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (2 * N) * (2 * C_tr * T_trunc⁻¹ ^ (K_dec - 1)) :=
                    mul_le_mul_of_nonneg_right
                      ((by exact_mod_cast Finset.card_filter_le _ _ : _ ≤ (N_set.card : ℝ)).trans hNcard) (by positivity)
            calc _ ≤ ∑ _n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)), ((2 * N) * (2 * C_tr * T_trunc⁻¹ ^ (K_dec - 1))) := Finset.sum_le_sum h1
              _ = ((N_set.filter (fun n : ℕ => n.Coprime (d * r₁))).card : ℝ) * ((2 * N) * (2 * C_tr * T_trunc⁻¹ ^ (K_dec - 1))) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (2 * N) * ((2 * N) * (2 * C_tr * T_trunc⁻¹ ^ (K_dec - 1))) :=
                  mul_le_mul_of_nonneg_right
                    ((by exact_mod_cast Finset.card_filter_le _ _ : _ ≤ (N_set.card : ℝ)).trans hNcard) (by positivity)
          calc _ ≤ 1 * ((2 * N) * ((2 * N) * (2 * C_tr * T_trunc⁻¹ ^ (K_dec - 1)))) :=
                mul_le_mul hc12 hsum_nn (norm_nonneg _) zero_le_one
            _ = 8 * C_tr * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) := by ring
        calc _ ≤ ∑ _r₂ ∈ R_set d, (8 * C_tr * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) := Finset.sum_le_sum hper_r2
          _ = ((R_set d).card : ℝ) * (8 * C_tr * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (R : ℝ)) * (8 * C_tr * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) := mul_le_mul_of_nonneg_right (hRcard d hd) (by positivity)
          _ = 16 * C_tr * (R : ℝ) * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) := by ring
      calc _ ≤ ∑ _r₁ ∈ R_set d, (16 * C_tr * (R : ℝ) * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) := Finset.sum_le_sum hper_r1
        _ = ((R_set d).card : ℝ) * (16 * C_tr * (R : ℝ) * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (R : ℝ)) * (16 * C_tr * (R : ℝ) * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) := mul_le_mul_of_nonneg_right (hRcard d hd) (by positivity)
        _ = 32 * C_tr * (R : ℝ) ^ 2 * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) := by ring
    calc _ ≤ ∑ _d ∈ D_set, (32 * C_tr * (R : ℝ) ^ 2 * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) := Finset.sum_le_sum hper_d
      _ = (D_set.card : ℝ) * (32 * C_tr * (R : ℝ) ^ 2 * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (D : ℝ)) * (32 * C_tr * (R : ℝ) ^ 2 * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) := mul_le_mul_of_nonneg_right hDcard (by positivity)
      _ = 64 * C_tr * (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) := by ring
  -- Step 6: Bound `‖S1_h0 - M₀‖` via `S1_h0_star`, `M0_star`, and `type2_s1_h0_nonprincipal_block_bound`!
  exact hgoal

/-! ### 2. Main Stage-1 Type II dispersion theorem -/

/-- Stage-1 Type II dispersion reduction: reduces the squared bilinear AP discrepancy sum to
explicit analytic/large-sieve/tail error terms plus the dyadic oscillatory blocks
`type2S1OscBlock` (`g ∈ Ico (2^j) (2^(j+1))`, `1 ≤ |h| ≤ H_of j`). -/
theorem part1_type2_stage1_bound (K_dec : ℕ) (hKdec : 2 ≤ K_dec) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {D R P₀ F₀ : ℕ} {M N T_trunc D_q E_grh : ℝ}
        {D_set M_set N_set : Finset ℕ} {R_set : ℕ → Finset ℕ}
        {α β : ℕ → ℂ} {a : ℕ → ℕ → ℤ} {c : ℕ → ℕ → ℂ}
        {H_of : ℕ → ℕ},
        1 ≤ D → 1 ≤ R → 2 ≤ P₀ → 1 ≤ F₀ →
        1 ≤ M → 1 ≤ N → 1 ≤ T_trunc → 1 ≤ D_q → 0 ≤ E_grh →
        D_set ⊆ Finset.Icc D (2 * D) →
        (∀ d ∈ D_set, R_set d ⊆ (Finset.Icc R (2 * R)).filter (fun r : ℕ => Squarefree r ∧ d.Coprime r)) →
        (∀ d ∈ D_set, (d.divisors.card : ℝ) ≤ D_q) →
        (∀ d ∈ D_set, ∀ r ∈ R_set d, (r.divisors.card : ℝ) ≤ D_q) →
        (∀ d ∈ D_set, ∀ r ∈ R_set d, (a d r).natAbs.Coprime (d * r) ∧ ‖c d r‖ ≤ 1) →
        (∀ m ∈ M_set, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M ∧ ‖α m‖ ≤ 1) →
        (∀ n ∈ N_set, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ ‖β n‖ ≤ 1) →
        (∀ n ∈ N_set, ∀ p ∈ n.primeFactors, P₀ ≤ p) →
        (∀ f ∈ Finset.Icc 2 F₀, ∀ ψ : DirichletCharacter ℂ f, ψ.IsPrimitive →
          ‖∑ n ∈ N_set, β n * ψ (n : ZMod f)‖ ≤ E_grh) →
        (∀ j ∈ Finset.range (Nat.log 2 (2 * R) + 1),
          1 ≤ H_of j ∧ 8 * (D : ℝ) * (R : ℝ) ^ 2 / (((2 ^ j : ℕ) : ℝ) * M) * T_trunc ≤ (H_of j : ℝ)) →
        ‖∑ d ∈ D_set, ∑ r ∈ R_set d, c d r * bilApDiscType2 M_set N_set α β (d * r) (a d r)‖ ^ 2 ≤
          4 * (D : ℝ) * M *
            (C * (N ^ 2 * D_q ^ 7 / (D : ℝ) +
                  (R : ℝ) * N ^ 2 * D_q ^ 3 +
                  M * N ^ 2 * D_q ^ 3 / ((D : ℝ) * (P₀ : ℝ)) +
                  M * N * D_q ^ 2 / (P₀ : ℝ) +
                  M * D_q ^ 4 * (F₀ : ℝ) / (D : ℝ) * (E_grh ^ 2 + D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) +
                  M * D_q ^ 6 * N ^ 2 / ((D : ℝ) * (F₀ : ℝ)) +
                  M * D_q ^ 6 * N * ((Nat.log 2 (2 * R) + 1 : ℕ) : ℝ) +
                  (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) +
              ∑ j ∈ Finset.range (Nat.log 2 (2 * R) + 1),
                ‖type2S1OscBlock D_set N_set R_set β a c M (2 ^ j) (H_of j)‖) := by
  obtain ⟨C_cop, hC_cop, hcop_pois⟩ := poisson_coprime_sum_bound
  obtain ⟨C_s2, hC_s2, hs2_pois⟩ := type2_poisson_m_s2_bound
  obtain ⟨C0, hC0, hdec0⟩ := schwartz_fourier_decay dispPhiS 0
  obtain ⟨C_tr, hC_tr, hdecK⟩ := schwartz_fourier_decay dispPhiS K_dec
  set C_big : ℝ := max (32 * C_cop) (max (128 * C_s2) (max (16384 * C0) (64 * C_tr)))
  refine ⟨C_big, by positivity, ?_⟩
  intro D R P₀ F₀ M N T_trunc D_q E_grh D_set M_set N_set R_set α β a c H_of
    hD hR hP0 hF0 hM hN hT hDq hEgrh hDsub hRsub hτD hτR hac hMset hNset hNrough hβ_grh hHof
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hMpos : (0 : ℝ) < M := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  have hF0pos : (0 : ℝ) < (F₀ : ℝ) := Nat.cast_pos.mpr hF0
  have hP0pos : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast (show 0 < P₀ by omega)
  have hF0_bd : ‖𝓕 (dispPhiS : ℝ → ℂ) 0‖ ≤ C0 := by simpa using hdec0 0
  have hDcard : (D_set.card : ℝ) ≤ 2 * (D : ℝ) := by
    have : D_set.card ≤ 2 * D := (Finset.card_le_card hDsub).trans (by rw [Nat.card_Icc]; omega)
    exact_mod_cast this
  have hRcard : ∀ d ∈ D_set, ((R_set d).card : ℝ) ≤ 2 * (R : ℝ) := fun d hd => by
    have : (R_set d).card ≤ 2 * R :=
      (Finset.card_le_card ((hRsub d hd).trans (Finset.filter_subset _ _))).trans (by rw [Nat.card_Icc]; omega)
    exact_mod_cast this
  have hMcard : (M_set.card : ℝ) ≤ 2 * M := by
    have hsub : M_set ⊆ Finset.Icc 1 ⌊2 * M⌋₊ := fun m hm =>
      Finset.mem_Icc.mpr ⟨by have : (1 : ℝ) ≤ (m : ℝ) := hM.trans (hMset m hm).1; exact_mod_cast this,
        Nat.le_floor (hMset m hm).2.1⟩
    have hcN : M_set.card ≤ ⌊2 * M⌋₊ := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    exact (by exact_mod_cast hcN : (M_set.card : ℝ) ≤ (⌊2 * M⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  have hNcard : (N_set.card : ℝ) ≤ 2 * N := by
    have hsub : N_set ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := fun n hn =>
      Finset.mem_Icc.mpr ⟨by have : (1 : ℝ) ≤ (n : ℝ) := hN.trans (hNset n hn).1; exact_mod_cast this,
        Nat.le_floor (hNset n hn).2.1⟩
    have hcN : N_set.card ≤ ⌊2 * N⌋₊ := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    exact (by exact_mod_cast hcN : (N_set.card : ℝ) ≤ (⌊2 * N⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  set M_cap : ℕ := ⌈3 * M⌉₊
  have hMsub : M_set ⊆ Finset.Icc 1 M_cap := fun m hm => by
    have h1 := hMset m hm
    refine Finset.mem_Icc.mpr ⟨by have : (1 : ℝ) ≤ (m : ℝ) := hM.trans h1.1; exact_mod_cast this, ?_⟩
    have hm_le : (m : ℝ) ≤ (M_cap : ℝ) := (by linarith [h1.2.1] : (m : ℝ) ≤ 3 * M).trans (Nat.le_ceil (3 * M))
    exact_mod_cast hm_le
  -- Step 1: Rewrite bilinear AP discrepancy with `m` outside `r` and apply CS over `D_set ×ˢ M_set`!
  let G_inner : ℕ → ℕ → ℂ := fun d m =>
    ∑ r ∈ R_set d,
      if m.Coprime (d * r) then
        c d r * ∑ n ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r)),
          β n * ((if ((d * r : ℕ) : ℤ) ∣ (((m * n : ℕ) : ℤ) - a d r) then (1 : ℂ) else 0) -
            (((1 / (Nat.totient (d * r) : ℝ) : ℝ) : ℂ)))
      else 0
  have hswap_dm : (∑ d ∈ D_set, ∑ r ∈ R_set d, c d r * bilApDiscType2 M_set N_set α β (d * r) (a d r)) =
      ∑ d ∈ D_set, ∑ m ∈ M_set, α m * G_inner d m := by
    refine Finset.sum_congr rfl fun d hd => ?_
    have hper_r : ∀ r ∈ R_set d,
        c d r * bilApDiscType2 M_set N_set α β (d * r) (a d r) =
        ∑ m ∈ M_set, α m * (if m.Coprime (d * r) then
          c d r * ∑ n ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r)),
            β n * ((if ((d * r : ℕ) : ℤ) ∣ (((m * n : ℕ) : ℤ) - a d r) then (1 : ℂ) else 0) -
              (((1 / (Nat.totient (d * r) : ℝ) : ℝ) : ℂ)))
        else 0) := by
      intro r hr
      have ha_cop := (hac d hd r hr).1
      unfold bilApDiscType2
      rw [mul_sub, Finset.mul_sum, ← mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hmc : m.Coprime (d * r)
      · rw [ite_eq_left hmc, Finset.mul_sum, Finset.mul_sum, Finset.sum_filter,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun n _ => ?_
        by_cases hnc : n.Coprime (d * r)
        · rw [ite_eq_left hnc, ite_eq_left (hmc.mul_left hnc)]
          by_cases hdv : ((d * r : ℕ) : ℤ) ∣ (((m * n : ℕ) : ℤ) - a d r)
          · rw [ite_eq_left hdv, ite_eq_left hdv]; ring
          · rw [ite_eq_right hdv, ite_eq_right hdv]; ring
        · have hnot_mn : ¬ (m * n).Coprime (d * r) := fun h => hnc (Nat.coprime_mul_iff_left.mp h).2
          have hnot_dvd : ¬ ((d * r : ℕ) : ℤ) ∣ (((m * n : ℕ) : ℤ) - a d r) := by
            intro hdv; obtain ⟨k, hk⟩ := hdv
            have h1 : (((m * n : ℕ) : ℤ)) = a d r + ((d * r : ℕ) : ℤ) * k := by linarith
            have haZ : IsCoprime (a d r) ((d * r : ℕ) : ℤ) :=
              Int.isCoprime_iff_nat_coprime.mpr (by rw [Int.natAbs_natCast]; exact ha_cop)
            have hmnZ : IsCoprime ((m * n : ℕ) : ℤ) ((d * r : ℕ) : ℤ) := by
              rw [h1]; simpa [add_comm] using haZ.add_mul_left_left k
            have h2 := Int.isCoprime_iff_nat_coprime.mp hmnZ
            rw [Int.natAbs_natCast, Int.natAbs_natCast] at h2
            exact hnot_mn h2
          rw [ite_eq_right hnc, ite_eq_right hnot_dvd, ite_eq_right hnot_mn]; ring
      · rw [ite_eq_right hmc, mul_zero]
        have h1 : (∑ n ∈ N_set, if ((d * r : ℕ) : ℤ) ∣ (((m * n : ℕ) : ℤ) - a d r) then α m * β n else 0) = 0 :=
          Finset.sum_eq_zero fun n _ => ite_eq_right fun hdv => by
            obtain ⟨k, hk⟩ := hdv
            have h1 : (((m * n : ℕ) : ℤ)) = a d r + ((d * r : ℕ) : ℤ) * k := by linarith
            have haZ : IsCoprime (a d r) ((d * r : ℕ) : ℤ) :=
              Int.isCoprime_iff_nat_coprime.mpr (by rw [Int.natAbs_natCast]; exact ha_cop)
            have hmnZ : IsCoprime ((m * n : ℕ) : ℤ) ((d * r : ℕ) : ℤ) := by
              rw [h1]; simpa [add_comm] using haZ.add_mul_left_left k
            have h2 := Int.isCoprime_iff_nat_coprime.mp hmnZ
            rw [Int.natAbs_natCast, Int.natAbs_natCast] at h2
            exact hmc (Nat.coprime_mul_iff_left.mp h2).1
        have h2 : (∑ n ∈ N_set, if (m * n).Coprime (d * r) then α m * β n else 0) = 0 :=
          Finset.sum_eq_zero fun n _ => ite_eq_right fun h => hmc (Nat.coprime_mul_iff_left.mp h).1
        rw [h1, h2]; ring
    rw [Finset.sum_congr rfl hper_r, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => by rw [← Finset.mul_sum]
  set Q₁ : ℝ := ∑ d ∈ D_set, ∑ m ∈ Finset.Icc 1 M_cap, dispPhi ((m : ℝ) / M) * ‖G_inner d m‖ ^ 2
  have hCS : ‖∑ d ∈ D_set, ∑ r ∈ R_set d, c d r * bilApDiscType2 M_set N_set α β (d * r) (a d r)‖ ^ 2 ≤
      4 * (D : ℝ) * M * Q₁ := by
    rw [hswap_dm]
    have hnorm : ‖∑ d ∈ D_set, ∑ m ∈ M_set, α m * G_inner d m‖ ≤
        ∑ dm ∈ D_set ×ˢ M_set, (1 : ℝ) * ‖G_inner dm.1 dm.2‖ := by
      rw [← Finset.sum_product']
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun dm hdm => ?_)
      rw [norm_mul, one_mul]
      exact (mul_le_mul_of_nonneg_right (hMset dm.2 (Finset.mem_product.mp hdm).2).2.2 (norm_nonneg _)).trans_eq (one_mul _)
    have hcs1 : ‖∑ d ∈ D_set, ∑ m ∈ M_set, α m * G_inner d m‖ ^ 2 ≤
        ((D_set ×ˢ M_set).card : ℝ) * ∑ dm ∈ D_set ×ˢ M_set, ‖G_inner dm.1 dm.2‖ ^ 2 := by
      calc _ ≤ (∑ dm ∈ D_set ×ˢ M_set, (1 : ℝ) * ‖G_inner dm.1 dm.2‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ ≤ (∑ _dm ∈ D_set ×ˢ M_set, (1 : ℝ) ^ 2) * ∑ dm ∈ D_set ×ˢ M_set, ‖G_inner dm.1 dm.2‖ ^ 2 :=
              Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ = ((D_set ×ˢ M_set).card : ℝ) * ∑ dm ∈ D_set ×ˢ M_set, ‖G_inner dm.1 dm.2‖ ^ 2 := by simp
    have hcard : ((D_set ×ˢ M_set).card : ℝ) ≤ 4 * (D : ℝ) * M := by
      rw [Finset.card_product, Nat.cast_mul]
      calc (D_set.card : ℝ) * (M_set.card : ℝ) ≤ (2 * (D : ℝ)) * (2 * M) :=
            mul_le_mul hDcard hMcard (Nat.cast_nonneg _) (by positivity)
        _ = 4 * (D : ℝ) * M := by ring
    have hsm : ∑ dm ∈ D_set ×ˢ M_set, ‖G_inner dm.1 dm.2‖ ^ 2 ≤ Q₁ := by
      rw [Finset.sum_product]
      refine Finset.sum_le_sum fun d _ => ?_
      calc ∑ m ∈ M_set, ‖G_inner d m‖ ^ 2
          = ∑ m ∈ M_set, dispPhi ((m : ℝ) / M) * ‖G_inner d m‖ ^ 2 := by
            refine Finset.sum_congr rfl fun m hm => ?_
            have h1 := hMset m hm
            have hmem : (m : ℝ) / M ∈ Set.Icc (1 : ℝ) 2 :=
              ⟨(one_le_div hMpos).mpr h1.1, (div_le_iff₀ hMpos).mpr h1.2.1⟩
            rw [dispPhi_eq_one hmem, one_mul]
        _ ≤ ∑ m ∈ Finset.Icc 1 M_cap, dispPhi ((m : ℝ) / M) * ‖G_inner d m‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hMsub (fun _ _ _ => mul_nonneg (dispPhi_nonneg _) (sq_nonneg _))
    exact hcs1.trans (mul_le_mul hcard hsm (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  -- Step 2: Expand `(Q₁ : ℂ) = S₁ - S₂ - conj(S₂) + S₃` and define main term `M₀`!
  -- Step 2: Expand `(Q₁ : ℂ) = S₁ - S₂ - conj(S₂) + S₃` and define main term `M₀`!
  let N_sum : ℕ → ℕ → ℂ := fun d r => type2S1Nsum N_set β (d * r)
  set S₁ : ℂ := type2S1Sum1 D_set N_set R_set β a c M M_cap
  set S₂ : ℂ := type2S1Sum2 D_set N_set R_set β a c M M_cap
  set S₃ : ℂ := type2S1Sum3 D_set N_set R_set β c M M_cap
  set M₀ : ℂ := type2S1Main0 D_set N_set R_set β c M
  have hM0_real : starRingEnd ℂ M₀ = M₀ := by
    dsimp only [M₀, type2S1Main0]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [map_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    have hgcd_c : Nat.gcd r₂ r₁ = Nat.gcd r₁ r₂ := Nat.gcd_comm r₂ r₁
    have hW_c : d * Nat.gcd r₂ r₁ * (r₂ / Nat.gcd r₂ r₁) * (r₁ / Nat.gcd r₂ r₁) =
        d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂) := by rw [hgcd_c]; ring
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal,
      fourier_dispPhiS_zero_conj, hgcd_c, hW_c]
    ring
  have hQ1_expand : (Q₁ : ℂ) = S₁ - S₂ - starRingEnd ℂ S₂ + S₃ := by
    have h1 : (Q₁ : ℂ) = ∑ d ∈ D_set, ∑ m ∈ Finset.Icc 1 M_cap,
        ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) * (G_inner d m * starRingEnd ℂ (G_inner d m)) := by
      dsimp only [Q₁]; push_cast
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m _ => ?_
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    rw [h1]
    -- Expand per `d ∈ D_set`
    dsimp only [S₁, S₂, S₃, type2S1Sum1, type2S1Sum2, type2S1Sum3]
    rw [map_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdI := Finset.mem_Icc.mp (hDsub hd)
    have hd1 : 1 ≤ d := by omega
    have hcopW_iff : ∀ r₁ ∈ R_set d, ∀ r₂ ∈ R_set d, ∀ m : ℕ,
        (m.Coprime (d * r₁) ∧ m.Coprime (d * r₂)) ↔
          m.Coprime (d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂)) := by
      intro r₁ hr₁ r₂ hr₂ m
      obtain ⟨hr1I, hsq1, hdr1⟩ := Finset.mem_filter.mp (hRsub d hd hr₁)
      obtain ⟨hr2I, hsq2, hdr2⟩ := Finset.mem_filter.mp (hRsub d hd hr₂)
      have hdec := coprime_sqf_decomp hd1 (by have := (Finset.mem_Icc.mp hr1I).1; omega)
        (by have := (Finset.mem_Icc.mp hr2I).1; omega) hsq1 hsq2 hdr1 hdr2
      have hW1 : d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂) = d * r₁ * (r₂ / Nat.gcd r₁ r₂) := by
        calc d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂)
            = d * (Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂)) * (r₂ / Nat.gcd r₁ r₂) := by ring
          _ = d * r₁ * (r₂ / Nat.gcd r₁ r₂) := by rw [hdec.2.2.2.1]
      have hW2 : d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂) = d * r₂ * (r₁ / Nat.gcd r₁ r₂) := by
        calc d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂)
            = d * (Nat.gcd r₁ r₂ * (r₂ / Nat.gcd r₁ r₂)) * (r₁ / Nat.gcd r₁ r₂) := by ring
          _ = d * r₂ * (r₁ / Nat.gcd r₁ r₂) := by rw [hdec.2.2.2.2.1]
      constructor
      · rintro ⟨hc1, hc2⟩
        rw [hW1]; exact hc1.mul_right (hc2.coprime_dvd_right (dvd_mul_of_dvd_right (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right r₁ r₂)) d))
      · intro hcW
        exact ⟨hcW.coprime_dvd_right (hW1 ▸ dvd_mul_right _ _), hcW.coprime_dvd_right (hW2 ▸ dvd_mul_right _ _)⟩
    -- Rewrite `conj(∑ r₁, ∑ r₂, S₂_term r₁ r₂)` by swapping `(r₁, r₂)` so all 4 sums share `(r₁, r₂)`!
    have hconjS2 : starRingEnd ℂ (∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
          c d r₁ * starRingEnd ℂ (c d r₂) * (((1 / (Nat.totient (d * r₂) : ℝ) : ℝ) : ℂ)) *
            starRingEnd ℂ (N_sum d r₂) *
            ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)), β n₁ *
              ∑ m ∈ Finset.Icc 1 M_cap,
                if m.Coprime (d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂)) ∧
                    ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) then
                  ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0) =
        ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
          c d r₁ * starRingEnd ℂ (c d r₂) * (((1 / (Nat.totient (d * r₁) : ℝ) : ℝ) : ℂ)) *
            N_sum d r₁ *
            ∑ n₂ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₂)), starRingEnd ℂ (β n₂) *
              ∑ m ∈ Finset.Icc 1 M_cap,
                if m.Coprime (d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂)) ∧
                    ((d * r₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a d r₂) then
                  ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0 := by
      rw [map_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun r₂ _ => ?_
      have hgcd_c : Nat.gcd r₂ r₁ = Nat.gcd r₁ r₂ := Nat.gcd_comm r₂ r₁
      have hW_c : d * Nat.gcd r₂ r₁ * (r₂ / Nat.gcd r₂ r₁) * (r₁ / Nat.gcd r₂ r₁) =
          d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂) := by rw [hgcd_c]; ring
      simp only [map_mul, map_sum, RingHomCompTriple.comp_apply, RingHom.id_apply,
        Complex.conj_ofReal, hW_c]
      have hinner : (∑ x ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
            starRingEnd ℂ (β x) * ∑ y ∈ Finset.Icc 1 M_cap,
              starRingEnd ℂ (if y.Coprime (d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂)) ∧
                  ((d * r₁ : ℕ) : ℤ) ∣ (((y * x : ℕ) : ℤ) - a d r₁) then ((dispPhi ((y : ℝ) / M) : ℝ) : ℂ) else 0)) =
          ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)), starRingEnd ℂ (β n₁) *
            ∑ m ∈ Finset.Icc 1 M_cap,
              if m.Coprime (d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂)) ∧
                  ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) then ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun n₁ _ => congrArg (_ * ·) (Finset.sum_congr rfl fun m _ => ?_)
        split_ifs <;> simp [Complex.conj_ofReal]
      rw [hinner]; ring
    rw [hconjS2]
    -- Expand LHS `∑ m, dispPhi(m/M) * G_inner d m * conj(G_inner d m)` into `∑ r₁, ∑ r₂` and match termwise!
    have hLHS_exp : (∑ m ∈ Finset.Icc 1 M_cap, ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) *
          (G_inner d m * starRingEnd ℂ (G_inner d m))) =
        ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
          ∑ m ∈ Finset.Icc 1 M_cap,
            if m.Coprime (d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂)) then
              ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) * (c d r₁ * starRingEnd ℂ (c d r₂)) *
                ((∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                    β n₁ * ((if ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) then (1 : ℂ) else 0) -
                      (((1 / (Nat.totient (d * r₁) : ℝ) : ℝ) : ℂ)))) *
                 (∑ n₂ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₂)),
                    starRingEnd ℂ (β n₂) * ((if ((d * r₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a d r₂) then (1 : ℂ) else 0) -
                      (((1 / (Nat.totient (d * r₂) : ℝ) : ℝ) : ℂ)))))
            else 0 := by
      have hper_m : ∀ m ∈ Finset.Icc 1 M_cap,
          ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) * (G_inner d m * starRingEnd ℂ (G_inner d m)) =
          ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d,
            if m.Coprime (d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂)) then
              ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) * (c d r₁ * starRingEnd ℂ (c d r₂)) *
                ((∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                    β n₁ * ((if ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) then (1 : ℂ) else 0) -
                      (((1 / (Nat.totient (d * r₁) : ℝ) : ℝ) : ℂ)))) *
                 (∑ n₂ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₂)),
                    starRingEnd ℂ (β n₂) * ((if ((d * r₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a d r₂) then (1 : ℂ) else 0) -
                      (((1 / (Nat.totient (d * r₂) : ℝ) : ℝ) : ℂ)))))
            else 0 := by
        intro m _
        dsimp only [G_inner]
        rw [map_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
        by_cases hc1 : m.Coprime (d * r₁) <;> by_cases hc2 : m.Coprime (d * r₂)
        · rw [ite_eq_left hc1, ite_eq_left hc2, ite_eq_left ((hcopW_iff r₁ hr₁ r₂ hr₂ m).mp ⟨hc1, hc2⟩)]
          rw [map_mul, map_sum]
          have hconj_n2 : (∑ x ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₂)),
                starRingEnd ℂ (β x * ((if ((d * r₂ : ℕ) : ℤ) ∣ (((m * x : ℕ) : ℤ) - a d r₂) then (1 : ℂ) else 0) -
                  (((1 / (Nat.totient (d * r₂) : ℝ) : ℝ) : ℂ))))) =
              ∑ n₂ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₂)),
                starRingEnd ℂ (β n₂) * ((if ((d * r₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a d r₂) then (1 : ℂ) else 0) -
                  (((1 / (Nat.totient (d * r₂) : ℝ) : ℝ) : ℂ))) := by
            refine Finset.sum_congr rfl fun n₂ _ => ?_
            rw [map_mul, map_sub, Complex.conj_ofReal]; split_ifs <;> simp
          rw [hconj_n2]; ring
        · rw [ite_eq_left hc1, ite_eq_right hc2, map_zero, mul_zero, mul_zero,
            ite_eq_right (fun h => hc2 ((hcopW_iff r₁ hr₁ r₂ hr₂ m).mpr h).2)]
        · rw [ite_eq_right hc1, zero_mul, mul_zero,
            ite_eq_right (fun h => hc1 ((hcopW_iff r₁ hr₁ r₂ hr₂ m).mpr h).1)]
        · rw [ite_eq_right hc1, zero_mul, mul_zero,
            ite_eq_right (fun h => hc1 ((hcopW_iff r₁ hr₁ r₂ hr₂ m).mpr h).1)]
      rw [Finset.sum_congr rfl hper_m, Finset.sum_comm]
      exact Finset.sum_congr rfl fun r₁ _ => Finset.sum_comm
    rw [hLHS_exp, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    set W := d * Nat.gcd r₁ r₂ * (r₁ / Nat.gcd r₁ r₂) * (r₂ / Nat.gcd r₁ r₂)
    set t₁ : ℂ := ((1 / (Nat.totient (d * r₁) : ℝ) : ℝ) : ℂ)
    set t₂ : ℂ := ((1 / (Nat.totient (d * r₂) : ℝ) : ℝ) : ℂ)
    have ht12 : (((1 / ((Nat.totient (d * r₁) : ℝ) * (Nat.totient (d * r₂) : ℝ)) : ℝ) : ℂ)) = t₁ * t₂ := by
      dsimp only [t₁, t₂]; push_cast; ring
    have hterm_m : ∀ m ∈ Finset.Icc 1 M_cap,
        (if m.Coprime W then
          ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) * (c d r₁ * starRingEnd ℂ (c d r₂)) *
            ((∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                β n₁ * ((if ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) then (1 : ℂ) else 0) - t₁)) *
             (∑ n₂ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₂)),
                starRingEnd ℂ (β n₂) * ((if ((d * r₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a d r₂) then (1 : ℂ) else 0) - t₂)))
        else 0) =
        (c d r₁ * starRingEnd ℂ (c d r₂) *
          ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
            ∑ n₂ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₂)),
              β n₁ * starRingEnd ℂ (β n₂) *
                (if m.Coprime W ∧ ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) ∧
                    ((d * r₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a d r₂) then
                  ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0)) -
        (c d r₁ * starRingEnd ℂ (c d r₂) * t₂ * starRingEnd ℂ (N_sum d r₂) *
          ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
            β n₁ * (if m.Coprime W ∧ ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) then
              ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0)) -
        (c d r₁ * starRingEnd ℂ (c d r₂) * t₁ * N_sum d r₁ *
          ∑ n₂ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₂)),
            starRingEnd ℂ (β n₂) * (if m.Coprime W ∧ ((d * r₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a d r₂) then
              ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0)) +
        (c d r₁ * starRingEnd ℂ (c d r₂) * (t₁ * t₂) * N_sum d r₁ * starRingEnd ℂ (N_sum d r₂) *
          (if m.Coprime W then ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0)) := by
      intro m _
      by_cases hmW : m.Coprime W
      · rw [ite_eq_left hmW, ite_eq_left hmW]
        set A₁ : ℂ := ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
          β n₁ * (if ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) then (1 : ℂ) else 0)
        set A₂ : ℂ := ∑ n₂ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₂)),
          starRingEnd ℂ (β n₂) * (if ((d * r₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a d r₂) then (1 : ℂ) else 0)
        have hL1 : (∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
              β n₁ * ((if ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) then (1 : ℂ) else 0) - t₁)) =
            A₁ - t₁ * N_sum d r₁ := by
          dsimp only [A₁, N_sum, type2S1Nsum]; simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
        have hL2 : (∑ n₂ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₂)),
              starRingEnd ℂ (β n₂) * ((if ((d * r₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a d r₂) then (1 : ℂ) else 0) - t₂)) =
            A₂ - t₂ * starRingEnd ℂ (N_sum d r₂) := by
          dsimp only [A₂, N_sum, type2S1Nsum]; simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, map_sum, Finset.mul_sum]
          congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
        have hR1 : (∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
              ∑ n₂ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₂)),
                β n₁ * starRingEnd ℂ (β n₂) *
                  (if m.Coprime W ∧ ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) ∧
                      ((d * r₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a d r₂) then
                    ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0)) =
            ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) * (A₁ * A₂) := by
          dsimp only [A₁, A₂]; rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n₂ _ => ?_
          by_cases h1 : ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁)
          · by_cases h2 : ((d * r₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a d r₂)
            · rw [ite_eq_left ⟨hmW, h1, h2⟩, ite_eq_left h1, ite_eq_left h2]; ring
            · rw [ite_eq_right (fun h => h2 h.2.2), ite_eq_left h1, ite_eq_right h2]; ring
          · rw [ite_eq_right (fun h => h1 h.2.1), ite_eq_right h1]; ring
        have hR2 : (∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
              β n₁ * (if m.Coprime W ∧ ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁) then
                ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0)) = ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) * A₁ := by
          dsimp only [A₁]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n₁ _ => ?_
          by_cases h1 : ((d * r₁ : ℕ) : ℤ) ∣ (((m * n₁ : ℕ) : ℤ) - a d r₁)
          · rw [ite_eq_left ⟨hmW, h1⟩, ite_eq_left h1]; ring
          · rw [ite_eq_right (fun h => h1 h.2), ite_eq_right h1]; ring
        have hR3 : (∑ n₂ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₂)),
              starRingEnd ℂ (β n₂) * (if m.Coprime W ∧ ((d * r₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a d r₂) then
                ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) else 0)) = ((dispPhi ((m : ℝ) / M) : ℝ) : ℂ) * A₂ := by
          dsimp only [A₂]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n₂ _ => ?_
          by_cases h2 : ((d * r₂ : ℕ) : ℤ) ∣ (((m * n₂ : ℕ) : ℤ) - a d r₂)
          · rw [ite_eq_left ⟨hmW, h2⟩, ite_eq_left h2]; ring
          · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h2]; ring
        rw [hL1, hL2, hR1, hR2, hR3]; ring
      · rw [ite_eq_right hmW]
        simp [hmW]
    rw [Finset.sum_congr rfl hterm_m, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    rw [ht12]
    refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) ?_) ?_
    · rw [← Finset.mul_sum, Finset.sum_comm]
      refine congrArg (_ * ·) (Finset.sum_congr rfl fun n₁ _ => ?_)
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun n₂ _ => (Finset.mul_sum _ _ _).symm
    · rw [← Finset.mul_sum, Finset.sum_comm]
      exact congrArg (_ * ·) (Finset.sum_congr rfl fun n₁ _ => (Finset.mul_sum _ _ _).symm)
    · rw [← Finset.mul_sum, Finset.sum_comm]
      exact congrArg (_ * ·) (Finset.sum_congr rfl fun n₂ _ => (Finset.mul_sum _ _ _).symm)
    · rw [← Finset.mul_sum]
  -- Step 3: Apply the 4 separated error bounds and combine via exact `M₀` cancellation!
  set J_R : ℕ := Nat.log 2 (2 * R) + 1
  set S1_h0 : ℂ := type2S1H0 D_set N_set R_set β a c M
  have hS3_err := type2S1_s3_err hC_cop hcop_pois hD hR hM hN hDq hDsub hRsub hτD hτR hac hNset
  have hS2_err := type2S1_s2_err hC_s2 hs2_pois hD hR hM hN hDq hDsub hRsub hτD hτR hac hNset
  have hS1_h0_err := type2S1_h0_err hC0 hF0_bd hD hR hP0 hF0 hM hN hDq hEgrh hDsub hRsub hτD hτR hac hNset hNrough hβ_grh
  have hS1_split := type2S1_tail_err hKdec hC_tr hdecK hD hR hM hN hT hDsub hRsub hac hNset hHof
  have hQ1_nn : 0 ≤ Q₁ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (dispPhi_nonneg _) (sq_nonneg _)
  have hQ1_norm : Q₁ = ‖(Q₁ : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hQ1_nn]
  set OscSum : ℂ := ∑ j ∈ Finset.range J_R, type2S1OscBlock D_set N_set R_set β a c M (2 ^ j) (H_of j)
  have hQ1_id : (Q₁ : ℂ) =
      (S₁ - S1_h0 - OscSum) + (S1_h0 - M₀) - (S₂ - M₀) - starRingEnd ℂ (S₂ - M₀) + (S₃ - M₀) + OscSum := by
    rw [hQ1_expand, map_sub, hM0_real]; ring
  have hQ1_le : Q₁ ≤
      32 * C_cop * N ^ 2 * D_q ^ 7 / (D : ℝ) +
      64 * C_s2 * (R : ℝ) * N ^ 2 * D_q ^ 3 +
      128 * C0 * M * N ^ 2 * D_q ^ 3 / ((D : ℝ) * (P₀ : ℝ)) +
      32 * C0 * M * N * D_q ^ 2 / (P₀ : ℝ) +
      256 * C0 * M * D_q ^ 4 * (F₀ : ℝ) / (D : ℝ) * (E_grh ^ 2 + D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) +
      8192 * C0 * M * D_q ^ 6 * N ^ 2 / ((D : ℝ) * (F₀ : ℝ)) +
      4096 * C0 * M * D_q ^ 6 * N * (J_R : ℝ) +
      64 * C_tr * (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) +
      ∑ j ∈ Finset.range J_R, ‖type2S1OscBlock D_set N_set R_set β a c M (2 ^ j) (H_of j)‖ := by
    have htri : ‖(Q₁ : ℂ)‖ ≤
        ‖S₁ - S1_h0 - OscSum‖ + ‖S1_h0 - M₀‖ + ‖S₂ - M₀‖ + ‖S₂ - M₀‖ + ‖S₃ - M₀‖ + ‖OscSum‖ := by
      rw [hQ1_id]
      have h1 := norm_add_le ((S₁ - S1_h0 - OscSum) + (S1_h0 - M₀) - (S₂ - M₀) - starRingEnd ℂ (S₂ - M₀) + (S₃ - M₀)) OscSum
      have h2 := norm_add_le ((S₁ - S1_h0 - OscSum) + (S1_h0 - M₀) - (S₂ - M₀) - starRingEnd ℂ (S₂ - M₀)) (S₃ - M₀)
      have h3 := norm_sub_le ((S₁ - S1_h0 - OscSum) + (S1_h0 - M₀) - (S₂ - M₀)) (starRingEnd ℂ (S₂ - M₀))
      have h4 := norm_sub_le ((S₁ - S1_h0 - OscSum) + (S1_h0 - M₀)) (S₂ - M₀)
      have h5 := norm_add_le (S₁ - S1_h0 - OscSum) (S1_h0 - M₀)
      have hconj_n : ‖starRingEnd ℂ (S₂ - M₀)‖ = ‖S₂ - M₀‖ := by rw [starRingEnd_apply, norm_star]
      linarith only [h1, h2, h3, h4, h5, hconj_n]
    have hosc_n : ‖OscSum‖ ≤ ∑ j ∈ Finset.range J_R, ‖type2S1OscBlock D_set N_set R_set β a c M (2 ^ j) (H_of j)‖ :=
      norm_sum_le _ _
    rw [hQ1_norm]
    linarith only [htri, hS1_split, hS1_h0_err, hS2_err, hS3_err, hosc_n]
  refine hCS.trans (mul_le_mul_of_nonneg_left (hQ1_le.trans ?_) (by positivity))
  -- Absorb each numerical constant into `C_big`!
  have hC_cop_le : 32 * C_cop ≤ C_big := le_max_left _ _
  have hC_s2_le : 64 * C_s2 ≤ C_big := by
    have h1 : 64 * C_s2 ≤ 128 * C_s2 := by linarith
    exact h1.trans (le_trans (le_max_left _ _) (le_max_right _ _))
  have hC0_le : 8192 * C0 ≤ C_big := by
    have h1 : 8192 * C0 ≤ 16384 * C0 := by linarith
    exact h1.trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hC_tr_le : 64 * C_tr ≤ C_big :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hm1 : 32 * C_cop * (N ^ 2 * D_q ^ 7 / (D : ℝ)) ≤ C_big * (N ^ 2 * D_q ^ 7 / (D : ℝ)) :=
    mul_le_mul_of_nonneg_right hC_cop_le (by positivity)
  have hm2 : 64 * C_s2 * ((R : ℝ) * N ^ 2 * D_q ^ 3) ≤ C_big * ((R : ℝ) * N ^ 2 * D_q ^ 3) :=
    mul_le_mul_of_nonneg_right hC_s2_le (by positivity)
  have hm3 : 128 * C0 * (M * N ^ 2 * D_q ^ 3 / ((D : ℝ) * (P₀ : ℝ))) ≤
      C_big * (M * N ^ 2 * D_q ^ 3 / ((D : ℝ) * (P₀ : ℝ))) :=
    mul_le_mul_of_nonneg_right (by linarith only [hC0_le, hC0]) (by positivity)
  have hm4 : 32 * C0 * (M * N * D_q ^ 2 / (P₀ : ℝ)) ≤ C_big * (M * N * D_q ^ 2 / (P₀ : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith only [hC0_le, hC0]) (by positivity)
  have hm5 : 256 * C0 * (M * D_q ^ 4 * (F₀ : ℝ) / (D : ℝ) * (E_grh ^ 2 + D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2)) ≤
      C_big * (M * D_q ^ 4 * (F₀ : ℝ) / (D : ℝ) * (E_grh ^ 2 + D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2)) :=
    mul_le_mul_of_nonneg_right (by linarith only [hC0_le, hC0]) (by positivity)
  have hm6 : 8192 * C0 * (M * D_q ^ 6 * N ^ 2 / ((D : ℝ) * (F₀ : ℝ))) ≤
      C_big * (M * D_q ^ 6 * N ^ 2 / ((D : ℝ) * (F₀ : ℝ))) :=
    mul_le_mul_of_nonneg_right hC0_le (by positivity)
  have hm7 : 4096 * C0 * (M * D_q ^ 6 * N * (J_R : ℝ)) ≤ C_big * (M * D_q ^ 6 * N * (J_R : ℝ)) :=
    mul_le_mul_of_nonneg_right (by linarith only [hC0_le, hC0]) (by positivity)
  have hm8 : 64 * C_tr * ((D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) ≤
      C_big * ((D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) :=
    mul_le_mul_of_nonneg_right hC_tr_le (by positivity)
  have hr1 : 32 * C_cop * N ^ 2 * D_q ^ 7 / (D : ℝ) = 32 * C_cop * (N ^ 2 * D_q ^ 7 / (D : ℝ)) := by ring
  have hr2 : 64 * C_s2 * (R : ℝ) * N ^ 2 * D_q ^ 3 = 64 * C_s2 * ((R : ℝ) * N ^ 2 * D_q ^ 3) := by ring
  have hr3 : 128 * C0 * M * N ^ 2 * D_q ^ 3 / ((D : ℝ) * (P₀ : ℝ)) = 128 * C0 * (M * N ^ 2 * D_q ^ 3 / ((D : ℝ) * (P₀ : ℝ))) := by ring
  have hr4 : 32 * C0 * M * N * D_q ^ 2 / (P₀ : ℝ) = 32 * C0 * (M * N * D_q ^ 2 / (P₀ : ℝ)) := by ring
  have hr5 : 256 * C0 * M * D_q ^ 4 * (F₀ : ℝ) / (D : ℝ) * (E_grh ^ 2 + D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) =
      256 * C0 * (M * D_q ^ 4 * (F₀ : ℝ) / (D : ℝ) * (E_grh ^ 2 + D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2)) := by ring
  have hr6 : 8192 * C0 * M * D_q ^ 6 * N ^ 2 / ((D : ℝ) * (F₀ : ℝ)) = 8192 * C0 * (M * D_q ^ 6 * N ^ 2 / ((D : ℝ) * (F₀ : ℝ))) := by ring
  have hr7 : 4096 * C0 * M * D_q ^ 6 * N * (J_R : ℝ) = 4096 * C0 * (M * D_q ^ 6 * N * (J_R : ℝ)) := by ring
  have hr8 : 64 * C_tr * (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) =
      64 * C_tr * ((D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) := by ring
  have hdist : C_big * (N ^ 2 * D_q ^ 7 / (D : ℝ) + (R : ℝ) * N ^ 2 * D_q ^ 3 +
      M * N ^ 2 * D_q ^ 3 / ((D : ℝ) * (P₀ : ℝ)) + M * N * D_q ^ 2 / (P₀ : ℝ) +
      M * D_q ^ 4 * (F₀ : ℝ) / (D : ℝ) * (E_grh ^ 2 + D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2) +
      M * D_q ^ 6 * N ^ 2 / ((D : ℝ) * (F₀ : ℝ)) + M * D_q ^ 6 * N * (J_R : ℝ) +
      (D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) =
      C_big * (N ^ 2 * D_q ^ 7 / (D : ℝ)) + C_big * ((R : ℝ) * N ^ 2 * D_q ^ 3) +
      C_big * (M * N ^ 2 * D_q ^ 3 / ((D : ℝ) * (P₀ : ℝ))) + C_big * (M * N * D_q ^ 2 / (P₀ : ℝ)) +
      C_big * (M * D_q ^ 4 * (F₀ : ℝ) / (D : ℝ) * (E_grh ^ 2 + D_q ^ 4 * N ^ 2 / (P₀ : ℝ) ^ 2)) +
      C_big * (M * D_q ^ 6 * N ^ 2 / ((D : ℝ) * (F₀ : ℝ))) + C_big * (M * D_q ^ 6 * N * (J_R : ℝ)) +
      C_big * ((D : ℝ) * (R : ℝ) ^ 2 * N ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) := by ring
  linarith only [hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hdist]

end
end MaynardPascadi.Part1Type2S1
