import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1Type2S2LargeG

/-!
`Part1Type2S2`: Stage-2 Cauchy–Schwarz, smoothing in `n₂`, and 1D Poisson summation in `n₂`
for Part 1 Type II dispersion (`part1_type2_stage2_bound`).
Re-exports `part1_type2_stage2_largeG_bound` from `Part1Type2S2LargeG`.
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

/-! ### 2. Main Stage-2 Cauchy–Schwarz + 1D Poisson reduction -/

set_option maxHeartbeats 1200000 in
/-- Stage-2 reduction on `type2S1OscBlock` for active dyadic `G` (`2 * G * H_G ≤ R`, `N < D * R`):
reduces `‖type2S1OscBlock‖ ^ 2` via Cauchy–Schwarz in `(d, g, r₂, n₂)`, smoothing in `n₂`,
1D Poisson in `n₂`, and `type2_s2_l0_bound` to explicit error terms plus `‖type2S2OscBlock‖`. -/
theorem part1_type2_stage2_bound (K_dec : ℕ) (hKdec : 2 ≤ K_dec) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {D R G H_G L_G : ℕ} {M N T_trunc : ℝ}
        {D_set N_set : Finset ℕ} {R_set : ℕ → Finset ℕ}
        {β : ℕ → ℂ} {a : ℕ → ℕ → ℤ} {c : ℕ → ℕ → ℂ},
        1 ≤ D → 1 ≤ R → 1 ≤ G → 1 ≤ H_G → 1 ≤ L_G →
        1 ≤ M → 1 ≤ N → 1 ≤ T_trunc →
        2 * G * H_G ≤ R →
        N < (D : ℝ) * (R : ℝ) →
        4 * (D : ℝ) * (R : ℝ) / N * T_trunc ≤ (L_G : ℝ) →
        D_set ⊆ Finset.Icc D (2 * D) →
        (∀ d ∈ D_set, R_set d ⊆ (Finset.Icc R (2 * R)).filter (fun r : ℕ => Squarefree r ∧ d.Coprime r)) →
        (∀ d ∈ D_set, ∀ r ∈ R_set d, (a d r).natAbs.Coprime (d * r) ∧ ‖c d r‖ ≤ 1) →
        (∀ n ∈ N_set, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ ‖β n‖ ≤ 1) →
        ‖type2S1OscBlock D_set N_set R_set β a c M G H_G‖ ^ 2 ≤
          C * (M ^ 2 * N / ((D : ℝ) * (R : ℝ))) *
            (N ^ 2 * (H_G : ℝ) ^ 2 +
             (H_G : ℝ) * N ^ 3 / ((D : ℝ) * (G : ℝ)) +
             (D : ℝ) * (R : ℝ) ^ 2 / (G : ℝ) * N ^ 2 * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) +
             ‖type2S2OscBlock D_set N_set R_set β a c M N G H_G L_G‖) := by
  obtain ⟨C0, hC0, hdec0⟩ := schwartz_fourier_decay dispPhiS 0
  obtain ⟨C_tr, hC_tr, hdecK⟩ := schwartz_fourier_decay dispPhiS K_dec
  have hF_bd : ∀ ξ : ℝ, ‖𝓕 (dispPhiS : ℝ → ℂ) ξ‖ ≤ C0 := fun ξ => by
    simpa using hdec0 ξ
  set C_big : ℝ := 8 * max 1 (max (512 * C0 ^ 3) (2048 * C0 ^ 2 * C_tr))
  refine ⟨C_big, by positivity, ?_⟩
  intro D R G H_G L_G M N T_trunc D_set N_set R_set β a c
    hD hR hG hHG hLG hM hN hT hHG_small hN_lt_DR hLG_ge hDsub hRsub hac hNset
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hGpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG
  have hMpos : (0 : ℝ) < M := by linarith
  have hNpos : (0 : ℝ) < N := by linarith
  set N_cap : ℕ := ⌈3 * N⌉₊
  have hDcard : (D_set.card : ℝ) ≤ 2 * (D : ℝ) := by
    have : D_set.card ≤ 2 * D := (Finset.card_le_card hDsub).trans (by rw [Nat.card_Icc]; omega)
    exact_mod_cast this
  have hNcard : (N_set.card : ℝ) ≤ 2 * N := by
    have hsub : N_set ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := fun n hn =>
      Finset.mem_Icc.mpr ⟨by have : (1 : ℝ) ≤ (n : ℝ) := hN.trans (hNset n hn).1; exact_mod_cast this,
        Nat.le_floor (hNset n hn).2.1⟩
    have hcN : N_set.card ≤ ⌊2 * N⌋₊ := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    exact (by exact_mod_cast hcN : (N_set.card : ℝ) ≤ (⌊2 * N⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  -- Define inner Stage-2 sum `X d g r₂ n₂`
  let X : ℕ → ℕ → ℕ → ℕ → ℂ := fun d g r₂ n₂ =>
    let s₂ := r₂ / g
    ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g),
      let s₁ := r₁ / g
      c d r₁ * (((1 / (s₁ : ℝ) : ℝ) : ℂ)) *
        ∑ n₁ ∈ N_set.filter (fun n₁ : ℕ => n₁.Coprime (d * r₁) ∧
            ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
          β n₁ *
            ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
              𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * s₁ * s₂ : ℕ) : ℝ)) *
                (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                  type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                  type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h)
  -- Step 1: Rewrite `type2S1OscBlock` as outer sum over `(d, g, r₂, n₂)` and apply Cauchy–Schwarz!
  have hrew_block : type2S1OscBlock D_set N_set R_set β a c M G H_G =
      ∑ d ∈ D_set, ∑ g ∈ Finset.Ico G (2 * G), ∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => g ∣ r₂),
        ∑ n₂ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₂)),
          (starRingEnd ℂ (c d r₂) * (((M / ((d * r₂ : ℕ) : ℝ) : ℝ) : ℂ)) * starRingEnd ℂ (β n₂)) *
            X d g r₂ n₂ := by
    unfold type2S1OscBlock
    refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun g hg => ?_
    have hg1 : 1 ≤ g := by have := (Finset.mem_Ico.mp hg).1; omega
    -- Swap `(r₁, r₂)` to `(r₂, r₁)` using `g ∣ r₁ ∧ gcd r₁ r₂ = g ↔ g ∣ r₂ ∧ gcd r₁ r₂ = g`
    have hswap_r : ∀ f : ℕ → ℕ → ℂ,
        (∑ r₁ ∈ (R_set d).filter (fun r₁ => g ∣ r₁), ∑ r₂ ∈ (R_set d).filter (fun r₂ => Nat.gcd r₁ r₂ = g), f r₁ r₂) =
        ∑ r₂ ∈ (R_set d).filter (fun r₂ => g ∣ r₂), ∑ r₁ ∈ (R_set d).filter (fun r₁ => Nat.gcd r₁ r₂ = g), f r₁ r₂ := fun f => by
      simp_rw [Finset.sum_filter]
      have hL : (∑ r₁ ∈ R_set d, if g ∣ r₁ then ∑ r₂ ∈ R_set d, if Nat.gcd r₁ r₂ = g then f r₁ r₂ else 0 else 0) =
          ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d, if g ∣ r₁ ∧ Nat.gcd r₁ r₂ = g then f r₁ r₂ else 0 :=
        Finset.sum_congr rfl fun r₁ _ => by by_cases h : g ∣ r₁ <;> simp [h]
      have hR' : (∑ r₂ ∈ R_set d, if g ∣ r₂ then ∑ r₁ ∈ R_set d, if Nat.gcd r₁ r₂ = g then f r₁ r₂ else 0 else 0) =
          ∑ r₂ ∈ R_set d, ∑ r₁ ∈ R_set d, if g ∣ r₂ ∧ Nat.gcd r₁ r₂ = g then f r₁ r₂ else 0 :=
        Finset.sum_congr rfl fun r₂ _ => by by_cases h : g ∣ r₂ <;> simp [h]
      rw [hL, hR', Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun r₁ _ => ?_
      by_cases hgcd : Nat.gcd r₁ r₂ = g
      · have hd1 : g ∣ r₁ := hgcd ▸ Nat.gcd_dvd_left r₁ r₂
        have hd2 : g ∣ r₂ := hgcd ▸ Nat.gcd_dvd_right r₁ r₂
        simp [hd1, hd2, hgcd]
      · simp [hgcd]
    rw [hswap_r]
    refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
    obtain ⟨hr2m, hgr2⟩ := Finset.mem_filter.mp hr₂
    have hgs2 : g * (r₂ / g) = r₂ := Nat.mul_div_cancel' hgr2
    dsimp only [X]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
    obtain ⟨hr1m, hgcd⟩ := Finset.mem_filter.mp hr₁
    have hgr1 : g ∣ r₁ := hgcd ▸ Nat.gcd_dvd_left r₁ r₂
    have hr1I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hr1m)).1
    have hr2I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hr2m)).1
    have hdI := Finset.mem_Icc.mp (hDsub hd)
    have hW_eq : d * g * (r₁ / g) * (r₂ / g) = d * r₂ * (r₁ / g) := by
      calc d * g * (r₁ / g) * (r₂ / g) = d * (g * (r₂ / g)) * (r₁ / g) := by ring
        _ = d * r₂ * (r₁ / g) := by rw [hgs2]
    have hMW_fac : (((M / ((d * g * (r₁ / g) * (r₂ / g) : ℕ) : ℝ) : ℝ) : ℂ)) =
        (((M / ((d * r₂ : ℕ) : ℝ) : ℝ) : ℂ)) * (((1 / ((r₁ / g : ℕ) : ℝ) : ℝ) : ℂ)) := by
      rw [hW_eq, ← Complex.ofReal_mul]; congr 1
      have h1 : ((d * r₂ * (r₁ / g) : ℕ) : ℝ) = ((d * r₂ : ℕ) : ℝ) * ((r₁ / g : ℕ) : ℝ) := by push_cast; ring
      rw [h1]; ring
    -- Swap `(n₁, n₂)`!
    have hswap_n : ∀ F : ℕ → ℕ → ℂ,
        (∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
          ∑ n₂ ∈ N_set.filter (fun n₂ : ℕ => n₂.Coprime (d * r₂) ∧
              ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))), F n₁ n₂) =
        ∑ n₂ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₂)),
          ∑ n₁ ∈ N_set.filter (fun n₁ : ℕ => n₁.Coprime (d * r₁) ∧
              ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))), F n₁ n₂ := fun F => by
      simp_rw [Finset.sum_filter]
      have hL : (∑ n₁ ∈ N_set, if n₁.Coprime (d * r₁) then
            ∑ n₂ ∈ N_set, if n₂.Coprime (d * r₂) ∧ ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ)) then F n₁ n₂ else 0 else 0) =
          ∑ n₁ ∈ N_set, ∑ n₂ ∈ N_set,
            if n₁.Coprime (d * r₁) ∧ n₂.Coprime (d * r₂) ∧ ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ)) then F n₁ n₂ else 0 :=
        Finset.sum_congr rfl fun n₁ _ => by
          by_cases h : n₁.Coprime (d * r₁)
          · rw [ite_eq_left h]
            exact Finset.sum_congr rfl fun n₂ _ => if_congr (by tauto) rfl rfl
          · rw [ite_eq_right h]; symm
            exact Finset.sum_eq_zero fun n₂ _ => ite_eq_right (by tauto)
      have hR' : (∑ n₂ ∈ N_set, if n₂.Coprime (d * r₂) then
            ∑ n₁ ∈ N_set, if n₁.Coprime (d * r₁) ∧ ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ)) then F n₁ n₂ else 0 else 0) =
          ∑ n₂ ∈ N_set, ∑ n₁ ∈ N_set,
            if n₂.Coprime (d * r₂) ∧ n₁.Coprime (d * r₁) ∧ ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ)) then F n₁ n₂ else 0 :=
        Finset.sum_congr rfl fun n₂ _ => by
          by_cases h : n₂.Coprime (d * r₂)
          · rw [ite_eq_left h]
            exact Finset.sum_congr rfl fun n₁ _ => if_congr (by tauto) rfl rfl
          · rw [ite_eq_right h]; symm
            exact Finset.sum_eq_zero fun n₁ _ => ite_eq_right (by tauto)
      rw [hL, hR', Finset.sum_comm]
      exact Finset.sum_congr rfl fun n₂ _ => Finset.sum_congr rfl fun n₁ _ =>
        if_congr (by tauto) rfl rfl
    rw [hswap_n]
    refine Finset.sum_congr rfl fun n₂ _ => Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun h _ => ?_
    rw [hMW_fac]; ring
  -- Apply CS directly via `Finset.sum_sigma`!
  set Ω := D_set.sigma fun d => (Finset.Ico G (2 * G)).sigma fun g =>
    ((R_set d).filter (fun r₂ : ℕ => g ∣ r₂)).sigma fun r₂ =>
      N_set.filter (fun n : ℕ => n.Coprime (d * r₂))
  have hsum_Ω : type2S1OscBlock D_set N_set R_set β a c M G H_G =
      ∑ w ∈ Ω,
        (starRingEnd ℂ (c w.1 w.2.2.1) * (((M / ((w.1 * w.2.2.1 : ℕ) : ℝ) : ℝ) : ℂ)) *
          starRingEnd ℂ (β w.2.2.2)) * X w.1 w.2.1 w.2.2.1 w.2.2.2 := by
    rw [hrew_block]
    dsimp only [Ω]
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_sigma]
  have hΩ_L2 : (∑ w ∈ Ω,
        ‖starRingEnd ℂ (c w.1 w.2.2.1) * (((M / ((w.1 * w.2.2.1 : ℕ) : ℝ) : ℝ) : ℂ)) *
          starRingEnd ℂ (β w.2.2.2)‖ ^ 2) ≤ 8 * M ^ 2 * N / ((D : ℝ) * (R : ℝ)) := by
    have hcard_Ω : (Ω.card : ℝ) ≤ 8 * (D : ℝ) * (R : ℝ) * N := by
      dsimp only [Ω]
      rw [Finset.card_sigma]
      have h1 : ∀ d ∈ D_set,
          ((((Finset.Ico G (2 * G)).sigma fun g =>
              ((R_set d).filter (fun r₂ : ℕ => g ∣ r₂)).sigma fun r₂ =>
                N_set.filter (fun n : ℕ => n.Coprime (d * r₂))).card : ℕ) : ℝ) ≤ 4 * (R : ℝ) * N := by
        intro d hd
        rw [Finset.card_sigma, Nat.cast_sum]
        have h2 : ∀ g ∈ Finset.Ico G (2 * G),
            (((((R_set d).filter (fun r₂ : ℕ => g ∣ r₂)).sigma fun r₂ =>
                N_set.filter (fun n : ℕ => n.Coprime (d * r₂))).card : ℕ) : ℝ) ≤ 4 * (R : ℝ) * N / (G : ℝ) := by
          intro g hg
          have hgI := Finset.mem_Ico.mp hg
          have hg1 : 1 ≤ g := by omega
          rw [Finset.card_sigma, Nat.cast_sum]
          have hrg_card : (((R_set d).filter (fun r₂ => g ∣ r₂)).card : ℝ) ≤ 2 * (R : ℝ) / (G : ℝ) := by
            have hsub : (R_set d).filter (fun r => g ∣ r) ⊆ (Finset.Icc 1 (2 * R / g)).image (fun k => g * k) := by
              intro r hr
              obtain ⟨hrm, hgr⟩ := Finset.mem_filter.mp hr
              have hrI := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hrm)).1
              refine Finset.mem_image.mpr ⟨r / g, Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hgr) hg1,
                (Nat.le_div_iff_mul_le hg1).mpr (by rw [mul_comm, Nat.mul_div_cancel' hgr]; exact hrI.2)⟩,
                Nat.mul_div_cancel' hgr⟩
            have hc : ((R_set d).filter (fun r => g ∣ r)).card ≤ 2 * R / g :=
              (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel]))
            calc (((R_set d).filter (fun r => g ∣ r)).card : ℝ)
                ≤ ((2 * R / g : ℕ) : ℝ) := by exact_mod_cast hc
              _ ≤ 2 * (R : ℝ) / (g : ℝ) := by
                  simpa [Nat.cast_mul] using (Nat.cast_div_le (m := 2 * R) (n := g) (α := ℝ))
              _ ≤ 2 * (R : ℝ) / (G : ℝ) :=
                  div_le_div_of_nonneg_left (by positivity) hGpos (by exact_mod_cast hgI.1)
          calc ∑ r₂ ∈ (R_set d).filter (fun r₂ => g ∣ r₂), ((N_set.filter (fun n => n.Coprime (d * r₂))).card : ℝ)
              ≤ ∑ _r₂ ∈ (R_set d).filter (fun r₂ => g ∣ r₂), (2 * N) :=
                Finset.sum_le_sum fun _ _ => (by exact_mod_cast Finset.card_filter_le _ _ : _ ≤ (N_set.card : ℝ)).trans hNcard
            _ = (((R_set d).filter (fun r₂ => g ∣ r₂)).card : ℝ) * (2 * N) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 * (R : ℝ) / (G : ℝ)) * (2 * N) := mul_le_mul_of_nonneg_right hrg_card (by positivity)
            _ = 4 * (R : ℝ) * N / (G : ℝ) := by ring
        have hGcard : ((Finset.Ico G (2 * G)).card : ℝ) = (G : ℝ) := by
          have : (Finset.Ico G (2 * G)).card = G := by rw [Nat.card_Ico]; omega
          exact_mod_cast this
        calc _ ≤ ∑ _g ∈ Finset.Ico G (2 * G), (4 * (R : ℝ) * N / (G : ℝ)) := Finset.sum_le_sum h2
          _ = (G : ℝ) * (4 * (R : ℝ) * N / (G : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul, hGcard]
          _ = 4 * (R : ℝ) * N := by field_simp [hGpos.ne']
      rw [Nat.cast_sum]
      calc _ ≤ ∑ _d ∈ D_set, (4 * (R : ℝ) * N) := Finset.sum_le_sum h1
        _ = (D_set.card : ℝ) * (4 * (R : ℝ) * N) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (D : ℝ)) * (4 * (R : ℝ) * N) := mul_le_mul_of_nonneg_right hDcard (by positivity)
        _ = 8 * (D : ℝ) * (R : ℝ) * N := by ring
    have hpt_w : ∀ w ∈ Ω,
        ‖starRingEnd ℂ (c w.1 w.2.2.1) * (((M / ((w.1 * w.2.2.1 : ℕ) : ℝ) : ℝ) : ℂ)) *
          starRingEnd ℂ (β w.2.2.2)‖ ^ 2 ≤ (M / ((D : ℝ) * (R : ℝ))) ^ 2 := by
      intro w hw
      obtain ⟨hd, hw2⟩ := Finset.mem_sigma.mp hw
      obtain ⟨hg, hw3⟩ := Finset.mem_sigma.mp hw2
      obtain ⟨hr2, hn2⟩ := Finset.mem_sigma.mp hw3
      have hdI := Finset.mem_Icc.mp (hDsub hd)
      have hr2m := (Finset.mem_filter.mp hr2).1
      have hr2I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub w.1 hd hr2m)).1
      have hn2m := (Finset.mem_filter.mp hn2).1
      have hdr_ge : (D : ℝ) * (R : ℝ) ≤ ((w.1 * w.2.2.1 : ℕ) : ℝ) := by
        rw [Nat.cast_mul]; exact mul_le_mul (by exact_mod_cast hdI.1) (by exact_mod_cast hr2I.1) (by positivity) (by positivity)
      simp only [norm_mul, starRingEnd_apply, norm_star, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : 0 ≤ M / ((w.1 * w.2.2.1 : ℕ) : ℝ))]
      have h1 : ‖c w.1 w.2.2.1‖ * (M / ((w.1 * w.2.2.1 : ℕ) : ℝ)) * ‖β w.2.2.2‖ ≤
          M / ((D : ℝ) * (R : ℝ)) := by
        calc _ ≤ 1 * (M / ((D : ℝ) * (R : ℝ))) * 1 :=
              mul_le_mul (mul_le_mul (hac w.1 hd w.2.2.1 hr2m).2
                (div_le_div_of_nonneg_left hMpos.le (by positivity) hdr_ge) (by positivity) zero_le_one)
                (hNset w.2.2.2 hn2m).2.2 (norm_nonneg _) (by positivity)
          _ = M / ((D : ℝ) * (R : ℝ)) := by ring
      exact pow_le_pow_left₀ (by positivity) h1 2
    calc _ ≤ ∑ _w ∈ Ω, (M / ((D : ℝ) * (R : ℝ))) ^ 2 := Finset.sum_le_sum hpt_w
      _ = (Ω.card : ℝ) * (M / ((D : ℝ) * (R : ℝ))) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (8 * (D : ℝ) * (R : ℝ) * N) * (M / ((D : ℝ) * (R : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_right hcard_Ω (by positivity)
      _ = 8 * M ^ 2 * N / ((D : ℝ) * (R : ℝ)) := by field_simp [hDpos.ne', hRpos.ne']
  have hCS_step : ‖type2S1OscBlock D_set N_set R_set β a c M G H_G‖ ^ 2 ≤
      (8 * M ^ 2 * N / ((D : ℝ) * (R : ℝ))) *
        ∑ d ∈ D_set, ∑ g ∈ Finset.Ico G (2 * G), ∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => g ∣ r₂),
          ∑ n₂ ∈ (Finset.Icc 1 N_cap).filter (fun n : ℕ => n.Coprime (d * r₂)),
            dispPhi ((n₂ : ℝ) / N) * ‖X d g r₂ n₂‖ ^ 2 := by
    have hcs1 : ‖type2S1OscBlock D_set N_set R_set β a c M G H_G‖ ^ 2 ≤
        (∑ w ∈ Ω, ‖starRingEnd ℂ (c w.1 w.2.2.1) * (((M / ((w.1 * w.2.2.1 : ℕ) : ℝ) : ℝ) : ℂ)) *
          starRingEnd ℂ (β w.2.2.2)‖ ^ 2) * ∑ w ∈ Ω, ‖X w.1 w.2.1 w.2.2.1 w.2.2.2‖ ^ 2 := by
      rw [hsum_Ω]
      have h1 : ‖∑ w ∈ Ω,
          (starRingEnd ℂ (c w.1 w.2.2.1) * (((M / ((w.1 * w.2.2.1 : ℕ) : ℝ) : ℝ) : ℂ)) *
            starRingEnd ℂ (β w.2.2.2)) * X w.1 w.2.1 w.2.2.1 w.2.2.2‖ ≤ ∑ w ∈ Ω,
          ‖starRingEnd ℂ (c w.1 w.2.2.1) * (((M / ((w.1 * w.2.2.1 : ℕ) : ℝ) : ℝ) : ℂ)) *
            starRingEnd ℂ (β w.2.2.2)‖ * ‖X w.1 w.2.1 w.2.2.1 w.2.2.2‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    have hsmooth : (∑ w ∈ Ω, ‖X w.1 w.2.1 w.2.2.1 w.2.2.2‖ ^ 2) ≤
        ∑ d ∈ D_set, ∑ g ∈ Finset.Ico G (2 * G), ∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => g ∣ r₂),
          ∑ n₂ ∈ (Finset.Icc 1 N_cap).filter (fun n : ℕ => n.Coprime (d * r₂)),
            dispPhi ((n₂ : ℝ) / N) * ‖X d g r₂ n₂‖ ^ 2 := by
      dsimp only [Ω]
      simp_rw [Finset.sum_sigma]
      refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun g _ => Finset.sum_le_sum fun r₂ _ => ?_
      have hsub : N_set.filter (fun n : ℕ => n.Coprime (d * r₂)) ⊆
          (Finset.Icc 1 N_cap).filter (fun n : ℕ => n.Coprime (d * r₂)) := by
        intro n₂ hn₂
        obtain ⟨hnN, hnc⟩ := Finset.mem_filter.mp hn₂
        have hnI := hNset n₂ hnN
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hnc⟩
        · have : (1 : ℝ) ≤ (n₂ : ℝ) := hN.trans hnI.1; exact_mod_cast this
        · have : (n₂ : ℝ) ≤ 3 * N := by linarith [hnI.2.1]
          exact Nat.le_ceil _ |>.trans' (by exact_mod_cast (by linarith [Nat.le_ceil (3 * N)] : (n₂ : ℝ) ≤ (N_cap : ℝ)))
      calc ∑ n₂ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₂)), ‖X d g r₂ n₂‖ ^ 2
          = ∑ n₂ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₂)), dispPhi ((n₂ : ℝ) / N) * ‖X d g r₂ n₂‖ ^ 2 := by
            refine Finset.sum_congr rfl fun n₂ hn₂ => ?_
            have hnI := hNset n₂ (Finset.mem_filter.mp hn₂).1
            have hmem : (n₂ : ℝ) / N ∈ Set.Icc (1 : ℝ) 2 :=
              ⟨(one_le_div hNpos).mpr hnI.1, (div_le_iff₀ hNpos).mpr hnI.2.1⟩
            rw [dispPhi_eq_one hmem, one_mul]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun n₂ _ _ =>
            mul_nonneg (dispPhi_nonneg _) (sq_nonneg _)
    exact hcs1.trans (mul_le_mul hΩ_L2 hsmooth (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  -- Step 2: Expand smoothed `∑_{d, g, r₂, n₂} dispPhi(n₂/N) * ‖X‖²`, apply `type2_poisson_n2_eq`!
  set S2_R : ℝ := ∑ d ∈ D_set, ∑ g ∈ Finset.Ico G (2 * G), ∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => g ∣ r₂),
    ∑ n₂ ∈ (Finset.Icc 1 N_cap).filter (fun n : ℕ => n.Coprime (d * r₂)),
      dispPhi ((n₂ : ℝ) / N) * ‖X d g r₂ n₂‖ ^ 2
  have hS2_nn : 0 ≤ S2_R := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (dispPhi_nonneg _) (sq_nonneg _)
  -- Rewrite `(S2_R : ℂ)` via `type2_poisson_n2_eq` as `L0 + Osc + Tail`!
  have hS2_diff : ‖((S2_R : ℝ) : ℂ) -
      (type2S2L0Sum D_set N_set R_set β a c M N G H_G +
       type2S2OscBlock D_set N_set R_set β a c M N G H_G L_G)‖ ≤
      2048 * C0 ^ 2 * C_tr * ((D : ℝ) * (R : ℝ) ^ 2 / (G : ℝ)) * N ^ 2 * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) := by
    -- Express `((S2_R : ℝ) : ℂ)` per `(d, g, r₂)` via `type2_poisson_n2_eq`!
    have hper_dgr2 : ∀ d ∈ D_set, ∀ g ∈ Finset.Ico G (2 * G), ∀ r₂ ∈ (R_set d).filter (fun r₂ => g ∣ r₂),
        let s₂ := r₂ / g
        (((∑ n₂ ∈ (Finset.Icc 1 N_cap).filter (fun n : ℕ => n.Coprime (d * r₂)),
            dispPhi ((n₂ : ℝ) / N) * ‖X d g r₂ n₂‖ ^ 2 : ℝ) : ℂ)) =
        ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g),
          ∑ r₁' ∈ (R_set d).filter (fun r₁' : ℕ => Nat.gcd r₁' r₂ = g),
            let s₁ := r₁ / g; let s₁' := r₁' / g
            c d r₁ * starRingEnd ℂ (c d r₁') * (((1 / ((s₁ : ℝ) * (s₁' : ℝ)) : ℝ) : ℂ)) *
              ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                    ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ))),
                  β n₁ * starRingEnd ℂ (β n₁') *
                    ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                      ∑ h' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                        𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * s₁ * s₂ : ℕ) : ℝ)) *
                          starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((h' : ℝ) * M / ((d * g * s₁' * s₂ : ℕ) : ℝ))) *
                          (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                            starRingEnd ℂ (type2PhaseDG d g s₁' s₂ n₁' (a d r₁') h')) *
                          (type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                            starRingEnd ℂ (type2PhaseS1 d g s₁' s₂ n₁' (a d r₁') h')) *
                          if hcop : 1 ≤ d * g ∧ 1 ≤ s₂ ∧ (d * g).Coprime s₂ ∧
                              s₁.Coprime s₂ ∧ s₁'.Coprime s₂ ∧ (a d r₁).natAbs.Coprime (d * g) then
                            let : NeZero (d * g) := ⟨by omega⟩
                            let : NeZero s₂ := ⟨by omega⟩
                            let x0 : ZMod (d * g) :=
                              (a d r₂ : ZMod (d * g)) * (n₁ : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹
                            let B : ZMod s₂ :=
                              ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.1)⁻¹ : ZMod s₂) -
                               (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.1)⁻¹ : ZMod s₂)) *
                              (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.1)⁻¹ : ZMod s₂)
                            (((N / ((d * g * s₂ : ℕ) : ℝ) : ℝ) : ℂ)) *
                              ∑' ℓ : ℤ,
                                𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / ((d * g * s₂ : ℕ) : ℝ)) *
                                  ZMod.stdAddChar ((x0 * (ℓ : ZMod (d * g))) *
                                    (↑(ZMod.unitOfCoprime s₂ hcop.2.2.1.symm)⁻¹ : ZMod (d * g))) *
                                  kloostermanSum s₂
                                    ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.1)⁻¹ : ZMod s₂)) B
                          else 0 := by
      intro d hd g hg r₂ hr₂
      dsimp only
      obtain ⟨hr2m, hgr2⟩ := Finset.mem_filter.mp hr₂
      obtain ⟨hr2I, hsq2, hdr2⟩ := Finset.mem_filter.mp (hRsub d hd hr2m)
      have hdI := Finset.mem_Icc.mp (hDsub hd)
      have hgI := Finset.mem_Ico.mp hg
      have hd1 : 1 ≤ d := by omega
      have hg1 : 1 ≤ g := by omega
      have hdg1 : 1 ≤ d * g := Nat.mul_pos hd1 hg1
      have hr2_pos : 1 ≤ r₂ := by have := (Finset.mem_Icc.mp hr2I).1; omega
      set s₂ := r₂ / g
      have hgs2 : g * s₂ = r₂ := Nat.mul_div_cancel' hgr2
      have hs2 : 1 ≤ s₂ := Nat.div_pos (Nat.le_of_dvd hr2_pos hgr2) hg1
      have hdg_s2 : (d * g).Coprime s₂ := by
        have hds2 : d.Coprime s₂ := hdr2.coprime_dvd_right ⟨g, by rw [mul_comm, hgs2]⟩
        have hgs2c : g.Coprime s₂ := by
          rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
          obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
          have hpp : p * p ∣ r₂ := by
            rw [← hgs2]; exact mul_dvd_mul (hpg.trans (Nat.gcd_dvd_left g s₂)) (hpg.trans (Nat.gcd_dvd_right g s₂))
          exact hp.not_isUnit (hsq2 p hpp)
        exact hds2.mul_left hgs2c
      let : NeZero (d * g) := ⟨by omega⟩
      let : NeZero s₂ := ⟨by omega⟩
      -- Expand `dispPhi(n₂/N) * (X * conj X)` and swap `∑ n₂` inside `(r₁, r₁', n₁, n₁', h, h')`!
      rw [Complex.ofReal_sum]
      simp_rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      dsimp only [X]
      have hfactor : ∀ (S : Finset ℕ) (f : ℕ → ℂ) (w : ℂ),
          w * ((∑ x ∈ S, f x) * starRingEnd ℂ (∑ y ∈ S, f y)) =
          ∑ x ∈ S, ∑ y ∈ S, w * (f x * starRingEnd ℂ (f y)) := fun S f w => by
        rw [map_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
      simp_rw [hfactor]
      -- Swap `n₂` inside `r₁`, `r₁'`
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₁' hr₁' => ?_
      obtain ⟨hr1m, hgcd1⟩ := Finset.mem_filter.mp hr₁
      obtain ⟨hr1'm, hgcd1'⟩ := Finset.mem_filter.mp hr₁'
      obtain ⟨hr1I, hsq1, hdr1⟩ := Finset.mem_filter.mp (hRsub d hd hr1m)
      obtain ⟨hr1'I, hsq1', hdr1'⟩ := Finset.mem_filter.mp (hRsub d hd hr1'm)
      have hdec1 := coprime_sqf_decomp hd1 (by have := (Finset.mem_Icc.mp hr1I).1; omega) hr2_pos hsq1 hsq2 hdr1 hdr2
      have hdec1' := coprime_sqf_decomp hd1 (by have := (Finset.mem_Icc.mp hr1'I).1; omega) hr2_pos hsq1' hsq2 hdr1' hdr2
      set s₁ := r₁ / g; set s₁' := r₁' / g
      have hs1_s2 : s₁.Coprime s₂ := by simpa only [s₁, s₂, ← hgcd1] using hdec1.2.2.2.2.2.2.2.1
      have hs1'_s2 : s₁'.Coprime s₂ := by simpa only [s₁', s₂, ← hgcd1'] using hdec1'.2.2.2.2.2.2.2.1
      have ha1_dg : (a d r₁).natAbs.Coprime (d * g) :=
        (hac d hd r₁ hr1m).1.coprime_dvd_right (Nat.mul_dvd_mul_left d (hgcd1 ▸ Nat.gcd_dvd_left r₁ r₂))
      have ha1'_dg : (a d r₁').natAbs.Coprime (d * g) :=
        (hac d hd r₁' hr1'm).1.coprime_dvd_right (Nat.mul_dvd_mul_left d (hgcd1' ▸ Nat.gcd_dvd_left r₁' r₂))
      have ha2_dg : (a d r₂).natAbs.Coprime (d * g) :=
        (hac d hd r₂ hr2m).1.coprime_dvd_right (Nat.mul_dvd_mul_left d hgr2)
      have hcop_all : 1 ≤ d * g ∧ 1 ≤ s₂ ∧ (d * g).Coprime s₂ ∧
          s₁.Coprime s₂ ∧ s₁'.Coprime s₂ ∧ (a d r₁).natAbs.Coprime (d * g) :=
        ⟨hdg1, hs2, hdg_s2, hs1_s2, hs1'_s2, ha1_dg⟩
      have ha1U : IsUnit (a d r₁ : ZMod (d * g)) := isUnit_intCast_zmod_of_coprime ha1_dg.symm
      have ha1'U : IsUnit (a d r₁' : ZMod (d * g)) := isUnit_intCast_zmod_of_coprime ha1'_dg.symm
      have ha2U : IsUnit (a d r₂ : ZMod (d * g)) := isUnit_intCast_zmod_of_coprime ha2_dg.symm
      -- Rewrite each `n₂`-term by moving the `n₁, n₁'` filters to `if`s, then swapping `n₂` inside `n₁, n₁', h, h'`!
      have hrew_n2 : ∀ n₂ ∈ (Finset.Icc 1 N_cap).filter (fun n : ℕ => n.Coprime (d * r₂)),
          ((dispPhi ((n₂ : ℝ) / N) : ℝ) : ℂ) *
            ((c d r₁ * (((1 / (s₁ : ℝ) : ℝ) : ℂ)) *
              ∑ n₁ ∈ N_set.filter (fun n₁ : ℕ => n₁.Coprime (d * r₁) ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                β n₁ * ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                  𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * s₁ * s₂ : ℕ) : ℝ)) *
                    (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                      type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                      type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h)) *
             (starRingEnd ℂ (c d r₁') * starRingEnd ℂ (((1 / (s₁' : ℝ) : ℝ) : ℂ)) *
              ∑ n₁' ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁') ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₂ : ℤ) - a d r₂ * (n : ℤ))),
                starRingEnd ℂ (β n₁') * ∑ h' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                  starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((h' : ℝ) * M / ((d * g * s₁' * s₂ : ℕ) : ℝ))) *
                    (starRingEnd ℂ (type2PhaseDG d g s₁' s₂ n₁' (a d r₁') h') *
                      starRingEnd ℂ (type2PhaseS1 d g s₁' s₂ n₁' (a d r₁') h') *
                      starRingEnd ℂ (type2PhaseS2 d g s₁' s₂ n₂ (a d r₂) h')))) =
          c d r₁ * starRingEnd ℂ (c d r₁') * (((1 / ((s₁ : ℝ) * (s₁' : ℝ)) : ℝ) : ℂ)) *
            ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
              ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ))),
                β n₁ * starRingEnd ℂ (β n₁') *
                  ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                    ∑ h' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                      𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * s₁ * s₂ : ℕ) : ℝ)) *
                        starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((h' : ℝ) * M / ((d * g * s₁' * s₂ : ℕ) : ℝ))) *
                        (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                          starRingEnd ℂ (type2PhaseDG d g s₁' s₂ n₁' (a d r₁') h')) *
                        (type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                          starRingEnd ℂ (type2PhaseS1 d g s₁' s₂ n₁' (a d r₁') h')) *
                        if h2 : n₂.Coprime s₂ ∧ (n₂ : ZMod (d * g)) =
                            (a d r₂ : ZMod (d * g)) * (n₁ : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹ then
                          ((dispPhi ((n₂ : ℝ) / N) : ℝ) : ℂ) *
                            ZMod.stdAddChar ((((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hs1_s2)⁻¹ : ZMod s₂) -
                                (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hs1'_s2)⁻¹ : ZMod s₂)) *
                              (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂)) *
                              (↑(ZMod.unitOfCoprime n₂ h2.1)⁻¹ : ZMod s₂))
                        else 0 := by
        intro n₂ hn₂
        have hn2_dr2 : n₂.Coprime (d * r₂) := (Finset.mem_filter.mp hn₂).2
        have hn2_s2 : n₂.Coprime s₂ := hn2_dr2.coprime_dvd_right ⟨d * g, by
          calc d * r₂ = d * (g * s₂) := by rw [hgs2]
            _ = s₂ * (d * g) := by ring⟩
        have hinv_cast : (((1 / (s₁ : ℝ) : ℝ) : ℂ)) * starRingEnd ℂ (((1 / (s₁' : ℝ) : ℝ) : ℂ)) =
            (((1 / ((s₁ : ℝ) * (s₁' : ℝ)) : ℝ) : ℂ)) := by
          rw [Complex.conj_ofReal, ← Complex.ofReal_mul]; congr 1; ring
        have hcond_iff : ∀ n₁ n₁' : ℕ,
            (((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ)) ∧
             ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₂ : ℤ) - a d r₂ * (n₁' : ℤ))) ↔
            (((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ)) ∧
             (n₂ : ZMod (d * g)) = (a d r₂ : ZMod (d * g)) * (n₁ : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹) := by
          intro n₁ n₁'
          simp only [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
          simp only [sub_eq_zero]
          have h1_iff : (a d r₁ : ZMod (d * g)) * (n₂ : ZMod (d * g)) = (a d r₂ : ZMod (d * g)) * (n₁ : ZMod (d * g)) ↔
              (n₂ : ZMod (d * g)) = (a d r₂ : ZMod (d * g)) * (n₁ : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹ := by
            constructor
            · intro h
              have hmul := congrArg (· * (a d r₁ : ZMod (d * g))⁻¹) h
              have hL : (a d r₁ : ZMod (d * g)) * (n₂ : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹ = (n₂ : ZMod (d * g)) := by
                calc _ = (a d r₁ : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹ * (n₂ : ZMod (d * g)) := by ring
                  _ = (n₂ : ZMod (d * g)) := by rw [ZMod.mul_inv_of_unit _ ha1U, one_mul]
              exact hL.symm.trans hmul
            · intro h; rw [h]
              calc _ = ((a d r₁ : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹) *
                    ((a d r₂ : ZMod (d * g)) * (n₁ : ZMod (d * g))) := by ring
                _ = (a d r₂ : ZMod (d * g)) * (n₁ : ZMod (d * g)) := by rw [ZMod.mul_inv_of_unit _ ha1U, one_mul]
          rw [h1_iff]; constructor
          · rintro ⟨hn2_eq, h2⟩
            refine ⟨?_, hn2_eq⟩
            have h3 : (a d r₂ : ZMod (d * g)) * ((a d r₁' : ZMod (d * g)) * (n₁ : ZMod (d * g))) =
                (a d r₂ : ZMod (d * g)) * ((a d r₁ : ZMod (d * g)) * (n₁' : ZMod (d * g))) := by
              have h4 := congrArg ((a d r₁ : ZMod (d * g)) * ·) h2
              rw [hn2_eq] at h4
              have hL : (a d r₁ : ZMod (d * g)) * ((a d r₁' : ZMod (d * g)) *
                  ((a d r₂ : ZMod (d * g)) * (n₁ : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹)) =
                  (a d r₂ : ZMod (d * g)) * ((a d r₁' : ZMod (d * g)) * (n₁ : ZMod (d * g))) := by
                calc _ = ((a d r₁ : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹) *
                      ((a d r₂ : ZMod (d * g)) * ((a d r₁' : ZMod (d * g)) * (n₁ : ZMod (d * g)))) := by ring
                  _ = _ := by rw [ZMod.mul_inv_of_unit _ ha1U, one_mul]
              calc _ = (a d r₁ : ZMod (d * g)) * ((a d r₁' : ZMod (d * g)) *
                    ((a d r₂ : ZMod (d * g)) * (n₁ : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹)) := hL.symm
                _ = (a d r₁ : ZMod (d * g)) * ((a d r₂ : ZMod (d * g)) * (n₁' : ZMod (d * g))) := h4
                _ = _ := by ring
            exact ha2U.mul_left_cancel h3
          · rintro ⟨hc, hn2_eq⟩
            refine ⟨hn2_eq, ?_⟩
            rw [hn2_eq]
            calc (a d r₁' : ZMod (d * g)) * ((a d r₂ : ZMod (d * g)) * (n₁ : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹)
                = (a d r₂ : ZMod (d * g)) * ((a d r₁' : ZMod (d * g)) * (n₁ : ZMod (d * g))) * (a d r₁ : ZMod (d * g))⁻¹ := by ring
              _ = (a d r₂ : ZMod (d * g)) * ((a d r₁ : ZMod (d * g)) * (n₁' : ZMod (d * g))) * (a d r₁ : ZMod (d * g))⁻¹ := by rw [hc]
              _ = ((a d r₁ : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹) * ((a d r₂ : ZMod (d * g)) * (n₁' : ZMod (d * g))) := by ring
              _ = (a d r₂ : ZMod (d * g)) * (n₁' : ZMod (d * g)) := by rw [ZMod.mul_inv_of_unit _ ha1U, one_mul]
        have hph2 : ∀ h h' : ℤ,
            type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h * starRingEnd ℂ (type2PhaseS2 d g s₁' s₂ n₂ (a d r₂) h') =
            ZMod.stdAddChar ((((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hs1_s2)⁻¹ : ZMod s₂) -
                (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hs1'_s2)⁻¹ : ZMod s₂)) *
              (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂)) *
              (↑(ZMod.unitOfCoprime n₂ hn2_s2)⁻¹ : ZMod s₂)) := fun h h' => by
          have h1 : ∀ (s : ℕ) (hs : s.Coprime s₂) (k : ℤ),
              type2PhaseS2 d g s s₂ n₂ (a d r₂) k =
              ZMod.stdAddChar ((k : ZMod s₂) * (↑(ZMod.unitOfCoprime s hs)⁻¹ : ZMod s₂) *
                (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂) *
                (↑(ZMod.unitOfCoprime n₂ hn2_s2)⁻¹ : ZMod s₂)) := fun s hs k => by
            have hcop_n : 1 ≤ s₂ ∧ (n₂ * (d * g) * s).Coprime s₂ :=
              ⟨hs2, (hn2_s2.mul_left hdg_s2).mul_left hs⟩
            unfold type2PhaseS2; rw [dite_eq_left hcop_n]; congr 1
            have hU : IsUnit ((n₂ * (d * g) * s : ℕ) : ZMod s₂) := (ZMod.isUnit_iff_coprime _ _).mpr hcop_n.2
            have hinv_eq : (↑(ZMod.unitOfCoprime (n₂ * (d * g) * s) hcop_n.2)⁻¹ : ZMod s₂) =
                (↑(ZMod.unitOfCoprime s hs)⁻¹ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂) *
                  (↑(ZMod.unitOfCoprime n₂ hn2_s2)⁻¹ : ZMod s₂) := by
              apply hU.mul_left_cancel
              have hL1 : ((n₂ * (d * g) * s : ℕ) : ZMod s₂) *
                  (↑(ZMod.unitOfCoprime (n₂ * (d * g) * s) hcop_n.2)⁻¹ : ZMod s₂) = 1 := by
                simpa [ZMod.coe_unitOfCoprime] using congrArg Units.val (Units.mul_inv (ZMod.unitOfCoprime (n₂ * (d * g) * s) hcop_n.2))
              have hu1 : (n₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime n₂ hn2_s2)⁻¹ : ZMod s₂) = 1 := by
                simpa [ZMod.coe_unitOfCoprime] using congrArg Units.val (Units.mul_inv (ZMod.unitOfCoprime n₂ hn2_s2))
              have hu2 : ((d * g : ℕ) : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂) = 1 := by
                simpa [ZMod.coe_unitOfCoprime] using congrArg Units.val (Units.mul_inv (ZMod.unitOfCoprime (d * g) hdg_s2))
              have hu3 : (s : ZMod s₂) * (↑(ZMod.unitOfCoprime s hs)⁻¹ : ZMod s₂) = 1 := by
                simpa [ZMod.coe_unitOfCoprime] using congrArg Units.val (Units.mul_inv (ZMod.unitOfCoprime s hs))
              rw [hL1]; push_cast
              calc (1 : ZMod s₂) = ((n₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime n₂ hn2_s2)⁻¹ : ZMod s₂)) *
                    (((d * g : ℕ) : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂)) *
                    ((s : ZMod s₂) * (↑(ZMod.unitOfCoprime s hs)⁻¹ : ZMod s₂)) := by
                    rw [hu1, hu2, hu3, mul_one, mul_one]
                _ = _ := by push_cast; ring
            rw [hinv_eq]; ring
          rw [h1 s₁ hs1_s2 h, h1 s₁' hs1'_s2 h', conj_stdAddChar, ← AddChar.map_add_eq_mul]
          congr 1; ring
        -- Expand both sides as sums over `(n₁, n₁', h, h')`!
        have hstep1 : ((dispPhi ((n₂ : ℝ) / N) : ℝ) : ℂ) *
              ((c d r₁ * (((1 / (s₁ : ℝ) : ℝ) : ℂ)) *
                ∑ n₁ ∈ N_set.filter (fun n₁ : ℕ => n₁.Coprime (d * r₁) ∧
                    ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                  β n₁ * ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                    𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * s₁ * s₂ : ℕ) : ℝ)) *
                      (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                        type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                        type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h)) *
               (starRingEnd ℂ (c d r₁') * starRingEnd ℂ (((1 / (s₁' : ℝ) : ℝ) : ℂ)) *
                ∑ n₁' ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁') ∧
                    ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₂ : ℤ) - a d r₂ * (n : ℤ))),
                  starRingEnd ℂ (β n₁') * ∑ h' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                    starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((h' : ℝ) * M / ((d * g * s₁' * s₂ : ℕ) : ℝ))) *
                      (starRingEnd ℂ (type2PhaseDG d g s₁' s₂ n₁' (a d r₁') h') *
                        starRingEnd ℂ (type2PhaseS1 d g s₁' s₂ n₁' (a d r₁') h') *
                        starRingEnd ℂ (type2PhaseS2 d g s₁' s₂ n₂ (a d r₂) h')))) =
            c d r₁ * starRingEnd ℂ (c d r₁') * (((1 / ((s₁ : ℝ) * (s₁' : ℝ)) : ℝ) : ℂ)) *
              ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                ∑ n₁' ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁')),
                  if ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ)) ∧
                     ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₂ : ℤ) - a d r₂ * (n₁' : ℤ)) then
                    β n₁ * starRingEnd ℂ (β n₁') *
                      ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                        ∑ h' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                          𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * s₁ * s₂ : ℕ) : ℝ)) *
                            starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((h' : ℝ) * M / ((d * g * s₁' * s₂ : ℕ) : ℝ))) *
                            (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                              starRingEnd ℂ (type2PhaseDG d g s₁' s₂ n₁' (a d r₁') h')) *
                            (type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                              starRingEnd ℂ (type2PhaseS1 d g s₁' s₂ n₁' (a d r₁') h')) *
                            (((dispPhi ((n₂ : ℝ) / N) : ℝ) : ℂ) *
                              (type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h *
                                starRingEnd ℂ (type2PhaseS2 d g s₁' s₂ n₂ (a d r₂) h')))
                  else 0 := by
          have hf1 : N_set.filter (fun n : ℕ => n.Coprime (d * r₁) ∧
                ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n : ℤ))) =
              (N_set.filter (fun n : ℕ => n.Coprime (d * r₁))).filter
                (fun n : ℕ => ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n : ℤ))) := by
            ext x; simp only [Finset.mem_filter, and_assoc]
          have hf2 : N_set.filter (fun n : ℕ => n.Coprime (d * r₁') ∧
                ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₂ : ℤ) - a d r₂ * (n : ℤ))) =
              (N_set.filter (fun n : ℕ => n.Coprime (d * r₁'))).filter
                (fun n : ℕ => ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₂ : ℤ) - a d r₂ * (n : ℤ))) := by
            ext x; simp only [Finset.mem_filter, and_assoc]
          conv_lhs =>
            rw [hf1, hf2]
            rw [Finset.sum_filter (s := N_set.filter (fun n : ℕ => n.Coprime (d * r₁))),
              Finset.sum_filter (s := N_set.filter (fun n : ℕ => n.Coprime (d * r₁')))]
          have hpull : ∀ A B : ℂ, ((dispPhi ((n₂ : ℝ) / N) : ℝ) : ℂ) *
                ((c d r₁ * (((1 / (s₁ : ℝ) : ℝ) : ℂ)) * A) *
                 (starRingEnd ℂ (c d r₁') * starRingEnd ℂ (((1 / (s₁' : ℝ) : ℝ) : ℂ)) * B)) =
              c d r₁ * starRingEnd ℂ (c d r₁') * (((1 / ((s₁ : ℝ) * (s₁' : ℝ)) : ℝ) : ℂ)) *
                (((dispPhi ((n₂ : ℝ) / N) : ℝ) : ℂ) * (A * B)) := fun A B => by
            rw [← hinv_cast]; ring
          rw [hpull]; congr 1
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n₁' _ => ?_
          by_cases h1 : ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))
          · by_cases h2 : ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₂ : ℤ) - a d r₂ * (n₁' : ℤ))
            · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩]
              have hexp : ∀ (S : Finset ℤ) (f g : ℤ → ℂ),
                  ((dispPhi ((n₂ : ℝ) / N) : ℝ) : ℂ) *
                    ((β n₁ * ∑ h ∈ S, f h) * (starRingEnd ℂ (β n₁') * ∑ h' ∈ S, g h')) =
                  (β n₁ * starRingEnd ℂ (β n₁')) *
                    ∑ h ∈ S, ∑ h' ∈ S, ((dispPhi ((n₂ : ℝ) / N) : ℝ) : ℂ) * (f h * g h') := fun S f g => by
                simp_rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
              rw [hexp]; congr 1
              refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => by ring
            · rw [ite_eq_left h1, ite_eq_right h2, mul_zero, mul_zero, ite_eq_right (fun h => h2 h.2)]
          · rw [ite_eq_right h1, zero_mul, mul_zero, ite_eq_right (fun h => h1 h.1)]
        rw [hstep1]; congr 1
        refine Finset.sum_congr rfl fun n₁ _ => ?_
        have hf_rhs : N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
              ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ))) =
            (N_set.filter (fun n : ℕ => n.Coprime (d * r₁'))).filter
              (fun n₁' : ℕ => ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ))) := by
          ext x; simp only [Finset.mem_filter, and_assoc]
        conv_rhs => rw [hf_rhs, Finset.sum_filter]
        refine Finset.sum_congr rfl fun n₁' _ => ?_
        by_cases hc : ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ))
        · by_cases heq : (n₂ : ZMod (d * g)) =
              (a d r₂ : ZMod (d * g)) * (n₁ : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹
          · rw [ite_eq_left ((hcond_iff n₁ n₁').mpr ⟨hc, heq⟩), ite_eq_left hc]
            refine congrArg (_ * ·) (Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_)
            rw [dite_eq_left ⟨hn2_s2, heq⟩, hph2 h h']
          · rw [ite_eq_right (fun h => heq ((hcond_iff n₁ n₁').mp h).2), ite_eq_left hc]
            symm; rw [mul_eq_zero]; right
            exact Finset.sum_eq_zero fun h _ => Finset.sum_eq_zero fun h' _ => by
              rw [dite_eq_right (fun h => heq h.2), mul_zero]
        · rw [ite_eq_right (fun h => hc ((hcond_iff n₁ n₁').mp h).1), ite_eq_right hc]
      have hrew_n2' : ∀ n₂ ∈ (Finset.Icc 1 N_cap).filter (fun n : ℕ => n.Coprime (d * r₂)),
          ((dispPhi ((n₂ : ℝ) / N) : ℝ) : ℂ) *
            ((c d r₁ * (((1 / (s₁ : ℝ) : ℝ) : ℂ)) *
              ∑ n₁ ∈ N_set.filter (fun n₁ : ℕ => n₁.Coprime (d * r₁) ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁ * (n₂ : ℤ) - a d r₂ * (n₁ : ℤ))),
                β n₁ * ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                  𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * s₁ * s₂ : ℕ) : ℝ)) *
                    (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                      type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                      type2PhaseS2 d g s₁ s₂ n₂ (a d r₂) h)) *
             starRingEnd ℂ (c d r₁' * (((1 / (s₁' : ℝ) : ℝ) : ℂ)) *
              ∑ n₁' ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁') ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₂ : ℤ) - a d r₂ * (n : ℤ))),
                β n₁' * ∑ h' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                  𝓕 (dispPhiS : ℝ → ℂ) ((h' : ℝ) * M / ((d * g * s₁' * s₂ : ℕ) : ℝ)) *
                    (type2PhaseDG d g s₁' s₂ n₁' (a d r₁') h' *
                      type2PhaseS1 d g s₁' s₂ n₁' (a d r₁') h' *
                      type2PhaseS2 d g s₁' s₂ n₂ (a d r₂) h'))) =
          c d r₁ * starRingEnd ℂ (c d r₁') * (((1 / ((s₁ : ℝ) * (s₁' : ℝ)) : ℝ) : ℂ)) *
            ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
              ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ))),
                β n₁ * starRingEnd ℂ (β n₁') *
                  ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                    ∑ h' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                      𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * s₁ * s₂ : ℕ) : ℝ)) *
                        starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((h' : ℝ) * M / ((d * g * s₁' * s₂ : ℕ) : ℝ))) *
                        (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                          starRingEnd ℂ (type2PhaseDG d g s₁' s₂ n₁' (a d r₁') h')) *
                        (type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                          starRingEnd ℂ (type2PhaseS1 d g s₁' s₂ n₁' (a d r₁') h')) *
                        if h2 : n₂.Coprime s₂ ∧ (n₂ : ZMod (d * g)) =
                            (a d r₂ : ZMod (d * g)) * (n₁ : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹ then
                          ((dispPhi ((n₂ : ℝ) / N) : ℝ) : ℂ) *
                            ZMod.stdAddChar ((((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hs1_s2)⁻¹ : ZMod s₂) -
                                (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hs1'_s2)⁻¹ : ZMod s₂)) *
                              (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂)) *
                              (↑(ZMod.unitOfCoprime n₂ h2.1)⁻¹ : ZMod s₂))
                        else 0 := fun n₂ hn₂ => by
        simp only [map_mul, map_sum]
        exact hrew_n2 n₂ hn₂
      rw [Finset.sum_congr rfl hrew_n2', ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n₁' _ => ?_
      rw [← Finset.mul_sum]; congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h' _ => ?_
      rw [← Finset.mul_sum, dite_eq_left hcop_all]; congr 1
      -- Extend `n₂ ∈ (Icc 1 N_cap).filter (Coprime (d * r₂))` to `Icc 1 N_cap` and call `type2_poisson_n2_eq`!
      have hn1_dg : n₁.Coprime (d * g) :=
        (Finset.mem_filter.mp hn₁).2.coprime_dvd_right (Nat.mul_dvd_mul_left d (hgcd1 ▸ Nat.gcd_dvd_left r₁ r₂))
      have hx0_unit : IsUnit ((a d r₂ : ZMod (d * g)) * (n₁ : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹) :=
        (ha2U.mul ((ZMod.isUnit_iff_coprime _ _).mpr hn1_dg)).mul
          (isUnit_of_dvd_one ⟨(a d r₁ : ZMod (d * g)), (ZMod.inv_mul_of_unit _ ha1U).symm⟩)
      have hdrop_dr2 : (∑ n₂ ∈ (Finset.Icc 1 N_cap).filter (fun n : ℕ => n.Coprime (d * r₂)),
            if h2 : n₂.Coprime s₂ ∧ (n₂ : ZMod (d * g)) =
                (a d r₂ : ZMod (d * g)) * (n₁ : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹ then
              ((dispPhi ((n₂ : ℝ) / N) : ℝ) : ℂ) *
                ZMod.stdAddChar ((((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hs1_s2)⁻¹ : ZMod s₂) -
                    (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hs1'_s2)⁻¹ : ZMod s₂)) *
                  (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂)) *
                  (↑(ZMod.unitOfCoprime n₂ h2.1)⁻¹ : ZMod s₂))
            else 0) =
          ∑ n₂ ∈ Finset.Icc 1 N_cap,
            if h2 : n₂.Coprime s₂ ∧ (n₂ : ZMod (d * g)) =
                (a d r₂ : ZMod (d * g)) * (n₁ : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹ then
              ((dispPhi ((n₂ : ℝ) / N) : ℝ) : ℂ) *
                ZMod.stdAddChar ((((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hs1_s2)⁻¹ : ZMod s₂) -
                    (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hs1'_s2)⁻¹ : ZMod s₂)) *
                  (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂)) *
                  (↑(ZMod.unitOfCoprime n₂ h2.1)⁻¹ : ZMod s₂))
            else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n₂ _ => ?_
        by_cases h2 : n₂.Coprime s₂ ∧ (n₂ : ZMod (d * g)) =
            (a d r₂ : ZMod (d * g)) * (n₁ : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹
        · have hn2_dg : n₂.Coprime (d * g) := (ZMod.isUnit_iff_coprime _ _).mp (h2.2 ▸ hx0_unit)
          have hn2_dr2 : n₂.Coprime (d * r₂) := by
            have hmul : d * r₂ = d * g * s₂ := by rw [mul_assoc, hgs2]
            rw [hmul]; exact hn2_dg.mul_right h2.1
          rw [ite_eq_left hn2_dr2]
        · rw [dite_eq_right h2, ite_self]
      rw [hdrop_dr2]
      exact (type2_poisson_n2_eq hdg1 hs2 hdg_s2 hNpos le_rfl _ _).2
    -- Rewrite `type2S2OscBlock` into the same outer `(d, g, r₂)` summation order and subtract term-by-term!
    have hosc_rew : type2S2OscBlock D_set N_set R_set β a c M N G H_G L_G =
        ∑ d ∈ D_set, ∑ g ∈ Finset.Ico G (2 * G), ∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => g ∣ r₂),
          let s₂ := r₂ / g
          ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g),
            ∑ r₁' ∈ (R_set d).filter (fun r₁' : ℕ => Nat.gcd r₁' r₂ = g),
              let s₁ := r₁ / g; let s₁' := r₁' / g
              c d r₁ * starRingEnd ℂ (c d r₁') * (((1 / ((s₁ : ℝ) * (s₁' : ℝ)) : ℝ) : ℂ)) *
                ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                  ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                      ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ))),
                    β n₁ * starRingEnd ℂ (β n₁') *
                      ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                        ∑ h' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                          𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * s₁ * s₂ : ℕ) : ℝ)) *
                            starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((h' : ℝ) * M / ((d * g * s₁' * s₂ : ℕ) : ℝ))) *
                            (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                              starRingEnd ℂ (type2PhaseDG d g s₁' s₂ n₁' (a d r₁') h')) *
                            (type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                              starRingEnd ℂ (type2PhaseS1 d g s₁' s₂ n₁' (a d r₁') h')) *
                            if hcop : 1 ≤ d * g ∧ 1 ≤ s₂ ∧ (d * g).Coprime s₂ ∧
                                s₁.Coprime s₂ ∧ s₁'.Coprime s₂ ∧ (a d r₁).natAbs.Coprime (d * g) then
                              let : NeZero (d * g) := ⟨by omega⟩
                              let : NeZero s₂ := ⟨by omega⟩
                              let x0 : ZMod (d * g) :=
                                (a d r₂ : ZMod (d * g)) * (n₁ : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹
                              let B : ZMod s₂ :=
                                ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.1)⁻¹ : ZMod s₂) -
                                 (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.1)⁻¹ : ZMod s₂)) *
                                (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.1)⁻¹ : ZMod s₂)
                              (((N / ((d * g * s₂ : ℕ) : ℝ) : ℝ) : ℂ)) *
                                ∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
                                  𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / ((d * g * s₂ : ℕ) : ℝ)) *
                                    ZMod.stdAddChar ((x0 * (ℓ : ZMod (d * g))) *
                                      (↑(ZMod.unitOfCoprime s₂ hcop.2.2.1.symm)⁻¹ : ZMod (d * g))) *
                                    kloostermanSum s₂
                                      ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.1)⁻¹ : ZMod s₂)) B
                            else 0 := by
      unfold type2S2OscBlock
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun g _ => ?_
      have hpull : ∀ r₁ r₁' : ℕ,
          c d r₁ * starRingEnd ℂ (c d r₁') * (((1 / (((r₁ / g : ℕ) : ℝ) * ((r₁' / g : ℕ) : ℝ)) : ℝ) : ℂ)) *
            ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
              ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ))),
                β n₁ * starRingEnd ℂ (β n₁') *
                  ∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => Nat.gcd r₁ r₂ = g ∧ Nat.gcd r₁' r₂ = g),
                    (((N / ((d * g * (r₂ / g) : ℕ) : ℝ) : ℝ) : ℂ)) *
                      ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                        ∑ h' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                          𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * (r₁ / g) * (r₂ / g) : ℕ) : ℝ)) *
                            starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((h' : ℝ) * M / ((d * g * (r₁' / g) * (r₂ / g) : ℕ) : ℝ))) *
                            (type2PhaseDG d g (r₁ / g) (r₂ / g) n₁ (a d r₁) h *
                              starRingEnd ℂ (type2PhaseDG d g (r₁' / g) (r₂ / g) n₁' (a d r₁') h')) *
                            (type2PhaseS1 d g (r₁ / g) (r₂ / g) n₁ (a d r₁) h *
                              starRingEnd ℂ (type2PhaseS1 d g (r₁' / g) (r₂ / g) n₁' (a d r₁') h')) *
                            (if hcop : 1 ≤ d * g ∧ 1 ≤ r₂ / g ∧ (d * g).Coprime (r₂ / g) ∧
                                (r₁ / g).Coprime (r₂ / g) ∧ (r₁' / g).Coprime (r₂ / g) ∧ (a d r₁).natAbs.Coprime (d * g) then
                              let : NeZero (d * g) := ⟨by omega⟩
                              let : NeZero (r₂ / g) := ⟨by omega⟩
                              let x0 : ZMod (d * g) :=
                                (a d r₂ : ZMod (d * g)) * (n₁ : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹
                              let B : ZMod (r₂ / g) :=
                                ((h : ZMod (r₂ / g)) * (↑(ZMod.unitOfCoprime (r₁ / g) hcop.2.2.2.1)⁻¹ : ZMod (r₂ / g)) -
                                 (h' : ZMod (r₂ / g)) * (↑(ZMod.unitOfCoprime (r₁' / g) hcop.2.2.2.2.1)⁻¹ : ZMod (r₂ / g))) *
                                (a d r₂ : ZMod (r₂ / g)) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.1)⁻¹ : ZMod (r₂ / g))
                              ∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
                                𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / ((d * g * (r₂ / g) : ℕ) : ℝ)) *
                                  ZMod.stdAddChar ((x0 * (ℓ : ZMod (d * g))) *
                                    (↑(ZMod.unitOfCoprime (r₂ / g) hcop.2.2.1.symm)⁻¹ : ZMod (d * g))) *
                                  kloostermanSum (r₂ / g)
                                    ((ℓ : ZMod (r₂ / g)) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.1)⁻¹ : ZMod (r₂ / g))) B
                            else 0) =
          ∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => Nat.gcd r₁ r₂ = g ∧ Nat.gcd r₁' r₂ = g),
            c d r₁ * starRingEnd ℂ (c d r₁') * (((1 / (((r₁ / g : ℕ) : ℝ) * ((r₁' / g : ℕ) : ℝ)) : ℝ) : ℂ)) *
              ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                    ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ))),
                  β n₁ * starRingEnd ℂ (β n₁') *
                    ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                      ∑ h' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                        𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * (r₁ / g) * (r₂ / g) : ℕ) : ℝ)) *
                          starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((h' : ℝ) * M / ((d * g * (r₁' / g) * (r₂ / g) : ℕ) : ℝ))) *
                          (type2PhaseDG d g (r₁ / g) (r₂ / g) n₁ (a d r₁) h *
                            starRingEnd ℂ (type2PhaseDG d g (r₁' / g) (r₂ / g) n₁' (a d r₁') h')) *
                          (type2PhaseS1 d g (r₁ / g) (r₂ / g) n₁ (a d r₁) h *
                            starRingEnd ℂ (type2PhaseS1 d g (r₁' / g) (r₂ / g) n₁' (a d r₁') h')) *
                          if hcop : 1 ≤ d * g ∧ 1 ≤ r₂ / g ∧ (d * g).Coprime (r₂ / g) ∧
                              (r₁ / g).Coprime (r₂ / g) ∧ (r₁' / g).Coprime (r₂ / g) ∧ (a d r₁).natAbs.Coprime (d * g) then
                            let : NeZero (d * g) := ⟨by omega⟩
                            let : NeZero (r₂ / g) := ⟨by omega⟩
                            let x0 : ZMod (d * g) :=
                              (a d r₂ : ZMod (d * g)) * (n₁ : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹
                            let B : ZMod (r₂ / g) :=
                              ((h : ZMod (r₂ / g)) * (↑(ZMod.unitOfCoprime (r₁ / g) hcop.2.2.2.1)⁻¹ : ZMod (r₂ / g)) -
                               (h' : ZMod (r₂ / g)) * (↑(ZMod.unitOfCoprime (r₁' / g) hcop.2.2.2.2.1)⁻¹ : ZMod (r₂ / g))) *
                              (a d r₂ : ZMod (r₂ / g)) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.1)⁻¹ : ZMod (r₂ / g))
                            (((N / ((d * g * (r₂ / g) : ℕ) : ℝ) : ℝ) : ℂ)) *
                              ∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
                                𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / ((d * g * (r₂ / g) : ℕ) : ℝ)) *
                                  ZMod.stdAddChar ((x0 * (ℓ : ZMod (d * g))) *
                                    (↑(ZMod.unitOfCoprime (r₂ / g) hcop.2.2.1.symm)⁻¹ : ZMod (d * g))) *
                                  kloostermanSum (r₂ / g)
                                    ((ℓ : ZMod (r₂ / g)) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.1)⁻¹ : ZMod (r₂ / g))) B
                          else 0 := fun r₁ r₁' => by
        simp_rw [Finset.mul_sum]
        calc ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
              ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                  ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ))),
                ∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => Nat.gcd r₁ r₂ = g ∧ Nat.gcd r₁' r₂ = g), _
            = ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                ∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => Nat.gcd r₁ r₂ = g ∧ Nat.gcd r₁' r₂ = g),
                  ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                      ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ))), _ :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => Nat.gcd r₁ r₂ = g ∧ Nat.gcd r₁' r₂ = g),
                ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                  ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                      ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ))), _ := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun n₁ _ =>
                Finset.sum_congr rfl fun n₁' _ => ?_
              refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
              split_ifs
              · simp_rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun ℓ _ => by ring
              · ring
      rw [Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₁' _ => hpull r₁ r₁']
      -- Swap `(r₁, r₁', r₂)` to `(r₂, r₁, r₁')`!
      have hswap3 : ∀ F : ℕ → ℕ → ℕ → ℂ,
          (∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => g ∣ r₁),
            ∑ r₁' ∈ (R_set d).filter (fun r₁' : ℕ => g ∣ r₁'),
              ∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => Nat.gcd r₁ r₂ = g ∧ Nat.gcd r₁' r₂ = g), F r₁ r₁' r₂) =
          ∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => g ∣ r₂),
            ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g),
              ∑ r₁' ∈ (R_set d).filter (fun r₁' : ℕ => Nat.gcd r₁' r₂ = g), F r₁ r₁' r₂ := fun F => by
        simp_rw [Finset.sum_filter]
        have hL : (∑ r₁ ∈ R_set d, if g ∣ r₁ then ∑ r₁' ∈ R_set d, if g ∣ r₁' then
              ∑ r₂ ∈ R_set d, if Nat.gcd r₁ r₂ = g ∧ Nat.gcd r₁' r₂ = g then F r₁ r₁' r₂ else 0 else 0 else 0) =
            ∑ r₁ ∈ R_set d, ∑ r₁' ∈ R_set d, ∑ r₂ ∈ R_set d,
              (if g ∣ r₁ ∧ g ∣ r₁' ∧ Nat.gcd r₁ r₂ = g ∧ Nat.gcd r₁' r₂ = g then F r₁ r₁' r₂ else 0) := by
          refine Finset.sum_congr rfl fun r₁ _ => ?_
          by_cases h1 : g ∣ r₁
          · rw [ite_eq_left h1]
            refine Finset.sum_congr rfl fun r₁' _ => ?_
            by_cases h2 : g ∣ r₁'
            · rw [ite_eq_left h2]
              exact Finset.sum_congr rfl fun r₂ _ => if_congr (by tauto) rfl rfl
            · rw [ite_eq_right h2]; symm
              exact Finset.sum_eq_zero fun r₂ _ => ite_eq_right (by tauto)
          · rw [ite_eq_right h1]; symm
            exact Finset.sum_eq_zero fun r₁' _ => Finset.sum_eq_zero fun r₂ _ => ite_eq_right (by tauto)
        have hR' : (∑ r₂ ∈ R_set d, if g ∣ r₂ then ∑ r₁ ∈ R_set d, if Nat.gcd r₁ r₂ = g then
              ∑ r₁' ∈ R_set d, if Nat.gcd r₁' r₂ = g then F r₁ r₁' r₂ else 0 else 0 else 0) =
            ∑ r₂ ∈ R_set d, ∑ r₁ ∈ R_set d, ∑ r₁' ∈ R_set d,
              (if g ∣ r₂ ∧ Nat.gcd r₁ r₂ = g ∧ Nat.gcd r₁' r₂ = g then F r₁ r₁' r₂ else 0) := by
          refine Finset.sum_congr rfl fun r₂ _ => ?_
          by_cases h0 : g ∣ r₂
          · rw [ite_eq_left h0]
            refine Finset.sum_congr rfl fun r₁ _ => ?_
            by_cases h1 : Nat.gcd r₁ r₂ = g
            · rw [ite_eq_left h1]
              exact Finset.sum_congr rfl fun r₁' _ => if_congr (by tauto) rfl rfl
            · rw [ite_eq_right h1]; symm
              exact Finset.sum_eq_zero fun r₁' _ => ite_eq_right (by tauto)
          · rw [ite_eq_right h0]; symm
            exact Finset.sum_eq_zero fun r₁ _ => Finset.sum_eq_zero fun r₁' _ => ite_eq_right (by tauto)
        rw [hL, hR']
        calc ∑ r₁ ∈ R_set d, ∑ r₁' ∈ R_set d, ∑ r₂ ∈ R_set d,
                (if g ∣ r₁ ∧ g ∣ r₁' ∧ Nat.gcd r₁ r₂ = g ∧ Nat.gcd r₁' r₂ = g then F r₁ r₁' r₂ else 0)
            = ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d, ∑ r₁' ∈ R_set d,
                (if g ∣ r₁ ∧ g ∣ r₁' ∧ Nat.gcd r₁ r₂ = g ∧ Nat.gcd r₁' r₂ = g then F r₁ r₁' r₂ else 0) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ r₂ ∈ R_set d, ∑ r₁ ∈ R_set d, ∑ r₁' ∈ R_set d,
                (if g ∣ r₁ ∧ g ∣ r₁' ∧ Nat.gcd r₁ r₂ = g ∧ Nat.gcd r₁' r₂ = g then F r₁ r₁' r₂ else 0) := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun r₁ _ =>
                Finset.sum_congr rfl fun r₁' _ => if_congr ?_ rfl rfl
              constructor
              · rintro ⟨_, _, h1, h2⟩; exact ⟨h1 ▸ Nat.gcd_dvd_right r₁ r₂, h1, h2⟩
              · rintro ⟨_, h1, h2⟩; exact ⟨h1 ▸ Nat.gcd_dvd_left r₁ r₂, h2 ▸ Nat.gcd_dvd_left r₁' r₂, h1, h2⟩
      exact hswap3 _
    -- Now bound `‖Σ₂ - (L0 + Osc)‖` by triangle inequality + `type2_poisson_n2_tail_bound`!
    dsimp only [S2_R]
    simp_rw [Complex.ofReal_sum]
    rw [hosc_rew]
    unfold type2S2L0Sum
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ _d ∈ D_set, (1024 * C0 ^ 2 * C_tr * ((R : ℝ) ^ 2 / (G : ℝ)) * N ^ 2 * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have hdI := Finset.mem_Icc.mp (hDsub hd)
          have hd1 : 1 ≤ d := by omega
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans ?_
          have hGcard : ((Finset.Ico G (2 * G)).card : ℝ) = (G : ℝ) := by
            have : (Finset.Ico G (2 * G)).card = G := by rw [Nat.card_Ico]; omega
            exact_mod_cast this
          calc _ ≤ ∑ _g ∈ Finset.Ico G (2 * G),
                  (1024 * C0 ^ 2 * C_tr * ((R : ℝ) ^ 2 / (G : ℝ) ^ 2) * N ^ 2 * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) := by
                refine Finset.sum_le_sum fun g hg => ?_
                have hgI := Finset.mem_Ico.mp hg
                have hg1 : 1 ≤ g := by omega
                have hdg1 : 1 ≤ d * g := Nat.mul_pos hd1 hg1
                have hgpos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg1
                rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
                refine (norm_sum_le _ _).trans ?_
                have hrg_card : (((R_set d).filter (fun r => g ∣ r)).card : ℝ) ≤ 2 * (R : ℝ) / (g : ℝ) := by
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
                have hg_ge : (G : ℝ) ≤ (g : ℝ) := by exact_mod_cast hgI.1
                calc _ ≤ ∑ _r₂ ∈ (R_set d).filter (fun r₂ : ℕ => g ∣ r₂),
                        (512 * C0 ^ 2 * C_tr * ((R : ℝ) / (g : ℝ)) * N ^ 2 * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) := by
                      refine Finset.sum_le_sum fun r₂ hr₂ => ?_
                      obtain ⟨hr2m, hgr2⟩ := Finset.mem_filter.mp hr₂
                      obtain ⟨hr2I, hsq2, hdr2⟩ := Finset.mem_filter.mp (hRsub d hd hr2m)
                      have hr2_bounds := Finset.mem_Icc.mp hr2I
                      have hr2_pos : 1 ≤ r₂ := by omega
                      set s₂ := r₂ / g
                      have hgs2 : g * s₂ = r₂ := Nat.mul_div_cancel' hgr2
                      have hs2 : 1 ≤ s₂ := Nat.div_pos (Nat.le_of_dvd hr2_pos hgr2) hg1
                      have hs2_le : (s₂ : ℝ) ≤ 2 * (R : ℝ) / (g : ℝ) := by
                        rw [le_div_iff₀ hgpos]
                        have h1 : (g : ℝ) * (s₂ : ℝ) = (r₂ : ℝ) := by exact_mod_cast hgs2
                        have h2 : (r₂ : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hr2_bounds.2
                        linarith only [h1, h2]
                      have hLG_r2 : (((d * g * s₂ : ℕ) : ℝ) / N) * T_trunc ≤ (L_G : ℝ) := by
                        have h1 : d * g * s₂ = d * r₂ := by rw [mul_assoc, hgs2]
                        have h2 : d * r₂ ≤ (2 * D) * (2 * R) := Nat.mul_le_mul hdI.2 hr2_bounds.2
                        have h3 : ((d * g * s₂ : ℕ) : ℝ) ≤ 4 * (D : ℝ) * (R : ℝ) := by
                          rw [h1]
                          have hc : ((d * r₂ : ℕ) : ℝ) ≤ (((2 * D) * (2 * R) : ℕ) : ℝ) := by exact_mod_cast h2
                          have hR' : 4 * (D : ℝ) * (R : ℝ) = (((2 * D) * (2 * R) : ℕ) : ℝ) := by push_cast; ring
                          linarith only [hc, hR']
                        exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h3 hNpos.le) (by positivity)).trans hLG_ge
                      have hdg_s2 : (d * g).Coprime s₂ := by
                        have hds2 : d.Coprime s₂ := hdr2.coprime_dvd_right ⟨g, by rw [mul_comm, hgs2]⟩
                        have hgs2c : g.Coprime s₂ := by
                          rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
                          obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
                          have hpp : p * p ∣ r₂ := by
                            rw [← hgs2]; exact mul_dvd_mul (hpg.trans (Nat.gcd_dvd_left g s₂)) (hpg.trans (Nat.gcd_dvd_right g s₂))
                          exact hp.not_isUnit (hsq2 p hpp)
                        exact hds2.mul_left hgs2c
                      let : NeZero (d * g) := ⟨by omega⟩
                      let : NeZero s₂ := ⟨by omega⟩
                      have hL_eq := hper_dgr2 d hd g hg r₂ hr₂
                      rw [← Complex.ofReal_sum, hL_eq]
                      -- Pull `(((N / (d * g * s₂)) : ℂ)) * 𝓕 0` inside the `L0` sum, combine `L0 + Osc`, subtract from `hL_eq`!
                      suffices h_bd :
                          ‖∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g),
                            ∑ r₁' ∈ (R_set d).filter (fun r₁' : ℕ => Nat.gcd r₁' r₂ = g),
                              let s₁ := r₁ / g; let s₁' := r₁' / g
                              c d r₁ * starRingEnd ℂ (c d r₁') * (((1 / ((s₁ : ℝ) * (s₁' : ℝ)) : ℝ) : ℂ)) *
                                ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                                  ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                                      ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ))),
                                    β n₁ * starRingEnd ℂ (β n₁') *
                                      ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                                        ∑ h' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                                          𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * s₁ * s₂ : ℕ) : ℝ)) *
                                            starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((h' : ℝ) * M / ((d * g * s₁' * s₂ : ℕ) : ℝ))) *
                                            (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                                              starRingEnd ℂ (type2PhaseDG d g s₁' s₂ n₁' (a d r₁') h')) *
                                            (type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                                              starRingEnd ℂ (type2PhaseS1 d g s₁' s₂ n₁' (a d r₁') h')) *
                                            if hcop : 1 ≤ d * g ∧ 1 ≤ s₂ ∧ (d * g).Coprime s₂ ∧
                                                s₁.Coprime s₂ ∧ s₁'.Coprime s₂ ∧ (a d r₁).natAbs.Coprime (d * g) then
                                              let : NeZero (d * g) := ⟨by omega⟩
                                              let : NeZero s₂ := ⟨by omega⟩
                                              let x0 : ZMod (d * g) :=
                                                (a d r₂ : ZMod (d * g)) * (n₁ : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹
                                              let B : ZMod s₂ :=
                                                ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.1)⁻¹ : ZMod s₂) -
                                                 (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.1)⁻¹ : ZMod s₂)) *
                                                (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.1)⁻¹ : ZMod s₂)
                                              (((N / ((d * g * s₂ : ℕ) : ℝ) : ℝ) : ℂ)) *
                                                ((∑' ℓ : ℤ,
                                                    𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / ((d * g * s₂ : ℕ) : ℝ)) *
                                                      ZMod.stdAddChar ((x0 * (ℓ : ZMod (d * g))) *
                                                        (↑(ZMod.unitOfCoprime s₂ hcop.2.2.1.symm)⁻¹ : ZMod (d * g))) *
                                                      kloostermanSum s₂
                                                        ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.1)⁻¹ : ZMod s₂)) B) -
                                                  (𝓕 (dispPhiS : ℝ → ℂ) 0 * kloostermanSum s₂ 0 B +
                                                   ∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
                                                     𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / ((d * g * s₂ : ℕ) : ℝ)) *
                                                       ZMod.stdAddChar ((x0 * (ℓ : ZMod (d * g))) *
                                                         (↑(ZMod.unitOfCoprime s₂ hcop.2.2.1.symm)⁻¹ : ZMod (d * g))) *
                                                       kloostermanSum s₂
                                                         ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.1)⁻¹ : ZMod s₂)) B))
                                            else 0‖ ≤
                            512 * C0 ^ 2 * C_tr * ((R : ℝ) / (g : ℝ)) * N ^ 2 * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) by
                        refine (le_of_eq (congrArg norm ?_)).trans h_bd
                        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
                        refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
                        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
                        refine Finset.sum_congr rfl fun r₁' hr₁' => ?_
                        obtain ⟨hr1m, hgcd1⟩ := Finset.mem_filter.mp hr₁
                        obtain ⟨hr1'm, hgcd1'⟩ := Finset.mem_filter.mp hr₁'
                        obtain ⟨hr1I, hsq1, hdr1⟩ := Finset.mem_filter.mp (hRsub d hd hr1m)
                        obtain ⟨hr1'I, hsq1', hdr1'⟩ := Finset.mem_filter.mp (hRsub d hd hr1'm)
                        have hdec1 := coprime_sqf_decomp hd1 (by have := (Finset.mem_Icc.mp hr1I).1; omega) hr2_pos hsq1 hsq2 hdr1 hdr2
                        have hdec1' := coprime_sqf_decomp hd1 (by have := (Finset.mem_Icc.mp hr1'I).1; omega) hr2_pos hsq1' hsq2 hdr1' hdr2
                        have hs1_s2 : (r₁ / g).Coprime s₂ := by simpa only [s₂, ← hgcd1] using hdec1.2.2.2.2.2.2.2.1
                        have hs1'_s2 : (r₁' / g).Coprime s₂ := by simpa only [s₂, ← hgcd1'] using hdec1'.2.2.2.2.2.2.2.1
                        have ha1_dg : (a d r₁).natAbs.Coprime (d * g) :=
                          (hac d hd r₁ hr1m).1.coprime_dvd_right (Nat.mul_dvd_mul_left d (hgcd1 ▸ Nat.gcd_dvd_left r₁ r₂))
                        have hcop5 : 1 ≤ d * g ∧ 1 ≤ r₂ / g ∧ (d * g).Coprime (r₂ / g) ∧ (r₁ / g).Coprime (r₂ / g) ∧ (r₁' / g).Coprime (r₂ / g) :=
                          ⟨hdg1, hs2, hdg_s2, hs1_s2, hs1'_s2⟩
                        have hcop6 : 1 ≤ d * g ∧ 1 ≤ r₂ / g ∧ (d * g).Coprime (r₂ / g) ∧ (r₁ / g).Coprime (r₂ / g) ∧ (r₁' / g).Coprime (r₂ / g) ∧
                            (a d r₁).natAbs.Coprime (d * g) := ⟨hdg1, hs2, hdg_s2, hs1_s2, hs1'_s2, ha1_dg⟩
                        dsimp only [s₂]
                        simp_rw [dite_eq_left hcop5, dite_eq_left hcop6]
                        have hpull_c : ∀ (α : ℂ) (S₁ S₂ S₃ : ℂ), α * S₁ - (α * S₂ + α * S₃) = α * (S₁ - (S₂ + S₃)) := by intros; ring
                        have hL0_pull : ∀ (Z : ℂ), (((N / ((d * g * s₂ : ℕ) : ℝ) : ℝ) : ℂ)) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                              (c d r₁ * starRingEnd ℂ (c d r₁') * (((1 / (((r₁ / g : ℕ) : ℝ) * ((r₁' / g : ℕ) : ℝ)) : ℝ) : ℂ)) * Z) =
                            c d r₁ * starRingEnd ℂ (c d r₁') * (((1 / (((r₁ / g : ℕ) : ℝ) * ((r₁' / g : ℕ) : ℝ)) : ℝ) : ℂ)) *
                              ((((N / ((d * g * s₂ : ℕ) : ℝ) : ℝ) : ℂ)) * 𝓕 (dispPhiS : ℝ → ℂ) 0 * Z) := fun _ => by ring
                        rw [hL0_pull, hpull_c]; congr 1
                        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
                        refine Finset.sum_congr rfl fun n₁ _ => ?_
                        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
                        refine Finset.sum_congr rfl fun n₁' _ => ?_
                        have hL0_n : ∀ (Z : ℂ), (((N / ((d * g * s₂ : ℕ) : ℝ) : ℝ) : ℂ)) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
                              (β n₁ * starRingEnd ℂ (β n₁') * Z) =
                            β n₁ * starRingEnd ℂ (β n₁') * ((((N / ((d * g * s₂ : ℕ) : ℝ) : ℝ) : ℂ)) * 𝓕 (dispPhiS : ℝ → ℂ) 0 * Z) := fun _ => by ring
                        rw [hL0_n, hpull_c]; congr 1
                        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
                        refine Finset.sum_congr rfl fun h _ => ?_
                        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
                        refine Finset.sum_congr rfl fun h' _ => by ring
                      refine (norm_sum_le _ _).trans ?_
                      have hcard_h : (((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).card : ℝ) ≤ 2 * (H_G : ℝ) := by
                        have hsub : (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0) ⊆
                            (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).erase 0 := fun h hh =>
                          Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hh).2, (Finset.mem_filter.mp hh).1⟩
                        have hc : ((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).card ≤ 2 * H_G := by
                          calc _ ≤ ((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).erase 0).card := Finset.card_le_card hsub
                            _ = (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).card - 1 :=
                                Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
                            _ = 2 * H_G := by rw [Int.card_Icc]; omega
                        exact_mod_cast hc
                      have hr1_card : (((R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g)).card : ℝ) ≤ 2 * (R : ℝ) / (g : ℝ) := by
                        have hsub : (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g) ⊆ (R_set d).filter (fun r => g ∣ r) :=
                          fun r₁ hr₁ => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr₁).1,
                            (Finset.mem_filter.mp hr₁).2 ▸ Nat.gcd_dvd_left r₁ r₂⟩
                        exact (by exact_mod_cast Finset.card_le_card hsub : _ ≤ (((R_set d).filter (fun r => g ∣ r)).card : ℝ)).trans hrg_card
                      calc _ ≤ ∑ _r₁ ∈ (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g),
                              ((2 * (R : ℝ) / (g : ℝ)) * (128 * C0 ^ 2 * C_tr * ((g : ℝ) / (R : ℝ)) ^ 2 * ((R : ℝ) / (g : ℝ)) *
                                N ^ 2 * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1))) := by
                            refine Finset.sum_le_sum fun r₁ hr₁ => (norm_sum_le _ _).trans ?_
                            calc _ ≤ ∑ _r₁' ∈ (R_set d).filter (fun r₁' : ℕ => Nat.gcd r₁' r₂ = g),
                                    (128 * C0 ^ 2 * C_tr * ((g : ℝ) / (R : ℝ)) ^ 2 * ((R : ℝ) / (g : ℝ)) *
                                      N ^ 2 * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) := by
                                  refine Finset.sum_le_sum fun r₁' hr₁' => ?_
                                  dsimp only
                                  obtain ⟨hr1m, hgcd1⟩ := Finset.mem_filter.mp hr₁
                                  obtain ⟨hr1'm, hgcd1'⟩ := Finset.mem_filter.mp hr₁'
                                  have hr1I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hr1m)).1
                                  have hr1'I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hr1'm)).1
                                  have hgr1 : g ∣ r₁ := hgcd1 ▸ Nat.gcd_dvd_left r₁ r₂
                                  have hgr1' : g ∣ r₁' := hgcd1' ▸ Nat.gcd_dvd_left r₁' r₂
                                  set s₁ := r₁ / g; set s₁' := r₁' / g
                                  have hs1_ge : (R : ℝ) / (g : ℝ) ≤ (s₁ : ℝ) := by
                                    rw [div_le_iff₀ hgpos]
                                    have h1 : (g : ℝ) * (s₁ : ℝ) = (r₁ : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hgr1
                                    have h2 : (R : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast hr1I.1
                                    linarith only [h1, h2]
                                  have hs1'_ge : (R : ℝ) / (g : ℝ) ≤ (s₁' : ℝ) := by
                                    rw [div_le_iff₀ hgpos]
                                    have h1 : (g : ℝ) * (s₁' : ℝ) = (r₁' : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hgr1'
                                    have h2 : (R : ℝ) ≤ (r₁' : ℝ) := by exact_mod_cast hr1'I.1
                                    linarith only [h1, h2]
                                  have hinv_s12 : 1 / ((s₁ : ℝ) * (s₁' : ℝ)) ≤ ((g : ℝ) / (R : ℝ)) ^ 2 := by
                                    calc 1 / ((s₁ : ℝ) * (s₁' : ℝ)) ≤ 1 / (((R : ℝ) / (g : ℝ)) * ((R : ℝ) / (g : ℝ))) :=
                                          one_div_le_one_div_of_le (by positivity) (mul_le_mul hs1_ge hs1'_ge (by positivity) (by positivity))
                                      _ = ((g : ℝ) / (R : ℝ)) ^ 2 := by field_simp [hRpos.ne', hgpos.ne']
                                  rw [norm_mul, norm_mul, norm_mul, starRingEnd_apply, norm_star, Complex.norm_real,
                                    Real.norm_of_nonneg (by positivity : 0 ≤ 1 / ((s₁ : ℝ) * (s₁' : ℝ)))]
                                  have hc12 : ‖c d r₁‖ * ‖c d r₁'‖ ≤ 1 :=
                                    (mul_le_mul (hac d hd r₁ hr1m).2 (hac d hd r₁' hr1'm).2 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
                                  have hinner_pt : ∀ n₁ n₁' (h h' : ℤ),
                                      ‖𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * s₁ * s₂ : ℕ) : ℝ)) *
                                        starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((h' : ℝ) * M / ((d * g * s₁' * s₂ : ℕ) : ℝ))) *
                                        (type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h *
                                          starRingEnd ℂ (type2PhaseDG d g s₁' s₂ n₁' (a d r₁') h')) *
                                        (type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                                          starRingEnd ℂ (type2PhaseS1 d g s₁' s₂ n₁' (a d r₁') h')) *
                                        if hcop : 1 ≤ d * g ∧ 1 ≤ s₂ ∧ (d * g).Coprime s₂ ∧
                                            s₁.Coprime s₂ ∧ s₁'.Coprime s₂ ∧ (a d r₁).natAbs.Coprime (d * g) then
                                          let : NeZero (d * g) := ⟨by omega⟩
                                          let : NeZero s₂ := ⟨by omega⟩
                                          let x0 : ZMod (d * g) :=
                                            (a d r₂ : ZMod (d * g)) * (n₁ : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹
                                          let B : ZMod s₂ :=
                                            ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.1)⁻¹ : ZMod s₂) -
                                             (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.1)⁻¹ : ZMod s₂)) *
                                            (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.1)⁻¹ : ZMod s₂)
                                          (((N / ((d * g * s₂ : ℕ) : ℝ) : ℝ) : ℂ)) *
                                            ((∑' ℓ : ℤ,
                                                𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / ((d * g * s₂ : ℕ) : ℝ)) *
                                                  ZMod.stdAddChar ((x0 * (ℓ : ZMod (d * g))) *
                                                    (↑(ZMod.unitOfCoprime s₂ hcop.2.2.1.symm)⁻¹ : ZMod (d * g))) *
                                                  kloostermanSum s₂
                                                    ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.1)⁻¹ : ZMod s₂)) B) -
                                              (𝓕 (dispPhiS : ℝ → ℂ) 0 * kloostermanSum s₂ 0 B +
                                               ∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
                                                 𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / ((d * g * s₂ : ℕ) : ℝ)) *
                                                   ZMod.stdAddChar ((x0 * (ℓ : ZMod (d * g))) *
                                                     (↑(ZMod.unitOfCoprime s₂ hcop.2.2.1.symm)⁻¹ : ZMod (d * g))) *
                                                   kloostermanSum s₂
                                                     ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.1)⁻¹ : ZMod s₂)) B))
                                        else 0‖ ≤
                                      4 * C0 ^ 2 * C_tr * ((R : ℝ) / (g : ℝ)) * T_trunc⁻¹ ^ (K_dec - 1) := by
                                    intro n₁ n₁' h h'
                                    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul,
                                      starRingEnd_apply, norm_star, starRingEnd_apply, norm_star, starRingEnd_apply, norm_star]
                                    have hF12 : ‖𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * s₁ * s₂ : ℕ) : ℝ))‖ *
                                        ‖𝓕 (dispPhiS : ℝ → ℂ) ((h' : ℝ) * M / ((d * g * s₁' * s₂ : ℕ) : ℝ))‖ ≤ C0 ^ 2 := by
                                      calc _ ≤ C0 * C0 := mul_le_mul (hF_bd _) (hF_bd _) (norm_nonneg _) hC0.le
                                        _ = C0 ^ 2 := by ring
                                    have hp1 : ‖type2PhaseDG d g s₁ s₂ n₁ (a d r₁) h‖ * ‖type2PhaseDG d g s₁' s₂ n₁' (a d r₁') h'‖ ≤ 1 :=
                                      (mul_le_mul (norm_type2PhaseDG_le _ _ _ _ _ _ _) (norm_type2PhaseDG_le _ _ _ _ _ _ _)
                                        (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
                                    have hp2 : ‖type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h‖ * ‖type2PhaseS1 d g s₁' s₂ n₁' (a d r₁') h'‖ ≤ 1 :=
                                      (mul_le_mul (norm_type2PhaseS1_le _ _ _ _ _ _ _) (norm_type2PhaseS1_le _ _ _ _ _ _ _)
                                        (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
                                    have htail_bd : ‖if hcop : 1 ≤ d * g ∧ 1 ≤ s₂ ∧ (d * g).Coprime s₂ ∧
                                          s₁.Coprime s₂ ∧ s₁'.Coprime s₂ ∧ (a d r₁).natAbs.Coprime (d * g) then
                                        let : NeZero (d * g) := ⟨by omega⟩
                                        let : NeZero s₂ := ⟨by omega⟩
                                        let x0 : ZMod (d * g) :=
                                          (a d r₂ : ZMod (d * g)) * (n₁ : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹
                                        let B : ZMod s₂ :=
                                          ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.1)⁻¹ : ZMod s₂) -
                                           (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.1)⁻¹ : ZMod s₂)) *
                                          (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.1)⁻¹ : ZMod s₂)
                                        (((N / ((d * g * s₂ : ℕ) : ℝ) : ℝ) : ℂ)) *
                                          ((∑' ℓ : ℤ,
                                              𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / ((d * g * s₂ : ℕ) : ℝ)) *
                                                ZMod.stdAddChar ((x0 * (ℓ : ZMod (d * g))) *
                                                  (↑(ZMod.unitOfCoprime s₂ hcop.2.2.1.symm)⁻¹ : ZMod (d * g))) *
                                                kloostermanSum s₂
                                                  ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.1)⁻¹ : ZMod s₂)) B) -
                                            (𝓕 (dispPhiS : ℝ → ℂ) 0 * kloostermanSum s₂ 0 B +
                                             ∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
                                               𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / ((d * g * s₂ : ℕ) : ℝ)) *
                                                 ZMod.stdAddChar ((x0 * (ℓ : ZMod (d * g))) *
                                                   (↑(ZMod.unitOfCoprime s₂ hcop.2.2.1.symm)⁻¹ : ZMod (d * g))) *
                                                 kloostermanSum s₂
                                                   ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.1)⁻¹ : ZMod s₂)) B))
                                      else 0‖ ≤ 4 * C_tr * ((R : ℝ) / (g : ℝ)) * T_trunc⁻¹ ^ (K_dec - 1) := by
                                      split_ifs with hcop
                                      · have h1 := type2_poisson_n2_tail_bound hKdec hC_tr hdecK hdg1 hs2 hdg_s2 hLG hNpos hT hLG_r2
                                          ((a d r₂ : ZMod (d * g)) * (n₁ : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹)
                                          (((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.1)⁻¹ : ZMod s₂) -
                                            (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.1)⁻¹ : ZMod s₂)) *
                                           (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.1)⁻¹ : ZMod s₂))
                                        refine h1.trans ?_
                                        calc 2 * C_tr * (s₂ : ℝ) * T_trunc⁻¹ ^ (K_dec - 1)
                                            ≤ 2 * C_tr * (2 * (R : ℝ) / (g : ℝ)) * T_trunc⁻¹ ^ (K_dec - 1) :=
                                              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2_le (by positivity)) (by positivity)
                                          _ = 4 * C_tr * ((R : ℝ) / (g : ℝ)) * T_trunc⁻¹ ^ (K_dec - 1) := by ring
                                      · rw [norm_zero]; positivity
                                    calc _ ≤ C0 ^ 2 * 1 * 1 * (4 * C_tr * ((R : ℝ) / (g : ℝ)) * T_trunc⁻¹ ^ (K_dec - 1)) :=
                                          mul_le_mul (mul_le_mul (mul_le_mul hF12 hp1 (by positivity) (by positivity)) hp2 (by positivity) (by positivity))
                                            htail_bd (norm_nonneg _) (by positivity)
                                      _ = 4 * C0 ^ 2 * C_tr * ((R : ℝ) / (g : ℝ)) * T_trunc⁻¹ ^ (K_dec - 1) := by ring
                                  refine (mul_le_mul (mul_le_mul hc12 hinv_s12 (by positivity) zero_le_one)
                                    (show ‖_‖ ≤ 128 * C0 ^ 2 * C_tr * ((R : ℝ) / (g : ℝ)) * N ^ 2 * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) by
                                      refine (norm_sum_le _ _).trans ?_
                                      calc _ ≤ ∑ _n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                                              ((2 * N) * (16 * C0 ^ 2 * C_tr * ((R : ℝ) / (g : ℝ)) * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1))) := by
                                            refine Finset.sum_le_sum fun n₁ hn₁ => (norm_sum_le _ _).trans ?_
                                            calc _ ≤ ∑ _n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                                                    ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ))),
                                                    (16 * C0 ^ 2 * C_tr * ((R : ℝ) / (g : ℝ)) * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) := by
                                                  refine Finset.sum_le_sum fun n₁' hn₁' => ?_
                                                  rw [norm_mul, norm_mul, starRingEnd_apply, norm_star]
                                                  have hβ12 : ‖β n₁‖ * ‖β n₁'‖ ≤ 1 :=
                                                    (mul_le_mul (hNset n₁ (Finset.mem_filter.mp hn₁).1).2.2
                                                      (hNset n₁' (Finset.mem_filter.mp hn₁').1).2.2 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
                                                  refine (mul_le_mul hβ12 ?_ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
                                                  refine (norm_sum_le _ _).trans ?_
                                                  calc _ ≤ ∑ _h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                                                          ((2 * (H_G : ℝ)) * (4 * C0 ^ 2 * C_tr * ((R : ℝ) / (g : ℝ)) * T_trunc⁻¹ ^ (K_dec - 1))) := by
                                                        refine Finset.sum_le_sum fun h _ => (norm_sum_le _ _).trans ?_
                                                        calc _ ≤ ∑ _h' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                                                                (4 * C0 ^ 2 * C_tr * ((R : ℝ) / (g : ℝ)) * T_trunc⁻¹ ^ (K_dec - 1)) :=
                                                              Finset.sum_le_sum fun h' _ => hinner_pt n₁ n₁' h h'
                                                          _ = (((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).card : ℝ) *
                                                                (4 * C0 ^ 2 * C_tr * ((R : ℝ) / (g : ℝ)) * T_trunc⁻¹ ^ (K_dec - 1)) := by
                                                              rw [Finset.sum_const, nsmul_eq_mul]
                                                          _ ≤ _ := mul_le_mul_of_nonneg_right hcard_h (by positivity)
                                                    _ = (((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).card : ℝ) *
                                                          ((2 * (H_G : ℝ)) * (4 * C0 ^ 2 * C_tr * ((R : ℝ) / (g : ℝ)) * T_trunc⁻¹ ^ (K_dec - 1))) := by
                                                        rw [Finset.sum_const, nsmul_eq_mul]
                                                    _ ≤ (2 * (H_G : ℝ)) * ((2 * (H_G : ℝ)) * (4 * C0 ^ 2 * C_tr * ((R : ℝ) / (g : ℝ)) * T_trunc⁻¹ ^ (K_dec - 1))) :=
                                                        mul_le_mul_of_nonneg_right hcard_h (by positivity)
                                                    _ = 16 * C0 ^ 2 * C_tr * ((R : ℝ) / (g : ℝ)) * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) := by ring
                                              _ = ((N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                                                    ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ)))).card : ℝ) * _ := by
                                                  rw [Finset.sum_const, nsmul_eq_mul]
                                              _ ≤ (2 * N) * _ := mul_le_mul_of_nonneg_right
                                                  ((by exact_mod_cast Finset.card_filter_le _ _ : _ ≤ (N_set.card : ℝ)).trans hNcard) (by positivity)
                                        _ = ((N_set.filter (fun n : ℕ => n.Coprime (d * r₁))).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
                                        _ ≤ (2 * N) * ((2 * N) * (16 * C0 ^ 2 * C_tr * ((R : ℝ) / (g : ℝ)) * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1))) :=
                                            mul_le_mul_of_nonneg_right
                                              ((by exact_mod_cast Finset.card_filter_le _ _ : _ ≤ (N_set.card : ℝ)).trans hNcard) (by positivity)
                                        _ ≤ 128 * C0 ^ 2 * C_tr * ((R : ℝ) / (g : ℝ)) * N ^ 2 * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) := by
                                            have hnn : 0 ≤ 64 * C0 ^ 2 * C_tr * ((R : ℝ) / (g : ℝ)) * N ^ 2 * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) := by positivity
                                            linarith only [hnn])
                                    (norm_nonneg _) (by positivity)).trans_eq (by ring)
                              _ = (((R_set d).filter (fun r₁' : ℕ => Nat.gcd r₁' r₂ = g)).card : ℝ) * _ := by
                                  rw [Finset.sum_const, nsmul_eq_mul]
                              _ ≤ _ := mul_le_mul_of_nonneg_right hr1_card (by positivity)
                        _ = (((R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g)).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
                        _ ≤ (2 * (R : ℝ) / (g : ℝ)) * ((2 * (R : ℝ) / (g : ℝ)) *
                              (128 * C0 ^ 2 * C_tr * ((g : ℝ) / (R : ℝ)) ^ 2 * ((R : ℝ) / (g : ℝ)) *
                                N ^ 2 * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1))) := mul_le_mul_of_nonneg_right hr1_card (by positivity)
                        _ = 512 * C0 ^ 2 * C_tr * ((R : ℝ) / (g : ℝ)) * N ^ 2 * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) := by
                            field_simp [hRpos.ne', hgpos.ne']; ring
                  _ = (((R_set d).filter (fun r₂ : ℕ => g ∣ r₂)).card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
                  _ ≤ (2 * (R : ℝ) / (g : ℝ)) * (512 * C0 ^ 2 * C_tr * ((R : ℝ) / (g : ℝ)) * N ^ 2 * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) :=
                      mul_le_mul_of_nonneg_right hrg_card (by positivity)
                  _ = 1024 * C0 ^ 2 * C_tr * ((R : ℝ) ^ 2 / (g : ℝ) ^ 2) * N ^ 2 * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) := by ring
                  _ ≤ 1024 * C0 ^ 2 * C_tr * ((R : ℝ) ^ 2 / (G : ℝ) ^ 2) * N ^ 2 * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) := by
                      have hinv : (R : ℝ) ^ 2 / (g : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 / (G : ℝ) ^ 2 :=
                        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hGpos.le hg_ge 2)
                      have hL : 1024 * C0 ^ 2 * C_tr * ((R : ℝ) ^ 2 / (g : ℝ) ^ 2) * N ^ 2 * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) =
                          ((R : ℝ) ^ 2 / (g : ℝ) ^ 2) * (1024 * C0 ^ 2 * C_tr * N ^ 2 * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) := by ring
                      have hR' : 1024 * C0 ^ 2 * C_tr * ((R : ℝ) ^ 2 / (G : ℝ) ^ 2) * N ^ 2 * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) =
                          ((R : ℝ) ^ 2 / (G : ℝ) ^ 2) * (1024 * C0 ^ 2 * C_tr * N ^ 2 * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) := by ring
                      rw [hL, hR']; exact mul_le_mul_of_nonneg_right hinv (by positivity)
            _ = (G : ℝ) * (1024 * C0 ^ 2 * C_tr * ((R : ℝ) ^ 2 / (G : ℝ) ^ 2) * N ^ 2 * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) := by
                rw [Finset.sum_const, nsmul_eq_mul, hGcard]
            _ = 1024 * C0 ^ 2 * C_tr * ((R : ℝ) ^ 2 / (G : ℝ)) * N ^ 2 * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) := by
                field_simp [hGpos.ne']
      _ = (D_set.card : ℝ) * _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (D : ℝ)) * (1024 * C0 ^ 2 * C_tr * ((R : ℝ) ^ 2 / (G : ℝ)) * N ^ 2 * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) :=
          mul_le_mul_of_nonneg_right hDcard (by positivity)
      _ = 2048 * C0 ^ 2 * C_tr * ((D : ℝ) * (R : ℝ) ^ 2 / (G : ℝ)) * N ^ 2 * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) := by ring
  -- Step 3: Combine `hCS_step`, `hS2_diff`, and `type2_s2_l0_bound`!
  have hL0 := type2_s2_l0_bound hC0 hF_bd hD hR hG hHG hM hN hHG_small hN_lt_DR hDsub hRsub hac hNset
  have hS2_le : S2_R ≤
      (max 1 (max (512 * C0 ^ 3) (2048 * C0 ^ 2 * C_tr))) *
        (N ^ 2 * (H_G : ℝ) ^ 2 +
         (H_G : ℝ) * N ^ 3 / ((D : ℝ) * (G : ℝ)) +
         (D : ℝ) * (R : ℝ) ^ 2 / (G : ℝ) * N ^ 2 * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) +
         ‖type2S2OscBlock D_set N_set R_set β a c M N G H_G L_G‖) := by
    have htri : S2_R ≤ ‖type2S2L0Sum D_set N_set R_set β a c M N G H_G‖ +
        ‖type2S2OscBlock D_set N_set R_set β a c M N G H_G L_G‖ +
        ‖((S2_R : ℝ) : ℂ) - (type2S2L0Sum D_set N_set R_set β a c M N G H_G +
          type2S2OscBlock D_set N_set R_set β a c M N G H_G L_G)‖ := by
      have h1 : S2_R = ‖((S2_R : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hS2_nn]
      have hid : ((S2_R : ℝ) : ℂ) =
          (type2S2L0Sum D_set N_set R_set β a c M N G H_G +
            type2S2OscBlock D_set N_set R_set β a c M N G H_G L_G) +
          (((S2_R : ℝ) : ℂ) - (type2S2L0Sum D_set N_set R_set β a c M N G H_G +
            type2S2OscBlock D_set N_set R_set β a c M N G H_G L_G)) := by ring
      conv_lhs => rw [h1, hid]
      have ha := norm_add_le (type2S2L0Sum D_set N_set R_set β a c M N G H_G +
          type2S2OscBlock D_set N_set R_set β a c M N G H_G L_G)
        (((S2_R : ℝ) : ℂ) - (type2S2L0Sum D_set N_set R_set β a c M N G H_G +
          type2S2OscBlock D_set N_set R_set β a c M N G H_G L_G))
      have hb := norm_add_le (type2S2L0Sum D_set N_set R_set β a c M N G H_G)
        (type2S2OscBlock D_set N_set R_set β a c M N G H_G L_G)
      linarith only [ha, hb]
    set K := max 1 (max (512 * C0 ^ 3) (2048 * C0 ^ 2 * C_tr))
    have hK1 : 1 ≤ K := le_max_left _ _
    have hK2 : 512 * C0 ^ 3 ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    have hK3 : 2048 * C0 ^ 2 * C_tr ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    have hL0' : ‖type2S2L0Sum D_set N_set R_set β a c M N G H_G‖ ≤
        K * (N ^ 2 * (H_G : ℝ) ^ 2 + (H_G : ℝ) * N ^ 3 / ((D : ℝ) * (G : ℝ))) :=
      hL0.trans (mul_le_mul_of_nonneg_right hK2 (by positivity))
    have hT' : ‖((S2_R : ℝ) : ℂ) - (type2S2L0Sum D_set N_set R_set β a c M N G H_G +
        type2S2OscBlock D_set N_set R_set β a c M N G H_G L_G)‖ ≤
        K * ((D : ℝ) * (R : ℝ) ^ 2 / (G : ℝ) * N ^ 2 * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) := by
      refine hS2_diff.trans ?_
      have hL : 2048 * C0 ^ 2 * C_tr * ((D : ℝ) * (R : ℝ) ^ 2 / (G : ℝ)) * N ^ 2 * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1) =
          (2048 * C0 ^ 2 * C_tr) * ((D : ℝ) * (R : ℝ) ^ 2 / (G : ℝ) * N ^ 2 * (H_G : ℝ) ^ 2 * T_trunc⁻¹ ^ (K_dec - 1)) := by ring
      rw [hL]; exact mul_le_mul_of_nonneg_right hK3 (by positivity)
    have hO' : ‖type2S2OscBlock D_set N_set R_set β a c M N G H_G L_G‖ ≤
        K * ‖type2S2OscBlock D_set N_set R_set β a c M N G H_G L_G‖ := by
      simpa using mul_le_mul_of_nonneg_right hK1 (norm_nonneg _)
    linarith only [htri, hL0', hT', hO']
  calc ‖type2S1OscBlock D_set N_set R_set β a c M G H_G‖ ^ 2
      ≤ (8 * M ^ 2 * N / ((D : ℝ) * (R : ℝ))) * S2_R := hCS_step
    _ ≤ (8 * M ^ 2 * N / ((D : ℝ) * (R : ℝ))) *
        ((max 1 (max (512 * C0 ^ 3) (2048 * C0 ^ 2 * C_tr))) * _) :=
        mul_le_mul_of_nonneg_left hS2_le (by positivity)
    _ = C_big * (M ^ 2 * N / ((D : ℝ) * (R : ℝ))) * _ := by dsimp only [C_big]; ring

end
end MaynardPascadi.Part1Type2S2
