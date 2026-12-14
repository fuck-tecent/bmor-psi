import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1Type2S3Aux

/-!
`Part1Type2S3`: Stage-3 Cauchy–Schwarz, 2D smoothing and Poisson summation in `(n₁, n₁')`,
and assembly with `type2_s3_Vne0_bound` and `type2_s3_V0_bound` (`part1_type2_stage3_bound`).
-/

namespace MaynardPascadi.Part1Type2S3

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
open MaynardPascadi.Part1Type2S2

noncomputable section

/-! ### 2. Stage-3 Cauchy–Schwarz, 2D Poisson, and `V ≠ 0` + `V = 0` bound -/

private lemma coprime_of_mul_squarefree {a b : ℕ} (h : Squarefree (a * b)) : a.Coprime b := by
  rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  exact hp.not_isUnit (h p (mul_dvd_mul (hpg.trans (Nat.gcd_dvd_left a b)) (hpg.trans (Nat.gcd_dvd_right a b))))

set_option maxHeartbeats 800000 in
/-- Stage-3 bound on `‖type2S2OscBlock‖ ^ 2`: applies Cauchy–Schwarz in `(d, g, r₁, r₁', n₁, n₁')`,
smooths `(n₁, n₁')`, applies 2D Poisson (`norm_s3Term2D_le`), and bounds the resulting 5-Kloosterman
sum via `type2_s3_Vne0_bound` and `type2_s3_V0_bound`. -/
theorem part1_type2_stage3_bound (K_dec : ℕ) (hKdec : 2 ≤ K_dec) :
    ∃ C_S3 : ℝ, 0 < C_S3 ∧
      ∀ {D R G H_G L_G : ℕ} {M N T_trunc D_q D_V : ℝ}
        {D_set N_set : Finset ℕ} {R_set : ℕ → Finset ℕ}
        {β : ℕ → ℂ} {a : ℕ → ℕ → ℤ} {c : ℕ → ℕ → ℂ},
        1 ≤ D → 1 ≤ R → 1 ≤ G → 1 ≤ H_G → 1 ≤ L_G →
        1 ≤ M → 1 ≤ N → 1 ≤ T_trunc → 1 ≤ D_q → 1 ≤ D_V →
        2 * G * H_G ≤ R →
        4 * (D : ℝ) * (R : ℝ) / N * T_trunc ≤ (L_G : ℝ) →
        D_set ⊆ Finset.Icc D (2 * D) →
        (∀ d ∈ D_set, R_set d ⊆ (Finset.Icc R (2 * R)).filter (fun r : ℕ => Squarefree r ∧ d.Coprime r)) →
        (∀ d ∈ D_set, (d.divisors.card : ℝ) ≤ D_q) →
        (∀ d ∈ D_set, ∀ r ∈ R_set d, (r.divisors.card : ℝ) ≤ D_q) →
        (∀ d ∈ D_set, ∀ r ∈ R_set d, (a d r).natAbs.Coprime (d * r) ∧ ‖c d r‖ ≤ 1) →
        (∀ n ∈ N_set, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ ‖β n‖ ≤ 1) →
        (∀ m : ℕ, 1 ≤ m → m ≤ 16 * (2 * R / G) ^ 2 * H_G → (m.divisors.card : ℝ) ≤ D_V) →
        ‖type2S2OscBlock D_set N_set R_set β a c M N G H_G L_G‖ ^ 2 ≤
          C_S3 * ((G : ℝ) * N ^ 3 / ((D : ℝ) * (R : ℝ) ^ 2)) * (2 * N / ((D : ℝ) * (G : ℝ)) + 1) *
            (N ^ 2 *
              (D_q ^ 10 * D_V ^ 2 / Real.sqrt ((D : ℝ) * (G : ℝ)) * ((R : ℝ) / (G : ℝ)) * (L_G : ℝ) ^ 2 * (H_G : ℝ) ^ 2 *
                ((H_G : ℝ) * (L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ)) + (H_G : ℝ) + 2 * (R : ℝ) / (G : ℝ)) ^ 2 +
               D_q ^ 12 * D_V * (Real.log (2 * (R : ℝ) / (G : ℝ)) + 1) * ((L_G : ℝ) / ((D : ℝ) * (G : ℝ)) + 1) *
                (L_G : ℝ) * (H_G : ℝ) ^ 2 * ((L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ)) + 2 * (R : ℝ) / (G : ℝ)) ^ 2) +
             (D : ℝ) ^ 2 * (R : ℝ) ^ 5 / (G : ℝ) ^ 3 * (H_G : ℝ) ^ 4 * (L_G : ℝ) ^ 2 *
               (N / ((D : ℝ) * (G : ℝ)) + (L_G : ℝ) * N / ((D : ℝ) * (G : ℝ)) + 1) * T_trunc⁻¹ ^ (K_dec - 1)) := by
  obtain ⟨C0, hC0, hdec0⟩ := schwartz_fourier_decay dispPhiS 0
  obtain ⟨C_tr, hC_tr, hdecK⟩ := schwartz_fourier_decay dispPhiS K_dec
  have hF_bd : ∀ ξ : ℝ, ‖𝓕 (dispPhiS : ℝ → ℂ) ξ‖ ≤ C0 := fun ξ => by simpa using hdec0 ξ
  set C_S3 : ℝ := 256 * max (67108864 * C0 ^ 8) (524288 * C0 ^ 6 * (C0 + 1) * C_tr)
  refine ⟨C_S3, by positivity, ?_⟩
  intro D R G H_G L_G M N T_trunc D_q D_V D_set N_set R_set β a c
    hD hR hG hHG hLG hM hN hT hDq hDV h2GH hLG_ge hDsub hRsub hτD hτR hac hNset hτ_V
  have h2G : 2 * G ≤ R := (Nat.le_mul_of_pos_right (2 * G) hHG).trans h2GH
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hGpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG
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
  have hGcard : ((Finset.Ico G (2 * G)).card : ℝ) = (G : ℝ) := by
    have : (Finset.Ico G (2 * G)).card = G := by rw [Nat.card_Ico]; omega
    exact_mod_cast this
  have hHcard : (((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).card : ℝ) ≤ 2 * (H_G : ℝ) := by
    have hsub : (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0) ⊆ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).erase 0 :=
      fun h hh => Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hh).2, (Finset.mem_filter.mp hh).1⟩
    have hc : ((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).card ≤ 2 * H_G := by
      calc _ ≤ ((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).erase 0).card := Finset.card_le_card hsub
        _ = (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).card - 1 :=
            Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        _ = 2 * H_G := by rw [Int.card_Icc]; omega
    exact_mod_cast hc
  have hrg_card : ∀ d ∈ D_set, ∀ g ∈ Finset.Ico G (2 * G),
      (((R_set d).filter (fun r : ℕ => g ∣ r)).card : ℝ) ≤ 2 * (R : ℝ) / (G : ℝ) := fun d hd g hg => by
    have hgI := Finset.mem_Ico.mp hg
    have hg1 : 1 ≤ g := by omega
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
      _ ≤ 2 * (R : ℝ) / (g : ℝ) := by simpa [Nat.cast_mul] using (Nat.cast_div_le (m := 2 * R) (n := g) (α := ℝ))
      _ ≤ 2 * (R : ℝ) / (G : ℝ) := div_le_div_of_nonneg_left (by positivity) hGpos (by exact_mod_cast hgI.1)
  -- Inner Stage-3 sum `Yt d g r₁ r₁' n₁ n₁'` (with `N / (d * g)` pulled into outer weight!)
  let Yt : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℂ := fun d g r₁ r₁' n₁ n₁' =>
    let s₁ := r₁ / g; let s₁' := r₁' / g
    ∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => Nat.gcd r₁ r₂ = g ∧ Nat.gcd r₁' r₂ = g),
      let s₂ := r₂ / g
      (((1 / (s₂ : ℝ) : ℝ) : ℂ)) *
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
                ∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
                  𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / ((d * g * s₂ : ℕ) : ℝ)) *
                    ZMod.stdAddChar ((x0 * (ℓ : ZMod (d * g))) *
                      (↑(ZMod.unitOfCoprime s₂ hcop.2.2.1.symm)⁻¹ : ZMod (d * g))) *
                    kloostermanSum s₂
                      ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.1)⁻¹ : ZMod s₂)) B
              else 0
  set Ω₃ := D_set.sigma fun d => (Finset.Ico G (2 * G)).sigma fun g =>
    ((R_set d).filter (fun r₁ : ℕ => g ∣ r₁)).sigma fun r₁ =>
      ((R_set d).filter (fun r₁' : ℕ => g ∣ r₁')).sigma fun r₁' =>
        (N_set.filter (fun n : ℕ => n.Coprime (d * r₁))).sigma fun n₁ =>
          N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
            ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ)))
  let w_out : (Σ d : ℕ, Σ g : ℕ, Σ r₁ : ℕ, Σ r₁' : ℕ, Σ n₁ : ℕ, ℕ) → ℂ := fun w =>
    let d := w.1; let g := w.2.1; let r₁ := w.2.2.1; let r₁' := w.2.2.2.1
    let n₁ := w.2.2.2.2.1; let n₁' := w.2.2.2.2.2
    c d r₁ * starRingEnd ℂ (c d r₁') * (((1 / (((r₁ / g : ℕ) : ℝ) * ((r₁' / g : ℕ) : ℝ)) : ℝ) : ℂ)) *
      β n₁ * starRingEnd ℂ (β n₁') * (((N / ((d * g : ℕ) : ℝ) : ℝ) : ℂ))
  have hrew_Ω₃ : type2S2OscBlock D_set N_set R_set β a c M N G H_G L_G =
      ∑ w ∈ Ω₃, w_out w * Yt w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2 := by
    unfold type2S2OscBlock; dsimp only [Ω₃]
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun r₁' _ => ?_
    rw [Finset.sum_sigma, Finset.mul_sum]; refine Finset.sum_congr rfl fun n₁ _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n₁' _ => ?_
    dsimp only [w_out, Yt]; rw [← mul_assoc, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r₂ _ => ?_
    have hfac : (((N / ((d * g * (r₂ / g) : ℕ) : ℝ) : ℝ) : ℂ)) =
        (((N / ((d * g : ℕ) : ℝ) : ℝ) : ℂ)) * (((1 / ((r₂ / g : ℕ) : ℝ) : ℝ) : ℂ)) := by
      rw [← Complex.ofReal_mul]; congr 1
      have h1 : ((d * g * (r₂ / g) : ℕ) : ℝ) = ((d * g : ℕ) : ℝ) * ((r₂ / g : ℕ) : ℝ) := by push_cast; ring
      rw [h1]; ring
    rw [hfac]; ring
  -- Step 1: Outer L² bound on `Ω₃`
  have hΩ₃_L2 : (∑ w ∈ Ω₃, ‖w_out w‖ ^ 2) ≤
      256 * ((G : ℝ) * N ^ 3 / ((D : ℝ) * (R : ℝ) ^ 2)) * (2 * N / ((D : ℝ) * (G : ℝ)) + 1) := by
    have hcard_Ω₃ : (Ω₃.card : ℝ) ≤
        16 * (D : ℝ) * (R : ℝ) ^ 2 * N / (G : ℝ) * (2 * N / ((D : ℝ) * (G : ℝ)) + 1) := by
      dsimp only [Ω₃]; rw [Finset.card_sigma, Nat.cast_sum]
      have hd_bd : ∀ d ∈ D_set,
          ((((Finset.Ico G (2 * G)).sigma fun g =>
              ((R_set d).filter (fun r₁ : ℕ => g ∣ r₁)).sigma fun r₁ =>
                ((R_set d).filter (fun r₁' : ℕ => g ∣ r₁')).sigma fun r₁' =>
                  (N_set.filter (fun n : ℕ => n.Coprime (d * r₁))).sigma fun n₁ =>
                    N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                      ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ)))).card : ℕ) : ℝ) ≤
          8 * (R : ℝ) ^ 2 * N / (G : ℝ) * (2 * N / ((D : ℝ) * (G : ℝ)) + 1) := by
        intro d hd; have hdI := Finset.mem_Icc.mp (hDsub hd); rw [Finset.card_sigma, Nat.cast_sum]
        have hg_bd : ∀ g ∈ Finset.Ico G (2 * G),
            (((((R_set d).filter (fun r₁ : ℕ => g ∣ r₁)).sigma fun r₁ =>
                ((R_set d).filter (fun r₁' : ℕ => g ∣ r₁')).sigma fun r₁' =>
                  (N_set.filter (fun n : ℕ => n.Coprime (d * r₁))).sigma fun n₁ =>
                    N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                      ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ)))).card : ℕ) : ℝ) ≤
            8 * (R : ℝ) ^ 2 * N / (G : ℝ) ^ 2 * (2 * N / ((D : ℝ) * (G : ℝ)) + 1) := by
          intro g hg; have hgI := Finset.mem_Ico.mp hg
          have hdg1 : 1 ≤ d * g := Nat.mul_pos (by omega) (by omega)
          have : NeZero (d * g) := ⟨by omega⟩
          rw [Finset.card_sigma, Nat.cast_sum]
          have hr1_bd : ∀ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => g ∣ r₁),
              (((((R_set d).filter (fun r₁' : ℕ => g ∣ r₁')).sigma fun r₁' =>
                  (N_set.filter (fun n : ℕ => n.Coprime (d * r₁))).sigma fun n₁ =>
                    N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                      ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ)))).card : ℕ) : ℝ) ≤
              4 * (R : ℝ) * N / (G : ℝ) * (2 * N / ((D : ℝ) * (G : ℝ)) + 1) := by
            intro r₁ hr₁
            obtain ⟨hr1m, hgr1⟩ := Finset.mem_filter.mp hr₁
            have ha1_dg : (a d r₁).natAbs.Coprime (d * g) :=
              (hac d hd r₁ hr1m).1.coprime_dvd_right (Nat.mul_dvd_mul_left d hgr1)
            have hu_a1 : IsUnit (a d r₁ : ZMod (d * g)) := isUnit_intCast_zmod_of_coprime ha1_dg.symm
            rw [Finset.card_sigma, Nat.cast_sum]
            have hr1'_bd : ∀ r₁' ∈ (R_set d).filter (fun r₁' : ℕ => g ∣ r₁'),
                ((((N_set.filter (fun n : ℕ => n.Coprime (d * r₁))).sigma fun n₁ =>
                    N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                      ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ)))).card : ℕ) : ℝ) ≤
                2 * N * (2 * N / ((D : ℝ) * (G : ℝ)) + 1) := by
              intro r₁' _; rw [Finset.card_sigma, Nat.cast_sum]
              have hn1_bd : ∀ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                  ((N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                      ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ)))).card : ℝ) ≤
                  2 * N / ((D : ℝ) * (G : ℝ)) + 1 := by
                intro n₁ _
                set x_fix : ZMod (d * g) := (a d r₁' : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹ * (n₁ : ZMod (d * g))
                have hsub : N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                      ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ))) ⊆
                    (Finset.Icc 1 ⌊2 * N⌋₊).filter (fun n₁' : ℕ => (n₁' : ZMod (d * g)) = x_fix) := by
                  intro n₁' hn₁'; obtain ⟨hn1'N, _, hdvd⟩ := Finset.mem_filter.mp hn₁'
                  refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by
                    have : (1 : ℝ) ≤ (n₁' : ℝ) := hN.trans (hNset n₁' hn1'N).1; exact_mod_cast this,
                    Nat.le_floor (hNset n₁' hn1'N).2.1⟩, ?_⟩
                  have h0 : ((a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ) : ℤ) : ZMod (d * g)) = 0 :=
                    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
                  push_cast at h0
                  have heq : (a d r₁ : ZMod (d * g)) * (n₁' : ZMod (d * g)) = (a d r₁' : ZMod (d * g)) * (n₁ : ZMod (d * g)) :=
                    (sub_eq_zero.mp h0).symm
                  have hmul := congrArg ((a d r₁ : ZMod (d * g))⁻¹ * ·) heq
                  rw [← mul_assoc, ZMod.inv_mul_of_unit _ hu_a1, one_mul] at hmul
                  rw [hmul]; dsimp only [x_fix]; ring
                have hc := (Finset.card_le_card hsub).trans (card_Icc_zmod_eq_le hdg1 x_fix)
                have hdg_ge : (D : ℝ) * (G : ℝ) ≤ ((d * g : ℕ) : ℝ) := by
                  rw [Nat.cast_mul]; exact mul_le_mul (by exact_mod_cast hdI.1) (by exact_mod_cast hgI.1) (by positivity) (by positivity)
                calc ((N_set.filter _).card : ℝ) ≤ ((⌊2 * N⌋₊ / (d * g) + 1 : ℕ) : ℝ) := by exact_mod_cast hc
                  _ = ((⌊2 * N⌋₊ / (d * g) : ℕ) : ℝ) + 1 := by push_cast; ring
                  _ ≤ (⌊2 * N⌋₊ : ℝ) / ((d * g : ℕ) : ℝ) + 1 := add_le_add (Nat.cast_div_le) le_rfl
                  _ ≤ 2 * N / ((D : ℝ) * (G : ℝ)) + 1 := add_le_add
                      (div_le_div₀ (by positivity) (Nat.floor_le (by positivity)) (by positivity) hdg_ge) le_rfl
              calc _ ≤ ∑ _n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)), (2 * N / ((D : ℝ) * (G : ℝ)) + 1) :=
                    Finset.sum_le_sum hn1_bd
                _ = ((N_set.filter (fun n : ℕ => n.Coprime (d * r₁))).card : ℝ) * (2 * N / ((D : ℝ) * (G : ℝ)) + 1) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ ≤ (2 * N) * (2 * N / ((D : ℝ) * (G : ℝ)) + 1) := mul_le_mul_of_nonneg_right
                    ((by exact_mod_cast Finset.card_filter_le _ _ : _ ≤ (N_set.card : ℝ)).trans hNcard) (by positivity)
            calc _ ≤ ∑ _r₁' ∈ (R_set d).filter (fun r₁' : ℕ => g ∣ r₁'), (2 * N * (2 * N / ((D : ℝ) * (G : ℝ)) + 1)) :=
                  Finset.sum_le_sum hr1'_bd
              _ = (((R_set d).filter (fun r₁' : ℕ => g ∣ r₁')).card : ℝ) * (2 * N * (2 * N / ((D : ℝ) * (G : ℝ)) + 1)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ (2 * (R : ℝ) / (G : ℝ)) * (2 * N * (2 * N / ((D : ℝ) * (G : ℝ)) + 1)) :=
                  mul_le_mul_of_nonneg_right (hrg_card d hd g hg) (by positivity)
              _ = 4 * (R : ℝ) * N / (G : ℝ) * (2 * N / ((D : ℝ) * (G : ℝ)) + 1) := by ring
          calc _ ≤ ∑ _r₁ ∈ (R_set d).filter (fun r₁ : ℕ => g ∣ r₁),
                  (4 * (R : ℝ) * N / (G : ℝ) * (2 * N / ((D : ℝ) * (G : ℝ)) + 1)) := Finset.sum_le_sum hr1_bd
            _ = (((R_set d).filter (fun r₁ : ℕ => g ∣ r₁)).card : ℝ) *
                  (4 * (R : ℝ) * N / (G : ℝ) * (2 * N / ((D : ℝ) * (G : ℝ)) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 * (R : ℝ) / (G : ℝ)) * (4 * (R : ℝ) * N / (G : ℝ) * (2 * N / ((D : ℝ) * (G : ℝ)) + 1)) :=
                mul_le_mul_of_nonneg_right (hrg_card d hd g hg) (by positivity)
            _ = 8 * (R : ℝ) ^ 2 * N / (G : ℝ) ^ 2 * (2 * N / ((D : ℝ) * (G : ℝ)) + 1) := by ring
        calc _ ≤ ∑ _g ∈ Finset.Ico G (2 * G), (8 * (R : ℝ) ^ 2 * N / (G : ℝ) ^ 2 * (2 * N / ((D : ℝ) * (G : ℝ)) + 1)) :=
              Finset.sum_le_sum hg_bd
          _ = (G : ℝ) * (8 * (R : ℝ) ^ 2 * N / (G : ℝ) ^ 2 * (2 * N / ((D : ℝ) * (G : ℝ)) + 1)) := by
              rw [Finset.sum_const, nsmul_eq_mul, hGcard]
          _ = 8 * (R : ℝ) ^ 2 * N / (G : ℝ) * (2 * N / ((D : ℝ) * (G : ℝ)) + 1) := by field_simp [hGpos.ne']
      calc _ ≤ ∑ _d ∈ D_set, (8 * (R : ℝ) ^ 2 * N / (G : ℝ) * (2 * N / ((D : ℝ) * (G : ℝ)) + 1)) := Finset.sum_le_sum hd_bd
        _ = (D_set.card : ℝ) * (8 * (R : ℝ) ^ 2 * N / (G : ℝ) * (2 * N / ((D : ℝ) * (G : ℝ)) + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (D : ℝ)) * (8 * (R : ℝ) ^ 2 * N / (G : ℝ) * (2 * N / ((D : ℝ) * (G : ℝ)) + 1)) :=
            mul_le_mul_of_nonneg_right hDcard (by positivity)
        _ = 16 * (D : ℝ) * (R : ℝ) ^ 2 * N / (G : ℝ) * (2 * N / ((D : ℝ) * (G : ℝ)) + 1) := by ring
    have hpt_w : ∀ w ∈ Ω₃, ‖w_out w‖ ^ 2 ≤ (4 * (G : ℝ) * N / ((D : ℝ) * (R : ℝ) ^ 2)) ^ 2 := by
      intro w hw
      obtain ⟨hd, hw2⟩ := Finset.mem_sigma.mp hw
      obtain ⟨hg, hw3⟩ := Finset.mem_sigma.mp hw2
      obtain ⟨hr1, hw4⟩ := Finset.mem_sigma.mp hw3
      obtain ⟨hr1', hw5⟩ := Finset.mem_sigma.mp hw4
      obtain ⟨hn1, hn1'⟩ := Finset.mem_sigma.mp hw5
      have hdI := Finset.mem_Icc.mp (hDsub hd)
      have hgI := Finset.mem_Ico.mp hg
      obtain ⟨hr1m, hgr1⟩ := Finset.mem_filter.mp hr1
      obtain ⟨hr1'm, hgr1'⟩ := Finset.mem_filter.mp hr1'
      have hr1I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub w.1 hd hr1m)).1
      have hr1'I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub w.1 hd hr1'm)).1
      have hs1_ge : (R : ℝ) / (2 * (G : ℝ)) ≤ ((w.2.2.1 / w.2.1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : R ≤ (w.2.2.1 / w.2.1) * (2 * G) := by
          calc R ≤ w.2.2.1 := hr1I.1
            _ = w.2.1 * (w.2.2.1 / w.2.1) := (Nat.mul_div_cancel' hgr1).symm
            _ ≤ (2 * G) * (w.2.2.1 / w.2.1) := Nat.mul_le_mul_right _ (by omega)
            _ = (w.2.2.1 / w.2.1) * (2 * G) := mul_comm _ _
        have hcast : (R : ℝ) ≤ ((w.2.2.1 / w.2.1 : ℕ) : ℝ) * (2 * (G : ℝ)) := by exact_mod_cast h1
        linarith only [hcast]
      have hs1'_ge : (R : ℝ) / (2 * (G : ℝ)) ≤ ((w.2.2.2.1 / w.2.1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : R ≤ (w.2.2.2.1 / w.2.1) * (2 * G) := by
          calc R ≤ w.2.2.2.1 := hr1'I.1
            _ = w.2.1 * (w.2.2.2.1 / w.2.1) := (Nat.mul_div_cancel' hgr1').symm
            _ ≤ (2 * G) * (w.2.2.2.1 / w.2.1) := Nat.mul_le_mul_right _ (by omega)
            _ = (w.2.2.2.1 / w.2.1) * (2 * G) := mul_comm _ _
        have hcast : (R : ℝ) ≤ ((w.2.2.2.1 / w.2.1 : ℕ) : ℝ) * (2 * (G : ℝ)) := by exact_mod_cast h1
        linarith only [hcast]
      have hdg_ge : (D : ℝ) * (G : ℝ) ≤ ((w.1 * w.2.1 : ℕ) : ℝ) := by
        rw [Nat.cast_mul]; exact mul_le_mul (by exact_mod_cast hdI.1) (by exact_mod_cast hgI.1) (by positivity) (by positivity)
      have hinv_s : 1 / (((w.2.2.1 / w.2.1 : ℕ) : ℝ) * ((w.2.2.2.1 / w.2.1 : ℕ) : ℝ)) ≤ 4 * (G : ℝ) ^ 2 / (R : ℝ) ^ 2 := by
        have hprod := mul_le_mul hs1_ge hs1'_ge (by positivity) (by positivity)
        calc 1 / (((w.2.2.1 / w.2.1 : ℕ) : ℝ) * ((w.2.2.2.1 / w.2.1 : ℕ) : ℝ))
            ≤ 1 / (((R : ℝ) / (2 * (G : ℝ))) * ((R : ℝ) / (2 * (G : ℝ)))) := one_div_le_one_div_of_le (by positivity) hprod
          _ = 4 * (G : ℝ) ^ 2 / (R : ℝ) ^ 2 := by field_simp [hRpos.ne', hGpos.ne']; ring
      have hNdg : N / ((w.1 * w.2.1 : ℕ) : ℝ) ≤ N / ((D : ℝ) * (G : ℝ)) :=
        div_le_div_of_nonneg_left hNpos.le (by positivity) hdg_ge
      have hw_le : ‖w_out w‖ ≤ 4 * (G : ℝ) * N / ((D : ℝ) * (R : ℝ) ^ 2) := by
        dsimp only [w_out]
        simp only [norm_mul, starRingEnd_apply, norm_star, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (((w.2.2.1 / w.2.1 : ℕ) : ℝ) * ((w.2.2.2.1 / w.2.1 : ℕ) : ℝ))),
          Real.norm_of_nonneg (by positivity : 0 ≤ N / ((w.1 * w.2.1 : ℕ) : ℝ))]
        have h1 : ‖c w.1 w.2.2.1‖ * ‖c w.1 w.2.2.2.1‖ ≤ 1 :=
          (mul_le_mul (hac w.1 hd w.2.2.1 hr1m).2 (hac w.1 hd w.2.2.2.1 hr1'm).2 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
        have h2 : ‖β w.2.2.2.2.1‖ * ‖β w.2.2.2.2.2‖ ≤ 1 :=
          (mul_le_mul (hNset w.2.2.2.2.1 (Finset.mem_filter.mp hn1).1).2.2
            (hNset w.2.2.2.2.2 (Finset.mem_filter.mp hn1').1).2.2 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
        calc ‖c w.1 w.2.2.1‖ * ‖c w.1 w.2.2.2.1‖ *
              (1 / (((w.2.2.1 / w.2.1 : ℕ) : ℝ) * ((w.2.2.2.1 / w.2.1 : ℕ) : ℝ))) *
              ‖β w.2.2.2.2.1‖ * ‖β w.2.2.2.2.2‖ * (N / ((w.1 * w.2.1 : ℕ) : ℝ))
            = (‖c w.1 w.2.2.1‖ * ‖c w.1 w.2.2.2.1‖) * (‖β w.2.2.2.2.1‖ * ‖β w.2.2.2.2.2‖) *
              (1 / (((w.2.2.1 / w.2.1 : ℕ) : ℝ) * ((w.2.2.2.1 / w.2.1 : ℕ) : ℝ))) * (N / ((w.1 * w.2.1 : ℕ) : ℝ)) := by ring
          _ ≤ 1 * 1 * (4 * (G : ℝ) ^ 2 / (R : ℝ) ^ 2) * (N / ((D : ℝ) * (G : ℝ))) :=
              mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (by positivity) zero_le_one) hinv_s (by positivity) (by positivity))
                hNdg (by positivity) (by positivity)
          _ = 4 * (G : ℝ) * N / ((D : ℝ) * (R : ℝ) ^ 2) := by field_simp [hDpos.ne', hRpos.ne', hGpos.ne']
      exact pow_le_pow_left₀ (norm_nonneg _) hw_le 2
    calc _ ≤ ∑ _w ∈ Ω₃, (4 * (G : ℝ) * N / ((D : ℝ) * (R : ℝ) ^ 2)) ^ 2 := Finset.sum_le_sum hpt_w
      _ = (Ω₃.card : ℝ) * (4 * (G : ℝ) * N / ((D : ℝ) * (R : ℝ) ^ 2)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (16 * (D : ℝ) * (R : ℝ) ^ 2 * N / (G : ℝ) * (2 * N / ((D : ℝ) * (G : ℝ)) + 1)) *
            (4 * (G : ℝ) * N / ((D : ℝ) * (R : ℝ) ^ 2)) ^ 2 := mul_le_mul_of_nonneg_right hcard_Ω₃ (by positivity)
      _ = 256 * ((G : ℝ) * N ^ 3 / ((D : ℝ) * (R : ℝ) ^ 2)) * (2 * N / ((D : ℝ) * (G : ℝ)) + 1) := by
          field_simp [hDpos.ne', hRpos.ne', hGpos.ne']; ring
  -- Step 2: CS + smooth `(n₁, n₁')`
  set S3_R : ℝ :=
    ∑ d ∈ D_set, ∑ g ∈ Finset.Ico G (2 * G),
      ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => g ∣ r₁),
        ∑ r₁' ∈ (R_set d).filter (fun r₁' : ℕ => g ∣ r₁'),
          ∑ n₁ ∈ (Finset.Icc 1 N_cap).filter (fun n : ℕ => n.Coprime (d * r₁)),
            ∑ n₁' ∈ (Finset.Icc 1 N_cap).filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ))),
              dispPhi ((n₁ : ℝ) / N) * dispPhi ((n₁' : ℝ) / N) * ‖Yt d g r₁ r₁' n₁ n₁'‖ ^ 2
  have hCS_step : ‖type2S2OscBlock D_set N_set R_set β a c M N G H_G L_G‖ ^ 2 ≤
      (256 * ((G : ℝ) * N ^ 3 / ((D : ℝ) * (R : ℝ) ^ 2)) * (2 * N / ((D : ℝ) * (G : ℝ)) + 1)) * S3_R := by
    have hcs1 : ‖type2S2OscBlock D_set N_set R_set β a c M N G H_G L_G‖ ^ 2 ≤
        (∑ w ∈ Ω₃, ‖w_out w‖ ^ 2) * ∑ w ∈ Ω₃, ‖Yt w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2‖ ^ 2 := by
      rw [hrew_Ω₃]
      have h1 : ‖∑ w ∈ Ω₃, w_out w * Yt w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2‖ ≤
          ∑ w ∈ Ω₃, ‖w_out w‖ * ‖Yt w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    have hsmooth : (∑ w ∈ Ω₃, ‖Yt w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2.1 w.2.2.2.2.2‖ ^ 2) ≤ S3_R := by
      dsimp only [Ω₃, S3_R]; simp_rw [Finset.sum_sigma]
      refine Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun g _ =>
        Finset.sum_le_sum fun r₁ _ => Finset.sum_le_sum fun r₁' _ => ?_
      have hsub1 : N_set.filter (fun n : ℕ => n.Coprime (d * r₁)) ⊆
          (Finset.Icc 1 N_cap).filter (fun n : ℕ => n.Coprime (d * r₁)) := fun n hn => by
        obtain ⟨hnN, hnc⟩ := Finset.mem_filter.mp hn; have hnI := hNset n hnN
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by
          have : (1 : ℝ) ≤ (n : ℝ) := hN.trans hnI.1; exact_mod_cast this,
          by have : (n : ℝ) ≤ (N_cap : ℝ) := (by linarith [hnI.2.1] : (n : ℝ) ≤ 3 * N).trans (Nat.le_ceil (3 * N));
             exact_mod_cast this⟩, hnc⟩
      have hsub2 : ∀ n₁ : ℕ,
          N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
            ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ))) ⊆
          (Finset.Icc 1 N_cap).filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
            ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ))) := fun n₁ n₁' hn => by
        obtain ⟨hnN, hnc⟩ := Finset.mem_filter.mp hn; have hnI := hNset n₁' hnN
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by
          have : (1 : ℝ) ≤ (n₁' : ℝ) := hN.trans hnI.1; exact_mod_cast this,
          by have : (n₁' : ℝ) ≤ (N_cap : ℝ) := (by linarith [hnI.2.1] : (n₁' : ℝ) ≤ 3 * N).trans (Nat.le_ceil (3 * N));
             exact_mod_cast this⟩, hnc⟩
      calc ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
              ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ))), ‖Yt d g r₁ r₁' n₁ n₁'‖ ^ 2
          = ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
              ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ))),
                dispPhi ((n₁ : ℝ) / N) * dispPhi ((n₁' : ℝ) / N) * ‖Yt d g r₁ r₁' n₁ n₁'‖ ^ 2 := by
            refine Finset.sum_congr rfl fun n₁ hn₁ => Finset.sum_congr rfl fun n₁' hn₁' => ?_
            have h1 := hNset n₁ (Finset.mem_filter.mp hn₁).1
            have h2 := hNset n₁' (Finset.mem_filter.mp hn₁').1
            rw [dispPhi_eq_one ⟨(one_le_div hNpos).mpr h1.1, (div_le_iff₀ hNpos).mpr h1.2.1⟩,
                dispPhi_eq_one ⟨(one_le_div hNpos).mpr h2.1, (div_le_iff₀ hNpos).mpr h2.2.1⟩, one_mul, one_mul]
        _ ≤ ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
              ∑ n₁' ∈ (Finset.Icc 1 N_cap).filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ))),
                dispPhi ((n₁ : ℝ) / N) * dispPhi ((n₁' : ℝ) / N) * ‖Yt d g r₁ r₁' n₁ n₁'‖ ^ 2 :=
            Finset.sum_le_sum fun n₁ _ => Finset.sum_le_sum_of_subset_of_nonneg (hsub2 n₁) fun _ _ _ =>
              mul_nonneg (mul_nonneg (dispPhi_nonneg _) (dispPhi_nonneg _)) (sq_nonneg _)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (dispPhi_nonneg _) (dispPhi_nonneg _)) (sq_nonneg _)
    exact hcs1.trans (mul_le_mul hΩ₃_L2 hsmooth (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  -- Step 3: Bound `S3_R` via `norm_s3Term2D_le` and split into `(V ≠ 0) + (V = 0)`!
  have hS3_le : S3_R ≤
      C0 ^ 8 * N ^ 2 * (type2S3AbsSum D_set R_set a G H_G L_G (· ≠ 0) +
        type2S3AbsSum D_set R_set a G H_G L_G (· = 0)) +
      524288 * C0 ^ 6 * (C0 + 1) * C_tr * (D : ℝ) ^ 2 * (R : ℝ) ^ 5 / (G : ℝ) ^ 3 * (H_G : ℝ) ^ 4 * (L_G : ℝ) ^ 2 *
        (N / ((D : ℝ) * (G : ℝ)) + (L_G : ℝ) * N / ((D : ℝ) * (G : ℝ)) + 1) * T_trunc⁻¹ ^ (K_dec - 1) := by
    have hper_dgr : ∀ d ∈ D_set, ∀ g ∈ Finset.Ico G (2 * G),
        ∀ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => g ∣ r₁),
        ∀ r₁' ∈ (R_set d).filter (fun r₁' : ℕ => g ∣ r₁'),
        (∑ n₁ ∈ (Finset.Icc 1 N_cap).filter (fun n : ℕ => n.Coprime (d * r₁)),
          ∑ n₁' ∈ (Finset.Icc 1 N_cap).filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
              ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ))),
            dispPhi ((n₁ : ℝ) / N) * dispPhi ((n₁' : ℝ) / N) * ‖Yt d g r₁ r₁' n₁ n₁'‖ ^ 2) ≤
        let s₁ := r₁ / g; let s₁' := r₁' / g
        C0 ^ 8 * N ^ 2 *
          (∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => Nat.gcd r₁ r₂ = g ∧ Nat.gcd r₁' r₂ = g),
            ∑ r₂' ∈ (R_set d).filter (fun r₂' : ℕ => Nat.gcd r₁ r₂' = g ∧ Nat.gcd r₁' r₂' = g),
              let s₂ := r₂ / g; let s₂' := r₂' / g
              (1 / (((d * g : ℕ) : ℝ) ^ 2 * (s₁ : ℝ) * (s₁' : ℝ) * (s₂ : ℝ) * (s₂' : ℝ))) *
                ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                  ∑ h' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                    ∑ h₂ ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                      ∑ h₂' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                        s3Term5K a L_G d g r₁ r₁' r₂ r₂' h h' h₂ h₂') +
        65536 * C0 ^ 6 * (C0 + 1) * C_tr * (D : ℝ) * (R : ℝ) ^ 3 / (G : ℝ) ^ 2 * (H_G : ℝ) ^ 4 * (L_G : ℝ) ^ 2 *
          (N / ((D : ℝ) * (G : ℝ)) + (L_G : ℝ) * N / ((D : ℝ) * (G : ℝ)) + 1) * T_trunc⁻¹ ^ (K_dec - 1) := by
      intro d hd g hg r₁ hr₁ r₁' hr₁'
      dsimp only
      have hdI := Finset.mem_Icc.mp (hDsub hd)
      have hgI := Finset.mem_Ico.mp hg
      obtain ⟨hr1m, hgr1⟩ := Finset.mem_filter.mp hr₁
      obtain ⟨hr1'm, hgr1'⟩ := Finset.mem_filter.mp hr₁'
      obtain ⟨hr1F, hsq1, hdr1⟩ := Finset.mem_filter.mp (hRsub d hd hr1m)
      obtain ⟨hr1'F, hsq1', hdr1'⟩ := Finset.mem_filter.mp (hRsub d hd hr1'm)
      have hr1I := Finset.mem_Icc.mp hr1F
      have hr1'I := Finset.mem_Icc.mp hr1'F
      set s₁ := r₁ / g; set s₁' := r₁' / g
      have hgs1 : g * s₁ = r₁ := Nat.mul_div_cancel' hgr1
      have hgs1' : g * s₁' = r₁' := Nat.mul_div_cancel' hgr1'
      have hd1 : 1 ≤ d := by omega
      have hg1 : 1 ≤ g := by omega
      have hdg1 : 1 ≤ d * g := Nat.mul_pos hd1 hg1
      have hs1_pos : 1 ≤ s₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hgr1) hg1
      have hs1'_pos : 1 ≤ s₁' := Nat.div_pos (Nat.le_of_dvd (by omega) hgr1') hg1
      have hdg_s1 : (d * g).Coprime s₁ :=
        (hdr1.coprime_dvd_right ⟨g, by rw [mul_comm, hgs1]⟩).mul_left (coprime_of_mul_squarefree (hgs1.symm ▸ hsq1))
      have hdg_s1' : (d * g).Coprime s₁' :=
        (hdr1'.coprime_dvd_right ⟨g, by rw [mul_comm, hgs1']⟩).mul_left (coprime_of_mul_squarefree (hgs1'.symm ▸ hsq1'))
      have ha1_dg : (a d r₁).natAbs.Coprime (d * g) :=
        (hac d hd r₁ hr1m).1.coprime_dvd_right (Nat.mul_dvd_mul_left d hgr1)
      have ha1'_dg : (a d r₁').natAbs.Coprime (d * g) :=
        (hac d hd r₁' hr1'm).1.coprime_dvd_right (Nat.mul_dvd_mul_left d hgr1')
      have : NeZero (d * g) := ⟨by omega⟩
      have : NeZero s₁ := ⟨by omega⟩
      have : NeZero s₁' := ⟨by omega⟩
      have hu_a1 : IsUnit (a d r₁ : ZMod (d * g)) := isUnit_intCast_zmod_of_coprime ha1_dg.symm
      have hu_a1' : IsUnit (a d r₁' : ZMod (d * g)) := isUnit_intCast_zmod_of_coprime ha1'_dg.symm
      set r_ratio : (ZMod (d * g))ˣ := hu_a1'.unit * hu_a1.unit⁻¹
      have hr_ratio_val : (r_ratio : ZMod (d * g)) = (a d r₁' : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹ := by
        have ha1_inv : (↑hu_a1.unit⁻¹ : ZMod (d * g)) = (a d r₁ : ZMod (d * g))⁻¹ := by
          have hmul : (a d r₁ : ZMod (d * g)) * (↑hu_a1.unit⁻¹ : ZMod (d * g)) = 1 := by simp
          have hmul2 := congrArg ((a d r₁ : ZMod (d * g))⁻¹ * ·) hmul
          rwa [← mul_assoc, ZMod.inv_mul_of_unit _ hu_a1, one_mul, mul_one] at hmul2
        dsimp only [r_ratio]; simp only [Units.val_mul, IsUnit.unit_spec, ha1_inv]
      have hdr1_eq : d * r₁ = d * g * s₁ := by rw [← hgs1]; ring
      have hdr1'_eq : d * r₁' = d * g * s₁' := by rw [← hgs1']; ring
      have hdg_ge : (D : ℝ) * (G : ℝ) ≤ ((d * g : ℕ) : ℝ) := by
        rw [Nat.cast_mul]; exact mul_le_mul (by exact_mod_cast hdI.1) (by exact_mod_cast hgI.1) (by positivity) (by positivity)
      have hdg_le : ((d * g : ℕ) : ℝ) ≤ 4 * (D : ℝ) * (G : ℝ) := by
        have : d * g ≤ (2 * D) * (2 * G) := Nat.mul_le_mul hdI.2 (by omega)
        have hcast : ((d * g : ℕ) : ℝ) ≤ (((2 * D) * (2 * G) : ℕ) : ℝ) := by exact_mod_cast this
        have hR' : 4 * (D : ℝ) * (G : ℝ) = (((2 * D) * (2 * G) : ℕ) : ℝ) := by push_cast; ring
        linarith only [hcast, hR']
      have hs1_le : (s₁ : ℝ) ≤ 2 * (R : ℝ) / (G : ℝ) :=
        (Nat.cast_div_le (m := r₁) (n := g) (α := ℝ)).trans
          (div_le_div₀ (by positivity) (by exact_mod_cast hr1I.2) hGpos (by exact_mod_cast hgI.1))
      have hs1'_le : (s₁' : ℝ) ≤ 2 * (R : ℝ) / (G : ℝ) :=
        (Nat.cast_div_le (m := r₁') (n := g) (α := ℝ)).trans
          (div_le_div₀ (by positivity) (by exact_mod_cast hr1'I.2) hGpos (by exact_mod_cast hgI.1))
      have hLG1 : (((d * g) * s₁ : ℕ) : ℝ) / N * T_trunc ≤ (L_G : ℝ) := by
        have hle : ((d * g * s₁ : ℕ) : ℝ) ≤ 4 * (D : ℝ) * (R : ℝ) := by
          rw [← hdr1_eq]; have : d * r₁ ≤ (2 * D) * (2 * R) := Nat.mul_le_mul hdI.2 hr1I.2
          have hcast : ((d * r₁ : ℕ) : ℝ) ≤ (((2 * D) * (2 * R) : ℕ) : ℝ) := by exact_mod_cast this
          have hR' : 4 * (D : ℝ) * (R : ℝ) = (((2 * D) * (2 * R) : ℕ) : ℝ) := by push_cast; ring
          linarith only [hcast, hR']
        exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle hNpos.le) (by positivity)).trans hLG_ge
      have hLG2 : (((d * g) * s₁' : ℕ) : ℝ) / N * T_trunc ≤ (L_G : ℝ) := by
        have hle : ((d * g * s₁' : ℕ) : ℝ) ≤ 4 * (D : ℝ) * (R : ℝ) := by
          rw [← hdr1'_eq]; have : d * r₁' ≤ (2 * D) * (2 * R) := Nat.mul_le_mul hdI.2 hr1'I.2
          have hcast : ((d * r₁' : ℕ) : ℝ) ≤ (((2 * D) * (2 * R) : ℕ) : ℝ) := by exact_mod_cast this
          have hR' : 4 * (D : ℝ) * (R : ℝ) = (((2 * D) * (2 * R) : ℕ) : ℝ) := by push_cast; ring
          linarith only [hcast, hR']
        exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle hNpos.le) (by positivity)).trans hLG_ge
      set LHS_R : ℝ := ∑ n₁ ∈ (Finset.Icc 1 N_cap).filter (fun n : ℕ => n.Coprime (d * r₁)),
        ∑ n₁' ∈ (Finset.Icc 1 N_cap).filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
            ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ))),
          dispPhi ((n₁ : ℝ) / N) * dispPhi ((n₁' : ℝ) / N) * ‖Yt d g r₁ r₁' n₁ n₁'‖ ^ 2
      have hLHS_nn : 0 ≤ LHS_R := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        mul_nonneg (mul_nonneg (dispPhi_nonneg _) (dispPhi_nonneg _)) (sq_nonneg _)
      have hLHS_norm : LHS_R = ‖((LHS_R : ℝ) : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hLHS_nn]
      set R₂_filt := (R_set d).filter (fun r₂ : ℕ => Nat.gcd r₁ r₂ = g ∧ Nat.gcd r₁' r₂ = g)
      have hR₂_card : (R₂_filt.card : ℝ) ≤ 2 * (R : ℝ) / (G : ℝ) := by
        have hsub : R₂_filt ⊆ (R_set d).filter (fun r : ℕ => g ∣ r) := fun r₂ hr₂ =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr₂).1, (Finset.mem_filter.mp hr₂).2.1 ▸ Nat.gcd_dvd_right _ _⟩
        exact (by exact_mod_cast Finset.card_le_card hsub : _ ≤ (((R_set d).filter (fun r : ℕ => g ∣ r)).card : ℝ)).trans
          (hrg_card d hd g hg)
      have hfilt_n1 : (Finset.Icc 1 N_cap).filter (fun n : ℕ => n.Coprime (d * r₁)) =
          (Finset.Icc 1 N_cap).filter (fun n : ℕ => n.Coprime (d * g * s₁)) := by rw [hdr1_eq]
      have hfilt_n1' : ∀ n₁ : ℕ,
          (Finset.Icc 1 N_cap).filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
            ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ))) =
          (Finset.Icc 1 N_cap).filter (fun n₁' : ℕ => n₁'.Coprime (d * g * s₁') ∧
            (n₁' : ZMod (d * g)) = (r_ratio : ZMod (d * g)) * (n₁ : ZMod (d * g))) := fun n₁ => by
        ext n₁'; simp only [Finset.mem_filter, hdr1'_eq]
        refine and_congr_right fun _ => and_congr_right fun _ => ?_
        rw [hr_ratio_val, ← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        constructor
        · intro h0
          have heq : (a d r₁ : ZMod (d * g)) * (n₁' : ZMod (d * g)) = (a d r₁' : ZMod (d * g)) * (n₁ : ZMod (d * g)) :=
            (sub_eq_zero.mp h0).symm
          have hmul := congrArg ((a d r₁ : ZMod (d * g))⁻¹ * ·) heq
          rw [← mul_assoc, ZMod.inv_mul_of_unit _ hu_a1, one_mul] at hmul; rw [hmul]; ring
        · intro hrat; rw [hrat]
          calc (a d r₁' : ZMod (d * g)) * (n₁ : ZMod (d * g)) -
                (a d r₁ : ZMod (d * g)) * ((a d r₁' : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹ * (n₁ : ZMod (d * g)))
              = (a d r₁' : ZMod (d * g)) * (n₁ : ZMod (d * g)) *
                (1 - (a d r₁ : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹) := by ring
            _ = (a d r₁' : ZMod (d * g)) * (n₁ : ZMod (d * g)) * (1 - 1) := by rw [ZMod.mul_inv_of_unit _ hu_a1]
            _ = 0 := by ring
      have hLHS_exp : ((LHS_R : ℝ) : ℂ) =
          ∑ r₂ ∈ R₂_filt, ∑ r₂' ∈ R₂_filt,
            (((1 / (((r₂ / g : ℕ) : ℝ) * ((r₂' / g : ℕ) : ℝ)) : ℝ) : ℂ)) *
              ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                ∑ h' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                  ∑ h₂ ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                    ∑ h₂' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                      s3Term2D a M N L_G N_cap d g r₁ r₁' r₂ r₂' h h' h₂ h₂' r_ratio := by
        dsimp only [LHS_R]; rw [hfilt_n1]; simp_rw [hfilt_n1']; push_cast
        set Npair := ((Finset.Icc 1 N_cap).filter (fun n : ℕ => n.Coprime (d * g * s₁))).sigma fun n₁ =>
          (Finset.Icc 1 N_cap).filter (fun n₁' : ℕ => n₁'.Coprime (d * g * s₁') ∧
            (n₁' : ZMod (d * g)) = (r_ratio : ZMod (d * g)) * (n₁ : ZMod (d * g)))
        have hsum_Npair : ∀ F : ℕ → ℕ → ℂ,
            (∑ n₁ ∈ (Finset.Icc 1 N_cap).filter (fun n : ℕ => n.Coprime (d * g * s₁)),
              ∑ n₁' ∈ (Finset.Icc 1 N_cap).filter (fun n₁' : ℕ => n₁'.Coprime (d * g * s₁') ∧
                (n₁' : ZMod (d * g)) = (r_ratio : ZMod (d * g)) * (n₁ : ZMod (d * g))), F n₁ n₁') =
            ∑ p ∈ Npair, F p.1 p.2 := fun F => by dsimp only [Npair]; exact (Finset.sum_sigma _ _ (fun p : (Σ _ : ℕ, ℕ) => F p.1 p.2)).symm
        -- Expand each `(n₁, n₁')` term, then swap `Npair` inside `(r₂, r₂', h, h', h₂, h₂', ℓ, ℓ₂)`!
        rw [hsum_Npair]
        have hpt_p : ∀ p ∈ Npair,
            ((dispPhi ((p.1 : ℝ) / N) : ℝ) : ℂ) * ((dispPhi ((p.2 : ℝ) / N) : ℝ) : ℂ) *
              (((‖Yt d g r₁ r₁' p.1 p.2‖ : ℝ) : ℂ) ^ 2) =
            ∑ r₂ ∈ R₂_filt, ∑ r₂' ∈ R₂_filt,
              (((1 / (((r₂ / g : ℕ) : ℝ) * ((r₂' / g : ℕ) : ℝ)) : ℝ) : ℂ)) *
                ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                  ∑ h' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                    ∑ h₂ ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                      ∑ h₂' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                        let s₂ := r₂ / g; let s₂' := r₂' / g
                        if hcop : 1 ≤ d * g ∧ 1 ≤ s₁ ∧ 1 ≤ s₁' ∧ 1 ≤ s₂ ∧ 1 ≤ s₂' ∧
                            (d * g).Coprime s₁ ∧ (d * g).Coprime s₁' ∧
                            (d * g).Coprime s₂ ∧ (d * g).Coprime s₂' ∧
                            s₁.Coprime s₂ ∧ s₁'.Coprime s₂ ∧ s₁.Coprime s₂' ∧ s₁'.Coprime s₂' ∧
                            (a d r₁).natAbs.Coprime (d * g) ∧ (a d r₁').natAbs.Coprime (d * g) then
                          let : NeZero s₂ := ⟨by omega⟩
                          let : NeZero s₂' := ⟨by omega⟩
                          let y_dg : ZMod (d * g) :=
                            (a d r₁ : ZMod (d * g)) *
                              ((↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
                                ((h : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
                                 (h' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) -
                               (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) *
                                ((h₂ : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
                                 (h₂' : ZMod (d * g)) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))))
                          let B_s2 : ZMod s₂ :=
                            ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂) -
                             (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)) *
                            (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)
                          let B_s2' : ZMod s₂' :=
                            ((h₂ : ZMod s₂') * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂') -
                             (h₂' : ZMod s₂') * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')) *
                            (a d r₂' : ZMod s₂') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')
                          let B_s1 : ZMod s₁ :=
                            (a d r₁ : ZMod s₁) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.1)⁻¹ : ZMod s₁) *
                              ((h : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁) -
                               (h₂ : ZMod s₁) * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁))
                          let B_s1' : ZMod s₁' :=
                            (a d r₁' : ZMod s₁') * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.1)⁻¹ : ZMod s₁') *
                              ((h₂' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁') -
                               (h' : ZMod s₁') * (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod s₁'))
                          ∑ ℓ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
                            ∑ ℓ₂ ∈ (Finset.Icc (-(L_G : ℤ)) (L_G : ℤ)).filter (· ≠ 0),
                              let x_dg : ZMod (d * g) :=
                                ((ℓ : ZMod (d * g)) * (a d r₂ : ZMod (d * g)) *
                                    (↑(ZMod.unitOfCoprime s₂ hcop.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g)) -
                                 (ℓ₂ : ZMod (d * g)) * (a d r₂' : ZMod (d * g)) *
                                    (↑(ZMod.unitOfCoprime s₂' hcop.2.2.2.2.2.2.2.2.1.symm)⁻¹ : ZMod (d * g))) *
                                (a d r₁ : ZMod (d * g))⁻¹
                              (𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * s₁ * s₂ : ℕ) : ℝ)) *
                                starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((h' : ℝ) * M / ((d * g * s₁' * s₂ : ℕ) : ℝ))) *
                                starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((h₂ : ℝ) * M / ((d * g * s₁ * s₂' : ℕ) : ℝ))) *
                                𝓕 (dispPhiS : ℝ → ℂ) ((h₂' : ℝ) * M / ((d * g * s₁' * s₂' : ℕ) : ℝ)) *
                                𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / ((d * g * s₂ : ℕ) : ℝ)) *
                                starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((ℓ₂ : ℝ) * N / ((d * g * s₂' : ℕ) : ℝ))) *
                                kloostermanSum s₂ ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂)) B_s2 *
                                starRingEnd ℂ (kloostermanSum s₂' ((ℓ₂ : ZMod s₂') *
                                  (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.2.2.2.2.2.2.1)⁻¹ : ZMod s₂')) B_s2')) *
                              (((dispPhi ((p.1 : ℝ) / N) : ℝ) : ℂ) * ((dispPhi ((p.2 : ℝ) / N) : ℝ) : ℂ) *
                                ZMod.stdAddChar (x_dg * (p.1 : ZMod (d * g)) + y_dg * (p.1 : ZMod (d * g))⁻¹) *
                                ZMod.stdAddChar (B_s1 * (p.1 : ZMod s₁)⁻¹) *
                                ZMod.stdAddChar (B_s1' * (p.2 : ZMod s₁')⁻¹))
                        else 0 := by
          intro p hp
          obtain ⟨hn1, hn1'⟩ := Finset.mem_sigma.mp hp
          have hn1c : p.1.Coprime (d * g * s₁) := (Finset.mem_filter.mp hn1).2
          have hn1'c : p.2.Coprime (d * g * s₁') := (Finset.mem_filter.mp hn1').2.1
          have hrat' : (p.2 : ZMod (d * g)) = (a d r₁' : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹ * (p.1 : ZMod (d * g)) := by
            rw [← hr_ratio_val]; exact (Finset.mem_filter.mp hn1').2.2
          have hsq : (((‖Yt d g r₁ r₁' p.1 p.2‖ : ℝ) : ℂ) ^ 2) = Yt d g r₁ r₁' p.1 p.2 * starRingEnd ℂ (Yt d g r₁ r₁' p.1 p.2) := by
            have h1 := Complex.mul_conj (Yt d g r₁ r₁' p.1 p.2)
            rw [Complex.normSq_eq_norm_sq, Complex.ofReal_pow] at h1; exact h1.symm
          rw [hsq]; dsimp only [Yt]; rw [map_sum, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r₂' hr₂' => ?_
          obtain ⟨hr2m, hgcd12, hgcd1'2⟩ := Finset.mem_filter.mp hr₂
          obtain ⟨hr2'm, hgcd12', hgcd1'2'⟩ := Finset.mem_filter.mp hr₂'
          obtain ⟨hr2F, hsq2, hdr2⟩ := Finset.mem_filter.mp (hRsub d hd hr2m)
          obtain ⟨hr2'F, hsq2', hdr2'⟩ := Finset.mem_filter.mp (hRsub d hd hr2'm)
          have hgr2 : g ∣ r₂ := hgcd12 ▸ Nat.gcd_dvd_right _ _
          have hgr2' : g ∣ r₂' := hgcd12' ▸ Nat.gcd_dvd_right _ _
          set s₂ := r₂ / g; set s₂' := r₂' / g
          have hgs2 : g * s₂ = r₂ := Nat.mul_div_cancel' hgr2
          have hgs2' : g * s₂' = r₂' := Nat.mul_div_cancel' hgr2'
          have hs2_pos : 1 ≤ s₂ := Nat.div_pos (Nat.le_of_dvd (by have := (Finset.mem_Icc.mp hr2F).1; omega) hgr2) hg1
          have hs2'_pos : 1 ≤ s₂' := Nat.div_pos (Nat.le_of_dvd (by have := (Finset.mem_Icc.mp hr2'F).1; omega) hgr2') hg1
          have hdg_s2 : (d * g).Coprime s₂ :=
            (hdr2.coprime_dvd_right ⟨g, by rw [mul_comm, hgs2]⟩).mul_left (coprime_of_mul_squarefree (hgs2.symm ▸ hsq2))
          have hdg_s2' : (d * g).Coprime s₂' :=
            (hdr2'.coprime_dvd_right ⟨g, by rw [mul_comm, hgs2']⟩).mul_left (coprime_of_mul_squarefree (hgs2'.symm ▸ hsq2'))
          have hs1_s2 : s₁.Coprime s₂ := by
            have h1 := Nat.gcd_mul_left g s₁ s₂; rw [hgs1, hgs2, hgcd12] at h1
            exact Nat.eq_of_mul_eq_mul_left hg1 (by omega)
          have hs1'_s2 : s₁'.Coprime s₂ := by
            have h1 := Nat.gcd_mul_left g s₁' s₂; rw [hgs1', hgs2, hgcd1'2] at h1
            exact Nat.eq_of_mul_eq_mul_left hg1 (by omega)
          have hs1_s2' : s₁.Coprime s₂' := by
            have h1 := Nat.gcd_mul_left g s₁ s₂'; rw [hgs1, hgs2', hgcd12'] at h1
            exact Nat.eq_of_mul_eq_mul_left hg1 (by omega)
          have hs1'_s2' : s₁'.Coprime s₂' := by
            have h1 := Nat.gcd_mul_left g s₁' s₂'; rw [hgs1', hgs2', hgcd1'2'] at h1
            exact Nat.eq_of_mul_eq_mul_left hg1 (by omega)
          have hcop_all : 1 ≤ d * g ∧ 1 ≤ s₁ ∧ 1 ≤ s₁' ∧ 1 ≤ s₂ ∧ 1 ≤ s₂' ∧
              (d * g).Coprime s₁ ∧ (d * g).Coprime s₁' ∧ (d * g).Coprime s₂ ∧ (d * g).Coprime s₂' ∧
              s₁.Coprime s₂ ∧ s₁'.Coprime s₂ ∧ s₁.Coprime s₂' ∧ s₁'.Coprime s₂' ∧
              (a d r₁).natAbs.Coprime (d * g) ∧ (a d r₁').natAbs.Coprime (d * g) :=
            ⟨hdg1, hs1_pos, hs1'_pos, hs2_pos, hs2'_pos, hdg_s1, hdg_s1', hdg_s2, hdg_s2',
              hs1_s2, hs1'_s2, hs1_s2', hs1'_s2', ha1_dg, ha1'_dg⟩
          have hc1 : 1 ≤ d * g ∧ 1 ≤ s₂ ∧ (d * g).Coprime s₂ ∧ s₁.Coprime s₂ ∧ s₁'.Coprime s₂ ∧
              (a d r₁).natAbs.Coprime (d * g) := ⟨hdg1, hs2_pos, hdg_s2, hs1_s2, hs1'_s2, ha1_dg⟩
          have hc2 : 1 ≤ d * g ∧ 1 ≤ s₂' ∧ (d * g).Coprime s₂' ∧ s₁.Coprime s₂' ∧ s₁'.Coprime s₂' ∧
              (a d r₁).natAbs.Coprime (d * g) := ⟨hdg1, hs2'_pos, hdg_s2', hs1_s2', hs1'_s2', ha1_dg⟩
          have : NeZero s₂ := ⟨by omega⟩; have : NeZero s₂' := ⟨by omega⟩
          have hinv_fac : (((1 / (s₂ : ℝ) : ℝ) : ℂ)) * (((1 / (s₂' : ℝ) : ℝ) : ℂ)) =
              (((1 / ((s₂ : ℝ) * (s₂' : ℝ)) : ℝ) : ℂ)) := by rw [← Complex.ofReal_mul]; congr 1; ring
          simp only [map_mul, map_sum, Complex.conj_ofReal]
          have hpull1 : ∀ (u v w S₁ S₂ : ℂ), u * ((v * S₁) * (w * S₂)) = (v * w) * (u * (S₁ * S₂)) :=
            fun _ _ _ _ _ => by ring
          rw [hpull1, hinv_fac]
          refine congrArg ((((1 / ((s₂ : ℝ) * (s₂' : ℝ)) : ℝ) : ℂ)) * ·) ?_
          rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun h _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun h' _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun h₂ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun h₂' _ => ?_
          rw [dite_eq_left hc1, dite_eq_left hc2, dite_eq_left hcop_all, map_sum]
          have hpull2 : ∀ (u v w S₁ S₂ : ℂ), u * ((v * S₁) * (w * S₂)) = (u * v * w) * (S₁ * S₂) :=
            fun _ _ _ _ _ => by ring
          rw [hpull2]
          rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ₂ _ => ?_
          have hph := phase_s3_combine hcop_all hn1c hn1'c hrat' (a₂ := a d r₂) (a₂' := a d r₂')
            (h := h) (h' := h') (h₂ := h₂) (h₂' := h₂') (ℓ := ℓ) (ℓ₂ := ℓ₂)
          dsimp only at hph
          simp only [RingHomCompTriple.comp_apply, RingHom.id_apply]
          calc _ = ((dispPhi ((p.1 : ℝ) / N) : ℝ) : ℂ) * ((dispPhi ((p.2 : ℝ) / N) : ℝ) : ℂ) *
                (𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * s₁ * s₂ : ℕ) : ℝ)) *
                  starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((h' : ℝ) * M / ((d * g * s₁' * s₂ : ℕ) : ℝ))) *
                  starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((h₂ : ℝ) * M / ((d * g * s₁ * s₂' : ℕ) : ℝ))) *
                  𝓕 (dispPhiS : ℝ → ℂ) ((h₂' : ℝ) * M / ((d * g * s₁' * s₂' : ℕ) : ℝ)) *
                  𝓕 (dispPhiS : ℝ → ℂ) ((ℓ : ℝ) * N / ((d * g * s₂ : ℕ) : ℝ)) *
                  starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((ℓ₂ : ℝ) * N / ((d * g * s₂' : ℕ) : ℝ))) *
                  kloostermanSum s₂ ((ℓ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂))
                    (((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hs1_s2)⁻¹ : ZMod s₂) -
                      (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hs1'_s2)⁻¹ : ZMod s₂)) *
                      (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂)) *
                  starRingEnd ℂ (kloostermanSum s₂' ((ℓ₂ : ZMod s₂') * (↑(ZMod.unitOfCoprime (d * g) hdg_s2')⁻¹ : ZMod s₂'))
                    (((h₂ : ZMod s₂') * (↑(ZMod.unitOfCoprime s₁ hs1_s2')⁻¹ : ZMod s₂') -
                      (h₂' : ZMod s₂') * (↑(ZMod.unitOfCoprime s₁' hs1'_s2')⁻¹ : ZMod s₂')) *
                      (a d r₂' : ZMod s₂') * (↑(ZMod.unitOfCoprime (d * g) hdg_s2')⁻¹ : ZMod s₂')))) *
                ((type2PhaseDG d g s₁ s₂ p.1 (a d r₁) h * starRingEnd ℂ (type2PhaseDG d g s₁' s₂ p.2 (a d r₁') h')) *
                  (type2PhaseS1 d g s₁ s₂ p.1 (a d r₁) h * starRingEnd ℂ (type2PhaseS1 d g s₁' s₂ p.2 (a d r₁') h')) *
                  ZMod.stdAddChar ((((a d r₂ : ZMod (d * g)) * (p.1 : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹) *
                    (ℓ : ZMod (d * g))) * (↑(ZMod.unitOfCoprime s₂ hdg_s2.symm)⁻¹ : ZMod (d * g))) *
                  (starRingEnd ℂ (type2PhaseDG d g s₁ s₂' p.1 (a d r₁) h₂ * starRingEnd ℂ (type2PhaseDG d g s₁' s₂' p.2 (a d r₁') h₂')) *
                    starRingEnd ℂ (type2PhaseS1 d g s₁ s₂' p.1 (a d r₁) h₂ * starRingEnd ℂ (type2PhaseS1 d g s₁' s₂' p.2 (a d r₁') h₂')) *
                    starRingEnd ℂ (ZMod.stdAddChar ((((a d r₂' : ZMod (d * g)) * (p.1 : ZMod (d * g)) * (a d r₁ : ZMod (d * g))⁻¹) *
                      (ℓ₂ : ZMod (d * g))) * (↑(ZMod.unitOfCoprime s₂' hdg_s2'.symm)⁻¹ : ZMod (d * g)))))) := by
                simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
            _ = _ := by rw [hph]; ring
        rw [Finset.sum_congr rfl hpt_p]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r₂ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r₂' _ => ?_
        rw [← Finset.mul_sum]; refine congrArg₂ (· * ·) (by push_cast; rfl) ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h' _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₂ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun h₂' _ => ?_
        unfold s3Term2D; dsimp only
        split_ifs with hcop
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ℓ₂ _ => ?_
          rw [← Finset.mul_sum, hsum_Npair]
        · exact Finset.sum_const_zero
      -- Apply `norm_s3Term2D_le` to every `(r₂, r₂', h, h', h₂, h₂')`!
      rw [hLHS_norm, hLHS_exp]
      have hterm_r2 : ∀ r₂ ∈ R₂_filt, ∀ r₂' ∈ R₂_filt,
          ‖(((1 / (((r₂ / g : ℕ) : ℝ) * ((r₂' / g : ℕ) : ℝ)) : ℝ) : ℂ)) *
            ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
              ∑ h' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                ∑ h₂ ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                  ∑ h₂' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                    s3Term2D a M N L_G N_cap d g r₁ r₁' r₂ r₂' h h' h₂ h₂' r_ratio‖ ≤
          C0 ^ 8 * N ^ 2 * (1 / (((d * g : ℕ) : ℝ) ^ 2 * (s₁ : ℝ) * (s₁' : ℝ) * ((r₂ / g : ℕ) : ℝ) * ((r₂' / g : ℕ) : ℝ))) *
            (∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
              ∑ h' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                ∑ h₂ ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                  ∑ h₂' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                    s3Term5K a L_G d g r₁ r₁' r₂ r₂' h h' h₂ h₂') +
          16384 * C0 ^ 6 * (C0 + 1) * C_tr * (D : ℝ) * (R : ℝ) * (H_G : ℝ) ^ 4 * (L_G : ℝ) ^ 2 *
            (N / ((D : ℝ) * (G : ℝ)) + (L_G : ℝ) * N / ((D : ℝ) * (G : ℝ)) + 1) * T_trunc⁻¹ ^ (K_dec - 1) := by
        intro r₂ _ r₂' _
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ 1 / (((r₂ / g : ℕ) : ℝ) * ((r₂' / g : ℕ) : ℝ)))]
        refine (mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun h' _ => (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun h₂ _ => norm_sum_le _ _)))) (by positivity)).trans ?_
        simp_rw [Finset.mul_sum]
        calc _ ≤ ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                ∑ h' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                  ∑ h₂ ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                    ∑ h₂' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                      (C0 ^ 8 * N ^ 2 * (1 / (((d * g : ℕ) : ℝ) ^ 2 * (s₁ : ℝ) * (s₁' : ℝ) * ((r₂ / g : ℕ) : ℝ) * ((r₂' / g : ℕ) : ℝ))) *
                        s3Term5K a L_G d g r₁ r₁' r₂ r₂' h h' h₂ h₂' +
                        1024 * C0 ^ 6 * (C0 + 1) * C_tr * (D : ℝ) * (R : ℝ) * (L_G : ℝ) ^ 2 *
                          (N / ((D : ℝ) * (G : ℝ)) + (L_G : ℝ) * N / ((D : ℝ) * (G : ℝ)) + 1) * T_trunc⁻¹ ^ (K_dec - 1)) :=
              Finset.sum_le_sum fun h _ => Finset.sum_le_sum fun h' _ =>
                Finset.sum_le_sum fun h₂ _ => Finset.sum_le_sum fun h₂' _ =>
                  norm_s3Term2D_le hKdec hC0 hC_tr hF_bd hdecK hD hR hG hLG hN hT le_rfl
                    hdg_ge hdg_le hs1_le hs1'_le hLG1 hLG2 a h h' h₂ h₂' r_ratio hr_ratio_val
          _ = C0 ^ 8 * N ^ 2 * (1 / (((d * g : ℕ) : ℝ) ^ 2 * (s₁ : ℝ) * (s₁' : ℝ) * ((r₂ / g : ℕ) : ℝ) * ((r₂' / g : ℕ) : ℝ))) *
                (∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                  ∑ h' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                    ∑ h₂ ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                      ∑ h₂' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                        s3Term5K a L_G d g r₁ r₁' r₂ r₂' h h' h₂ h₂') +
                (((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).card : ℝ) ^ 4 *
                  (1024 * C0 ^ 6 * (C0 + 1) * C_tr * (D : ℝ) * (R : ℝ) * (L_G : ℝ) ^ 2 *
                    (N / ((D : ℝ) * (G : ℝ)) + (L_G : ℝ) * N / ((D : ℝ) * (G : ℝ)) + 1) * T_trunc⁻¹ ^ (K_dec - 1)) := by
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ C0 ^ 8 * N ^ 2 * (1 / (((d * g : ℕ) : ℝ) ^ 2 * (s₁ : ℝ) * (s₁' : ℝ) * ((r₂ / g : ℕ) : ℝ) * ((r₂' / g : ℕ) : ℝ))) *
                (∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                  ∑ h' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                    ∑ h₂ ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                      ∑ h₂' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                        s3Term5K a L_G d g r₁ r₁' r₂ r₂' h h' h₂ h₂') +
                16384 * C0 ^ 6 * (C0 + 1) * C_tr * (D : ℝ) * (R : ℝ) * (H_G : ℝ) ^ 4 * (L_G : ℝ) ^ 2 *
                  (N / ((D : ℝ) * (G : ℝ)) + (L_G : ℝ) * N / ((D : ℝ) * (G : ℝ)) + 1) * T_trunc⁻¹ ^ (K_dec - 1) := by
              exact add_le_add le_rfl (by
                have h4 := pow_le_pow_left₀ (Nat.cast_nonneg _) hHcard 4
                calc (((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).card : ℝ) ^ 4 *
                      (1024 * C0 ^ 6 * (C0 + 1) * C_tr * (D : ℝ) * (R : ℝ) * (L_G : ℝ) ^ 2 *
                        (N / ((D : ℝ) * (G : ℝ)) + (L_G : ℝ) * N / ((D : ℝ) * (G : ℝ)) + 1) * T_trunc⁻¹ ^ (K_dec - 1))
                    ≤ (2 * (H_G : ℝ)) ^ 4 *
                      (1024 * C0 ^ 6 * (C0 + 1) * C_tr * (D : ℝ) * (R : ℝ) * (L_G : ℝ) ^ 2 *
                        (N / ((D : ℝ) * (G : ℝ)) + (L_G : ℝ) * N / ((D : ℝ) * (G : ℝ)) + 1) * T_trunc⁻¹ ^ (K_dec - 1)) :=
                      mul_le_mul_of_nonneg_right h4 (by positivity)
                  _ = _ := by ring)
          _ = _ := by simp_rw [Finset.mul_sum]
      refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun r₂ hr₂ => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun r₂' hr₂' => hterm_r2 r₂ hr₂ r₂' hr₂'))).trans ?_
      simp_rw [Finset.sum_add_distrib]
      refine add_le_add (le_of_eq ?_) ?_
      · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₂ _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₂' _ => by ring
      · simp only [Finset.sum_const, nsmul_eq_mul]
        set T_r2 : ℝ := 16384 * C0 ^ 6 * (C0 + 1) * C_tr * (D : ℝ) * (R : ℝ) * (H_G : ℝ) ^ 4 * (L_G : ℝ) ^ 2 *
          (N / ((D : ℝ) * (G : ℝ)) + (L_G : ℝ) * N / ((D : ℝ) * (G : ℝ)) + 1) * T_trunc⁻¹ ^ (K_dec - 1)
        have hRR : (R₂_filt.card : ℝ) * (R₂_filt.card : ℝ) ≤ (2 * (R : ℝ) / (G : ℝ)) ^ 2 := by
          have := mul_le_mul hR₂_card hR₂_card (Nat.cast_nonneg _) (by positivity); linarith only [this]
        calc (R₂_filt.card : ℝ) * ((R₂_filt.card : ℝ) * T_r2)
            = ((R₂_filt.card : ℝ) * (R₂_filt.card : ℝ)) * T_r2 := by ring
          _ ≤ (2 * (R : ℝ) / (G : ℝ)) ^ 2 * T_r2 := mul_le_mul_of_nonneg_right hRR (by positivity)
          _ = 65536 * C0 ^ 6 * (C0 + 1) * C_tr * (D : ℝ) * (R : ℝ) ^ 3 / (G : ℝ) ^ 2 * (H_G : ℝ) ^ 4 * (L_G : ℝ) ^ 2 *
                (N / ((D : ℝ) * (G : ℝ)) + (L_G : ℝ) * N / ((D : ℝ) * (G : ℝ)) + 1) * T_trunc⁻¹ ^ (K_dec - 1) := by
              dsimp only [T_r2]; ring
    have hsplit_V : (∑ d ∈ D_set, ∑ g ∈ Finset.Ico G (2 * G),
          ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => g ∣ r₁), ∑ r₁' ∈ (R_set d).filter (fun r₁' : ℕ => g ∣ r₁'),
            ∑ r₂ ∈ (R_set d).filter (fun r₂ : ℕ => Nat.gcd r₁ r₂ = g ∧ Nat.gcd r₁' r₂ = g),
              ∑ r₂' ∈ (R_set d).filter (fun r₂' : ℕ => Nat.gcd r₁ r₂' = g ∧ Nat.gcd r₁' r₂' = g),
                (1 / (((d * g : ℕ) : ℝ) ^ 2 * ((r₁ / g : ℕ) : ℝ) * ((r₁' / g : ℕ) : ℝ) * ((r₂ / g : ℕ) : ℝ) * ((r₂' / g : ℕ) : ℝ))) *
                  ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                    ∑ h' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                      ∑ h₂ ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                        ∑ h₂' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                          s3Term5K a L_G d g r₁ r₁' r₂ r₂' h h' h₂ h₂') =
        type2S3AbsSum D_set R_set a G H_G L_G (· ≠ 0) + type2S3AbsSum D_set R_set a G H_G L_G (· = 0) := by
      unfold type2S3AbsSum s3Term5K
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun g _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r₁' _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r₂ _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r₂' _ => ?_
      rw [← mul_add]; congr 1
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun h _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun h' _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun h₂ _ => ?_
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun h₂' _ => ?_
      dsimp only
      by_cases hV : (((r₂' / g : ℕ) : ℤ) * (h * ((r₁' / g : ℕ) : ℤ) - h' * ((r₁ / g : ℕ) : ℤ)) -
          ((r₂ / g : ℕ) : ℤ) * (h₂ * ((r₁' / g : ℕ) : ℤ) - h₂' * ((r₁ / g : ℕ) : ℤ))) = 0
      · simp only [ne_eq, hV, not_true_eq_false, ite_false, ite_true, zero_add]
      · simp only [ne_eq, hV, not_false_eq_true, ite_true, ite_false, add_zero]
    dsimp only [S3_R]
    calc _ ≤ ∑ d ∈ D_set, ∑ g ∈ Finset.Ico G (2 * G),
            ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => g ∣ r₁), ∑ r₁' ∈ (R_set d).filter (fun r₁' : ℕ => g ∣ r₁'), _ :=
          Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun g hg =>
            Finset.sum_le_sum fun r₁ hr₁ => Finset.sum_le_sum fun r₁' hr₁' => hper_dgr d hd g hg r₁ hr₁ r₁' hr₁'
      _ = C0 ^ 8 * N ^ 2 * (type2S3AbsSum D_set R_set a G H_G L_G (· ≠ 0) +
            type2S3AbsSum D_set R_set a G H_G L_G (· = 0)) +
          (∑ d ∈ D_set, ∑ g ∈ Finset.Ico G (2 * G),
            (((R_set d).filter (fun r₁ : ℕ => g ∣ r₁)).card : ℝ) *
              (((R_set d).filter (fun r₁' : ℕ => g ∣ r₁')).card : ℝ)) *
            (65536 * C0 ^ 6 * (C0 + 1) * C_tr * (D : ℝ) * (R : ℝ) ^ 3 / (G : ℝ) ^ 2 * (H_G : ℝ) ^ 4 * (L_G : ℝ) ^ 2 *
              (N / ((D : ℝ) * (G : ℝ)) + (L_G : ℝ) * N / ((D : ℝ) * (G : ℝ)) + 1) * T_trunc⁻¹ ^ (K_dec - 1)) := by
          simp_rw [Finset.sum_add_distrib]
          refine congrArg₂ (· + ·) ?_ ?_
          · rw [← hsplit_V, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun g _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r₁ _ => ?_
            rw [Finset.mul_sum]
          · simp_rw [Finset.sum_const, nsmul_eq_mul]
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun g _ => by ring
      _ ≤ _ := add_le_add le_rfl (by
          have hcnt : (∑ d ∈ D_set, ∑ g ∈ Finset.Ico G (2 * G),
                (((R_set d).filter (fun r₁ : ℕ => g ∣ r₁)).card : ℝ) *
                  (((R_set d).filter (fun r₁' : ℕ => g ∣ r₁')).card : ℝ)) ≤ 8 * (D : ℝ) * (R : ℝ) ^ 2 / (G : ℝ) := by
            calc _ ≤ ∑ d ∈ D_set, ∑ _g ∈ Finset.Ico G (2 * G), (2 * (R : ℝ) / (G : ℝ)) ^ 2 :=
                  Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun g hg => by
                    have h := hrg_card d hd g hg
                    have := mul_le_mul h h (Nat.cast_nonneg _) (by positivity); linarith only [this]
              _ = (D_set.card : ℝ) * ((G : ℝ) * (2 * (R : ℝ) / (G : ℝ)) ^ 2) := by
                  simp only [Finset.sum_const, nsmul_eq_mul, hGcard]
              _ ≤ (2 * (D : ℝ)) * ((G : ℝ) * (2 * (R : ℝ) / (G : ℝ)) ^ 2) :=
                  mul_le_mul_of_nonneg_right hDcard (by positivity)
              _ = 8 * (D : ℝ) * (R : ℝ) ^ 2 / (G : ℝ) := by field_simp [hGpos.ne']; ring
          calc _ ≤ (8 * (D : ℝ) * (R : ℝ) ^ 2 / (G : ℝ)) *
                (65536 * C0 ^ 6 * (C0 + 1) * C_tr * (D : ℝ) * (R : ℝ) ^ 3 / (G : ℝ) ^ 2 * (H_G : ℝ) ^ 4 * (L_G : ℝ) ^ 2 *
                  (N / ((D : ℝ) * (G : ℝ)) + (L_G : ℝ) * N / ((D : ℝ) * (G : ℝ)) + 1) * T_trunc⁻¹ ^ (K_dec - 1)) :=
                mul_le_mul_of_nonneg_right hcnt (by positivity)
            _ = _ := by ring)
  -- Step 4: Substitute `type2_s3_Vne0_bound` and `type2_s3_V0_bound` and absorb constants into `C_S3`!
  have hVne0 := type2_s3_Vne0_bound hD hR hG hHG hLG h2G hDq hDV hDsub hRsub hτD hτR
    (fun d hd r hr => (hac d hd r hr).1) hτ_V
  have hV0 := type2_s3_V0_bound hD hR hG hHG hLG h2GH hDq hDV hDsub hRsub hτD hτR
    (fun d hd r hr => (hac d hd r hr).1)
    (fun m hm1 hmle => hτ_V m hm1 (hmle.trans (by nlinarith)))
  have hlog_nn : 0 ≤ Real.log (2 * (R : ℝ) / (G : ℝ)) := by
    apply Real.log_nonneg; rw [one_le_div hGpos]; exact_mod_cast (show G ≤ 2 * R by omega)
  set A_Vne0 : ℝ := D_q ^ 10 * D_V ^ 2 / Real.sqrt ((D : ℝ) * (G : ℝ)) * ((R : ℝ) / (G : ℝ)) * (L_G : ℝ) ^ 2 * (H_G : ℝ) ^ 2 *
    ((H_G : ℝ) * (L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ)) + (H_G : ℝ) + 2 * (R : ℝ) / (G : ℝ)) ^ 2
  set A_V0 : ℝ := D_q ^ 12 * D_V * (Real.log (2 * (R : ℝ) / (G : ℝ)) + 1) * ((L_G : ℝ) / ((D : ℝ) * (G : ℝ)) + 1) *
    (L_G : ℝ) * (H_G : ℝ) ^ 2 * ((L_G : ℝ) * Real.sqrt (2 * (R : ℝ) / (G : ℝ)) + 2 * (R : ℝ) / (G : ℝ)) ^ 2
  set A_tail : ℝ := (D : ℝ) ^ 2 * (R : ℝ) ^ 5 / (G : ℝ) ^ 3 * (H_G : ℝ) ^ 4 * (L_G : ℝ) ^ 2 *
    (N / ((D : ℝ) * (G : ℝ)) + (L_G : ℝ) * N / ((D : ℝ) * (G : ℝ)) + 1) * T_trunc⁻¹ ^ (K_dec - 1)
  have hA1_nn : 0 ≤ A_Vne0 := by positivity
  have hA2_nn : 0 ≤ A_V0 := by positivity
  have hA3_nn : 0 ≤ A_tail := by positivity
  set M_c : ℝ := max (67108864 * C0 ^ 8) (524288 * C0 ^ 6 * (C0 + 1) * C_tr)
  have hS3_fin : S3_R ≤ M_c * (N ^ 2 * (A_Vne0 + A_V0) + A_tail) := by
    have hV_sum : type2S3AbsSum D_set R_set a G H_G L_G (· ≠ 0) + type2S3AbsSum D_set R_set a G H_G L_G (· = 0) ≤
        67108864 * (A_Vne0 + A_V0) := by
      have hVne0' : type2S3AbsSum D_set R_set a G H_G L_G (· ≠ 0) ≤ 1048576 * A_Vne0 :=
        hVne0.trans_eq (by dsimp only [A_Vne0]; ring)
      have hV0' : type2S3AbsSum D_set R_set a G H_G L_G (· = 0) ≤ 67108864 * A_V0 :=
        hV0.trans_eq (by dsimp only [A_V0]; ring)
      have h1 : 1048576 * A_Vne0 ≤ 67108864 * A_Vne0 := mul_le_mul_of_nonneg_right (by norm_num) hA1_nn
      have h2 : 1048576 * A_Vne0 + 67108864 * A_V0 ≤ 67108864 * (A_Vne0 + A_V0) := by linarith only [h1]
      exact (add_le_add hVne0' hV0').trans h2
    have h1 : C0 ^ 8 * N ^ 2 * (type2S3AbsSum D_set R_set a G H_G L_G (· ≠ 0) +
          type2S3AbsSum D_set R_set a G H_G L_G (· = 0)) ≤ M_c * (N ^ 2 * (A_Vne0 + A_V0)) := by
      calc _ ≤ C0 ^ 8 * N ^ 2 * (67108864 * (A_Vne0 + A_V0)) := mul_le_mul_of_nonneg_left hV_sum (by positivity)
        _ = (67108864 * C0 ^ 8) * (N ^ 2 * (A_Vne0 + A_V0)) := by ring
        _ ≤ M_c * (N ^ 2 * (A_Vne0 + A_V0)) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have h2 : 524288 * C0 ^ 6 * (C0 + 1) * C_tr * A_tail ≤ M_c * A_tail :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hA3_nn
    have h3 : 524288 * C0 ^ 6 * (C0 + 1) * C_tr * (D : ℝ) ^ 2 * (R : ℝ) ^ 5 / (G : ℝ) ^ 3 * (H_G : ℝ) ^ 4 * (L_G : ℝ) ^ 2 *
        (N / ((D : ℝ) * (G : ℝ)) + (L_G : ℝ) * N / ((D : ℝ) * (G : ℝ)) + 1) * T_trunc⁻¹ ^ (K_dec - 1) =
        524288 * C0 ^ 6 * (C0 + 1) * C_tr * A_tail := by dsimp only [A_tail]; ring
    linarith only [hS3_le, h1, h2, h3]
  calc ‖type2S2OscBlock D_set N_set R_set β a c M N G H_G L_G‖ ^ 2
      ≤ (256 * ((G : ℝ) * N ^ 3 / ((D : ℝ) * (R : ℝ) ^ 2)) * (2 * N / ((D : ℝ) * (G : ℝ)) + 1)) * S3_R := hCS_step
    _ ≤ (256 * ((G : ℝ) * N ^ 3 / ((D : ℝ) * (R : ℝ) ^ 2)) * (2 * N / ((D : ℝ) * (G : ℝ)) + 1)) *
          (M_c * (N ^ 2 * (A_Vne0 + A_V0) + A_tail)) := mul_le_mul_of_nonneg_left hS3_fin (by positivity)
    _ = C_S3 * ((G : ℝ) * N ^ 3 / ((D : ℝ) * (R : ℝ) ^ 2)) * (2 * N / ((D : ℝ) * (G : ℝ)) + 1) *
          (N ^ 2 * (A_Vne0 + A_V0) + A_tail) := by dsimp only [C_S3, M_c]; ring

end
end MaynardPascadi.Part1Type2S3
