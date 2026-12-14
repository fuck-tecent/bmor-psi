import Mathlib
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part1Type2S2Core

/-!
`Part1Type2S2L0`: Exact Stage-2 `ℓ = 0` Fejér-kernel closure (`type2_s2_l0_bound`).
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

set_option maxHeartbeats 1600000 in
/-- Stage-2 `ℓ = 0` Fejér-kernel bound:
`‖W₂(ℓ = 0)‖ ≤ 512 * C0 ^ 3 * (N ^ 2 * H_G ^ 2 + H_G * N ^ 3 / (D * G))`
assuming `2 * G * H_G ≤ R` and `N < D * R`. -/
theorem type2_s2_l0_bound {C0 : ℝ} (hC0 : 0 < C0)
    (hF_bd : ∀ ξ : ℝ, ‖𝓕 (dispPhiS : ℝ → ℂ) ξ‖ ≤ C0)
    {D R G H_G : ℕ} {M N : ℝ}
    {D_set N_set : Finset ℕ} {R_set : ℕ → Finset ℕ}
    {β : ℕ → ℂ} {a : ℕ → ℕ → ℤ} {c : ℕ → ℕ → ℂ}
    (hD : 1 ≤ D) (hR : 1 ≤ R) (hG : 1 ≤ G) (hHG : 1 ≤ H_G)
    (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hHG_small : 2 * G * H_G ≤ R)
    (hN_lt_DR : N < (D : ℝ) * (R : ℝ))
    (hDsub : D_set ⊆ Finset.Icc D (2 * D))
    (hRsub : ∀ d ∈ D_set, R_set d ⊆ (Finset.Icc R (2 * R)).filter (fun r : ℕ => Squarefree r ∧ d.Coprime r))
    (hac : ∀ d ∈ D_set, ∀ r ∈ R_set d, (a d r).natAbs.Coprime (d * r) ∧ ‖c d r‖ ≤ 1)
    (hNset : ∀ n ∈ N_set, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧ ‖β n‖ ≤ 1) :
    ‖type2S2L0Sum D_set N_set R_set β a c M N G H_G‖ ≤
      512 * C0 ^ 3 * (N ^ 2 * (H_G : ℝ) ^ 2 + (H_G : ℝ) * N ^ 3 / ((D : ℝ) * (G : ℝ))) := by
  obtain ⟨I0, hI0_nn, hI0_eq⟩ := fourier_dispPhiS_zero_nonneg_real
  have hI0_le : I0 ≤ C0 := by
    have h1 := hF_bd 0
    rw [hI0_eq, Complex.norm_real, Real.norm_of_nonneg hI0_nn] at h1
    exact h1
  have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
  have hRpos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr hR
  have hGpos : (0 : ℝ) < (G : ℝ) := Nat.cast_pos.mpr hG
  have hNpos : (0 : ℝ) < N := by linarith
  have hNcard : (N_set.card : ℝ) ≤ 2 * N := by
    have hsub : N_set ⊆ Finset.Icc 1 ⌊2 * N⌋₊ := fun n hn =>
      Finset.mem_Icc.mpr ⟨by have : (1 : ℝ) ≤ (n : ℝ) := hN.trans (hNset n hn).1; exact_mod_cast this,
        Nat.le_floor (hNset n hn).2.1⟩
    have hcN : N_set.card ≤ ⌊2 * N⌋₊ := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
    exact (by exact_mod_cast hcN : (N_set.card : ℝ) ≤ (⌊2 * N⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
  -- Step 1: For each `(d, g, r₂)`, partition `(n₁, n₁')` by `t : (ZMod (d * g))ˣ`, drop `u ∈ (ZMod s₂)ˣ`
  -- to `u : ZMod s₂`, apply Parseval + `card_sh_cong_le` to bound the inner term by a nonnegative real!
  have hinner_dgr2 : ∀ d ∈ D_set, ∀ g ∈ Finset.Ico G (2 * G), ∀ r₂ ∈ (R_set d).filter (fun r₂ => g ∣ r₂),
      let s₂ := r₂ / g
      ‖(((N / ((d * g * s₂ : ℕ) : ℝ) : ℝ) : ℂ)) * 𝓕 (dispPhiS : ℝ → ℂ) 0 *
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
                              s₁.Coprime s₂ ∧ s₁'.Coprime s₂ then
                            let : NeZero s₂ := ⟨by omega⟩
                            let B : ZMod s₂ :=
                              ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.1)⁻¹ : ZMod s₂) -
                               (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2)⁻¹ : ZMod s₂)) *
                              (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.1)⁻¹ : ZMod s₂)
                            kloostermanSum s₂ 0 B
                          else 0‖ ≤
      4 * C0 ^ 3 * (H_G : ℝ) * N / ((d * g : ℕ) : ℝ) *
        ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g),
          (1 / ((r₁ / g : ℕ) : ℝ) ^ 2) *
            ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
              ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁) ∧
                  ((d * g : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₁' : ℤ))),
                if h1 : 1 ≤ r₁ / g then
                  let s₁ := r₁ / g
                  let : NeZero s₁ := ⟨by omega⟩
                  2 * fejerZMod (2 * H_G)
                    ((a d r₁ : ZMod s₁) * ((n₁ : ZMod s₁)⁻¹ - (n₁' : ZMod s₁)⁻¹) *
                      ((d * g : ℕ) : ZMod s₁)⁻¹ * (s₂ : ZMod s₁)⁻¹)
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
    have hHG_lt_s2 : H_G < s₂ := by
      have hr2_ge : R ≤ r₂ := (Finset.mem_Icc.mp hr2I).1
      nlinarith [hgs2, hgI.2, hHG_small]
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
    -- Define the factored inner sum `F t u` for `t : (ZMod (d * g))ˣ` and `u : ZMod s₂`
    let F : (ZMod (d * g))ˣ → ZMod s₂ → ℂ := fun t u =>
      ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g),
        let s₁ := r₁ / g
        c d r₁ * (((1 / (s₁ : ℝ) : ℝ) : ℂ)) *
          ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
            𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * s₁ * s₂ : ℕ) : ℝ)) *
              (if hcop : s₁.Coprime s₂ then
                ZMod.stdAddChar ((h : ZMod (d * g)) * (↑t⁻¹ : ZMod (d * g)) *
                  ((s₁ : ZMod (d * g)) * (s₂ : ZMod (d * g)))⁻¹) *
                ZMod.stdAddChar (((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hcop)⁻¹ : ZMod s₂)) *
                  (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂) * u)
              else 0) *
              ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁) ∧
                  (n : ZMod (d * g)) = (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g))),
                β n₁ * type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h
    -- Show the inner `(r₁, r₁', n₁, n₁', h, h')` sum equals `∑ t : (ZMod (d * g))ˣ, ∑ b : (ZMod s₂)ˣ, ‖F t (b⁻¹)‖²`!
    have hfactor_sq : (∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g),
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
                              s₁.Coprime s₂ ∧ s₁'.Coprime s₂ then
                            let : NeZero s₂ := ⟨by omega⟩
                            let B : ZMod s₂ :=
                              ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.1)⁻¹ : ZMod s₂) -
                               (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2)⁻¹ : ZMod s₂)) *
                              (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.1)⁻¹ : ZMod s₂)
                            kloostermanSum s₂ 0 B
                          else 0) =
        (((∑ t : (ZMod (d * g))ˣ, ∑ b : (ZMod s₂)ˣ, ‖F t (↑b⁻¹ : ZMod s₂)‖ ^ 2 : ℝ) : ℂ)) := by
      -- Expand `∑ t, ∑ b, F t (b⁻¹) * conj (F t (b⁻¹))` directly!
      rw [Complex.ofReal_sum]
      simp_rw [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      -- Swap `∑ t, ∑ b` inside `(r₁, r₁')`:
      have hterm_tb : ∀ t : (ZMod (d * g))ˣ, ∀ b : (ZMod s₂)ˣ,
          F t (↑b⁻¹ : ZMod s₂) * starRingEnd ℂ (F t (↑b⁻¹ : ZMod s₂)) =
          ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g),
            ∑ r₁' ∈ (R_set d).filter (fun r₁' : ℕ => Nat.gcd r₁' r₂ = g),
              let s₁ := r₁ / g; let s₁' := r₁' / g
              c d r₁ * starRingEnd ℂ (c d r₁') * (((1 / ((s₁ : ℝ) * (s₁' : ℝ)) : ℝ) : ℂ)) *
                ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁) ∧
                    (n : ZMod (d * g)) = (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g))),
                  ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                      (n₁' : ZMod (d * g)) = (a d r₁' : ZMod (d * g)) * (t : ZMod (d * g))),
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
                                s₁.Coprime s₂ ∧ s₁'.Coprime s₂ then
                              let : NeZero s₂ := ⟨by omega⟩
                              let B : ZMod s₂ :=
                                ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.1)⁻¹ : ZMod s₂) -
                                 (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2)⁻¹ : ZMod s₂)) *
                                (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.1)⁻¹ : ZMod s₂)
                              ZMod.stdAddChar (B * (↑b⁻¹ : ZMod s₂))
                            else 0 := by
        intro t b
        dsimp only [F]
        rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r₁' hr₁' => ?_
        obtain ⟨hr1m, hgcd1⟩ := Finset.mem_filter.mp hr₁
        obtain ⟨hr1'm, hgcd1'⟩ := Finset.mem_filter.mp hr₁'
        obtain ⟨hr1I, hsq1, hdr1⟩ := Finset.mem_filter.mp (hRsub d hd hr1m)
        obtain ⟨hr1'I, hsq1', hdr1'⟩ := Finset.mem_filter.mp (hRsub d hd hr1'm)
        have hr1_pos : 1 ≤ r₁ := by have := (Finset.mem_Icc.mp hr1I).1; omega
        have hr1'_pos : 1 ≤ r₁' := by have := (Finset.mem_Icc.mp hr1'I).1; omega
        have hdec1 := coprime_sqf_decomp hd1 hr1_pos hr2_pos hsq1 hsq2 hdr1 hdr2
        have hdec1' := coprime_sqf_decomp hd1 hr1'_pos hr2_pos hsq1' hsq2 hdr1' hdr2
        set s₁ := r₁ / g; set s₁' := r₁' / g
        have hdg_s1 : (d * g).Coprime s₁ := by simpa only [s₁, ← hgcd1] using hdec1.2.2.2.2.2.1
        have hdg_s1' : (d * g).Coprime s₁' := by simpa only [s₁', ← hgcd1'] using hdec1'.2.2.2.2.2.1
        have hs1_s2 : s₁.Coprime s₂ := by simpa only [s₁, s₂, ← hgcd1] using hdec1.2.2.2.2.2.2.2.1
        have hs1'_s2 : s₁'.Coprime s₂ := by simpa only [s₁', s₂, ← hgcd1'] using hdec1'.2.2.2.2.2.2.2.1
        have hcop_all : 1 ≤ d * g ∧ 1 ≤ s₂ ∧ (d * g).Coprime s₂ ∧ s₁.Coprime s₂ ∧ s₁'.Coprime s₂ :=
          ⟨hdg1, hs2, hdg_s2, hs1_s2, hs1'_s2⟩
        have hphase_dg : ∀ (r : ℕ) (n : ℕ) (h : ℤ),
            r ∈ (R_set d).filter (fun r => Nat.gcd r r₂ = g) →
            n.Coprime (d * r) →
            (n : ZMod (d * g)) = (a d r : ZMod (d * g)) * (t : ZMod (d * g)) →
            type2PhaseDG d g (r / g) s₂ n (a d r) h =
            ZMod.stdAddChar ((h : ZMod (d * g)) * (↑t⁻¹ : ZMod (d * g)) *
              (((r / g : ℕ) : ZMod (d * g)) * (s₂ : ZMod (d * g)))⁻¹) := by
          intro r n h hrm hnc hnt
          obtain ⟨hr_m, hgcd_r⟩ := Finset.mem_filter.mp hrm
          obtain ⟨hrI, hsqr, hdrr⟩ := Finset.mem_filter.mp (hRsub d hd hr_m)
          have hdecr := coprime_sqf_decomp hd1 (by have := (Finset.mem_Icc.mp hrI).1; omega) hr2_pos hsqr hsq2 hdrr hdr2
          have hdg_sr : (d * g).Coprime (r / g) := hgcd_r ▸ hdecr.2.2.2.2.2.1
          have hn_dg : n.Coprime (d * g) := hnc.coprime_dvd_right (Nat.mul_dvd_mul_left d (hgcd_r ▸ Nat.gcd_dvd_left r r₂))
          have hcop_n : 1 ≤ d * g ∧ (n * (r / g) * s₂).Coprime (d * g) :=
            ⟨hdg1, (hn_dg.mul_left hdg_sr.symm).mul_left hdg_s2.symm⟩
          unfold type2PhaseDG
          rw [dite_eq_left hcop_n]
          dsimp only
          congr 1
          have hU_all : IsUnit (((n * (r / g) * s₂ : ℕ) : ZMod (d * g))) :=
            (ZMod.isUnit_iff_coprime _ _).mpr hcop_n.2
          have ha_cop : (a d r).natAbs.Coprime (d * g) :=
            (hac d hd r hr_m).1.coprime_dvd_right (Nat.mul_dvd_mul_left d (hgcd_r ▸ Nat.gcd_dvd_left r r₂))
          have haU : IsUnit (a d r : ZMod (d * g)) := isUnit_intCast_zmod_of_coprime ha_cop.symm
          have hssU : IsUnit (((r / g : ℕ) : ZMod (d * g)) * (s₂ : ZMod (d * g))) :=
            ((ZMod.isUnit_iff_coprime _ _).mpr hdg_sr.symm).mul ((ZMod.isUnit_iff_coprime _ _).mpr hdg_s2.symm)
          -- Show `a * (n * s * s₂)⁻¹ = t⁻¹ * (s * s₂)⁻¹` by multiplying both sides by `(n * s * s₂)`!
          have hkey : (a d r : ZMod (d * g)) * (↑(ZMod.unitOfCoprime (n * (r / g) * s₂) hcop_n.2)⁻¹ : ZMod (d * g)) =
              (↑t⁻¹ : ZMod (d * g)) * (((r / g : ℕ) : ZMod (d * g)) * (s₂ : ZMod (d * g)))⁻¹ := by
            have hinv_u : ((n * (r / g) * s₂ : ℕ) : ZMod (d * g)) *
                (↑(ZMod.unitOfCoprime (n * (r / g) * s₂) hcop_n.2)⁻¹ : ZMod (d * g)) = 1 := by
              simpa [ZMod.coe_unitOfCoprime] using congrArg Units.val (Units.mul_inv (ZMod.unitOfCoprime (n * (r / g) * s₂) hcop_n.2))
            have heq_mul : ((n * (r / g) * s₂ : ℕ) : ZMod (d * g)) *
                ((a d r : ZMod (d * g)) * (↑(ZMod.unitOfCoprime (n * (r / g) * s₂) hcop_n.2)⁻¹ : ZMod (d * g))) =
                ((n * (r / g) * s₂ : ℕ) : ZMod (d * g)) *
                ((↑t⁻¹ : ZMod (d * g)) * (((r / g : ℕ) : ZMod (d * g)) * (s₂ : ZMod (d * g)))⁻¹) := by
              have hL1 : ((n * (r / g) * s₂ : ℕ) : ZMod (d * g)) *
                  ((a d r : ZMod (d * g)) * (↑(ZMod.unitOfCoprime (n * (r / g) * s₂) hcop_n.2)⁻¹ : ZMod (d * g))) =
                  (a d r : ZMod (d * g)) := by
                calc _ = (a d r : ZMod (d * g)) * (((n * (r / g) * s₂ : ℕ) : ZMod (d * g)) *
                      (↑(ZMod.unitOfCoprime (n * (r / g) * s₂) hcop_n.2)⁻¹ : ZMod (d * g))) := by ring
                  _ = (a d r : ZMod (d * g)) := by rw [hinv_u, mul_one]
              have hR1 : ((n * (r / g) * s₂ : ℕ) : ZMod (d * g)) *
                  ((↑t⁻¹ : ZMod (d * g)) * (((r / g : ℕ) : ZMod (d * g)) * (s₂ : ZMod (d * g)))⁻¹) =
                  (a d r : ZMod (d * g)) := by
                have ht_mul : (t : ZMod (d * g)) * (↑t⁻¹ : ZMod (d * g)) = 1 := by
                  simpa using congrArg Units.val (Units.mul_inv t)
                calc _ = (n : ZMod (d * g)) * (↑t⁻¹ : ZMod (d * g)) *
                      ((((r / g : ℕ) : ZMod (d * g)) * (s₂ : ZMod (d * g))) *
                        (((r / g : ℕ) : ZMod (d * g)) * (s₂ : ZMod (d * g)))⁻¹) := by push_cast; ring
                  _ = (n : ZMod (d * g)) * (↑t⁻¹ : ZMod (d * g)) := by
                      rw [ZMod.mul_inv_of_unit _ hssU, mul_one]
                  _ = (a d r : ZMod (d * g)) * ((t : ZMod (d * g)) * (↑t⁻¹ : ZMod (d * g))) := by
                      rw [hnt]; ring
                  _ = (a d r : ZMod (d * g)) := by rw [ht_mul, mul_one]
              exact hL1.trans hR1.symm
            exact hU_all.mul_left_cancel heq_mul
          calc (h : ZMod (d * g)) * (a d r : ZMod (d * g)) *
                (↑(ZMod.unitOfCoprime (n * (r / g) * s₂) hcop_n.2)⁻¹ : ZMod (d * g))
              = (h : ZMod (d * g)) * ((a d r : ZMod (d * g)) *
                (↑(ZMod.unitOfCoprime (n * (r / g) * s₂) hcop_n.2)⁻¹ : ZMod (d * g))) := by ring
            _ = _ := by rw [hkey]; ring
        -- Now expand the product of the two sums over `(h, n₁)` and `(h', n₁')`!
        simp only [map_mul, map_sum, Complex.conj_ofReal]
        have hinv_cast : (((1 / (s₁ : ℝ) : ℝ) : ℂ)) * (((1 / (s₁' : ℝ) : ℝ) : ℂ)) =
            (((1 / ((s₁ : ℝ) * (s₁' : ℝ)) : ℝ) : ℂ)) := by
          rw [← Complex.ofReal_mul]; congr 1; ring
        have hsum_exp : (∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
              𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * s₁ * s₂ : ℕ) : ℝ)) *
                (if hcop : s₁.Coprime s₂ then
                  ZMod.stdAddChar ((h : ZMod (d * g)) * (↑t⁻¹ : ZMod (d * g)) *
                    ((s₁ : ZMod (d * g)) * (s₂ : ZMod (d * g)))⁻¹) *
                  ZMod.stdAddChar (((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hcop)⁻¹ : ZMod s₂)) *
                    (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂) * (↑b⁻¹ : ZMod s₂))
                else 0) *
                ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁) ∧
                    (n : ZMod (d * g)) = (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g))),
                  β n₁ * type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h) *
            (∑ h' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
              starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((h' : ℝ) * M / ((d * g * s₁' * s₂ : ℕ) : ℝ))) *
                starRingEnd ℂ (if hcop : s₁'.Coprime s₂ then
                  ZMod.stdAddChar ((h' : ZMod (d * g)) * (↑t⁻¹ : ZMod (d * g)) *
                    ((s₁' : ZMod (d * g)) * (s₂ : ZMod (d * g)))⁻¹) *
                  ZMod.stdAddChar (((h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hcop)⁻¹ : ZMod s₂)) *
                    (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂) * (↑b⁻¹ : ZMod s₂))
                else 0) *
                ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                    (n₁' : ZMod (d * g)) = (a d r₁' : ZMod (d * g)) * (t : ZMod (d * g))),
                  starRingEnd ℂ (β n₁') * starRingEnd ℂ (type2PhaseS1 d g s₁' s₂ n₁' (a d r₁') h')) =
            ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁) ∧
                (n : ZMod (d * g)) = (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g))),
              ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                  (n₁' : ZMod (d * g)) = (a d r₁' : ZMod (d * g)) * (t : ZMod (d * g))),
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
                            s₁.Coprime s₂ ∧ s₁'.Coprime s₂ then
                          let : NeZero s₂ := ⟨by omega⟩
                          let B : ZMod s₂ :=
                            ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.1)⁻¹ : ZMod s₂) -
                             (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2)⁻¹ : ZMod s₂)) *
                            (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.1)⁻¹ : ZMod s₂)
                          ZMod.stdAddChar (B * (↑b⁻¹ : ZMod s₂))
                        else 0 := by
          simp_rw [dite_eq_left hs1_s2, dite_eq_left hs1'_s2, dite_eq_left hcop_all]
          conv_lhs => arg 1; simp only [Finset.mul_sum]
          conv_lhs => arg 2; simp only [Finset.mul_sum]
          conv_rhs => simp only [Finset.mul_sum]
          rw [Finset.sum_mul]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          -- Swap `(h, n₁, h', n₁')` to `(n₁, n₁', h, h')`
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
          -- Permute `(h, h', n₁')` to `(n₁', h, h')`
          calc ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                ∑ h' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                  ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                      (n₁' : ZMod (d * g)) = (a d r₁' : ZMod (d * g)) * (t : ZMod (d * g))),
                    (𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * s₁ * s₂ : ℕ) : ℝ)) *
                      (ZMod.stdAddChar ((h : ZMod (d * g)) * (↑t⁻¹ : ZMod (d * g)) *
                        ((s₁ : ZMod (d * g)) * (s₂ : ZMod (d * g)))⁻¹) *
                       ZMod.stdAddChar (((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hs1_s2)⁻¹ : ZMod s₂)) *
                        (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂) * (↑b⁻¹ : ZMod s₂))) *
                      (β n₁ * type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h)) *
                    (starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((h' : ℝ) * M / ((d * g * s₁' * s₂ : ℕ) : ℝ))) *
                      starRingEnd ℂ (ZMod.stdAddChar ((h' : ZMod (d * g)) * (↑t⁻¹ : ZMod (d * g)) *
                        ((s₁' : ZMod (d * g)) * (s₂ : ZMod (d * g)))⁻¹) *
                       ZMod.stdAddChar (((h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hs1'_s2)⁻¹ : ZMod s₂)) *
                        (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂) * (↑b⁻¹ : ZMod s₂))) *
                      (starRingEnd ℂ (β n₁') * starRingEnd ℂ (type2PhaseS1 d g s₁' s₂ n₁' (a d r₁') h')))
              = ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                  ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                      (n₁' : ZMod (d * g)) = (a d r₁' : ZMod (d * g)) * (t : ZMod (d * g))),
                    ∑ h' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0), _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                    (n₁' : ZMod (d * g)) = (a d r₁' : ZMod (d * g)) * (t : ZMod (d * g))),
                  ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                    ∑ h' ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0), _ := Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun n₁' hn₁' => ?_
                refine Finset.sum_congr rfl fun h _ => ?_
                refine Finset.sum_congr rfl fun h' _ => ?_
                have hdg1_eq := hphase_dg r₁ n₁ h hr₁ (Finset.mem_filter.mp hn₁).2.1 (Finset.mem_filter.mp hn₁).2.2
                have hdg2_eq := hphase_dg r₁' n₁' h' hr₁' (Finset.mem_filter.mp hn₁').2.1 (Finset.mem_filter.mp hn₁').2.2
                rw [hdg1_eq, hdg2_eq, (starRingEnd ℂ).map_mul]
                have hb_eq : ZMod.stdAddChar (((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hs1_s2)⁻¹ : ZMod s₂)) *
                    (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂) * (↑b⁻¹ : ZMod s₂)) *
                    starRingEnd ℂ (ZMod.stdAddChar (((h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hs1'_s2)⁻¹ : ZMod s₂)) *
                    (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂) * (↑b⁻¹ : ZMod s₂))) =
                    ZMod.stdAddChar (((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hs1_s2)⁻¹ : ZMod s₂) -
                      (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hs1'_s2)⁻¹ : ZMod s₂)) *
                      (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂) * (↑b⁻¹ : ZMod s₂)) := by
                  rw [conj_stdAddChar, ← AddChar.map_add_eq_mul]; congr 1; ring
                calc _ = (𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * s₁ * s₂ : ℕ) : ℝ)) *
                        starRingEnd ℂ (𝓕 (dispPhiS : ℝ → ℂ) ((h' : ℝ) * M / ((d * g * s₁' * s₂ : ℕ) : ℝ))) *
                        (ZMod.stdAddChar ((h : ZMod (d * g)) * (↑t⁻¹ : ZMod (d * g)) *
                            ((s₁ : ZMod (d * g)) * (s₂ : ZMod (d * g)))⁻¹) *
                          starRingEnd ℂ (ZMod.stdAddChar ((h' : ZMod (d * g)) * (↑t⁻¹ : ZMod (d * g)) *
                            ((s₁' : ZMod (d * g)) * (s₂ : ZMod (d * g)))⁻¹))) *
                        (type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h *
                          starRingEnd ℂ (type2PhaseS1 d g s₁' s₂ n₁' (a d r₁') h')) *
                        (β n₁ * starRingEnd ℂ (β n₁'))) *
                        (ZMod.stdAddChar (((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hs1_s2)⁻¹ : ZMod s₂)) *
                          (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂) * (↑b⁻¹ : ZMod s₂)) *
                        starRingEnd ℂ (ZMod.stdAddChar (((h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hs1'_s2)⁻¹ : ZMod s₂)) *
                          (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂) * (↑b⁻¹ : ZMod s₂)))) := by ring
                  _ = _ := by rw [hb_eq]; ring
        rw [← hsum_exp, ← hinv_cast]; ring
      rw [Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun b _ => hterm_tb t b]
      -- Swap `∑ t, ∑ b` inside `(r₁, r₁')`, sum `b` to get `kloostermanSum s₂ 0 B`, sum `t` to get `dg ∣ a₁' n₁ - a₁ n₁'`!
      -- Step A: swap `∑ b` inside `r₁, r₁', n₁, n₁', h, h'` for each `t`, then swap `∑ t` inside `r₁, r₁'`
      have hswap_t : ∀ t : (ZMod (d * g))ˣ,
          (∑ b : (ZMod s₂)ˣ,
            ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g),
              ∑ r₁' ∈ (R_set d).filter (fun r₁' : ℕ => Nat.gcd r₁' r₂ = g),
                let s₁ := r₁ / g; let s₁' := r₁' / g
                c d r₁ * starRingEnd ℂ (c d r₁') * (((1 / ((s₁ : ℝ) * (s₁' : ℝ)) : ℝ) : ℂ)) *
                  ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁) ∧
                      (n : ZMod (d * g)) = (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g))),
                    ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                        (n₁' : ZMod (d * g)) = (a d r₁' : ZMod (d * g)) * (t : ZMod (d * g))),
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
                                  s₁.Coprime s₂ ∧ s₁'.Coprime s₂ then
                                let : NeZero s₂ := ⟨by omega⟩
                                let B : ZMod s₂ :=
                                  ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.1)⁻¹ : ZMod s₂) -
                                   (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2)⁻¹ : ZMod s₂)) *
                                  (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.1)⁻¹ : ZMod s₂)
                                ZMod.stdAddChar (B * (↑b⁻¹ : ZMod s₂))
                              else 0) =
          ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g),
            ∑ r₁' ∈ (R_set d).filter (fun r₁' : ℕ => Nat.gcd r₁' r₂ = g),
              let s₁ := r₁ / g; let s₁' := r₁' / g
              c d r₁ * starRingEnd ℂ (c d r₁') * (((1 / ((s₁ : ℝ) * (s₁' : ℝ)) : ℝ) : ℂ)) *
                ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁) ∧
                    (n : ZMod (d * g)) = (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g))),
                  ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
                      (n₁' : ZMod (d * g)) = (a d r₁' : ZMod (d * g)) * (t : ZMod (d * g))),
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
                                s₁.Coprime s₂ ∧ s₁'.Coprime s₂ then
                              let : NeZero s₂ := ⟨by omega⟩
                              let B : ZMod s₂ :=
                                ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁ hcop.2.2.2.1)⁻¹ : ZMod s₂) -
                                 (h' : ZMod s₂) * (↑(ZMod.unitOfCoprime s₁' hcop.2.2.2.2)⁻¹ : ZMod s₂)) *
                                (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hcop.2.2.1)⁻¹ : ZMod s₂)
                              kloostermanSum s₂ 0 B
                            else 0 := fun t => by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₁' _ => ?_
        dsimp only
        rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n₁' _ => ?_
        rw [← Finset.mul_sum]; congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h' _ => ?_
        rw [← Finset.mul_sum]; congr 1
        split_ifs with hcop
        · unfold kloostermanSum
          refine Finset.sum_congr rfl fun b _ => ?_; simp only [zero_mul, zero_add]
        · simp
      rw [Finset.sum_congr rfl fun t _ => hswap_t t]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₁' hr₁' => ?_
      dsimp only
      rw [← Finset.mul_sum]; congr 1
      obtain ⟨hr1m, hgcd1⟩ := Finset.mem_filter.mp hr₁
      obtain ⟨hr1'm, hgcd1'⟩ := Finset.mem_filter.mp hr₁'
      have ha1_cop : (a d r₁).natAbs.Coprime (d * g) :=
        (hac d hd r₁ hr1m).1.coprime_dvd_right (Nat.mul_dvd_mul_left d (hgcd1 ▸ Nat.gcd_dvd_left r₁ r₂))
      have ha1'_cop : (a d r₁').natAbs.Coprime (d * g) :=
        (hac d hd r₁' hr1'm).1.coprime_dvd_right (Nat.mul_dvd_mul_left d (hgcd1' ▸ Nat.gcd_dvd_left r₁' r₂))
      have ha1U : IsUnit (a d r₁ : ZMod (d * g)) := isUnit_intCast_zmod_of_coprime ha1_cop.symm
      have ha1'U : IsUnit (a d r₁' : ZMod (d * g)) := isUnit_intCast_zmod_of_coprime ha1'_cop.symm
      -- Partition `n₁ ∈ N_set.filter (Coprime (d * r₁))` by `t = (n₁ * a₁⁻¹) : (ZMod (d * g))ˣ`!
      have hmaps_t : ∀ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
          (if hc : n₁.Coprime (d * g) then
            ZMod.unitOfCoprime n₁ hc * ha1U.unit⁻¹ else 1) ∈ (Finset.univ : Finset (ZMod (d * g))ˣ) :=
        fun _ _ => Finset.mem_univ _
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_t]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hset_n1 : (N_set.filter (fun n : ℕ => n.Coprime (d * r₁))).filter
            (fun n₁ => (if hc : n₁.Coprime (d * g) then ZMod.unitOfCoprime n₁ hc * ha1U.unit⁻¹ else 1) = t) =
          N_set.filter (fun n : ℕ => n.Coprime (d * r₁) ∧
              (n : ZMod (d * g)) = (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g))) := by
        ext n₁; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hnN, hnc⟩, hteq⟩
          have hndg : n₁.Coprime (d * g) := hnc.coprime_dvd_right (Nat.mul_dvd_mul_left d (hgcd1 ▸ Nat.gcd_dvd_left r₁ r₂))
          rw [dite_eq_left hndg] at hteq
          refine ⟨hnN, hnc, ?_⟩
          have h1 := congrArg (fun u : (ZMod (d * g))ˣ => (a d r₁ : ZMod (d * g)) * (u : ZMod (d * g))) hteq
          rw [Units.val_mul, ZMod.coe_unitOfCoprime] at h1
          have ha_inv : (a d r₁ : ZMod (d * g)) * (↑ha1U.unit⁻¹ : ZMod (d * g)) = 1 := by
            simpa using ha1U.unit.mul_inv
          calc (n₁ : ZMod (d * g)) = (n₁ : ZMod (d * g)) * ((a d r₁ : ZMod (d * g)) * (↑ha1U.unit⁻¹ : ZMod (d * g))) := by
                rw [ha_inv, mul_one]
            _ = (a d r₁ : ZMod (d * g)) * ((n₁ : ZMod (d * g)) * (↑ha1U.unit⁻¹ : ZMod (d * g))) := by ring
            _ = (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g)) := h1
        · rintro ⟨hnN, hnc, hnt⟩
          have hndg : n₁.Coprime (d * g) := hnc.coprime_dvd_right (Nat.mul_dvd_mul_left d (hgcd1 ▸ Nat.gcd_dvd_left r₁ r₂))
          refine ⟨⟨hnN, hnc⟩, ?_⟩
          rw [dite_eq_left hndg]; ext
          simp only [Units.val_mul, ZMod.coe_unitOfCoprime, hnt]
          have ha_inv : (a d r₁ : ZMod (d * g)) * (↑ha1U.unit⁻¹ : ZMod (d * g)) = 1 := by
            simpa using congrArg Units.val (Units.mul_inv ha1U.unit)
          calc (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g)) * (↑ha1U.unit⁻¹ : ZMod (d * g))
              = (a d r₁ : ZMod (d * g)) * (↑ha1U.unit⁻¹ : ZMod (d * g)) * (t : ZMod (d * g)) := by ring
            _ = (t : ZMod (d * g)) := by rw [ha_inv, one_mul]
      rw [hset_n1]
      refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
      have hnt : (n₁ : ZMod (d * g)) = (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g)) := (Finset.mem_filter.mp hn₁).2.2
      have hset_n1' : N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
            ((d * g : ℕ) : ℤ) ∣ (a d r₁' * (n₁ : ℤ) - a d r₁ * (n₁' : ℤ))) =
          N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁') ∧
            (n₁' : ZMod (d * g)) = (a d r₁' : ZMod (d * g)) * (t : ZMod (d * g))) := by
        ext n₁'; simp only [Finset.mem_filter]
        refine and_congr_right fun _ => and_congr_right fun _ => ?_
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        rw [sub_eq_zero, hnt]
        constructor
        · intro heq
          have heq' : (a d r₁ : ZMod (d * g)) * ((a d r₁' : ZMod (d * g)) * (t : ZMod (d * g))) =
              (a d r₁ : ZMod (d * g)) * (n₁' : ZMod (d * g)) := by linear_combination heq
          exact (ha1U.mul_left_cancel heq').symm
        · intro heq; rw [heq]; ring
      rw [hset_n1']
    rw [hfactor_sq, hI0_eq, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real]
    have hnn_sum : 0 ≤ ∑ t : (ZMod (d * g))ˣ, ∑ b : (ZMod s₂)ˣ, ‖F t (↑b⁻¹ : ZMod s₂)‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.norm_of_nonneg (by positivity)]
    -- Step 2: Drop `b ∈ (ZMod s₂)ˣ` to all `u : ZMod s₂`, apply Parseval on `ZMod s₂`!
    have hdrop_parseval : ∀ t : (ZMod (d * g))ˣ,
        (∑ b : (ZMod s₂)ˣ, ‖F t (↑b⁻¹ : ZMod s₂)‖ ^ 2) ≤
        (s₂ : ℝ) * ∑ c_mod : ZMod s₂,
          ‖∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g),
            ∑ h ∈ ((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).filter (fun h : ℤ =>
              if hcop : (r₁ / g).Coprime s₂ then
                ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime (r₁ / g) hcop)⁻¹ : ZMod s₂)) *
                  (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂) = c_mod
              else False),
              let s₁ := r₁ / g
              c d r₁ * (((1 / (s₁ : ℝ) : ℝ) : ℂ)) *
                𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * s₁ * s₂ : ℕ) : ℝ)) *
                ZMod.stdAddChar ((h : ZMod (d * g)) * (↑t⁻¹ : ZMod (d * g)) *
                  ((s₁ : ZMod (d * g)) * (s₂ : ZMod (d * g)))⁻¹) *
                ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁) ∧
                    (n : ZMod (d * g)) = (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g))),
                  β n₁ * type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h‖ ^ 2 := by
      intro t
      have hdrop : (∑ b : (ZMod s₂)ˣ, ‖F t (↑b⁻¹ : ZMod s₂)‖ ^ 2) ≤ ∑ u : ZMod s₂, ‖F t u‖ ^ 2 := by
        let ι : (ZMod s₂)ˣ → ZMod s₂ := fun b => (↑b⁻¹ : ZMod s₂)
        have hinj : Function.Injective ι := fun b₁ b₂ h => inv_injective (Units.ext h)
        calc ∑ b : (ZMod s₂)ˣ, ‖F t (ι b)‖ ^ 2
            = ∑ u ∈ (Finset.univ : Finset (ZMod s₂)ˣ).image ι, ‖F t u‖ ^ 2 :=
              (Finset.sum_image (f := fun u => ‖F t u‖ ^ 2) (g := ι) (fun b₁ _ b₂ _ h => hinj h)).symm
          _ ≤ ∑ u : ZMod s₂, ‖F t u‖ ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
      refine hdrop.trans_eq ?_
      -- Write `F t u = ∑ c_mod : ZMod s₂, A t c_mod * ZMod.stdAddChar (c_mod * u)` and apply Parseval!
      let A : ZMod s₂ → ℂ := fun c_mod =>
        ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g),
          ∑ h ∈ ((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).filter (fun h : ℤ =>
            if hcop : (r₁ / g).Coprime s₂ then
              ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime (r₁ / g) hcop)⁻¹ : ZMod s₂)) *
                (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂) = c_mod
            else False),
            let s₁ := r₁ / g
            c d r₁ * (((1 / (s₁ : ℝ) : ℝ) : ℂ)) *
              𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * s₁ * s₂ : ℕ) : ℝ)) *
              ZMod.stdAddChar ((h : ZMod (d * g)) * (↑t⁻¹ : ZMod (d * g)) *
                ((s₁ : ZMod (d * g)) * (s₂ : ZMod (d * g)))⁻¹) *
              ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁) ∧
                  (n : ZMod (d * g)) = (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g))),
                β n₁ * type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h
      have hF_fourier : ∀ u : ZMod s₂, F t u = ∑ c_mod : ZMod s₂, A c_mod * ZMod.stdAddChar (c_mod * u) := by
        intro u
        dsimp only [F, A]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
        obtain ⟨hr1m, hgcd1⟩ := Finset.mem_filter.mp hr₁
        obtain ⟨hr1I, hsq1, hdr1⟩ := Finset.mem_filter.mp (hRsub d hd hr1m)
        have hdec1 := coprime_sqf_decomp hd1 (by have := (Finset.mem_Icc.mp hr1I).1; omega) hr2_pos hsq1 hsq2 hdr1 hdr2
        have hs1_s2 : (r₁ / g).Coprime s₂ := by simpa only [s₂, ← hgcd1] using hdec1.2.2.2.2.2.2.2.1
        rw [Finset.mul_sum]
        have hswap : (∑ c_mod : ZMod s₂,
              ∑ h ∈ ((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).filter (fun h : ℤ =>
                if hcop : (r₁ / g).Coprime s₂ then
                  ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime (r₁ / g) hcop)⁻¹ : ZMod s₂)) *
                    (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂) = c_mod
                else False),
                (let s₁ := r₁ / g
                c d r₁ * (((1 / (s₁ : ℝ) : ℝ) : ℂ)) *
                  𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * s₁ * s₂ : ℕ) : ℝ)) *
                  ZMod.stdAddChar ((h : ZMod (d * g)) * (↑t⁻¹ : ZMod (d * g)) *
                    ((s₁ : ZMod (d * g)) * (s₂ : ZMod (d * g)))⁻¹) *
                  ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁) ∧
                      (n : ZMod (d * g)) = (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g))),
                    β n₁ * type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h) * ZMod.stdAddChar (c_mod * u)) =
            ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
              c d r₁ * (((1 / ((r₁ / g : ℕ) : ℝ) : ℝ) : ℂ)) *
                𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * (r₁ / g) * s₂ : ℕ) : ℝ)) *
                ZMod.stdAddChar ((h : ZMod (d * g)) * (↑t⁻¹ : ZMod (d * g)) *
                  (((r₁ / g : ℕ) : ZMod (d * g)) * (s₂ : ZMod (d * g)))⁻¹) *
                (∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁) ∧
                    (n : ZMod (d * g)) = (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g))),
                  β n₁ * type2PhaseS1 d g (r₁ / g) s₂ n₁ (a d r₁) h) *
                ZMod.stdAddChar ((((h : ZMod s₂) * (↑(ZMod.unitOfCoprime (r₁ / g) hs1_s2)⁻¹ : ZMod s₂)) *
                  (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂)) * u) := by
          simp_rw [dite_eq_left hs1_s2, Finset.sum_filter]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun h _ => by simp
        rw [hswap]
        refine Finset.sum_congr rfl fun h _ => ?_
        rw [dite_eq_left hs1_s2]; ring
      -- Parseval: `∑ u : ZMod s₂, ‖∑ c, A c * e(c u)‖² = s₂ * ∑ c, ‖A c‖²`
      have hparsevalC : (((∑ u : ZMod s₂, ‖F t u‖ ^ 2 : ℝ) : ℂ)) =
          (((s₂ : ℝ) * ∑ c_mod : ZMod s₂, ‖A c_mod‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
        simp_rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, hF_fourier, map_sum, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c₁ _ => ?_
        rw [Finset.sum_comm]
        have horth : ∀ c₂ : ZMod s₂,
            (∑ u : ZMod s₂, (A c₁ * ZMod.stdAddChar (c₁ * u)) *
              (starRingEnd ℂ (A c₂) * starRingEnd ℂ (ZMod.stdAddChar (c₂ * u)))) =
            if c₁ = c₂ then (s₂ : ℂ) * (A c₁ * starRingEnd ℂ (A c₁)) else 0 := fun c₂ => by
          have h1 : (∑ u : ZMod s₂, (A c₁ * ZMod.stdAddChar (c₁ * u)) *
                (starRingEnd ℂ (A c₂) * starRingEnd ℂ (ZMod.stdAddChar (c₂ * u)))) =
              (A c₁ * starRingEnd ℂ (A c₂)) * ∑ u : ZMod s₂, ZMod.stdAddChar ((c₁ - c₂) * u) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [conj_stdAddChar]
            have hadd : ZMod.stdAddChar (c₁ * u) * ZMod.stdAddChar (-(c₂ * u)) =
                ZMod.stdAddChar ((c₁ - c₂) * u) := by rw [← AddChar.map_add_eq_mul]; congr 1; ring
            calc _ = (A c₁ * starRingEnd ℂ (A c₂)) * (ZMod.stdAddChar (c₁ * u) * ZMod.stdAddChar (-(c₂ * u))) := by ring
              _ = _ := by rw [hadd]
          rw [h1, sum_stdAddChar_univ]
          by_cases hc : c₁ = c₂
          · subst hc; simp [mul_comm]
          · have hne : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr hc
            rw [ite_eq_right hne, ite_eq_right hc, mul_zero]
        simp_rw [map_mul]
        rw [Finset.sum_congr rfl fun c₂ _ => horth c₂]
        simp
      exact Complex.ofReal_injective hparsevalC
    -- Step 3: For each `(t, c_mod)`, apply CS over the `≤ 4 * H_G` pairs `(r₁, h)`, then sum over `c_mod`!
    have hcs_t : ∀ t : (ZMod (d * g))ˣ,
        (∑ c_mod : ZMod s₂,
          ‖∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g),
            ∑ h ∈ ((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).filter (fun h : ℤ =>
              if hcop : (r₁ / g).Coprime s₂ then
                ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime (r₁ / g) hcop)⁻¹ : ZMod s₂)) *
                  (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂) = c_mod
              else False),
              let s₁ := r₁ / g
              c d r₁ * (((1 / (s₁ : ℝ) : ℝ) : ℂ)) *
                𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * s₁ * s₂ : ℕ) : ℝ)) *
                ZMod.stdAddChar ((h : ZMod (d * g)) * (↑t⁻¹ : ZMod (d * g)) *
                  ((s₁ : ZMod (d * g)) * (s₂ : ZMod (d * g)))⁻¹) *
                ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁) ∧
                    (n : ZMod (d * g)) = (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g))),
                  β n₁ * type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h‖ ^ 2) ≤
        4 * C0 ^ 2 * (H_G : ℝ) *
          ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g),
            (1 / ((r₁ / g : ℕ) : ℝ) ^ 2) *
              ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                ‖∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁) ∧
                    (n : ZMod (d * g)) = (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g))),
                  β n₁ * type2PhaseS1 d g (r₁ / g) s₂ n₁ (a d r₁) h‖ ^ 2 := by
      intro t
      have ha2_s2 : (a d r₂).natAbs.Coprime s₂ :=
        (hac d hd r₂ hr2m).1.coprime_dvd_right ⟨d * g, by rw [← hgs2]; ring⟩
      have ha2U_s2 : IsUnit (a d r₂ : ZMod s₂) := isUnit_intCast_zmod_of_coprime ha2_s2.symm
      have hper_c : ∀ c_mod : ZMod s₂,
          ‖∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g),
            ∑ h ∈ ((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).filter (fun h : ℤ =>
              if hcop : (r₁ / g).Coprime s₂ then
                ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime (r₁ / g) hcop)⁻¹ : ZMod s₂)) *
                  (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂) = c_mod
              else False),
              let s₁ := r₁ / g
              c d r₁ * (((1 / (s₁ : ℝ) : ℝ) : ℂ)) *
                𝓕 (dispPhiS : ℝ → ℂ) ((h : ℝ) * M / ((d * g * s₁ * s₂ : ℕ) : ℝ)) *
                ZMod.stdAddChar ((h : ZMod (d * g)) * (↑t⁻¹ : ZMod (d * g)) *
                  ((s₁ : ZMod (d * g)) * (s₂ : ZMod (d * g)))⁻¹) *
                ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁) ∧
                    (n : ZMod (d * g)) = (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g))),
                  β n₁ * type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h‖ ^ 2 ≤
          4 * C0 ^ 2 * (H_G : ℝ) *
            ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g),
              (1 / ((r₁ / g : ℕ) : ℝ) ^ 2) *
                ∑ h ∈ ((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).filter (fun h : ℤ =>
                  if hcop : (r₁ / g).Coprime s₂ then
                    ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime (r₁ / g) hcop)⁻¹ : ZMod s₂)) *
                      (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂) = c_mod
                  else False),
                  ‖∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁) ∧
                      (n : ZMod (d * g)) = (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g))),
                    β n₁ * type2PhaseS1 d g (r₁ / g) s₂ n₁ (a d r₁) h‖ ^ 2 := by
        intro c_mod
        set P : Finset (ℕ × ℤ) :=
          (((R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g)) ×ˢ
            ((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0))).filter (fun p : ℕ × ℤ =>
              if hcop : (p.1 / g).Coprime s₂ then
                ((p.2 : ZMod s₂) * (↑(ZMod.unitOfCoprime (p.1 / g) hcop)⁻¹ : ZMod s₂)) *
                  (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂) = c_mod
              else False)
        set term : ℕ × ℤ → ℂ := fun p =>
          let s₁ := p.1 / g
          c d p.1 * (((1 / (s₁ : ℝ) : ℝ) : ℂ)) *
            𝓕 (dispPhiS : ℝ → ℂ) ((p.2 : ℝ) * M / ((d * g * s₁ * s₂ : ℕ) : ℝ)) *
            ZMod.stdAddChar ((p.2 : ZMod (d * g)) * (↑t⁻¹ : ZMod (d * g)) *
              ((s₁ : ZMod (d * g)) * (s₂ : ZMod (d * g)))⁻¹) *
            ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * p.1) ∧
                (n : ZMod (d * g)) = (a d p.1 : ZMod (d * g)) * (t : ZMod (d * g))),
              β n₁ * type2PhaseS1 d g s₁ s₂ n₁ (a d p.1) p.2
        have hsum_P : (∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g),
              ∑ h ∈ ((Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).filter (fun h : ℤ =>
                if hcop : (r₁ / g).Coprime s₂ then
                  ((h : ZMod s₂) * (↑(ZMod.unitOfCoprime (r₁ / g) hcop)⁻¹ : ZMod s₂)) *
                    (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂) = c_mod
                else False), term (r₁, h)) = ∑ p ∈ P, term p := by
          conv_rhs => dsimp only [P]; rw [Finset.sum_filter, Finset.sum_product]
          refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_filter _ _
        rw [hsum_P]
        -- Bound `P.card ≤ 4 * H_G` via `card_sh_cong_le` with `c₀ := c_mod * (d * g) * a₂⁻¹`!
        set c₀ : ZMod s₂ := c_mod * ((d * g : ℕ) : ZMod s₂) * (a d r₂ : ZMod s₂)⁻¹
        have hP_card : (P.card : ℝ) ≤ 4 * (H_G : ℝ) := by
          have hinj : ∀ p₁ ∈ P, ∀ p₂ ∈ P, (p₁.1 / g, p₁.2) = (p₂.1 / g, p₂.2) → p₁ = p₂ := by
            intro p₁ hp₁ p₂ hp₂ heq
            have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₁).1).1).2
            have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₂).1).1).2
            have hd1 : g ∣ p₁.1 := h1 ▸ Nat.gcd_dvd_left p₁.1 r₂
            have hd2 : g ∣ p₂.1 := h2 ▸ Nat.gcd_dvd_left p₂.1 r₂
            have hfst : p₁.1 / g = p₂.1 / g := (Prod.mk.inj heq).1
            have hsnd : p₁.2 = p₂.2 := (Prod.mk.inj heq).2
            ext
            · rw [← Nat.mul_div_cancel' hd1, ← Nat.mul_div_cancel' hd2, hfst]
            · exact hsnd
          have hsub : P.image (fun p : ℕ × ℤ => (p.1 / g, p.2)) ⊆
              (Finset.Icc 1 (2 * s₂) ×ˢ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).filter
                (fun sh : ℕ × ℤ => c₀ * (sh.1 : ZMod s₂) = (sh.2 : ZMod s₂)) := by
            intro sh hsh
            obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hsh
            obtain ⟨hpProd, hpCong⟩ := Finset.mem_filter.mp hp
            obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hpProd
            obtain ⟨hr1m, hgcd1⟩ := Finset.mem_filter.mp hp1
            obtain ⟨hr1I, _, _⟩ := Finset.mem_filter.mp (hRsub d hd hr1m)
            have hr1_bounds := Finset.mem_Icc.mp hr1I
            have hgr1 : g ∣ p.1 := hgcd1 ▸ Nat.gcd_dvd_left p.1 r₂
            have hgs1 : g * (p.1 / g) = p.1 := Nat.mul_div_cancel' hgr1
            have hs1_1 : 1 ≤ p.1 / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgr1) hg1
            have hs1_le : p.1 / g ≤ 2 * s₂ := by
              have hr2_ge : R ≤ r₂ := (Finset.mem_Icc.mp hr2I).1
              nlinarith only [hgs1, hgs2, hr1_bounds.2, hr2_ge, hg1]
            refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hs1_1, hs1_le⟩, hp2⟩, ?_⟩
            by_cases hcop : (p.1 / g).Coprime s₂
            · rw [dite_eq_left hcop] at hpCong
              have hdg_inv : ((d * g : ℕ) : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂) = 1 := by
                simpa [ZMod.coe_unitOfCoprime] using congrArg Units.val (Units.mul_inv (ZMod.unitOfCoprime (d * g) hdg_s2))
              have hs1_inv : ((p.1 / g : ℕ) : ZMod s₂) * (↑(ZMod.unitOfCoprime (p.1 / g) hcop)⁻¹ : ZMod s₂) = 1 := by
                simpa [ZMod.coe_unitOfCoprime] using congrArg Units.val (Units.mul_inv (ZMod.unitOfCoprime (p.1 / g) hcop))
              have ha2_inv : (a d r₂ : ZMod s₂) * (a d r₂ : ZMod s₂)⁻¹ = 1 := ZMod.mul_inv_of_unit _ ha2U_s2
              dsimp only [c₀]
              rw [← hpCong]
              calc ((p.2 : ZMod s₂) * (↑(ZMod.unitOfCoprime (p.1 / g) hcop)⁻¹ : ZMod s₂) *
                      (a d r₂ : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂)) *
                    ((d * g : ℕ) : ZMod s₂) * (a d r₂ : ZMod s₂)⁻¹ * ((p.1 / g : ℕ) : ZMod s₂)
                  = (p.2 : ZMod s₂) *
                      (((p.1 / g : ℕ) : ZMod s₂) * (↑(ZMod.unitOfCoprime (p.1 / g) hcop)⁻¹ : ZMod s₂)) *
                      ((a d r₂ : ZMod s₂) * (a d r₂ : ZMod s₂)⁻¹) *
                      (((d * g : ℕ) : ZMod s₂) * (↑(ZMod.unitOfCoprime (d * g) hdg_s2)⁻¹ : ZMod s₂)) := by ring
                _ = (p.2 : ZMod s₂) := by rw [hs1_inv, ha2_inv, hdg_inv, mul_one, mul_one, mul_one]
            · rw [dite_eq_right hcop] at hpCong; exact False.elim hpCong
          have hc_le : P.card ≤ ((Finset.Icc 1 (2 * s₂) ×ˢ
              (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0)).filter
              (fun sh : ℕ × ℤ => c₀ * (sh.1 : ZMod s₂) = (sh.2 : ZMod s₂))).card := by
            rw [← Finset.card_image_of_injOn (fun p₁ hp₁ p₂ hp₂ h => hinj p₁ hp₁ p₂ hp₂ h)]
            exact Finset.card_le_card hsub
          exact (by exact_mod_cast hc_le : (P.card : ℝ) ≤ _).trans (card_sh_cong_le hs2 hHG hHG_lt_s2 c₀)
        have hcs := sq_sum_le_card_mul_sum_sq (s := P) (f := fun p => ‖term p‖)
        have hnorm_cs : ‖∑ p ∈ P, term p‖ ^ 2 ≤ (P.card : ℝ) * ∑ p ∈ P, ‖term p‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hcs
        have hterm_le : ∀ p ∈ P, ‖term p‖ ^ 2 ≤
            C0 ^ 2 * ((1 / ((p.1 / g : ℕ) : ℝ) ^ 2) *
              ‖∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * p.1) ∧
                  (n : ZMod (d * g)) = (a d p.1 : ZMod (d * g)) * (t : ZMod (d * g))),
                β n₁ * type2PhaseS1 d g (p.1 / g) s₂ n₁ (a d p.1) p.2‖ ^ 2) := by
          intro p hp
          have hr1m := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1).1
          dsimp only [term]
          simp only [norm_mul, Complex.norm_real, norm_stdAddChar, mul_one,
            Real.norm_of_nonneg (by positivity : 0 ≤ 1 / ((p.1 / g : ℕ) : ℝ))]
          have h1 : ‖c d p.1‖ * (1 / ((p.1 / g : ℕ) : ℝ)) *
              ‖𝓕 (dispPhiS : ℝ → ℂ) ((p.2 : ℝ) * M / ((d * g * (p.1 / g) * s₂ : ℕ) : ℝ))‖ ≤
              C0 * (1 / ((p.1 / g : ℕ) : ℝ)) := by
            have hc1 : ‖c d p.1‖ ≤ 1 := (hac d hd p.1 hr1m).2
            have hF1 : ‖𝓕 (dispPhiS : ℝ → ℂ) ((p.2 : ℝ) * M / ((d * g * (p.1 / g) * s₂ : ℕ) : ℝ))‖ ≤ C0 := hF_bd _
            calc ‖c d p.1‖ * (1 / ((p.1 / g : ℕ) : ℝ)) *
                  ‖𝓕 (dispPhiS : ℝ → ℂ) ((p.2 : ℝ) * M / ((d * g * (p.1 / g) * s₂ : ℕ) : ℝ))‖
                ≤ 1 * (1 / ((p.1 / g : ℕ) : ℝ)) * C0 :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hc1 (by positivity)) hF1 (norm_nonneg _) (by positivity)
              _ = C0 * (1 / ((p.1 / g : ℕ) : ℝ)) := by ring
          calc (‖c d p.1‖ * (1 / ((p.1 / g : ℕ) : ℝ)) *
                ‖𝓕 (dispPhiS : ℝ → ℂ) ((p.2 : ℝ) * M / ((d * g * (p.1 / g) * s₂ : ℕ) : ℝ))‖ *
                ‖∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * p.1) ∧
                    (n : ZMod (d * g)) = (a d p.1 : ZMod (d * g)) * (t : ZMod (d * g))),
                  β n₁ * type2PhaseS1 d g (p.1 / g) s₂ n₁ (a d p.1) p.2‖) ^ 2
              ≤ (C0 * (1 / ((p.1 / g : ℕ) : ℝ)) *
                ‖∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * p.1) ∧
                    (n : ZMod (d * g)) = (a d p.1 : ZMod (d * g)) * (t : ZMod (d * g))),
                  β n₁ * type2PhaseS1 d g (p.1 / g) s₂ n₁ (a d p.1) p.2‖) ^ 2 :=
                pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) 2
            _ = _ := by ring
        calc ‖∑ p ∈ P, term p‖ ^ 2
            ≤ (P.card : ℝ) * ∑ p ∈ P, ‖term p‖ ^ 2 := hnorm_cs
          _ ≤ (4 * (H_G : ℝ)) * (C0 ^ 2 * ∑ p ∈ P,
                (1 / ((p.1 / g : ℕ) : ℝ) ^ 2) *
                  ‖∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * p.1) ∧
                      (n : ZMod (d * g)) = (a d p.1 : ZMod (d * g)) * (t : ZMod (d * g))),
                    β n₁ * type2PhaseS1 d g (p.1 / g) s₂ n₁ (a d p.1) p.2‖ ^ 2) := by
              refine mul_le_mul hP_card ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
              rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_le
          _ = 4 * C0 ^ 2 * (H_G : ℝ) * ∑ p ∈ P,
                (1 / ((p.1 / g : ℕ) : ℝ) ^ 2) *
                  ‖∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * p.1) ∧
                      (n : ZMod (d * g)) = (a d p.1 : ZMod (d * g)) * (t : ZMod (d * g))),
                    β n₁ * type2PhaseS1 d g (p.1 / g) s₂ n₁ (a d p.1) p.2‖ ^ 2 := by ring
          _ = _ := by
              congr 1; dsimp only [P]
              rw [Finset.sum_filter, Finset.sum_product]
              refine Finset.sum_congr rfl fun r₁ _ => ?_
              conv_rhs => rw [Finset.sum_filter, Finset.mul_sum]
              refine Finset.sum_congr rfl fun h _ => by split_ifs <;> ring
      -- Sum `hper_c` over `c_mod : ZMod s₂` to eliminate the `c_mod` filter!
      refine (Finset.sum_le_sum fun c_mod _ => hper_c c_mod).trans_eq ?_
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r₁ hr₁ => ?_
      obtain ⟨hr1m, hgcd1⟩ := Finset.mem_filter.mp hr₁
      obtain ⟨hr1I, hsq1, hdr1⟩ := Finset.mem_filter.mp (hRsub d hd hr1m)
      have hdec1 := coprime_sqf_decomp hd1 (by have := (Finset.mem_Icc.mp hr1I).1; omega) hr2_pos hsq1 hsq2 hdr1 hdr2
      have hs1_s2 : (r₁ / g).Coprime s₂ := by simpa only [s₂, ← hgcd1] using hdec1.2.2.2.2.2.2.2.1
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [dite_eq_left hs1_s2, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ => by simp
    -- Step 4: Combine `hdrop_parseval` + `hcs_t`, sum over `t`, and bound `∑_{1 ≤ |h| ≤ H_G}` by Fejér kernel!
    have hsum_t : (∑ t : (ZMod (d * g))ˣ, ∑ b : (ZMod s₂)ˣ, ‖F t (↑b⁻¹ : ZMod s₂)‖ ^ 2) ≤
        (s₂ : ℝ) * (4 * C0 ^ 2 * (H_G : ℝ)) *
          ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g),
            (1 / ((r₁ / g : ℕ) : ℝ) ^ 2) *
              ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁) ∧
                    ((d * g : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₁' : ℤ))),
                  if h1 : 1 ≤ r₁ / g then
                    let s₁ := r₁ / g
                    let : NeZero s₁ := ⟨by omega⟩
                    2 * fejerZMod (2 * H_G)
                      ((a d r₁ : ZMod s₁) * ((n₁ : ZMod s₁)⁻¹ - (n₁' : ZMod s₁)⁻¹) *
                        ((d * g : ℕ) : ZMod s₁)⁻¹ * (s₂ : ZMod s₁)⁻¹)
                  else 0 := by
      have h1 : (∑ t : (ZMod (d * g))ˣ, ∑ b : (ZMod s₂)ˣ, ‖F t (↑b⁻¹ : ZMod s₂)‖ ^ 2) ≤
          (s₂ : ℝ) * (4 * C0 ^ 2 * (H_G : ℝ)) *
            ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g),
              (1 / ((r₁ / g : ℕ) : ℝ) ^ 2) *
                ∑ t : (ZMod (d * g))ˣ,
                  ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                    ‖∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁) ∧
                        (n : ZMod (d * g)) = (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g))),
                      β n₁ * type2PhaseS1 d g (r₁ / g) s₂ n₁ (a d r₁) h‖ ^ 2 := by
        calc _ ≤ ∑ t : (ZMod (d * g))ˣ, (s₂ : ℝ) * (4 * C0 ^ 2 * (H_G : ℝ) *
                  ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g),
                    (1 / ((r₁ / g : ℕ) : ℝ) ^ 2) *
                      ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                        ‖∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁) ∧
                            (n : ZMod (d * g)) = (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g))),
                          β n₁ * type2PhaseS1 d g (r₁ / g) s₂ n₁ (a d r₁) h‖ ^ 2) :=
              Finset.sum_le_sum fun t _ => (hdrop_parseval t).trans (mul_le_mul_of_nonneg_left (hcs_t t) (by positivity))
          _ = (s₂ : ℝ) * (4 * C0 ^ 2 * (H_G : ℝ)) *
                ∑ t : (ZMod (d * g))ˣ, ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g),
                  (1 / ((r₁ / g : ℕ) : ℝ) ^ 2) *
                    ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                      ‖∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁) ∧
                          (n : ZMod (d * g)) = (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g))),
                        β n₁ * type2PhaseS1 d g (r₁ / g) s₂ n₁ (a d r₁) h‖ ^ 2 := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          _ = _ := by
              congr 1; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun r₁ _ => (Finset.mul_sum _ _ _).symm
      refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r₁ hr₁ =>
        mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity))
      obtain ⟨hr1m, hgcd1⟩ := Finset.mem_filter.mp hr₁
      obtain ⟨hr1I, hsq1, hdr1⟩ := Finset.mem_filter.mp (hRsub d hd hr1m)
      have hdec1 := coprime_sqf_decomp hd1 (by have := (Finset.mem_Icc.mp hr1I).1; omega) hr2_pos hsq1 hsq2 hdr1 hdr2
      set s₁ := r₁ / g
      have hs1_pos : 1 ≤ s₁ := by simpa only [s₁, ← hgcd1] using hdec1.2.1
      have hdg_s1 : (d * g).Coprime s₁ := by simpa only [s₁, ← hgcd1] using hdec1.2.2.2.2.2.1
      have hs1_s2 : s₁.Coprime s₂ := by simpa only [s₁, s₂, ← hgcd1] using hdec1.2.2.2.2.2.2.2.1
      let : NeZero s₁ := ⟨by omega⟩
      have hfejer_t : ∀ t : (ZMod (d * g))ˣ,
          (∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
            ‖∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁) ∧
                (n : ZMod (d * g)) = (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g))),
              β n₁ * type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h‖ ^ 2) ≤
          ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁) ∧
              (n : ZMod (d * g)) = (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g))),
            ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁) ∧
                (n₁' : ZMod (d * g)) = (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g))),
              2 * fejerZMod (2 * H_G)
                ((a d r₁ : ZMod s₁) * ((n₁ : ZMod s₁)⁻¹ - (n₁' : ZMod s₁)⁻¹) *
                  ((d * g : ℕ) : ZMod s₁)⁻¹ * (s₂ : ZMod s₁)⁻¹) := by
        intro t
        set S_t := N_set.filter (fun n : ℕ => n.Coprime (d * r₁) ∧
            (n : ZMod (d * g)) = (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g)))
        -- Bound `1 ≤ 2 * (1 - |h| / (2 H_G))` on `1 ≤ |h| ≤ H_G`, extend to `|h| ≤ 2 H_G`, expand!
        have hstep_w : (∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
              ‖∑ n₁ ∈ S_t, β n₁ * type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h‖ ^ 2) ≤
            ∑ h ∈ Finset.Icc (-(2 * H_G : ℕ) : ℤ) (2 * H_G : ℕ),
              2 * (1 - (h.natAbs : ℝ) / ((2 * H_G : ℕ) : ℝ)) *
                ‖∑ n₁ ∈ S_t, β n₁ * type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h‖ ^ 2 := by
          have hsub : (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0) ⊆
              Finset.Icc (-(2 * H_G : ℕ) : ℤ) (2 * H_G : ℕ) := fun h hh => by
            have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          calc _ ≤ ∑ h ∈ (Finset.Icc (-(H_G : ℤ)) (H_G : ℤ)).filter (· ≠ 0),
                  2 * (1 - (h.natAbs : ℝ) / ((2 * H_G : ℕ) : ℝ)) *
                    ‖∑ n₁ ∈ S_t, β n₁ * type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h‖ ^ 2 := by
                refine Finset.sum_le_sum fun h hh => ?_
                have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hh).1
                have hle : (h.natAbs : ℝ) ≤ (H_G : ℝ) := by exact_mod_cast (by omega : h.natAbs ≤ H_G)
                have h2HG : (0 : ℝ) < ((2 * H_G : ℕ) : ℝ) := by positivity
                have hw1 : 1 ≤ 2 * (1 - (h.natAbs : ℝ) / ((2 * H_G : ℕ) : ℝ)) := by
                  have : (h.natAbs : ℝ) / ((2 * H_G : ℕ) : ℝ) ≤ 1 / 2 := by
                    rw [div_le_div_iff₀ h2HG two_pos]; push_cast; linarith
                  linarith
                simpa using mul_le_mul_of_nonneg_right hw1 (sq_nonneg _)
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun h hh _ => by
                have hI := Finset.mem_Icc.mp hh
                have hle : (h.natAbs : ℝ) ≤ ((2 * H_G : ℕ) : ℝ) := by exact_mod_cast (by omega : h.natAbs ≤ 2 * H_G)
                have h2HG : (0 : ℝ) < ((2 * H_G : ℕ) : ℝ) := by positivity
                have h1 : (h.natAbs : ℝ) / ((2 * H_G : ℕ) : ℝ) ≤ 1 := (div_le_one h2HG).mpr hle
                exact mul_nonneg (by linarith) (sq_nonneg _)
        -- Rewrite the Fejér-weighted sum as `∑ n₁, ∑ n₁', β n₁ * conj (β n₁') * 2 * fejerZMod (2 H_G) (...)`!
        have hexp_C : (((∑ h ∈ Finset.Icc (-(2 * H_G : ℕ) : ℤ) (2 * H_G : ℕ),
              2 * (1 - (h.natAbs : ℝ) / ((2 * H_G : ℕ) : ℝ)) *
                ‖∑ n₁ ∈ S_t, β n₁ * type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h‖ ^ 2 : ℝ) : ℂ)) =
            ∑ n₁ ∈ S_t, ∑ n₁' ∈ S_t,
              β n₁ * starRingEnd ℂ (β n₁') *
                ((2 * fejerZMod (2 * H_G)
                  ((a d r₁ : ZMod s₁) * ((n₁ : ZMod s₁)⁻¹ - (n₁' : ZMod s₁)⁻¹) *
                    ((d * g : ℕ) : ZMod s₁)⁻¹ * (s₂ : ZMod s₁)⁻¹) : ℝ) : ℂ) := by
          rw [Complex.ofReal_sum]
          have h1 : ∀ h ∈ Finset.Icc (-(2 * H_G : ℕ) : ℤ) (2 * H_G : ℕ),
              (((2 * (1 - (h.natAbs : ℝ) / ((2 * H_G : ℕ) : ℝ)) *
                ‖∑ n₁ ∈ S_t, β n₁ * type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h‖ ^ 2 : ℝ) : ℂ)) =
              ∑ n₁ ∈ S_t, ∑ n₁' ∈ S_t,
                β n₁ * starRingEnd ℂ (β n₁') *
                  (2 * (((1 - (h.natAbs : ℝ) / ((2 * H_G : ℕ) : ℝ) : ℝ) : ℂ)) *
                    ZMod.stdAddChar ((h : ZMod s₁) *
                      ((a d r₁ : ZMod s₁) * ((n₁ : ZMod s₁)⁻¹ - (n₁' : ZMod s₁)⁻¹) *
                        ((d * g : ℕ) : ZMod s₁)⁻¹ * (s₂ : ZMod s₁)⁻¹))) := fun h _ => by
            rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
              map_sum, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n₁' hn₁' => ?_
            have hph : ∀ n ∈ S_t, type2PhaseS1 d g s₁ s₂ n (a d r₁) h =
                ZMod.stdAddChar ((h : ZMod s₁) * (a d r₁ : ZMod s₁) * (n : ZMod s₁)⁻¹ *
                  ((d * g : ℕ) : ZMod s₁)⁻¹ * (s₂ : ZMod s₁)⁻¹) := fun n hn => by
              have hnc : n.Coprime (d * r₁) := (Finset.mem_filter.mp hn).2.1
              have hgs1 : g * s₁ = r₁ := by simpa only [s₁, ← hgcd1] using hdec1.2.2.2.1
              have hns1 : n.Coprime s₁ := hnc.coprime_dvd_right ⟨d * g, by rw [← hgs1]; ring⟩
              have hcop_n : 1 ≤ s₁ ∧ (n * (d * g) * s₂).Coprime s₁ :=
                ⟨hs1_pos, (hns1.mul_left hdg_s1).mul_left hs1_s2.symm⟩
              unfold type2PhaseS1; rw [dite_eq_left hcop_n]; congr 1
              have hU_all : IsUnit ((n * (d * g) * s₂ : ℕ) : ZMod s₁) :=
                (ZMod.isUnit_iff_coprime _ _).mpr hcop_n.2
              have hU_n : IsUnit (n : ZMod s₁) := (ZMod.isUnit_iff_coprime _ _).mpr hns1
              have hU_dg : IsUnit ((d * g : ℕ) : ZMod s₁) := (ZMod.isUnit_iff_coprime _ _).mpr hdg_s1
              have hU_s2 : IsUnit (s₂ : ZMod s₁) := (ZMod.isUnit_iff_coprime _ _).mpr hs1_s2.symm
              have hinv_eq : (↑(ZMod.unitOfCoprime (n * (d * g) * s₂) hcop_n.2)⁻¹ : ZMod s₁) =
                  (n : ZMod s₁)⁻¹ * ((d * g : ℕ) : ZMod s₁)⁻¹ * (s₂ : ZMod s₁)⁻¹ := by
                apply hU_all.mul_left_cancel
                have hL1 : ((n * (d * g) * s₂ : ℕ) : ZMod s₁) *
                    (↑(ZMod.unitOfCoprime (n * (d * g) * s₂) hcop_n.2)⁻¹ : ZMod s₁) = 1 := by
                  simpa [ZMod.coe_unitOfCoprime] using congrArg Units.val (Units.mul_inv (ZMod.unitOfCoprime (n * (d * g) * s₂) hcop_n.2))
                rw [hL1]
                calc (1 : ZMod s₁) = ((n : ZMod s₁) * (n : ZMod s₁)⁻¹) *
                      (((d * g : ℕ) : ZMod s₁) * ((d * g : ℕ) : ZMod s₁)⁻¹) *
                      ((s₂ : ZMod s₁) * (s₂ : ZMod s₁)⁻¹) := by
                      rw [ZMod.mul_inv_of_unit _ hU_n, ZMod.mul_inv_of_unit _ hU_dg,
                        ZMod.mul_inv_of_unit _ hU_s2, mul_one, mul_one]
                  _ = _ := by push_cast; ring
              rw [hinv_eq]; ring
            rw [hph n₁ hn₁, hph n₁' hn₁', (starRingEnd ℂ).map_mul, conj_stdAddChar]
            have hadd : ZMod.stdAddChar ((h : ZMod s₁) * (a d r₁ : ZMod s₁) * (n₁ : ZMod s₁)⁻¹ *
                  ((d * g : ℕ) : ZMod s₁)⁻¹ * (s₂ : ZMod s₁)⁻¹) *
                ZMod.stdAddChar (-((h : ZMod s₁) * (a d r₁ : ZMod s₁) * (n₁' : ZMod s₁)⁻¹ *
                  ((d * g : ℕ) : ZMod s₁)⁻¹ * (s₂ : ZMod s₁)⁻¹)) =
                ZMod.stdAddChar ((h : ZMod s₁) *
                  ((a d r₁ : ZMod s₁) * ((n₁ : ZMod s₁)⁻¹ - (n₁' : ZMod s₁)⁻¹) *
                    ((d * g : ℕ) : ZMod s₁)⁻¹ * (s₂ : ZMod s₁)⁻¹)) := by
              rw [← AddChar.map_add_eq_mul]; congr 1; ring
            rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
            calc _ = 2 * (((1 - (h.natAbs : ℝ) / ((2 * H_G : ℕ) : ℝ) : ℝ) : ℂ)) *
                  (β n₁ * starRingEnd ℂ (β n₁')) *
                  (ZMod.stdAddChar ((h : ZMod s₁) * (a d r₁ : ZMod s₁) * (n₁ : ZMod s₁)⁻¹ *
                    ((d * g : ℕ) : ZMod s₁)⁻¹ * (s₂ : ZMod s₁)⁻¹) *
                   ZMod.stdAddChar (-((h : ZMod s₁) * (a d r₁ : ZMod s₁) * (n₁' : ZMod s₁)⁻¹ *
                    ((d * g : ℕ) : ZMod s₁)⁻¹ * (s₂ : ZMod s₁)⁻¹))) := by ring
              _ = _ := by rw [hadd]; ring
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun n₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n₁' _ => ?_
          rw [Complex.ofReal_mul, Complex.ofReal_ofNat, fejerZMod_eq_complex_sum (by omega : 1 ≤ 2 * H_G)]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun h _ => by ring
        have hnn_L : 0 ≤ ∑ h ∈ Finset.Icc (-(2 * H_G : ℕ) : ℤ) (2 * H_G : ℕ),
            2 * (1 - (h.natAbs : ℝ) / ((2 * H_G : ℕ) : ℝ)) *
              ‖∑ n₁ ∈ S_t, β n₁ * type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h‖ ^ 2 :=
          Finset.sum_nonneg fun h hh => by
            have hI := Finset.mem_Icc.mp hh
            have hle : (h.natAbs : ℝ) ≤ ((2 * H_G : ℕ) : ℝ) := by exact_mod_cast (by omega : h.natAbs ≤ 2 * H_G)
            have h2HG : (0 : ℝ) < ((2 * H_G : ℕ) : ℝ) := by positivity
            have h1 : (h.natAbs : ℝ) / ((2 * H_G : ℕ) : ℝ) ≤ 1 := (div_le_one h2HG).mpr hle
            exact mul_nonneg (by linarith) (sq_nonneg _)
        refine hstep_w.trans ?_
        have hnorm_eq : (∑ h ∈ Finset.Icc (-(2 * H_G : ℕ) : ℤ) (2 * H_G : ℕ),
              2 * (1 - (h.natAbs : ℝ) / ((2 * H_G : ℕ) : ℝ)) *
                ‖∑ n₁ ∈ S_t, β n₁ * type2PhaseS1 d g s₁ s₂ n₁ (a d r₁) h‖ ^ 2) =
            ‖∑ n₁ ∈ S_t, ∑ n₁' ∈ S_t,
              β n₁ * starRingEnd ℂ (β n₁') *
                ((2 * fejerZMod (2 * H_G)
                  ((a d r₁ : ZMod s₁) * ((n₁ : ZMod s₁)⁻¹ - (n₁' : ZMod s₁)⁻¹) *
                    ((d * g : ℕ) : ZMod s₁)⁻¹ * (s₂ : ZMod s₁)⁻¹) : ℝ) : ℂ)‖ := by
          rw [← hexp_C, Complex.norm_real, Real.norm_of_nonneg hnn_L]
        rw [hnorm_eq]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁ hn₁ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun n₁' hn₁' => ?_))
        rw [norm_mul, norm_mul, starRingEnd_apply, norm_star, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg two_pos.le (fejerZMod_nonneg _ _))]
        have hβ12 : ‖β n₁‖ * ‖β n₁'‖ ≤ 1 :=
          (mul_le_mul (hNset n₁ (Finset.mem_filter.mp hn₁).1).2.2
            (hNset n₁' (Finset.mem_filter.mp hn₁').1).2.2 (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
        exact (mul_le_mul_of_nonneg_right hβ12 (mul_nonneg two_pos.le (fejerZMod_nonneg _ _))).trans_eq (one_mul _)
      refine (Finset.sum_le_sum fun t _ => hfejer_t t).trans_eq ?_
      -- Collapse `∑ t : (ZMod (d * g))ˣ` over `(n₁, n₁')` back into `n₁ ≡ n₁' (mod d * g)`!
      have ha1_cop : (a d r₁).natAbs.Coprime (d * g) :=
        (hac d hd r₁ hr1m).1.coprime_dvd_right (Nat.mul_dvd_mul_left d (hgcd1 ▸ Nat.gcd_dvd_left r₁ r₂))
      have ha1U : IsUnit (a d r₁ : ZMod (d * g)) := isUnit_intCast_zmod_of_coprime ha1_cop.symm
      have hmaps_t : ∀ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
          (if hc : n₁.Coprime (d * g) then ZMod.unitOfCoprime n₁ hc * ha1U.unit⁻¹ else 1) ∈
            (Finset.univ : Finset (ZMod (d * g))ˣ) := fun _ _ => Finset.mem_univ _
      rw [← Finset.sum_fiberwise_of_maps_to hmaps_t]
      refine Finset.sum_congr rfl fun t _ => ?_
      have hset1 : (N_set.filter (fun n : ℕ => n.Coprime (d * r₁))).filter
            (fun n₁ => (if hc : n₁.Coprime (d * g) then ZMod.unitOfCoprime n₁ hc * ha1U.unit⁻¹ else 1) = t) =
          N_set.filter (fun n : ℕ => n.Coprime (d * r₁) ∧
            (n : ZMod (d * g)) = (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g))) := by
        ext n₁; simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hnN, hnc⟩, hteq⟩
          have hndg : n₁.Coprime (d * g) := hnc.coprime_dvd_right (Nat.mul_dvd_mul_left d (hgcd1 ▸ Nat.gcd_dvd_left r₁ r₂))
          rw [dite_eq_left hndg] at hteq
          refine ⟨hnN, hnc, ?_⟩
          have h1 := congrArg (fun u : (ZMod (d * g))ˣ => (a d r₁ : ZMod (d * g)) * (u : ZMod (d * g))) hteq
          rw [Units.val_mul, ZMod.coe_unitOfCoprime] at h1
          have ha_inv : (a d r₁ : ZMod (d * g)) * (↑ha1U.unit⁻¹ : ZMod (d * g)) = 1 := by
            simpa using congrArg Units.val (Units.mul_inv ha1U.unit)
          calc (n₁ : ZMod (d * g)) = (n₁ : ZMod (d * g)) * ((a d r₁ : ZMod (d * g)) * (↑ha1U.unit⁻¹ : ZMod (d * g))) := by
                rw [ha_inv, mul_one]
            _ = (a d r₁ : ZMod (d * g)) * ((n₁ : ZMod (d * g)) * (↑ha1U.unit⁻¹ : ZMod (d * g))) := by ring
            _ = (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g)) := h1
        · rintro ⟨hnN, hnc, hnt⟩
          have hndg : n₁.Coprime (d * g) := hnc.coprime_dvd_right (Nat.mul_dvd_mul_left d (hgcd1 ▸ Nat.gcd_dvd_left r₁ r₂))
          refine ⟨⟨hnN, hnc⟩, ?_⟩
          rw [dite_eq_left hndg]; ext; simp only [Units.val_mul, ZMod.coe_unitOfCoprime, hnt]
          have ha_inv : (a d r₁ : ZMod (d * g)) * (↑ha1U.unit⁻¹ : ZMod (d * g)) = 1 := by
            simpa using congrArg Units.val (Units.mul_inv ha1U.unit)
          calc (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g)) * (↑ha1U.unit⁻¹ : ZMod (d * g))
              = (a d r₁ : ZMod (d * g)) * (↑ha1U.unit⁻¹ : ZMod (d * g)) * (t : ZMod (d * g)) := by ring
            _ = (t : ZMod (d * g)) := by rw [ha_inv, one_mul]
      rw [hset1]
      refine Finset.sum_congr rfl fun n₁ hn₁ => ?_
      have hnt := (Finset.mem_filter.mp hn₁).2.2
      have hset2 : N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁) ∧
            (n₁' : ZMod (d * g)) = (a d r₁ : ZMod (d * g)) * (t : ZMod (d * g))) =
          N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁) ∧
            ((d * g : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₁' : ℤ))) := by
        ext n₁'; simp only [Finset.mem_filter]
        refine and_congr_right fun _ => and_congr_right fun _ => ?_
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
        rw [sub_eq_zero, hnt, eq_comm]
      rw [hset2]
      refine Finset.sum_congr rfl fun n₁' _ => by rw [dite_eq_left hs1_pos]
    -- Assemble `hsum_t` with `N / (d * g * s₂) * I0`: `s₂` cancels out!
    have hs2_posR : (0 : ℝ) < (s₂ : ℝ) := Nat.cast_pos.mpr hs2
    have hdg_posR : (0 : ℝ) < ((d * g : ℕ) : ℝ) := Nat.cast_pos.mpr hdg1
    have hcancel : (N / ((d * g * s₂ : ℕ) : ℝ)) * I0 * ((s₂ : ℝ) * (4 * C0 ^ 2 * (H_G : ℝ))) ≤
        4 * C0 ^ 3 * (H_G : ℝ) * N / ((d * g : ℕ) : ℝ) := by
      have hcast : ((d * g * s₂ : ℕ) : ℝ) = ((d * g : ℕ) : ℝ) * (s₂ : ℝ) := by push_cast; ring
      rw [hcast]
      have h1 : (N / (((d * g : ℕ) : ℝ) * (s₂ : ℝ))) * I0 * ((s₂ : ℝ) * (4 * C0 ^ 2 * (H_G : ℝ))) =
          I0 * (4 * C0 ^ 2 * (H_G : ℝ) * N / ((d * g : ℕ) : ℝ)) := by
        field_simp [hs2_posR.ne', hdg_posR.ne']
      rw [h1]
      calc I0 * (4 * C0 ^ 2 * (H_G : ℝ) * N / ((d * g : ℕ) : ℝ))
          ≤ C0 * (4 * C0 ^ 2 * (H_G : ℝ) * N / ((d * g : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hI0_le (by positivity)
        _ = 4 * C0 ^ 3 * (H_G : ℝ) * N / ((d * g : ℕ) : ℝ) := by ring
    set RHS_sum : ℝ := ∑ r₁ ∈ (R_set d).filter (fun r₁ : ℕ => Nat.gcd r₁ r₂ = g),
        (1 / ((r₁ / g : ℕ) : ℝ) ^ 2) *
          ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
            ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁) ∧
                ((d * g : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₁' : ℤ))),
              if h1 : 1 ≤ r₁ / g then
                let s₁ := r₁ / g
                let : NeZero s₁ := ⟨by omega⟩
                2 * fejerZMod (2 * H_G)
                  ((a d r₁ : ZMod s₁) * ((n₁ : ZMod s₁)⁻¹ - (n₁' : ZMod s₁)⁻¹) *
                    ((d * g : ℕ) : ZMod s₁)⁻¹ * (s₂ : ZMod s₁)⁻¹)
              else 0
    have hRHS_nn : 0 ≤ RHS_sum := Finset.sum_nonneg fun r₁ _ => mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
        split_ifs with h1
        · let : NeZero (r₁ / g) := ⟨by omega⟩
          exact mul_nonneg two_pos.le (fejerZMod_nonneg _ _)
        · exact le_rfl)
    calc (N / ((d * g * s₂ : ℕ) : ℝ)) * I0 * (∑ t : (ZMod (d * g))ˣ, ∑ b : (ZMod s₂)ˣ, ‖F t (↑b⁻¹ : ZMod s₂)‖ ^ 2)
        ≤ (N / ((d * g * s₂ : ℕ) : ℝ)) * I0 * ((s₂ : ℝ) * (4 * C0 ^ 2 * (H_G : ℝ)) * RHS_sum) :=
          mul_le_mul_of_nonneg_left hsum_t (by positivity)
      _ = ((N / ((d * g * s₂ : ℕ) : ℝ)) * I0 * ((s₂ : ℝ) * (4 * C0 ^ 2 * (H_G : ℝ)))) * RHS_sum := by ring
      _ ≤ (4 * C0 ^ 3 * (H_G : ℝ) * N / ((d * g : ℕ) : ℝ)) * RHS_sum :=
          mul_le_mul_of_nonneg_right hcancel hRHS_nn
  -- Step 5: Sum `hinner_dgr2` over `(d, g, r₂)`, swap `r₂` INSIDE `(r₁, n₁, n₁')`, split `n₁ = n₁'` vs `n₁ ≠ n₁'`!
  unfold type2S2L0Sum
  refine (norm_sum_le _ _).trans ?_
  have hDcard : (D_set.card : ℝ) ≤ 2 * (D : ℝ) := by
    have : D_set.card ≤ 2 * D := (Finset.card_le_card hDsub).trans (by rw [Nat.card_Icc]; omega)
    exact_mod_cast this
  have hGcard : ((Finset.Ico G (2 * G)).card : ℝ) = (G : ℝ) := by
    have : (Finset.Ico G (2 * G)).card = G := by rw [Nat.card_Ico]; omega
    exact_mod_cast this
  refine (Finset.sum_le_sum (g := fun _ => 256 * C0 ^ 3 * (N ^ 2 * (H_G : ℝ) ^ 2 / (D : ℝ) +
      (H_G : ℝ) * N ^ 3 / ((D : ℝ) ^ 2 * (G : ℝ)))) fun d hd => ?_).trans ?_
  · have hdI := Finset.mem_Icc.mp (hDsub hd)
    have hd1 : 1 ≤ d := by omega
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => 256 * C0 ^ 3 * (N ^ 2 * (H_G : ℝ) ^ 2 / ((D : ℝ) * (G : ℝ)) +
        (H_G : ℝ) * N ^ 3 / ((D : ℝ) ^ 2 * (G : ℝ) ^ 2))) fun g hg => ?_).trans ?_
    · have hgI := Finset.mem_Ico.mp hg
      have hg1 : 1 ≤ g := by omega
      have hdg1 : 1 ≤ d * g := Nat.mul_pos hd1 hg1
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_sum fun r₂ hr₂ => hinner_dgr2 d hd g hg r₂ hr₂).trans ?_
      rw [← Finset.mul_sum]
      -- Swap `r₂` inside `r₁`: every pair `(r₂, r₁)` with `g ∣ r₂` and `gcd r₁ r₂ = g` has `g ∣ r₁`!
      have hswap_r12 : (∑ r₂ ∈ (R_set d).filter (fun r₂ => g ∣ r₂),
            ∑ r₁ ∈ (R_set d).filter (fun r₁ => Nat.gcd r₁ r₂ = g),
              (1 / ((r₁ / g : ℕ) : ℝ) ^ 2) *
                ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                  ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁) ∧
                      ((d * g : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₁' : ℤ))),
                    if h1 : 1 ≤ r₁ / g then
                      let s₁ := r₁ / g; let : NeZero s₁ := ⟨by omega⟩
                      2 * fejerZMod (2 * H_G)
                        ((a d r₁ : ZMod s₁) * ((n₁ : ZMod s₁)⁻¹ - (n₁' : ZMod s₁)⁻¹) *
                          ((d * g : ℕ) : ZMod s₁)⁻¹ * ((r₂ / g : ℕ) : ZMod s₁)⁻¹)
                    else 0) =
          ∑ r₁ ∈ (R_set d).filter (fun r₁ => g ∣ r₁),
            (1 / ((r₁ / g : ℕ) : ℝ) ^ 2) *
              ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁) ∧
                    ((d * g : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₁' : ℤ))),
                  ∑ r₂ ∈ (R_set d).filter (fun r₂ => Nat.gcd r₁ r₂ = g),
                    if h1 : 1 ≤ r₁ / g then
                      let s₁ := r₁ / g; let : NeZero s₁ := ⟨by omega⟩
                      2 * fejerZMod (2 * H_G)
                        ((a d r₁ : ZMod s₁) * ((n₁ : ZMod s₁)⁻¹ - (n₁' : ZMod s₁)⁻¹) *
                          ((d * g : ℕ) : ZMod s₁)⁻¹ * ((r₂ / g : ℕ) : ZMod s₁)⁻¹)
                    else 0 := by
        -- Expand both sides over `(R_set d) ×ˢ (R_set d)` filtered by `gcd r₁ r₂ = g`!
        have hL : ∀ f : ℕ → ℕ → ℝ,
            (∑ r₂ ∈ (R_set d).filter (fun r₂ => g ∣ r₂),
              ∑ r₁ ∈ (R_set d).filter (fun r₁ => Nat.gcd r₁ r₂ = g), f r₁ r₂) =
            ∑ r₁ ∈ (R_set d).filter (fun r₁ => g ∣ r₁),
              ∑ r₂ ∈ (R_set d).filter (fun r₂ => Nat.gcd r₁ r₂ = g), f r₁ r₂ := fun f => by
          have h1 : (∑ r₂ ∈ (R_set d).filter (fun r₂ => g ∣ r₂),
                ∑ r₁ ∈ (R_set d).filter (fun r₁ => Nat.gcd r₁ r₂ = g), f r₁ r₂) =
              ∑ r₂ ∈ R_set d, ∑ r₁ ∈ R_set d, if Nat.gcd r₁ r₂ = g then f r₁ r₂ else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun r₂ _ => ?_
            rw [Finset.sum_filter]
            by_cases hgr₂ : g ∣ r₂
            · rw [ite_eq_left hgr₂]
            · rw [ite_eq_right hgr₂]
              symm; refine Finset.sum_eq_zero fun r₁ _ => ?_
              have hne : Nat.gcd r₁ r₂ ≠ g := fun h => hgr₂ (h ▸ Nat.gcd_dvd_right r₁ r₂)
              rw [ite_eq_right hne]
          have h2 : (∑ r₁ ∈ (R_set d).filter (fun r₁ => g ∣ r₁),
                ∑ r₂ ∈ (R_set d).filter (fun r₂ => Nat.gcd r₁ r₂ = g), f r₁ r₂) =
              ∑ r₁ ∈ R_set d, ∑ r₂ ∈ R_set d, if Nat.gcd r₁ r₂ = g then f r₁ r₂ else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun r₁ _ => ?_
            rw [Finset.sum_filter]
            by_cases hgr₁ : g ∣ r₁
            · rw [ite_eq_left hgr₁]
            · rw [ite_eq_right hgr₁]
              symm; refine Finset.sum_eq_zero fun r₂ _ => ?_
              have hne : Nat.gcd r₁ r₂ ≠ g := fun h => hgr₁ (h ▸ Nat.gcd_dvd_left r₁ r₂)
              rw [ite_eq_right hne]
          rw [h1, h2, Finset.sum_comm]
        rw [hL]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [← Finset.mul_sum]
        refine congrArg ((1 / ((r₁ / g : ℕ) : ℝ) ^ 2) * ·) ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_comm
      rw [hswap_r12]
      -- For each `r₁ ∈ (R_set d).filter (g ∣ ·)`, bound the `(n₁, n₁', r₂)` sum by `8 N H_G (2 R / g) + 16 N^2 / (d g) * (2 s₁)`!
      have hper_r1 : ∀ r₁ ∈ (R_set d).filter (fun r₁ => g ∣ r₁),
          (1 / ((r₁ / g : ℕ) : ℝ) ^ 2) *
            (∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
              ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁) ∧
                  ((d * g : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₁' : ℤ))),
                ∑ r₂ ∈ (R_set d).filter (fun r₂ => Nat.gcd r₁ r₂ = g),
                  if h1 : 1 ≤ r₁ / g then
                    let s₁ := r₁ / g; let : NeZero s₁ := ⟨by omega⟩
                    2 * fejerZMod (2 * H_G)
                      ((a d r₁ : ZMod s₁) * ((n₁ : ZMod s₁)⁻¹ - (n₁' : ZMod s₁)⁻¹) *
                        ((d * g : ℕ) : ZMod s₁)⁻¹ * ((r₂ / g : ℕ) : ZMod s₁)⁻¹)
                  else 0) ≤
          16 * (H_G : ℝ) * N * (g : ℝ) / (R : ℝ) + 32 * N ^ 2 * (g : ℝ) / ((d * g : ℕ) : ℝ) / (R : ℝ) := by
        intro r₁ hr₁
        obtain ⟨hr1m, hgr1⟩ := Finset.mem_filter.mp hr₁
        obtain ⟨hr1I, hsq1, hdr1⟩ := Finset.mem_filter.mp (hRsub d hd hr1m)
        have hr1_bounds := Finset.mem_Icc.mp hr1I
        have hr1_pos : 1 ≤ r₁ := by omega
        set s₁ := r₁ / g
        have hgs1 : g * s₁ = r₁ := Nat.mul_div_cancel' hgr1
        have hs1_pos : 1 ≤ s₁ := Nat.div_pos (Nat.le_of_dvd hr1_pos hgr1) hg1
        let : NeZero s₁ := ⟨by omega⟩
        have hs1_posR : (0 : ℝ) < (s₁ : ℝ) := Nat.cast_pos.mpr hs1_pos
        have hgs1R : (g : ℝ) * (s₁ : ℝ) = (r₁ : ℝ) := by exact_mod_cast hgs1
        have hs1_ge : (R : ℝ) / (g : ℝ) ≤ (s₁ : ℝ) := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr hg1)]
          have : (R : ℝ) ≤ (r₁ : ℝ) := by exact_mod_cast hr1_bounds.1
          linarith only [this, hgs1R]
        have hs1_le : (s₁ : ℝ) ≤ 2 * (R : ℝ) / (g : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr hg1)]
          have : (r₁ : ℝ) ≤ 2 * (R : ℝ) := by exact_mod_cast hr1_bounds.2
          linarith only [this, hgs1R]
        -- Bound inner `r₂`-sum for each `(n₁, n₁')`:
        -- `n₁ = n₁'`: `≤ 2 * (2 H_G) * (2 s₁) = 8 H_G s₁` (since `#r₂ ≤ 2 R / g ≤ 2 s₁`!)
        -- `n₁ ≠ n₁'`: `≤ 2 * (2 s₁) = 4 s₁` by `sum_fejerZMod_over_s2_le`!
        have hr2_inj : ∀ r₂ ∈ (R_set d).filter (fun r₂ => Nat.gcd r₁ r₂ = g),
            r₂ / g ∈ (Finset.Icc 1 (2 * s₁)).filter (fun s₂ : ℕ => s₂.Coprime s₁) := by
          intro r₂ hr₂
          obtain ⟨hr2m, hgcd⟩ := Finset.mem_filter.mp hr₂
          obtain ⟨hr2I, _, _⟩ := Finset.mem_filter.mp (hRsub d hd hr2m)
          have hr2_bounds := Finset.mem_Icc.mp hr2I
          have hgr2 : g ∣ r₂ := hgcd ▸ Nat.gcd_dvd_right r₁ r₂
          have hgs2 : g * (r₂ / g) = r₂ := Nat.mul_div_cancel' hgr2
          have hs2_1 : 1 ≤ r₂ / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgr2) hg1
          have hs2_le : r₂ / g ≤ 2 * s₁ :=
            Nat.le_of_mul_le_mul_left (by nlinarith only [hgs1, hgs2, hr1_bounds.1, hr2_bounds.2]) hg1
          have hcop_s21 : (r₂ / g).Coprime s₁ := (hgcd ▸ Nat.coprime_div_gcd_div_gcd (hgcd ▸ hg1)).symm
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs2_1, hs2_le⟩, hcop_s21⟩
        have hr2_card_le : (((R_set d).filter (fun r₂ => Nat.gcd r₁ r₂ = g)).card : ℝ) ≤ 2 * (s₁ : ℝ) := by
          have hinj : Set.InjOn (fun r₂ => r₂ / g) ((R_set d).filter (fun r₂ => Nat.gcd r₁ r₂ = g)) := by
            intro x hx y hy hxy
            have hdx : g ∣ x := (Finset.mem_filter.mp hx).2 ▸ Nat.gcd_dvd_right r₁ x
            have hdy : g ∣ y := (Finset.mem_filter.mp hy).2 ▸ Nat.gcd_dvd_right r₁ y
            dsimp only at hxy
            calc x = g * (x / g) := (Nat.mul_div_cancel' hdx).symm
              _ = g * (y / g) := by rw [hxy]
              _ = y := Nat.mul_div_cancel' hdy
          have hsub : ((R_set d).filter (fun r₂ => Nat.gcd r₁ r₂ = g)).image (fun r₂ => r₂ / g) ⊆
              Finset.Icc 1 (2 * s₁) := fun s₂ hs₂ => by
            obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp hs₂
            exact (Finset.mem_filter.mp (hr2_inj r₂ hr₂)).1
          have hc : ((R_set d).filter (fun r₂ => Nat.gcd r₁ r₂ = g)).card ≤ 2 * s₁ := by
            rw [← Finset.card_image_of_injOn hinj]
            exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
          exact_mod_cast hc
        have hper_nn : ∀ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
            ∀ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁) ∧
                ((d * g : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₁' : ℤ))),
            (∑ r₂ ∈ (R_set d).filter (fun r₂ => Nat.gcd r₁ r₂ = g),
              if h1 : 1 ≤ r₁ / g then
                let s₁ := r₁ / g; let : NeZero s₁ := ⟨by omega⟩
                2 * fejerZMod (2 * H_G)
                  ((a d r₁ : ZMod s₁) * ((n₁ : ZMod s₁)⁻¹ - (n₁' : ZMod s₁)⁻¹) *
                    ((d * g : ℕ) : ZMod s₁)⁻¹ * ((r₂ / g : ℕ) : ZMod s₁)⁻¹)
              else 0) ≤
            (if n₁ = n₁' then 8 * (H_G : ℝ) * (s₁ : ℝ) else 4 * (s₁ : ℝ)) := by
          intro n₁ hn₁ n₁' hn₁'
          have hs1_pos' : 1 ≤ r₁ / g := hs1_pos
          simp_rw [dif_pos hs1_pos']
          by_cases heq : n₁ = n₁'
          · subst heq
            rw [ite_eq_left rfl]
            simp only [sub_self, mul_zero, zero_mul, fejerZMod_zero (by omega : 1 ≤ 2 * H_G),
              Finset.sum_const, nsmul_eq_mul]
            calc (((R_set d).filter (fun r₂ => Nat.gcd r₁ r₂ = g)).card : ℝ) * (2 * ((2 * H_G : ℕ) : ℝ))
                ≤ (2 * (s₁ : ℝ)) * (2 * ((2 * H_G : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_right hr2_card_le (by positivity)
              _ = 8 * (H_G : ℝ) * (s₁ : ℝ) := by push_cast; ring
          · rw [ite_eq_right heq]
            -- Show `t := a₁ * (n₁⁻¹ - n₁'⁻¹) * (d * g)⁻¹ ≠ 0` in `ZMod s₁` since `N < D * R ≤ d * r₁`!
            set t : ZMod s₁ := (a d r₁ : ZMod s₁) * ((n₁ : ZMod s₁)⁻¹ - (n₁' : ZMod s₁)⁻¹) *
              ((d * g : ℕ) : ZMod s₁)⁻¹
            have ht_ne : t ≠ 0 := by
              intro ht0
              have ha1_s1 : (a d r₁).natAbs.Coprime s₁ :=
                (hac d hd r₁ hr1m).1.coprime_dvd_right ⟨d * g, by rw [← hgs1]; ring⟩
              have ha1U : IsUnit (a d r₁ : ZMod s₁) := isUnit_intCast_zmod_of_coprime ha1_s1.symm
              have hdg_s1 : (d * g).Coprime s₁ := by
                have hds1 : d.Coprime s₁ := hdr1.coprime_dvd_right ⟨g, by rw [mul_comm, hgs1]⟩
                have hgs1c : g.Coprime s₁ := by
                  rw [Nat.coprime_iff_gcd_eq_one]; by_contra hne
                  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
                  have hpp : p * p ∣ r₁ := by
                    rw [← hgs1]; exact mul_dvd_mul (hpg.trans (Nat.gcd_dvd_left g s₁)) (hpg.trans (Nat.gcd_dvd_right g s₁))
                  exact hp.not_isUnit (hsq1 p hpp)
                exact hds1.mul_left hgs1c
              have hdgU : IsUnit ((d * g : ℕ) : ZMod s₁) := (ZMod.isUnit_iff_coprime _ _).mpr hdg_s1
              have hn1s1 : n₁.Coprime s₁ := (Finset.mem_filter.mp hn₁).2.coprime_dvd_right ⟨d * g, by rw [← hgs1]; ring⟩
              have hn1's1 : n₁'.Coprime s₁ := (Finset.mem_filter.mp hn₁').2.1.coprime_dvd_right ⟨d * g, by rw [← hgs1]; ring⟩
              have hinv_diff0 : (n₁ : ZMod s₁)⁻¹ - (n₁' : ZMod s₁)⁻¹ = 0 := by
                have h1 := congrArg (fun z => (a d r₁ : ZMod s₁)⁻¹ * z * ((d * g : ℕ) : ZMod s₁)) ht0
                dsimp only [t] at h1
                rw [mul_zero, zero_mul] at h1
                have hL1 : (a d r₁ : ZMod s₁)⁻¹ * ((a d r₁ : ZMod s₁) * ((n₁ : ZMod s₁)⁻¹ - (n₁' : ZMod s₁)⁻¹) *
                      ((d * g : ℕ) : ZMod s₁)⁻¹) * ((d * g : ℕ) : ZMod s₁) =
                    (n₁ : ZMod s₁)⁻¹ - (n₁' : ZMod s₁)⁻¹ := by
                  calc _ = ((a d r₁ : ZMod s₁)⁻¹ * (a d r₁ : ZMod s₁)) * ((n₁ : ZMod s₁)⁻¹ - (n₁' : ZMod s₁)⁻¹) *
                        (((d * g : ℕ) : ZMod s₁)⁻¹ * ((d * g : ℕ) : ZMod s₁)) := by ring
                    _ = (n₁ : ZMod s₁)⁻¹ - (n₁' : ZMod s₁)⁻¹ := by
                        rw [ZMod.inv_mul_of_unit _ ha1U, ZMod.inv_mul_of_unit _ hdgU, one_mul, mul_one]
                exact hL1.symm.trans h1
              have hn_eq_s1 : (n₁ : ZMod s₁) = (n₁' : ZMod s₁) := by
                have hinv_eq : (n₁ : ZMod s₁)⁻¹ = (n₁' : ZMod s₁)⁻¹ := sub_eq_zero.mp hinv_diff0
                have h1 := congrArg (fun z => (n₁ : ZMod s₁) * z * (n₁' : ZMod s₁)) hinv_eq
                rw [ZMod.mul_inv_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hn1s1), one_mul] at h1
                have hR1 : (n₁ : ZMod s₁) * (n₁' : ZMod s₁)⁻¹ * (n₁' : ZMod s₁) = (n₁ : ZMod s₁) := by
                  rw [mul_assoc, ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hn1's1), mul_one]
                exact hR1.symm.trans h1.symm
              have hdvd_s1 : (s₁ : ℤ) ∣ ((n₁ : ℤ) - (n₁' : ℤ)) := by
                rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact sub_eq_zero.mpr hn_eq_s1
              have hdvd_dg : ((d * g : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₁' : ℤ)) := (Finset.mem_filter.mp hn₁').2.2
              have hdvd_dr1 : ((d * r₁ : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₁' : ℤ)) := by
                have hmul : d * r₁ = d * g * s₁ := by rw [mul_assoc, hgs1]
                rw [hmul, Nat.cast_mul]
                exact (Int.isCoprime_iff_nat_coprime.mpr (by rw [Int.natAbs_natCast, Int.natAbs_natCast]; exact hdg_s1)).mul_dvd hdvd_dg hdvd_s1
              have hdvdN : d * r₁ ∣ ((n₁ : ℤ) - (n₁' : ℤ)).natAbs := Int.natCast_dvd.mp hdvd_dr1
              have hdiff_pos : 0 < ((n₁ : ℤ) - (n₁' : ℤ)).natAbs :=
                Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast heq))
              have hge_dr1 : (D : ℝ) * (R : ℝ) ≤ (((n₁ : ℤ) - (n₁' : ℤ)).natAbs : ℝ) := by
                have h1 : D * R ≤ d * r₁ := Nat.mul_le_mul hdI.1 hr1_bounds.1
                have h2 : d * r₁ ≤ ((n₁ : ℤ) - (n₁' : ℤ)).natAbs := Nat.le_of_dvd hdiff_pos hdvdN
                exact_mod_cast h1.trans h2
              have hn1I := hNset n₁ (Finset.mem_filter.mp hn₁).1
              have hn1'I := hNset n₁' (Finset.mem_filter.mp hn₁').1
              have hdiff_le_N : (((n₁ : ℤ) - (n₁' : ℤ)).natAbs : ℝ) ≤ N := by
                have habs : ((((n₁ : ℤ) - (n₁' : ℤ)).natAbs : ℕ) : ℝ) = |(n₁ : ℝ) - (n₁' : ℝ)| := by
                  rw [← Int.cast_natCast, Int.natCast_natAbs]; push_cast; rfl
                rw [habs, abs_le]; constructor <;> linarith [hn1I.1, hn1I.2.1, hn1'I.1, hn1'I.2.1]
              linarith only [hge_dr1, hdiff_le_N, hN_lt_DR]
            rw [← Finset.mul_sum]
            have hinj : Set.InjOn (fun r₂ => r₂ / g) ((R_set d).filter (fun r₂ => Nat.gcd r₁ r₂ = g)) := by
              intro x hx y hy hxy
              have hdx : g ∣ x := (Finset.mem_filter.mp hx).2 ▸ Nat.gcd_dvd_right r₁ x
              have hdy : g ∣ y := (Finset.mem_filter.mp hy).2 ▸ Nat.gcd_dvd_right r₁ y
              dsimp only at hxy
              calc x = g * (x / g) := (Nat.mul_div_cancel' hdx).symm
                _ = g * (y / g) := by rw [hxy]
                _ = y := Nat.mul_div_cancel' hdy
            have hsub : ((R_set d).filter (fun r₂ => Nat.gcd r₁ r₂ = g)).image (fun r₂ => r₂ / g) ⊆
                (Finset.Icc 1 (2 * s₁)).filter (fun s₂ : ℕ => s₂.Coprime s₁) := fun s₂ hs₂ => by
              obtain ⟨r₂, hr₂, rfl⟩ := Finset.mem_image.mp hs₂
              exact hr2_inj r₂ hr₂
            calc 2 * ∑ r₂ ∈ (R_set d).filter (fun r₂ => Nat.gcd r₁ r₂ = g), fejerZMod (2 * H_G) (t * ((r₂ / g : ℕ) : ZMod s₁)⁻¹)
                = 2 * ∑ s₂ ∈ ((R_set d).filter (fun r₂ => Nat.gcd r₁ r₂ = g)).image (fun r₂ => r₂ / g),
                    fejerZMod (2 * H_G) (t * (s₂ : ZMod s₁)⁻¹) := by
                  rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
              _ ≤ 2 * ∑ s₂ ∈ (Finset.Icc 1 (2 * s₁)).filter (fun s₂ : ℕ => s₂.Coprime s₁),
                    fejerZMod (2 * H_G) (t * (s₂ : ZMod s₁)⁻¹) :=
                  mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => fejerZMod_nonneg _ _) two_pos.le
              _ ≤ 2 * (2 * (s₁ : ℝ)) :=
                  mul_le_mul_of_nonneg_left (sum_fejerZMod_over_s2_le (by omega) hs1_pos ht_ne) two_pos.le
              _ = 4 * (s₁ : ℝ) := by ring
        -- Now sum `hper_nn` over `(n₁, n₁')`!
        -- For each `n₁ ∈ N_set`, `n₁ = n₁'` occurs `≤ 1` time, and `n₁' ≠ n₁` with `dg ∣ n₁ - n₁'` occurs `≤ 2 N / (dg)` times!
        have hsum_nn : (∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
              ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁) ∧
                  ((d * g : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₁' : ℤ))),
                if n₁ = n₁' then 8 * (H_G : ℝ) * (s₁ : ℝ) else 4 * (s₁ : ℝ)) ≤
            16 * (H_G : ℝ) * N * (s₁ : ℝ) + 16 * N ^ 2 * (s₁ : ℝ) / ((d * g : ℕ) : ℝ) := by
          have hper_n1 : ∀ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
              (∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁) ∧
                  ((d * g : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₁' : ℤ))),
                if n₁ = n₁' then 8 * (H_G : ℝ) * (s₁ : ℝ) else 4 * (s₁ : ℝ)) ≤
              8 * (H_G : ℝ) * (s₁ : ℝ) + 8 * N * (s₁ : ℝ) / ((d * g : ℕ) : ℝ) := by
            intro n₁ hn₁
            set S2 := N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁) ∧
                ((d * g : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₁' : ℤ)))
            have hmem : n₁ ∈ S2 := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn₁).1,
              (Finset.mem_filter.mp hn₁).2, by simp⟩
            rw [← Finset.add_sum_erase S2 _ hmem, ite_eq_left rfl]
            refine add_le_add le_rfl ?_
            have hconst : (∑ n₁' ∈ S2.erase n₁, if n₁ = n₁' then 8 * (H_G : ℝ) * (s₁ : ℝ) else 4 * (s₁ : ℝ)) =
                ((S2.erase n₁).card : ℝ) * (4 * (s₁ : ℝ)) := by
              calc _ = ∑ _n₁' ∈ S2.erase n₁, (4 * (s₁ : ℝ)) :=
                    Finset.sum_congr rfl fun n₁' hn₁' => ite_eq_right (Ne.symm (Finset.mem_erase.mp hn₁').1)
                _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
            rw [hconst]
            -- Count `n₁' ∈ S2.erase n₁`: `|n₁' - n₁| = k * (d * g)` with `1 ≤ k ≤ ⌊N / (d * g)⌋₊` (2 signs)!
            have hcard_er : ((S2.erase n₁).card : ℝ) ≤ 2 * N / ((d * g : ℕ) : ℝ) := by
              have hsub : S2.erase n₁ ⊆
                  (Finset.Icc 1 (⌊N⌋₊ / (d * g))).image (fun k => n₁ + k * (d * g)) ∪
                  (Finset.Icc 1 (⌊N⌋₊ / (d * g))).image (fun k => n₁ - k * (d * g)) := by
                intro n₁' hn₁'
                obtain ⟨hne, hn1'S2⟩ := Finset.mem_erase.mp hn₁'
                obtain ⟨hn1'N, _, hdvd⟩ := Finset.mem_filter.mp hn1'S2
                have hn1I := hNset n₁ (Finset.mem_filter.mp hn₁).1
                have hn1'I := hNset n₁' hn1'N
                have hdvdN : d * g ∣ ((n₁ : ℤ) - (n₁' : ℤ)).natAbs := Int.natCast_dvd.mp hdvd
                have hdiff_le : ((n₁ : ℤ) - (n₁' : ℤ)).natAbs ≤ ⌊N⌋₊ := by
                  refine Nat.le_floor ?_
                  have habs : ((((n₁ : ℤ) - (n₁' : ℤ)).natAbs : ℕ) : ℝ) = |(n₁ : ℝ) - (n₁' : ℝ)| := by
                    rw [← Int.cast_natCast, Int.natCast_natAbs]; push_cast; rfl
                  rw [habs, abs_le]; constructor <;> linarith [hn1I.1, hn1I.2.1, hn1'I.1, hn1'I.2.1]
                have hdiff_pos : 1 ≤ ((n₁ : ℤ) - (n₁' : ℤ)).natAbs :=
                  Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast (Ne.symm hne)))
                set k := ((n₁ : ℤ) - (n₁' : ℤ)).natAbs / (d * g)
                have hkd : k * (d * g) = ((n₁ : ℤ) - (n₁' : ℤ)).natAbs := by
                  rw [mul_comm]; exact Nat.mul_div_cancel' hdvdN
                have hk1 : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd hdiff_pos hdvdN) hdg1
                have hk_le : k ≤ ⌊N⌋₊ / (d * g) := Nat.div_le_div_right hdiff_le
                have hkM : k ∈ Finset.Icc 1 (⌊N⌋₊ / (d * g)) := Finset.mem_Icc.mpr ⟨hk1, hk_le⟩
                by_cases hle : n₁ ≤ n₁'
                · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, hkM, ?_⟩)
                  omega
                · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, hkM, ?_⟩)
                  omega
              have hc : (S2.erase n₁).card ≤ 2 * (⌊N⌋₊ / (d * g)) := by
                calc (S2.erase n₁).card ≤ _ := Finset.card_le_card hsub
                  _ ≤ _ + _ := Finset.card_union_le _ _
                  _ ≤ (Finset.Icc 1 (⌊N⌋₊ / (d * g))).card + (Finset.Icc 1 (⌊N⌋₊ / (d * g))).card :=
                      Nat.add_le_add Finset.card_image_le Finset.card_image_le
                  _ = 2 * (⌊N⌋₊ / (d * g)) := by rw [Nat.card_Icc, Nat.add_sub_cancel]; ring
              calc ((S2.erase n₁).card : ℝ) ≤ 2 * ((⌊N⌋₊ / (d * g) : ℕ) : ℝ) := by exact_mod_cast hc
                _ ≤ 2 * ((⌊N⌋₊ : ℝ) / ((d * g : ℕ) : ℝ)) :=
                    mul_le_mul_of_nonneg_left (Nat.cast_div_le (m := ⌊N⌋₊) (n := d * g) (α := ℝ)) two_pos.le
                _ ≤ 2 * (N / ((d * g : ℕ) : ℝ)) :=
                    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.floor_le hNpos.le) (by positivity)) two_pos.le
                _ = 2 * N / ((d * g : ℕ) : ℝ) := by ring
            calc ((S2.erase n₁).card : ℝ) * (4 * (s₁ : ℝ))
                ≤ (2 * N / ((d * g : ℕ) : ℝ)) * (4 * (s₁ : ℝ)) := mul_le_mul_of_nonneg_right hcard_er (by positivity)
              _ = 8 * N * (s₁ : ℝ) / ((d * g : ℕ) : ℝ) := by ring
          calc _ ≤ ∑ _n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                  (8 * (H_G : ℝ) * (s₁ : ℝ) + 8 * N * (s₁ : ℝ) / ((d * g : ℕ) : ℝ)) := Finset.sum_le_sum hper_n1
            _ = ((N_set.filter (fun n : ℕ => n.Coprime (d * r₁))).card : ℝ) *
                  (8 * (H_G : ℝ) * (s₁ : ℝ) + 8 * N * (s₁ : ℝ) / ((d * g : ℕ) : ℝ)) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (2 * N) * (8 * (H_G : ℝ) * (s₁ : ℝ) + 8 * N * (s₁ : ℝ) / ((d * g : ℕ) : ℝ)) :=
                mul_le_mul_of_nonneg_right ((by exact_mod_cast Finset.card_filter_le _ _ : _ ≤ (N_set.card : ℝ)).trans hNcard) (by positivity)
            _ = 16 * (H_G : ℝ) * N * (s₁ : ℝ) + 16 * N ^ 2 * (s₁ : ℝ) / ((d * g : ℕ) : ℝ) := by ring
        have hinv_s1 : 1 / (s₁ : ℝ) ≤ (g : ℝ) / (R : ℝ) := by
          calc 1 / (s₁ : ℝ) ≤ 1 / ((R : ℝ) / (g : ℝ)) := one_div_le_one_div_of_le (by positivity) hs1_ge
            _ = (g : ℝ) / (R : ℝ) := by rw [one_div_div]
        calc (1 / (s₁ : ℝ) ^ 2) * ∑ n₁ ∈ _, ∑ n₁' ∈ _, ∑ r₂ ∈ _, _
            ≤ (1 / (s₁ : ℝ) ^ 2) * (16 * (H_G : ℝ) * N * (s₁ : ℝ) + 16 * N ^ 2 * (s₁ : ℝ) / ((d * g : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun n₁ hn₁ =>
                Finset.sum_le_sum fun n₁' hn₁' => hper_nn n₁ hn₁ n₁' hn₁').trans hsum_nn) (by positivity)
          _ = (16 * (H_G : ℝ) * N + 16 * N ^ 2 / ((d * g : ℕ) : ℝ)) * (1 / (s₁ : ℝ)) := by
              field_simp [hs1_posR.ne']
          _ ≤ (16 * (H_G : ℝ) * N + 16 * N ^ 2 / ((d * g : ℕ) : ℝ)) * ((g : ℝ) / (R : ℝ)) :=
              mul_le_mul_of_nonneg_left hinv_s1 (by positivity)
          _ ≤ 16 * (H_G : ℝ) * N * (g : ℝ) / (R : ℝ) + 32 * N ^ 2 * (g : ℝ) / ((d * g : ℕ) : ℝ) / (R : ℝ) := by
              have hnn : 0 ≤ 16 * N ^ 2 * (g : ℝ) / ((d * g : ℕ) : ℝ) / (R : ℝ) := by positivity
              have heq : (16 * (H_G : ℝ) * N + 16 * N ^ 2 / ((d * g : ℕ) : ℝ)) * ((g : ℝ) / (R : ℝ)) =
                  16 * (H_G : ℝ) * N * (g : ℝ) / (R : ℝ) + 16 * N ^ 2 * (g : ℝ) / ((d * g : ℕ) : ℝ) / (R : ℝ) := by ring
              have hdiff : 32 * N ^ 2 * (g : ℝ) / ((d * g : ℕ) : ℝ) / (R : ℝ) -
                  16 * N ^ 2 * (g : ℝ) / ((d * g : ℕ) : ℝ) / (R : ℝ) =
                  16 * N ^ 2 * (g : ℝ) / ((d * g : ℕ) : ℝ) / (R : ℝ) := by ring
              linarith only [hnn, heq, hdiff]
      -- Sum `hper_r1` over `r₁ ∈ (R_set d).filter (g ∣ ·)` (card `≤ 2 R / g`)!
      have hr1_card : (((R_set d).filter (fun r₁ => g ∣ r₁)).card : ℝ) ≤ 2 * (R : ℝ) / (g : ℝ) := by
        have hsub : (R_set d).filter (fun r₁ => g ∣ r₁) ⊆ (Finset.Icc 1 (2 * R / g)).image (fun k => g * k) := by
          intro r₁ hr₁
          obtain ⟨hr1m, hgr1⟩ := Finset.mem_filter.mp hr₁
          have hr1I := Finset.mem_Icc.mp (Finset.mem_filter.mp (hRsub d hd hr1m)).1
          refine Finset.mem_image.mpr ⟨r₁ / g, Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hgr1) hg1,
            (Nat.le_div_iff_mul_le hg1).mpr (by rw [mul_comm, Nat.mul_div_cancel' hgr1]; exact hr1I.2)⟩,
            Nat.mul_div_cancel' hgr1⟩
        have hc : ((R_set d).filter (fun r₁ => g ∣ r₁)).card ≤ 2 * R / g :=
          (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel]))
        exact (by exact_mod_cast hc : _ ≤ ((2 * R / g : ℕ) : ℝ)).trans
          (by simpa [Nat.cast_mul] using (Nat.cast_div_le (m := 2 * R) (n := g) (α := ℝ)))
      have hdg_ge : (D : ℝ) * (G : ℝ) ≤ ((d * g : ℕ) : ℝ) := by
        rw [Nat.cast_mul]; exact mul_le_mul (by exact_mod_cast hdI.1) (by exact_mod_cast hgI.1) (by positivity) (by positivity)
      have hinv_dg : 1 / ((d * g : ℕ) : ℝ) ≤ 1 / ((D : ℝ) * (G : ℝ)) :=
        one_div_le_one_div_of_le (by positivity) hdg_ge
      have hsum_r1 : (∑ r₁ ∈ (R_set d).filter (fun r₁ => g ∣ r₁),
            (1 / ((r₁ / g : ℕ) : ℝ) ^ 2) *
              ∑ n₁ ∈ N_set.filter (fun n : ℕ => n.Coprime (d * r₁)),
                ∑ n₁' ∈ N_set.filter (fun n₁' : ℕ => n₁'.Coprime (d * r₁) ∧
                    ((d * g : ℕ) : ℤ) ∣ ((n₁ : ℤ) - (n₁' : ℤ))),
                  ∑ r₂ ∈ (R_set d).filter (fun r₂ => Nat.gcd r₁ r₂ = g),
                    if h1 : 1 ≤ r₁ / g then
                      let s₁ := r₁ / g; let : NeZero s₁ := ⟨by omega⟩
                      2 * fejerZMod (2 * H_G)
                        ((a d r₁ : ZMod s₁) * ((n₁ : ZMod s₁)⁻¹ - (n₁' : ZMod s₁)⁻¹) *
                          ((d * g : ℕ) : ZMod s₁)⁻¹ * ((r₂ / g : ℕ) : ZMod s₁)⁻¹)
                    else 0) ≤
          32 * (H_G : ℝ) * N + 64 * N ^ 2 / ((D : ℝ) * (G : ℝ)) := by
        calc _ ≤ ∑ _r₁ ∈ (R_set d).filter (fun r₁ => g ∣ r₁),
                (16 * (H_G : ℝ) * N * (g : ℝ) / (R : ℝ) + 32 * N ^ 2 * (g : ℝ) / ((d * g : ℕ) : ℝ) / (R : ℝ)) :=
              Finset.sum_le_sum hper_r1
          _ = (((R_set d).filter (fun r₁ => g ∣ r₁)).card : ℝ) *
                (16 * (H_G : ℝ) * N * (g : ℝ) / (R : ℝ) + 32 * N ^ 2 * (g : ℝ) / ((d * g : ℕ) : ℝ) / (R : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (R : ℝ) / (g : ℝ)) *
                (16 * (H_G : ℝ) * N * (g : ℝ) / (R : ℝ) + 32 * N ^ 2 * (g : ℝ) / ((d * g : ℕ) : ℝ) / (R : ℝ)) :=
              mul_le_mul_of_nonneg_right hr1_card (by positivity)
          _ = 32 * (H_G : ℝ) * N + 64 * N ^ 2 * (1 / ((d * g : ℕ) : ℝ)) := by
              have hgR : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hg1
              field_simp [hRpos.ne', hgR.ne']; ring
          _ ≤ 32 * (H_G : ℝ) * N + 64 * N ^ 2 * (1 / ((D : ℝ) * (G : ℝ))) := by
              exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hinv_dg (by positivity))
          _ = 32 * (H_G : ℝ) * N + 64 * N ^ 2 / ((D : ℝ) * (G : ℝ)) := by ring
      calc (4 * C0 ^ 3 * (H_G : ℝ) * N / ((d * g : ℕ) : ℝ)) * _
          ≤ (4 * C0 ^ 3 * (H_G : ℝ) * N / ((D : ℝ) * (G : ℝ))) *
              (32 * (H_G : ℝ) * N + 64 * N ^ 2 / ((D : ℝ) * (G : ℝ))) := by
            refine mul_le_mul ?_ hsum_r1 (Finset.sum_nonneg fun r₁ _ => mul_nonneg (by positivity)
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
                split_ifs with h1
                · let : NeZero (r₁ / g) := ⟨by omega⟩
                  exact mul_nonneg two_pos.le (fejerZMod_nonneg _ _)
                · exact le_rfl)) (by positivity)
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hdg_ge
        _ = 128 * C0 ^ 3 * (N ^ 2 * (H_G : ℝ) ^ 2 / ((D : ℝ) * (G : ℝ))) +
            256 * C0 ^ 3 * ((H_G : ℝ) * N ^ 3 / ((D : ℝ) ^ 2 * (G : ℝ) ^ 2)) := by ring
        _ ≤ 256 * C0 ^ 3 * (N ^ 2 * (H_G : ℝ) ^ 2 / ((D : ℝ) * (G : ℝ)) +
            (H_G : ℝ) * N ^ 3 / ((D : ℝ) ^ 2 * (G : ℝ) ^ 2)) := by
            have hnn : 0 ≤ 128 * C0 ^ 3 * (N ^ 2 * (H_G : ℝ) ^ 2 / ((D : ℝ) * (G : ℝ))) := by positivity
            linarith only [hnn]
    · rw [Finset.sum_const, nsmul_eq_mul, hGcard]
      have heq : (G : ℝ) * (256 * C0 ^ 3 * (N ^ 2 * (H_G : ℝ) ^ 2 / ((D : ℝ) * (G : ℝ)) +
            (H_G : ℝ) * N ^ 3 / ((D : ℝ) ^ 2 * (G : ℝ) ^ 2))) =
          256 * C0 ^ 3 * (N ^ 2 * (H_G : ℝ) ^ 2 / (D : ℝ) + (H_G : ℝ) * N ^ 3 / ((D : ℝ) ^ 2 * (G : ℝ))) := by
        field_simp [hDpos.ne', hGpos.ne']
      exact heq.le
  · rw [Finset.sum_const, nsmul_eq_mul]
    calc (D_set.card : ℝ) * (256 * C0 ^ 3 * (N ^ 2 * (H_G : ℝ) ^ 2 / (D : ℝ) +
            (H_G : ℝ) * N ^ 3 / ((D : ℝ) ^ 2 * (G : ℝ))))
        ≤ (2 * (D : ℝ)) * (256 * C0 ^ 3 * (N ^ 2 * (H_G : ℝ) ^ 2 / (D : ℝ) +
            (H_G : ℝ) * N ^ 3 / ((D : ℝ) ^ 2 * (G : ℝ)))) :=
          mul_le_mul_of_nonneg_right hDcard (by positivity)
      _ = 512 * C0 ^ 3 * (N ^ 2 * (H_G : ℝ) ^ 2 + (H_G : ℝ) * N ^ 3 / ((D : ℝ) * (G : ℝ))) := by
          field_simp [hDpos.ne', hGpos.ne']; ring

end
end MaynardPascadi.Part1Type2S2
