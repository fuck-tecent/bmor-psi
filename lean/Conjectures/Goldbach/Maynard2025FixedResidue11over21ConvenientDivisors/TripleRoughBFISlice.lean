import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleRoughBFISlicePart1
namespace Conjectures.Goldbach.Maynard11over21.TripleRoughBFISlice
open Finset Filter Complex MeasureTheory
open Conjectures.Goldbach.Maynard11over21
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFIReduction
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFICompletion
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFIExp
open Conjectures.Goldbach.Maynard11over21.PolarDoubleH
open DistributionSwitch DistributionSwitch.Additive DistributionSwitch.Double
open Erdos287 Erdos287.DIMellin
open scoped BigOperators Topology Classical ComplexConjugate SchwartzMap FourierTransform
noncomputable section
private lemma stageAMid_mobius_general {r_e0 r₂ : ℕ} (hre0 : 0 < r_e0)
    {C_max : ℝ} (hC : 0 ≤ C_max) (T : ℕ → ℂ) :
    (∑ c ∈ (Finset.Icc 1 ⌊C_max⌋₊).filter (fun c => c.Coprime r_e0 ∧ c.Coprime r₂), T c) =
      ∑ S ∈ r_e0.divisors.filter (fun S => r₂.Coprime S),
        (ArithmeticFunction.moebius S : ℂ) *
          ∑ c' ∈ (Finset.Icc 1 ⌊C_max / (S : ℝ)⌋₊).filter (fun c' => r₂.Coprime c'), T (S * c') := by
  have hind : ∀ c : ℕ, (if c.Coprime r_e0 then T c else 0) =
      ∑ S ∈ r_e0.divisors, if S ∣ c then (ArithmeticFunction.moebius S : ℂ) * T c else 0 := by
    intro c
    have h1 : (∑ S ∈ r_e0.divisors, if S ∣ c then (ArithmeticFunction.moebius S : ℂ) else 0) =
        if c.Coprime r_e0 then (1 : ℂ) else 0 := by
      have hsub_d : r_e0.divisors.filter (fun S => S ∣ c) = (Nat.gcd c r_e0).divisors := by
        ext S; simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h2, h1⟩, fun h0 => by
            have hdiv := Nat.gcd_dvd_right c r_e0; rw [h0] at hdiv; exact hre0.ne' (zero_dvd_iff.mp hdiv)⟩
        · rintro ⟨⟨h2, h1⟩, _⟩; exact ⟨⟨h1, hre0.ne'⟩, h2⟩
      rw [← Finset.sum_filter, hsub_d]
      set g_gcd := Nat.gcd c r_e0
      have hg_pos : 0 < g_gcd := Nat.gcd_pos_of_pos_right c hre0
      have hmoeb : (∑ d ∈ g_gcd.divisors, ArithmeticFunction.moebius d) = if g_gcd = 1 then 1 else 0 := by
        have hconv := congrArg (fun f : ArithmeticFunction ℤ => f g_gcd) ArithmeticFunction.moebius_mul_coe_zeta
        rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun d e =>
          ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) e)] at hconv
        have hsimp : (∑ d ∈ g_gcd.divisors, ArithmeticFunction.moebius d *
              (ArithmeticFunction.zeta : ArithmeticFunction ℤ) (g_gcd / d)) =
            ∑ d ∈ g_gcd.divisors, ArithmeticFunction.moebius d := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hne : g_gcd / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hg_pos (Nat.dvd_of_mem_divisors hd))
            (Nat.pos_of_mem_divisors hd)).ne'
          simp [ArithmeticFunction.zeta_apply, hne]
        rw [hsimp] at hconv
        simpa [ArithmeticFunction.one_apply] using hconv
      have hcast := congrArg (fun z : ℤ => (z : ℂ)) hmoeb
      push_cast at hcast
      rw [hcast]
    calc (if c.Coprime r_e0 then T c else 0)
        = (if c.Coprime r_e0 then (1 : ℂ) else 0) * T c := by split_ifs <;> simp
      _ = (∑ S ∈ r_e0.divisors, if S ∣ c then (ArithmeticFunction.moebius S : ℂ) else 0) * T c := by rw [h1]
      _ = _ := by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S _ => by split_ifs <;> simp
  have hfil_split : (Finset.Icc 1 ⌊C_max⌋₊).filter (fun c => c.Coprime r_e0 ∧ c.Coprime r₂) =
      ((Finset.Icc 1 ⌊C_max⌋₊).filter (fun c => c.Coprime r₂)).filter (fun c => c.Coprime r_e0) := by
    ext c; simp only [Finset.mem_filter]; tauto
  rw [hfil_split, Finset.sum_filter]
  simp_rw [hind]
  rw [Finset.sum_comm]
  have hdrop : (∑ S ∈ r_e0.divisors,
        ∑ c ∈ (Finset.Icc 1 ⌊C_max⌋₊).filter (fun c => c.Coprime r₂),
          if S ∣ c then (ArithmeticFunction.moebius S : ℂ) * T c else 0) =
      ∑ S ∈ r_e0.divisors.filter (fun S => r₂.Coprime S),
        ∑ c ∈ (Finset.Icc 1 ⌊C_max⌋₊).filter (fun c => c.Coprime r₂),
          if S ∣ c then (ArithmeticFunction.moebius S : ℂ) * T c else 0 := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hnot => ?_
    apply Finset.sum_eq_zero; intro c hc
    split_ifs with hSc
    · exfalso; apply hnot
      exact Finset.mem_filter.mpr ⟨‹_›, ((Finset.mem_filter.mp hc).2.coprime_dvd_left hSc).symm⟩
    · rfl
  rw [hdrop]
  refine Finset.sum_congr rfl fun S hS => ?_
  obtain ⟨hS_div, hcop_r2S⟩ := Finset.mem_filter.mp hS
  have hS_pos : 0 < S := Nat.pos_of_mem_divisors hS_div
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS_pos
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun c _ => c / S) ?_ ?_ ?_ ?_
  · intro c hc
    obtain ⟨hc1, hSc⟩ := Finset.mem_filter.mp hc
    obtain ⟨hIcc, hcr2⟩ := Finset.mem_filter.mp hc1
    have hmul : S * (c / S) = c := Nat.mul_div_cancel' hSc
    have hc'_pos : 1 ≤ c / S := by
      have h1 := (Finset.mem_Icc.mp hIcc).1
      by_contra h0; have hz : c / S = 0 := Nat.eq_zero_of_not_pos (by omega); rw [hz, mul_zero] at hmul; omega
    have hc'_le : c / S ≤ ⌊C_max / (S : ℝ)⌋₊ := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ hSR, mul_comm]
      have h1 : (c : ℝ) ≤ C_max := (Nat.cast_le.mpr (Finset.mem_Icc.mp hIcc).2).trans (Nat.floor_le hC)
      have h2 : (S : ℝ) * ((c / S : ℕ) : ℝ) = (c : ℝ) := by exact_mod_cast hmul
      linarith
    have hc'_cop : r₂.Coprime (c / S) := by
      rw [← hmul] at hcr2; exact (Nat.coprime_mul_iff_right.mp hcr2.symm).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc'_pos, hc'_le⟩, hc'_cop⟩
  · intro c₁ hc₁ c₂ hc₂ heq
    have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hc₁).2
    have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hc₂).2
    rw [← h1, ← h2, heq]
  · intro c' hc'
    obtain ⟨hIcc, hc'_cop⟩ := Finset.mem_filter.mp hc'
    have hc'_le : (c' : ℝ) ≤ C_max / (S : ℝ) :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hIcc).2).trans (Nat.floor_le (by positivity))
    have hSc'_le : S * c' ≤ ⌊C_max⌋₊ := by
      refine Nat.le_floor ?_
      have h1 := (le_div_iff₀ hSR).mp hc'_le
      push_cast; linarith
    refine ⟨S * c', Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos hS_pos (Finset.mem_Icc.mp hIcc).1, hSc'_le⟩,
      (hcop_r2S.mul_right hc'_cop).symm⟩, dvd_mul_right S c'⟩, Nat.mul_div_cancel_left c' hS_pos⟩
  · intro c hc; rw [Nat.mul_div_cancel' (Finset.mem_filter.mp hc).2]



theorem stageAMid_eq_sum_stageBSlicedSum {a : ℤ} (ha : a ≠ 0) {K L : ℝ} (hK : 1 ≤ K) (hL : 1 ≤ L)
    {H_cur : ℕ} (hH : 1 ≤ H_cur) (ω : ℝ) (K_L J_m : ℕ) {x : OffLabel}
    (hr : 0 < x.1) (he1 : 0 < x.2.1) (he2 : 0 < x.2.2.1) (hl1 : 0 < x.2.2.2.1) (hl2 : 0 < x.2.2.2.2)
    (hJm : 8 * (H_cur : ℝ) * max ((e1p_crt x.2.1 x.2.2.1 * l2p_crt x.2.2.2.1 x.2.2.2.2 : ℕ) : ℝ)
        ((e2p_crt x.2.1 x.2.2.1 * l1p_crt x.2.2.2.1 x.2.2.2.2 : ℕ) : ℝ) ≤ (3 / 2 : ℝ) ^ (J_m + 1)) :
    let r := x.1; let e₁ := x.2.1; let e₂ := x.2.2.1; let ℓ₁ := x.2.2.2.1; let ℓ₂ := x.2.2.2.2
    let B := B_crt r e₁ e₂; let r₂ := r2_crt e₁ e₂ ℓ₁ ℓ₂; let μ := mu_crt r e₁ e₂ ℓ₁ ℓ₂
    (∑ h₁ ∈ positiveFreq H_cur,
      ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
          h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) ≠ h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ)),
        positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
          stageAMid a K L K_L x h₁ h₂) =
    ∑ S ∈ (r * e0_crt e₁ e₂).divisors.filter (fun S => r₂.Coprime S),
      (ArithmeticFunction.moebius S : ℂ) *
        ∑ σ_pos : Bool, ∑ ρ_pos : Bool, ∑ k_l ∈ Finset.range (K_L + 1), ∑ j_m ∈ Finset.range J_m,
          stageBSlicedSum σ_pos ρ_pos S (K * L) K (lScale k_l) ((a.natAbs : ℝ) * mScale j_m)
            B μ r₂ (offDiagGm a ρ_pos H_cur ω (mScale j_m)
              (e1p_crt e₁ e₂ * l2p_crt ℓ₁ ℓ₂) (e2p_crt e₁ e₂ * l1p_crt ℓ₁ ℓ₂)) := by
  intro r e₁ e₂ ℓ₁ ℓ₂ B r₂ μ
  have hre0_pos : 0 < r * e0_crt e₁ e₂ := Nat.mul_pos hr (e0_pos he1)
  have hKL_nn : 0 ≤ K * L := by nlinarith

  have hdist : (∑ h₁ ∈ positiveFreq H_cur,
        ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
            h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) ≠ h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ)),
          positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
            stageAMid a K L K_L x h₁ h₂) =
      ∑ h₁ ∈ positiveFreq H_cur,
        ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
            h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) ≠ h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ)),
          ∑ c ∈ (Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter (fun c => c.Coprime (r * e0_crt e₁ e₂) ∧ c.Coprime r₂),
            ∑ σ_pos : Bool, ∑ k_l ∈ Finset.range (K_L + 1), ∑ p ∈ DIMellin.frequencyWindow (lScale k_l),
              positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
                ((cWeight ((c : ℝ) / (K * L)) : ℂ) * ((K / ((B : ℝ) * (c : ℝ)) : ℝ) : ℂ) *
                  ((Real.fourierChar (((if σ_pos then (p : ℤ) else -(p : ℤ) : ℤ) : ℝ) * ((μ : ℝ) / (B : ℝ))) •
                    (𝓕 (DICutoff.schwartzPhi DICutoff.order))
                      (((K / (B : ℝ)) / (c : ℝ)) * ((if σ_pos then (p : ℤ) else -(p : ℤ) : ℤ) : ℝ))) *
                    klSum c (if σ_pos then (p : ℤ) else -(p : ℤ)) (m_crt a h₁ h₂ e₁ e₂ ℓ₁ ℓ₂) r₂)) := by
    refine Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
    unfold stageAMid; simp_rw [Finset.mul_sum]; rfl
  have hpull1 : (∑ h₁ ∈ positiveFreq H_cur,
        ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
            h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) ≠ h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ)),
          ∑ c ∈ (Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter (fun c => c.Coprime (r * e0_crt e₁ e₂) ∧ c.Coprime r₂),
            ∑ σ_pos : Bool, ∑ k_l ∈ Finset.range (K_L + 1), ∑ p ∈ DIMellin.frequencyWindow (lScale k_l),
              positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
                ((cWeight ((c : ℝ) / (K * L)) : ℂ) * ((K / ((B : ℝ) * (c : ℝ)) : ℝ) : ℂ) *
                  ((Real.fourierChar (((if σ_pos then (p : ℤ) else -(p : ℤ) : ℤ) : ℝ) * ((μ : ℝ) / (B : ℝ))) •
                    (𝓕 (DICutoff.schwartzPhi DICutoff.order))
                      (((K / (B : ℝ)) / (c : ℝ)) * ((if σ_pos then (p : ℤ) else -(p : ℤ) : ℤ) : ℝ))) *
                    klSum c (if σ_pos then (p : ℤ) else -(p : ℤ)) (m_crt a h₁ h₂ e₁ e₂ ℓ₁ ℓ₂) r₂))) =
      ∑ c ∈ (Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter (fun c => c.Coprime (r * e0_crt e₁ e₂) ∧ c.Coprime r₂),
        (cWeight ((c : ℝ) / (K * L)) : ℂ) * ((K / ((B : ℝ) * (c : ℝ)) : ℝ) : ℂ) *
        ∑ σ_pos : Bool, ∑ k_l ∈ Finset.range (K_L + 1), ∑ p ∈ DIMellin.frequencyWindow (lScale k_l),
          (Real.fourierChar (((if σ_pos then (p : ℤ) else -(p : ℤ) : ℤ) : ℝ) * ((μ : ℝ) / (B : ℝ))) •
            (𝓕 (DICutoff.schwartzPhi DICutoff.order))
              (((K / (B : ℝ)) / (c : ℝ)) * ((if σ_pos then (p : ℤ) else -(p : ℤ) : ℤ) : ℝ))) *
          ∑ ρ_pos : Bool, ∑ j_m ∈ Finset.range J_m,
            ∑ n ∈ DIMellin.frequencyWindow ((a.natAbs : ℝ) * mScale j_m),
              offDiagGm a ρ_pos H_cur ω (mScale j_m)
                (e1p_crt e₁ e₂ * l2p_crt ℓ₁ ℓ₂) (e2p_crt e₁ e₂ * l1p_crt ℓ₁ ℓ₂) n *
                klSum c (if σ_pos then (p : ℤ) else -(p : ℤ)) (if ρ_pos then (n : ℤ) else -(n : ℤ)) r₂ := by
    have hsw : ∀ c : ℕ, ∀ σ_pos : Bool, ∀ k_l p : ℕ,
        (∑ h₁ ∈ positiveFreq H_cur,
          ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ =>
              h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) ≠ h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ)),
            positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
              ((cWeight ((c : ℝ) / (K * L)) : ℂ) * ((K / ((B : ℝ) * (c : ℝ)) : ℝ) : ℂ) *
                ((Real.fourierChar (((if σ_pos then (p : ℤ) else -(p : ℤ) : ℤ) : ℝ) * ((μ : ℝ) / (B : ℝ))) •
                  (𝓕 (DICutoff.schwartzPhi DICutoff.order))
                    (((K / (B : ℝ)) / (c : ℝ)) * ((if σ_pos then (p : ℤ) else -(p : ℤ) : ℤ) : ℝ))) *
                  klSum c (if σ_pos then (p : ℤ) else -(p : ℤ)) (m_crt a h₁ h₂ e₁ e₂ ℓ₁ ℓ₂) r₂))) =
        (cWeight ((c : ℝ) / (K * L)) : ℂ) * ((K / ((B : ℝ) * (c : ℝ)) : ℝ) : ℂ) *
          ((Real.fourierChar (((if σ_pos then (p : ℤ) else -(p : ℤ) : ℤ) : ℝ) * ((μ : ℝ) / (B : ℝ))) •
            (𝓕 (DICutoff.schwartzPhi DICutoff.order))
              (((K / (B : ℝ)) / (c : ℝ)) * ((if σ_pos then (p : ℤ) else -(p : ℤ) : ℤ) : ℝ))) *
          ∑ ρ_pos : Bool, ∑ j_m ∈ Finset.range J_m,
            ∑ n ∈ DIMellin.frequencyWindow ((a.natAbs : ℝ) * mScale j_m),
              offDiagGm a ρ_pos H_cur ω (mScale j_m)
                (e1p_crt e₁ e₂ * l2p_crt ℓ₁ ℓ₂) (e2p_crt e₁ e₂ * l1p_crt ℓ₁ ℓ₂) n *
                klSum c (if σ_pos then (p : ℤ) else -(p : ℤ)) (if ρ_pos then (n : ℤ) else -(n : ℤ)) r₂) := by
      intro c σ_pos k_l p
      rw [← reindex_h_sum_to_offDiagGm ha hH ω he1 he2 hl1 hl2 hJm
        (fun m => klSum c (if σ_pos then (p : ℤ) else -(p : ℤ)) m r₂)]
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun h₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun h₂ _ => by ring
    have hc1 : ∀ h₁ : ℤ,
        (∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ => h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) ≠ h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ)),
          ∑ c ∈ (Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter (fun c => c.Coprime (r * e0_crt e₁ e₂) ∧ c.Coprime r₂),
            ∑ σ_pos : Bool, ∑ k_l ∈ Finset.range (K_L + 1), ∑ p ∈ DIMellin.frequencyWindow (lScale k_l),
              positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
                ((cWeight ((c : ℝ) / (K * L)) : ℂ) * ((K / ((B : ℝ) * (c : ℝ)) : ℝ) : ℂ) *
                  ((Real.fourierChar (((if σ_pos then (p : ℤ) else -(p : ℤ) : ℤ) : ℝ) * ((μ : ℝ) / (B : ℝ))) •
                    (𝓕 (DICutoff.schwartzPhi DICutoff.order))
                      (((K / (B : ℝ)) / (c : ℝ)) * ((if σ_pos then (p : ℤ) else -(p : ℤ) : ℤ) : ℝ))) *
                    klSum c (if σ_pos then (p : ℤ) else -(p : ℤ)) (m_crt a h₁ h₂ e₁ e₂ ℓ₁ ℓ₂) r₂))) =
        ∑ c ∈ (Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter (fun c => c.Coprime (r * e0_crt e₁ e₂) ∧ c.Coprime r₂),
          ∑ σ_pos : Bool, ∑ k_l ∈ Finset.range (K_L + 1), ∑ p ∈ DIMellin.frequencyWindow (lScale k_l),
            ∑ h₂ ∈ (positiveFreq H_cur).filter (fun h₂ => h₁ * (e₁ : ℤ) * (ℓ₂ : ℤ) ≠ h₂ * (e₂ : ℤ) * (ℓ₁ : ℤ)),
              positiveFreqWeight H_cur ω h₁ * star (positiveFreqWeight H_cur ω h₂) *
                ((cWeight ((c : ℝ) / (K * L)) : ℂ) * ((K / ((B : ℝ) * (c : ℝ)) : ℝ) : ℂ) *
                  ((Real.fourierChar (((if σ_pos then (p : ℤ) else -(p : ℤ) : ℤ) : ℝ) * ((μ : ℝ) / (B : ℝ))) •
                    (𝓕 (DICutoff.schwartzPhi DICutoff.order))
                      (((K / (B : ℝ)) / (c : ℝ)) * ((if σ_pos then (p : ℤ) else -(p : ℤ) : ℤ) : ℝ))) *
                    klSum c (if σ_pos then (p : ℤ) else -(p : ℤ)) (m_crt a h₁ h₂ e₁ e₂ ℓ₁ ℓ₂) r₂)) := by
      intro h₁
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ_pos _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k_l _ => Finset.sum_comm
    simp_rw [hc1]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ_pos _ => ?_
    rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k_l _ => ?_
    rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => hsw c σ_pos k_l p
  rw [hdist, hpull1]

  let T (c : ℕ) : ℂ :=
    (cWeight ((c : ℝ) / (K * L)) : ℂ) * ((K / ((B : ℝ) * (c : ℝ)) : ℝ) : ℂ) *
      ∑ σ_pos : Bool, ∑ k_l ∈ Finset.range (K_L + 1), ∑ p ∈ DIMellin.frequencyWindow (lScale k_l),
        (Real.fourierChar (((if σ_pos then (p : ℤ) else -(p : ℤ) : ℤ) : ℝ) * ((μ : ℝ) / (B : ℝ))) •
          (𝓕 (DICutoff.schwartzPhi DICutoff.order))
            (((K / (B : ℝ)) / (c : ℝ)) * ((if σ_pos then (p : ℤ) else -(p : ℤ) : ℤ) : ℝ))) *
        ∑ ρ_pos : Bool, ∑ j_m ∈ Finset.range J_m,
          ∑ n ∈ DIMellin.frequencyWindow ((a.natAbs : ℝ) * mScale j_m),
            offDiagGm a ρ_pos H_cur ω (mScale j_m)
              (e1p_crt e₁ e₂ * l2p_crt ℓ₁ ℓ₂) (e2p_crt e₁ e₂ * l1p_crt ℓ₁ ℓ₂) n *
              klSum c (if σ_pos then (p : ℤ) else -(p : ℤ)) (if ρ_pos then (n : ℤ) else -(n : ℤ)) r₂
  change (∑ c ∈ (Finset.Icc 1 ⌊5 * (K * L)⌋₊).filter (fun c => c.Coprime (r * e0_crt e₁ e₂) ∧ c.Coprime r₂), T c) = _
  rw [stageAMid_mobius_general hre0_pos (by positivity) T]
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1

  have hT_expand : ∀ c' : ℕ, T (S * c') =
      ∑ σ_pos : Bool, ∑ ρ_pos : Bool, ∑ k_l ∈ Finset.range (K_L + 1), ∑ j_m ∈ Finset.range J_m,
        (cWeight (((S * c' : ℕ) : ℝ) / (K * L)) : ℂ) * ((K / ((B : ℝ) * ((S * c' : ℕ) : ℝ)) : ℝ) : ℂ) *
        ∑ p ∈ DIMellin.frequencyWindow (lScale k_l),
          let ℓ : ℤ := if σ_pos then (p : ℤ) else -(p : ℤ)
          (Real.fourierChar ((ℓ : ℝ) * ((μ : ℝ) / (B : ℝ))) •
            (𝓕 (DICutoff.schwartzPhi DICutoff.order)) (((K / (B : ℝ)) / ((S * c' : ℕ) : ℝ)) * (ℓ : ℝ))) *
          ∑ n ∈ DIMellin.frequencyWindow ((a.natAbs : ℝ) * mScale j_m),
            let m : ℤ := if ρ_pos then (n : ℤ) else -(n : ℤ)
            offDiagGm a ρ_pos H_cur ω (mScale j_m)
              (e1p_crt e₁ e₂ * l2p_crt ℓ₁ ℓ₂) (e2p_crt e₁ e₂ * l1p_crt ℓ₁ ℓ₂) n *
              klSum (S * c') ℓ m r₂ := by
    intro c'; dsimp only [T]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ_pos _ => ?_
    have h1 : ∀ k_l : ℕ,
        (∑ p ∈ DIMellin.frequencyWindow (lScale k_l),
          (Real.fourierChar (((if σ_pos then (p : ℤ) else -(p : ℤ) : ℤ) : ℝ) * ((μ : ℝ) / (B : ℝ))) •
            (𝓕 (DICutoff.schwartzPhi DICutoff.order))
              (((K / (B : ℝ)) / ((S * c' : ℕ) : ℝ)) * ((if σ_pos then (p : ℤ) else -(p : ℤ) : ℤ) : ℝ))) *
          ∑ ρ_pos : Bool, ∑ j_m ∈ Finset.range J_m,
            ∑ n ∈ DIMellin.frequencyWindow ((a.natAbs : ℝ) * mScale j_m),
              offDiagGm a ρ_pos H_cur ω (mScale j_m)
                (e1p_crt e₁ e₂ * l2p_crt ℓ₁ ℓ₂) (e2p_crt e₁ e₂ * l1p_crt ℓ₁ ℓ₂) n *
                klSum (S * c') (if σ_pos then (p : ℤ) else -(p : ℤ)) (if ρ_pos then (n : ℤ) else -(n : ℤ)) r₂) =
        ∑ ρ_pos : Bool, ∑ j_m ∈ Finset.range J_m, ∑ p ∈ DIMellin.frequencyWindow (lScale k_l),
          (Real.fourierChar (((if σ_pos then (p : ℤ) else -(p : ℤ) : ℤ) : ℝ) * ((μ : ℝ) / (B : ℝ))) •
            (𝓕 (DICutoff.schwartzPhi DICutoff.order))
              (((K / (B : ℝ)) / ((S * c' : ℕ) : ℝ)) * ((if σ_pos then (p : ℤ) else -(p : ℤ) : ℤ) : ℝ))) *
          ∑ n ∈ DIMellin.frequencyWindow ((a.natAbs : ℝ) * mScale j_m),
            offDiagGm a ρ_pos H_cur ω (mScale j_m)
              (e1p_crt e₁ e₂ * l2p_crt ℓ₁ ℓ₂) (e2p_crt e₁ e₂ * l1p_crt ℓ₁ ℓ₂) n *
              klSum (S * c') (if σ_pos then (p : ℤ) else -(p : ℤ)) (if ρ_pos then (n : ℤ) else -(n : ℤ)) r₂ := by
      intro k_l
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ_pos _ => Finset.sum_comm
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ_pos _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k_l _ => by rw [Finset.mul_sum]
  simp_rw [hT_expand]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun σ_pos _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ρ_pos _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k_l _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j_m _ => rfl




lemma card_mul_dvd_le {A B S : ℕ} (hS : 0 < S) :
    ((((Finset.Icc 1 A) ×ˢ (Finset.Icc 1 B)).filter (fun p : ℕ × ℕ => S ∣ p.1 * p.2)).card : ℝ) ≤
      ((A : ℝ) * (B : ℝ) / (S : ℝ)) * (S.divisors.card : ℝ) := by
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  have hcov : ((Finset.Icc 1 A) ×ˢ (Finset.Icc 1 B)).filter (fun p : ℕ × ℕ => S ∣ p.1 * p.2) ⊆
      S.divisors.biUnion (fun S₁ =>
        ((Finset.Icc 1 A).filter (fun a => S₁ ∣ a)) ×ˢ ((Finset.Icc 1 B).filter (fun b => (S / S₁) ∣ b))) := by
    intro ⟨a, b⟩ hab
    obtain ⟨hmem, hSdvd⟩ := Finset.mem_filter.mp hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hmem
    set S₁ := Nat.gcd S a
    have hS1_dvd : S₁ ∣ S := Nat.gcd_dvd_left S a
    have hS1_pos : 0 < S₁ := Nat.gcd_pos_of_pos_left a hS
    have hS2_dvd : (S / S₁) ∣ b := by
      have hcop : (S / S₁).Coprime (a / S₁) := Nat.coprime_div_gcd_div_gcd hS1_pos
      have h1 : S₁ * (S / S₁) ∣ S₁ * ((a / S₁) * b) := by
        rw [Nat.mul_div_cancel' hS1_dvd, ← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_right S a)]
        exact hSdvd
      exact hcop.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hS1_pos).mp h1)
    exact Finset.mem_biUnion.mpr ⟨S₁, Nat.mem_divisors.mpr ⟨hS1_dvd, hS.ne'⟩,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨ha, Nat.gcd_dvd_right S a⟩,
        Finset.mem_filter.mpr ⟨hb, hS2_dvd⟩⟩⟩
  have hcard_mul : ∀ M d : ℕ, 0 < d → (((Finset.Icc 1 M).filter (fun n => d ∣ n)).card : ℝ) ≤ (M : ℝ) / (d : ℝ) := by
    intro M d hd
    have hle : ((Finset.Icc 1 M).filter (fun n => d ∣ n)).card ≤ M / d := by
      have hinj : ((Finset.Icc 1 M).filter (fun n => d ∣ n)).card ≤ (Finset.Icc 1 (M / d)).card := by
        refine Finset.card_le_card_of_injOn (fun n => n / d) ?_ ?_
        · intro n hn
          obtain ⟨hIcc, hdn⟩ := Finset.mem_filter.mp hn
          have hm := Nat.mul_div_cancel' hdn
          have hn1 := (Finset.mem_Icc.mp hIcc).1
          have hpos : 1 ≤ n / d := by by_contra h0; have hz : n / d = 0 := Nat.eq_zero_of_not_pos (by omega); rw [hz, mul_zero] at hm; omega
          exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hpos, Nat.div_le_div_right (Finset.mem_Icc.mp hIcc).2⟩)
        · intro n₁ h1 n₂ h2 heq
          dsimp only at heq
          have hm1 := Nat.mul_div_cancel' (Finset.mem_filter.mp h1).2
          have hm2 := Nat.mul_div_cancel' (Finset.mem_filter.mp h2).2
          rw [← hm1, ← hm2, heq]
      simpa [Nat.card_Icc] using hinj
    exact (Nat.cast_le.mpr hle).trans (Nat.cast_div_le)
  calc ((((Finset.Icc 1 A) ×ˢ (Finset.Icc 1 B)).filter (fun p : ℕ × ℕ => S ∣ p.1 * p.2)).card : ℝ)
      ≤ ((S.divisors.biUnion (fun S₁ =>
          ((Finset.Icc 1 A).filter (fun a => S₁ ∣ a)) ×ˢ ((Finset.Icc 1 B).filter (fun b => (S / S₁) ∣ b)))).card : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card hcov)
    _ ≤ ∑ S₁ ∈ S.divisors, ((((Finset.Icc 1 A).filter (fun a => S₁ ∣ a)) ×ˢ
          ((Finset.Icc 1 B).filter (fun b => (S / S₁) ∣ b))).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ S₁ ∈ S.divisors, ((A : ℝ) * (B : ℝ) / (S : ℝ)) := by
        refine Finset.sum_le_sum fun S₁ hS1 => ?_
        have hS1_dvd := Nat.dvd_of_mem_divisors hS1
        have hS1_pos : 0 < S₁ := Nat.pos_of_mem_divisors hS1
        have hS2_pos : 0 < S / S₁ := by
          have h := Nat.mul_div_cancel' hS1_dvd
          by_contra h0; have hz := Nat.eq_zero_of_not_pos h0; rw [hz, mul_zero] at h; omega
        rw [Finset.card_product, Nat.cast_mul]
        calc (((Finset.Icc 1 A).filter (fun a => S₁ ∣ a)).card : ℝ) *
              (((Finset.Icc 1 B).filter (fun b => (S / S₁) ∣ b)).card : ℝ)
            ≤ ((A : ℝ) / (S₁ : ℝ)) * ((B : ℝ) / ((S / S₁ : ℕ) : ℝ)) :=
              mul_le_mul (hcard_mul A S₁ hS1_pos) (hcard_mul B (S / S₁) hS2_pos) (Nat.cast_nonneg _) (by positivity)
          _ = (A : ℝ) * (B : ℝ) / (S : ℝ) := by
              have hmul : (S₁ : ℝ) * ((S / S₁ : ℕ) : ℝ) = (S : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hS1_dvd
              rw [div_mul_div_comm, hmul]
    _ = ((A : ℝ) * (B : ℝ) / (S : ℝ)) * (S.divisors.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]


def idxEq (E L : ℝ) (R_cur k_e0 S : ℕ) : Finset OffLabel :=
  (validLabels E L R_cur).filter (fun x =>
    x.2.2.2.1 = x.2.2.2.2 ∧ e0_crt x.2.1 x.2.2.1 ∈ dyadicIco k_e0 ∧
    S ∣ x.1 * e0_crt x.2.1 x.2.2.1 ∧ (r2_crt x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).Coprime S)


def idxNe (E L : ℝ) (R_cur k_e0 k_n0 S : ℕ) : Finset OffLabel :=
  (validLabels E L R_cur).filter (fun x =>
    x.2.2.2.1 ≠ x.2.2.2.2 ∧ e0_crt x.2.1 x.2.2.1 ∈ dyadicIco k_e0 ∧
    n0_crt x.2.2.2.1 x.2.2.2.2 ∈ dyadicIco k_n0 ∧
    S ∣ x.1 * e0_crt x.2.1 x.2.2.1 ∧ (r2_crt x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).Coprime S)


theorem card_idxEq_le {E L : ℝ} {R_cur k_e0 S : ℕ} (hE : 1 ≤ E) (hL : 1 ≤ L) (hR : 1 ≤ R_cur) (hS : 0 < S) :
    ((idxEq E L R_cur k_e0 S).card : ℝ) ≤
      32 * (S.divisors.card : ℝ) * (((R_cur : ℝ) * ((2 ^ k_e0 : ℕ) : ℝ)) / (S : ℝ)) *
        (E / ((2 ^ k_e0 : ℕ) : ℝ)) ^ 2 * L := by
  set E₀ : ℕ := 2 ^ k_e0
  have hE0_pos : 0 < E₀ := Nat.one_le_pow _ 2 (by norm_num)
  have hE0R : (0 : ℝ) < (E₀ : ℝ) := by exact_mod_cast hE0_pos
  set E1_cap : ℕ := ⌊2 * E / (E₀ : ℝ)⌋₊
  set Box_re := ((Finset.Icc 1 (2 * R_cur)) ×ˢ (Finset.Icc 1 (2 * E₀))).filter (fun p : ℕ × ℕ => S ∣ p.1 * p.2)
  set Target := Box_re ×ˢ ((Finset.Icc 1 E1_cap) ×ˢ ((Finset.Icc 1 E1_cap) ×ˢ (Finset.Icc 1 ⌊2 * L⌋₊)))
  have hinj : (idxEq E L R_cur k_e0 S).card ≤ Target.card := by
    refine Finset.card_le_card_of_injOn (fun x =>
      ((x.1, e0_crt x.2.1 x.2.2.1), (e1p_crt x.2.1 x.2.2.1, (e2p_crt x.2.1 x.2.2.1, x.2.2.2.1)))) ?_ ?_
    · intro x hx
      obtain ⟨hval, _, he0_mem, hSdvd, _⟩ := Finset.mem_filter.mp hx
      obtain ⟨hr, he1, he2, hl1_ge2, _, _, _, _⟩ := mem_validLabels_pos hE hL hR hval
      obtain ⟨hmem_b, _⟩ := Finset.mem_filter.mp hval
      obtain ⟨hr_Ioc, h2⟩ := Finset.mem_product.mp hmem_b
      obtain ⟨he1_m, h3⟩ := Finset.mem_product.mp h2
      obtain ⟨he2_m, h4⟩ := Finset.mem_product.mp h3
      obtain ⟨hl1_m, _⟩ := Finset.mem_product.mp h4
      obtain ⟨he0_lo, he0_hi⟩ := Finset.mem_Ico.mp he0_mem
      have hre_mem : (x.1, e0_crt x.2.1 x.2.2.1) ∈ Box_re := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hr, (Finset.mem_Ioc.mp hr_Ioc).2⟩,
          Finset.mem_Icc.mpr ⟨e0_pos he1, by rw [pow_succ'] at he0_hi; omega⟩⟩, hSdvd⟩
      have he1p_le : e1p_crt x.2.1 x.2.2.1 ≤ E1_cap := by
        refine Nat.le_floor ((le_div_iff₀ hE0R).mpr ?_)
        have h1 : (x.2.1 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he1_m).1).2).trans
          (Nat.floor_le (by positivity))
        have h2' : (E₀ : ℝ) * (e1p_crt x.2.1 x.2.2.1 : ℝ) ≤ (x.2.1 : ℝ) := by
          have := Nat.mul_le_mul_right (e1p_crt x.2.1 x.2.2.1) he0_lo
          rw [e0_mul_e1p] at this; exact_mod_cast this
        linarith
      have he2p_le : e2p_crt x.2.1 x.2.2.1 ≤ E1_cap := by
        refine Nat.le_floor ((le_div_iff₀ hE0R).mpr ?_)
        have h1 : (x.2.2.1 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he2_m).1).2).trans
          (Nat.floor_le (by positivity))
        have h2' : (E₀ : ℝ) * (e2p_crt x.2.1 x.2.2.1 : ℝ) ≤ (x.2.2.1 : ℝ) := by
          have := Nat.mul_le_mul_right (e2p_crt x.2.1 x.2.2.1) he0_lo
          rw [e0_mul_e2p] at this; exact_mod_cast this
        linarith
      exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hre_mem, Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨e1p_pos he1, he1p_le⟩, Finset.mem_product.mpr
          ⟨Finset.mem_Icc.mpr ⟨e2p_pos he2, he2p_le⟩,
            Finset.mem_Icc.mpr ⟨le_trans (by norm_num : 1 ≤ 2) hl1_ge2, (Finset.mem_Ioc.mp hl1_m).2⟩⟩⟩⟩)
    · intro x hx y hy heq
      have h1 := congrArg (fun t => t.1.1) heq
      have h2 := congrArg (fun t => t.1.2) heq
      have h3 := congrArg (fun t => t.2.1) heq
      have h4 := congrArg (fun t => t.2.2.1) heq
      have h5 := congrArg (fun t => t.2.2.2) heq
      dsimp only at h1 h2 h3 h4 h5
      have hx_eq := (Finset.mem_filter.mp hx).2.1
      have hy_eq := (Finset.mem_filter.mp hy).2.1
      have he1_eq : x.2.1 = y.2.1 := by rw [← e0_mul_e1p x.2.1 x.2.2.1, ← e0_mul_e1p y.2.1 y.2.2.1, h2, h3]
      have he2_eq : x.2.2.1 = y.2.2.1 := by rw [← e0_mul_e2p x.2.1 x.2.2.1, ← e0_mul_e2p y.2.1 y.2.2.1, h2, h4]
      exact Prod.ext h1 (Prod.ext he1_eq (Prod.ext he2_eq (Prod.ext h5 (by rw [← hx_eq, ← hy_eq, h5]))))
  calc ((idxEq E L R_cur k_e0 S).card : ℝ)
      ≤ (Target.card : ℝ) := Nat.cast_le.mpr hinj
    _ = (Box_re.card : ℝ) * ((E1_cap : ℝ) * ((E1_cap : ℝ) * (⌊2 * L⌋₊ : ℝ))) := by
        dsimp only [Target]; simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul]
    _ ≤ (((2 * R_cur : ℕ) : ℝ) * ((2 * E₀ : ℕ) : ℝ) / (S : ℝ) * (S.divisors.card : ℝ)) *
          ((2 * E / (E₀ : ℝ)) * ((2 * E / (E₀ : ℝ)) * (2 * L))) := by
        have hre := card_mul_dvd_le (A := 2 * R_cur) (B := 2 * E₀) hS
        have hE1 : (E1_cap : ℝ) ≤ 2 * E / (E₀ : ℝ) := Nat.floor_le (by positivity)
        have hL2 : (⌊2 * L⌋₊ : ℝ) ≤ 2 * L := Nat.floor_le (by positivity)
        have h1 : (E1_cap : ℝ) * (⌊2 * L⌋₊ : ℝ) ≤ (2 * E / (E₀ : ℝ)) * (2 * L) :=
          mul_le_mul hE1 hL2 (Nat.cast_nonneg _) (by positivity)
        have h2 : (E1_cap : ℝ) * ((E1_cap : ℝ) * (⌊2 * L⌋₊ : ℝ)) ≤ (2 * E / (E₀ : ℝ)) * ((2 * E / (E₀ : ℝ)) * (2 * L)) :=
          mul_le_mul hE1 h1 (by positivity) (by positivity)
        exact mul_le_mul hre h2 (by positivity) (by positivity)
    _ = 32 * (S.divisors.card : ℝ) * (((R_cur : ℝ) * (E₀ : ℝ)) / (S : ℝ)) * (E / (E₀ : ℝ)) ^ 2 * L := by
        push_cast; ring


lemma card_mul_dvd_fixed_le {n : ℕ} (hn : 0 < n) (A B : Finset ℕ) :
    ((A ×ˢ B).filter (fun p : ℕ × ℕ => p.1 * p.2 ∣ n)).card ≤ n.divisors.card ^ 2 := by
  have hsub : (A ×ˢ B).filter (fun p : ℕ × ℕ => p.1 * p.2 ∣ n) ⊆ n.divisors ×ˢ n.divisors := by
    intro ⟨a, b⟩ hab
    have hdvd := (Finset.mem_filter.mp hab).2
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right a b).trans hdvd, hn.ne'⟩,
      Nat.mem_divisors.mpr ⟨(dvd_mul_left b a).trans hdvd, hn.ne'⟩⟩
  exact (Finset.card_le_card hsub).trans (by rw [Finset.card_product, sq])



theorem card_idxNe_le {E L T : ℝ} {R_cur k_e0 k_n0 S : ℕ}
    (hE : 1 ≤ E) (hL : 1 ≤ L) (hR : 1 ≤ R_cur) (hS : 0 < S) (hT : 1 ≤ T)
    (htau : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 2 * L → (n.divisors.card : ℝ) ≤ T) :
    ((idxNe E L R_cur k_e0 k_n0 S).card : ℝ) ≤
      64 * T ^ 2 * (L ^ 2 / ((2 ^ k_n0 : ℕ) : ℝ)) * (E / ((2 ^ k_e0 : ℕ) : ℝ)) ^ 2 / (S : ℝ) := by
  set E₀ : ℕ := 2 ^ k_e0
  set N₀ : ℕ := 2 ^ k_n0
  have hE0_pos : 0 < E₀ := Nat.one_le_pow _ 2 (by norm_num)
  have hN0_pos : 0 < N₀ := Nat.one_le_pow _ 2 (by norm_num)
  have hE0R : (0 : ℝ) < (E₀ : ℝ) := by exact_mod_cast hE0_pos
  have hN0R : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN0_pos
  have hSR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast hS
  set E1_cap : ℕ := ⌊2 * E / (E₀ : ℝ)⌋₊
  set L1_cap : ℕ := ⌊2 * L / (N₀ : ℝ)⌋₊

  let π_core (x : OffLabel) : ℕ × ℕ × ℕ × ℕ × ℕ :=
    (n0_crt x.2.2.2.1 x.2.2.2.2, e1p_crt x.2.1 x.2.2.1, e2p_crt x.2.1 x.2.2.1,
     l1p_crt x.2.2.2.1 x.2.2.2.2, l2p_crt x.2.2.2.1 x.2.2.2.2)
  set L_pairs := ((Finset.Icc 1 L1_cap) ×ˢ (Finset.Icc 1 L1_cap)).filter
    (fun p : ℕ × ℕ => p.1 ≠ p.2 ∧ (S : ℤ) ∣ (p.1 : ℤ) - (p.2 : ℤ))
  set Core := (Finset.Icc 1 (2 * N₀)) ×ˢ ((Finset.Icc 1 E1_cap) ×ˢ ((Finset.Icc 1 E1_cap) ×ˢ L_pairs))
  have hmaps : ∀ x ∈ idxNe E L R_cur k_e0 k_n0 S,
      (x.2.2.2.1.gcd x.2.2.2.2, (e1p_crt x.2.1 x.2.2.1, (e2p_crt x.2.1 x.2.2.1,
        (l1p_crt x.2.2.2.1 x.2.2.2.2, l2p_crt x.2.2.2.1 x.2.2.2.2)))) ∈ Core := by
    intro x hx
    obtain ⟨hval, hne, he0_m, hn0_m, hSdvd, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨hr, he1, he2, hl1_ge2, hl2_ge2, hcop1, _, hdvd_ell⟩ := mem_validLabels_pos hE hL hR hval
    obtain ⟨hmem_b, _⟩ := Finset.mem_filter.mp hval
    obtain ⟨_, h2⟩ := Finset.mem_product.mp hmem_b
    obtain ⟨he1_m, h3⟩ := Finset.mem_product.mp h2
    obtain ⟨he2_m, h4⟩ := Finset.mem_product.mp h3
    obtain ⟨hl1_m, hl2_m⟩ := Finset.mem_product.mp h4
    obtain ⟨he0_lo, _⟩ := Finset.mem_Ico.mp he0_m
    obtain ⟨hn0_lo, hn0_hi⟩ := Finset.mem_Ico.mp hn0_m
    have hlp_dvd := crt_div_lp_sub hcop1 hdvd_ell
    have hS_lp : (S : ℤ) ∣ (l1p_crt x.2.2.2.1 x.2.2.2.2 : ℤ) - (l2p_crt x.2.2.2.1 x.2.2.2.2 : ℤ) :=
      (Int.natCast_dvd_natCast.mpr hSdvd).trans hlp_dvd
    have hlp_ne : l1p_crt x.2.2.2.1 x.2.2.2.2 ≠ l2p_crt x.2.2.2.1 x.2.2.2.2 := by
      intro heq; apply hne
      have h1 := n0_mul_l1p x.2.2.2.1 x.2.2.2.2; have h2 := n0_mul_l2p x.2.2.2.1 x.2.2.2.2
      rw [heq] at h1; exact h1.symm.trans h2
    have he1p_le : e1p_crt x.2.1 x.2.2.1 ≤ E1_cap := Nat.le_floor ((le_div_iff₀ hE0R).mpr (by
      have h1 : (x.2.1 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he1_m).1).2).trans (Nat.floor_le (by positivity))
      have h2' := Nat.mul_le_mul_right (e1p_crt x.2.1 x.2.2.1) he0_lo; rw [e0_mul_e1p] at h2'
      linarith [show (E₀ : ℝ) * (e1p_crt x.2.1 x.2.2.1 : ℝ) ≤ (x.2.1 : ℝ) by exact_mod_cast h2']))
    have he2p_le : e2p_crt x.2.1 x.2.2.1 ≤ E1_cap := Nat.le_floor ((le_div_iff₀ hE0R).mpr (by
      have h1 : (x.2.2.1 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he2_m).1).2).trans (Nat.floor_le (by positivity))
      have h2' := Nat.mul_le_mul_right (e2p_crt x.2.1 x.2.2.1) he0_lo; rw [e0_mul_e2p] at h2'
      linarith [show (E₀ : ℝ) * (e2p_crt x.2.1 x.2.2.1 : ℝ) ≤ (x.2.2.1 : ℝ) by exact_mod_cast h2']))
    have hl1p_le : l1p_crt x.2.2.2.1 x.2.2.2.2 ≤ L1_cap := Nat.le_floor ((le_div_iff₀ hN0R).mpr (by
      have h1 : (x.2.2.2.1 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl1_m).2).trans (Nat.floor_le (by positivity))
      have h2' := Nat.mul_le_mul_right (l1p_crt x.2.2.2.1 x.2.2.2.2) hn0_lo; rw [n0_mul_l1p] at h2'
      linarith [show (N₀ : ℝ) * (l1p_crt x.2.2.2.1 x.2.2.2.2 : ℝ) ≤ (x.2.2.2.1 : ℝ) by exact_mod_cast h2']))
    have hl2p_le : l2p_crt x.2.2.2.1 x.2.2.2.2 ≤ L1_cap := Nat.le_floor ((le_div_iff₀ hN0R).mpr (by
      have h1 : (x.2.2.2.2 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl2_m).2).trans (Nat.floor_le (by positivity))
      have h2' := Nat.mul_le_mul_right (l2p_crt x.2.2.2.1 x.2.2.2.2) hn0_lo; rw [n0_mul_l2p] at h2'
      linarith [show (N₀ : ℝ) * (l2p_crt x.2.2.2.1 x.2.2.2.2 : ℝ) ≤ (x.2.2.2.2 : ℝ) by exact_mod_cast h2']))
    have hn0_ub : n0_crt x.2.2.2.1 x.2.2.2.2 ≤ 2 * N₀ := by
      dsimp only [N₀]; rw [pow_succ'] at hn0_hi; omega
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨n0_pos (Nat.lt_of_lt_of_le (by norm_num) hl1_ge2), hn0_ub⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨e1p_pos he1, he1p_le⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨e2p_pos he2, he2p_le⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨l1p_pos (Nat.lt_of_lt_of_le (by norm_num) hl1_ge2), hl1p_le⟩,
            Finset.mem_Icc.mpr ⟨l2p_pos (Nat.lt_of_lt_of_le (by norm_num) hl2_ge2), hl2p_le⟩⟩, hlp_ne, hS_lp⟩⟩⟩⟩

  have hfib : ∀ y ∈ Core,
      (((idxNe E L R_cur k_e0 k_n0 S).filter (fun x =>
        (x.2.2.2.1.gcd x.2.2.2.2, (e1p_crt x.2.1 x.2.2.1, (e2p_crt x.2.1 x.2.2.1,
          (l1p_crt x.2.2.2.1 x.2.2.2.2, l2p_crt x.2.2.2.1 x.2.2.2.2)))) = y)).card : ℝ) ≤ T ^ 2 := by
    intro y hy
    obtain ⟨_, hy2⟩ := Finset.mem_product.mp hy
    obtain ⟨_, hy3⟩ := Finset.mem_product.mp hy2
    obtain ⟨_, hlp_m⟩ := Finset.mem_product.mp hy3
    obtain ⟨hlp_p, hlp_ne, _⟩ := Finset.mem_filter.mp hlp_m
    obtain ⟨hl1p_m, hl2p_m⟩ := Finset.mem_product.mp hlp_p
    set diff_n : ℕ := ((y.2.2.2.1 : ℤ) - (y.2.2.2.2 : ℤ)).natAbs
    have hdiff_pos : 0 < diff_n := Int.natAbs_pos.mpr (by omega)
    have hdiff_le : (diff_n : ℝ) ≤ 2 * L := by
      have h1 : diff_n ≤ max y.2.2.2.1 y.2.2.2.2 := by dsimp only [diff_n]; omega
      have h2 : max y.2.2.2.1 y.2.2.2.2 ≤ L1_cap := max_le (Finset.mem_Icc.mp hl1p_m).2 (Finset.mem_Icc.mp hl2p_m).2
      have h3 : (L1_cap : ℝ) ≤ 2 * L / (N₀ : ℝ) := Nat.floor_le (by positivity)
      have h4 : 2 * L / (N₀ : ℝ) ≤ 2 * L := div_le_self (by positivity) (by exact_mod_cast hN0_pos)
      exact (Nat.cast_le.mpr (h1.trans h2)).trans (h3.trans h4)
    have hcard_le : ((idxNe E L R_cur k_e0 k_n0 S).filter (fun x =>
          (x.2.2.2.1.gcd x.2.2.2.2, (e1p_crt x.2.1 x.2.2.1, (e2p_crt x.2.1 x.2.2.1,
            (l1p_crt x.2.2.2.1 x.2.2.2.2, l2p_crt x.2.2.2.1 x.2.2.2.2)))) = y)).card ≤
        (diff_n.divisors ×ˢ diff_n.divisors).card := by
      refine Finset.card_le_card_of_injOn (fun x => (x.1, e0_crt x.2.1 x.2.2.1)) ?_ ?_
      · intro x hx
        obtain ⟨hx_ne, hyeq⟩ := Finset.mem_filter.mp hx
        have hval := (Finset.mem_filter.mp hx_ne).1
        obtain ⟨_, _, _, _, _, hcop1, _, hdvd_ell⟩ := mem_validLabels_pos hE hL hR hval
        have hlp_dvd := crt_div_lp_sub hcop1 hdvd_ell
        have hl1_eq : l1p_crt x.2.2.2.1 x.2.2.2.2 = y.2.2.2.1 := congrArg (fun t => t.2.2.2.1) hyeq
        have hl2_eq : l2p_crt x.2.2.2.1 x.2.2.2.2 = y.2.2.2.2 := congrArg (fun t => t.2.2.2.2) hyeq
        rw [hl1_eq, hl2_eq] at hlp_dvd
        have hnat : x.1 * e0_crt x.2.1 x.2.2.1 ∣ diff_n := by
          have ht := Int.natAbs_dvd_natAbs.mpr hlp_dvd; rwa [Int.natAbs_natCast] at ht
        exact Finset.mem_coe.mpr (Finset.mem_product.mpr
          ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans hnat, hdiff_pos.ne'⟩,
           Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans hnat, hdiff_pos.ne'⟩⟩)
      · intro x hx z hz heq
        have hyx := (Finset.mem_filter.mp hx).2
        have hyz := (Finset.mem_filter.mp hz).2
        have hxy : (x.2.2.2.1.gcd x.2.2.2.2, (e1p_crt x.2.1 x.2.2.1, (e2p_crt x.2.1 x.2.2.1,
            (l1p_crt x.2.2.2.1 x.2.2.2.2, l2p_crt x.2.2.2.1 x.2.2.2.2)))) =
          (z.2.2.2.1.gcd z.2.2.2.2, (e1p_crt z.2.1 z.2.2.1, (e2p_crt z.2.1 z.2.2.1,
            (l1p_crt z.2.2.2.1 z.2.2.2.2, l2p_crt z.2.2.2.1 z.2.2.2.2)))) := hyx.trans hyz.symm
        have hr_eq : x.1 = z.1 := congrArg (fun p : ℕ × ℕ => p.1) heq
        have he0_eq : e0_crt x.2.1 x.2.2.1 = e0_crt z.2.1 z.2.2.1 := congrArg (fun p : ℕ × ℕ => p.2) heq
        have hn0_eq : n0_crt x.2.2.2.1 x.2.2.2.2 = n0_crt z.2.2.2.1 z.2.2.2.2 := congrArg (fun t => t.1) hxy
        have he1p_eq : e1p_crt x.2.1 x.2.2.1 = e1p_crt z.2.1 z.2.2.1 := congrArg (fun t => t.2.1) hxy
        have he2p_eq : e2p_crt x.2.1 x.2.2.1 = e2p_crt z.2.1 z.2.2.1 := congrArg (fun t => t.2.2.1) hxy
        have hl1p_eq : l1p_crt x.2.2.2.1 x.2.2.2.2 = l1p_crt z.2.2.2.1 z.2.2.2.2 := congrArg (fun t => t.2.2.2.1) hxy
        have hl2p_eq : l2p_crt x.2.2.2.1 x.2.2.2.2 = l2p_crt z.2.2.2.1 z.2.2.2.2 := congrArg (fun t => t.2.2.2.2) hxy
        exact Prod.ext hr_eq (Prod.ext (by rw [← e0_mul_e1p x.2.1 x.2.2.1, ← e0_mul_e1p z.2.1 z.2.2.1, he0_eq, he1p_eq])
          (Prod.ext (by rw [← e0_mul_e2p x.2.1 x.2.2.1, ← e0_mul_e2p z.2.1 z.2.2.1, he0_eq, he2p_eq])
            (Prod.ext (by rw [← n0_mul_l1p x.2.2.2.1 x.2.2.2.2, ← n0_mul_l1p z.2.2.2.1 z.2.2.2.2, hn0_eq, hl1p_eq])
              (by rw [← n0_mul_l2p x.2.2.2.1 x.2.2.2.2, ← n0_mul_l2p z.2.2.2.1 z.2.2.2.2, hn0_eq, hl2p_eq]))))
    have htau_d := htau diff_n hdiff_pos hdiff_le
    calc (((idxNe E L R_cur k_e0 k_n0 S).filter _).card : ℝ)
        ≤ ((diff_n.divisors ×ˢ diff_n.divisors).card : ℝ) := Nat.cast_le.mpr hcard_le
      _ = (diff_n.divisors.card : ℝ) ^ 2 := by rw [Finset.card_product, Nat.cast_mul, sq]
      _ ≤ T ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) htau_d 2

  have hLp_card : (L_pairs.card : ℝ) ≤ 2 * (L1_cap : ℝ) ^ 2 / (S : ℝ) := by
    have hsum_l1 : L_pairs.card = ∑ a ∈ Finset.Icc 1 L1_cap,
        ((Finset.Icc 1 L1_cap).filter (fun b => a ≠ b ∧ (S : ℤ) ∣ (a : ℤ) - (b : ℤ))).card := by
      dsimp only [L_pairs]; simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    have hper_a : ∀ a ∈ Finset.Icc 1 L1_cap,
        (((Finset.Icc 1 L1_cap).filter (fun b => a ≠ b ∧ (S : ℤ) ∣ (a : ℤ) - (b : ℤ))).card : ℝ) ≤
          2 * (L1_cap : ℝ) / (S : ℝ) := by
      intro a ha
      have hsub_u : (Finset.Icc 1 L1_cap).filter (fun b => a ≠ b ∧ (S : ℤ) ∣ (a : ℤ) - (b : ℤ)) ⊆
          (Finset.Icc 1 (L1_cap / S)).image (fun t => a + S * t) ∪
          (Finset.Icc 1 (L1_cap / S)).image (fun t => a - S * t) := by
        intro b hb
        obtain ⟨hb_Icc, hne_ab, hSdvd⟩ := Finset.mem_filter.mp hb
        obtain ⟨k, hk⟩ := hSdvd
        have ha_le := (Finset.mem_Icc.mp ha).2
        have hb_le := (Finset.mem_Icc.mp hb_Icc).2
        rcases lt_or_gt_of_ne hne_ab with hlt | hgt
        · have hk_neg : k < 0 := by nlinarith
          have hSk : ((S * (-k).toNat : ℕ) : ℤ) = (b : ℤ) - (a : ℤ) := by
            rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega)]; linarith
          have hSk_nat : S * (-k).toNat = b - a := by omega
          refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(-k).toNat, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, by omega⟩)
          exact (Nat.le_div_iff_mul_le hS).mpr (by rw [mul_comm]; omega)
        · have hk_pos : 0 < k := by nlinarith
          have hSk : ((S * k.toNat : ℕ) : ℤ) = (a : ℤ) - (b : ℤ) := by
            rw [Nat.cast_mul, Int.toNat_of_nonneg (by omega)]; linarith
          have hSk_nat : S * k.toNat = a - b := by omega
          refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k.toNat, Finset.mem_Icc.mpr ⟨by omega, ?_⟩, by omega⟩)
          exact (Nat.le_div_iff_mul_le hS).mpr (by rw [mul_comm]; omega)
      have hle : ((Finset.Icc 1 L1_cap).filter (fun b => a ≠ b ∧ (S : ℤ) ∣ (a : ℤ) - (b : ℤ))).card ≤
          2 * (L1_cap / S) := by
        calc _ ≤ ((Finset.Icc 1 (L1_cap / S)).image (fun t => a + S * t) ∪
                  (Finset.Icc 1 (L1_cap / S)).image (fun t => a - S * t)).card := Finset.card_le_card hsub_u
          _ ≤ ((Finset.Icc 1 (L1_cap / S)).image (fun t => a + S * t)).card +
              ((Finset.Icc 1 (L1_cap / S)).image (fun t => a - S * t)).card := Finset.card_union_le _ _
          _ ≤ (Finset.Icc 1 (L1_cap / S)).card + (Finset.Icc 1 (L1_cap / S)).card :=
              Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = 2 * (L1_cap / S) := by simp [Nat.card_Icc]; ring
      calc (((Finset.Icc 1 L1_cap).filter _).card : ℝ)
          ≤ ((2 * (L1_cap / S) : ℕ) : ℝ) := Nat.cast_le.mpr hle
        _ = 2 * ((L1_cap / S : ℕ) : ℝ) := by push_cast; ring
        _ ≤ 2 * ((L1_cap : ℝ) / (S : ℝ)) := mul_le_mul_of_nonneg_left Nat.cast_div_le (by norm_num)
        _ = 2 * (L1_cap : ℝ) / (S : ℝ) := by ring
    rw [hsum_l1, Nat.cast_sum]
    calc (∑ a ∈ Finset.Icc 1 L1_cap, (((Finset.Icc 1 L1_cap).filter _).card : ℝ))
        ≤ ∑ _a ∈ Finset.Icc 1 L1_cap, (2 * (L1_cap : ℝ) / (S : ℝ)) := Finset.sum_le_sum hper_a
      _ = (L1_cap : ℝ) * (2 * (L1_cap : ℝ) / (S : ℝ)) := by simp [Nat.card_Icc]
      _ = 2 * (L1_cap : ℝ) ^ 2 / (S : ℝ) := by ring

  have hfib_sum : ((idxNe E L R_cur k_e0 k_n0 S).card : ℝ) =
      ∑ y ∈ Core, (((idxNe E L R_cur k_e0 k_n0 S).filter (fun x =>
        (x.2.2.2.1.gcd x.2.2.2.2, (e1p_crt x.2.1 x.2.2.1, (e2p_crt x.2.1 x.2.2.1,
          (l1p_crt x.2.2.2.1 x.2.2.2.2, l2p_crt x.2.2.2.1 x.2.2.2.2)))) = y)).card : ℝ) := by
    have h1 := Finset.card_eq_sum_card_fiberwise (f := fun x : OffLabel =>
      (x.2.2.2.1.gcd x.2.2.2.2, (e1p_crt x.2.1 x.2.2.1, (e2p_crt x.2.1 x.2.2.1,
        (l1p_crt x.2.2.2.1 x.2.2.2.2, l2p_crt x.2.2.2.1 x.2.2.2.2))))) (s := idxNe E L R_cur k_e0 k_n0 S) (t := Core)
      (fun x hx => Finset.mem_coe.mpr (hmaps x hx))
    exact_mod_cast h1
  rw [hfib_sum]
  calc (∑ y ∈ Core, _)
      ≤ ∑ _y ∈ Core, T ^ 2 := Finset.sum_le_sum hfib
    _ = (Core.card : ℝ) * T ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = (((2 * N₀ : ℕ) : ℝ) * ((E1_cap : ℝ) * ((E1_cap : ℝ) * (L_pairs.card : ℝ)))) * T ^ 2 := by
        dsimp only [Core]; simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul]
    _ ≤ ((2 * (N₀ : ℝ)) * ((2 * E / (E₀ : ℝ)) * ((2 * E / (E₀ : ℝ)) * (2 * (2 * L / (N₀ : ℝ)) ^ 2 / (S : ℝ))))) * T ^ 2 := by
        have hE1 : (E1_cap : ℝ) ≤ 2 * E / (E₀ : ℝ) := Nat.floor_le (by positivity)
        have hL1 : (L1_cap : ℝ) ≤ 2 * L / (N₀ : ℝ) := Nat.floor_le (by positivity)
        have hLp : (L_pairs.card : ℝ) ≤ 2 * (2 * L / (N₀ : ℝ)) ^ 2 / (S : ℝ) :=
          hLp_card.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hL1 2) (by norm_num)) hSR.le)
        push_cast
        gcongr
    _ = 64 * T ^ 2 * (L ^ 2 / (N₀ : ℝ)) * (E / (E₀ : ℝ)) ^ 2 / (S : ℝ) := by
        field_simp [hN0R.ne', hE0R.ne', hSR.ne']; ring




lemma norm_offDiagGm_le_pairCount (a : ℤ) (_ha : a ≠ 0) (ρ_pos : Bool) {H_cur : ℕ} (hH : 1 ≤ H_cur)
    (ω P_m : ℝ) {u v : ℕ} (hcop : u.Coprime v) {L_uv : ℝ} (hLuv : 1 ≤ L_uv)
    (hu_lo : L_uv ≤ 4 * (u : ℝ)) (hv_lo : L_uv ≤ 4 * (v : ℝ)) (n : ℕ) :
    let u' := if (0 < a) == ρ_pos then u else v
    let v' := if (0 < a) == ρ_pos then v else u
    ‖offDiagGm a ρ_pos H_cur ω P_m u v n‖ ≤
      positiveBudget ^ 2 *
        ((((positiveFreq H_cur) ×ˢ (positiveFreq H_cur)).filter
          (fun p : ℤ × ℤ => a.natAbs ∣ n ∧ (u' : ℤ) * p.1 - (v' : ℤ) * p.2 = ((n / a.natAbs : ℕ) : ℤ))).card : ℝ) ∧
    ‖offDiagGm a ρ_pos H_cur ω P_m u v n‖ ≤
      100 * positiveBudget ^ 2 * (1 + (H_cur : ℝ) / L_uv) := by
  intro u' v'
  have hB : 0 ≤ positiveBudget := positiveBudget_nonneg
  have h1 : ‖offDiagGm a ρ_pos H_cur ω P_m u v n‖ ≤
      positiveBudget ^ 2 *
        ((((positiveFreq H_cur) ×ˢ (positiveFreq H_cur)).filter
          (fun p : ℤ × ℤ => a.natAbs ∣ n ∧ (u' : ℤ) * p.1 - (v' : ℤ) * p.2 = ((n / a.natAbs : ℕ) : ℤ))).card : ℝ) := by
    by_cases hdvd : a.natAbs ∣ n
    · have hmain : ∀ (u0 v0 : ℕ) (α0 β0 : ℝ),
          ‖polarColumn a.natAbs (positiveFreq H_cur) (positiveFreq H_cur)
            u0 v0 (H_cur : ℝ) ((a.natAbs : ℝ) * P_m) α0 β0 positiveBand positiveBand n‖ ≤
          positiveBudget ^ 2 *
            ((((positiveFreq H_cur) ×ˢ (positiveFreq H_cur)).filter
              (fun p : ℤ × ℤ => a.natAbs ∣ n ∧ (u0 : ℤ) * p.1 - (v0 : ℤ) * p.2 = ((n / a.natAbs : ℕ) : ℤ))).card : ℝ) := by
        intro u0 v0 α0 β0
        rw [polarColumn_of_dvd hdvd, norm_mul, Complex.norm_real, Real.norm_of_nonneg (χ_nonneg _)]
        refine (mul_le_of_le_one_left (norm_nonneg _) (χ_le_one _)).trans ?_
        unfold packet step
        rw [← Finset.sum_product']
        have hrew : (∑ p ∈ (positiveFreq H_cur) ×ˢ (positiveFreq H_cur),
              if (u0 : ℤ) * p.1 - (v0 : ℤ) * p.2 = ((n / a.natAbs : ℕ) : ℤ) then
                (positiveBand ((p.1 : ℝ) / (H_cur : ℝ)) * phase ((p.1 : ℝ) * α0)) *
                (positiveBand ((p.2 : ℝ) / (H_cur : ℝ)) * phase ((p.2 : ℝ) * β0)) else 0) =
            ∑ p ∈ ((positiveFreq H_cur) ×ˢ (positiveFreq H_cur)).filter
                (fun p : ℤ × ℤ => a.natAbs ∣ n ∧ (u0 : ℤ) * p.1 - (v0 : ℤ) * p.2 = ((n / a.natAbs : ℕ) : ℤ)),
              (positiveBand ((p.1 : ℝ) / (H_cur : ℝ)) * phase ((p.1 : ℝ) * α0)) *
              (positiveBand ((p.2 : ℝ) / (H_cur : ℝ)) * phase ((p.2 : ℝ) * β0)) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p _ => by simp [hdvd]
        rw [hrew]
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun p _ => ?_).trans (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
        rw [norm_mul, norm_mul, norm_mul, norm_phase, norm_phase, mul_one, mul_one, sq]
        exact mul_le_mul (positiveBand_size _) (positiveBand_size _) (norm_nonneg _) hB
      unfold offDiagGm; dsimp only [u', v']; split_ifs
      · exact hmain u v ω (-ω)
      · exact hmain v u (-ω) ω
    · unfold offDiagGm; split_ifs <;> rw [polarColumn_of_not_dvd hdvd, norm_zero] <;> positivity

  have hcard : ((((positiveFreq H_cur) ×ˢ (positiveFreq H_cur)).filter
        (fun p : ℤ × ℤ => a.natAbs ∣ n ∧ (u' : ℤ) * p.1 - (v' : ℤ) * p.2 = ((n / a.natAbs : ℕ) : ℤ))).card : ℝ) ≤
      100 * (1 + (H_cur : ℝ) / L_uv) := by
    have hcop' : u'.Coprime v' := by dsimp only [u', v']; split_ifs; exact hcop; exact hcop.symm
    have hv'_lo : L_uv ≤ 4 * (v' : ℝ) := by dsimp only [v']; split_ifs; exact hv_lo; exact hu_lo
    have hv'_pos : 0 < v' := by
      have : (0 : ℝ) < (v' : ℝ) := by linarith
      exact_mod_cast this
    set S_sol := ((positiveFreq H_cur) ×ˢ (positiveFreq H_cur)).filter
      (fun p : ℤ × ℤ => a.natAbs ∣ n ∧ (u' : ℤ) * p.1 - (v' : ℤ) * p.2 = ((n / a.natAbs : ℕ) : ℤ))
    by_cases hne : S_sol.Nonempty
    · obtain ⟨p₀, hp₀⟩ := hne
      have hp0_eq := (Finset.mem_filter.mp hp₀).2.2
      have hcard_le : S_sol.card ≤ (Finset.Icc (-(⌊(2 * (H_cur : ℝ)) / (v' : ℝ)⌋₊ : ℤ))
          (⌊(2 * (H_cur : ℝ)) / (v' : ℝ)⌋₊ : ℤ)).card := by
        refine Finset.card_le_card_of_injOn (fun p : ℤ × ℤ => (p.1 - p₀.1) / (v' : ℤ)) ?_ ?_
        · intro p hp
          have hp_eq := (Finset.mem_filter.mp hp).2.2
          have hdvd_v : (v' : ℤ) ∣ p.1 - p₀.1 := by
            have hmul : (v' : ℤ) ∣ (u' : ℤ) * (p.1 - p₀.1) := ⟨p.2 - p₀.2, by linarith⟩
            exact (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast]; exact hcop'.symm)).dvd_of_dvd_mul_left hmul
          have hq_mul : (v' : ℤ) * ((p.1 - p₀.1) / (v' : ℤ)) = p.1 - p₀.1 := Int.mul_ediv_cancel' hdvd_v
          have h1 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
          have h0 := Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp₀).1).1
          have habs : |((p.1 - p₀.1) / (v' : ℤ) : ℤ)| ≤ ⌊(2 * (H_cur : ℝ)) / (v' : ℝ)⌋₊ := by
            have hvR : (0 : ℝ) < (v' : ℝ) := by exact_mod_cast hv'_pos
            have hqR : |(((p.1 - p₀.1) / (v' : ℤ) : ℤ) : ℝ)| ≤ (2 * (H_cur : ℝ)) / (v' : ℝ) := by
              rw [le_div_iff₀ hvR]
              have hcast := congrArg (fun z : ℤ => |(z : ℝ)|) hq_mul
              simp only [Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos hvR] at hcast
              rw [mul_comm, hcast]
              have hdiff : |(p.1 - p₀.1 : ℤ)| ≤ 2 * (H_cur : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
              exact_mod_cast hdiff
            have hcast_abs : (((p.1 - p₀.1) / (v' : ℤ)).natAbs : ℝ) = |(((p.1 - p₀.1) / (v' : ℤ) : ℤ) : ℝ)| := by
              rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            have hnat : ((p.1 - p₀.1) / (v' : ℤ)).natAbs ≤ ⌊(2 * (H_cur : ℝ)) / (v' : ℝ)⌋₊ :=
              Nat.le_floor (hcast_abs.symm ▸ hqR)
            rw [Int.abs_eq_natAbs]
            exact Int.ofNat_le.mpr hnat
          exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr (abs_le.mp habs))
        · intro p₁ hp₁ p₂ hp₂ heq
          have h1_eq := (Finset.mem_filter.mp hp₁).2.2
          have h2_eq := (Finset.mem_filter.mp hp₂).2.2
          have hd1 : (v' : ℤ) ∣ p₁.1 - p₀.1 :=
            (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast]; exact hcop'.symm)).dvd_of_dvd_mul_left
              ⟨p₁.2 - p₀.2, by linarith⟩
          have hd2 : (v' : ℤ) ∣ p₂.1 - p₀.1 :=
            (Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast]; exact hcop'.symm)).dvd_of_dvd_mul_left
              ⟨p₂.2 - p₀.2, by linarith⟩
          have hp1_eq : p₁.1 = p₂.1 := by
            have := congrArg (fun z : ℤ => (v' : ℤ) * z) heq
            dsimp only at this
            rw [Int.mul_ediv_cancel' hd1, Int.mul_ediv_cancel' hd2] at this; omega
          have hp2_eq : p₁.2 = p₂.2 := by
            have hvne : (v' : ℤ) ≠ 0 := by exact_mod_cast hv'_pos.ne'
            exact mul_left_cancel₀ hvne (by rw [hp1_eq] at h1_eq; linarith)
          exact Prod.ext hp1_eq hp2_eq
      have hcard_Icc : ((Finset.Icc (-(⌊(2 * (H_cur : ℝ)) / (v' : ℝ)⌋₊ : ℤ))
          (⌊(2 * (H_cur : ℝ)) / (v' : ℝ)⌋₊ : ℤ)).card : ℝ) ≤ 1 + 2 * ((2 * (H_cur : ℝ)) / (v' : ℝ)) := by
        rw [Int.card_Icc]
        have h1 : ((⌊(2 * (H_cur : ℝ)) / (v' : ℝ)⌋₊ : ℤ) + 1 - -(⌊(2 * (H_cur : ℝ)) / (v' : ℝ)⌋₊ : ℤ)).toNat =
            2 * ⌊(2 * (H_cur : ℝ)) / (v' : ℝ)⌋₊ + 1 := by omega
        rw [h1]; push_cast
        linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ (2 * (H_cur : ℝ)) / (v' : ℝ))]
      have hdiv_le : (2 * (H_cur : ℝ)) / (v' : ℝ) ≤ 8 * ((H_cur : ℝ) / L_uv) := by
        have hvR : (0 : ℝ) < (v' : ℝ) := by exact_mod_cast hv'_pos
        have hLpos : 0 < L_uv := by linarith
        rw [show 8 * ((H_cur : ℝ) / L_uv) = (8 * (H_cur : ℝ)) / L_uv by ring, div_le_div_iff₀ hvR hLpos]
        nlinarith
      have hHL_nn : 0 ≤ (H_cur : ℝ) / L_uv := div_nonneg (Nat.cast_nonneg _) (by linarith)
      exact (Nat.cast_le.mpr hcard_le).trans (hcard_Icc.trans (by linarith [hdiv_le, hHL_nn]))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
  exact ⟨h1, h1.trans (mul_le_mul_of_nonneg_left hcard (sq_nonneg _)|>.trans_eq (by ring))⟩


theorem eb_eq_bound {a : ℤ} (ha : a ≠ 0) (ρ_pos : Bool) {E L : ℝ} {R_cur H_cur k_e0 S : ℕ}
    (hE : 1 ≤ E) (hL : 1 ≤ L) (hR : 1 ≤ R_cur) (hH : 1 ≤ H_cur) (ω P_m : ℝ) :
    let L_uv : ℝ := max 1 (E / ((2 ^ k_e0 : ℕ) : ℝ))
    (∑ x ∈ idxEq E L R_cur k_e0 S,
      ∑ n ∈ DIMellin.frequencyWindow ((a.natAbs : ℝ) * P_m),
        ‖offDiagGm a ρ_pos H_cur ω P_m
          (e1p_crt x.2.1 x.2.2.1 * l2p_crt x.2.2.2.1 x.2.2.2.2)
          (e2p_crt x.2.1 x.2.2.1 * l1p_crt x.2.2.2.1 x.2.2.2.2) n‖ ^ 2) ≤
      400 * positiveBudget ^ 4 * ((idxEq E L R_cur k_e0 S).card : ℝ) *
        (H_cur : ℝ) ^ 2 * (1 + (H_cur : ℝ) / L_uv) := by
  intro L_uv
  have hLuv1 : 1 ≤ L_uv := le_max_left _ _
  have hB : 0 ≤ positiveBudget := positiveBudget_nonneg
  have hper : ∀ x ∈ idxEq E L R_cur k_e0 S,
      (∑ n ∈ DIMellin.frequencyWindow ((a.natAbs : ℝ) * P_m),
        ‖offDiagGm a ρ_pos H_cur ω P_m
          (e1p_crt x.2.1 x.2.2.1 * l2p_crt x.2.2.2.1 x.2.2.2.2)
          (e2p_crt x.2.1 x.2.2.1 * l1p_crt x.2.2.2.1 x.2.2.2.2) n‖ ^ 2) ≤
      400 * positiveBudget ^ 4 * (H_cur : ℝ) ^ 2 * (1 + (H_cur : ℝ) / L_uv) := by
    intro x hx
    obtain ⟨hval, hleq, he0_m, _, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨_, he1, he2, hl1_ge2, _, _, _, _⟩ := mem_validLabels_pos hE hL hR hval
    have hl1p1 : l1p_crt x.2.2.2.1 x.2.2.2.2 = 1 := by
      unfold l1p_crt; rw [hleq, Nat.gcd_self, Nat.div_self (by omega)]
    have hl2p1 : l2p_crt x.2.2.2.1 x.2.2.2.2 = 1 := by
      unfold l2p_crt; rw [hleq, Nat.gcd_self, Nat.div_self (by omega)]
    set u := e1p_crt x.2.1 x.2.2.1 * l2p_crt x.2.2.2.1 x.2.2.2.2
    set v := e2p_crt x.2.1 x.2.2.1 * l1p_crt x.2.2.2.1 x.2.2.2.2
    have hcop_uv : u.Coprime v := by
      dsimp only [u, v]; rw [hl1p1, hl2p1, mul_one, mul_one]; exact e1p_coprime_e2p he1
    obtain ⟨hmem_b, _⟩ := Finset.mem_filter.mp hval
    obtain ⟨_, h2⟩ := Finset.mem_product.mp hmem_b
    obtain ⟨he1_m, h3⟩ := Finset.mem_product.mp h2
    obtain ⟨he2_m, _⟩ := Finset.mem_product.mp h3
    obtain ⟨_, he0_hi⟩ := Finset.mem_Ico.mp he0_m
    have he0_lt : (e0_crt x.2.1 x.2.2.1 : ℝ) ≤ 2 * ((2 ^ k_e0 : ℕ) : ℝ) := by
      have : e0_crt x.2.1 x.2.2.1 ≤ 2 * 2 ^ k_e0 := by rw [pow_succ'] at he0_hi; omega
      exact_mod_cast this
    have hu_lo : L_uv ≤ 4 * (u : ℝ) := by
      have hu1 : 1 ≤ u := Nat.mul_pos (e1p_pos he1) (l2p_pos (by omega))
      have he1_gt : E < (x.2.1 : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one E)
        (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp he1_m).1).1)
      have he1_eq : (e0_crt x.2.1 x.2.2.1 : ℝ) * (e1p_crt x.2.1 x.2.2.1 : ℝ) = (x.2.1 : ℝ) := by
        exact_mod_cast e0_mul_e1p x.2.1 x.2.2.1
      have hdiv : E / ((2 ^ k_e0 : ℕ) : ℝ) ≤ 2 * (u : ℝ) := by
        dsimp only [u]; rw [hl2p1, mul_one]
        rw [div_le_iff₀ (by positivity)]
        have : E ≤ (e0_crt x.2.1 x.2.2.1 : ℝ) * (e1p_crt x.2.1 x.2.2.1 : ℝ) := by linarith
        nlinarith [he0_lt, show (0 : ℝ) ≤ (e1p_crt x.2.1 x.2.2.1 : ℝ) from Nat.cast_nonneg _]
      have huR : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
      dsimp only [L_uv]; exact max_le (by linarith) (by linarith)
    have hv_lo : L_uv ≤ 4 * (v : ℝ) := by
      have hv1 : 1 ≤ v := Nat.mul_pos (e2p_pos he2) (l1p_pos (by omega))
      have he2_gt : E < (x.2.2.1 : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one E)
        (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp he2_m).1).1)
      have he2_eq : (e0_crt x.2.1 x.2.2.1 : ℝ) * (e2p_crt x.2.1 x.2.2.1 : ℝ) = (x.2.2.1 : ℝ) := by
        exact_mod_cast e0_mul_e2p x.2.1 x.2.2.1
      have hdiv : E / ((2 ^ k_e0 : ℕ) : ℝ) ≤ 2 * (v : ℝ) := by
        dsimp only [v]; rw [hl1p1, mul_one]
        rw [div_le_iff₀ (by positivity)]
        have : E ≤ (e0_crt x.2.1 x.2.2.1 : ℝ) * (e2p_crt x.2.1 x.2.2.1 : ℝ) := by linarith
        nlinarith [he0_lt, show (0 : ℝ) ≤ (e2p_crt x.2.1 x.2.2.1 : ℝ) from Nat.cast_nonneg _]
      have hvR : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv1
      dsimp only [L_uv]; exact max_le (by linarith) (by linarith)
    set u' := if (0 < a) == ρ_pos then u else v
    set v' := if (0 < a) == ρ_pos then v else u
    have hpt : ∀ n ∈ DIMellin.frequencyWindow ((a.natAbs : ℝ) * P_m),
        ‖offDiagGm a ρ_pos H_cur ω P_m u v n‖ ^ 2 ≤
        (100 * positiveBudget ^ 4 * (1 + (H_cur : ℝ) / L_uv)) *
          ((((positiveFreq H_cur) ×ˢ (positiveFreq H_cur)).filter
            (fun p : ℤ × ℤ => a.natAbs ∣ n ∧ (u' : ℤ) * p.1 - (v' : ℤ) * p.2 = ((n / a.natAbs : ℕ) : ℤ))).card : ℝ) := by
      intro n _
      obtain ⟨h1, h2⟩ := norm_offDiagGm_le_pairCount a ha ρ_pos hH ω P_m hcop_uv hLuv1 hu_lo hv_lo n
      rw [sq]
      exact (mul_le_mul h2 h1 (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have hsum_card : (∑ n ∈ DIMellin.frequencyWindow ((a.natAbs : ℝ) * P_m),
          ((((positiveFreq H_cur) ×ˢ (positiveFreq H_cur)).filter
            (fun p : ℤ × ℤ => a.natAbs ∣ n ∧ (u' : ℤ) * p.1 - (v' : ℤ) * p.2 = ((n / a.natAbs : ℕ) : ℤ))).card : ℝ)) ≤
        4 * (H_cur : ℝ) ^ 2 := by
      have hnat : (∑ n ∈ DIMellin.frequencyWindow ((a.natAbs : ℝ) * P_m),
            (((positiveFreq H_cur) ×ˢ (positiveFreq H_cur)).filter
              (fun p : ℤ × ℤ => a.natAbs ∣ n ∧ (u' : ℤ) * p.1 - (v' : ℤ) * p.2 = ((n / a.natAbs : ℕ) : ℤ))).card) ≤
          ((positiveFreq H_cur) ×ˢ (positiveFreq H_cur)).card := by
        simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun p _ => ?_
        by_cases hex : ∃ n ∈ DIMellin.frequencyWindow ((a.natAbs : ℝ) * P_m),
            a.natAbs ∣ n ∧ (u' : ℤ) * p.1 - (v' : ℤ) * p.2 = ((n / a.natAbs : ℕ) : ℤ)
        · obtain ⟨n₀, hn0, hd0, heq0⟩ := hex
          rw [Finset.sum_eq_single n₀]
          · simp [hd0, heq0]
          · intro n _ hne; split_ifs with hcond
            · exfalso; apply hne
              have hm1 := Nat.mul_div_cancel' hd0; have hm2 := Nat.mul_div_cancel' hcond.1
              have hq : n / a.natAbs = n₀ / a.natAbs := by omega
              rw [← hm1, ← hm2, hq]
            · rfl
          · intro hnot; exact absurd hn0 hnot
        · push Not at hex
          rw [Finset.sum_eq_zero fun n hn => by
            split_ifs with hc
            · exact absurd hc (fun h => hex n hn h.1 h.2)
            · rfl]
          exact Nat.zero_le 1
      have hcard_H : ((positiveFreq H_cur) ×ˢ (positiveFreq H_cur)).card = 4 * H_cur ^ 2 := by
        have hc : (positiveFreq H_cur).card = 2 * H_cur := by
          unfold positiveFreq; rw [Int.card_Icc]; omega
        rw [Finset.card_product, hc]; ring
      rw [← Nat.cast_sum]; exact_mod_cast (hnat.trans_eq hcard_H)
    calc (∑ n ∈ DIMellin.frequencyWindow ((a.natAbs : ℝ) * P_m), ‖offDiagGm a ρ_pos H_cur ω P_m u v n‖ ^ 2)
        ≤ ∑ n ∈ DIMellin.frequencyWindow ((a.natAbs : ℝ) * P_m),
            (100 * positiveBudget ^ 4 * (1 + (H_cur : ℝ) / L_uv)) *
              ((((positiveFreq H_cur) ×ˢ (positiveFreq H_cur)).filter _).card : ℝ) := Finset.sum_le_sum hpt
      _ = (100 * positiveBudget ^ 4 * (1 + (H_cur : ℝ) / L_uv)) * ∑ n ∈ _, _ := by rw [← Finset.mul_sum]
      _ ≤ (100 * positiveBudget ^ 4 * (1 + (H_cur : ℝ) / L_uv)) * (4 * (H_cur : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_card (by positivity)
      _ = 400 * positiveBudget ^ 4 * (H_cur : ℝ) ^ 2 * (1 + (H_cur : ℝ) / L_uv) := by ring
  calc (∑ x ∈ idxEq E L R_cur k_e0 S, _)
      ≤ ∑ _x ∈ idxEq E L R_cur k_e0 S, (400 * positiveBudget ^ 4 * (H_cur : ℝ) ^ 2 * (1 + (H_cur : ℝ) / L_uv)) :=
        Finset.sum_le_sum hper
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring


def tripleOfNe (a : ℤ) (ρ_pos : Bool) (S : ℕ) (x : OffLabel) : Triple :=
  let u := e1p_crt x.2.1 x.2.2.1 * l2p_crt x.2.2.2.1 x.2.2.2.2
  let v := e2p_crt x.2.1 x.2.2.1 * l1p_crt x.2.2.2.1 x.2.2.2.2
  (S * n0_crt x.2.2.2.1 x.2.2.2.2, if (0 < a) == ρ_pos then (u, v) else (v, u))

lemma tripleOfNe_props {a : ℤ} (ρ_pos : Bool) {E L : ℝ} {R_cur k_e0 k_n0 S : ℕ}
    (hE : 1 ≤ E) (hL : 1 ≤ L) (hR : 1 ≤ R_cur) (_hS : 0 < S)
    {x : OffLabel} (hx : x ∈ idxNe E L R_cur k_e0 k_n0 S) :
    let G_pol : ℝ := (S : ℝ) * ((2 ^ k_n0 : ℕ) : ℝ)
    let L_uv : ℝ := max 1 ((E / ((2 ^ k_e0 : ℕ) : ℝ)) * (L / ((2 ^ k_n0 : ℕ) : ℝ)))
    let p := tripleOfNe a ρ_pos S x
    TripleBox G_pol L_uv p ∧
    p.2.1.Coprime p.2.2 ∧
    r2_crt x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 * S = level p := by
  intro G_pol L_uv p
  obtain ⟨hval, _, he0_m, hn0_m, _, _⟩ := Finset.mem_filter.mp hx
  obtain ⟨hr, he1, he2, hl1_ge2, hl2_ge2, hcop1, hcop2, _⟩ := mem_validLabels_pos hE hL hR hval
  obtain ⟨hmem_b, _⟩ := Finset.mem_filter.mp hval
  obtain ⟨_, h2⟩ := Finset.mem_product.mp hmem_b
  obtain ⟨he1_m, h3⟩ := Finset.mem_product.mp h2
  obtain ⟨he2_m, h4⟩ := Finset.mem_product.mp h3
  obtain ⟨hl1_m, hl2_m⟩ := Finset.mem_product.mp h4
  obtain ⟨he0_lo, he0_hi⟩ := Finset.mem_Ico.mp he0_m
  obtain ⟨hn0_lo, hn0_hi⟩ := Finset.mem_Ico.mp hn0_m
  set E₀ : ℕ := 2 ^ k_e0
  set N₀ : ℕ := 2 ^ k_n0
  have hE0_pos : (0 : ℝ) < (E₀ : ℝ) := by exact_mod_cast Nat.one_le_pow k_e0 2 (by norm_num)
  have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast Nat.one_le_pow k_n0 2 (by norm_num)
  set u := e1p_crt x.2.1 x.2.2.1 * l2p_crt x.2.2.2.1 x.2.2.2.2
  set v := e2p_crt x.2.1 x.2.2.1 * l1p_crt x.2.2.2.1 x.2.2.2.2
  have hcop_uv : u.Coprime v := by
    have hc1 : (e1p_crt x.2.1 x.2.2.1).Coprime (e2p_crt x.2.1 x.2.2.1) := e1p_coprime_e2p he1
    have hc2 : (l2p_crt x.2.2.2.1 x.2.2.2.2).Coprime (l1p_crt x.2.2.2.1 x.2.2.2.2) := (l1p_coprime_l2p (by omega)).symm
    have hc3 : (e1p_crt x.2.1 x.2.2.1).Coprime (l1p_crt x.2.2.2.1 x.2.2.2.2) :=
      ((hcop1.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))).coprime_dvd_right
        ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans (dvd_mul_left _ _))).symm
    have hc4 : (l2p_crt x.2.2.2.1 x.2.2.2.2).Coprime (e2p_crt x.2.1 x.2.2.1) :=
      (hcop2.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))).coprime_dvd_right
        ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _)).trans (dvd_mul_left _ _))
    exact (hc1.mul_right hc3).mul_left (hc4.mul_right hc2)

  have he1_lo : E < (x.2.1 : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one E)
    (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp he1_m).1).1)
  have he1_hi : (x.2.1 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he1_m).1).2).trans (Nat.floor_le (by positivity))
  have he2_lo : E < (x.2.2.1 : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one E)
    (by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp he2_m).1).1)
  have he2_hi : (x.2.2.1 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he2_m).1).2).trans (Nat.floor_le (by positivity))
  have hl1_lo : L < (x.2.2.2.1 : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one L)
    (by exact_mod_cast (Finset.mem_Ioc.mp hl1_m).1)
  have hl1_hi : (x.2.2.2.1 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl1_m).2).trans (Nat.floor_le (by positivity))
  have hl2_lo : L < (x.2.2.2.2 : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one L)
    (by exact_mod_cast (Finset.mem_Ioc.mp hl2_m).1)
  have hl2_hi : (x.2.2.2.2 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl2_m).2).trans (Nat.floor_le (by positivity))
  have he0_le : (e0_crt x.2.1 x.2.2.1 : ℝ) ≤ 2 * (E₀ : ℝ) := by
    have : e0_crt x.2.1 x.2.2.1 ≤ 2 * E₀ := by rw [pow_succ'] at he0_hi; omega
    exact_mod_cast this
  have hn0_le : (n0_crt x.2.2.2.1 x.2.2.2.2 : ℝ) ≤ 2 * (N₀ : ℝ) := by
    have : n0_crt x.2.2.2.1 x.2.2.2.2 ≤ 2 * N₀ := by rw [pow_succ'] at hn0_hi; omega
    exact_mod_cast this
  have hbd_prod : ∀ (e' ℓ' e_tot ℓ_tot : ℕ),
      0 < e' → 0 < ℓ' →
      e0_crt x.2.1 x.2.2.1 * e' = e_tot → n0_crt x.2.2.2.1 x.2.2.2.2 * ℓ' = ℓ_tot →
      E < (e_tot : ℝ) → (e_tot : ℝ) ≤ 2 * E → L < (ℓ_tot : ℝ) → (ℓ_tot : ℝ) ≤ 2 * L →
      L_uv ≤ 4 * ((e' * ℓ' : ℕ) : ℝ) ∧ ((e' * ℓ' : ℕ) : ℝ) ≤ 4 * L_uv := by
    intro e' ℓ' e_tot ℓ_tot he' hℓ' heq_e heq_l helo hehi hllo hlhi
    have he'_lo : E / (2 * (E₀ : ℝ)) ≤ (e' : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hc : (e0_crt x.2.1 x.2.2.1 : ℝ) * (e' : ℝ) = (e_tot : ℝ) := by exact_mod_cast heq_e
      nlinarith [he0_le, show (0 : ℝ) ≤ (e' : ℝ) from Nat.cast_nonneg _]
    have he'_hi : (e' : ℝ) ≤ 2 * E / (E₀ : ℝ) := by
      rw [le_div_iff₀ hE0_pos]
      have hc : (e0_crt x.2.1 x.2.2.1 : ℝ) * (e' : ℝ) = (e_tot : ℝ) := by exact_mod_cast heq_e
      have hlo' : (E₀ : ℝ) ≤ (e0_crt x.2.1 x.2.2.1 : ℝ) := by exact_mod_cast he0_lo
      nlinarith [show (0 : ℝ) ≤ (e' : ℝ) from Nat.cast_nonneg _]
    have hℓ'_lo : L / (2 * (N₀ : ℝ)) ≤ (ℓ' : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hc : (n0_crt x.2.2.2.1 x.2.2.2.2 : ℝ) * (ℓ' : ℝ) = (ℓ_tot : ℝ) := by exact_mod_cast heq_l
      nlinarith [hn0_le, show (0 : ℝ) ≤ (ℓ' : ℝ) from Nat.cast_nonneg _]
    have hℓ'_hi : (ℓ' : ℝ) ≤ 2 * L / (N₀ : ℝ) := by
      rw [le_div_iff₀ hN0_pos]
      have hc : (n0_crt x.2.2.2.1 x.2.2.2.2 : ℝ) * (ℓ' : ℝ) = (ℓ_tot : ℝ) := by exact_mod_cast heq_l
      have hlo' : (N₀ : ℝ) ≤ (n0_crt x.2.2.2.1 x.2.2.2.2 : ℝ) := by exact_mod_cast hn0_lo
      nlinarith [show (0 : ℝ) ≤ (ℓ' : ℝ) from Nat.cast_nonneg _]
    have hp1 : (1 : ℝ) ≤ ((e' * ℓ' : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos he' hℓ'
    have hprod_lo : (E / (E₀ : ℝ)) * (L / (N₀ : ℝ)) ≤ 4 * ((e' * ℓ' : ℕ) : ℝ) := by
      push_cast
      have hm := mul_le_mul he'_lo hℓ'_lo (by positivity) (by positivity)
      linarith [show (E / (2 * (E₀ : ℝ))) * (L / (2 * (N₀ : ℝ))) = (E / (E₀ : ℝ)) * (L / (N₀ : ℝ)) / 4 by ring]
    have hprod_hi : ((e' * ℓ' : ℕ) : ℝ) ≤ 4 * ((E / (E₀ : ℝ)) * (L / (N₀ : ℝ))) := by
      push_cast
      have hm := mul_le_mul he'_hi hℓ'_hi (Nat.cast_nonneg _) (by positivity)
      linarith [show (2 * E / (E₀ : ℝ)) * (2 * L / (N₀ : ℝ)) = 4 * ((E / (E₀ : ℝ)) * (L / (N₀ : ℝ))) by ring]
    refine ⟨max_le (by linarith) hprod_lo, hprod_hi.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num))⟩
  obtain ⟨hu1, hu2⟩ := hbd_prod (e1p_crt x.2.1 x.2.2.1) (l2p_crt x.2.2.2.1 x.2.2.2.2) x.2.1 x.2.2.2.2
    (e1p_pos he1) (l2p_pos (by omega)) (e0_mul_e1p _ _) (n0_mul_l2p _ _) he1_lo he1_hi hl2_lo hl2_hi
  obtain ⟨hv1, hv2⟩ := hbd_prod (e2p_crt x.2.1 x.2.2.1) (l1p_crt x.2.2.2.1 x.2.2.2.2) x.2.2.1 x.2.2.2.1
    (e2p_pos he2) (l1p_pos (by omega)) (e0_mul_e2p _ _) (n0_mul_l1p _ _) he2_lo he2_hi hl1_lo hl1_hi
  have hg1 : G_pol ≤ (p.1 : ℝ) := by
    dsimp only [G_pol, p, tripleOfNe]; push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn0_lo) (Nat.cast_nonneg S)
  have hg2 : (p.1 : ℝ) ≤ 2 * G_pol := by
    dsimp only [G_pol, p, tripleOfNe]; push_cast
    dsimp only [N₀] at hn0_le; push_cast at hn0_le
    have := mul_le_mul_of_nonneg_left hn0_le (Nat.cast_nonneg S); linarith
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [p, tripleOfNe]; split_ifs
    · exact ⟨hg1, hg2, hu1, hu2, hv1, hv2⟩
    · exact ⟨hg1, hg2, hv1, hv2, hu1, hu2⟩
  · dsimp only [p, tripleOfNe]; split_ifs
    · exact hcop_uv
    · exact hcop_uv.symm
  · dsimp only [p, tripleOfNe, level, r2_crt]; split_ifs <;> ring


theorem fiber_card_ne_le {a : ℤ} (ρ_pos : Bool) {E L T : ℝ} {R_cur k_e0 k_n0 S : ℕ}
    (hE : 1 ≤ E) (hL : 1 ≤ L) (hR : 1 ≤ R_cur) (hS : 0 < S) (hT : 1 ≤ T)
    (htau : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 4 * E * L → (n.divisors.card : ℝ) ≤ T)
    (p : Triple) :
    (((idxNe E L R_cur k_e0 k_n0 S).filter (fun x => tripleOfNe a ρ_pos S x = p)).card : ℝ) ≤ T ^ 4 := by
  set F := (idxNe E L R_cur k_e0 k_n0 S).filter (fun x => tripleOfNe a ρ_pos S x = p)
  by_cases hne : F.Nonempty
  · obtain ⟨x₀, hx0⟩ := hne
    obtain ⟨hx0_ne, hp_eq⟩ := Finset.mem_filter.mp hx0
    have hval0 := (Finset.mem_filter.mp hx0_ne).1
    obtain ⟨_, he1_0, he2_0, hl1_0, hl2_0, _, _, _⟩ := mem_validLabels_pos hE hL hR hval0
    obtain ⟨hmem_b0, _⟩ := Finset.mem_filter.mp hval0
    obtain ⟨_, h2⟩ := Finset.mem_product.mp hmem_b0
    obtain ⟨he1_m, h3⟩ := Finset.mem_product.mp h2
    obtain ⟨he2_m, h4⟩ := Finset.mem_product.mp h3
    obtain ⟨hl1_m, hl2_m⟩ := Finset.mem_product.mp h4
    have hu_pos : 0 < p.2.1 := by
      have h1 : p.2.1 = (tripleOfNe a ρ_pos S x₀).2.1 := congrArg (fun t => t.2.1) hp_eq.symm
      rw [h1]; unfold tripleOfNe; split_ifs
      · exact Nat.mul_pos (e1p_pos he1_0) (l2p_pos (by omega))
      · exact Nat.mul_pos (e2p_pos he2_0) (l1p_pos (by omega))
    have hv_pos : 0 < p.2.2 := by
      have h1 : p.2.2 = (tripleOfNe a ρ_pos S x₀).2.2 := congrArg (fun t => t.2.2) hp_eq.symm
      rw [h1]; unfold tripleOfNe; split_ifs
      · exact Nat.mul_pos (e2p_pos he2_0) (l1p_pos (by omega))
      · exact Nat.mul_pos (e1p_pos he1_0) (l2p_pos (by omega))
    have huv_le : (p.2.1 : ℝ) ≤ 4 * E * L ∧ (p.2.2 : ℝ) ≤ 4 * E * L := by
      have he1_hi : (x₀.2.1 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he1_m).1).2).trans (Nat.floor_le (by positivity))
      have he2_hi : (x₀.2.2.1 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he2_m).1).2).trans (Nat.floor_le (by positivity))
      have hl1_hi : (x₀.2.2.2.1 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl1_m).2).trans (Nat.floor_le (by positivity))
      have hl2_hi : (x₀.2.2.2.2 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl2_m).2).trans (Nat.floor_le (by positivity))
      have h1 : (e1p_crt x₀.2.1 x₀.2.2.1 * l2p_crt x₀.2.2.2.1 x₀.2.2.2.2 : ℝ) ≤ 4 * E * L := by
        have ha1 : e1p_crt x₀.2.1 x₀.2.2.1 ≤ x₀.2.1 := Nat.div_le_self _ _
        have ha2 : l2p_crt x₀.2.2.2.1 x₀.2.2.2.2 ≤ x₀.2.2.2.2 := Nat.div_le_self _ _
        have := mul_le_mul ((Nat.cast_le.mpr ha1).trans he1_hi) ((Nat.cast_le.mpr ha2).trans hl2_hi) (Nat.cast_nonneg _) (by positivity)
        linarith
      have h2' : (e2p_crt x₀.2.1 x₀.2.2.1 * l1p_crt x₀.2.2.2.1 x₀.2.2.2.2 : ℝ) ≤ 4 * E * L := by
        have ha1 : e2p_crt x₀.2.1 x₀.2.2.1 ≤ x₀.2.2.1 := Nat.div_le_self _ _
        have ha2 : l1p_crt x₀.2.2.2.1 x₀.2.2.2.2 ≤ x₀.2.2.2.1 := Nat.div_le_self _ _
        have := mul_le_mul ((Nat.cast_le.mpr ha1).trans he2_hi) ((Nat.cast_le.mpr ha2).trans hl1_hi) (Nat.cast_nonneg _) (by positivity)
        linarith
      rw [← hp_eq]; unfold tripleOfNe; split_ifs <;> simp only [Nat.cast_mul]
      · exact ⟨h1, h2'⟩
      · exact ⟨h2', h1⟩

    set D_pair := (if (0 < a) == ρ_pos then p.2.1 else p.2.2).divisors ×ˢ
                  (if (0 < a) == ρ_pos then p.2.2 else p.2.1).divisors
    have hmaps : ∀ x ∈ F, (e1p_crt x.2.1 x.2.2.1, e2p_crt x.2.1 x.2.2.1) ∈ D_pair := by
      intro x hx
      have hpx := (Finset.mem_filter.mp hx).2
      have h1 : (if (0 < a) == ρ_pos then p.2.1 else p.2.2) =
          e1p_crt x.2.1 x.2.2.1 * l2p_crt x.2.2.2.1 x.2.2.2.2 := by
        rw [← hpx]; unfold tripleOfNe; split_ifs <;> rfl
      have h2' : (if (0 < a) == ρ_pos then p.2.2 else p.2.1) =
          e2p_crt x.2.1 x.2.2.1 * l1p_crt x.2.2.2.1 x.2.2.2.2 := by
        rw [← hpx]; unfold tripleOfNe; split_ifs <;> rfl
      refine Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨⟨_, h1⟩, ?_⟩, Nat.mem_divisors.mpr ⟨⟨_, h2'⟩, ?_⟩⟩
      · split_ifs; exact hu_pos.ne'; exact hv_pos.ne'
      · split_ifs; exact hv_pos.ne'; exact hu_pos.ne'
    have hfib : ∀ q ∈ D_pair,
        ((F.filter (fun x => (e1p_crt x.2.1 x.2.2.1, e2p_crt x.2.1 x.2.2.1) = q)).card : ℝ) ≤ T ^ 2 := by
      intro q hq
      set G := F.filter (fun x => (e1p_crt x.2.1 x.2.2.1, e2p_crt x.2.1 x.2.2.1) = q)
      by_cases hgne : G.Nonempty
      · obtain ⟨y, hy⟩ := hgne
        obtain ⟨hyF, hyq⟩ := Finset.mem_filter.mp hy
        obtain ⟨hy_ne, hyp⟩ := Finset.mem_filter.mp hyF
        have hvaly := (Finset.mem_filter.mp hy_ne).1
        have hney := (Finset.mem_filter.mp hy_ne).2.1
        obtain ⟨_, he1y, he2y, hl1y, hl2y, hcopy, _, hdvdy⟩ := mem_validLabels_pos hE hL hR hvaly
        set diff_n : ℕ := ((l1p_crt y.2.2.2.1 y.2.2.2.2 : ℤ) - (l2p_crt y.2.2.2.1 y.2.2.2.2 : ℤ)).natAbs
        have hdiff_pos : 0 < diff_n := by
          refine Int.natAbs_pos.mpr fun h0 => hney ?_
          have heq : l1p_crt y.2.2.2.1 y.2.2.2.2 = l2p_crt y.2.2.2.1 y.2.2.2.2 := by omega
          have h1 := n0_mul_l1p y.2.2.2.1 y.2.2.2.2; have h2 := n0_mul_l2p y.2.2.2.1 y.2.2.2.2
          rw [heq] at h1; exact h1.symm.trans h2
        have hdiff_le : (diff_n : ℝ) ≤ 4 * E * L := by
          obtain ⟨hmb, _⟩ := Finset.mem_filter.mp hvaly
          obtain ⟨_, hm2⟩ := Finset.mem_product.mp hmb
          obtain ⟨_, hm3⟩ := Finset.mem_product.mp hm2
          obtain ⟨_, hm4⟩ := Finset.mem_product.mp hm3
          obtain ⟨hl1m, hl2m⟩ := Finset.mem_product.mp hm4
          have hl1_hi : (y.2.2.2.1 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl1m).2).trans (Nat.floor_le (by positivity))
          have hl2_hi : (y.2.2.2.2 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl2m).2).trans (Nat.floor_le (by positivity))
          have h1 : diff_n ≤ max y.2.2.2.1 y.2.2.2.2 := by
            have a1 : l1p_crt y.2.2.2.1 y.2.2.2.2 ≤ y.2.2.2.1 := Nat.div_le_self _ _
            have a2 : l2p_crt y.2.2.2.1 y.2.2.2.2 ≤ y.2.2.2.2 := Nat.div_le_self _ _
            dsimp only [diff_n]; omega
          have h2 : ((max y.2.2.2.1 y.2.2.2.2 : ℕ) : ℝ) ≤ 2 * L := by
            rw [Nat.cast_max]; exact max_le hl1_hi hl2_hi
          have h3 : 2 * L ≤ 4 * E * L := by nlinarith
          exact (Nat.cast_le.mpr h1).trans (h2.trans h3)
        have hsame_core : ∀ x ∈ G,
            n0_crt x.2.2.2.1 x.2.2.2.2 = n0_crt y.2.2.2.1 y.2.2.2.2 ∧
            e1p_crt x.2.1 x.2.2.1 = e1p_crt y.2.1 y.2.2.1 ∧
            e2p_crt x.2.1 x.2.2.1 = e2p_crt y.2.1 y.2.2.1 ∧
            l1p_crt x.2.2.2.1 x.2.2.2.2 = l1p_crt y.2.2.2.1 y.2.2.2.2 ∧
            l2p_crt x.2.2.2.1 x.2.2.2.2 = l2p_crt y.2.2.2.1 y.2.2.2.2 := by
          intro x hx
          obtain ⟨hxF, hxq⟩ := Finset.mem_filter.mp hx
          have hxp := (Finset.mem_filter.mp hxF).2
          have hpxy : tripleOfNe a ρ_pos S x = tripleOfNe a ρ_pos S y := hxp.trans hyp.symm
          have hqxy := hxq.trans hyq.symm
          have he1p : e1p_crt x.2.1 x.2.2.1 = e1p_crt y.2.1 y.2.2.1 := congrArg Prod.fst hqxy
          have he2p : e2p_crt x.2.1 x.2.2.1 = e2p_crt y.2.1 y.2.2.1 := congrArg Prod.snd hqxy
          have hn0 : n0_crt x.2.2.2.1 x.2.2.2.2 = n0_crt y.2.2.2.1 y.2.2.2.2 :=
            Nat.eq_of_mul_eq_mul_left hS (congrArg (fun t => t.1) hpxy)
          have hprod_eq : e1p_crt x.2.1 x.2.2.1 * l2p_crt x.2.2.2.1 x.2.2.2.2 =
              e1p_crt y.2.1 y.2.2.1 * l2p_crt y.2.2.2.1 y.2.2.2.2 ∧
              e2p_crt x.2.1 x.2.2.1 * l1p_crt x.2.2.2.1 x.2.2.2.2 =
              e2p_crt y.2.1 y.2.2.1 * l1p_crt y.2.2.2.1 y.2.2.2.2 := by
            unfold tripleOfNe at hpxy
            split_ifs at hpxy
            · exact ⟨congrArg (fun t => t.2.1) hpxy, congrArg (fun t => t.2.2) hpxy⟩
            · exact ⟨congrArg (fun t => t.2.2) hpxy, congrArg (fun t => t.2.1) hpxy⟩
          rw [he1p] at hprod_eq; rw [he2p] at hprod_eq
          exact ⟨hn0, he1p, he2p, Nat.eq_of_mul_eq_mul_left (e2p_pos he2y) hprod_eq.2,
            Nat.eq_of_mul_eq_mul_left (e1p_pos he1y) hprod_eq.1⟩
        have hG_le : G.card ≤ (diff_n.divisors ×ˢ diff_n.divisors).card := by
          refine Finset.card_le_card_of_injOn (fun x => (x.1, e0_crt x.2.1 x.2.2.1)) ?_ ?_
          · intro x hx
            obtain ⟨_, _, _, hl1eq, hl2eq⟩ := hsame_core x hx
            have hvalx := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1).1
            obtain ⟨_, _, _, _, _, hcopx, _, hdvdx⟩ := mem_validLabels_pos hE hL hR hvalx
            have hlp := crt_div_lp_sub hcopx hdvdx
            rw [hl1eq, hl2eq] at hlp
            have hnat : x.1 * e0_crt x.2.1 x.2.2.1 ∣ diff_n := by
              have ht := Int.natAbs_dvd_natAbs.mpr hlp; rwa [Int.natAbs_natCast] at ht
            exact Finset.mem_coe.mpr (Finset.mem_product.mpr
              ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans hnat, hdiff_pos.ne'⟩,
               Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans hnat, hdiff_pos.ne'⟩⟩)
          · intro x hx z hz heq
            dsimp only at heq
            obtain ⟨hn0x, he1x, he2x, hl1x, hl2x⟩ := hsame_core x hx
            obtain ⟨hn0z, he1z, he2z, hl1z, hl2z⟩ := hsame_core z hz
            have hr_eq : x.1 = z.1 := congrArg (fun p : ℕ × ℕ => p.1) heq
            have he0_eq : e0_crt x.2.1 x.2.2.1 = e0_crt z.2.1 z.2.2.1 := congrArg (fun p : ℕ × ℕ => p.2) heq
            exact Prod.ext hr_eq (Prod.ext (by rw [← e0_mul_e1p x.2.1 x.2.2.1, ← e0_mul_e1p z.2.1 z.2.2.1, he0_eq, he1x, he1z])
              (Prod.ext (by rw [← e0_mul_e2p x.2.1 x.2.2.1, ← e0_mul_e2p z.2.1 z.2.2.1, he0_eq, he2x, he2z])
                (Prod.ext (by rw [← n0_mul_l1p x.2.2.2.1 x.2.2.2.2, ← n0_mul_l1p z.2.2.2.1 z.2.2.2.2, hn0x, hn0z, hl1x, hl1z])
                  (by rw [← n0_mul_l2p x.2.2.2.1 x.2.2.2.2, ← n0_mul_l2p z.2.2.2.1 z.2.2.2.2, hn0x, hn0z, hl2x, hl2z]))))
        calc (G.card : ℝ)
            ≤ ((diff_n.divisors ×ˢ diff_n.divisors).card : ℝ) := Nat.cast_le.mpr hG_le
          _ = (diff_n.divisors.card : ℝ) ^ 2 := by rw [Finset.card_product, Nat.cast_mul, sq]
          _ ≤ T ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (htau diff_n hdiff_pos hdiff_le) 2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hgne, Finset.card_empty, Nat.cast_zero]; positivity
    have hsum_F : (F.card : ℝ) = ∑ q ∈ D_pair,
        ((F.filter (fun x => (e1p_crt x.2.1 x.2.2.1, e2p_crt x.2.1 x.2.2.1) = q)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := fun x : OffLabel => (e1p_crt x.2.1 x.2.2.1, e2p_crt x.2.1 x.2.2.1))
        (s := F) (t := D_pair) (fun x hx => Finset.mem_coe.mpr (hmaps x hx))
    have hD_le : (D_pair.card : ℝ) ≤ T ^ 2 := by
      dsimp only [D_pair]; rw [Finset.card_product, Nat.cast_mul]
      have htu := htau p.2.1 hu_pos huv_le.1
      have htv := htau p.2.2 hv_pos huv_le.2
      split_ifs
      · exact (mul_le_mul htu htv (Nat.cast_nonneg _) (by linarith)).trans_eq (sq T).symm
      · exact (mul_le_mul htv htu (Nat.cast_nonneg _) (by linarith)).trans_eq (sq T).symm
    rw [hsum_F]
    calc (∑ q ∈ D_pair, _)
        ≤ ∑ _q ∈ D_pair, T ^ 2 := Finset.sum_le_sum hfib
      _ = (D_pair.card : ℝ) * T ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ T ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_right hD_le (sq_nonneg _)
      _ = T ^ 4 := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity




theorem eb_ne_bound {a : ℤ} (ha : a ≠ 0) (ρ_pos : Bool) {E L T P_m : ℝ} {R_cur H_cur k_e0 k_n0 S : ℕ}
    (hE : 1 ≤ E) (hL : 1 ≤ L) (hR : 1 ≤ R_cur) (hH : 1 ≤ H_cur) (hS : 0 < S) (hT : 1 ≤ T)
    (hPm : 0 < P_m) (ω : ℝ)
    (htau : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 16 * (H_cur : ℝ) * E * L + 2 * P_m → (n.divisors.card : ℝ) ≤ T) :
    let E₀ : ℕ := 2 ^ k_e0
    let N₀ : ℕ := 2 ^ k_n0
    let L_uv : ℝ := max 1 ((E / (E₀ : ℝ)) * (L / (N₀ : ℝ)))
    (∑ x ∈ idxNe E L R_cur k_e0 k_n0 S,
      ∑ n ∈ DIMellin.frequencyWindow ((a.natAbs : ℝ) * P_m),
        ‖offDiagGm a ρ_pos H_cur ω P_m
          (e1p_crt x.2.1 x.2.2.1 * l2p_crt x.2.2.2.1 x.2.2.2.2)
          (e2p_crt x.2.1 x.2.2.1 * l1p_crt x.2.2.2.1 x.2.2.2.2) n‖ ^ 2) ≤
      6400 * positiveBudget ^ 4 * T ^ 4 * (1 + (H_cur : ℝ) / L_uv) * L * (E / (E₀ : ℝ)) * (H_cur : ℝ) * P_m := by
  intro E₀ N₀ L_uv
  have hLuv1 : 1 ≤ L_uv := le_max_left _ _
  have hE0_pos : (0 : ℝ) < (E₀ : ℝ) := by exact_mod_cast Nat.one_le_pow k_e0 2 (by norm_num)
  have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast Nat.one_le_pow k_n0 2 (by norm_num)
  have ha_pos : 0 < a.natAbs := Int.natAbs_pos.mpr ha
  set u' : OffLabel → ℕ := fun x =>
    if (0 < a) == ρ_pos then e1p_crt x.2.1 x.2.2.1 * l2p_crt x.2.2.2.1 x.2.2.2.2
    else e2p_crt x.2.1 x.2.2.1 * l1p_crt x.2.2.2.1 x.2.2.2.2
  set v' : OffLabel → ℕ := fun x =>
    if (0 < a) == ρ_pos then e2p_crt x.2.1 x.2.2.1 * l1p_crt x.2.2.2.1 x.2.2.2.2
    else e1p_crt x.2.1 x.2.2.1 * l2p_crt x.2.2.2.1 x.2.2.2.2

  have hpt : ∀ x ∈ idxNe E L R_cur k_e0 k_n0 S,
      (∑ n ∈ DIMellin.frequencyWindow ((a.natAbs : ℝ) * P_m),
        ‖offDiagGm a ρ_pos H_cur ω P_m
          (e1p_crt x.2.1 x.2.2.1 * l2p_crt x.2.2.2.1 x.2.2.2.2)
          (e2p_crt x.2.1 x.2.2.1 * l1p_crt x.2.2.2.1 x.2.2.2.2) n‖ ^ 2) ≤
      (100 * positiveBudget ^ 4 * (1 + (H_cur : ℝ) / L_uv)) *
        ∑ k ∈ Finset.Icc 1 ⌊2 * P_m⌋₊,
          ((((positiveFreq H_cur) ×ˢ (positiveFreq H_cur)).filter
            (fun p : ℤ × ℤ => (u' x : ℤ) * p.1 - (v' x : ℤ) * p.2 = (k : ℤ))).card : ℝ) := by
    intro x hx
    obtain ⟨htb, hcop_p, _⟩ := tripleOfNe_props (a := a) ρ_pos hE hL hR hS hx
    have hcop_uv : (e1p_crt x.2.1 x.2.2.1 * l2p_crt x.2.2.2.1 x.2.2.2.2).Coprime
        (e2p_crt x.2.1 x.2.2.1 * l1p_crt x.2.2.2.1 x.2.2.2.2) := by
      unfold tripleOfNe at hcop_p; split_ifs at hcop_p; exact hcop_p; exact hcop_p.symm
    have huv_lo : L_uv ≤ 4 * ((e1p_crt x.2.1 x.2.2.1 * l2p_crt x.2.2.2.1 x.2.2.2.2 : ℕ) : ℝ) ∧
        L_uv ≤ 4 * ((e2p_crt x.2.1 x.2.2.1 * l1p_crt x.2.2.2.1 x.2.2.2.2 : ℕ) : ℝ) := by
      have hu1 := htb.u₁; have hv1 := htb.v₁
      unfold tripleOfNe at hu1 hv1; split_ifs at hu1 hv1
      · exact ⟨hu1, hv1⟩
      · exact ⟨hv1, hu1⟩
    have hterm : ∀ n ∈ DIMellin.frequencyWindow ((a.natAbs : ℝ) * P_m),
        ‖offDiagGm a ρ_pos H_cur ω P_m
          (e1p_crt x.2.1 x.2.2.1 * l2p_crt x.2.2.2.1 x.2.2.2.2)
          (e2p_crt x.2.1 x.2.2.1 * l1p_crt x.2.2.2.1 x.2.2.2.2) n‖ ^ 2 ≤
        (100 * positiveBudget ^ 4 * (1 + (H_cur : ℝ) / L_uv)) *
          ((((positiveFreq H_cur) ×ˢ (positiveFreq H_cur)).filter
            (fun p : ℤ × ℤ => a.natAbs ∣ n ∧ (u' x : ℤ) * p.1 - (v' x : ℤ) * p.2 = ((n / a.natAbs : ℕ) : ℤ))).card : ℝ) := by
      intro n _
      obtain ⟨h1, h2⟩ := norm_offDiagGm_le_pairCount a ha ρ_pos hH ω P_m hcop_uv hLuv1 huv_lo.1 huv_lo.2 n
      rw [sq]; exact (mul_le_mul h2 h1 (norm_nonneg _) (by positivity)).trans_eq (by ring)
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)

    have hdrop : (∑ n ∈ DIMellin.frequencyWindow ((a.natAbs : ℝ) * P_m),
          ((((positiveFreq H_cur) ×ˢ (positiveFreq H_cur)).filter
            (fun p : ℤ × ℤ => a.natAbs ∣ n ∧ (u' x : ℤ) * p.1 - (v' x : ℤ) * p.2 = ((n / a.natAbs : ℕ) : ℤ))).card : ℝ)) =
        ∑ n ∈ (DIMellin.frequencyWindow ((a.natAbs : ℝ) * P_m)).filter (fun n => a.natAbs ∣ n),
          ((((positiveFreq H_cur) ×ˢ (positiveFreq H_cur)).filter
            (fun p : ℤ × ℤ => (u' x : ℤ) * p.1 - (v' x : ℤ) * p.2 = ((n / a.natAbs : ℕ) : ℤ))).card : ℝ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ => ?_
      split_ifs with hdvd
      · congr 2; ext p; simp [hdvd]
      · have hemp : ((positiveFreq H_cur) ×ˢ (positiveFreq H_cur)).filter
            (fun p : ℤ × ℤ => a.natAbs ∣ n ∧ (u' x : ℤ) * p.1 - (v' x : ℤ) * p.2 = ((n / a.natAbs : ℕ) : ℤ)) = ∅ := by
          ext p; simp [hdvd]
        rw [hemp, Finset.card_empty, Nat.cast_zero]
    rw [hdrop]
    have hinj_k : (∑ n ∈ (DIMellin.frequencyWindow ((a.natAbs : ℝ) * P_m)).filter (fun n => a.natAbs ∣ n),
          ((((positiveFreq H_cur) ×ˢ (positiveFreq H_cur)).filter
            (fun p : ℤ × ℤ => (u' x : ℤ) * p.1 - (v' x : ℤ) * p.2 = ((n / a.natAbs : ℕ) : ℤ))).card : ℝ)) ≤
        ∑ k ∈ Finset.Icc 1 ⌊2 * P_m⌋₊,
          ((((positiveFreq H_cur) ×ˢ (positiveFreq H_cur)).filter
            (fun p : ℤ × ℤ => (u' x : ℤ) * p.1 - (v' x : ℤ) * p.2 = (k : ℤ))).card : ℝ) := by
      have himg : ((DIMellin.frequencyWindow ((a.natAbs : ℝ) * P_m)).filter (fun n => a.natAbs ∣ n)).image
          (fun n => n / a.natAbs) ⊆ Finset.Icc 1 ⌊2 * P_m⌋₊ := by
        intro k hk
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨hn_fw, hdvd⟩ := Finset.mem_filter.mp hn
        have hn_pos := frequencyWindow_pos hn_fw
        have hn_bd := frequencyWindow_bounds (by positivity) hn_fw
        have hm := Nat.mul_div_cancel' hdvd
        have hk_pos : 1 ≤ n / a.natAbs := by
          by_contra h0; have hz : n / a.natAbs = 0 := Nat.eq_zero_of_not_pos (by omega); rw [hz, mul_zero] at hm; omega
        have hk_le : n / a.natAbs ≤ ⌊2 * P_m⌋₊ := by
          refine Nat.le_floor ?_
          have hcast : (a.natAbs : ℝ) * ((n / a.natAbs : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hm
          have haR : (0 : ℝ) < (a.natAbs : ℝ) := by exact_mod_cast ha_pos
          nlinarith [hn_bd.2]
        exact Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩
      have hbi : (∑ n ∈ (DIMellin.frequencyWindow ((a.natAbs : ℝ) * P_m)).filter (fun n => a.natAbs ∣ n),
            ((((positiveFreq H_cur) ×ˢ (positiveFreq H_cur)).filter
              (fun p : ℤ × ℤ => (u' x : ℤ) * p.1 - (v' x : ℤ) * p.2 = ((n / a.natAbs : ℕ) : ℤ))).card : ℝ)) =
          ∑ k ∈ ((DIMellin.frequencyWindow ((a.natAbs : ℝ) * P_m)).filter (fun n => a.natAbs ∣ n)).image (fun n => n / a.natAbs),
            ((((positiveFreq H_cur) ×ˢ (positiveFreq H_cur)).filter
              (fun p : ℤ × ℤ => (u' x : ℤ) * p.1 - (v' x : ℤ) * p.2 = (k : ℤ))).card : ℝ) := by
        rw [Finset.sum_image]
        intro n₁ h1 n₂ h2 heq
        dsimp only at heq
        have hm1 := Nat.mul_div_cancel' (Finset.mem_filter.mp h1).2
        have hm2 := Nat.mul_div_cancel' (Finset.mem_filter.mp h2).2
        rw [← hm1, ← hm2, heq]
      rw [hbi]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => Nat.cast_nonneg _
    exact hinj_k




  set E1_cap : ℕ := ⌊2 * E / (E₀ : ℝ)⌋₊
  set L1_cap : ℕ := ⌊2 * L / (N₀ : ℝ)⌋₊
  set Hits : Finset (OffLabel × (ℤ × ℤ) × ℕ) :=
    ((idxNe E L R_cur k_e0 k_n0 S) ×ˢ (((positiveFreq H_cur) ×ˢ (positiveFreq H_cur)) ×ˢ (Finset.Icc 1 ⌊2 * P_m⌋₊))).filter
      (fun t => (u' t.1 : ℤ) * t.2.1.1 - (v' t.1 : ℤ) * t.2.1.2 = (t.2.2 : ℤ))
  have hsum_eq_hits : (∑ x ∈ idxNe E L R_cur k_e0 k_n0 S,
        ∑ k ∈ Finset.Icc 1 ⌊2 * P_m⌋₊,
          ((((positiveFreq H_cur) ×ˢ (positiveFreq H_cur)).filter
            (fun p : ℤ × ℤ => (u' x : ℤ) * p.1 - (v' x : ℤ) * p.2 = (k : ℤ))).card : ℝ)) =
      (Hits.card : ℝ) := by
    have hnat : Hits.card = ∑ x ∈ idxNe E L R_cur k_e0 k_n0 S,
        ∑ k ∈ Finset.Icc 1 ⌊2 * P_m⌋₊,
          (((positiveFreq H_cur) ×ˢ (positiveFreq H_cur)).filter
            (fun p : ℤ × ℤ => (u' x : ℤ) * p.1 - (v' x : ℤ) * p.2 = (k : ℤ))).card := by
      dsimp only [Hits]
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x _ => ?_
      have h1 : ∀ h₁ : ℤ, (∑ h₂ ∈ positiveFreq H_cur, ∑ k ∈ Finset.Icc 1 ⌊2 * P_m⌋₊,
            if (u' x : ℤ) * h₁ - (v' x : ℤ) * h₂ = (k : ℤ) then 1 else 0) =
          ∑ k ∈ Finset.Icc 1 ⌊2 * P_m⌋₊, ∑ h₂ ∈ positiveFreq H_cur,
            if (u' x : ℤ) * h₁ - (v' x : ℤ) * h₂ = (k : ℤ) then 1 else 0 := fun _ => Finset.sum_comm
      simp_rw [h1]; exact Finset.sum_comm
    rw [hnat, Nat.cast_sum]; simp_rw [Nat.cast_sum]

  let ev (x : OffLabel) : ℕ := if (0 < a) == ρ_pos then e2p_crt x.2.1 x.2.2.1 else e1p_crt x.2.1 x.2.2.1
  let lv (x : OffLabel) : ℕ := if (0 < a) == ρ_pos then l1p_crt x.2.2.2.1 x.2.2.2.2 else l2p_crt x.2.2.2.1 x.2.2.2.2
  let eu (x : OffLabel) : ℕ := if (0 < a) == ρ_pos then e1p_crt x.2.1 x.2.2.1 else e2p_crt x.2.1 x.2.2.1
  let lu (x : OffLabel) : ℕ := if (0 < a) == ρ_pos then l2p_crt x.2.2.2.1 x.2.2.2.2 else l1p_crt x.2.2.2.1 x.2.2.2.2
  let key (t : OffLabel × (ℤ × ℤ) × ℕ) : ℕ × ℕ × ℕ × ℤ × ℕ :=
    (n0_crt t.1.2.2.2.1 t.1.2.2.2.2, ev t.1, lv t.1, t.2.1.2, t.2.2)
  set KeyBox := (Finset.Icc 1 (2 * N₀)) ×ˢ ((Finset.Icc 1 E1_cap) ×ˢ
    ((Finset.Icc 1 L1_cap) ×ˢ ((positiveFreq H_cur) ×ˢ (Finset.Icc 1 ⌊2 * P_m⌋₊))))
  have hmaps_key : ∀ t ∈ Hits, key t ∈ KeyBox := by
    intro t ht
    obtain ⟨hmem, _⟩ := Finset.mem_filter.mp ht
    obtain ⟨hx_ne, h2⟩ := Finset.mem_product.mp hmem
    obtain ⟨hp_m, hk_m⟩ := Finset.mem_product.mp h2
    obtain ⟨_, hh2_m⟩ := Finset.mem_product.mp hp_m
    obtain ⟨hval, _, he0_m, hn0_m, _, _⟩ := Finset.mem_filter.mp hx_ne
    obtain ⟨_, he1, he2, hl1_ge2, hl2_ge2, _, _, _⟩ := mem_validLabels_pos hE hL hR hval
    obtain ⟨hmb, _⟩ := Finset.mem_filter.mp hval
    obtain ⟨_, hm2⟩ := Finset.mem_product.mp hmb
    obtain ⟨he1_m, hm3⟩ := Finset.mem_product.mp hm2
    obtain ⟨he2_m, hm4⟩ := Finset.mem_product.mp hm3
    obtain ⟨hl1_m, hl2_m⟩ := Finset.mem_product.mp hm4
    obtain ⟨he0_lo, _⟩ := Finset.mem_Ico.mp he0_m
    obtain ⟨hn0_lo, hn0_hi⟩ := Finset.mem_Ico.mp hn0_m
    have he1p_le : e1p_crt t.1.2.1 t.1.2.2.1 ≤ E1_cap := Nat.le_floor ((le_div_iff₀ hE0_pos).mpr (by
      have h1 : (t.1.2.1 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he1_m).1).2).trans (Nat.floor_le (by positivity))
      have h2' := Nat.mul_le_mul_right (e1p_crt t.1.2.1 t.1.2.2.1) he0_lo; rw [e0_mul_e1p] at h2'
      linarith [show (E₀ : ℝ) * (e1p_crt t.1.2.1 t.1.2.2.1 : ℝ) ≤ (t.1.2.1 : ℝ) by exact_mod_cast h2']))
    have he2p_le : e2p_crt t.1.2.1 t.1.2.2.1 ≤ E1_cap := Nat.le_floor ((le_div_iff₀ hE0_pos).mpr (by
      have h1 : (t.1.2.2.1 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he2_m).1).2).trans (Nat.floor_le (by positivity))
      have h2' := Nat.mul_le_mul_right (e2p_crt t.1.2.1 t.1.2.2.1) he0_lo; rw [e0_mul_e2p] at h2'
      linarith [show (E₀ : ℝ) * (e2p_crt t.1.2.1 t.1.2.2.1 : ℝ) ≤ (t.1.2.2.1 : ℝ) by exact_mod_cast h2']))
    have hl1p_le : l1p_crt t.1.2.2.2.1 t.1.2.2.2.2 ≤ L1_cap := Nat.le_floor ((le_div_iff₀ hN0_pos).mpr (by
      have h1 : (t.1.2.2.2.1 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl1_m).2).trans (Nat.floor_le (by positivity))
      have h2' := Nat.mul_le_mul_right (l1p_crt t.1.2.2.2.1 t.1.2.2.2.2) hn0_lo; rw [n0_mul_l1p] at h2'
      linarith [show (N₀ : ℝ) * (l1p_crt t.1.2.2.2.1 t.1.2.2.2.2 : ℝ) ≤ (t.1.2.2.2.1 : ℝ) by exact_mod_cast h2']))
    have hl2p_le : l2p_crt t.1.2.2.2.1 t.1.2.2.2.2 ≤ L1_cap := Nat.le_floor ((le_div_iff₀ hN0_pos).mpr (by
      have h1 : (t.1.2.2.2.2 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl2_m).2).trans (Nat.floor_le (by positivity))
      have h2' := Nat.mul_le_mul_right (l2p_crt t.1.2.2.2.1 t.1.2.2.2.2) hn0_lo; rw [n0_mul_l2p] at h2'
      linarith [show (N₀ : ℝ) * (l2p_crt t.1.2.2.2.1 t.1.2.2.2.2 : ℝ) ≤ (t.1.2.2.2.2 : ℝ) by exact_mod_cast h2']))
    have hn0_ub : n0_crt t.1.2.2.2.1 t.1.2.2.2.2 ≤ 2 * N₀ := by
      dsimp only [N₀]; rw [pow_succ'] at hn0_hi; omega
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨n0_pos (Nat.lt_of_lt_of_le (by norm_num) hl1_ge2), hn0_ub⟩,
      Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨hh2_m, hk_m⟩⟩⟩⟩
    · dsimp only [key, ev]; split_ifs
      · exact Finset.mem_Icc.mpr ⟨e2p_pos he2, he2p_le⟩
      · exact Finset.mem_Icc.mpr ⟨e1p_pos he1, he1p_le⟩
    · dsimp only [key, lv]; split_ifs
      · exact Finset.mem_Icc.mpr ⟨l1p_pos (Nat.lt_of_lt_of_le (by norm_num) hl1_ge2), hl1p_le⟩
      · exact Finset.mem_Icc.mpr ⟨l2p_pos (Nat.lt_of_lt_of_le (by norm_num) hl2_ge2), hl2p_le⟩
  have hfib_key : ∀ y ∈ KeyBox, ((Hits.filter (fun t => key t = y)).card : ℝ) ≤ T ^ 4 := by
    intro y hy
    obtain ⟨_, hy2⟩ := Finset.mem_product.mp hy
    obtain ⟨hev_m, hy3⟩ := Finset.mem_product.mp hy2
    obtain ⟨hlv_m, hy4⟩ := Finset.mem_product.mp hy3
    obtain ⟨hh2_m, hk_m⟩ := Finset.mem_product.mp hy4
    set M_val : ℕ := y.2.1 * y.2.2.1 * y.2.2.2.1.toNat + y.2.2.2.2
    have hh2_pos : 0 < y.2.2.2.1 := (Finset.mem_Icc.mp hh2_m).1
    have hk_pos : 0 < y.2.2.2.2 := (Finset.mem_Icc.mp hk_m).1
    have hM_pos : 0 < M_val := by dsimp only [M_val]; omega
    have hM_le : (M_val : ℝ) ≤ 16 * (H_cur : ℝ) * E * L + 2 * P_m := by
      have hev_le : (y.2.1 : ℝ) ≤ 2 * E := (Nat.cast_le.mpr (Finset.mem_Icc.mp hev_m).2).trans
        ((Nat.floor_le (by positivity)).trans (div_le_self (by positivity) (by exact_mod_cast Nat.one_le_pow k_e0 2 (by norm_num))))
      have hlv_le : (y.2.2.1 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Icc.mp hlv_m).2).trans
        ((Nat.floor_le (by positivity)).trans (div_le_self (by positivity) (by exact_mod_cast Nat.one_le_pow k_n0 2 (by norm_num))))
      have hh2_le : (y.2.2.2.1.toNat : ℝ) ≤ 2 * (H_cur : ℝ) := by
        have h1 : y.2.2.2.1 ≤ 2 * (H_cur : ℤ) := (Finset.mem_Icc.mp hh2_m).2
        exact_mod_cast (show y.2.2.2.1.toNat ≤ 2 * H_cur by omega)
      have hk_le : (y.2.2.2.2 : ℝ) ≤ 2 * P_m := (Nat.cast_le.mpr (Finset.mem_Icc.mp hk_m).2).trans (Nat.floor_le (by positivity))
      dsimp only [M_val]; push_cast
      have hprod : (y.2.1 : ℝ) * (y.2.2.1 : ℝ) * (y.2.2.2.1.toNat : ℝ) ≤ (2 * E) * (2 * L) * (2 * (H_cur : ℝ)) := by
        gcongr
      have hHEL : 0 ≤ (H_cur : ℝ) * E * L := by positivity
      linarith


    set Fy := Hits.filter (fun t => key t = y)
    have hmaps_M : ∀ t ∈ Fy, (eu t.1, lu t.1) ∈ M_val.divisors ×ˢ M_val.divisors := by
      intro t ht
      obtain ⟨htH, hky⟩ := Finset.mem_filter.mp ht
      have heq_hit := (Finset.mem_filter.mp htH).2
      have hh1_pos : 0 < t.2.1.1 := by
        obtain ⟨_, h2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp htH).1
        obtain ⟨hp, _⟩ := Finset.mem_product.mp h2
        obtain ⟨hh1, _⟩ := Finset.mem_product.mp hp
        exact (Finset.mem_Icc.mp hh1).1
      have hprod_M : eu t.1 * lu t.1 * t.2.1.1.toNat = M_val := by
        have hv_eq : v' t.1 = y.2.1 * y.2.2.1 := by
          have hev_eq : ev t.1 = y.2.1 := congrArg (fun z => z.2.1) hky
          have hlv_eq : lv t.1 = y.2.2.1 := congrArg (fun z => z.2.2.1) hky
          rw [← hev_eq, ← hlv_eq]; dsimp only [v', ev, lv]; split_ifs <;> rfl
        have hu_eq : u' t.1 = eu t.1 * lu t.1 := by dsimp only [u', eu, lu]; split_ifs <;> rfl
        have hh2_eq : t.2.1.2 = y.2.2.2.1 := congrArg (fun z => z.2.2.2.1) hky
        have hk_eq : t.2.2 = y.2.2.2.2 := congrArg (fun z => z.2.2.2.2) hky
        have hz_eq : ((eu t.1 * lu t.1 * t.2.1.1.toNat : ℕ) : ℤ) = (M_val : ℤ) := by
          dsimp only [M_val]; push_cast
          rw [Int.toNat_of_nonneg hh1_pos.le, Int.toNat_of_nonneg hh2_pos.le]
          rw [hu_eq, hv_eq, hh2_eq, hk_eq] at heq_hit
          push_cast at heq_hit; linarith
        exact_mod_cast hz_eq
      exact Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨⟨lu t.1 * t.2.1.1.toNat, by rw [← hprod_M]; ring⟩, hM_pos.ne'⟩,
         Nat.mem_divisors.mpr ⟨⟨eu t.1 * t.2.1.1.toNat, by rw [← hprod_M]; ring⟩, hM_pos.ne'⟩⟩
    have hfib_M : ∀ q ∈ M_val.divisors ×ˢ M_val.divisors,
        ((Fy.filter (fun t => (eu t.1, lu t.1) = q)).card : ℝ) ≤ T ^ 2 := by
      intro q _
      set G := Fy.filter (fun t => (eu t.1, lu t.1) = q)
      by_cases hgne : G.Nonempty
      · obtain ⟨t₀, ht0⟩ := hgne
        obtain ⟨ht0F, ht0q⟩ := Finset.mem_filter.mp ht0
        obtain ⟨ht0H, ht0y⟩ := Finset.mem_filter.mp ht0F
        have hx0_ne := (Finset.mem_product.mp (Finset.mem_filter.mp ht0H).1).1
        have hval0 := (Finset.mem_filter.mp hx0_ne).1
        have hne0 := (Finset.mem_filter.mp hx0_ne).2.1
        obtain ⟨_, he1_0, he2_0, hl1_0, hl2_0, hcop0, _, hdvd0⟩ := mem_validLabels_pos hE hL hR hval0
        set diff_n : ℕ := ((l1p_crt t₀.1.2.2.2.1 t₀.1.2.2.2.2 : ℤ) - (l2p_crt t₀.1.2.2.2.1 t₀.1.2.2.2.2 : ℤ)).natAbs
        have hdiff_pos : 0 < diff_n := Int.natAbs_pos.mpr fun h0 => hne0 (by
          have heq : l1p_crt t₀.1.2.2.2.1 t₀.1.2.2.2.2 = l2p_crt t₀.1.2.2.2.1 t₀.1.2.2.2.2 := by omega
          have h1 := n0_mul_l1p t₀.1.2.2.2.1 t₀.1.2.2.2.2; have h2 := n0_mul_l2p t₀.1.2.2.2.1 t₀.1.2.2.2.2
          rw [heq] at h1; exact h1.symm.trans h2)
        have hdiff_le : (diff_n : ℝ) ≤ 16 * (H_cur : ℝ) * E * L + 2 * P_m := by
          obtain ⟨hmb, _⟩ := Finset.mem_filter.mp hval0
          obtain ⟨_, hm2⟩ := Finset.mem_product.mp hmb
          obtain ⟨_, hm3⟩ := Finset.mem_product.mp hm2
          obtain ⟨_, hm4⟩ := Finset.mem_product.mp hm3
          obtain ⟨hl1m, hl2m⟩ := Finset.mem_product.mp hm4
          have hl1_hi : (t₀.1.2.2.2.1 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl1m).2).trans (Nat.floor_le (by positivity))
          have hl2_hi : (t₀.1.2.2.2.2 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl2m).2).trans (Nat.floor_le (by positivity))
          have h1 : diff_n ≤ max t₀.1.2.2.2.1 t₀.1.2.2.2.2 := by
            have a1 : l1p_crt t₀.1.2.2.2.1 t₀.1.2.2.2.2 ≤ t₀.1.2.2.2.1 := Nat.div_le_self _ _
            have a2 : l2p_crt t₀.1.2.2.2.1 t₀.1.2.2.2.2 ≤ t₀.1.2.2.2.2 := Nat.div_le_self _ _
            dsimp only [diff_n]; omega
          have h2 : ((max t₀.1.2.2.2.1 t₀.1.2.2.2.2 : ℕ) : ℝ) ≤ 2 * L := by rw [Nat.cast_max]; exact max_le hl1_hi hl2_hi
          have hH1 : (1 : ℝ) ≤ (H_cur : ℝ) := by exact_mod_cast hH
          have hHE : 1 ≤ (H_cur : ℝ) * E := one_le_mul_of_one_le_of_one_le hH1 hE
          have h3 : 2 * L ≤ 16 * (H_cur : ℝ) * E * L + 2 * P_m := by nlinarith [hHE, hL, hPm]
          exact (Nat.cast_le.mpr h1).trans (h2.trans h3)
        have hsame : ∀ t ∈ G,
            n0_crt t.1.2.2.2.1 t.1.2.2.2.2 = n0_crt t₀.1.2.2.2.1 t₀.1.2.2.2.2 ∧
            e1p_crt t.1.2.1 t.1.2.2.1 = e1p_crt t₀.1.2.1 t₀.1.2.2.1 ∧
            e2p_crt t.1.2.1 t.1.2.2.1 = e2p_crt t₀.1.2.1 t₀.1.2.2.1 ∧
            l1p_crt t.1.2.2.2.1 t.1.2.2.2.2 = l1p_crt t₀.1.2.2.2.1 t₀.1.2.2.2.2 ∧
            l2p_crt t.1.2.2.2.1 t.1.2.2.2.2 = l2p_crt t₀.1.2.2.2.1 t₀.1.2.2.2.2 ∧
            t.2.1.1 = t₀.2.1.1 ∧ t.2.1.2 = t₀.2.1.2 ∧ t.2.2 = t₀.2.2 := by
          intro t ht
          obtain ⟨htF, htq⟩ := Finset.mem_filter.mp ht
          obtain ⟨htH, hty⟩ := Finset.mem_filter.mp htF
          have hky := hty.trans ht0y.symm
          have hqq := htq.trans ht0q.symm
          have hn0 : n0_crt t.1.2.2.2.1 t.1.2.2.2.2 = n0_crt t₀.1.2.2.2.1 t₀.1.2.2.2.2 := congrArg (fun z => z.1) hky
          have hev_eq : ev t.1 = ev t₀.1 := congrArg (fun z => z.2.1) hky
          have hlv_eq : lv t.1 = lv t₀.1 := congrArg (fun z => z.2.2.1) hky
          have heu_eq : eu t.1 = eu t₀.1 := congrArg Prod.fst hqq
          have hlu_eq : lu t.1 = lu t₀.1 := congrArg Prod.snd hqq
          have hh2_eq : t.2.1.2 = t₀.2.1.2 := congrArg (fun z => z.2.2.2.1) hky
          have hk_eq : t.2.2 = t₀.2.2 := congrArg (fun z => z.2.2.2.2) hky
          have hfour : e1p_crt t.1.2.1 t.1.2.2.1 = e1p_crt t₀.1.2.1 t₀.1.2.2.1 ∧
              e2p_crt t.1.2.1 t.1.2.2.1 = e2p_crt t₀.1.2.1 t₀.1.2.2.1 ∧
              l1p_crt t.1.2.2.2.1 t.1.2.2.2.2 = l1p_crt t₀.1.2.2.2.1 t₀.1.2.2.2.2 ∧
              l2p_crt t.1.2.2.2.1 t.1.2.2.2.2 = l2p_crt t₀.1.2.2.2.1 t₀.1.2.2.2.2 := by
            dsimp only [ev, lv, eu, lu] at hev_eq hlv_eq heu_eq hlu_eq
            split_ifs at hev_eq hlv_eq heu_eq hlu_eq
            · exact ⟨heu_eq, hev_eq, hlv_eq, hlu_eq⟩
            · exact ⟨hev_eq, heu_eq, hlu_eq, hlv_eq⟩
          have hh1_eq : t.2.1.1 = t₀.2.1.1 := by
            have he1_hit := (Finset.mem_filter.mp htH).2
            have he0_hit := (Finset.mem_filter.mp ht0H).2
            have hu_eq : u' t.1 = u' t₀.1 := by dsimp only [u']; rw [hfour.1, hfour.2.1, hfour.2.2.1, hfour.2.2.2]
            have hv_eq : v' t.1 = v' t₀.1 := by dsimp only [v']; rw [hfour.1, hfour.2.1, hfour.2.2.1, hfour.2.2.2]
            have hu_pos : 0 < u' t₀.1 := by
              dsimp only [u']; split_ifs
              · exact Nat.mul_pos (e1p_pos he1_0) (l2p_pos (by omega))
              · exact Nat.mul_pos (e2p_pos he2_0) (l1p_pos (by omega))
            have hune : (u' t₀.1 : ℤ) ≠ 0 := by exact_mod_cast hu_pos.ne'
            rw [hu_eq, hv_eq, hh2_eq, hk_eq] at he1_hit
            exact mul_left_cancel₀ hune (by linarith)
          exact ⟨hn0, hfour.1, hfour.2.1, hfour.2.2.1, hfour.2.2.2, hh1_eq, hh2_eq, hk_eq⟩
        have hG_le : G.card ≤ (diff_n.divisors ×ˢ diff_n.divisors).card := by
          refine Finset.card_le_card_of_injOn (fun t => (t.1.1, e0_crt t.1.2.1 t.1.2.2.1)) ?_ ?_
          · intro t ht
            obtain ⟨_, _, _, hl1eq, hl2eq, _, _, _⟩ := hsame t ht
            have hval := (Finset.mem_filter.mp (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1).1).1).1
            obtain ⟨_, _, _, _, _, hcop, _, hdvd⟩ := mem_validLabels_pos hE hL hR hval
            have hlp := crt_div_lp_sub hcop hdvd
            rw [hl1eq, hl2eq] at hlp
            have hnat : t.1.1 * e0_crt t.1.2.1 t.1.2.2.1 ∣ diff_n := by
              have ht' := Int.natAbs_dvd_natAbs.mpr hlp; rwa [Int.natAbs_natCast] at ht'
            exact Finset.mem_coe.mpr (Finset.mem_product.mpr
              ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans hnat, hdiff_pos.ne'⟩,
               Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans hnat, hdiff_pos.ne'⟩⟩)
          · intro t₁ h1 t₂ h2 heq
            dsimp only at heq
            obtain ⟨hn01, he11, he21, hl11, hl21, hh11, hh21, hk1⟩ := hsame t₁ h1
            obtain ⟨hn02, he12, he22, hl12, hl22, hh12, hh22, hk2⟩ := hsame t₂ h2
            have hr_eq : t₁.1.1 = t₂.1.1 := congrArg (fun p : ℕ × ℕ => p.1) heq
            have he0_eq : e0_crt t₁.1.2.1 t₁.1.2.2.1 = e0_crt t₂.1.2.1 t₂.1.2.2.1 := congrArg (fun p : ℕ × ℕ => p.2) heq
            have hx_eq : t₁.1 = t₂.1 := Prod.ext hr_eq
              (Prod.ext (by rw [← e0_mul_e1p t₁.1.2.1 t₁.1.2.2.1, ← e0_mul_e1p t₂.1.2.1 t₂.1.2.2.1, he0_eq, he11, he12])
              (Prod.ext (by rw [← e0_mul_e2p t₁.1.2.1 t₁.1.2.2.1, ← e0_mul_e2p t₂.1.2.1 t₂.1.2.2.1, he0_eq, he21, he22])
              (Prod.ext (by rw [← n0_mul_l1p t₁.1.2.2.2.1 t₁.1.2.2.2.2, ← n0_mul_l1p t₂.1.2.2.2.1 t₂.1.2.2.2.2, hn01, hn02, hl11, hl12])
              (by rw [← n0_mul_l2p t₁.1.2.2.2.1 t₁.1.2.2.2.2, ← n0_mul_l2p t₂.1.2.2.2.1 t₂.1.2.2.2.2, hn01, hn02, hl21, hl22]))))
            exact Prod.ext hx_eq (Prod.ext (Prod.ext (hh11.trans hh12.symm) (hh21.trans hh22.symm)) (hk1.trans hk2.symm))
        calc (G.card : ℝ)
            ≤ ((diff_n.divisors ×ˢ diff_n.divisors).card : ℝ) := Nat.cast_le.mpr hG_le
          _ = (diff_n.divisors.card : ℝ) ^ 2 := by rw [Finset.card_product, Nat.cast_mul, sq]
          _ ≤ T ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (htau diff_n hdiff_pos hdiff_le) 2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hgne, Finset.card_empty, Nat.cast_zero]; positivity
    have hsum_Fy : (Fy.card : ℝ) = ∑ q ∈ M_val.divisors ×ˢ M_val.divisors,
        ((Fy.filter (fun t => (eu t.1, lu t.1) = q)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := fun t => (eu t.1, lu t.1))
        (s := Fy) (t := M_val.divisors ×ˢ M_val.divisors) (fun t ht => Finset.mem_coe.mpr (hmaps_M t ht))
    rw [hsum_Fy]
    calc (∑ q ∈ M_val.divisors ×ˢ M_val.divisors, _)
        ≤ ∑ _q ∈ M_val.divisors ×ˢ M_val.divisors, T ^ 2 := Finset.sum_le_sum hfib_M
      _ = ((M_val.divisors ×ˢ M_val.divisors).card : ℝ) * T ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (M_val.divisors.card : ℝ) ^ 2 * T ^ 2 := by rw [Finset.card_product, Nat.cast_mul, ← sq]
      _ ≤ T ^ 2 * T ^ 2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (htau M_val hM_pos hM_le) 2) (sq_nonneg _)
      _ = T ^ 4 := by ring
  have hhits_le : (Hits.card : ℝ) ≤ 64 * T ^ 4 * L * (E / (E₀ : ℝ)) * (H_cur : ℝ) * P_m := by
    have hsum_H : (Hits.card : ℝ) = ∑ y ∈ KeyBox, ((Hits.filter (fun t => key t = y)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := key) (s := Hits) (t := KeyBox)
        (fun t ht => Finset.mem_coe.mpr (hmaps_key t ht))
    rw [hsum_H]
    calc (∑ y ∈ KeyBox, _)
        ≤ ∑ _y ∈ KeyBox, T ^ 4 := Finset.sum_le_sum hfib_key
      _ = (KeyBox.card : ℝ) * T ^ 4 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (((2 * N₀ : ℕ) : ℝ) * ((E1_cap : ℝ) * ((L1_cap : ℝ) * (((positiveFreq H_cur).card : ℝ) * (⌊2 * P_m⌋₊ : ℝ))))) * T ^ 4 := by
          dsimp only [KeyBox]; simp only [Finset.card_product, Nat.card_Icc, Nat.add_sub_cancel, Nat.cast_mul]
      _ ≤ ((2 * (N₀ : ℝ)) * ((2 * E / (E₀ : ℝ)) * ((2 * L / (N₀ : ℝ)) * ((2 * (H_cur : ℝ)) * (2 * P_m))))) * T ^ 4 := by
          have hE1 : (E1_cap : ℝ) ≤ 2 * E / (E₀ : ℝ) := Nat.floor_le (by positivity)
          have hL1 : (L1_cap : ℝ) ≤ 2 * L / (N₀ : ℝ) := Nat.floor_le (by positivity)
          have hP2 : (⌊2 * P_m⌋₊ : ℝ) ≤ 2 * P_m := Nat.floor_le (by positivity)
          have hHc : ((positiveFreq H_cur).card : ℝ) = 2 * (H_cur : ℝ) := by
            unfold positiveFreq; rw [Int.card_Icc]; have : (2 * (H_cur : ℤ) + 1 - 1).toNat = 2 * H_cur := by omega
            rw [this]; push_cast; ring
          rw [hHc]; push_cast; gcongr
      _ ≤ 64 * T ^ 4 * L * (E / (E₀ : ℝ)) * (H_cur : ℝ) * P_m := by
          have heq : ((2 * (N₀ : ℝ)) * ((2 * E / (E₀ : ℝ)) * ((2 * L / (N₀ : ℝ)) * ((2 * (H_cur : ℝ)) * (2 * P_m))))) * T ^ 4 =
              32 * T ^ 4 * L * (E / (E₀ : ℝ)) * (H_cur : ℝ) * P_m := by
            field_simp [hN0_pos.ne', hE0_pos.ne']; ring
          rw [heq]; have : 0 ≤ T ^ 4 * L * (E / (E₀ : ℝ)) * (H_cur : ℝ) * P_m := by positivity
          linarith
  calc (∑ x ∈ idxNe E L R_cur k_e0 k_n0 S, _)
      ≤ ∑ x ∈ idxNe E L R_cur k_e0 k_n0 S,
          (100 * positiveBudget ^ 4 * (1 + (H_cur : ℝ) / L_uv)) *
            ∑ k ∈ Finset.Icc 1 ⌊2 * P_m⌋₊, _ := Finset.sum_le_sum hpt
    _ = (100 * positiveBudget ^ 4 * (1 + (H_cur : ℝ) / L_uv)) * (Hits.card : ℝ) := by
        rw [← Finset.mul_sum, hsum_eq_hits]
    _ ≤ (100 * positiveBudget ^ 4 * (1 + (H_cur : ℝ) / L_uv)) * (64 * T ^ 4 * L * (E / (E₀ : ℝ)) * (H_cur : ℝ) * P_m) :=
        mul_le_mul_of_nonneg_left hhits_le (by positivity)
    _ = 6400 * positiveBudget ^ 4 * T ^ 4 * (1 + (H_cur : ℝ) / L_uv) * L * (E / (E₀ : ℝ)) * (H_cur : ℝ) * P_m := by ring

end

end Conjectures.Goldbach.Maynard11over21.TripleRoughBFISlice
