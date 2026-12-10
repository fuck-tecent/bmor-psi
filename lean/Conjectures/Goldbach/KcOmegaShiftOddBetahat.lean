import Mathlib
import Conjectures.Goldbach.KcOmegaShiftOddBetahat.SieveBadOdd
import Conjectures.Goldbach.KcOmegaShiftOddBetahat.MainAssemblyOdd

/-!
# Distribution of `Ω(|p - b|)` and `ω(|p - b|)` for fixed odd nonzero shifts `b`

Proves `Conjectures.Goldbach.KcOmegaShiftOddBetahat`: for every fixed nonzero odd integer `b`,
every `j ≥ 2`, and every `ε > 0`, eventually in `x`:
`(betaHat (j - 2) - ε) * HbOdd b j x ≤ pibb b j x ≤ pib b j x ≤ (4 - 3 * betaHat (j - 2) + ε) * HbOdd b j x`.
-/

namespace KcOmegaShiftOdd

open Finset Filter KcOmegaShiftEven
open scoped BigOperators Classical Topology

noncomputable section

private theorem multinomGood_bounds_se {r : ℕ} (hr : 7 ≤ r) {θ : ℕ → ℝ}
    (hθ0 : ∀ k < 7, θ k = 0) (hθ_pos : ∀ k ∈ Finset.Icc 7 r, 0 < θ k)
    (hθ_lt : ∀ k ∈ Finset.Icc 7 r, θ k < gamma k)
    (hθ_mono : ∀ k ∈ Finset.Icc 7 (r - 1), θ k ≤ θ (k + 1)) :
    0 ≤ multinomGood r θ ∧ multinomGood r θ ≤ 1 := by
  have hterm_nn : ∀ v : Fin r → ℕ,
      0 ≤ multinomTerm r (fun i => θ ((i : ℕ) + 1) - θ (i : ℕ)) (1 - θ r) v := fun v => by
    unfold multinomTerm
    have hθ_le : ∀ i : Fin r, 0 ≤ θ ((i : ℕ) + 1) - θ (i : ℕ) := fun i => by
      by_cases h6 : (i : ℕ) < 6
      · rw [hθ0 ((i : ℕ) + 1) (by omega), hθ0 (i : ℕ) (by omega)]; norm_num
      · by_cases heq : (i : ℕ) = 6
        · rw [heq, hθ0 6 (by norm_num), sub_zero]
          exact (hθ_pos 7 (Finset.mem_Icc.mpr ⟨le_rfl, hr⟩)).le
        · linarith [hθ_mono (i : ℕ) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
    have h1θ : 0 ≤ 1 - θ r := by
      linarith [hθ_lt r (Finset.mem_Icc.mpr ⟨hr, le_rfl⟩), gamma_lt_half r]
    exact mul_nonneg (mul_nonneg (by positivity)
      (Finset.prod_nonneg fun i _ => pow_nonneg (hθ_le i) _)) (pow_nonneg h1θ _)
  have hG0 : 0 ≤ multinomGood r θ := Finset.sum_nonneg fun v _ => by
    split_ifs <;> [exact hterm_nn v; exact le_rfl]
  have hB0 : 0 ≤ multinomBad r θ := Finset.sum_nonneg fun v _ => by
    split_ifs <;> [exact hterm_nn v; exact le_rfl]
  have hsum := multinomBad_add_multinomGood r θ (hθ0 0 (by norm_num))
  exact ⟨hG0, by linarith⟩

private theorem kc_omega_shift_ge9_step {b : ℤ} {r x : ℕ} {θ : ℕ → ℝ} {B ζ δd η C_E ε : ℝ}
    (hε : 0 < ε) (hδhi : δd ≤ 1 / 200) (hδ_eps : δd ≤ ε / 128) (hη : 0 < η) (hηCE : C_E * η ≤ ε / 16)
    (hη32 : η ≤ ε / 32) (hG0 : 0 ≤ multinomGood r θ) (hG1 : multinomGood r θ ≤ 1)
    (hBG_sum : multinomBad r θ + multinomGood r θ = 1)
    (hδ_close : |multinomBad r θ - (1 - betaHat r)| ≤ ε / 16)
    (hll1 : 1 ≤ Real.log (Real.log (x : ℝ)))
    (hMid_le_pibb : (((Finset.range (x + 1)).filter (fun p : ℕ =>
      Nat.Prime p ∧ η * (x : ℝ) ≤ (p : ℝ) ∧ b.natAbs < p ∧
      ∃ a' ∈ Munion θ B ζ δd r (Naux b x), (2 * a') ∣ Int.natAbs ((p : ℤ) - b) ∧
        (Int.natAbs ((p : ℤ) - b) / (2 * a')).Prime)).card : ℝ) ≤ (pibb b (r + 2) x : ℝ))
    (hMid_lo : ((1 - η) * multinomGood r θ - ε / 32) * HbOdd b (r + 2) x ≤
      (((Finset.range (x + 1)).filter (fun p : ℕ =>
        Nat.Prime p ∧ η * (x : ℝ) ≤ (p : ℝ) ∧ b.natAbs < p ∧
        ∃ a' ∈ Munion θ B ζ δd r (Naux b x), (2 * a') ∣ Int.natAbs ((p : ℤ) - b) ∧
          (Int.natAbs ((p : ℤ) - b) / (2 * a')).Prime)).card : ℝ))
    (hMid_hi : (((Finset.range (x + 1)).filter (fun p : ℕ =>
        Nat.Prime p ∧ η * (x : ℝ) ≤ (p : ℝ) ∧ b.natAbs < p ∧
        ∃ a' ∈ Munion θ B ζ δd r (Naux b x), (2 * a') ∣ Int.natAbs ((p : ℤ) - b) ∧
          (Int.natAbs ((p : ℤ) - b) / (2 * a')).Prime)).card : ℝ) ≤
      (((1 - η) * multinomGood r θ + ε / 32) / (1 - 4 * δd)) * HbOdd b (r + 2) x)
    (hEdge_le : (((Finset.range (x + 1)).filter (fun p : ℕ =>
        Nat.Prime p ∧ ((p : ℝ) < η * (x : ℝ) ∨ p ≤ b.natAbs) ∧
        ∃ a' ∈ Munion θ B ζ δd r (Naux b x), (2 * a') ∣ Int.natAbs ((p : ℤ) - b) ∧
          (Int.natAbs ((p : ℤ) - b) / (2 * a')).Prime)).card : ℝ) ≤
      C_E * η * HbOdd b (r + 2) x)
    (hBad_le : (((Finset.range (x + 1)).filter (fun p : ℕ =>
        Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = r + 2 ∧
        ∀ a' ∈ Munion θ B ζ δd r (Naux b x), ¬ ((2 * a') ∣ Int.natAbs ((p : ℤ) - b) ∧
          (Int.natAbs ((p : ℤ) - b) / (2 * a')).Prime ∧
          (Naux b x : ℝ) ^ ((1 : ℝ) / 2) < ((Int.natAbs ((p : ℤ) - b) / (2 * a') : ℕ) : ℝ)))).card : ℝ) ≤
      (4 * multinomBad r θ + ε / 8) * HbOdd b (r + 2) x) :
    (betaHat r - ε) * HbOdd b (r + 2) x ≤ (pibb b (r + 2) x : ℝ) ∧
    (pibb b (r + 2) x : ℝ) ≤ (pib b (r + 2) x : ℝ) ∧
    (pib b (r + 2) x : ℝ) ≤ (4 - 3 * betaHat r + ε) * HbOdd b (r + 2) x := by
  have hHnn : 0 ≤ HbOdd b (r + 2) x := by
    unfold HbOdd; simp only [Nat.add_sub_cancel]
    have hSb := Sb_pos b; have hll0 : 0 ≤ Real.log (Real.log (x : ℝ)) := by linarith
    positivity
  have hbh_lo : betaHat r - ε ≤ (1 - η) * multinomGood r θ - ε / 32 := by
    have hmb_hi := (abs_le.mp hδ_close).2
    have hG_ge : betaHat r - ε / 16 ≤ multinomGood r θ := by linarith
    have hηG : η * multinomGood r θ ≤ η := by nlinarith
    linarith
  have hMid_const : ((1 - η) * multinomGood r θ + ε / 32) / (1 - 4 * δd) ≤ multinomGood r θ + ε / 8 := by
    have h1m4 : 0 < 1 - 4 * δd := by linarith
    rw [div_le_iff₀ h1m4]
    have h1 : 4 * δd * multinomGood r θ ≤ 4 * ε / 128 := by nlinarith
    have h2 : (1 / 2 : ℝ) * δd * ε ≤ (1 / 400 : ℝ) * ε := by nlinarith
    nlinarith
  have hUp_const : (multinomGood r θ + ε / 8) + C_E * η + (4 * multinomBad r θ + ε / 8) ≤
      4 - 3 * betaHat r + ε := by
    have hmb_hi := (abs_le.mp hδ_close).2
    linarith
  set M := Munion θ B ζ δd r (Naux b x)
  set Mid := (Finset.range (x + 1)).filter (fun p : ℕ =>
    Nat.Prime p ∧ η * (x : ℝ) ≤ (p : ℝ) ∧ b.natAbs < p ∧
    ∃ a' ∈ M, (2 * a') ∣ Int.natAbs ((p : ℤ) - b) ∧ (Int.natAbs ((p : ℤ) - b) / (2 * a')).Prime)
  set Edge := (Finset.range (x + 1)).filter (fun p : ℕ =>
    Nat.Prime p ∧ ((p : ℝ) < η * (x : ℝ) ∨ p ≤ b.natAbs) ∧
    ∃ a' ∈ M, (2 * a') ∣ Int.natAbs ((p : ℤ) - b) ∧ (Int.natAbs ((p : ℤ) - b) / (2 * a')).Prime)
  set Bad := (Finset.range (x + 1)).filter (fun p : ℕ =>
    Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = r + 2 ∧
    ∀ a' ∈ M, ¬ ((2 * a') ∣ Int.natAbs ((p : ℤ) - b) ∧ (Int.natAbs ((p : ℤ) - b) / (2 * a')).Prime ∧
      (Naux b x : ℝ) ^ ((1 : ℝ) / 2) < ((Int.natAbs ((p : ℤ) - b) / (2 * a') : ℕ) : ℝ)))
  have hpib_le_sum : (pib b (r + 2) x : ℝ) ≤ (Mid.card : ℝ) + (Edge.card : ℝ) + (Bad.card : ℝ) := by
    have hsub : (Finset.range (x + 1)).filter (fun p : ℕ =>
        Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = r + 2) ⊆
        (Mid ∪ Edge) ∪ Bad := fun p hp => by
      obtain ⟨hpR, hpr, hcf⟩ := Finset.mem_filter.mp hp
      by_cases hbad : ∀ a' ∈ M, ¬ ((2 * a') ∣ Int.natAbs ((p : ℤ) - b) ∧
          (Int.natAbs ((p : ℤ) - b) / (2 * a')).Prime ∧
          (Naux b x : ℝ) ^ ((1 : ℝ) / 2) < ((Int.natAbs ((p : ℤ) - b) / (2 * a') : ℕ) : ℝ))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpR, hpr, hcf, hbad⟩)
      · push Not at hbad
        obtain ⟨a', ha'M, hdvd, hqp, _⟩ := hbad
        by_cases hwin : η * (x : ℝ) ≤ (p : ℝ) ∧ b.natAbs < p
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hpR, hpr, hwin.1, hwin.2, a', ha'M, hdvd, hqp⟩))
        · have hedge : (p : ℝ) < η * (x : ℝ) ∨ p ≤ b.natAbs := by
            by_cases h1 : η * (x : ℝ) ≤ (p : ℝ)
            · right; have : ¬ b.natAbs < p := fun h2 => hwin ⟨h1, h2⟩; omega
            · left; linarith
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨hpR, hpr, hedge, a', ha'M, hdvd, hqp⟩))
    have hnat : pib b (r + 2) x ≤ Mid.card + Edge.card + Bad.card := by
      unfold pib
      exact (Finset.card_le_card hsub).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    exact_mod_cast hnat
  refine ⟨?_, Nat.cast_le.mpr (pibb_le_pib b (r + 2) x), ?_⟩
  · exact (mul_le_mul_of_nonneg_right hbh_lo hHnn).trans (hMid_lo.trans hMid_le_pibb)
  · have hMid_u : (Mid.card : ℝ) ≤ (multinomGood r θ + ε / 8) * HbOdd b (r + 2) x :=
      hMid_hi.trans (mul_le_mul_of_nonneg_right hMid_const hHnn)
    have hSum_u : (Mid.card : ℝ) + (Edge.card : ℝ) + (Bad.card : ℝ) ≤
        ((multinomGood r θ + ε / 8) + C_E * η + (4 * multinomBad r θ + ε / 8)) * HbOdd b (r + 2) x := by
      linarith only [hMid_u, hEdge_le, hBad_le]
    exact hpib_le_sum.trans (hSum_u.trans (mul_le_mul_of_nonneg_right hUp_const hHnn))

theorem kc_omega_shift_odd_betahat_core {b : ℤ} (hb : b ≠ 0) (hbo : Odd b)
    {j : ℕ} (hj : 2 ≤ j) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      (betaHat (j - 2) - ε) * HbOdd b j x ≤ (pibb b j x : ℝ) ∧
      (pibb b j x : ℝ) ≤ (pib b j x : ℝ) ∧
      (pib b j x : ℝ) ≤ (4 - 3 * betaHat (j - 2) + ε) * HbOdd b j x := by
  by_cases hj8 : j ≤ 8
  · have hbh0 : betaHat (j - 2) = 0 := betaHat_eq_zero_of_le_six (by omega)
    obtain ⟨x_up, hUp⟩ := pib_upper_le_eight_odd hb hbo hj hj8 hε
    have hll : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    obtain ⟨x_ll, hxll⟩ := eventually_atTop.mp (hll.eventually (eventually_ge_atTop (1 : ℝ)))
    refine ⟨max x_up (max x_ll 10), fun x hx => ?_⟩
    have hll1 := hxll x ((le_max_left x_ll 10).trans ((le_max_right _ _).trans hx))
    have hHnn : 0 ≤ HbOdd b j x := by
      unfold HbOdd; have hSb := Sb_pos b; have hll0 : 0 ≤ Real.log (Real.log (x : ℝ)) := by linarith
      positivity
    rw [hbh0]
    refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) (pibb b j x)],
      Nat.cast_le.mpr (pibb_le_pib b j x), ?_⟩
    have hup := hUp x ((le_max_left _ _).trans hx)
    linarith
  · let r := j - 2
    have hr : 7 ≤ r := by omega
    have hj_eq : j = r + 2 := by omega
    rw [hj_eq, Nat.add_sub_cancel]
    obtain ⟨δ, hδ_pos, hδ_lt, hδ_close⟩ := exists_perturbed_theta hr (τ := ε / 16) (by positivity)
    let θ : ℕ → ℝ := thetaPert δ
    have hθ0 : ∀ k < 7, θ k = 0 := fun k hk => by dsimp [θ, thetaPert]; rw [ite_eq_right (by omega)]
    have hθ_pos : ∀ k ∈ Finset.Icc 7 r, 0 < θ k := fun k hk => by
      have hk7 := (Finset.mem_Icc.mp hk).1
      dsimp [θ, thetaPert]; rw [ite_eq_left hk7]
      have h7 : gamma 7 = 1 / 18 := by unfold gamma; norm_num
      linarith [gamma_mono hk7]
    have hθ_lt : ∀ k ∈ Finset.Icc 7 r, θ k < gamma k := fun k hk => by
      dsimp [θ, thetaPert]; rw [ite_eq_left (Finset.mem_Icc.mp hk).1]; linarith
    have hθ_mono : ∀ k ∈ Finset.Icc 7 (r - 1), θ k ≤ θ (k + 1) := fun k hk => by
      have hk7 := (Finset.mem_Icc.mp hk).1
      dsimp [θ, thetaPert]; rw [ite_eq_left hk7, ite_eq_left (by omega : 7 ≤ k + 1)]
      linarith [gamma_mono (Nat.le_succ k)]
    obtain ⟨hG0, hG1⟩ := multinomGood_bounds_se hr hθ0 hθ_pos hθ_lt hθ_mono
    have hBG_sum := multinomBad_add_multinomGood r θ (hθ0 0 (by norm_num))
    obtain ⟨ζ₁, hζ₁lo, hζ₁lt, hTot_all⟩ :=
      sum_inv_totient_Munion_close hr hθ0 hθ_pos hθ_lt hθ_mono (τ := (ε / 32) / 8) (by positivity)
    obtain ⟨ζ₂, _, hζ₂lt, hBad_all⟩ :=
      pib_upper_bad_odd hb hbo hr hθ0 hθ_pos hθ_lt hθ_mono hε
    let ζ : ℝ := (max ζ₁ ζ₂ + 1) / 2
    have hζ_ge1 : ζ₁ ≤ ζ := by have := le_max_left ζ₁ ζ₂; have := max_lt hζ₁lt hζ₂lt; dsimp [ζ] at *; linarith
    have hζ_ge2 : ζ₂ ≤ ζ := by have := le_max_right ζ₁ ζ₂; have := max_lt hζ₁lt hζ₂lt; dsimp [ζ] at *; linarith
    have hζlo : (1 : ℝ) / 2 ≤ ζ := hζ₁lo.trans hζ_ge1
    have hζ1 : ζ < 1 := by have := max_lt hζ₁lt hζ₂lt; dsimp [ζ]; linarith
    let δd : ℝ := min (1 / 200) (ε / 128)
    have hδ0 : 0 < δd := lt_min (by norm_num) (by positivity)
    have hδhi : δd ≤ 1 / 200 := min_le_left _ _
    have hδ_eps : δd ≤ ε / 128 := min_le_right _ _
    obtain ⟨B, hB, hMid_all⟩ := count_mid_shift_bounds_odd hb hbo hr hθ0 hθ_pos hθ_lt hθ_mono
      hζlo hζ1 hδ0 hδhi (τ := ε / 32) (by positivity)
    obtain ⟨C_E, hCE, hEdge_all⟩ := edge_shift_Munion_le_odd hb hbo hr hθ0 hθ_pos hθ_lt hθ_mono
      hB hζlo hζ1 hδ0 hδhi
    let η : ℝ := min (1 / 4) (min (ε / (16 * C_E)) (ε / 32))
    have hη : 0 < η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
    have hη4 : η ≤ 1 / 4 := min_le_left _ _
    have hηCE : C_E * η ≤ ε / 16 := by
      have h1 : η ≤ ε / (16 * C_E) := (min_le_right _ _).trans (min_le_left _ _)
      have h2 := mul_le_mul_of_nonneg_left h1 hCE.le
      rwa [show C_E * (ε / (16 * C_E)) = ε / 16 by field_simp [hCE.ne']] at h2
    have hη32 : η ≤ ε / 32 := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨x_mid, hMid⟩ := hMid_all B le_rfl η hη hη4 (hTot_all ζ hζ_ge1 hζ1 B δd hB hδ0 hδhi)
    obtain ⟨x_edge, hEdge⟩ := hEdge_all η hη hη4
    obtain ⟨x_bad, hBad⟩ := hBad_all ζ hζ_ge2 hζ1 B δd hB hδ0 hδhi
    have hll : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    obtain ⟨x_ll, hxll⟩ := eventually_atTop.mp (hll.eventually (eventually_ge_atTop (1 : ℝ)))
    refine ⟨max (max x_mid x_edge) (max x_bad x_ll), fun x hx => ?_⟩
    obtain ⟨hMid_le_pibb, hMid_lo, hMid_hi⟩ :=
      hMid x ((le_max_left x_mid x_edge).trans ((le_max_left _ _).trans hx))
    exact kc_omega_shift_ge9_step hε hδhi hδ_eps hη hηCE hη32 hG0 hG1 hBG_sum hδ_close
      (hxll x ((le_max_right x_bad x_ll).trans ((le_max_right _ _).trans hx)))
      hMid_le_pibb hMid_lo hMid_hi
      (hEdge x ((le_max_right x_mid x_edge).trans ((le_max_left _ _).trans hx)))
      (hBad x ((le_max_left x_bad x_ll).trans ((le_max_right _ _).trans hx)))

end

end KcOmegaShiftOdd

theorem Conjectures.Goldbach.KcOmegaShiftOddBetahat : (by
  classical
  exact
    let C₂ : ℝ := ∏' p : ℕ, if Nat.Prime p ∧ 2 < p then 1 - 1/((p:ℝ)-1)^2 else 1
    let Sb : ℤ → ℝ := fun b => 2 * C₂ * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)
    let Hb : ℤ → ℕ → ℕ → ℝ := fun b j x => Sb b / 2 * (x:ℝ) * (Real.log (Real.log (x:ℝ)))^(j-2) / (((Nat.factorial (j-2)):ℝ) * (Real.log (x:ℝ))^2)
    let pib : ℤ → ℕ → ℕ → ℕ := fun b j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p:ℤ)-b)) = j)).card
    let pibb : ℤ → ℕ → ℕ → ℕ := fun b j x => ((Finset.range (x+1)).filter (fun p => Nat.Prime p ∧ Squarefree (Int.natAbs ((p:ℤ)-b)) ∧ (Int.natAbs ((p:ℤ)-b)).primeFactors.card = j)).card
    let gamma : ℕ → ℝ := fun k => if 7 ≤ k then ((k:ℝ)-6)/(2*(k:ℝ)+4) else 0
    let betaHat : ℕ → ℝ := fun n => 1 - ((Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => (1:ℝ)) (fun t phi s => if s ≤ t then phi s else 1 - ∑ i ∈ Finset.Icc 1 (t+1), (Nat.choose (t+1) i : ℝ) * (gamma (n - (t+1) + i))^i * phi (t+1-i)) n) n)
    ∀ b : ℤ, Odd b → b ≠ 0 → ∀ j : ℕ, 2 ≤ j → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      (betaHat (j-2) - ε) * Hb b j x ≤ (pibb b j x : ℝ) ∧ (pibb b j x : ℝ) ≤ (pib b j x : ℝ) ∧
      (pib b j x : ℝ) ≤ (4 - 3 * betaHat (j-2) + ε) * Hb b j x) := by
  dsimp only
  intro b hbo hb j hj ε hε
  exact KcOmegaShiftOdd.kc_omega_shift_odd_betahat_core hb hbo hj hε
