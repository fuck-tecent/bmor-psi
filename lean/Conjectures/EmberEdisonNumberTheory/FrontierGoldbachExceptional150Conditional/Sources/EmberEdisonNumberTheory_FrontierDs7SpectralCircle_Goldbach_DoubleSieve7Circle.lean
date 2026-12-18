import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7SpectralCircle_Goldbach_DoubleSieve7CircleScales
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierDs7SpectralCircle_Goldbach_DoubleSieve7SpectralEstimateTop
import Conjectures.EmberEdisonNumberTheory.FrontierTypeI2GridTransfer.Goldbach.DoubleSieve7SpectralDefs
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierTypeI2Circle_Goldbach_DoubleSieve5TypeI2Shell
import Conjectures.EmberEdisonNumberTheory.FrontierGoldbachExceptional150Conditional.Sources.EmberEdisonNumberTheory_FrontierTypeI2Circle_Goldbach_DoubleSieve5TypeI2ShellRetained

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve7Circle (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach.DS7

open Finset Function MeasureTheory DS5Plan DoubleSieve5TypeI2Shell
open scoped Classical

noncomputable section

private theorem norm_add_four_sq_le (a b c d : ℂ) :
    ‖a + b + c + d‖ ^ 2 ≤ 4 * (‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2) := by
  rw [add_assoc (a + b)]
  have h₁ := norm_add_sq_le (a + b) (c + d)
  have h₂ := norm_add_sq_le a b
  have h₃ := norm_add_sq_le c d
  linarith only [h₁, h₂, h₃]

private def chartSquare {X : ℕ} (U : wideCentres X → Set ℝ) (f : wideCentres X → ℝ → ℂ) : ℝ :=
  ∑ i : wideCentres X, ∫ α in U i, ‖f i α‖ ^ (2 : ℕ)

private theorem integrate_chart_split {X : ℕ} {S : Set ℝ} {U : wideCentres X → Set ℝ}
    {f : ℝ → ℂ} {p l d t : wideCentres X → ℝ → ℂ}
    (hU : ∀ i, MeasurableSet (U i)) (hdis : Pairwise (Disjoint on U)) (hUnion : (⋃ i, U i) = S)
    (hSub : ∀ i, U i ⊆ Set.Icc (0 : ℝ) 1)
    (hf : Continuous f) (hp : ∀ i, Continuous (p i)) (hl : ∀ i, Continuous (l i))
    (hd : ∀ i, Continuous (d i)) (ht : ∀ i, Continuous (t i))
    (he : ∀ i α, α ∈ U i → f α = p i α + l i α + d i α + t i α) :
    (∫ α in S, ‖f α‖ ^ 2) ≤
      4 * (chartSquare U p + chartSquare U l + chartSquare U d + chartSquare U t) := by
  have hi (g : ℝ → ℂ) (h : Continuous g) (i : wideCentres X) :
      IntegrableOn (fun α => ‖g α‖ ^ (2 : ℕ)) (U i) := (h.norm.pow _).integrableOn_Icc.mono_set (hSub i)
  have hj (i : wideCentres X) :
      (∫ α in U i, ‖f α‖ ^ (2 : ℕ)) ≤
        4 * ((∫ α in U i, ‖p i α‖ ^ (2 : ℕ)) + (∫ α in U i, ‖l i α‖ ^ (2 : ℕ)) +
          (∫ α in U i, ‖d i α‖ ^ (2 : ℕ)) + (∫ α in U i, ‖t i α‖ ^ (2 : ℕ))) := by
    have h₁ := hi _ (hp i) i
    have h₂ := hi _ (hl i) i
    have h₃ := hi _ (hd i) i
    have h₄ := hi _ (ht i) i
    let g (α : ℝ) := ‖p i α‖ ^ (2 : ℕ) + ‖l i α‖ ^ (2 : ℕ) + ‖d i α‖ ^ (2 : ℕ) + ‖t i α‖ ^ (2 : ℕ)
    have hg : IntegrableOn g (U i) := ((h₁.add h₂).add h₃).add h₄
    calc
      _ ≤ ∫ α in U i, 4 * g α := by
        refine setIntegral_mono_on (hi _ hf i) (hg.const_mul _) (hU i) ?_
        intro α hα
        rw [he i α hα]
        exact norm_add_four_sq_le _ _ _ _
      _ = _ := by
        rw [integral_const_mul]
        congr 1
        have h₁₂₃ : (∫ α in U i, ‖p i α‖ ^ (2 : ℕ) + ‖l i α‖ ^ (2 : ℕ) + ‖d i α‖ ^ (2 : ℕ)) =
            (∫ α in U i, ‖p i α‖ ^ (2 : ℕ)) + (∫ α in U i, ‖l i α‖ ^ (2 : ℕ)) +
              (∫ α in U i, ‖d i α‖ ^ (2 : ℕ)) :=
          (integral_add (h₁.add h₂) h₃).trans
            (congrArg (fun y => y + ∫ α in U i, ‖d i α‖ ^ (2 : ℕ)) (integral_add h₁ h₂))
        exact (integral_add ((h₁.add h₂).add h₃) h₄).trans
          (congrArg (fun y => y + ∫ α in U i, ‖t i α‖ ^ (2 : ℕ)) h₁₂₃)
  rw [← hUnion, integral_iUnion_fintype hU hdis (fun i => hi _ hf i)]
  refine (Finset.sum_le_sum fun i _ => hj i).trans_eq ?_
  unfold chartSquare
  rw [← Finset.mul_sum]
  simp only [Finset.sum_add_distrib]

private theorem x_div_rpow {X : ℕ} (hp : 0 < x X) (t : ℝ) : x X / x X ^ t = x X ^ (1 - t) := by
  calc
    _ = x X ^ (1 : ℝ) / x X ^ t := by rw [Real.rpow_one]
    _ = _ := (Real.rpow_sub hp 1 t).symm

private theorem height_cost_le {X : ℕ} {A : Finset ℕ} {a ρ r : ℝ}
    (hx : 1 ≤ x X) (hm : x X ^ a ≤ m A) (har : r ≤ a) (hρr : r ≤ ρ) :
    x X * (1 / x X ^ ρ + 1 / m A) ≤ 2 * x X ^ (1 - r) := by
  have hp := zero_lt_one.trans_le hx
  have hRa := Real.rpow_pos_of_pos hp a
  have hRρ := Real.rpow_pos_of_pos hp ρ
  calc
    _ ≤ x X * (1 / x X ^ ρ + 1 / x X ^ a) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (le_refl _) (one_div_le_one_div_of_le hRa hm)) hp.le
    _ = x X ^ (1 - ρ) + x X ^ (1 - a) := by
      rw [mul_add, mul_one_div, mul_one_div, x_div_rpow hp, x_div_rpow hp]
    _ ≤ x X ^ (1 - r) + x X ^ (1 - r) := by
      exact add_le_add (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
        (Real.rpow_le_rpow_of_exponent_le hx (by linarith))
    _ = _ := by ring

theorem spectralTypeI2Circle_of_top (hTop : QuarterTopEstimate) : spectralTypeI2Circle := by
  intro _hP H a σ ρ level K family ha hσ hρ hρa hlevel hK hfamily
  obtain ⟨r, Ct, hr, hr₀, har, hρr, hCt, Xt, _, ht⟩ := hTop a σ ρ level K family ha hσ hρ hρa
    hlevel hK hfamily
  let ε := r / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨Cl, hCl, Xl, _, hLarge⟩ := ds5_large_side a ρ level r K ε family ha hρ hlevel hr hr₀ hK hε hfamily
  obtain ⟨Cp, hCp, Xp, _, hp⟩ := tapered_principal_energy H hK hε hlevel hfamily
  obtain ⟨Cd, hCd, Xd, _, hd⟩ := tapered_discard_energy (r := r) H hK hε hfamily
  obtain ⟨Ce, hCe, Xe, _, he⟩ := smoothing_error_parseval hr hr₀ hK hε hfamily
  obtain ⟨Xk, _, hk⟩ := ps_log_budget_of K (1 / 8) 0 (by norm_num)
  let N := max 4 (max Xt (max Xl (max Xp (max Xd (max Xe Xk)))))
  let C := 3 * Cl + 2 * (Ce + 4 * (3 * Cp + 2 * Cd + Ct))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨ε, C, hε, hC, N, by dsimp [N]; omega, ?_⟩
  intro X hX A b arc hA hm hb hbox hshort harc hS
  have hX₀ : 4 ≤ X := by dsimp [N] at hX; omega
  have hx : 1 ≤ x X := Nat.one_le_cast.mpr (by omega)
  have hx₀ := zero_lt_one.trans_le hx
  have hm₀ : 0 < m A := (Real.rpow_pos_of_pos hx₀ _).trans_le hm
  have hra : r ≤ a := by linarith
  let S := DS5Plan.spectrum X A level (x X ^ ρ) arc
  let V := x X ^ (1 - r)
  let W := x X ^ (1 - ε)
  have hV : 0 ≤ V := Real.rpow_nonneg hx₀.le _
  have hW : 0 ≤ W := Real.rpow_nonneg hx₀.le _
  have hpow : x X ^ ε * V = W := by
    dsimp [V, W, ε]
    rw [← Real.rpow_add hx₀]
    congr 1
    ring
  by_cases hlong : x X ^ ((1 - a) / 2 + r) < max b.left b.right
  · calc
      _ ≤ Cl * x X ^ ε * largeSideBudget X A a ρ r :=
        hLarge X (by dsimp [N] at hX; omega) A b arc hA hm hb hbox hlong harc hS
      _ ≤ Cl * x X ^ ε * (3 * V) :=
        mul_le_mul_of_nonneg_left (largeSideBudget_le hx hm hr.le hra hρr) (by positivity)
      _ = 3 * Cl * W := by rw [← hpow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hW
  have hKsize : K ≤ x X ^ (1 / 8 : ℝ) := by
    simpa [abs_of_nonneg (zero_le_one.trans hK)] using hk X (by dsimp [N] at hX; omega)
  have hSide := (retainedSides_of_quarter_cutoff hx hK hbox hr₀ har hσ.le hKsize
    hshort (le_of_not_gt hlong)).1
  obtain ⟨E, hE, hlo, hhi⟩ := fixedBox_endpoints hbox
  obtain ⟨U, hU, hdis, hUnion, hc⟩ := spectrum_disjoint_wideCells hX₀ harc hS
  have hSubS (i : wideCentres X) : U i ⊆ S := by
    change U i ⊆ DS5Plan.spectrum X A level (x X ^ ρ) arc
    rw [← hUnion]
    exact Set.subset_iUnion U i
  have hSub (i : wideCentres X) : U i ⊆ Set.Icc (0 : ℝ) 1 :=
    fun _ h => Set.Ico_subset_Icc_self (hSubS i h).1
  let δ := x X ^ (-10 * r)
  let R := x X ^ ρ
  have hδ : 0 < δ := Real.rpow_pos_of_pos hx₀ _
  have hR : 0 < R := Real.rpow_pos_of_pos hx₀ _
  let P (i : wideCentres X) (α : ℝ) := taperedPrincipalMean X b E δ i.val.1 (α - centre i.val)
  let L (i : wideCentres X) (α : ℝ) := taperedLower X b E δ r i.val.1 i.val.2.1 (α - centre i.val)
  let D (i : wideCentres X) (α : ℝ) := taperedDiscarded X b E δ r i.val.1 i.val.2.1 (α - centre i.val)
  let T (i : wideCentres X) (α : ℝ) := taperedTop X b E δ r i.val.1 i.val.2.1 (α - centre i.val)
  let taper := taperedBox X b E δ
  let G := x X * (1 / R + 1 / m A) + Real.sqrt (x X) * b.short
  have hcenter : Real.sqrt (x X) * b.short ≤ V := calc
    _ ≤ Real.sqrt (x X) * x X ^ (1 / 4 - σ) := mul_le_mul_of_nonneg_left hshort (Real.sqrt_nonneg _)
    _ = x X ^ (1 / 2 + (1 / 4 - σ)) := by rw [Real.sqrt_eq_rpow, Real.rpow_add hx₀]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  have hG : G ≤ 3 * V := by
    have h := height_cost_le hx hm hra hρr
    dsimp [G, R, V] at hcenter ⊢
    linarith only [h, hcenter]
  have hP' : chartSquare U P ≤ (3 * Cp) * W := calc
    _ ≤ Cp * x X ^ ε * G := hp X (by dsimp [N] at hX; omega) A b E δ R U hm₀ hR hδ.le
      hA hb hbox hU hc hSub (fun i _ h => (hSubS i h).2.1)
    _ ≤ Cp * x X ^ ε * (3 * V) := mul_le_mul_of_nonneg_left hG (by positivity)
    _ = _ := by rw [← hpow]; ring
  obtain ⟨hl, hd'⟩ := hd X (by dsimp [N] at hX; omega) b E δ R U hb hbox hδ.le hc
  have hL' : chartSquare U L ≤ Cd * W := by rw [← hpow, ← mul_assoc]; exact hl
  have hD' : chartSquare U D ≤ Cd * W := by rw [← hpow, ← mul_assoc]; exact hd'
  have hT' : chartSquare U T ≤ Ct * W :=
    (ht X (by dsimp [N] at hX; omega) A b E arc U hA hm hb hbox hSide hshort hE hlo hhi hU hdis hUnion hc).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by dsimp [ε]; linarith)) hCt.le)
  have hTapCont : Continuous taper := continuous_cutWeightedBox X b _ _
  have hTap : (∫ α in S, ‖taper α‖ ^ 2) ≤ 4 * (3 * Cp + 2 * Cd + Ct) * W := by
    have h := integrate_chart_split (p := P) (l := L) (d := D) (t := T) hU hdis hUnion hSub hTapCont
      (fun i => (continuous_taperedPrincipalMean X b E δ i.val.1).comp (continuous_id.sub continuous_const))
      (fun i => (continuous_taperedLower X b E δ r i.val.1 i.val.2.1).comp (continuous_id.sub continuous_const))
      (fun i => (continuous_taperedDiscarded X b E δ r i.val.1 i.val.2.1).comp (continuous_id.sub continuous_const))
      (fun i => (continuous_taperedTop X b E δ r i.val.1 i.val.2.1).comp (continuous_id.sub continuous_const))
      (fun i α _ => tapered_box_on_chart hx₀ hδ (zero_lt_one.trans_le hbox.2.1)
        (zero_lt_one.trans_le hbox.2.2.1) hE hhi i α)
    exact h.trans (by linarith only [hP', hL', hD', hT'])
  let F := boxSum X b
  let err (α : ℝ) := F α - taper α
  have hJ : S ⊆ Set.Ico (0 : ℝ) 1 := fun _ h => h.1
  have hJ' : S ⊆ Set.Icc (0 : ℝ) 1 := hJ.trans Set.Ico_subset_Icc_self
  have hF : Continuous F := continuous_boxSum X b
  have hFi : IntegrableOn (fun α => ‖F α‖ ^ (2 : ℕ)) S := (hF.norm.pow 2).integrableOn_Icc.mono_set hJ'
  have hTi : IntegrableOn (fun α => ‖taper α‖ ^ (2 : ℕ)) S :=
    (hTapCont.norm.pow 2).integrableOn_Icc.mono_set hJ'
  have hEi : IntegrableOn (fun α => ‖err α‖ ^ (2 : ℕ)) (Set.Ico (0 : ℝ) 1) :=
    ((hF.sub hTapCont).norm.pow 2).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hErr : (∫ α in S, ‖err α‖ ^ 2) ≤ Ce * W := calc
    _ ≤ ∫ α in Set.Ico (0 : ℝ) 1, ‖err α‖ ^ 2 :=
      setIntegral_mono_set hEi (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ fun α => fun hα => hJ hα)
    _ ≤ Ce * x X ^ ε * x X ^ (1 - 10 * r) := he X (by dsimp [N] at hX; omega) b E hb hbox hSide hE
    _ ≤ Ce * x X ^ ε * V := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx (by linarith)) (by positivity)
    _ = _ := by rw [mul_assoc, hpow]
  calc
    _ ≤ ∫ α in S, 2 * (‖err α‖ ^ 2 + ‖taper α‖ ^ 2) := by
      refine setIntegral_mono_on hFi (((hEi.mono_set hJ).add hTi).const_mul _) hS fun α _ => ?_
      simpa only [err, sub_add_cancel] using norm_add_sq_le (err α) (taper α)
    _ = 2 * ((∫ α in S, ‖err α‖ ^ 2) + ∫ α in S, ‖taper α‖ ^ 2) := by
      rw [integral_const_mul, integral_add (hEi.mono_set hJ) hTi]
    _ ≤ 2 * (Ce + 4 * (3 * Cp + 2 * Cd + Ct)) * W := by linarith only [hErr, hTap]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hW

end

end Goldbach.DS7

namespace Goldbach

theorem ds7_typeI2_circle : DS7.spectralTypeI2Circle := by
  intro hP
  exact DS7.spectralTypeI2Circle_of_top (DS7.quarterTopEstimate hP) hP

end Goldbach
