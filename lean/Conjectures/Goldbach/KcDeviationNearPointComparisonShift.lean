import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Linear.FhatGridWeak
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.PrefixCorrelation
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.WeakTriple
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.PowerRestriction
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.Linear.ScaleParameters

noncomputable section
open Finset KcNpc
open scoped Classical

namespace KcNpcShift

theorem fhat_uniform_cap :
    ∃ B h0 : ℝ, 0 < B ∧ 1 ≤ h0 ∧ ∀ (h z : ℝ) (b : ℕ) (α : ℝ),
      h0 ≤ h → 2 ≤ z → (Vz z : ℝ) ≤ Real.log h → b ≤ Nat.floor h →
        ‖fhat z 1 b α‖ ≤ B * h * z ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨C, H, hC, hH, hbound⟩ := fhat_uniform_square_bound
  refine ⟨Real.sqrt C, max H 1, Real.sqrt_pos.mpr hC, le_max_right _ _, ?_⟩
  intro h z b α hh hz hVz hb
  have hh1 : 1 ≤ h := (le_max_right H 1).trans hh
  have hz0 : 0 < z := by linarith
  have hnorm := hbound h z 1 b α ((le_max_left _ _).trans hh) hz hVz le_rfl hb
  have hsquare : (Real.sqrt C * h / Real.sqrt z) ^ 2 = C * h ^ 2 / z := by
    rw [div_pow, mul_pow, Real.sq_sqrt hC.le, Real.sq_sqrt hz0.le]
  have hnon : 0 ≤ Real.sqrt C * h / Real.sqrt z := by positivity
  have hcap : ‖fhat z 1 b α‖ ≤ Real.sqrt C * h / Real.sqrt z :=
    (sq_le_sq₀ (norm_nonneg _) hnon).mp (hnorm.trans_eq hsquare.symm)
  have hpow : z ^ (-(1 / 2 : ℝ)) = (Real.sqrt z)⁻¹ := by
    rw [Real.rpow_neg hz0.le, Real.sqrt_eq_rpow]
  rw [hpow]
  simpa only [div_eq_mul_inv] using hcap


theorem correlation_triple_bound {ι : Type*} (w B F G K : ℝ)
    (hw : 0 < w) (hw1 : w ≤ 1) (hB : 0 ≤ B) (hF : 0 ≤ F) (hG : 0 ≤ G) (hK : 0 ≤ K) :
    ∃ C : ℝ, 0 < C ∧ ∀ (J : ℕ) (u g : ℕ → ℝ) (S : Finset ι) (shift : ι → ℕ)
      (h z L : ℝ), 1 ≤ J → 0 < h → h ≤ (J : ℝ) → 1 ≤ z → 0 ≤ L →
      (∀ i ∈ S, shift i < J) →
      (∀ j ∈ range J, ‖dft J u j‖ ≤ B * h * z ^ (-(1/2 : ℝ))) →
      GridWeak (range J) (fun j => ‖dft J u j‖)
        (F * h * z ^ (w/128)) (1/2 - 2*(w/128)) →
      GridWeak (range J) (fun j => ‖dft J g j‖)
        (G * h) (1/2 - 2*(w/128)) →
      (∀ c : ι → ℝ, (∀ i ∈ S, ‖(c i : ℂ)‖ ≤ 1) →
        GridWeak (range J)
          (fun j => ‖∑ i ∈ S, (c i : ℂ) * eK ((shift i : ℝ) * (j : ℝ) / (J : ℝ))‖)
          (K * L) w) →
      (∑ i ∈ S, |cyclicCorrelation J u g (shift i)|) ≤
        C * h * L * z ^ (-(w/4)) := by
  obtain ⟨C, hC, hgain⟩ := grid_triple_gain (ι := ℕ) w B F G K hw hw1 hB hF hG hK
  refine ⟨C, hC, ?_⟩
  intro J u g S shift h z L hJ hh hhJ hz hL hshift hcap hf hg hk
  let c : ι → ℝ := fun i => realSignWeight (cyclicCorrelation J u g (shift i))
  let k := fun j : ℕ => ‖∑ i ∈ S, (c i : ℂ) * eK ((shift i : ℝ) * (j : ℝ) / (J : ℝ))‖
  have hkc := hk c (fun i hi => norm_realSignWeight _)
  have hsum := hgain (range J) (fun j => ‖dft J u j‖) (fun j => ‖dft J g j‖) k h z L hh hz hL
    (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _)
    hcap hf hg hkc
  have hJp : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hquad : h ^ 2 / (J : ℝ) ≤ h := by
    apply (div_le_iff₀ hJp).mpr
    nlinarith
  calc
    _ ≤ (1 / (J : ℝ)) * ∑ j ∈ range J, ‖dft J u j‖ * ‖dft J g j‖ * k j :=
      correlation_l1_le_fourier J hJ u g S shift hshift
    _ ≤ (1 / (J : ℝ)) * (C * h ^ 2 * L * z ^ (-(w/4))) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = C * (h ^ 2 / (J : ℝ)) * L * z ^ (-(w/4)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hquad hC.le) hL) (by positivity)


theorem endpoint_minus_nat (M d r : ℕ) : Endpoints.minus M d r = M - 2 * r ^ d := by
  have hc : (2 : ℤ) * (r : ℤ) ^ d = ((2 * r ^ d : ℕ) : ℤ) := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  unfold Endpoints.minus
  rw [hc]
  omega

theorem endpoint_plus_nat (M d r : ℕ) : Endpoints.plus M d r = M + 2 * r ^ d := by
  have hc : (2 : ℤ) * (r : ℤ) ^ d = ((2 * r ^ d : ℕ) : ℤ) := by
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  unfold Endpoints.plus
  rw [hc]
  omega

theorem power_shift_le_floor {d : ℕ} {h : ℝ} (hd : 2 ≤ d) (hh : 0 < h)
    {r : ℕ} (hr : r ∈ Endpoints.primes (Endpoints.scale d h)) :
    2 * r ^ d ≤ Nat.floor h := by
  have hs := Endpoints.shift_size hd hh hr
  have hs' : ((2 * r ^ d : ℕ) : ℝ) ≤ h := by
    push_cast
    linarith
  have hlt := lt_of_le_of_lt hs' (Nat.lt_floor_add_one h)
  have hnat : 2 * r ^ d < Nat.floor h + 1 := by exact_mod_cast hlt
  omega

theorem analytic_initial_estimate (d : ℕ) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε)
    (_hε2 : ε ≤ 1/2) : Endpoints.PrefixEstimate d ε := by
  let D := inverseExponent d
  have hD : 1 ≤ D := inverseExponent_pos d
  let w := Gram.weight d D
  have hw0 : 0 < w := (Gram.weight_spec d D hD).1
  have hw1 : w ≤ 1 := (Gram.weight_spec d D hD).2.1
  let δ := w / 128
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hδsmall : δ ≤ 1/4 := by dsimp only [δ]; linarith
  obtain ⟨B, hB0, hB, hhB, hcap⟩ := fhat_uniform_cap
  obtain ⟨F, hF0, hF, hhF, hf⟩ := fhat_gridWeak_on_mesh δ hδ hδsmall
  obtain ⟨G, hG0, hG, hhG, hg⟩ := shifted_G_gridWeak ε δ hε hδ
  obtain ⟨K, y0, hK, hy0, hk⟩ := Gram.power_restriction d D hd le_rfl
    (meshScaleLoss d) (by unfold meshScaleLoss; positivity)
  obtain ⟨hs0, hhs0, hscale⟩ := endpoint_scale_large_mesh d hd y0
  obtain ⟨C, hC, hcorr⟩ := correlation_triple_bound (ι := ℕ) w B F G K hw0 hw1 hB.le
    (zero_le_one.trans hF) hG.le hK.le
  let H := max (max hB0 hF0) (max hG0 hs0)
  have hBH : hB0 ≤ H := (le_max_left _ _).trans (le_max_left _ _)
  have hFH : hF0 ≤ H := (le_max_right _ _).trans (le_max_left _ _)
  have hGH : hG0 ≤ H := (le_max_left _ _).trans (le_max_right _ _)
  have hSH : hs0 ≤ H := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.mp
    ((tendsto_rpow_atTop hε).eventually_ge_atTop H)
  refine ⟨w/4, 2*C, M0, by positivity, by linarith, by positivity, ?_⟩
  intro M h z hM _hEven hMh hhM hz hVz b hb
  have hHh : H ≤ h := (hM0 (M : ℝ) hM).trans hMh
  have hsh : hs0 ≤ h := hSH.trans hHh
  have hh2 : 2 ≤ h := hhs0.trans hsh
  have hhp : 0 < h := by linarith
  let L := Nat.floor h
  let J := 16 * (L + 1)
  let Y := Endpoints.scale d h
  let S := Endpoints.primes Y
  let shift : ℕ → ℕ := fun r => 2 * r ^ d
  let u := initialSignal z b
  have hgeom := hscale h hsh
  change y0 ≤ Y ∧ 1 < Y ∧ 1 ≤ J ∧ h ≤ (J : ℝ) ∧ (J : ℝ) ≤ 32*h ∧
    (J : ℝ) ≤ meshScaleLoss d * Y ^ d at hgeom
  obtain ⟨hY0, hY1, hJ, hhJ, _hJupper, hJY⟩ := hgeom
  have hLJ : 2 * L < J := by dsimp only [J]; omega
  have hbJ : b < J := by change b ≤ L at hb; omega
  have hshift : ∀ r ∈ S, shift r ≤ L := by
    intro r hr
    exact power_shift_le_floor hd hhp hr
  have hshiftJ : ∀ r ∈ S, shift r < J := by
    intro r hr
    have := hshift r hr
    omega
  have hfeq (j : ℕ) : ‖dft J u j‖ = ‖fhat z 1 b (-(j : ℝ)/(J : ℝ))‖ := by
    rw [initialSignal_dft z b J hbJ j, neg_div, norm_fhat_neg]
  have hfU : GridWeak (range J) (fun j => ‖dft J u j‖)
      (F*h*z^(w/128)) (1/2-2*(w/128)) := by
    have hfn := hf h z b ((hFH.trans hHh)) hz hb
    intro E hE hne
    obtain ⟨j, hj, hj'⟩ := hfn E hE hne
    refine ⟨j, hj, ?_⟩
    dsimp only
    rw [hfeq]
    exact hj'
  have hcapU : ∀ j ∈ range J, ‖dft J u j‖ ≤ B*h*z^(-(1/2 : ℝ)) := by
    intro j hj
    rw [initialSignal_dft z b J hbJ j]
    exact hcap h z b _ (hBH.trans hHh) hz hVz hb
  have hGpair := hg M h (hGH.trans hHh) hMh hhM
  have hKall : ∀ c : ℕ → ℝ, (∀ r ∈ S, ‖(c r : ℂ)‖ ≤ 1) →
      GridWeak (range J)
        (fun j => ‖∑ r ∈ S, (c r : ℂ)*eK ((shift r : ℝ)*(j : ℝ)/(J : ℝ))‖)
        (K*(Y/Real.log Y)) w := by
    intro c hc
    exact hk Y hY0 J hJ hJY c hc
  have hmass : 0 ≤ Y/Real.log Y := div_nonneg (by linarith) (Real.log_pos hY1).le
  have hm0 := hcorr J u (shiftGMinus M L) S shift h z (Y/Real.log Y)
    hJ hhp hhJ (by linarith) hmass hshiftJ hcapU hfU hGpair.1 hKall
  have hp0 := hcorr J u (shiftGPlus M L) S shift h z (Y/Real.log Y)
    hJ hhp hhJ (by linarith) hmass hshiftJ hcapU hfU hGpair.2 hKall
  have hminus : (∑ r ∈ S, |devM z 1 b (Endpoints.minus M d r)|) ≤
      C*h*(Y/Real.log Y)*z^(-(w/4)) := by
    calc
      _ = ∑ r ∈ S, |cyclicCorrelation J u (shiftGMinus M L) (shift r)| := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [endpoint_minus_nat, devM_initial_correlation z M L J b (shift r) hb (hshift r hr) hLJ]
      _ ≤ _ := hm0
  have hplus : (∑ r ∈ S, |devP z 1 b (Endpoints.plus M d r)|) ≤
      C*h*(Y/Real.log Y)*z^(-(w/4)) := by
    calc
      _ = ∑ r ∈ S, |cyclicCorrelation J u (shiftGPlus M L) (shift r)| := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [endpoint_plus_nat, devP_initial_correlation z M L J b (shift r) hb (hshift r hr) hLJ]
      _ ≤ _ := hp0
  change (∑ r ∈ S, Endpoints.Prefix z (Endpoints.minus M d r) (Endpoints.plus M d r) b) ≤ _
  simp only [Endpoints.Prefix, Finset.sum_add_distrib]
  calc
    _ ≤ C*h*(Y/Real.log Y)*z^(-(w/4)) + C*h*(Y/Real.log Y)*z^(-(w/4)) :=
      by exact add_le_add hminus hplus
    _ = _ := by ring

end KcNpcShift


theorem Conjectures.Goldbach.KcDeviationNearPointComparisonShift :
(by
  classical
  exact
    let w := fun p : ℕ => if Nat.Prime p then Real.log (p : ℝ) else 0; ∀ d : ℕ, 2 ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1/2 → ∃ (c C : ℝ), 0 < c ∧ 1 ≤ C ∧ ∀ (M : ℕ) (h z : ℝ), C ≤ (M : ℝ) → Even M → (M : ℝ) ^ ε ≤ h → h ≤ (M : ℝ) / 10 → 2 ≤ z → let V := (∏ p ∈ (Finset.range (Nat.floor z + 1)).filter (fun p : ℕ => Nat.Prime p), p); (V : ℝ) ≤ Real.log h → let Y := ((2 : ℝ) ^ (-(d : ℝ) - 3) * h) ^ (1 / (d : ℝ)); let prs := (Finset.Icc 1 (Nat.floor (2 * Y))).filter (fun r : ℕ => Y < (r : ℝ) ∧ (r : ℝ) ≤ 2 * Y ∧ Nat.Prime r); ((prs.filter (fun r : ℕ => ∃ (lo hi : ℝ) (lc rc : Bool), 0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ h ∧ (let TS := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => ((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)))); let TS' := ((Finset.Icc 1 (Nat.floor h)).filter (fun t : ℕ => (((if lc = true then lo ≤ (t : ℝ) else lo < (t : ℝ)) ∧ (if rc = true then (t : ℝ) ≤ hi else (t : ℝ) < hi)) ∧ Nat.Coprime t V))); (let n : ℤ := (M : ℤ) - 2 * (r : ℤ) ^ d; |(∑ t ∈ TS, w t * w (n.toNat - t)) - (((V : ℝ) / (Nat.totient V : ℝ)) * (∑ t ∈ TS', w (n.toNat - t)))| > C * h * z ^ (-c)) ∨ (let n : ℤ := (M : ℤ) + 2 * (r : ℤ) ^ d; |(∑ t ∈ TS, w t * w (n.toNat + t)) - (((V : ℝ) / (Nat.totient V : ℝ)) * (∑ t ∈ TS', w (n.toNat + t)))| > C * h * z ^ (-c))))).card : ℝ) ≤ C * (Y / Real.log Y) * z ^ (-c)
) := by
  exact KcNpcShift.Endpoints.all_intervals
    (fun d hd ε hε hε2 => KcNpcShift.analytic_initial_estimate d hd ε hε hε2)
