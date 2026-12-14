import Conjectures.Tfc.Tf081.CompactExtract
/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.Tfc.Tf086SmoothTests.Upstream.Compactness by
kamyururi (KamyuRuri), PR 10170, adapted there by mili-ux for TF086.
Here each member of the sequence has its own kernel.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/41019da18050744907afa9f3b9208c1a9034934e/LICENSE
-/
open MeasureTheory Filter Topology Set Metric Function Real
open scoped ENNReal
open Tf086LocalProof.TF086compact
noncomputable section
namespace TF081
theorem extract_unit {H V : ℕ → ℝ → ℝ} {v : ℝ → ℝ}
    {a : ℕ → ℝ} (ha : ∀ n, 0<a n ∧ a n<1) (hat : Tendsto a atTop (𝓝 0))
    (hH : ∀ n, MemLp (H n) 2 volume) (hN : ∀ n, (∫ t, (H n t)^2) = 1)
    (hJ : ∀ n, Integrable (Ek (a n) (H n)) ν)
    (hV : ∀ n, Integrable (fun t => V n t * (H n t)^2) volume)
    (hT : ∀ n, (∫ z, Ek (a n) (H n) z ∂ν) + (∫ t, V n t * (H n t)^2) ≤ 0)
    (hl : ∀ B : ℝ, ∃ C R : ℝ, ∀ n s, B-C ≤ V n s ∧ (s ∉ Icc (-R) R → B ≤ V n s))
    (hVt : ∀ᵐ t ∂volume, Tendsto (fun n => V n t) atTop (𝓝 (v t))) :
    ∃ (φ : ℕ → ℕ) (h : ℝ → ℝ), StrictMono φ ∧ MemLp h 2 volume ∧
      (∀ᵐ x ∂volume, Tendsto (fun n => H (φ n) x) atTop (𝓝 (h x))) ∧
      ¬ h =ᵐ[volume] (fun _ => 0) ∧ (∫ t, (h t)^2) = 1 ∧
      Integrable (E h) ν ∧ Integrable (fun t => v t * (h t)^2) volume ∧
      (∫ z, E h z ∂ν) + (∫ t, v t * (h t)^2) ≤ 0 := by
  obtain ⟨C,R,hR'⟩ := hl 1
  let I := Icc (-R) R
  have hI : MeasurableSet I := measurableSet_Icc
  have hR : ∀ x ∈ I, |x| ≤ R := fun _ hx => abs_le.mpr hx
  have hlow (n : ℕ) : ∀ᵐ t ∂volume, 1 - C ≤ V n t ∧ (t ∉ I → 1 ≤ V n t) :=
    .of_forall (hR' n)
  have hM (n : ℕ) : (∫ z, Ek (a n) (H n) z ∂ν) ≤ C - 1 := by
    have hb : (∫ t, (1-C) * (H n t)^2) ≤ (∫ t, V n t * (H n t)^2) := by
      apply integral_mono_ae ((hH n).integrable_sq.const_mul _) (hV n)
      filter_upwards [hlow n] with t ht using mul_le_mul_of_nonneg_right ht.1 (sq_nonneg _)
    rw [integral_const_mul, hN] at hb
    linarith [hT n]
  obtain ⟨φ, h, hφ, hh, hb, ht, hloc⟩ :=
    localCompact ha hat hH (fun n => (hN n).le) hJ hM
  obtain ⟨_, _, hn, hi, hj, he⟩ := escape_bound (H := H ∘ φ) (V := V ∘ φ)
    (v := v) (a := a ∘ φ) (fun n => ha _) (hat.comp hφ.tendsto_atTop) (abs_nonneg C) hI
    (fun n => hH _) (fun n => hN _) (fun n => hJ _) (fun n => hV _) (fun n => hT _)
    (fun n => (hlow (φ n)).mono fun x hx =>
      ⟨(sub_le_sub_left (le_abs_self C) 1).trans hx.1, hx.2⟩) ht
    (hVt.mono fun x hx => hx.comp hφ.tendsto_atTop) (hloc I hI R hR).2
  have heq : (∫ t, (h t)^2) = 1 := by
    by_contra hne
    let m := ∫ t, h t^2
    have hm : 0 < 1-m := sub_pos.mpr (lt_of_le_of_ne hb hne)
    let B := (|C|+1)/(1-m)
    have hB : 0 < B := div_pos (by positivity) hm
    obtain ⟨_,r,hr⟩ := hl B
    let S := Icc (-r) r
    have hS : MeasurableSet S := measurableSet_Icc
    have hmass (n : ℕ) : B ≤ (B+|C|)*(∫ t in S, (H n t)^2) := by
      have hF := (hH n).integrable_sq
      have hL : (∫ t, B*(H n t)^2 - (B+|C|)*S.indicator (fun x => (H n x)^2) t) ≤
          ∫ t, V n t * (H n t)^2 := by
        refine integral_mono ((hF.const_mul _).sub ((hF.indicator hS).const_mul _)) (hV n) ?_
        intro t
        dsimp only
        by_cases hs : t ∈ S
        · rw [indicator_of_mem hs,← sub_mul]
          exact mul_le_mul_of_nonneg_right
            ((show B-(B+|C|) ≤ 1-C by linarith [le_abs_self C]).trans (hR' n t).1) (sq_nonneg _)
        · rw [indicator_of_notMem hs,mul_zero,sub_zero]
          exact mul_le_mul_of_nonneg_right ((hr n t).2 hs) (sq_nonneg _)
      rw [integral_sub (hF.const_mul _) ((hF.indicator hS).const_mul _),
        integral_const_mul, integral_const_mul,integral_indicator hS,hN n] at hL
      have hp := integral_nonneg (μ:=ν) (Ek_nonneg (ha n) (H n))
      linarith only [hL,hT n,hp]
    have hm1 : B ≤ (B+|C|)*(∫ t in S, (h t)^2) :=
      ge_of_tendsto ((hloc S hS r (fun _ hx => abs_le.mpr hx)).2.const_mul _)
        (.of_forall fun n => hmass (φ n))
    have hm2 : B ≤ (B+|C|)*m := hm1.trans (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral hh.integrable_sq (.of_forall fun _ => sq_nonneg _)) (by positivity))
    have hb' : m ≤ 1 := hb
    have hBm : B*(1-m) = |C|+1 := div_mul_cancel₀ _ hm.ne'
    linarith only [hm2,hBm,mul_le_mul_of_nonneg_left hb' (abs_nonneg C)]
  rw [heq,sub_self] at he
  exact ⟨φ,h,hφ,hh,ht,hn,heq,hi,hj,he⟩
end TF081
end
