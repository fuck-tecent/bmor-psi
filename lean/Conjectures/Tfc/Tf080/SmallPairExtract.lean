import Conjectures.Tfc.Tf086SmoothTests.Upstream.Compactness

/- SPDX-License-Identifier: Apache-2.0
Uses Tf086LocalProof.TF086compact.extract_nonzero from Tf086SmoothTests.Upstream.Compactness
(kamyururi, Goldbach Proofs PR 10170, adapted by mili-ux).
For a nonpositive quadratic form, add its deficit to the potential before extraction. -/
open MeasureTheory Filter Topology Set Tf086LocalProof
open TF086compact
namespace TF085

theorem pairExtract {H V : ℕ → ℝ → ℝ} {v : ℝ → ℝ} {C R : ℝ} {I : Set ℝ}
    (hI : MeasurableSet I) (hR : ∀ x ∈ I, |x| ≤ R)
    (hH : ∀ n, MemLp (H n) 2 volume) (hN : ∀ n, (∫ t, (H n t)^2) = 1)
    (hJ : ∀ n, Integrable (E (H n)) ν)
    (hV : ∀ n, Integrable (fun t => V n t * (H n t)^2) volume)
    (hT : ∀ n, (∫ z, E (H n) z ∂ν) + (∫ t, V n t * (H n t)^2) ≤ 0)
    (hl : ∀ n, ∀ᵐ t ∂volume, 1 - C ≤ V n t ∧ (t ∉ I → 1 ≤ V n t))
    (hVt : ∀ᵐ t ∂volume, Tendsto (fun n => V n t) atTop (𝓝 (v t))) :
    ∃ (φ : ℕ → ℕ) (h : ℝ → ℝ), StrictMono φ ∧ MemLp h 2 volume ∧
      (∀ᵐ x ∂volume, Tendsto (fun n => H (φ n) x) atTop (𝓝 (h x))) ∧
      ¬ h =ᵐ[volume] (fun _ => 0) ∧
      Integrable (E h) ν ∧ Integrable (fun t => v t * (h t)^2) volume ∧
      (∫ z, E h z ∂ν) + (∫ t, v t * (h t)^2) ≤ 0 := by
  let D := fun n => -((∫ z, E (H n) z ∂ν) + (∫ t, V n t * (H n t)^2))
  have hd (n : ℕ) : D n ∈ Icc 0 (C-1) := by
    refine ⟨neg_nonneg.mpr (hT n),?_⟩
    have hb : (∫ t, (1-C) * (H n t)^2) ≤ (∫ t, V n t * (H n t)^2) := by
      apply integral_mono_ae ((hH n).integrable_sq.const_mul _) (hV n)
      filter_upwards [hl n] with t ht using mul_le_mul_of_nonneg_right ht.1 (sq_nonneg _)
    rw [integral_const_mul, hN] at hb
    have hk : 0 ≤ ∫ z, E (H n) z ∂ν := by
      apply integral_nonneg
      intro z
      rw [E, mul_assoc]
      exact mul_nonneg (K_nonneg _) (mul_self_nonneg _)
    unfold D
    linarith
  obtain ⟨d,hd',ψ,hψ,ht⟩ := isCompact_Icc.tendsto_subseq hd
  let W := fun n x => V (ψ n) x + D (ψ n)
  have hi (n) : Integrable (fun t => W n t * (H (ψ n) t)^2) volume := by
    simp only [W,add_mul]
    exact (hV _).add ((hH _).integrable_sq.const_mul _)
  have he (n) : (∫ z, E (H (ψ n)) z ∂ν) + (∫ t, W n t * (H (ψ n) t)^2) = 0 := by
    simp only [W,add_mul]
    rw [integral_add (hV _) ((hH _).integrable_sq.const_mul _), integral_const_mul, hN]
    unfold D
    ring
  have hb (n) : ∀ᵐ t ∂volume, 1 - C ≤ W n t ∧ (t ∉ I → 1 ≤ W n t) := by
    filter_upwards [hl (ψ n)] with t ht
    exact ⟨le_add_of_le_of_nonneg ht.1 (hd _).1,
      fun h => le_add_of_le_of_nonneg (ht.2 h) (hd _).1⟩
  have hv : ∀ᵐ x ∂volume, Tendsto (fun n => W n x) atTop (𝓝 (v x+d)) := by
    filter_upwards [hVt] with t ht'
    exact (ht'.comp hψ.tendsto_atTop).add ht
  obtain ⟨φ,h,hφ,hh,hconv,hn,h1,hj,hw,hb'⟩ := extract_nonzero (H:=H ∘ ψ) hI hR
    (fun _ => hH _) (fun _ => hN _) (fun _ => hJ _) hi he hb hv
  have hvi : Integrable (fun t => v t * (h t)^2) volume := by
    refine (hw.sub (hh.integrable_sq.const_mul d)).congr (.of_forall fun x => ?_)
    simp only [Pi.sub_apply,add_mul,add_sub_cancel_right]
  refine ⟨ψ ∘ φ,h,hψ.comp hφ,hh,hconv,hn,hj,hvi,?_⟩
  exact (add_le_add_right (integral_mono hvi hw (fun t =>
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd'.1) (sq_nonneg _))) _).trans
    (hb'.trans (sub_nonpos.mpr h1))
end TF085
