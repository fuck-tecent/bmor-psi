import Conjectures.Tfc.Tf086SmoothTests.Upstream.Compactness

/- Adapted from perturb_sq and pass_tangent of Tf086SmoothTests/Upstream/Compactness,
   kamyururi and mili-ux, Goldbach Proofs, Apache-2.0.
   A second square pays for a nonzero secant error by the parallelogram identity. -/
namespace TF085
open MeasureTheory Filter Topology
private theorem perturb_sq {w v : ℝ → ℝ} (hw : MemLp w 2 volume)
    (hv : MemLp v 2 volume) (ε : ℝ) :
    (∫ t, (w t + ε * v t)^2) = (∫ t, (w t)^2) +
        (2 * ε) * (∫ t, v t * w t) + ε^2 * (∫ t, (v t)^2) := by
  have hi := hw.integrable_sq
  have hj : Integrable (fun t => (2 * ε) * (v t * w t)) volume :=
    (hv.integrable_mul hw).const_mul _
  have hk := hv.integrable_sq.const_mul (ε^2)
  have eq (t : ℝ) : (w t + ε * v t)^2 =
      (w t)^2 + (2 * ε) * (v t * w t) + ε^2 * (v t)^2 := by ring
  simp only [eq]
  have hij : Integrable (fun t => w t ^ 2 + (2 * ε) * (v t * w t)) volume := hi.add hj
  rw [integral_add hij hk, integral_add hi hj, integral_const_mul, integral_const_mul]


private lemma fatou_bound {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {M : ℝ}
    (hF : ∀ n, Integrable (F n) volume) (hf : Integrable f volume)
    (hp : ∀ n t, 0 ≤ F n t) (hp' : ∀ t, 0 ≤ f t)
    (ht : ∀ᵐ t ∂volume, Tendsto (fun n => F n t) atTop (𝓝 (f t)))
    (hm : ∀ n, (∫ t, F n t) ≤ M) : (∫ t, f t) ≤ M := by
  have hM := (integral_nonneg (hp 0)).trans (hm 0)
  apply (ENNReal.ofReal_le_ofReal_iff hM).mp
  rw [ofReal_integral_eq_lintegral_ofReal hf (Eventually.of_forall hp')]
  calc
    _ = ∫⁻ t, liminf (fun n => ENNReal.ofReal (F n t)) atTop := by
      apply lintegral_congr_ae
      filter_upwards [ht] with t h using (ENNReal.tendsto_ofReal h).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ t, ENNReal.ofReal (F n t)) atTop :=
      lintegral_liminf_le' (fun n => (hF n).aemeasurable.ennreal_ofReal)
    _ ≤ ENNReal.ofReal M := by
      refine liminf_le_of_frequently_le (Eventually.frequently (.of_forall fun n => ?_))
      change (∫⁻ t, ENNReal.ofReal (F n t)) ≤ _
      rw [← ofReal_integral_eq_lintegral_ofReal (hF n) (Eventually.of_forall (hp n))]
      exact ENNReal.ofReal_le_ofReal (hm n)

private lemma plus_sq_int {u v : ℝ → ℝ} (hu : MemLp u 2 volume)
    (hv : MemLp v 2 volume) (ε : ℝ) :
    Integrable (fun t => (u t + ε*v t)^2) volume := by
  have hw : MemLp (fun t => u t + ε*v t) 2 volume := hu.add (hv.const_mul ε)
  exact hw.integrable_sq

private lemma add_int {u v : ℝ → ℝ} (hu : Integrable u volume)
    (hv : Integrable v volume) :
    Integrable (fun t => u t + v t) volume := hu.add hv

set_option maxHeartbeats 400000 in
theorem pay_tangent {U V H : ℕ → ℝ → ℝ} {u v h : ℝ → ℝ} {δ : ℕ → ℝ}
    (hU : ∀ n, MemLp (U n) 2 volume) (hV : ∀ n, MemLp (V n) 2 volume)
    (hH : ∀ n, MemLp (H n) 2 volume)
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) (hh : MemLp h 2 volume)
    (hUt : ∀ᵐ t ∂volume, Tendsto (fun n => U n t) atTop (𝓝 (u t)))
    (hVt : ∀ᵐ t ∂volume, Tendsto (fun n => V n t) atTop (𝓝 (v t)))
    (hHt : ∀ᵐ t ∂volume, Tendsto (fun n => H n t) atTop (𝓝 (h t)))
    (hUn : ∀ n, (∫ t, (U n t)^2) + (δ n)^2 ≤ ∫ t, (u t)^2)
    (hVn : ∀ n, (∫ t, (V n t)^2) ≤ ∫ t, (v t)^2)
    (hN : ∀ n, (∫ t, (H n t)^2) = 1)
    (hm : ∀ n, |∫ t, H n t * V n t| ≤ δ n) : (∫ t, h t * v t) = 0 := by
  have hbound (ε : ℝ) : (∫ t, (v t + ε*h t)^2 + (u t)^2) ≤
      ((∫ t, (v t)^2) + (∫ t, (u t)^2)) + 2*ε^2 := by
    refine fatou_bound (F := fun n t => (V n t + ε*H n t)^2 + (U n t)^2)
      (fun n => add_int (plus_sq_int (hV n) (hH n) ε) ((hU n).integrable_sq))
      (add_int (plus_sq_int hv hh ε) hu.integrable_sq)
      (fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) ?_ ?_
    · filter_upwards [hUt,hVt,hHt] with t ht ht' hu'
      exact ((ht'.add (hu'.const_mul ε)).pow 2).add (ht.pow 2)
    intro n
    rw [integral_add (plus_sq_int (hV n) (hH n) ε) (hU n).integrable_sq,
      perturb_sq (hV n) (hH n),hN n]
    have hsq := sq_le_sq.mpr ((hm n).trans (le_abs_self _))
    nlinarith only [hUn n,hVn n,hsq,sq_nonneg (ε-(∫ t, H n t * V n t))]
  let ε := (∫ t, h t * v t)/2
  have heq : (∫ t, h t * v t) = ε*2 := (div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)).symm
  have hl := hbound ε
  rw [integral_add (plus_sq_int hv hh ε) hu.integrable_sq, perturb_sq hv hh,heq] at hl
  have hε : ε = 0 := by
    have h0 : 0 ≤ (∫ t, (h t)^2) := integral_nonneg fun _ => sq_nonneg _
    nlinarith [mul_nonneg (sq_nonneg ε) h0]
  rw [heq,hε,zero_mul]

end TF085
