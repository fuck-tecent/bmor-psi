import Conjectures.TriangleLogSaving.SM12.Slices

noncomputable section
namespace Mesh12
open MeasureTheory Set Function Filter

private lemma periodic_ibp {f g : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 1)
    (hg : ContDiff ℝ 1 g) (hfp : f 0 = f 1) (hgp : g 1 = g 0) :
    (∫ u in unitSeg, f u * deriv g u) = -(∫ u in unitSeg, deriv f u * g u) := by
  have hga : AbsolutelyContinuousOnInterval g 0 1 :=
    hg.contDiffOn.absolutelyContinuousOnInterval
  unfold unitSeg
  rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le zero_le_one,←intervalIntegral.integral_of_le zero_le_one,
    hf.integral_mul_deriv_eq_deriv_mul hga, hfp, hgp, sub_self,zero_sub]

theorem weak {ι : Type} [Fintype ι] [DecidableEq ι]
    (X M : (ι → ℝ) → ℝ) (S : Set (ι → ℝ))
    (hX : ContinuousOn X (cube ι))
    (hper : ∀ x ∈ cube ι, ∀ p, X (update x p 0) = X (update x p 1))
    (hM : MemLp M 2 (volume.restrict (cube ι))) (_hS : MeasurableSet S)
    (ha : ∀ᵐ x ∂volume.restrict (cube ι), x ∈ S)
    (h : ∀ x ∈ cube ι, x ∈ S → ∀ y ∈ cube ι, y ∈ S →
      |X x-X y| ≤ dist x y * (M x + M y)) :
    MemLp X 2 (volume.restrict (cube ι)) ∧
    ∀ p : ι,
      MemLp (fun x => deriv (fun u : ℝ => X (update x p u)) (x p)) 2 (volume.restrict (cube ι)) ∧
      ∀ H : (ι → ℝ) → ℝ, ContDiff ℝ 1 H →
        (∀ x : (ι → ℝ), ∀ q : ι, H (update x q (x q+1)) = H x) →
        (∫ x in cube ι, X x * deriv (fun u : ℝ => H (update x p u)) (x p)) =
          -(∫ x in cube ι, deriv (fun u => X (update x p u)) (x p) * H x) := by
  have hx := cont_mem2 hX
  refine ⟨hx,?_⟩
  intro p
  obtain ⟨hm,hac⟩ := sliced_control hX hM ha h p
  refine ⟨hm,?_⟩
  intro H hH hHp
  have hl := hx.integrable_mul (cont_mem2 (partial_cont hH p).continuousOn)
  have hr := hm.integrable_mul (cont_mem2 hH.continuous.continuousOn)
  rw [cube_integral_slices (fun x => X x * deriv (fun u => H (update x p u)) (x p)) hl p,
      cube_integral_slices (fun x => deriv (fun u => X (update x p u)) (x p) * H x) hr p,
      ← integral_neg]
  apply integral_congr_ae
  have hc : ∀ᵐ x ∂cubeMeasure ι, x ∈ cube ι := ae_restrict_mem measurableSet_Icc
  filter_upwards [hc,hac] with x hxc hax
  simp only [update_idem,update_self]
  apply periodic_ibp hax (hH.comp (contDiff_update _ x p)) (hper x hxc p)
  simpa only [comp_apply,update_self,zero_add,update_idem] using hHp (update x p 0) p

end Mesh12
