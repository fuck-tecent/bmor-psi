import Conjectures.Tfc.Q4OneOrbitNearBase

open TfcRoute251 Route255Linearize

namespace Tf77
noncomputable section

private theorem surjective_id_sub_of_injective {E V : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (A : V →ₗ[ℝ] E) (B : E →ₗ[ℝ] V)
    (hinj : Function.Injective (fun x => x - A (B x))) :
    Function.Surjective (fun x => x - A (B x)) := by
  let L : V →ₗ[ℝ] V := LinearMap.id - B.comp A
  have hL : Function.Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro v hv
    change v - B (A v) = 0 at hv
    have he : v = B (A v) := sub_eq_zero.mp hv
    have hA : A v = 0 := by
      apply hinj
      have hh := congrArg A he
      change A v - A (B (A v)) = 0 - A (B 0)
      simp only [map_zero, sub_zero]
      exact sub_eq_zero.mpr hh
    rw [he, hA, map_zero]
  intro y
  obtain ⟨v, hv⟩ := LinearMap.surjective_of_injective hL (B y)
  refine ⟨y + A v, ?_⟩
  have he : v = B y + B (A v) := by
    change v - B (A v) = B y at hv
    rw [sub_eq_iff_eq_add] at hv
    exact hv
  have he' : B (y + A v) = v := by rw [map_add, ← he]
  change y + A v - A (B (y + A v)) = y
  rw [he', add_sub_cancel_right]

private theorem unweighted_operator_bijective :
    Function.Bijective (fun h : Field => h - KzonalCLM (Nearby.mult * h)) := by
  let M := mulCLM Nearby.mult
  let L := ContinuousLinearMap.id ℝ Field - KzonalCLM.comp M
  have hL (f : Field) : L f = f - KzonalCLM (Nearby.mult * f) := rfl
  obtain ⟨e, he, hgap⟩ := Nearby.spectral_gap
  have hinj : Function.Injective L := by
    apply (injective_iff_map_eq_zero L.toLinearMap).mpr
    intro D hD
    change L D = 0 at hD
    rw [hL] at hD
    refine hgap D (Nearby.mult * D) (fun j => ?_) (fun t => ?_)
    · exact (congrArg (fun f : Field => Route255Helpers.cfFun f j) (sub_eq_zero.mp hD)).trans
        (cf_Kzonal (Nearby.mult * D) j)
    · change |phiStar t * D t - phiStar t * D t| ≤ e * |D t|
      rw [sub_self, abs_zero]
      positivity
  obtain ⟨_, _, hex⟩ := linear_inv_exists
  obtain ⟨inv, _, hleft, hright⟩ := hex Nearby.mult (fun t =>
    ⟨(phiStar_bounds t).1, (phiStar_bounds t).2.le⟩)
  let A : (Fin 5 → ℝ) →L[ℝ] Field := inv.comp lowPolyCLM
  let B : Field →L[ℝ] (Fin 5 → ℝ) :=
    ContinuousLinearMap.pi (fun i => ((1 / ((i.val : ℝ) + 1)) • cfCLM i.val).comp M)
  have hproj (f : Field) : lowPolyCLM (B f) = projLow5C (Nearby.mult * f) := by
    simp only [lowPolyCLM, projLow5C, sum_apply, ContinuousLinearMap.smulRight_apply]
    rfl
  have hconj (f : Field) : inv (L f) = f - A (B f) := by
    have heq : L f = (f - T5C (Nearby.mult * f)) - projLow5C (Nearby.mult * f) := by
      rw [hL, T5C, sub_apply]
      abel
    rw [heq, map_sub, hleft]
    change _ = f - inv (lowPolyCLM (B f))
    rw [hproj]
  have hinv : Function.Injective inv := by
    intro x y hxy
    calc
      x = inv x - T5C (Nearby.mult * inv x) := (hright x).symm
      _ = inv y - T5C (Nearby.mult * inv y) := by rw [hxy]
      _ = y := hright y
  refine ⟨hinj, ?_⟩
  have hcomp : Function.Injective (fun f => f - A (B f)) := by
    intro f g hfg
    exact hinj (hinv (by simpa only [hconj] using hfg))
  have hs := surjective_id_sub_of_injective A.toLinearMap B.toLinearMap hcomp
  intro y
  obtain ⟨f, hf⟩ := hs (inv y)
  change f - A (B f) = inv y at hf
  exact ⟨f, hinv ((hconj f).trans hf)⟩

/-- Multiplication by a positive continuous field followed by the quartic
linearized operator is a Banach-space bijection. -/
theorem operator_bijective (B : Field) (hB : ∀ t, 0 < B t) :
    Function.Bijective (fun h : Field => B*h - KzonalCLM (Nearby.mult * (B*h))) := by
  let Binv : Field := ⟨fun t => (B t)⁻¹, B.continuous.inv₀ (fun t => (hB t).ne')⟩
  have hmul : Function.Bijective (fun h : Field => B*h) := by
    refine ⟨?_, ?_⟩
    · intro f g h
      ext t
      have h' : B t * f t = B t * g t := congrFun (congrArg DFunLike.coe h) t
      exact mul_left_cancel₀ (hB t).ne' h'
    · intro f
      refine ⟨Binv * f, ?_⟩
      ext t
      change B t * ((B t)⁻¹ * f t) = f t
      rw [← mul_assoc, mul_inv_cancel₀ (hB t).ne', one_mul]
  exact unweighted_operator_bijective.comp hmul

end
end Tf77
