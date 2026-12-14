import Mathlib
import Conjectures.Goldbach.Ms05NonbacktrackingResolventSpectralTransfer.Forms

namespace Sesame7.Bass
noncomputable section
open Matrix Finset
open scoped ComplexOrder ComplexConjugate Matrix

variable {N D : ℕ}

lemma sphere_test {A : M N} (ha : A.IsHermitian)
    (h : ∀ x ∈ Metric.sphere (0:V N) 1, 0 < ip x (A *ᵥ x)) : A.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ha
  intro x
  refine Complex.nonneg_iff.mpr ⟨?_,(ha.im_star_dotProduct_mulVec_self x).symm⟩
  change 0 ≤ ip x (A *ᵥ x)
  by_cases hx : x = 0
  · simp [hx,ip]
  have hp := norm_pos_iff.mpr hx
  let r : ℝ := ‖x‖⁻¹
  have hr : 0 < r := inv_pos.mpr hp
  have hm : (r:ℂ) • x ∈ Metric.sphere (0:V N) 1 := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr]
    exact inv_mul_cancel₀ hp.ne'
  have hh := h _ hm
  rw [mulVec_smul, scale_ip,ip_scale] at hh
  exact (pos_of_mul_pos_right (pos_of_mul_pos_right hh hr.le) hr.le).le

set_option maxHeartbeats 590000 in
/-- Positive definiteness persists along a continuous nonsingular
Hermitian path. The sphere here can use the ordinary sup norm. -/
lemma along {T : Type} [TopologicalSpace T] [PreconnectedSpace T]
    (P : T → M N) (hc : Continuous P) (hh : ∀ t, (P t).IsHermitian)
    (hu : ∀ t, IsUnit (P t)) (base : T) (hbase : P base = 1) (t : T) :
    (P t).PosSemidef := by
  let S := {s | (P s).PosSemidef}
  have closed : IsClosed S := isClosed_setOfPred_posSemidef.preimage hc
  have op : IsOpen S := by
    apply isOpen_iff_forall_mem_open.mpr
    intro s hs
    have hp := (show (P s).PosSemidef from hs).posDef_iff_isUnit.mpr (hu s)
    let f : T × V N → ℝ := fun y => ip y.2 (P y.1 *ᵥ y.2)
    have cont : Continuous f :=
      Complex.continuous_re.comp (continuous_snd.star.dotProduct ((hc.comp continuous_fst).matrix_mulVec
        continuous_snd))
    have sub : {s} ×ˢ Metric.sphere (0:V N) 1 ⊆ {y | 0 < f y} := by
      rintro ⟨r,x⟩ ⟨hr,hx⟩
      have er : r = s := hr
      subst r
      have hn : x ≠ 0 := by
        intro eq
        change x ∈ Metric.sphere (0:V N) 1 at hx
        simp [eq] at hx
      exact hp.re_dotProduct_pos hn
    obtain ⟨U,V',hU,_,su,sv,hUV⟩ := generalized_tube_lemma isCompact_singleton
      (isCompact_sphere _ _) (isOpen_lt continuous_const cont) sub
    refine ⟨U,?_,hU,su (Set.mem_singleton s)⟩
    intro r hr
    apply sphere_test (hh r)
    intro x hx
    exact @hUV (r,x) ⟨hr,sv hx⟩
  have allS := (show IsClopen S from ⟨closed,op⟩).eq_univ
    ⟨base,show (P base).PosSemidef by rw [hbase]; exact Matrix.PosSemidef.one⟩
  change t ∈ S
  rw [allS]
  exact Set.mem_univ t

end
end Sesame7.Bass
