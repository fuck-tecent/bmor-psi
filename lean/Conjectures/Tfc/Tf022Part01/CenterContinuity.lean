import Conjectures.Tfc.Tf022Part01.CenteredEdge
open MeasureTheory TfcTf000 Filter Set Topology
namespace CriticalScale
theorem center_continuity {a : Parameters} {u : Profile a.N} (hu : IsGroundState a u)
    (hcenter : u 0=essSup u (lebesgue a.N))
    (hrad : ∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ ∀ x, u x=f ‖x‖) : ContinuousAt u 0 := by
  letI : Nonempty (Fin a.N) := ⟨⟨0,hu.isAdmissible.N_pos⟩⟩
  letI : (ae (lebesgue a.N)).NeBot := by unfold lebesgue; infer_instance
  obtain ⟨f,hf,huv⟩ := hrad
  have hmono {x y : Space a.N} (h : ‖x‖≤‖y‖) : u y≤u x := by
    rw [huv x,huv y]; exact hf (norm_nonneg _) (norm_nonneg _) h
  apply Metric.continuousAt_iff.mpr
  intro ε he
  have hex : ∃ y : Space a.N, y≠0 ∧ u 0-ε<u y := by
    by_contra! hbad
    have hn : ∀ᵐ y ∂lebesgue a.N, y≠0 := volume.ae_ne _
    have hle := essSup_le_of_ae_le _ (hn.mono fun y hy => hbad y hy)
      (isCoboundedUnder_le_of_eventually_le (ae (lebesgue a.N)) (x:=0) hu.isSolution.2.1)
    linarith [hcenter]
  obtain ⟨y,hy,hy'⟩ := hex
  refine ⟨‖y‖,norm_pos_iff.mpr hy,?_⟩
  intro x hx
  rw [dist_zero_right] at hx
  have htop : u x≤u 0 := hmono (by simp)
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr htop)]
  linarith [hmono hx.le]
end CriticalScale
