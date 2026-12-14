import Conjectures.Tfc.Tf022Part01.CenteredBall
import Conjectures.Tfc.Tf001.FinalRadialJump
import Conjectures.Tfc.Tf001.GroundBoundary
import Conjectures.Tfc.Tf000.OriginalSymmetry
open MeasureTheory Filter Set TfcTf000 RadialBoundary
namespace CriticalScale

theorem centered_ball_floor {a : Parameters} {g : Profile a.N} (h : IsGroundState a g) (hp : 2<a.p) :
    ∃ (z : Space a.N) (v : Profile a.N) (R : ℝ), (v =ᵐ[lebesgue a.N] fun x => g (x+z)) ∧
    (∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ ∀ x, v x=f ‖x‖) ∧ v 0=essSup g (lebesgue a.N) ∧
    0<R ∧ (∀ x, ‖x‖<R → 0<v x) ∧ (∀ x, R≤‖x‖ → v x=0) ∧ IsGroundState a v ∧ essSup v (lebesgue a.N)=essSup g (lebesgue a.N) ∧
    (∀ x, ‖x‖=R → potential a v x=BoundaryScalar.boundaryNonlinearity a.p a.q (BoundaryScalar.jumpValue a.p a.q)) ∧
    (∀ x, ‖x‖<R → BoundaryScalar.jumpValue a.p a.q ≤ v x) := by
  letI : (ae (lebesgue a.N)).NeBot := by unfold lebesgue; infer_instance
  obtain ⟨w,hw,⟨z,hz⟩,⟨W⟩⟩ := OriginalSymmetry.original_ground_has_translated_weakRadialWitness h
  have hm : MeasurePreserving (fun x : Space a.N => x+z) (lebesgue a.N) (lebesgue a.N) := measurePreserving_add_right volume z
  have hshift : w =ᵐ[lebesgue a.N] fun x => g (x+z) := (hm.quasiMeasurePreserving.ae hz).mono fun x hx => by
    change g (x+z)=w (x+z-z) at hx
    simpa using hx.symm
  let M := essSup g (lebesgue a.N)
  obtain ⟨hb,hM⟩ := peak_ae_bound h
  have hbw : ∀ᵐ x ∂lebesgue a.N, w x≤M := (hm.quasiMeasurePreserving.ae hb).and hshift |>.mono fun x hx => hx.2 ▸ hx.1
  let R := W.supportRadius
  have hR : 0<R := W.supportRadius_pos hw.isAdmissible hw.isSolution hp
  let f := fun r : ℝ => if r=0 then M else if r<R then min M (W.radial r) else 0
  have cap r : f r≤M := by
    dsimp only [f]; split <;> first | exact le_rfl | split <;> first | exact min_le_left _ _ | exact hM.le
  have pos r (hr : 0<r) (hrR : r<R) : 0<f r := by
    simp only [f,if_neg hr.ne',if_pos hrR]
    exact lt_min hM (W.radial_positive_inside hw.isAdmissible hw.isSolution hp hr hrR)
  have tail r (hr : R≤r) : f r=0 := by simp [f,(hR.trans_le hr).ne',not_lt.mpr hr]
  have hanti : AntitoneOn f (Ici 0) := by
    intro r hr s hs hrs
    by_cases h : r=0
    · subst r; simpa [f] using cap s
    have hr0 : 0<r := lt_of_le_of_ne hr (Ne.symm h)
    have hs0 := hr0.trans_le hrs
    by_cases hsR : s<R
    · simp only [f,if_neg hr0.ne',if_neg hs0.ne',if_pos hsR,if_pos (hrs.trans_lt hsR)]
      exact min_le_min le_rfl (W.antitone hr0 hs0 hrs)
    rw [tail s (le_of_not_gt hsR)]
    by_cases hrR : r<R
    · exact (pos r hr0 hrR).le
    · rw [tail r (le_of_not_gt hrR)]
  let v := fun x : Space a.N => f ‖x‖
  have hvw : v =ᵐ[lebesgue a.N] w := by
    letI : Nonempty (Fin a.N) := ⟨⟨0,h.isAdmissible.N_pos⟩⟩
    have hnz : ∀ᵐ x ∂lebesgue a.N, x≠(0:Space a.N) := volume.ae_ne _
    filter_upwards [W.ae_eq,hbw,hnz,W.ae_zero_outside_ball hw.isAdmissible hw.isSolution hp] with x hx hb' hnz' ho
    change f ‖x‖=w x
    by_cases hi : ‖x‖<R
    · simp only [f,if_neg (norm_ne_zero_iff.mpr hnz'),if_pos hi,←hx,min_eq_right hb']
    · rw [tail _ (le_of_not_gt hi),ho (le_of_not_gt hi)]
  have hv := (isGroundState_congr_ae hvw).2 hw
  have hMvw := essSup_congr_ae hvw
  have hmw := peak_ae_bound hw
  have hgw : ∀ᵐ x ∂lebesgue a.N, g x≤essSup w (lebesgue a.N) := by
    have ht := (measurePreserving_add_right (volume : Measure (Space a.N)) (-z)).quasiMeasurePreserving.ae hmw.1
    filter_upwards [ht,hz] with x hx he
    change g x=w (x-z) at he
    rw [he]; simpa only [sub_eq_add_neg] using hx
  have heq : essSup w (lebesgue a.N)=M := le_antisymm
    (essSup_le_of_ae_le M hbw (isCoboundedUnder_le_of_eventually_le _ hw.isSolution.2.1))
    (essSup_le_of_ae_le _ hgw (isCoboundedUnder_le_of_eventually_le _ h.isSolution.2.1))
  refine ⟨z,v,R,hvw.trans hshift,⟨f,hanti,fun _ => rfl⟩,by simp [v,f,M],hR,?_,
    fun x hx => tail _ hx,hv,hMvw.trans heq,?_,?_⟩
  · intro x hx
    by_cases hz : x=0
    · simpa [hz,v,f,M] using hM
    exact pos _ (norm_pos_iff.mpr hz) hx
  · intro x hx
    rw [potential_congr_ae hvw x,W.potential_eq_on_support_sphere hw.isAdmissible hw.isSolution hp x hx,
      (W.jump_law_of_groundState hw hp).2.1]
  · let J := BoundaryScalar.jumpValue a.p a.q
    have hlow {r : ℝ} (hr : 0<r) (hrR : r<R) : J≤W.radial r := by
      rw [show J=W.innerTrace W.supportRadius from (W.jump_law_of_groundState hw hp).2.1.symm]
      exact W.innerTrace_le_radial hR hr hrR
    letI : Nonempty (Fin a.N) := ⟨⟨0,h.isAdmissible.N_pos⟩⟩
    have hnz : ∀ᵐ y ∂lebesgue a.N, y≠0 := volume.ae_ne _
    have hall : ∀ᵐ y ∂lebesgue a.N, y≠0 ∧ w y=W.radial ‖y‖ ∧ w y≤M := hnz.and (W.ae_eq.and hbw)
    obtain ⟨y,hy,hyR⟩ := ((volume : Measure (Space a.N)).dense_of_ae hall).exists_mem_open
      (U:=Metric.ball 0 R) Metric.isOpen_ball ⟨0,Metric.mem_ball_self hR⟩
    have hmax : J≤M := (hlow (norm_pos_iff.mpr hy.1) (by simpa using hyR)).trans (hy.2.1 ▸ hy.2.2)
    intro x hx
    change J≤f ‖x‖
    by_cases hz : ‖x‖=0
    · simpa only [f,hz,if_pos] using hmax
    · simpa only [f,if_neg hz,if_pos hx] using le_min hmax (hlow (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)) hx)
end CriticalScale
