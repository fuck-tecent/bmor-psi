import Conjectures.Tfc.Tf022Part01.FrozenScale
import Conjectures.Tfc.Tf001.GroundBoundary
import Conjectures.Tfc.Tf000.OriginalSymmetry
open MeasureTheory Filter Set TfcTf000 RadialBoundary
namespace CriticalScale

theorem peak_ae_bound {a : Parameters} {u : Profile a.N} (h : IsGroundState a u) :
    (∀ᵐ x ∂lebesgue a.N, u x≤essSup u (lebesgue a.N)) ∧ 0<essSup u (lebesgue a.N) := by
  have htop := h.isSolution.memLp_top h.isAdmissible
  obtain ⟨C,hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp (show eLpNormEssSup u (lebesgue a.N)<⊤ by
    simpa only [MemLp,eLpNorm_exponent_top h.isSolution.1.1.aestronglyMeasurable] using htop)
  have hh : IsBoundedUnder (· ≤ ·) (ae (lebesgue a.N)) u :=
    ⟨(C:ℝ),eventually_map.mpr ((eventually_map.mp hC).mono fun x hx => (le_abs_self _).trans (show ‖u x‖≤(C:ℝ) from hx))⟩
  refine ⟨ae_le_essSup hh,?_⟩
  by_contra! hn
  exact h.isSolution.2.2.1 ((ae_le_essSup hh).and h.isSolution.2.1 |>.mono fun x hx => le_antisymm (hx.1.trans hn) hx.2)

theorem centered_ball {a : Parameters} {g : Profile a.N} (h : IsGroundState a g) (hp : 2<a.p) :
    ∃ (z : Space a.N) (v : Profile a.N) (R : ℝ), (v =ᵐ[lebesgue a.N] fun x => g (x+z)) ∧
    (∃ f : ℝ → ℝ, AntitoneOn f (Ici 0) ∧ ∀ x, v x=f ‖x‖) ∧ v 0=essSup g (lebesgue a.N) ∧
    0<R ∧ (∀ x, ‖x‖<R → 0<v x) ∧ (∀ x, R≤‖x‖ → v x=0) := by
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
  refine ⟨z,fun x => f ‖x‖,R,?_,⟨f,hanti,fun _ => rfl⟩,by simp [f,M],hR,?_,fun x hx => tail _ hx⟩
  · letI : Nonempty (Fin a.N) := ⟨⟨0,h.isAdmissible.N_pos⟩⟩
    have hnz : ∀ᵐ x ∂lebesgue a.N, x≠(0:Space a.N) := volume.ae_ne _
    filter_upwards [W.ae_eq,hshift,hbw,hnz,W.ae_zero_outside_ball hw.isAdmissible hw.isSolution hp] with x hx hs hb' hnz' ho
    change f ‖x‖=g (x+z)
    rw [←hs]
    by_cases hi : ‖x‖<R
    · simp only [f,if_neg (norm_ne_zero_iff.mpr hnz'),if_pos hi,←hx,min_eq_right hb']
    · rw [tail _ (le_of_not_gt hi),ho (le_of_not_gt hi)]
  · intro x hx
    by_cases hz : x=0
    · simpa [hz,f,M] using hM
    exact pos _ (norm_pos_iff.mpr hz) hx
end CriticalScale
