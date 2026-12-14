import Conjectures.Tfc.Tf004.OriginalInverse
import Conjectures.Tfc.Tf000.OriginalSymmetry

namespace TF47
open TfcTf000 MeasureTheory Filter Set Topology

/- We keep the actual
   profile and its continuous radial function for moment normalization. -/
private lemma midOrder {N : ℕ} [Nonempty (Fin N)] {v : Profile N} (hv : Continuous v)
    {r : ℝ → ℝ} (hr : AntitoneOn r (Ioi 0)) (he : ∀ᵐ x ∂volume, v x = r ‖x‖) :
    ∀ x y, ‖x‖ ≤ ‖y‖ → v y ≤ v x := by
  have hd := (volume : Measure (Space N)).dense_of_ae (he.and (volume.ae_ne (0:Space N)))
  have hlt (x y : Space N) (hxy : ‖x‖ < ‖y‖) : v y ≤ v x := by
    by_contra! h
    obtain ⟨a,⟨ha,hna⟩,ha',ha''⟩ := hd.exists_mem_open
      (U := {a | ‖a‖ < ‖y‖} ∩ {a | v a < v y})
      ((isOpen_lt continuous_norm continuous_const).inter (isOpen_lt hv continuous_const))
      ⟨x,hxy,h⟩
    obtain ⟨b,⟨hb,hnb⟩,hb',hb''⟩ := hd.exists_mem_open
      (U := {b | ‖a‖ < ‖b‖} ∩ {b | v a < v b})
      ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_const hv))
      ⟨y,ha',ha''⟩
    exact (not_lt_of_ge (show v b ≤ v a by
      rw [ha,hb]
      exact hr (norm_pos_iff.mpr hna) (norm_pos_iff.mpr hnb) (le_of_lt hb'))) hb''
  intro x y hxy
  rcases eq_or_ne y 0 with rfl|hy
  · rw [norm_zero] at hxy
    rw [norm_le_zero_iff.mp hxy]
  have ht : Tendsto (fun t : ℝ => v (t • y)) (𝓝[>] 1) (𝓝 (v y)) := by
    simpa only [ContinuousWithinAt,one_smul] using (show Continuous (fun t : ℝ => v (t • y)) from hv.comp (continuous_id.smul continuous_const)).continuousAt
      (x:=1) |>.continuousWithinAt (s:=Ioi 1)
  apply le_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have ht1 : 1<t := ht'
  apply hlt
  rw [norm_smul,Real.norm_of_nonneg (by linarith : 0≤t)]
  exact hxy.trans_lt (lt_mul_of_one_lt_left (norm_pos_iff.mpr hy) ht1)

private lemma midRep {N : ℕ} {α p q : ℝ} {w : Profile N}
    (hw : IsGroundState ⟨N,α,p,q⟩ w) (hp : p<2) (W : RadialBoundary.WeakRadialWitness w) :
    ∃ v : Profile N, w =ᵐ[lebesgue N] v ∧ Continuous v ∧ (∀ x, 0 < v x) ∧
      (∀ x, v x^(2-p)+v x^(q-p)=potential ⟨N,α,p,q⟩ w x) :=
  ⟨OriginalPositiveInverse.positiveGroundRepresentative ⟨N,α,p,q⟩ w,
    OriginalPositiveInverse.ground_canonical_p_lt_two (params:=⟨N,α,p,q⟩) (u:=w) W hw hp⟩

set_option maxHeartbeats 300000 in
theorem midCenter {N : ℕ} {α p q : ℝ} {u : Profile N}
    (hg : IsGroundState ⟨N,α,p,q⟩ u) (hp : p<2) :
    ∃ v : Profile N, ∃ f : ℝ → ℝ, TranslationEquivalent u v ∧
      IsGroundState ⟨N,α,p,q⟩ v ∧ Continuous v ∧ Continuous f ∧
      AntitoneOn f (Set.Ici 0) ∧ (∀ r, 0≤r → 0<f r) ∧ (∀ x, v x=f ‖x‖) ∧
      (∀ x, 0<v x) ∧ (∀ x, potential ⟨N,α,p,q⟩ v x = v x^(2-p)+v x^(q-p)) ∧
      ∀ x, Integrable (fun y => rieszKernel N α (x-y)*(v y)^p) volume := by
  let : Nonempty (Fin N) := ⟨⟨0,hg.isAdmissible.N_pos⟩⟩
  obtain ⟨w,hw,⟨z,hz⟩,⟨W⟩⟩ := OriginalSymmetry.original_ground_has_translated_weakRadialWitness hg
  obtain ⟨v,hwv,hc,hpos,hlaw⟩ := midRep (N:=N) (α:=α) (q:=q) hw hp W
  have ho := midOrder (N:=N) (v:=v) hc W.antitone (hwv.symm.trans W.ae_eq)
  have hv : IsGroundState ⟨N,α,p,q⟩ v := (isGroundState_congr_ae (params:=⟨N,α,p,q⟩) hwv).mp hw
  obtain ⟨b,hb⟩ := exists_norm_eq (Space N) (show (0:ℝ)≤1 by norm_num)
  have hn (r : ℝ) (hr : 0≤r) : ‖r • b‖ = r := by
    rw [norm_smul,Real.norm_of_nonneg hr,hb,mul_one]
  refine ⟨v,fun r => v (r • b),⟨z,hz.trans (translate_ae_eq z hwv)⟩,
    hv,hc,hc.comp (continuous_id.smul continuous_const),?_,fun _ _ => hpos _,?_,hpos,?_,?_⟩
  · exact fun _ h₁ _ h₂ h₃ => ho _ _ (by rw [hn _ h₁,hn _ h₂]; exact h₃)
  · intro x
    exact le_antisymm (ho _ _ (hn _ (norm_nonneg x)).le) (ho _ _ (hn _ (norm_nonneg x)).ge)
  · intro x
    rw [potential_congr_ae (params:=⟨N,α,p,q⟩) hwv.symm]
    exact (hlaw x).symm
  · intro x
    apply (hv.isSolution.potential_row_integrable hv.isAdmissible x).congr
    exact
      (Filter.Eventually.of_forall fun y => by
        change rieszKernel N α (x-y) * |v y|^p = _
        rw [abs_of_pos (hpos y)])

end TF47
