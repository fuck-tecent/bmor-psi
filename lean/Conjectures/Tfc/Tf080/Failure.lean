import Conjectures.Tfc.Tf080.LimitSeq
import Conjectures.Tfc.Tf000.OriginalSymmetry
import Conjectures.Tfc.Tf004.SolutionRegularity

/- SPDX-License-Identifier: Apache-2.0
Translation reduction follows Tf004.AllGroundLargeQ. We use the essential
bound as in Q4GroundComparison and the a.e. version TF082.centered_of_bounded.
The first lemma reverses TF082Q.ground_from_target. -/
open MeasureTheory Filter Topology TfcTf000 TF082Q
open scoped ENNReal

namespace TF080

private theorem targetOfGround {m : Parameters} {u : Profile m.N}
    (h : IsGroundState m u) : target m.N m.alpha m.p m.q u := by
  obtain ⟨_,hs,⟨⟨h₂,hq⟩,hn,hp⟩,hm⟩ := h
  rw [pohozaev_eq_localEnergy] at hp
  refine ⟨⟨h₂,hq,hn,hp⟩,hs.2.1,hs.2.2.2,?_⟩
  rintro w ⟨hw,hw',hn',hp'⟩
  exact hm w ⟨⟨hw,hw'⟩,hn',by rw [pohozaev_eq_localEnergy]; exact hp'⟩

private theorem centerGround {e t : ℝ} {u : X → ℝ} (h : IsGroundState (params e t) u) :
    ∃ w : X → ℝ, IsGroundState (params e t) w ∧ TF082.centered w ∧
      TranslationEquivalent (N:=3) u w := by
  obtain ⟨w,hw,ha,⟨hr⟩⟩ := OriginalSymmetry.original_ground_has_translated_weakRadialWitness h
  have hb : MemLp w ∞ volume := hw.isSolution.memLp_top hw.isAdmissible
  have ht : eLpNorm w ∞ volume < ∞ := hb
  rw [eLpNorm_exponent_top hb.aestronglyMeasurable] at ht
  obtain ⟨C,hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp ht
  refine ⟨w,hw,TF082.centered_of_bounded (C:=(C:ℝ)) ⟨hr.radial,hr.antitone,hr.ae_eq⟩ ?_,ha⟩
  filter_upwards [hC] with x hx
  exact (le_abs_self _).trans (show |w x| ≤ C from hx)

private theorem badPair {t : ℝ} (ht : 0<t)
    (h : ¬ ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ e : ℝ, 0 < e → e < b →
      ∀ u v : X → ℝ, tuple e t u → tuple e t v → ∃ a : X, ∀ᵐ x ∂volume, u x = v (x-a))
    (b : ℝ) (hb : 0 < b) (hb' : b < 1) :
    ∃ (e : ℝ) (w z : X → ℝ), 0 < e ∧ e < b ∧ tuple e t w ∧ TF082.centered w ∧
      tuple e t z ∧ TF082.centered z ∧ ¬ normF e t w =ᵐ[volume] normF e t z := by
  by_contra hn
  refine h ⟨b,hb,hb',?_⟩
  intro e he he' u v hu hv
  obtain ⟨w,hw,hw',huw⟩ := centerGround (ground he (he'.trans hb') ht hu)
  obtain ⟨z,hz,hz',hvz⟩ := centerGround (ground he (he'.trans hb') ht hv)
  have hnorm : normF e t w =ᵐ[volume] normF e t z := by
    by_contra hne
    exact hn ⟨e,w,z,he,he',targetOfGround hw,hw',targetOfGround hz,hz',hne⟩
  have hwz : TranslationEquivalent (N:=3) w z := by
    refine ⟨0,?_⟩
    rw [translate_zero]
    exact norm_inj hw hz hnorm
  exact huw.trans (hwz.trans hvz.symm)

theorem finish (h : ¬ Failure) : ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, 0 < t → t < T →
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ e : ℝ, 0 < e → e < b →
      ∀ u v : X → ℝ, tuple e t u → tuple e t v → ∃ a : X, ∀ᵐ x ∂volume, u x = v (x-a) := by
  by_contra hn
  apply h
  intro T hT
  have hh := show ¬ ∀ t : ℝ, 0 < t → t < T → ∃ b : ℝ, 0 < b ∧ b < 1 ∧
      ∀ e : ℝ, 0 < e → e < b → ∀ u v : X → ℝ, tuple e t u → tuple e t v →
      ∃ a : X, ∀ᵐ x ∂volume, u x = v (x-a) from fun hx => hn ⟨T,hT,hx⟩
  obtain ⟨t,ht'⟩ := not_forall.mp hh
  obtain ⟨ht,hrest⟩ := not_imp.mp ht'
  obtain ⟨ht',htb⟩ := not_imp.mp hrest
  let b := fun n : ℕ => min (1/2:ℝ) (1/((n:ℝ)+1))
  have hb (n : ℕ) : b n < 1 := (min_le_left _ _).trans_lt (by norm_num)
  choose e w z he he' hw hw' hz hz' hne using
    fun n => badPair ht htb (b n) (by unfold b; positivity) (hb n)
  refine ⟨t,e,w,z,ht,ht',?_,?_,?_,hne⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (he n).le)
      (fun n => (he' n).le.trans (min_le_right _ _))
  · exact fun n => ⟨he n,(he' n).trans (hb n),le_rfl,le_rfl,hw n,by simpa using hw' n⟩
  · exact fun n => ⟨he n,(he' n).trans (hb n),le_rfl,le_rfl,hz n,by simpa using hz' n⟩

end TF080
