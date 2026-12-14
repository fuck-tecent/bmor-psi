import Conjectures.Tfc.Tf081.Data
import Conjectures.Tfc.Tf081.NormBase
import Conjectures.Tfc.Tf081.Window
import Conjectures.Tfc.Tf000.OriginalSymmetry
import Conjectures.Tfc.Tf004.SolutionRegularity

/- SPDX-License-Identifier: Apache-2.0
Translation reduction follows Tf004.AllGroundLargeQ. We use the essential
bound as in Q4GroundComparison and the a.e. version TF082.centered_of_bounded.
The first lemma reverses TF082Q.ground_from_target. -/
open MeasureTheory Filter Topology TfcTf000 TF082Q
open scoped ENNReal

namespace TF081

private theorem targetOfGround {m : Parameters} {u : Profile m.N}
    (h : IsGroundState m u) : target m.N m.alpha m.p m.q u := by
  obtain ⟨_,hs,⟨⟨h₂,hq⟩,hn,hp⟩,hm⟩ := h
  rw [pohozaev_eq_localEnergy] at hp
  refine ⟨⟨h₂,hq,hn,hp⟩,hs.2.1,hs.2.2.2,?_⟩
  rintro w ⟨hw,hw',hn',hp'⟩
  exact hm w ⟨⟨hw,hw'⟩,hn',by rw [pohozaev_eq_localEnergy]; exact hp'⟩

private theorem centerGround {k e t : ℝ} {u : X → ℝ} (h : IsGroundState (params k e t) u) :
    ∃ w : X → ℝ, IsGroundState (params k e t) w ∧ TF082.centered w ∧
      TranslationEquivalent (N:=3) u w := by
  obtain ⟨w,hw,ha,⟨hr⟩⟩ := OriginalSymmetry.original_ground_has_translated_weakRadialWitness h
  have hb : MemLp w ∞ volume := hw.isSolution.memLp_top hw.isAdmissible
  have ht : eLpNorm w ∞ volume < ∞ := hb
  rw [eLpNorm_exponent_top hb.aestronglyMeasurable] at ht
  obtain ⟨C,hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp ht
  refine ⟨w,hw,TF082.centered_of_bounded (C:=(C:ℝ)) ⟨hr.radial,hr.antitone,hr.ae_eq⟩ ?_,ha⟩
  filter_upwards [hC] with x hx
  exact (le_abs_self _).trans (show |w x| ≤ C from hx)

def Failure : Prop := ∀ T : ℝ, 0 < T →
  ∃ (t r : ℝ) (k e s : ℕ → ℝ) (u v : ℕ → X → ℝ),
  0 < t ∧ t < T ∧ 1/2 ≤ r ∧ r ≤ 2 ∧ Tendsto k atTop (𝓝 r) ∧ Tendsto s atTop (𝓝 t) ∧
  Tendsto e atTop (𝓝 0) ∧ data (t/2) (2*t) k e s u (fun _ => 0) ∧
  data (t/2) (2*t) k e s v (fun _ => 0) ∧
  ∀ n, ¬ normF (k n) (e n) (s n) (u n) =ᵐ[volume] normF (k n) (e n) (s n) (v n)

def safe (J : Set ℝ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ b < 1/2 ∧ ∀ k t e : ℝ, 1/2 ≤ k → k ≤ 2 → t ∈ J → 0 < e → e < b →
    ∀ u v : X → ℝ, tuple k e t u → tuple k e t v → ∃ a : X, ∀ᵐ x ∂volume, u x = v (x-a)

private theorem badPair {T : ℝ} {J : Set ℝ} (hsub : J ⊆ Set.Ioo 0 T)
    (h : ¬ safe J) (b : ℝ) (hb : 0<b) (hb' : b<1/2) :
    ∃ (k t e : ℝ) (w z : X → ℝ), k ∈ Set.Icc (1/2) 2 ∧ t ∈ J ∧ 0 < e ∧ e < b ∧
      tuple k e t w ∧ TF082.centered w ∧ tuple k e t z ∧ TF082.centered z ∧
      ¬ normF k e t w =ᵐ[volume] normF k e t z := by
  by_contra hn
  refine h ⟨b,hb,hb',?_⟩
  intro k t e hk hk' hj he he' u v hu hv
  have ht := (hsub hj).1
  obtain ⟨w,hw,hw',huw⟩ := centerGround (ground hk hk' he (he'.trans hb') ht hu)
  obtain ⟨z,hz,hz',hvz⟩ := centerGround (ground hk hk' he (he'.trans hb') ht hv)
  have hnorm : normF k e t w =ᵐ[volume] normF k e t z := by
    by_contra hne
    exact hn ⟨k,t,e,w,z,⟨hk,hk'⟩,hj,he,he',targetOfGround hw,hw',targetOfGround hz,hz',hne⟩
  have hwz : TranslationEquivalent (N:=3) w z := by
    refine ⟨0,?_⟩
    rw [translate_zero]
    exact norm_inj hw hz hnorm
  exact huw.trans (hwz.trans hvz.symm)

theorem final_window (h : ¬ Failure) :
    ∃ T : ℝ, 0 < T ∧ ∀ J : Set ℝ, J.Nonempty → IsCompact J → J ⊆ Set.Ioo 0 T → safe J := by
  by_contra hn
  apply h
  intro T hT
  have hh : ¬ ∀ J : Set ℝ, J.Nonempty → IsCompact J → J ⊆ Set.Ioo 0 T → safe J :=
    fun hx => hn ⟨T,hT,hx⟩
  push Not at hh
  obtain ⟨J,_,hj,hsub,hbad⟩ := hh
  let b := fun n : ℕ => min (1/4:ℝ) (1/((n:ℝ)+1))
  have hb (n : ℕ) : b n < 1/2 := (min_le_left _ _).trans_lt (by norm_num)
  choose k s e u v hk hs he he' hu hu' hv hv' hne using
    fun n => badPair hsub hbad (b n) (by unfold b; positivity) (hb n)
  obtain ⟨t,r,j,ht,ht',hr,hr',hj',hl,hs',hw⟩ := extract_window hj hsub k s hk hs
  have he0 : Tendsto e atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (he n).le)
    (fun n => (he' n).le.trans (min_le_right _ _))
  refine ⟨t,r,k ∘ j,e ∘ j,s ∘ j,u ∘ j,v ∘ j,ht,ht',hr,hr',hl,hs',he0.comp hj'.tendsto_atTop,
    ?_,?_,fun n => hne (j n)⟩
  · exact fun n => ⟨(hk _).1,(hk _).2,he _,(he' _).trans (hb _),(hw n).1,(hw n).2,
      hu _,by simpa using hu' (j n)⟩
  · exact fun n => ⟨(hk _).1,(hk _).2,he _,(he' _).trans (hb _),(hw n).1,(hw n).2,
      hv _,by simpa using hv' (j n)⟩

end TF081
