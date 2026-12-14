import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DSFourierDefs
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DSBox
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.UniformSpectrum
import Conjectures.Goldbach.AlpogeWangTwoSmoothSideSpectrum.DoubleSieve5TypeI2ShellTaperedSplit

/- DSAssigned -/
section SourceDSAssigned

/- The disjoint selection follows DoubleSieve5TypeI2ShellCharts by Droll
   et al., goldbach-frontier b9a1090c996159da138958e0939535a836e49d63,
   Apache-2.0. Add the supplied denominator and offset equalities before
   disjointizing, so each selected cell retains its original height. -/
namespace WangBoxBudget

open Finset MeasureTheory Filter Function GoldbachT12 WangWide
open WangDS WangDS.DS5Plan WangDS.DoubleSieve5TypeI2Shell
open scoped Classical
noncomputable section

structure AssignedCells (X : ℕ) (A : Finset ℤ) (η R : ℝ) (q : UnitAddCircle → ℕ)
    (β : UnitAddCircle → ℝ) (U : wideCentres X → Set ℝ) : Prop where
  measurable : ∀ i, MeasurableSet (U i)
  disjoint : Pairwise (Disjoint on U)
  cover : (⋃ i, U i) = spectrumLift (spectrumT X A η R q β)
  cells : ∀ i, U i ⊆ wideCell X R i.val
  exactArc : ∀ i α, α ∈ U i → q α = i.val.1 ∧ α - centre i.val = β α

theorem exists_assigned {X : ℕ} (hX : 4 ≤ X) (A : Finset ℤ) (η R : ℝ)
    {k : UnitAddCircle → ℤ} {q : UnitAddCircle → ℕ} {β : UnitAddCircle → ℝ}
    (hq : Measurable q) (hβ : Measurable β) (hw : onWide X k q β) :
    ∃ U : wideCentres X → Set ℝ, AssignedCells X A η R q β U := by
  let S := spectrumLift (spectrumT X A η R q β)
  let C (i : wideCentres X) := {α : ℝ | q α = i.val.1 ∧ α - centre i.val = β α}
  have hs : MeasurableSet S := spectrumLift_measurable (spectrumT_measurable X A η R hq hβ)
  have hc (i : wideCentres X) : MeasurableSet (C i) := by
    have hq' : Measurable (fun z : ℝ => q z) := hq.comp AddCircle.measurable_mk'
    have hβ' : Measurable (fun z : ℝ => β z) := hβ.comp AddCircle.measurable_mk'
    exact (measurableSet_eq_fun hq' measurable_const).inter
      (measurableSet_eq_fun (measurable_id.sub measurable_const) hβ')
  have hcov : S ⊆ ⋃ i : wideCentres X, wideCell X R i.val ∩ C i := by
    intro z hz
    let arc := arcOf k q β z
    have ha : ArcWide X z arc := arcOf_wide hw z
    obtain ⟨hi,hoff⟩ := arcWide_centre hX hz.1 ha
    refine Set.mem_iUnion.mpr ⟨⟨(arc.q,arc.num,arc.shift),hi⟩, ⟨?_,?_⟩, rfl,hoff⟩
    · rw [hoff]
      exact ha.2.2.2.2.1
    · rw [hoff]
      exact hz.2.2
  let N := Fintype.card (wideCentres X)
  let E : wideCentres X ≃ Fin N := Fintype.equivFin _
  let F (i : Fin N) := S ∩ (wideCell X R (E.symm i).val ∩ C (E.symm i))
  let U : wideCentres X → Set ℝ := fun i => disjointed F (E i)
  have hmf (i : Fin N) : MeasurableSet (F i) :=
    hs.inter ((measurable_wideCell _ _ _).inter (hc _))
  have hμ (i : Fin N) : MeasurableSet (disjointed F i) := by
    rw [disjointed_eq_inter_compl]
    exact (hmf i).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => (hmf j).compl)
  have hU (i : wideCentres X) : U i ⊆ wideCell X R i.val ∩ C i := by
    simpa only [U,F,Equiv.symm_apply_apply] using
      (disjointed_subset F (E i)).trans Set.inter_subset_right
  refine ⟨U,fun i => hμ (E i),fun _ _ h => disjoint_disjointed F (E.injective.ne h),
    ?_, fun i => (hU i).trans Set.inter_subset_left, fun i _ h => (hU i h).2⟩
  change (⋃ i, disjointed F (E i)) = S
  rw [E.surjective.iUnion_comp, iUnion_disjointed]
  simp only [F, ← Set.inter_iUnion]
  have he := E.symm.surjective.iUnion_comp (fun i : wideCentres X => wideCell X R i.val ∩ C i)
  rw [he]
  exact Set.inter_eq_left.mpr hcov

namespace AssignedCells

variable {X : ℕ} {A : Finset ℤ} {η R : ℝ}
    {q : UnitAddCircle → ℕ} {β : UnitAddCircle → ℝ} {U : wideCentres X → Set ℝ}

theorem subset (h : AssignedCells X A η R q β U) (i : wideCentres X) :
    U i ⊆ spectrumLift (spectrumT X A η R q β) :=
  h.cover ▸ Set.subset_iUnion U i

theorem interval (h : AssignedCells X A η R q β U) (i : wideCentres X) :
    U i ⊆ Set.Icc (0:ℝ) 1 := fun _ hα => Set.Ico_subset_Icc_self (h.subset i hα).1

theorem rich (h : AssignedCells X A η R q β U) (i : wideCentres X) (α : ℝ) (hα : α ∈ U i) :
    η * (A.card:ℝ) ≤ ‖∑ n ∈ A, fourier n (α:UnitAddCircle)‖ :=
  (h.subset i hα).2.1

theorem richNat (h : AssignedCells X A η R q β U) (hA : inRange X A)
    (i : wideCentres X) (α : ℝ) (hα : α ∈ U i) :
    η * m (natA A) ≤ ‖srAhat (natA A) α‖ := by
  rw [m,natA_card hA,natA_sum hA]
  exact h.rich i α hα

theorem sum_eq (h : AssignedCells X A η R q β U)
    (g : ℝ → ℝ) (hg : IntegrableOn g (Set.Icc (0:ℝ) 1))
    (f : wideCentres X → ℝ → ℝ) (he : ∀ i z, z ∈ U i → f i z = g z) :
    (∑ i : wideCentres X, ∫ z in U i, f i z) =
      ∫ z in spectrumLift (spectrumT X A η R q β), g z := by
  rw [← h.cover, integral_iUnion_fintype h.measurable h.disjoint (fun i => hg.mono_set (h.interval i))]
  exact Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (h.measurable i) (he i)

theorem transfer (h : AssignedCells X A η R q β U) (hq : Measurable q) (hβ : Measurable β)
    {F : UnitAddCircle → ℂ} (hF : Continuous F) (g : ℝ → ℂ)
    (he : ∀ z : ℝ, F z = g z) :
    (∫ z in spectrumT X A η R q β, ‖F z‖^2 ∂AddCircle.haarAddCircle) =
      ∑ i : wideCentres X, ∫ z in U i, ‖g z‖^2 := by
  rw [spectrumLift_integral (spectrumT_measurable X A η R hq hβ)]
  have hc : Continuous (fun z : ℝ => F (z : UnitAddCircle)) :=
    hF.comp (AddCircle.continuous_mk' 1)
  exact (h.sum_eq (fun z => ‖F (z:UnitAddCircle)‖^2)
    (hc.norm.pow 2).integrableOn_Icc (fun _ z => ‖g z‖^2) (fun _ z _ => by rw [he])).symm

theorem height {ρ D : ℝ} (h : AssignedCells X A η ((X:ℝ)^ρ) q β U) (hX : 1 ≤ X)
    {k : UnitAddCircle → ℤ} (hk : Measurable k) (hq : Measurable q) (hβ : Measurable β)
    (hw : onWide X k q β) (hA : inRange X A) (ha : 0 < (A.card:ℝ))
    (hη : 0 < η) (hd : 0 ≤ D)
    (hdiv : ∀ m ∈ Icc 1 X, (m.divisors.card:ℝ) ≤ D) :
    (∑ i : wideCentres X, ∫ z in U i,
      ((X:ℝ) / ((i.val.1:ℝ) * (1+(X:ℝ)*|z-centre i.val|)))^2) ≤
      16 * (Nat.log 2 (3*X) + 1:ℝ)^2 * (η^2)⁻¹ * X * ((A.card:ℝ)⁻¹ + D / (X:ℝ)^ρ) := by
  let ch : WideFareyChart X :=
    ⟨⟨k,q,β,hk,hq,hβ,fun α => (hw α).1,fun α => (hw α).2.1,
    fun α => (hw α).2.2.1,fun α => (hw α).2.2.2.1⟩,fun α => (hw α).2.2.2.2⟩
  let g (z : UnitAddCircle) := ((X:ℝ)/ch.toFareyChart.height z)^2
  have hmem : IntegrableOn (fun z : ℝ => g z) (Set.Icc (0:ℝ) 1) := by
    have hm : Measurable (fun z : ℝ => ch.toFareyChart.height z) :=
      (L15.farey_height_measurable ch.toFareyChart).comp AddCircle.measurable_mk'
    refine (integrableOn_const (C := (X:ℝ)^2) (by simp : volume (Set.Icc (0:ℝ) 1) ≠ ⊤)).mono'
      ((measurable_const.div hm).pow_const 2).aestronglyMeasurable ?_
    refine Eventually.of_forall fun z => ?_
    have hb := L15.farey_height_ge_one ch.toFareyChart z
    have hx0 : 0 < (X:ℝ) := by positivity
    change ‖g z‖ ≤ (X:ℝ)^2
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (div_nonneg hx0.le (zero_le_one.trans hb)) (div_le_self hx0.le hb) 2
  have hu : S' (prob ha) η ρ ch.toFareyChart = spectrumT X A η ((X:ℝ)^ρ) q β := by
    ext z
    exact and_congr_left' (level_iff ha η z)
  have hh := L15.integral_farey_envelope hX ch (prob ha) (ρ:=ρ) hη hd
    (difference_divisors ha hA hdiv)
  rw [prob_mass, hu, spectrumLift_integral (spectrumT_measurable X A η _ hq hβ) g] at hh
  refine le_trans (le_of_eq (h.sum_eq (fun z => g z) hmem _ ?_)) hh
  intro i z hz
  obtain ⟨h₁,h₂⟩ := h.exactArc i z hz
  change _ = ((X:ℝ)/((q z:ℝ)*(1+(X:ℝ)*|β z|)))^2
  rw [h₁,← h₂]

end AssignedCells
end
end WangBoxBudget

end SourceDSAssigned

/- DSEnergyBound -/
section SourceDSEnergyBound

namespace WangDS.DoubleSieve5TypeI2Shell

open Finset MeasureTheory Function DS5Plan
open scoped Classical
noncomputable section

/-- The estimate to be applied after any independent bound T on the top shell.
The exponents are fixed before selecting C and the threshold. All chart sets,
radii, levels, and windows remain free beyond the threshold. -/
def EnergyBound (K r ε : ℝ) (family : ℕ → Set TwoSmoothBox) : Prop :=
  ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
    ∀ (b : TwoSmoothBox) (E : BoxEndpoints) (U : wideCentres X → Set ℝ)
      (S : Set ℝ) (R W T : ℝ),
      b ∈ family X → FixedBox X b K → RetainedSides X b r →
      E.Matches b → E.productHi ≤ 2 * x X →
      (∀ i, MeasurableSet (U i)) → Pairwise (Disjoint on U) → (⋃ i, U i) = S →
      S ⊆ Set.Ico (0:ℝ) 1 → (∀ i, U i ⊆ wideCell X R i.val) →
      0 ≤ W →
      (∑ i : wideCentres X, ∫ z in U i,
        (x X / chartHeight X i.val.1 (z-centre i.val))^2) ≤ W →
      (∑ i : wideCentres X, ∫ z in U i,
        ‖taperedTop X b E (x X^(-10*r)) r i.val.1 i.val.2.1 (z-centre i.val)‖^2) ≤ T →
      (∫ z in S, ‖boxSum X b z‖^2) ≤
        C * x X^ε * (W + Real.sqrt (x X)*b.short + x X^(1-r)) + 8*T

/-- Parameters used by the smoothing, discard, and principal estimates. -/
def UniformEnergyBound : Prop :=
  ∀ {K r ε : ℝ} {family : ℕ → Set TwoSmoothBox},
    1 ≤ K → 0 < r → r < 1/400 → 0 < ε → HasMaskedTwists family →
    EnergyBound K r ε family

end

end WangDS.DoubleSieve5TypeI2Shell

end SourceDSEnergyBound

/- DSCombine -/
section SourceDSCombine

/- The first estimate specializes the final comparison in Droll et al.,
   goldbach-frontier, DoubleSieve5TypeI2ShellTapered.lean
   b9a1090c996159da138958e0939535a836e49d63 (Apache-2.0).
   Its hypotheses are made independent of spectral and chart conventions. -/

namespace WangDS.DoubleSieve5TypeI2Shell

open MeasureTheory
noncomputable section

theorem compare_smoothing {S : Set ℝ} {F D : ℝ → ℂ} {A B : ℝ}
    (hS : MeasurableSet S) (hJ : S ⊆ Set.Ico (0 : ℝ) 1)
    (hF : Continuous F) (hD : Continuous D)
    (he : (∫ α in Set.Ico (0:ℝ) 1, ‖F α - D α‖ ^ 2) ≤ A)
    (hd : (∫ α in S, ‖D α‖ ^ 2) ≤ B) :
    (∫ α in S, ‖F α‖ ^ 2) ≤ 2 * (A + B) := by
  let err (α : ℝ) := F α - D α
  have hJ' : S ⊆ Set.Icc (0 : ℝ) 1 := hJ.trans Set.Ico_subset_Icc_self
  have hS₁ : IntegrableOn (fun α => ‖F α‖ ^ (2 : ℕ)) S :=
    (hF.norm.pow _).integrableOn_Icc.mono_set hJ'
  have hS₂ : IntegrableOn (fun α => ‖D α‖ ^ (2 : ℕ)) S :=
    (hD.norm.pow _).integrableOn_Icc.mono_set hJ'
  have hJerr : IntegrableOn (fun α => ‖err α‖ ^ (2 : ℕ)) (Set.Ico (0 : ℝ) 1) :=
    ((hF.sub hD).norm.pow _).integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
  have hsErr : (∫ α in S, ‖err α‖ ^ (2 : ℕ)) ≤ A :=
    (setIntegral_mono_set hJerr (ae_of_all _ fun _ => sq_nonneg _) hJ.eventuallySubset).trans he
  calc
    _ ≤ ∫ α in S, 2 * (‖err α‖ ^ (2 : ℕ) + ‖D α‖ ^ (2 : ℕ)) := by
      refine setIntegral_mono_on hS₁ (((hJerr.mono_set hJ).add hS₂).const_mul _) hS fun α _ => ?_
      simpa only [err, sub_add_cancel] using norm_add_sq_le (err α) (D α)
    _ = 2 * ((∫ α in S, ‖err α‖ ^ (2 : ℕ)) + ∫ α in S, ‖D α‖ ^ (2 : ℕ)) := by
      rw [integral_const_mul, integral_add (hJerr.mono_set hJ) hS₂]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hsErr hd) (by norm_num)

theorem combine_shell_bounds {e p d z G L J T : ℝ}
    (he : 0 ≤ e) (hp : 0 ≤ p) (hd : 0 ≤ d) (hz : 0 ≤ z)
    (hG : 0 ≤ G) (hL : L ≤ J) (hJ : 0 ≤ J) :
    2 * (e * z * L + 4 * (p * z * G + d * z * J + d * z * J + T)) ≤
      (2 * e + 8 * p + 16 * d) * z * (G + J) + 8 * T := by
  linarith only [mul_le_mul_of_nonneg_left hL (mul_nonneg he hz),
    mul_nonneg (mul_nonneg he hz) hG, mul_nonneg (mul_nonneg hp hz) hJ,
    mul_nonneg (mul_nonneg hd hz) hG]

end

end WangDS.DoubleSieve5TypeI2Shell

end SourceDSCombine
