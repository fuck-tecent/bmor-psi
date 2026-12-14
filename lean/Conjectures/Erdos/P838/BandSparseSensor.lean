import Conjectures.Erdos.P838.BandSparse
import Conjectures.Erdos.P838.BandSummary
import Conjectures.Erdos.P838.BandSensors

noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos838


theorem BandData.exists_sparse_sensor {P S : Finset Pt} {step ell w : ℝ}
    (d : BandData P S step ell w) (X : Tree.State) (hs : X.s ⊆ S)
    {R : ℕ} (hR : 24 * (bandCount P step + 1) ≤ R) {η : ℝ} (hη : 0 < η)
    (hAtom : ∀ a ∈ X.s, X.μ a ≤ 1/4)
    (hSmall : ∀ r, Poset.comparableProb X.s (d.reversal r) X.μ ≤ η) :
    ∃ Z : Tree.Sensor X,
      Z.obs.card ≤ ((bandCount P step + 1)*R + 1)^2 ∧
      (∀ e ∈ Z.obs, ∀ a ∈ (Z.step e).s, Tree.posteriorGain X (Z.step e) a = -Real.log (Z.pr e)) ∧
      Tree.expectedGain Z ≤ Real.log (((bandCount P step + 1)*R + 1)^2 : ℕ) ∧
      1 / (16 * Real.sqrt η) ≤ (d.potential X.s : ℝ) - ∑ e ∈ Z.obs, Z.pr e * d.potential (Z.step e).s := by
  obtain ⟨f, hCard, hDrop⟩ := d.sparse_step hs X.law hR hη hAtom hSmall
  let B := Finset (Fin (bandCount P step + 1) × Fin R)
  let code : B → Tree.Event := fun b => (0, (Fintype.equivFin B b).val)
  have hc : Function.Injective code := by
    intro a b h
    exact (Fintype.equivFin B).injective (Fin.ext (congrArg Prod.snd h))
  let e := code ∘ f
  let Z := Tree.Sensor.ofMap X e
  let K := ((bandCount P step + 1)*R + 1)^2
  have hK : 0 < K := by
    unfold K
    positivity
  have hEq : Tree.mapObs X e = (X.s.image f).image code := by
    ext j
    rw [Tree.mem_mapObs, Finset.mem_image]
    constructor
    · rintro ⟨a,ha,hj⟩
      exact ⟨f a, mem_image_of_mem _ ha, hj⟩
    · rintro ⟨b,hb,hj⟩
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      exact ⟨a,ha,hj⟩
  have ho : (Tree.mapObs X e).card ≤ K := by
    rw [hEq]
    exact card_image_le.trans hCard
  refine ⟨Z,ho,fun o ho a ha => Tree.Sensor.ofMap_gain X e ho ha,
    Tree.Sensor.ofMap_expected_gain_le X e hK ho, ?_⟩
  have hF : ∀ a, Tree.fiber X.s e (e a) = Poset.profileFiber X.s f a := by
    intro a
    ext b
    rw [Tree.mem_fiber, Poset.mem_profileFiber]
    simp only [e, Function.comp_apply, hc.eq_iff]
  have hEx := Tree.Sensor.ofMap_expectation X e (fun T => (d.potential T : ℝ))
  have hD : (∑ a ∈ X.s, X.μ a * ((d.potential X.s : ℝ) - d.potential (Poset.profileFiber X.s f a))) =
      (d.potential X.s : ℝ) - ∑ a ∈ X.s, X.μ a * d.potential (Tree.fiber X.s e (e a)) := by
    simp_rw [hF, mul_sub, sum_sub_distrib]
    rw [← sum_mul, X.law.total, one_mul]
  rw [hD, ← hEx] at hDrop
  exact hDrop

theorem BandData.potential_le {P S s : Finset Pt} {step ell w : ℝ}
    (d : BandData P S step ell w) (hs : s ⊆ S) :
    d.potential s ≤ bandCount P step * bandHeightBound step ell w := by
  have h : ∀ r : Fin (bandCount P step),
      Poset.cliqueHeight s (d.bandPair r) ≤ bandHeightBound step ell w := by
    intro r
    apply Finset.sup_le
    intro T hT
    have ⟨hTS,hPair⟩ := Poset.mem_chains.mp hT
    refine d.height_bound (hTS.trans hs) r.isLt (fun a ha b hb hab => ?_)
    apply (d.bandPair_event_iff r (hs (hTS ha)) (hs (hTS hb)) hab).mp
    exact (hPair ha hb (ne_of_apply_ne x hab.ne)).elim id (d.bandPair_symm r)
  unfold BandData.potential Poset.bandPotential
  calc
    _ ≤ ∑ _ : Fin (bandCount P step), bandHeightBound step ell w :=
      sum_le_sum (fun r _ => h r)
    _ = _ := by simp

end Erdos838
