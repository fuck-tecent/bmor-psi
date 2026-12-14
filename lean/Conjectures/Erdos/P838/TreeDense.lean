import Conjectures.Erdos.P838.TreeVariance
import Conjectures.Erdos.P838.PosetSensor
import Conjectures.Erdos.P838.BandSensors

noncomputable section
open Finset
open scoped Classical
namespace Erdos838

namespace Tree
variable {X : State}

def Plan.charge (A : Plan X) (i : Pt) := -Real.log (A.a (A.f i))

lemma Plan.charge_nonneg (A : Plan X) {i : Pt} (hi : i ∈ X.s) : 0 ≤ A.charge i :=
  neg_nonneg.mpr (Real.log_nonpos (A.positive (A.mem hi)).le (A.opt.feasible.le_one (A.mem hi)))

lemma Sensor.gain_eq (Z : Sensor X) :
    expectedGain Z = Z.E (fun o => (Z.step o).avg
      (fun i => Real.log ((Z.step o).μ i / X.μ i))) := by
  apply sum_congr rfl
  intro o ho
  congr 1
  apply sum_congr rfl
  intro i hi
  dsimp only
  rw [posteriorGain,Real.log_div ((Z.step o).law.pos i hi).ne'
    (X.law.pos i (Z.smaller _ ho hi)).ne']

end Tree

namespace Poset.DenseTest
open Erdos838.Tree

variable {X : State} {u v : Pt → ℝ} {m H : ℕ}
    (D : DenseTest X.s X.μ u v m)
    (hh : ∀ C ∈ Poset.chains X.s (labelOrder X.s X.μ u v m), C.card ≤ H)

def plan (D : DenseTest X.s X.μ u v m) : Plan X where
  f := cellAt X.s X.μ u v m
  a := D.cellWeight
  q := D.cellChain
  opt := D.cellLaw

lemma charge_avg : X.avg D.plan.charge = D.cellCost := by
  let b := cellAt X.s X.μ u v m
  have he : @Finset.image Pt (ℕ × ℕ) (Classical.decEq _) b X.s = cellSet X.s X.μ u v m := by
    unfold cellSet
    ext j
    simp [b]
  rw [cellCost,←he,cost_pushLaw]
  rfl

lemma charge_le {o : Event} (ho : o ∈ (D.sensor H hh).obs)
    {i : Pt} (hi : i ∈ ((D.sensor H hh).step o).s) :
    D.plan.charge i ≤ posteriorGain X ((D.sensor H hh).step o) i := by
  have h := D.sensor_logGain_ge hh ho hi
  rw [Real.log_div (((D.sensor H hh).step o).law.pos i hi).ne'
    (X.law.pos i ((D.sensor H hh).smaller o ho hi)).ne'] at h
  exact h

lemma gain_exact :
    expectedGain (D.sensor H hh) = X.avg D.plan.charge + D.supplementEntropy H := by
  rw [Sensor.gain_eq,D.charge_avg]
  exact D.sensor_expected_logGain hh

lemma obs_mean (f : Pt → ℝ) {o : Event} (ho : o ∈ (D.sensor H hh).obs) :
    (D.sensor H hh).pr o * ((D.sensor H hh).step o).avg f =
      ∑ i ∈ X.s, X.μ i * D.likelihood o i * f i := by
  let Z := D.sensor H hh
  change Z.pr o * (Z.step o).avg f = _
  have hs : (Z.step o).s ⊆ X.s := Z.smaller o ho
  have he (i : Pt) (hi : i ∈ X.s) (hn : i ∉ (Z.step o).s) :
      X.μ i * D.likelihood o i * f i = 0 := by
    have hn' : ¬ 0 < D.likelihood o i := fun h => hn ((D.sensor_support hh ho).mpr ⟨hi,h⟩)
    rw [le_antisymm (le_of_not_gt hn') (D.likelihood_nonneg o hi),mul_zero,zero_mul]
  rw [←sum_subset hs he,State.avg,mul_sum]
  apply sum_congr rfl
  intro i _
  have hμ : (Z.step o).μ i = X.μ i * D.likelihood o i / Z.pr o :=
    bayesSensor_posterior _ _ ho i
  rw [hμ,←mul_assoc,mul_div_cancel₀ _ (Z.law.pos o ho).ne']

lemma calibrated : D.plan.Calibrated (D.sensor H hh) := by
  refine ⟨?_,D.sensor_mean_Y hh,?_⟩
  · intro o ho
    obtain ⟨k,hk,e,_,he⟩ := D.mem_rawEvents.mp (mem_filter.mp ho).1
    rw [←he]
    exact ⟨(D.atomMid_unit hk).1,(D.atomMid_unit hk).2.le⟩
  · intro f
    let Z := D.sensor H hh
    have he (o : Event) (ho : o ∈ Z.obs) :
        Z.pr o * ((Z.step o).avg f * o.1) =
          ∑ i ∈ X.s, X.μ i * f i * (D.likelihood o i * o.1) := by
      rw [←mul_assoc,D.obs_mean hh f ho,sum_mul]
      apply sum_congr rfl
      intro i _
      ring
    rw [Sensor.E,sum_congr rfl he,sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [←mul_sum,D.sensor_condMean_Y hh hi,mul_assoc]
    rfl

end Poset.DenseTest
end Erdos838
