import Conjectures.Erdos.P838.TreePotential

/- Use conditional averages to choose a single reference path. All old
thresholds, all subsets of bands and all earlier tests are retained along it. -/
noncomputable section
open Finset
open scoped Classical
namespace Erdos838.Tree

variable {C : Setup} {X : State} {a : Trace}

lemma Sensor.choose (Z : Sensor X) (f : Event → ℝ) : ∃ o ∈ Z.obs, f o ≤ Z.E f := by
  obtain ⟨o,ho,hm⟩ := Z.obs.exists_min_image f Z.law.nonempty
  exact ⟨o,ho,(Z.E_const (f o)).symm.trans_le (Z.E_mon hm)⟩

namespace Ready

lemma passive_step (h : Ready C X a) (Z : Sensor X)
    (hp : ∀ o ∈ Z.obs, ∀ i ∈ (Z.step o).s, 0 ≤ posteriorGain X (Z.step o) i)
    (ht : Z.E (fun o => C.d.timePot C.m C.τ (a.t+1) (Z.step o)) ≤ C.d.timePot C.m C.τ a.t X)
    (he : Z.E (fun o => C.d.extraPot C.m C.τ C.κ (Z.step o)) +
      expectedGain Z ≤ C.d.extraPot C.m C.τ C.κ X) :
    ∃ (Y : State) (b : Trace), b.t = a.t+1 ∧ Ready C Y b ∧ b.bound C Y ≤ a.bound C X + C.loss := by
  have hv := (h.adjusted_idle Z).trans (le_add_of_nonneg_right C.loss_nonneg)
  have hh := Trace.bound_le (b := a.idle) rfl ht (a.left_idle he) (a.moment_idle C Z) hv
  obtain ⟨o,ho,hle⟩ := Z.choose (fun o => a.idle.bound C (Z.step o))
  exact ⟨_,_,rfl,h.idle (Z.smaller o ho) (hp o ho),hle.trans hh⟩

lemma trial_step (h : Ready C X a) (ht : a.t ≤ C.T) {Z : Sensor X} {r : ℕ}
    {A : Plan X} {F : Finset CutBit} (t : Trial C Z r A F)
    (hc : C.τ / 4 ≤ X.avg A.charge) (he : expectedGain Z ≤ X.avg A.charge + C.κ*X.avg A.charge) :
    ∃ (Y : State) (b : Trace), b.t = a.t+1 ∧ Ready C Y b ∧ b.bound C Y ≤ a.bound C X + C.loss := by
  obtain ⟨htime,hextra⟩ := C.d.dense_progress Z C.m C.sm.dense C.sm.tol.le a.t A.charge t.paid hc he
  have hh := Trace.bound_le (b := a.push C A r F) rfl htime (a.left_push t hextra)
    (Trace.moment_push h t) (h.adjusted_push t ht)
  obtain ⟨o,ho,hle⟩ := Z.choose (fun o => (a.push C A r F).bound C (Z.step o))
  exact ⟨_,_,rfl,h.push t ho,hle.trans hh⟩

lemma dense_step (h : Ready C X a) (ht : a.t ≤ C.T) (r : Fin (bandCount C.P C.step))
    (hAtom : ∀ i ∈ X.s, X.μ i ≤ ((C.m:ℝ)^2)⁻¹)
    (hr : C.τ ≤ Poset.comparableProb X.s (C.d.reversal r) X.μ) :
    ∃ (Y : State) (b : Trace), b.t = a.t+1 ∧ Ready C Y b ∧ b.bound C Y ≤ a.bound C X + C.loss := by
  let u := C.d.rank r
  let v := C.d.rank (r.val+1)
  have hu : Set.InjOn u (X.s : Set Pt) := (C.d.rank_injOn r.isLt.le).mono h.sub
  have hv : Set.InjOn v (X.s : Set Pt) := (C.d.rank_injOn r.isLt).mono h.sub
  have hH : ∀ G ∈ Poset.chains X.s (Poset.reversal u v), G.card ≤ C.H := by
    intro G hG
    obtain ⟨hs,he⟩ := Poset.mem_chains.mp hG
    exact C.rel_bound (mem_range.mpr r.isLt) (hs.trans h.sub) he
  obtain ⟨k,hk,hm,D,hcost,hex⟩ := C.dense X u v hu hv hH (by simpa using hAtom) hr
  have hh := Poset.DenseTest.labelOrder_height (m := k) X.law hu hv hH
  let Z := D.sensor C.H hh
  obtain ⟨F,hF,hb,hsep,hcard⟩ := C.d.exists_cellBits h.sub X.law r.isLt hk
  have t : Trial C Z r D.plan F := by
    refine ⟨mem_range.mpr r.isLt,fun i hi j hj =>
      C.d.cellOrder_reversal h.sub X.law r k hi hj,?_,
      fun _ ho _ hi => D.charge_le hh ho hi,hF.trans (Nat.mul_le_mul_left _ hm),
      hb,hsep,hcard.trans (Nat.pow_le_pow_left hm _),D.calibrated hh⟩
    intro o ho i hi j hj hrel
    exact hrel.elim (D.sensor_same_cell hh ho hi hj)
      (fun he => (D.sensor_same_cell hh ho hj hi he).symm)
  refine h.trial_step ht t (hcost.trans_eq D.charge_avg.symm) ?_
  have he : expectedGain Z = X.avg D.plan.charge + D.supplementEntropy C.H := D.gain_exact hh
  rw [he,D.charge_avg]
  exact add_le_add_right hex _

lemma step (h : Ready C X a) (ht : a.t ≤ C.T) :
    ∃ (Y : State) (b : Trace), b.t = a.t+1 ∧ Ready C Y b ∧ b.bound C Y ≤ a.bound C X + C.loss := by
  by_cases he : (∀ i ∈ X.s, X.μ i ≤ ((C.m:ℝ)^2)⁻¹) →
      ∀ r, Poset.comparableProb X.s (C.d.reversal r) X.μ ≤ C.τ
  · obtain ⟨Z,hp,ht',he'⟩ :=
      C.d.nondense_progress X h.sub C.sm.grid C.sm.dense C.sm.tol.le a.t he
    exact h.passive_step Z hp ht' he'
  · push Not at he
    obtain ⟨hAtom,r,hr⟩ := he
    exact h.dense_step ht r hAtom hr.le

lemma walk (h : Ready C X a) (n : ℕ) (ht : a.t+n ≤ C.T) :
    ∃ (Y : State) (b : Trace), b.t = a.t+n ∧ Ready C Y b ∧ b.bound C Y ≤ a.bound C X + n*C.loss := by
  induction n with
  | zero => exact ⟨X,a,rfl,h,by simp⟩
  | succ n ih =>
    obtain ⟨Y,b,hb,hY,hle⟩ := ih (by omega)
    obtain ⟨W,c,hc,hW,hc'⟩ := hY.step (by omega)
    refine ⟨W,c,by omega,hW,hc'.trans ?_⟩
    rw [Nat.cast_succ,add_mul,one_mul,←add_assoc]
    exact add_le_add_left hle _

end Ready
end Erdos838.Tree
