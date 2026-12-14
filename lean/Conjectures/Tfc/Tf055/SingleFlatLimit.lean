import Conjectures.Tfc.Tf055.PackMomentPass
import Conjectures.Tfc.Tf055.PackForceLimit
import Conjectures.Tfc.Tf055.PackForceEq

-- Conjectures.Tfc.Tf055.FlatLimit
section UnitConjecturesTfcTf055FlatLimit
open MeasureTheory TfcTf000 Tf051Proof Filter Topology
open scoped BoundedContinuousFunction
namespace TF55
variable {N : ℕ} {p t : ℝ} {f : Profile N} {ι : Type} [TopologicalSpace ι]
  {E : Readout N ι} {U : Submodule ℝ (Bundle ι)} {w : Bundle ι}

private theorem flatSeq (hw : w ∈ U.topologicalClosure) (hb : ‖w.1.2.2‖ < 1/2) :
    ∃ a : ℕ → Bundle ι, (∀ i, a i ∈ U) ∧ Tendsto a atTop (𝓝 w) ∧
      (∀ i, ‖(a i).1.2.2‖ ≤ 2) ∧ ∃ C : ℝ, ∀ i, ‖(a i).2.2‖ ≤ C := by
  obtain ⟨v,hv,tv⟩ := mem_closure_iff_seq_limit.mp (show w ∈ closure (U : Set _) from hw)
  have h := tv.fst_nhds.snd_nhds.snd_nhds.norm.eventually_lt_const (show ‖w.1.2.2‖ < 2 by linarith)
  have k := tv.snd_nhds.snd_nhds.norm.eventually_lt_const
    (show ‖w.2.2‖ < ‖w.2.2‖+1 by linarith)
  obtain ⟨n,e⟩ := eventually_atTop.mp (h.and k)
  exact ⟨fun i => v (i+n),fun i => hv _,tv.comp (tendsto_add_atTop_nat n),
    fun i => (e _ (Nat.le_add_left n i)).1.le,_,fun i => (e _ (Nat.le_add_left n i)).2.le⟩

private theorem flatRead (hE : GoodRead E) {z : ℕ → ι →ᵇ ℝ} {v : ι →ᵇ ℝ}
    (hz : Tendsto z atTop (𝓝 v)) :
    ∀ᵐ x ∂volume,Tendsto (fun i => E (z i) x) atTop (𝓝 (E v x)) := by
  filter_upwards with x
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [Metric.tendsto_nhds.mp hz ε he] with i hi
  rw [Real.dist_eq,← Pi.sub_apply,← map_sub]
  exact (hE _ _).trans_lt (by rwa [dist_eq_norm] at hi)

set_option maxHeartbeats 900000 in
theorem flatLimit (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2) (ht : 0 < t)
    (hf : Champion p t f) (hE : GoodRead E)
    (hl : ∀ u ∈ U, Lin p t f E u) (hz : ∀ u ∈ U, u.1.1 = 0 ∧ u.1.2.1 = 0)
    (hw : w ∈ U.topologicalClosure) (hb : ‖w.1.2.2‖ < 1/2)
    (h1 : ∀ᵐ x ∂volume, E w.2.2.1 x = E w.1.2.2 x^2)
    (h2 : ∀ᵐ x ∂volume, E w.2.2.2.1 x = (1+E w.1.2.2 x)^(2/p)-1-(2/p)*E w.1.2.2 x)
    (h3 : ∀ᵐ x ∂volume, E w.2.2.2.2.1 x = (1+E w.1.2.2 x)^2*Real.log (1+E w.1.2.2 x)-E w.1.2.2 x)
    (h4 : ∀ᵐ x ∂volume, E w.2.2.2.2.2 x = rem4 (2/p) t (coef N p t) ((2/p)/(2*(2-2/p)))
      (f x^(2-2/p)) (f x^(2-2/p)*Real.log (f x)) 0 0 (E w.1.2.2 x)) :
    ∃ g : Profile N, Base p g ∧ localLq (2/p) g = 1 ∧ Proper t g ∧ J t g = J t f ∧
      entropy g = entropy f+w.2.1 := by
  obtain ⟨a,ha,ta,ba,C,bc⟩ := flatSeq hw hb
  let g := fun x => f x*(1+E w.1.2.2 x)
  let d := fun i => delta f E (a i)
  have l (i) := hl (a i) (ha i)
  have md (i) : AEStronglyMeasurable (d i) volume := (l i).dom.l2.aestronglyMeasurable
  have td : ∀ᵐ x ∂volume,Tendsto (fun i => d i x) atTop (𝓝 ((g-f) x)) := by
    filter_upwards [flatRead hE ta.fst_nhds.snd_nhds.snd_nhds] with x hx
    rw [show (g-f) x = f x*E w.1.2.2 x by rw [Pi.sub_apply]; unfold g; ring]
    exact hx.const_mul _
  have mg : AEStronglyMeasurable g volume := by
    have m := aestronglyMeasurable_of_tendsto_ae atTop md td
    simpa only [sub_add_cancel] using m.add hf.l2.aestronglyMeasurable
  have bd (i) : ∀ᵐ x ∂volume, |d i x| ≤ 2*f x := by
    filter_upwards [hf.nn] with x hx
    rw [show d i x = f x*E (a i).1.2.2 x from rfl,abs_mul,abs_of_nonneg hx,mul_comm]
    exact mul_le_mul_of_nonneg_right ((hE _ _).trans (ba i)) hx
  have tr := ta.snd_nhds.snd_nhds
  have cb (i) : ‖(a i).2.2.2‖ ≤ C := (norm_snd_le _).trans (bc i)
  have cc (i) : ‖(a i).2.2.2.2‖ ≤ C := (norm_snd_le _).trans (cb i)
  have b {z : ι →ᵇ ℝ} (h : ‖z‖ ≤ C) : ∀ᵐ x ∂volume, |E z x| ≤ C :=
    Eventually.of_forall fun x => (hE z x).trans h
  obtain ⟨e1,e2,e3⟩ := momentPass (g := g) hn hp hu ht hf td
    (flatRead hE tr.fst_nhds) (flatRead hE tr.snd_nhds.fst_nhds)
    (flatRead hE tr.snd_nhds.snd_nhds.fst_nhds) md (fun i => (l i).meas.1)
    (fun i => (l i).meas.2.1) (fun i => (l i).meas.2.2.1) bd
    (fun i => b ((norm_fst_le _).trans (bc i)))
    (fun i => b ((norm_fst_le _).trans (cb i)))
    (fun i => b ((norm_fst_le _).trans (cc i)))
    ta.snd_nhds.fst_nhds (fun i => (l i).e1) (fun i => (l i).e2) (fun i => (l i).e3)
  have bz : ∀ᵐ x ∂volume, |E w.1.2.2 x| ≤ 1/2 :=
    Eventually.of_forall fun x => (hE _ x).trans hb.le
  have eg : ∀ᵐ x ∂volume, g x=f x*(1+E w.1.2.2 x) := Eventually.of_forall fun _ => rfl
  obtain ⟨g2,g1,gs,gt⟩ := momentBack hn hp hu ht hf mg eg bz h1 h2 h3 e1 e2 e3
  have eq (i) : Forced p t 0 0 f (d i) (E (a i).2.2.2.2.2) := by
    have h := (l i).eq
    rw [(hz _ (ha i)).1,(hz _ (ha i)).2] at h
    exact h
  obtain ⟨bg,mg',jg⟩ := forceLimit (g := g) hn hp hu ht hf (fun i => (l i).dom)
    bd eq (fun i => b ((norm_snd_le _).trans (cc i))) (fun i => (l i).meas.2.2.2)
    td (flatRead hE tr.snd_nhds.snd_nhds.snd_nhds) bz eg h4 mg g2 g1 gt
  have win := hf.win g (bg.raw hp) gt
  rw [bg.objective_unit mg'] at win
  exact ⟨g,bg,mg',gt,le_antisymm win jg,gs⟩

end TF55
end UnitConjecturesTfcTf055FlatLimit
