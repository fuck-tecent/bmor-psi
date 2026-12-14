import Conjectures.Tfc.Tf052.Value
import Conjectures.Tfc.Tf052.CompactDiag

noncomputable section
open MeasureTheory Set Filter Topology TfcTf000 TfcTf000.AlphaZero TfcTf000.CriticalProfile
open Tf051Proof
open Tf042Selection.Selection033 (maxer maxer_iff bounded_global)
namespace TF52
variable {N : ℕ} {p : ℝ} {t : ℕ → ℝ} {f : ℕ → Profile N} {g h : Profile N}

private theorem recoverCritical {κ : ℝ} (hn : 1 ≤ N) (hp : 1 < p)
    (hm : maxer κ (2/p) h) (hg : Partial p f g) (he : criticalForm h ≤ criticalForm g) :
    maxer κ (2/p) g ∧ criticalForm g = criticalForm h := by
  have hw := ((maxer_iff hn hp κ).mp hm).1
  have hb : Tf042Selection.Selection033.Base p g := ⟨hg.nn,hg.lm,hg.l2,hg.unit,hg.near⟩
  have raw := hb.raw hp
  have hi := raw.compare hn hp hw
  rw [hg.unit,div_one,Real.log_one] at hi
  have hmass : localLq (2/p) g = 1 := by
    apply le_antisymm hg.mass_le
    by_contra! hlt
    have hl := Real.log_neg raw.mass_pos hlt
    have hn' : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hn)
    have hpos := div_pos (sub_pos.mpr (mul_neg_of_pos_of_neg (zero_lt_one.trans hp) hl))
      (mul_pos hn' (sub_pos.mpr hp))
    linarith only [he,hi,hpos]
  rw [hmass,Real.log_one,mul_zero,sub_zero,zero_div,add_zero] at hi
  have eq := le_antisymm hi he
  have hw' : IsGlobalMaximizer N (2/p) g := by
    refine ⟨⟨hg.nn,hg.lm,hg.l2,hmass,hg.unit⟩,hg.near,?_⟩
    intro v hv
    have hc := hw.2.2 v hv
    rwa [extendedEnergy_eq_coe hg.near,eq,←extendedEnergy_eq_coe hw.2.1]
  exact ⟨(maxer_iff hn hp κ).mpr ⟨hw',bounded_global hn hp hw' hg.rad⟩,eq⟩

theorem compact (hn : 2 ≤ N) (hp : 1 < p) (hu : p < 2)
    (ht : ∀ i,0 ≤ t i) (tt : Tendsto t atTop (𝓝 0)) (hf : ∀ i,Champion p (t i) (f i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : Profile N, maxer (Dot042.offset N) (2/p) g ∧
      Tendsto (fun i=>massL2 (f (φ i)-g)) atTop (𝓝 0) ∧
      (∀ᵐ x ∂volume,Tendsto (fun i=>f (φ i) x) atTop (𝓝 (g x))) ∧
      Tendsto (fun i=>J (t (φ i)) (f (φ i))) atTop (𝓝 (criticalForm g)) := by
  obtain ⟨h,hm⟩ := hasMaxer hn hp hu
  obtain ⟨tj,te⟩ := value hn hp hu ht tt hf hm
  obtain ⟨φ,hφ,g,hg,he⟩ := extractCritical hn hp hu hf te
  obtain ⟨hmg,eq⟩ := recoverCritical (by omega) hp hm hg he
  rw [←eq] at tj
  exact ⟨φ,hφ,g,hmg,hg.sq,hg.point,tj.comp hφ.tendsto_atTop⟩
end TF52
