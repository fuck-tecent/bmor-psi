import Mathlib
open Finset MeasureTheory
open scoped ComplexConjugate
namespace ConcentratedPairedLoss
noncomputable section

lemma partition {α : Type*} [DecidableEq α] (s : Finset α) (p : Finset (α × α))
    (sign val : α → ℝ) (E : α × α → ℝ) (H : α → ℝ)
    (hu : ∀ v ∈ p, ∀ w ∈ p, v.1=w.1 ∨ v.2=w.2 → v=w)
    (hm : ∀ v ∈ p, v.1∈s ∧ v.2∈s ∧ sign v.1=1 ∧ sign v.2=(-1))
    (hp : ∀ v ∈ p, -(E v) ≤ val v.1-val v.2)
    (hr : ∀ i ∈ s, -(H i) ≤ sign i*val i) :
    -((∑ v ∈ p, E v) + ∑ i ∈ (s \ p.image Prod.fst) \ p.image Prod.snd, H i) ≤
      ∑ i ∈ s, sign i*val i := by
  classical
  let f := fun i => sign i*val i
  have hsub : p.image Prod.fst ⊆ s := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact (hm v hv).1
  have hsub' : p.image Prod.snd ⊆ s \ p.image Prod.fst := by
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    refine mem_sdiff.mpr ⟨(hm v hv).2.1,?_⟩
    intro hin
    obtain ⟨w,hw,heq⟩ := mem_image.mp hin
    have h1 := (hm w hw).2.2.1
    rw [heq] at h1
    linarith [(hm v hv).2.2.2]
  have hfst : (∑ i ∈ p.image Prod.fst, f i) = ∑ v ∈ p, val v.1 := by
    rw [sum_image (fun v hv w hw heq => hu v hv w hw (Or.inl heq))]
    exact sum_congr rfl fun v hv => by simp [f,(hm v hv).2.2.1]
  have hsnd : (∑ i ∈ p.image Prod.snd, f i) = -(∑ v ∈ p, val v.2) := by
    rw [sum_image (fun v hv w hw heq => hu v hv w hw (Or.inr heq)), ← sum_neg_distrib]
    exact sum_congr rfl fun v hv => by simp [f,(hm v hv).2.2.2]
  have hparts := sum_sdiff (f:=f) hsub
  have hparts' := sum_sdiff (f:=f) hsub'
  rw [hfst] at hparts
  rw [hsnd] at hparts'
  have h1 := sum_le_sum hp
  have h2 := sum_le_sum (s:=(s \ p.image Prod.fst) \ p.image Prod.snd)
    (fun i hi => hr i (mem_sdiff.mp (mem_sdiff.mp hi).1).1)
  simp only [sum_neg_distrib,sum_sub_distrib] at h1 h2
  change _ ≤ ∑ i ∈ s, f i
  change _ ≤ ∑ i ∈ _, f i at h2
  linarith

end
end ConcentratedPairedLoss

