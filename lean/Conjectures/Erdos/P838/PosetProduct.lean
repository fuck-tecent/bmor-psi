import Conjectures.Erdos.P838.PosetCorrection

noncomputable section
open Finset
open scoped Classical BigOperators

namespace Erdos838.Poset

variable {α β : Type*} [Fintype β] [DecidableEq β]

def productWeight (w : β → α → ℝ) (g : β → α) : ℝ := ∏ i, w i (g i)

theorem productWeight_nonneg {T : β → Finset α} {w : β → α → ℝ}
    (hw : ∀ i j, j ∈ T i → 0 ≤ w i j) {g : β → α} (hg : g ∈ Fintype.piFinset T) :
    0 ≤ productWeight w g :=
  Finset.prod_nonneg fun i _ => hw i (g i) ((Fintype.mem_piFinset.mp hg) i)

theorem sum_productWeight {T : β → Finset α} {w : β → α → ℝ}
    (h : ∀ i, ∑ j ∈ T i, w i j = 1) : ∑ g ∈ Fintype.piFinset T, productWeight w g = 1 := by
  unfold productWeight
  rw [← Finset.prod_univ_sum]
  simp [h]

theorem productWeight_marginal {T : β → Finset α} {w : β → α → ℝ}
    (h : ∀ i, ∑ j ∈ T i, w i j = 1) (i : β) (f : α → ℝ) :
    ∑ g ∈ Fintype.piFinset T, productWeight w g * f (g i) = ∑ j ∈ T i, w i j * f j := by
  let v := Function.update w i (fun j => w i j * f j)
  have hv (g : β → α) : productWeight v g = productWeight w g * f (g i) := by
    have hEq : ∏ k ∈ (Finset.univ : Finset β).erase i, v k (g k) =
        ∏ k ∈ Finset.univ.erase i, w k (g k) := by
      refine Finset.prod_congr rfl fun k hk => ?_
      simp [v, (Finset.mem_erase.mp hk).1]
    unfold productWeight
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), hEq, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    simp [v, mul_assoc]
  calc
    _ = ∑ g ∈ Fintype.piFinset T, productWeight v g := Finset.sum_congr rfl fun g _ => (hv g).symm
    _ = ∏ k : β, ∑ j ∈ T k, v k j := (Finset.prod_univ_sum T _).symm
    _ = _ := by
      rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
      have hEq : ∏ k ∈ (Finset.univ : Finset β).erase i, ∑ j ∈ T k, v k j = 1 := by
        apply Finset.prod_eq_one
        intro k hk
        simp [v, (Finset.mem_erase.mp hk).1, h]
      simp [hEq, v]

end Erdos838.Poset
