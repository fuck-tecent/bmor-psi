import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Q20Streams
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Q20Word
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.CellCheck

/-! For order one, even the earliest node exceeds the last possible
atom. Compute the two scalar moments just once and broadcast them to all
four phases. Uses Even4AP of 1t1b5i7, Taskdb224990207d55f40b279c8c,
commit 97e63d23f, and the packed arithmetic of wanyank,
Task0ad539d62a93ecfbfe274a9d, commit be18a54a4, both under Apache-2.0. -/

namespace QuadAP.Q20First

open Finset Even4AP Even4AP.GroupEven Even4AP.SignedRowsEven QuadAP.Q20Word
open Even4AP.PackedPowerEven Even4AP.NodeMomentsEven
open PrimePowerAP.WordOps PrimePowerAP.MomentWords PrimePowerAP.JointMoments
open PrimePowerAP.ClassProduct

def special {q : ℕ} (F : Family20 q) (c : ℕ) {α : Type} (next : (ℕ → Bool → ℕ) → α) : α :=
  force ((F.rows 0).data c) fun x =>
  Q20Three.read3 (width q) (baseLength q) x fun hits₀ wt₀ =>
  force (ones (4*width q) (N q)) fun one =>
  force (one * (baseBin q * hits₀ + wt₀)) fun lo =>
  force (one * ((baseBin q + 1) * hits₀ + wt₀)) fun hi =>
  next fun p u =>
    if p < 4 then (if u then hi else lo)
    else Q20Row.word F c (J0 q + p) (N q - 1) 0 u

private theorem support {q : ℕ} (hm : Good20 q) :
    baseLength q ≤ span q 1 ∧ baseBin q + baseLength q ≤ J0 q := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem stop (f : ℕ → ℕ) {b j : ℕ} (h : b ≤ j) (hf : ∀ i, b ≤ i → f i = 0) (o : ℕ) :
    moment o f j = moment o f b := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  have hz : (∑ i ∈ range d, (o+(b+i))*f (b+i)) = 0 := by
    apply sum_eq_zero
    intro i _
    rw [hf _ (Nat.le_add_right _ _), mul_zero]
  unfold moment
  rw [sum_range_add, hz, add_zero]

theorem one_word {q c p : ℕ} (hm : Good20 q) (hc : c < size q) (hp : p < 4)
    (F : Family20 q) (u : Bool) :
    Q20Row.word F c (J0 q + p) (N q - 1) 0 u =
      ones (4*width q) (N q) * lowMoment (width q) (baseLength q)
        (offset20 q 1 u) ((F.rows 0).data c) := by
  obtain ⟨hn,hd,_,he,ht⟩ := Q20Word.dimensions hm
  obtain ⟨fw,wf,_,cap,_⟩ := dimensions20 hm (show 1 ≤ 7 by decide) u
  obtain ⟨hs,hb⟩ := support hm
  have cut : J0 q + p + 4*(N q - 1) ≤ nodeBin q (cellCount q) + 1 := by omega
  rw [Q20Row.word_eq hm hc cut (by omega), Nat.sub_add_cancel hn,
    constant_eq _ _ _ (by omega)]
  refine pack_congr _ _ ?_
  intro i _
  have he₀ : Q20Row.edge q 0 u = baseBin q := by cases u <;> simp [Q20Row.edge]
  rw [Q20Row.row_eq hm hc, he₀, Even4AP.ClassProductEven.lanes20 hm (F.rows 0) (F.scalar 0) hc]
  have fit := Q20Row.fits hm hc F 0
  rw [show (0 : Fin 7).val+1 = 1 by rfl] at fit ⊢
  rw [lowMoment_eq fw wf hs cap _ _ fit]
  have l : baseLength q ≤ J0 q+p+4*i-baseBin q := by omega
  exact stop (CP20 q 1 c).coeff l (fun _ hi => base_vanish20 hm hc hi) (offset20 q 1 u)

theorem special_eq {q c : ℕ} (hm : Good20 q) (hc : c < size q) (F : Family20 q)
    {α : Type} (next : (ℕ → Bool → ℕ) → α) :
    special F c next = next (fun p u => Q20Row.word F c (J0 q + p) (N q - 1) 0 u) := by
  have conv {β : Type} (tail : ℕ → ℕ → β) :
      Q20Three.read3 (width q) (baseLength q) ((F.rows 0).data c) tail =
        withStats (width q) (baseLength q) ((F.rows 0).data c) tail := by
    obtain ⟨fw,wf,_,cap,_⟩ := dimensions20 hm (show 1 ≤ 7 by decide) false
    rw [Even4AP.ClassProductEven.lanes20 hm (F.rows 0) (F.scalar 0) hc]
    exact Q20Three.agree fw wf (support hm).1 cap _ (Q20Row.fits hm hc F 0) _
  rw [special, force_eq, conv, withStats_eq, force_eq, force_eq, force_eq]
  apply congrArg next
  funext p u
  by_cases hp : p < 4
  · rw [ite_eq_left hp, one_word hm hc hp F, low_eq]
    cases u <;> simp [offset20, PrimePowerAP.NodeMoments.beta]
  · rw [ite_eq_right hp]

end QuadAP.Q20First
