import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Q20Pad
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Q20First
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Q20Streams

/-!
Reuse one set of cumulative statistics per order and residue for all four phases
of both strict cuts. Adapted from the class gates of 1t1b5i7,
Taskdb224990207d55f40b279c8c, commit 97e63d23f, and wanyank,
Task0ad539d62a93ecfbfe274a9d, commit be18a54a4, under Apache-2.0.
-/

namespace QuadAP.Q20Joint

open Even4AP Even4AP.GroupEven Even4AP.SignedRowsEven QuadAP.Q20Word
open QuadAP.Q20Pad QuadAP.Q20Streams PrimePowerAP.WordOps PrimePowerAP.ClassProduct

private theorem depth_ok (q : ℕ) : N q + 2 ≤ 2^20 := by
  unfold N
  split_ifs <;> decide

def single {q : ℕ} (F : Family20 q) (c : ℕ) (m : Fin 7) {α : Type}
    (next : (ℕ → Bool → ℕ) → α) : α :=
  force (input F c m) fun x =>
  streams (width q) (Q20Row.depthFor (N q + 2)) (N q + 2) (start q m) (origin q m) x
    fun counts moments =>
  next fun p u =>
    if p < 4 then
      emit (4*width q) (N q) counts moments (p + if u then m.val else 0)
        (if u then m.val+1 else 0)
    else Q20Row.word F c (J0 q + p) (N q - 1) m u

theorem single_eq {q c : ℕ} (hm : Good20 q) (hc : c < size q)
    (F : Family20 q) (m : Fin 7) {α : Type} (next : (ℕ → Bool → ℕ) → α) :
    single F c m next = next (fun p u => Q20Row.word F c (J0 q + p) (N q - 1) m u) := by
  obtain ⟨fw, wf, ho, lim, cap⟩ := limits hm m
  have fits := fit hm hc F m
  rw [single, force_eq, input_eq hm hc, streams_eq fw wf (by omega) lim cap
    (Q20Row.depthFor_bound (depth_ok q)) _ fits]
  apply congrArg next
  funext p u
  by_cases hp : p < 4
  · rw [ite_eq_left hp]
    obtain ⟨hn, hd, _, he, ht⟩ := dimensions hm
    have ht' : J0 q + p + 4 * (N q - 1) ≤ nodeBin q (cellCount q) + 1 := by omega
    have hbonus : origin q m + (if u then m.val+1 else 0) ≤ 2^25 := by split <;> omega
    have hshift : p + (if u then m.val else 0) < 12 := by split <;> omega
    rw [emit_eq fw wf hbonus lim cap hshift _ fits, Q20Row.word_eq hm hc ht' (by omega),
      show N q - 1 + 1 = N q by omega]
    exact pack_congr _ _ fun i _ => (Q20Pad.row_eq hm hc m p i u).symm
  · rw [ite_eq_right hp]

noncomputable def run {q : ℕ} (F : Family20 q) (c : ℕ) {α : Type}
    (next : (ℕ → Bool → Bool → ℕ) → α) : α :=
  Q20First.special F c fun r₀ =>
  single F c 1 fun r₁ =>
  single F c 2 fun r₂ =>
  single F c 3 fun r₃ =>
  single F c 4 fun r₄ =>
  single F c 5 fun r₅ =>
  single F c 6 fun r₆ =>
  next fun p u minus =>
    let v := u.xor minus
    if minus then 420*r₁ p v + 210*r₃ p v + 140*r₅ p v
    else 840*r₀ p v + 280*r₂ p v + 168*r₄ p v + 120*r₆ p v

theorem run_eq {q c : ℕ} (hm : Good20 q) (hc : c < size q) (F : Family20 q) {α : Type}
    (next : (ℕ → Bool → Bool → ℕ) → α) :
    run F c next = next (fun p u minus => word20 F c p u minus) := by
  rw [run, Q20First.special_eq hm hc, single_eq hm hc, single_eq hm hc, single_eq hm hc,
    single_eq hm hc, single_eq hm hc, single_eq hm hc]
  rfl

end QuadAP.Q20Joint
