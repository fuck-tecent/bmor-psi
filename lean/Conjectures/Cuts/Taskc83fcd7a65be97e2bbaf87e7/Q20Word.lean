import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Q20Row

/-!
The signed packing argument follows Even4AP.SignedRowsEven in
Conjectures.Cuts.Taskdb224990207d55f40b279c8c.ScalarExt
by 1t1b5i7, commit 97e63d23f, using the packing lemmas of wanyank
from Task0ad539d62a93ecfbfe274a9d, commit be18a54a4, under Apache-2.0.
Here both sides refer to the same strict cut.  The even-order moments
enter with a minus sign, so their rounding direction is reversed.
-/

namespace QuadAP.Q20Word

open PrimePowerAP.WordOps PrimePowerAP.NodeMoments
open Even4AP Even4AP.GroupEven Even4AP.SignedRowsEven

def J0 (q : ℕ) : ℕ := if refMod q = 9 then 13279395 else if refMod q = 25 then 6639697 else 3319848
def N (q : ℕ) : ℕ := if refMod q = 9 then 301806 else if refMod q = 25 then 150904 else 75453
def index (q p i : ℕ) : ℕ := J0 q + p + 4 * i

theorem dimensions {q : ℕ} (hm : Good20 q) :
    0 < N q ∧ N q ≤ 2 ^ 20 ∧ 96 ≤ 4 * width q ∧
      J0 q + 4 * N q = startBin q + 7 ∧ startBin q + 6 ≤ nodeBin q (cellCount q) + 1 := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem phases {q j : ℕ} (hm : Good20 q) (hl : J0 q ≤ j) (hu : j ≤ startBin q + 6) :
    ∃ p < 4, ∃ i < N q, j = index q p i := by
  have he := (dimensions hm).2.2.2.1
  refine ⟨(j-J0 q) % 4, Nat.mod_lt _ (by decide), (j-J0 q) / 4, ?_, ?_⟩
  · omega
  · unfold index
    omega

noncomputable def side20 (q c p : ℕ) (u minus : Bool) (i : ℕ) : ℕ :=
  Strict.part minus fun m =>
    Strict.natRow (rate q) q (10^9) (m.val + 1) (res q c) (index q p i) (u.xor minus)

noncomputable def word20 {q : ℕ} (F : Family20 q) (c p : ℕ) (u minus : Bool) : ℕ :=
  Strict.part minus fun m => Q20Row.word F c (J0 q + p) (N q - 1) m (u.xor minus)

theorem word20_eq {q c p : ℕ} (hm : Good20 q) (hc : c < size q) (hp : p < 4)
    (F : Family20 q) (u minus : Bool) :
    word20 F c p u minus = packed (4 * width q) (N q) (side20 q c p u minus) := by
  obtain ⟨hn, hd, _, he, ht⟩ := dimensions hm
  have eqn (m : Fin 7) := Q20Row.word_eq hm hc
    (show J0 q + p + 4 * (N q - 1) ≤ nodeBin q (cellCount q) + 1 by omega)
    (by omega) F m (u.xor minus)
  have hn' : N q - 1 + 1 = N q := by omega
  unfold word20
  simp_rw [eqn, hn']
  cases minus <;> simp only [Strict.part, ite_false, ite_true, Bool.false_eq_true,
    scale_pack, pack_add] <;> rfl

theorem side20_le {q c p i : ℕ} (hm : Good20 q) (hc : c < size q) (hp : p < 4)
    (hi : i < N q) (F : Family20 q) (u minus : Bool) :
    side20 q c p u minus i ≤ 1408 * rowCap := by
  obtain ⟨_, _, _, he, ht⟩ := dimensions hm
  have hj : index q p i ≤ nodeBin q (cellCount q) + 1 := by unfold index; omega
  have each (m : Fin 7) := Q20Row.row_le hm hc hj F m (u.xor minus)
  have h0 := each 0
  have h1 := each 1
  have h2 := each 2
  have h3 := each 3
  have h4 := each 4
  have h5 := each 5
  have h6 := each 6
  cases minus <;> simp only [side20, Strict.part, Bool.false_eq_true, ite_false, ite_true] <;> omega

theorem side20_fits96 {q c p : ℕ} (hm : Good20 q) (hc : c < size q) (hp : p < 4)
    (F : Family20 q) (u minus : Bool) :
    Fits 96 (N q) (side20 q c p u minus) :=
  fun _ hi => (side20_le hm hc hp hi F u minus).trans_lt (by decide)

theorem side20_fits {q c p : ℕ} (hm : Good20 q) (hc : c < size q) (hp : p < 4)
    (F : Family20 q) (u minus : Bool) :
    Fits (4 * width q) (N q) (side20 q c p u minus) :=
  fun i hi => (side20_fits96 hm hc hp F u minus i hi).trans_le
    (Nat.pow_le_pow_right (by decide) (dimensions hm).2.2.1)

theorem side20_sub (q c p : ℕ) (u : Bool) (i : ℕ) :
    (side20 q c p u false i : ℤ) - side20 q c p u true i =
      Strict.side (rate q) q (10^9) (res q c) (index q p i) u := by
  cases u <;> rfl

end QuadAP.Q20Word
