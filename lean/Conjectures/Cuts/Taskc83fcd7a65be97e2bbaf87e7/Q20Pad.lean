import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Q20Word

/-! Give all four phases the same starting offset, including the leading
zeroes that are absent from the seventh power histogram.
The source histograms are Even4AP of 1t1b5i7, Taskdb224990207d55f40b279c8c,
commit 97e63d23f, and the packed moments are from PrimePowerAP of wanyank,
Task0ad539d62a93ecfbfe274a9d, commit be18a54a4, both under Apache-2.0. -/

namespace QuadAP.Q20Pad
open Finset Even4AP Even4AP.GroupEven Even4AP.SignedRowsEven QuadAP.Q20Word
open PrimePowerAP.WordOps PrimePowerAP.MomentWords Even4AP.PackedPowerEven

def origin (q : ℕ) (m : Fin 7) : ℕ := min ((m.val+1)*baseBin q) (J0 q-m.val)
def start (q : ℕ) (m : Fin 7) : ℕ := J0 q-m.val-origin q m
def len (q : ℕ) (m : Fin 7) : ℕ := span q (m.val+1) + ((m.val+1)*baseBin q-origin q m)
def input {q : ℕ} (F : Family20 q) (c : ℕ) (m : Fin 7) : ℕ :=
  (F.rows m).data c <<< (width q * ((m.val+1)*baseBin q-origin q m))

noncomputable def g (q c : ℕ) (m : Fin 7) (i : ℕ) : ℕ :=
  let d := (m.val+1)*baseBin q-origin q m
  if i < d then 0 else (CP20 q (m.val+1) c).coeff (i-d)

theorem input_eq {q c : ℕ} (hm : Good20 q) (hc : c < size q)
    (F : Family20 q) (m : Fin 7) :
    input F c m = packed (width q) (len q m) (g q c m) := by
  let d := (m.val+1)*baseBin q-origin q m
  have hz : packed (width q) d (g q c m) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    change (if i < d then 0 else (CP20 q (m.val+1) c).coeff (i-d)) * _ = 0
    rw [ite_eq_left (mem_range.mp hi), zero_mul]
  have he (i : ℕ) : g q c m (d+i) = (CP20 q (m.val+1) c).coeff i := by
    change (if d+i < d then 0 else (CP20 q (m.val+1) c).coeff (d+i-d)) = _
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have hl : len q m = d + span q (m.val+1) := Nat.add_comm _ _
  unfold packed at hz
  rw [input, PrimePowerAP.ScalarLayers.exact_pack ((F.rows m).correct c hc) (Q20Row.fits hm hc F m),
    Nat.shiftLeft_eq, pow_mul, hl]
  conv_rhs => unfold packed; rw [PrimePowerAP.Packing.split, hz, zero_add]
  rw [Nat.mul_comm]
  congr 1
  exact pack_congr _ _ fun i _ => (he i).symm

theorem fit {q c : ℕ} (hm : Good20 q) (hc : c < size q) (F : Family20 q) (m : Fin 7) :
    Fits (width q) (len q m) (g q c m) := by
  intro i hi
  unfold g
  dsimp only
  split
  · exact Nat.two_pow_pos _
  · exact Q20Row.fits hm hc F m _ (by unfold len at hi; omega)

private theorem parameters {q : ℕ} (hm : Good20 q) :
    6 ≤ J0 q ∧ startBin q + 15 ≤ nodeBin q (cellCount q) + 1 ∧
      nodeBin q (cellCount q) + 1 ≤ 2^24 := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem limits {q : ℕ} (hm : Good20 q) (m : Fin 7) :
    24 ≤ width q ∧ width q ≤ 26 ∧ origin q m + (m.val+1) ≤ 2^25 ∧
    start q m + 4*(N q+2) ≤ len q m ∧ len q m ≤ 2^24 := by
  obtain ⟨fw,wf,_,_,_,_,b⟩ := NodeMomentsEven.dimensions20 hm (show m.val+1 ≤ 7 by omega) true
  obtain ⟨_,_,_,hn,_⟩ := Q20Word.dimensions hm
  obtain ⟨_,hs,ht⟩ := parameters hm
  refine ⟨fw,wf,?_⟩
  unfold start len span origin
  omega

private theorem padded_moment (q c : ℕ) (m : Fin 7) (d n : ℕ) :
    moment (origin q m+d) (g q c m) n =
      moment ((m.val+1)*baseBin q+d) (CP20 q (m.val+1) c).coeff
        (n-((m.val+1)*baseBin q-origin q m)) := by
  let z := (m.val+1)*baseBin q-origin q m
  have h : origin q m ≤ (m.val+1)*baseBin q := min_le_left _ _
  induction n with
  | zero => simp [moment]
  | succ n ih =>
    change moment (origin q m+d) (g q c m) (n+1) =
      moment ((m.val+1)*baseBin q+d) (CP20 q (m.val+1) c).coeff (n+1-z)
    unfold moment at ih ⊢
    rw [sum_range_succ, ih]
    change _ + _ * (if n < z then 0 else (CP20 q (m.val+1) c).coeff (n-z)) = _
    by_cases hn : n < z
    · rw [ite_eq_left hn, mul_zero, add_zero, show n+1-z = n-z by omega]
    · rw [ite_eq_right hn, show n+1-z = n-z+1 by omega, sum_range_succ]
      rw [show origin q m+d+n = (m.val+1)*baseBin q+d+(n-z) by unfold z at *; omega]

theorem row_eq {q c : ℕ} (hm : Good20 q) (hc : c < size q)
    (m : Fin 7) (p i : ℕ) (u : Bool) :
    Strict.natRow (rate q) q (10^9) (m.val+1) (res q c) (index q p i) u =
    moment (origin q m + if u then m.val+1 else 0) (g q c m)
      (start q m + 4*i + (p + if u then m.val else 0)) := by
  have h0 := (parameters hm).1
  rw [Q20Row.row_eq hm hc, padded_moment]
  unfold NodeMomentsEven.offset20 PrimePowerAP.NodeMoments.beta Q20Row.edge start origin index
  congr 1
  cases u <;> simp <;> omega

end QuadAP.Q20Pad
