import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.ScalarExt
import Conjectures.Cuts.Taskc83fcd7a65be97e2bbaf87e7.Strict

/-! Read the shifted histogram rows of Even4AP at an earlier strict cutoff.
The archive stores only indices ≥ k * baseBin q. The order-seven row can
start inside the requested grid, so allow a run of zero samples.
Uses Even4AP of 1t1b5i7, Taskdb224990207d55f40b279c8c, commit 97e63d23f,
and PrimePowerAP of wanyank, Task0ad539d62a93ecfbfe274a9d,
commit be18a54a4, both under Apache-2.0. -/

namespace QuadAP.Q20Row

open Finset PrimePowerAP.WordOps PrimePowerAP.MomentWords PrimePowerAP.NodeMoments
open Even4AP Even4AP.GroupEven Even4AP.SignedRowsEven Even4AP.NodeMomentsEven
open Even4AP.PackedPowerEven

/-- Skip the initial nodes whose initial interval is empty, keeping at least the final node. -/
def skip (n e j : ℕ) : ℕ := min n ((e + 3 - j) / 4)

/-- Use only enough bit planes for the nonempty part of this row. -/
def depthFor (n : ℕ) : ℕ := min 20 ((n-1).log2+1)

theorem depthFor_bound {n : ℕ} (h : n ≤ 2^20) : n ≤ 2^(depthFor n) := by
  unfold depthFor
  rw [min_def]
  split
  · exact h
  · have : n-1 < 2^((n-1).log2 + 1) := Nat.lt_log2_self
    omega

def raw (w n e j o x : ℕ) : ℕ :=
  let z := skip n e j
  sampleWord w (depthFor (n-z)) (n-z) (j+4*z-e) o x <<< (4*w*z)

theorem raw_eq {w n e j o len : ℕ} (fw : 24 ≤ w) (wf : w ≤ 26)
    (ol : o ≤ 2^25) (lim : j+4*n-e ≤ len) (cap : len ≤ 2^24) (hd : n ≤ 2^20)
    (f : ℕ → ℕ) (fit : Fits w len f) :
    raw w n e j o (packed w len f) =
      packed (4*w) (n+1) (fun i => moment o f (j+4*i-e)) := by
  let z := skip n e j
  have hz : z ≤ n := min_le_left _ _
  have hz' : z < n → e ≤ j+4*z := by
    unfold z skip
    omega
  have zero : packed (4*w) z (fun i => moment o f (j+4*i-e)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have h := mem_range.mp hi
    have e0 : j+4*i-e = 0 := by unfold z skip at h; omega
    simp [e0, moment]
  have bound : j+4*z-e + 4*(n-z) ≤ len := by omega
  have suff (i : ℕ) (hi : i < n-z+1) :
      j+4*z-e+4*i = j+4*(z+i)-e := by omega
  change sampleWord w (depthFor (n-z)) (n-z) (j+4*z-e) o (packed w len f) <<< (4*w*z) = _
  rw [samples_eq fw wf ol bound cap (depthFor_bound (by omega)) f fit, Nat.shiftLeft_eq,
      pow_mul 2 (4*w) z, Nat.mul_comm _ ((2^(4*w))^z)]
  conv_rhs => rw [show n+1 = z+(n-z+1) by omega]
  unfold packed at zero
  conv_rhs => unfold packed; rw [PrimePowerAP.Packing.split, zero, zero_add]
  congr 1
  exact pack_congr _ _ fun i hi => congrArg (moment o f) (suff i hi)

private theorem shifted (b d : ℕ) (f g : ℕ → ℕ) (hz : ∀ i < b, g i = 0)
    (he : ∀ i, f i = g (i+b)) (n : ℕ) :
    (∑ i ∈ range n, (i+d) * g i) = moment (b+d) f (n-b) := by
  induction n with
  | zero => simp [moment]
  | succ n ih =>
    rw [sum_range_succ, ih]
    by_cases hn : n < b
    · rw [hz n hn, mul_zero, add_zero, show n+1-b = n-b by omega]
    · rw [show n+1-b = n-b+1 by omega]
      unfold moment
      rw [sum_range_succ, he, show n-b+b = n by omega, show b+d+(n-b) = n+d by omega]

def edge (q : ℕ) (m : Fin 7) (u : Bool) : ℕ :=
  (m.val+1) * baseBin q + (if u then 0 else m.val)

theorem row_eq {q c : ℕ} (hm : Good20 q) (hc : c < size q)
    (m : Fin 7) (j : ℕ) (u : Bool) :
    Strict.natRow (rate q) q (10^9) (m.val+1) (res q c) j u =
      moment (offset20 q (m.val+1) u) (CP20 q (m.val+1) c).coeff (j-edge q m u) := by
  rw [show (10^9 : ℕ) = PrimePowerAP.HistTile.bound by decide]
  unfold Strict.natRow Strict.moment
  rw [shifted ((m.val+1) * baseBin q) _ (CP20 q (m.val+1) c).coeff _
    (fun _ hi => fine_zero20 hm hi) (fine_coeff20 hm hc)]
  unfold offset20 beta edge
  congr 1
  cases u <;> simp
  omega

/-- A single residue class and order on the grid j,j+4,...,j+4n. -/
def word {q : ℕ} (F : Family20 q) (c j n : ℕ) (m : Fin 7) (u : Bool) : ℕ :=
  raw (width q) n (edge q m u) j (offset20 q (m.val+1) u) ((F.rows m).data c)

theorem fits {q c : ℕ} (hm : Good20 q) (hc : c < size q) (F : Family20 q) (m : Fin 7) :
    Fits (width q) (span q (m.val+1)) (CP20 q (m.val+1) c).coeff :=
  fun i hi => (class_le_scalar20 hm hc _ i).trans_lt ((F.scalar m).fits i hi)

theorem word_eq {q c j n : ℕ} (hm : Good20 q) (hc : c < size q)
    (ht : j + 4*n ≤ nodeBin q (cellCount q)+1) (hd : n ≤ 2^20)
    (F : Family20 q) (m : Fin 7) (u : Bool) :
    word F c j n m u = packed (4 * width q) (n+1)
      (fun i => Strict.natRow (rate q) q (10^9) (m.val+1) (res q c) (j+4*i) u) := by
  obtain ⟨fw,wf,ol,cap,_⟩ := dimensions20 hm (show m.val+1 ≤ 7 by omega) u
  have lim : j+4*n-edge q m u ≤ span q (m.val+1) := by unfold edge span; omega
  rw [word, Even4AP.ClassProductEven.lanes20 hm (F.rows m) (F.scalar m) hc,
      raw_eq fw wf ol lim cap hd _ (fits hm hc F m)]
  exact pack_congr _ _ fun i _ => (row_eq hm hc m (j+4*i) u).symm

theorem row_le {q c j : ℕ} (hm : Good20 q) (hc : c < size q)
    (ht : j ≤ nodeBin q (cellCount q)+1)
    (F : Family20 q) (m : Fin 7) (u : Bool) :
    Strict.natRow (rate q) q (10^9) (m.val+1) (res q c) j u ≤ rowCap := by
  obtain ⟨_,wf,ol,cap,_⟩ := dimensions20 hm (show m.val+1 ≤ 7 by omega) u
  have lim : j-edge q m u ≤ span q (m.val+1) := by unfold edge span; omega
  rw [row_eq hm hc]
  exact moment_bound _ wf (fits hm hc F m) ol lim cap

end QuadAP.Q20Row
