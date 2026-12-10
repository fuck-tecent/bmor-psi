import Mathlib
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Parameters
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Mesh
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.MeshBridge
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Rank
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.NodeBoxes

namespace CompositeAP
open PrimePowerAP

abbrev Good (q : ℕ) := q = 15 ∨ q = 21 ∨ q = 33 ∨ q = 35 ∨ q = 39 ∨ q = 45 ∨ q = 51

theorem modulus_cases {q : ℕ} (h3 : 3 ≤ q) (h51 : q ≤ 51) (ho : Odd q)
    (hnpp : ¬∃ p k : ℕ, p.Prime ∧ 0 < k ∧ q = p ^ k) : Good q := by
  have table : ∀ b : Fin 52, 3 ≤ b.val → Odd b.val → b.val.primeFactors.card ≠ 1 → Good b.val := by
    decide +kernel
  refine table ⟨q, by omega⟩ h3 ho ?_
  intro hcard
  have hpp := isPrimePow_iff_card_primeFactors_eq_one.mpr hcard
  obtain ⟨p, k, hp, hk, heq⟩ := (isPrimePow_nat_iff q).mp hpp
  exact hnpp ⟨p, k, hp, hk, heq.symm⟩

def threshold (_ : ℕ) : ℕ := 9000000000000

def refMod : ℕ → ℕ
  | 15 => 9
  | 21 => 25
  | 33 => 25
  | 35 => 49
  | 39 => 49
  | 45 => 25
  | 51 => 49
  | _ => 9

theorem refGood {q : ℕ} (hm : Good q) : PrimePowerAP.HistBank.Good (refMod q) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def rate (q : ℕ) : ℕ+ := PrimePowerAP.Mesh.rate (refMod q)
def baseBin (q : ℕ) : ℕ := PrimePowerAP.Mesh.baseBin (refMod q)
def capBin (q : ℕ) : ℕ := PrimePowerAP.Mesh.capBin (refMod q)
def startBin (q : ℕ) : ℕ := PrimePowerAP.Mesh.startBin (refMod q)
def seed (q : ℕ) : ℕ := PrimePowerAP.Mesh.seed (refMod q)
def width (q : ℕ) : ℕ := PrimePowerAP.PackedPower.width (refMod q)
def depth (q : ℕ) : ℕ := PrimePowerAP.TileEdges.depth (refMod q)
def gridDepth (q : ℕ) : ℕ := PrimePowerAP.NodeMoments.gridDepth (refMod q)

def topBin : ℕ → ℕ
  | 15 => 15638591
  | 21 => 7819295
  | 33 => 7819295
  | 35 => 3909647
  | 39 => 3909647
  | 45 => 7819295
  | 51 => 3909647
  | _ => 1

def cellCount : ℕ → ℕ
  | 15 => 287995
  | 21 => 143998
  | 33 => 143998
  | 35 => 71999
  | 39 => 71999
  | 45 => 143998
  | 51 => 71999
  | _ => 1

def nodeBin (q i : ℕ) : ℕ := startBin q + 4 * i
def node (q i : ℕ) : ℕ := PrimePowerAP.Edges.up (PrimePowerAP.Edges.atIndex (seed q) (nodeBin q i)).1
def baseLength (q : ℕ) : ℕ := capBin q + 1 - baseBin q
def span (q k : ℕ) : ℕ := nodeBin q (cellCount q) + 1 - k * baseBin q

theorem seed_ok {q : ℕ} (hm : Good q) :
    PrimePowerAP.Edges.Covers (rate q) 1 (PrimePowerAP.Edges.unit (seed q)) :=
  PrimePowerAP.Mesh.seed_ok (refGood hm)

private def pinsQuick (s n j : ℕ) : Bool :=
  let l := PrimePowerAP.TileEdges.quick s j
  let u := PrimePowerAP.TileEdges.quick s (j + 1)
  PrimePowerAP.Edges.exactEdge l && PrimePowerAP.Edges.exactEdge u &&
    decide (PrimePowerAP.Edges.up l.1 ≤ n) && decide (n < PrimePowerAP.Edges.up u.1)

private theorem pinsQuick_eq (s n j : ℕ) : pinsQuick s n j = PrimePowerAP.Mesh.pins s n j := by
  simp only [pinsQuick, PrimePowerAP.Mesh.pins, PrimePowerAP.TileEdges.quick_eq]

theorem pin_constants {q : ℕ} (hm : Good q) :
    PrimePowerAP.BinTransfer.logBin (rate q) 43 = baseBin q ∧
    PrimePowerAP.BinTransfer.logBin (rate q) 1000000000 = capBin q ∧
    PrimePowerAP.BinTransfer.logBin (rate q) 1000000000000 = startBin q ∧
    PrimePowerAP.BinTransfer.logBin (rate q) (threshold q) = topBin q := by
  have hr := PrimePowerAP.Mesh.pin_constants (refGood hm)
  have ht : PrimePowerAP.Mesh.pins (seed q) (threshold q) (topBin q) = true := by
    rw [← pinsQuick_eq]
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  exact ⟨hr.1, hr.2.1, hr.2.2.1, PrimePowerAP.Mesh.pins_sound (seed_ok hm) (by unfold threshold; decide) ht⟩

theorem endpoints {q : ℕ} (hm : Good q) :
    node q 0 ≤ 1000000000000 ∧ threshold q ≤ node q (cellCount q) ∧
    (node q (cellCount q)) ^ 2 ≤ 1000000000 ^ 3 ∧ node q (cellCount q) < 43 ^ 8 := by
  simp only [node, ← PrimePowerAP.TileEdges.quick_eq]
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem modulus_dvd_wheel {q : ℕ} (hm : Good q) : q ∣ PrimePowerAP.LogShort.wheel := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem cellCount_le_ref {q : ℕ} (hm : Good q) :
    cellCount q ≤ PrimePowerAP.Mesh.cellCount (refMod q) := by
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

def errNum : ℕ → ℕ
  | 15 => 16551884186708640
  | 21 => 43081167464624520
  | 33 => 82269941108586000
  | 35 => 70099930567497600
  | 39 => 92005949541456720
  | 45 => 165026012787987120
  | 51 => 192772297120011840
  | _ => 0

noncomputable def endpointError (q : ℕ) : ℝ := (errNum q : ℝ) / PrimePowerAP.Rank.denominator q

noncomputable def uniform : ℕ → ℝ
  | 15 => 57161152 / 323323
  | 21 => 61726816 / 323323
  | 33 => 378807008 / 1616615
  | 35 => 57513920 / 323323
  | 39 => 66959264 / 323323
  | 45 => 88200160 / 323323
  | 51 => 70108736 / 323323
  | _ => 0

def allowance : ℕ → ℕ
  | 15 => 243
  | 21 => 267
  | 33 => 326
  | 35 => 247
  | 39 => 289
  | 45 => 387
  | 51 => 309
  | _ => 0

def fac (q : ℕ) := PrimePowerAP.Center.F * PrimePowerAP.Rank.denominator q
def den (q : ℕ) := 840 * (rate q : ℕ) * fac q

end CompositeAP
