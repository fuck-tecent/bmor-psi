import Conjectures.Goldbach.RefinedChenCount17693.DuetBinsVolume
import Conjectures.Goldbach.RefinedChenCount17693.DuetBox

/-!
# Turning rectangles into admissible pair-sieve boxes

SPDX-License-Identifier: Apache-2.0
An index is retained if it has at least one witness in the middle range.
-/
noncomputable section
namespace DuetMass.Bins
open Finset
open ChenMass.Bins (Good denom mesh dyadicBins lower upper SideOK side_ok)
open scoped Classical

abbrev Cell (k N : ℕ) := ↥(chosen k N)

namespace Cell
variable {k N : ℕ} (i : Cell k N)

private theorem has_point :
    ∃ v ∈ cubes k N i.val, v ∈ pool N ∧ Middle N (denom k) v :=
  (mem_filter.mp i.property).2

def point : ℕ × ℕ := Classical.choose (has_point i)

theorem valid : point i ∈ cubes k N i.val ∧ point i ∈ pool N ∧ Middle N (denom k) (point i) :=
  Classical.choose_spec (has_point i)

theorem coords : i.val.1 ∈ dyadicBins (mesh k) k ∧ i.val.2 ∈ dyadicBins (mesh k) k :=
  mem_product.mp (mem_filter.mp i.property).1

variable (h : Good k N)
include h

theorem first : SideOK k (333/1000)
    (lower k i.val.1 (start N)) (upper k i.val.1 N) i.point.1 :=
  side_ok h i.coords.1 (b := 42987/100000) (by norm_num) (by norm_num) (by norm_num)
    (mem_product.mp i.valid.1).1

theorem second : SideOK k (333/1000)
    (lower k i.val.2 (start N)) (upper k i.val.2 N) i.point.2 :=
  side_ok h i.coords.2 (b := 42987/100000) (by norm_num) (by norm_num) (by norm_num)
    (mem_product.mp i.valid.1).2

end Cell
variable {k N : ℕ} (h : Good k N) (he : Even N)

def box (i : Cell k N) : DuetBox.Box k N where
  D₂ := lower k i.val.1 (start N)
  X₂ := upper k i.val.1 N
  D₃ := lower k i.val.2 (start N)
  X₃ := upper k i.val.2 N
  even := he
  lower := h.low
  upper := h.high.le
  lo₂ := (i.first h).lo
  lo₃ := (i.second h).lo
  ord₂ := (i.first h).ord
  ord₃ := (i.second h).ord
  hi₂ := (i.first h).hi
  hi₃ := (i.second h).hi
  span₂ := (i.first h).span
  span₃ := (i.second h).span
  size₂ := (i.first h).size
  size₃ := (i.second h).size
  inside := (box_gap h i.valid.2.2 (i.first h) (i.second h) i.valid.2.1).1
  gap := (box_gap h i.valid.2.2 (i.first h) (i.second h) i.valid.2.1).2
  thick := box_thick h i.valid.2.2 (i.first h) (i.second h)

theorem box_pool (i : Cell k N) : (box h he i).pool = cubes k N i.val := rfl

theorem box_subset (i : Cell k N) : (box h he i).pool ⊆ pool N :=
  cubes_pool (i := i.val) (box h he i).inside

theorem disjoint_boxes {i j : Cell k N} (hne : i ≠ j) :
    Disjoint (box h he i).pool (box h he j).pool :=
  cubes_disjoint i.property j.property (fun hh => hne (Subtype.ext hh))

end DuetMass.Bins
end
