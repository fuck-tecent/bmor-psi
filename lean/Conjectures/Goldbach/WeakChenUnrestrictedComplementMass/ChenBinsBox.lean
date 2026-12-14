import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenBinsVolume

/-!
# Packaging the selected index set as admissible sieve boxes

SPDX-License-Identifier: Apache-2.0
The index records a witness only through membership in the finite set.
The box endpoints are independent of the witness.
-/
noncomputable section
namespace ChenMass.Bins
open Finset
open scoped Classical

abbrev Cell (k N : ℕ) := ↥(chosen k N)

namespace Cell
variable {k N : ℕ} (i : Cell k N)

private theorem has_point :
    ∃ v ∈ cubes k N i.val, v ∈ pool N ∧ Middle N (denom k) v :=
  (mem_filter.mp i.property).2

def point : Triple := Classical.choose (has_point i)

theorem valid : point i ∈ cubes k N i.val ∧ point i ∈ pool N ∧ Middle N (denom k) (point i) :=
  Classical.choose_spec (has_point i)

theorem coords : i.val.1 ∈ dyadicBins (mesh k) k ∧
    i.val.2.1 ∈ dyadicBins (mesh k) k ∧ i.val.2.2 ∈ dyadicBins (mesh k) k := by
  simpa only [grid,mem_product] using (mem_filter.mp i.property).1

variable (h : Good k N)
include h

theorem first : SideOK k (9/100)
    (lower k i.val.1 (lo N)) (upper k i.val.1 (mid N - 1)) i.point.1 :=
  side_ok h i.coords.1 (b := 1/10) (by norm_num) (by norm_num) (by norm_num)
    (mem_product.mp i.valid.1).1

theorem second : SideOK k (333/1000)
    (lower k i.val.2.1 (mid N)) (upper k i.val.2.1 N) i.point.2.1 :=
  side_ok h i.coords.2.1 (b := 1/3) (by norm_num) (by norm_num) (by norm_num)
    (mem_product.mp (mem_product.mp i.valid.1).2).1

theorem third : SideOK k (333/1000)
    (lower k i.val.2.2 (mid N)) (upper k i.val.2.2 N) i.point.2.2 :=
  side_ok h i.coords.2.2 (b := 1/3) (by norm_num) (by norm_num) (by norm_num)
    (mem_product.mp (mem_product.mp i.valid.1).2).2

end Cell
variable {k N : ℕ} (h : Good k N) (he : Even N)

def box (i : Cell k N) : ChenBox.Box k N where
  D₁ := lower k i.val.1 (lo N)
  X₁ := upper k i.val.1 (mid N - 1)
  D₂ := lower k i.val.2.1 (mid N)
  X₂ := upper k i.val.2.1 N
  D₃ := lower k i.val.2.2 (mid N)
  X₃ := upper k i.val.2.2 N
  even := he
  lower := h.low
  upper := h.high.le
  lo₁ := (i.first h).lo
  lo₂ := (i.second h).lo
  lo₃ := (i.third h).lo
  ord₁ := (i.first h).ord
  ord₂ := (i.second h).ord
  ord₃ := (i.third h).ord
  hi₁ := (i.first h).hi
  hi₂ := (i.second h).hi
  hi₃ := (i.third h).hi
  span₁ := (i.first h).span
  span₂ := (i.second h).span
  span₃ := (i.third h).span
  size₁ := (i.first h).size
  size₂ := (i.second h).size
  size₃ := (i.third h).size
  inside := (box_gap h i.valid.2.2 (i.first h) (i.second h) (i.third h) i.valid.2.1).1
  gap := (box_gap h i.valid.2.2 (i.first h) (i.second h) (i.third h) i.valid.2.1).2
  thick := box_thick h i.valid.2.2 (i.first h) (i.second h) (i.third h)

theorem box_pool (i : Cell k N) : (box h he i).pool = cubes k N i.val := rfl

theorem box_subset (i : Cell k N) : (box h he i).pool ⊆ pool N :=
  cubes_pool h (i := i.val) (box h he i).inside

theorem disjoint_boxes {i j : Cell k N} (hne : i ≠ j) :
    Disjoint (box h he i).pool (box h he j).pool :=
  cubes_disjoint i.property j.property (fun hh => hne (Subtype.ext hh))

end ChenMass.Bins
end
