import Conjectures.NoThreeInLine.Density1505AllLargeN.Foundations

/- Adapted and reorganized from cptdavijones, DensityGain, Apache 2.0,
Goldbach proofs revision 3f9c8ada1527e3ae6819831fde38412dd94bef5d.
Thomas Prellberg, arXiv 2612.12629v1. This variant uses a sharper angular
certificate, a different scale, adjusted point bounds and new extraction. -/

/- IntegerRay -/
namespace Radial1505
/-! Integer upper sums from the appendix of Thomas Prellberg,
A discrete wavefront construction for the no-three-in-line problem,
arXiv 2612.12629v1. Heights are ten times the density; coordinates are
dilated by 196608. Signed differences of adjacent heights are integral. -/

namespace Wavefront.IntegerRay

def Q : ℕ := 32768
def M : ℕ := 6 * Q

structure Box where
  x : ℕ
  y : ℕ
  width : ℕ

def reflect (reversed : Bool) (x d : ℕ) : ℕ :=
  if reversed then M - (x + d) else x

def corner (reversed : Bool) : ℕ := if reversed then 0 else M

private def rowWord : ℕ → ℕ
  | 0 => 661386080
  | 1 => 717634555
  | 2 => 514069980
  | 3 => 411279767
  | 4 => 343157142
  | 5 => 312884915
  | _ => 0

def cellHeight (r s : Bool) (i j : ℕ) : ℕ :=
  if i < 6 ∧ j < 6 then
    let a := if r then 5 - i else i
    let b := if s then 5 - j else j
    (rowWord a >>> (5 * b)) % 32
  else 0

theorem cellHeight_eq_pattern : ∀ (r s : Bool) (i j : Fin 6),
    cellHeight r s i.val j.val =
      NoThreeInLineWavefront.pattern (if r then Fin.rev i else i) (if s then Fin.rev j else j) := by
  decide +kernel

theorem top_jump_height (r s : Bool) (i : ℕ) : cellHeight r s i 6 = 0 := by simp [cellHeight]

def start (x y d N a : ℕ) (r s : Bool) : ℕ :=
  let w : ℤ := N * ((corner r : ℤ) - x - d) +
    ((if s then a + 1 else a : ℕ) : ℤ) * ((corner s : ℤ) - y - d)
  x + (2 * N * w.toNat) / (N * N + (a + 1) ^ 2)

def crossing (x y d N a j L : ℕ) (jump : ℤ) : ℕ :=
  if j = y / Q then L
  else if 0 < jump then x + (N * (j * Q - (y + d))) / (a + 1)
  else if a = 0 then M
  else x + d + (N * (j * Q - y) + a - 1) / a

/-- Sum a consecutive range without materializing its points. -/
def rangeSum {α : Type*} [AddMonoid α] (f : ℕ → α) (lo : ℕ) : ℕ → α
  | 0 => 0
  | k + 1 => rangeSum f lo k + f (lo + k)

theorem rangeSum_eq {α : Type*} [AddCommMonoid α] (f : ℕ → α) (lo len : ℕ) :
    rangeSum f lo len = ∑ i ∈ Finset.range len, f (lo + i) := by
  induction len with
  | zero => simp [rangeSum]
  | succ k ih => rw [rangeSum, ih, Finset.sum_range_succ]

/-- The reflected lower corner (x,y) is used throughout one strip. The
first jump has prior height zero, and row six returns to height zero. -/
def strip (x y d N a startX : ℕ) (r s : Bool) (i : ℕ) : ℤ :=
  let L := max startX (i * Q)
  let R := (i + 1) * Q
  let first := y / Q
  rangeSum (fun j =>
    let old := if j = first then 0 else cellHeight r s i (j - 1)
    let jump : ℤ := (cellHeight r s i j : ℤ) - old
    let q := crossing x y d N a j L jump
    jump * ((R - min R (max L q) : ℕ) : ℤ)) first (7 - first)

def ray (B : Box) (N a : ℕ) (flipX flipY : Bool) : ℤ :=
  let x := reflect flipX B.x B.width
  let y := reflect flipY B.y B.width
  let u := start x y B.width N a flipX flipY
  let i := u / Q
  rangeSum (strip x y B.width N a u flipX flipY) i (6 - i)

def transpose (B : Box) (axis : Fin 2) : Box :=
  if axis.val = 0 then B else ⟨B.y, B.x, B.width⟩

def chord (B : Box) (N a : ℕ) (axis : Fin 2) (neg : Bool) : ℤ :=
  let T := transpose B axis
  min (31 * (M : ℤ)) (ray T N a false neg + ray T N a true (!neg))

/-- Squaring the absolute value gives exactly the square of the signed
integer used in the published verification program. -/
def binBound (B : Box) (N : ℕ) (axis : Fin 2) (neg : Bool) (a : ℕ) : ℕ :=
  (chord B N a axis neg).natAbs

def score (B : Box) (N : ℕ) : ℕ :=
  let part := fun axis neg => rangeSum (fun a => (binBound B N axis neg a) ^ 2) 0 N
  (part 0 true + part 0 false) + (part 1 true + part 1 false)

theorem score_eq (B : Box) (N : ℕ) :
    score B N = ∑ axis, ∑ neg, ∑ a ∈ Finset.range N, (binBound B N axis neg a) ^ 2 := by
  simp [score, rangeSum_eq, Fin.sum_univ_two]

theorem reflected_interval {x d : ℕ} (h : x + d ≤ M) :
    reflect true x d + d = M - x ∧ reflect true x d + (x + d) = M := by
  simp only [reflect, ite_true]
  omega

end Wavefront.IntegerRay
end Radial1505

/- BoxCover -/
namespace Radial1505
/-! Soundness of symmetry pruning and closed spatial subdivision for the
finite certificate in Prellberg, arXiv:2612.12629v1, Appendix A. -/

namespace Wavefront.BoxCover

structure Box where
  level : ℕ
  ix : ℕ
  iy : ℕ
  deriving DecidableEq, Repr

def resolution (b : Box) : ℕ := 6 * 2^b.level

def cellContains (N i : ℕ) (u : ℝ) : Prop :=
  (i : ℝ) ≤ (N : ℝ)*u ∧ (N : ℝ)*u ≤ (i : ℝ)+1

theorem cellContains_iff {N i : ℕ} (hN : 0 < N) (u : ℝ) :
    cellContains N i u ↔ (i:ℝ)/N ≤ u ∧ u ≤ ((i:ℝ)+1)/N := by
  have hr : 0 < (N:ℝ) := by exact_mod_cast hN
  simp only [cellContains, div_le_iff₀ hr, le_div_iff₀ hr, mul_comm (N:ℝ) u]

def contains (b : Box) (x y : ℝ) : Prop :=
  cellContains (resolution b) b.ix x ∧ cellContains (resolution b) b.iy y

def onBoard (b : Box) : Prop := b.ix < resolution b ∧ b.iy < resolution b

def root (i j : Fin 6) : Box := ⟨0,i.val,j.val⟩

def child (b : Box) (a c : Fin 2) : Box :=
  ⟨b.level+1, 2*b.ix+a.val, 2*b.iy+c.val⟩

private theorem resolution_child (b : Box) (a c : Fin 2) :
    resolution (child b a c) = 2*resolution b := by
  simp [child, resolution, pow_succ]
  ring

private theorem child_onBoard {b : Box} (hb : onBoard b) (a c : Fin 2) :
    onBoard (child b a c) := by
  have ha := a.isLt
  have hc := c.isLt
  rcases hb with ⟨hl,hr⟩
  unfold onBoard
  rw [resolution_child]
  change 2*b.ix+a.val < 2*resolution b ∧ 2*b.iy+c.val < 2*resolution b
  omega

/-- Every closed uniform partition covers both endpoints. Clamping at the
right endpoint gives a canonical monotone choice, including grid vertices. -/
noncomputable def bin (N : ℕ) (hN : 0 < N) (u : ℝ) : Fin N :=
  ⟨min (N-1) ⌊(N:ℝ)*u⌋₊, lt_of_le_of_lt (min_le_left ..) (by omega)⟩

theorem bin_mono (N : ℕ) (hN : 0 < N) : Monotone (bin N hN) := by
  intro x y hxy
  change min (N-1) ⌊(N:ℝ)*x⌋₊ ≤ min (N-1) ⌊(N:ℝ)*y⌋₊
  exact min_le_min_left _ (Nat.floor_mono (mul_le_mul_of_nonneg_left hxy (by positivity)))

theorem bin_contains (N : ℕ) (hN : 0 < N) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    cellContains N (bin N hN u) u := by
  have hl := Nat.floor_le (show 0 ≤ (N:ℝ)*u by exact mul_nonneg (by positivity) hu.1)
  have hh := Nat.lt_floor_add_one ((N:ℝ)*u)
  have he : (((N-1:ℕ):ℝ)+1) = (N:ℝ) := by
    exact_mod_cast (show N-1+1 = N by omega)
  have hu' : (N:ℝ)*u ≤ (N:ℝ) := by simpa using mul_le_mul_of_nonneg_left hu.2 (by positivity : 0 ≤ (N:ℝ))
  change cellContains N (min (N-1) ⌊(N:ℝ)*u⌋₊) u
  unfold cellContains
  by_cases h : ⌊(N:ℝ)*u⌋₊ ≤ N-1
  · rw [min_eq_right h]
    exact ⟨hl,hh.le⟩
  · rw [min_eq_left (le_of_not_ge h)]
    constructor
    · exact (Nat.cast_le.mpr (le_of_not_ge h)).trans hl
    · simpa only [he] using hu'

/-- The midpoint goes to the lower child. Adjacent closed children share
that boundary, and equal coordinates always get the same choice. -/
noncomputable def half (N i : ℕ) (x : ℝ) : Fin 2 :=
  if 2*(N:ℝ)*x ≤ 2*(i:ℝ)+1 then 0 else 1

private theorem half_contains {N i : ℕ} {x : ℝ} (h : cellContains N i x) :
    cellContains (2*N) (2*i+(half N i x).val) x := by
  obtain ⟨hl,hu⟩ := h
  unfold cellContains half
  split_ifs with hc <;> push_cast <;> norm_num <;> constructor <;> linarith

private theorem half_mono (N i : ℕ) : Monotone (half N i) := by
  intro x y hxy
  have h := mul_le_mul_of_nonneg_left hxy (show 0 ≤ 2*(N:ℝ) by positivity)
  unfold half
  split_ifs <;> first | decide | linarith

private theorem pick_child (b : Box) {x y : ℝ} (hxy : x ≤ y) (o : b.ix ≤ b.iy)
    (h : contains b x y) :
    ∃ a c : Fin 2, (child b a c).ix ≤ (child b a c).iy ∧ contains (child b a c) x y := by
  let a := half (resolution b) b.ix x
  let c := half (resolution b) b.iy y
  refine ⟨a,c,?_,?_⟩
  · change 2*b.ix+a.val ≤ 2*b.iy+c.val
    rcases lt_or_eq_of_le o with ho | ho
    · have ha := a.isLt
      omega
    · have he : a.val ≤ c.val := by simpa [a,c,ho] using (half_mono (resolution b) b.iy hxy)
      omega
  · change cellContains (resolution (child b a c)) _ _ ∧ cellContains (resolution (child b a c)) _ _
    rw [resolution_child]
    exact ⟨half_contains h.1, half_contains h.2⟩

/-- A Boolean leaf test is tried first. An unresolved terminal box rejects.
The branch below the diagonal is skipped exactly as in the published loop. -/
def check (leaf : Box → Bool) : ℕ → Box → Bool
  | 0, b => if b.iy < b.ix then true else leaf b
  | fuel+1, b => if b.iy < b.ix then true else if leaf b then true else
      decide (∀ a c : Fin 2, check leaf fuel (child b a c) = true)

def checkRoots (leaf : Box → Bool) (fuel : ℕ) : Bool :=
  decide (∀ i j : Fin 6, check leaf fuel (root i j) = true)

/-- Assemble certificates bottom-up without unfolding any child score twice. -/
theorem check_of_leaf {leaf : Box → Bool} {b : Box} (h : leaf b = true) (depth : ℕ) :
    check leaf depth b = true := by cases depth <;> simp [check, h]

theorem check_of_children {leaf : Box → Bool} {b : Box} {depth : ℕ}
    (h : ∀ a c : Fin 2, check leaf depth (child b a c) = true) :
    check leaf (depth+1) b = true := by
  by_cases hLeaf : leaf b = true <;> simp [check, hLeaf, h]

theorem check_of_pruning {leaf : Box → Bool} {b : Box} (h : b.iy < b.ix) (depth : ℕ) :
    check leaf depth b = true := by cases depth <;> simp [check, h]

theorem check_sound {leaf : Box → Bool} {P : ℝ → ℝ → Prop}
    (leaf_sound : ∀ b, onBoard b → b.ix ≤ b.iy → leaf b = true →
      ∀ x y, x ≤ y → contains b x y → P x y)
    (fuel : ℕ) (b : Box) (hc : check leaf fuel b = true) {x y : ℝ}
    (hxy : x ≤ y) (hb : onBoard b) (ho : b.ix ≤ b.iy) (h : contains b x y) : P x y := by
  induction fuel generalizing b with
  | zero =>
    exact leaf_sound b hb ho (by simpa [check, not_lt_of_ge ho] using hc) x y hxy h
  | succ fuel ih =>
    by_cases hLeaf : leaf b = true
    · exact leaf_sound b hb ho hLeaf x y hxy h
    · have halls : ∀ a c : Fin 2, check leaf fuel (child b a c) = true := by
        simpa [check, not_lt_of_ge ho, hLeaf] using hc
      obtain ⟨a,c,ho',h'⟩ := pick_child b hxy ho h
      exact ih (child b a c) (halls a c) (child_onBoard hb a c) ho' h'

theorem upper_triangle_sound {leaf : Box → Bool} {P : ℝ → ℝ → Prop}
    (leaf_sound : ∀ b, onBoard b → b.ix ≤ b.iy → leaf b = true →
      ∀ x y, x ≤ y → contains b x y → P x y)
    {fuel : ℕ} (hc : checkRoots leaf fuel = true) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (hxy : x ≤ y) : P x y := by
  let i := bin 6 (by norm_num) x
  let j := bin 6 (by norm_num) y
  have hroots : ∀ i j : Fin 6, check leaf fuel (root i j) = true := of_decide_eq_true hc
  exact check_sound leaf_sound fuel (root i j) (hroots i j) hxy ⟨i.isLt,j.isLt⟩
    (bin_mono 6 (by norm_num) hxy) ⟨bin_contains 6 (by norm_num) hx, bin_contains 6 (by norm_num) hy⟩

theorem full_square_sound {leaf : Box → Bool} {P : ℝ → ℝ → Prop}
    (leaf_sound : ∀ b, onBoard b → b.ix ≤ b.iy → leaf b = true →
      ∀ x y, x ≤ y → contains b x y → P x y)
    (swap : ∀ x y, P x y → P y x) {fuel : ℕ} (hc : checkRoots leaf fuel = true)
    {x y : ℝ} (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) : P x y := by
  rcases le_total x y with hxy | hyx
  · exact upper_triangle_sound leaf_sound hc hx hy hxy
  · exact swap y x (upper_triangle_sound leaf_sound hc hy hx hyx)

def slopeCount (b : Box) : ℕ := 16 * 2^b.level

def checkBins (accept : Box → ℕ → Bool) (b : Box) : Bool :=
  decide (∀ j : Fin (slopeCount b), accept b j.val = true)

theorem slope_bins_sound {accept : Box → ℕ → Bool} {P : ℝ → Prop} (b : Box)
    (hc : checkBins accept b = true)
    (hs : ∀ j : Fin (slopeCount b), accept b j.val = true →
      ∀ m, cellContains (slopeCount b) j.val m → P m)
    {m : ℝ} (hm : m ∈ Set.Icc 0 1) : P m := by
  have hN : 0 < slopeCount b := by unfold slopeCount; positivity
  let j := bin (slopeCount b) hN m
  exact hs j ((of_decide_eq_true hc) j) m (bin_contains _ hN hm)

/-- Convert a dyadic box to the coordinates of the published integer ray
algorithm. The integer board has six blocks of side `2^15`. -/
def integerWidth (b : Box) : ℕ := 2^(15-b.level)

def integerBox (b : Box) : Wavefront.IntegerRay.Box :=
  ⟨b.ix * integerWidth b, b.iy * integerWidth b, integerWidth b⟩

theorem resolution_mul_width (b : Box) (hl : b.level ≤ 15) :
    resolution b * integerWidth b = Wavefront.IntegerRay.M := by
  simp only [resolution, integerWidth, Nat.mul_assoc, ← Nat.pow_add]
  rw [show b.level + (15-b.level) = 15 by omega]
  decide

theorem integer_box_onBoard {b : Box} (hb : onBoard b) (hl : b.level ≤ 15) :
    (integerBox b).x + (integerBox b).width ≤ Wavefront.IntegerRay.M ∧
    (integerBox b).y + (integerBox b).width ≤ Wavefront.IntegerRay.M := by
  have aux (i : ℕ) (hi : i < resolution b) :
      i * integerWidth b + integerWidth b ≤ Wavefront.IntegerRay.M := by
    rw [← resolution_mul_width b hl, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hi
  exact ⟨aux _ hb.1,aux _ hb.2⟩

theorem integer_box_contains {b : Box} (hl : b.level ≤ 15) {x y : ℝ}
    (h : contains b x y) :
    ((integerBox b).x : ℝ) ≤ Wavefront.IntegerRay.M*x ∧
    (Wavefront.IntegerRay.M:ℝ)*x ≤ (integerBox b).x + ((integerBox b).width:ℝ) ∧
    ((integerBox b).y : ℝ) ≤ Wavefront.IntegerRay.M*y ∧
    (Wavefront.IntegerRay.M:ℝ)*y ≤ (integerBox b).y + ((integerBox b).width:ℝ) := by
  have hr : (resolution b : ℝ) * integerWidth b = Wavefront.IntegerRay.M := by
    exact_mod_cast resolution_mul_width b hl
  have hw : (0:ℝ) ≤ integerWidth b := by positivity
  have aux (i : ℕ) (u : ℝ) (hu : cellContains (resolution b) i u) :
      (i:ℝ)*integerWidth b ≤ (Wavefront.IntegerRay.M:ℝ)*u ∧
      (Wavefront.IntegerRay.M:ℝ)*u ≤ (i:ℝ)*integerWidth b + integerWidth b := by
    rw [← hr]
    have h1 := mul_le_mul_of_nonneg_right hu.1 hw
    have h2 := mul_le_mul_of_nonneg_right hu.2 hw
    constructor <;> linarith
  obtain ⟨hx,hx'⟩ := aux b.ix x h.1
  obtain ⟨hy,hy'⟩ := aux b.iy y h.2
  simpa only [integerBox, Nat.cast_mul] using And.intro hx ⟨hx',hy,hy'⟩

def scoreLeaf (peak : ℕ) (b : Box) : Bool :=
  decide (b.level ≤ 11 ∧ Wavefront.IntegerRay.score (integerBox b) (slopeCount b) ≤ peak*slopeCount b)

/-- Evaluating this Boolean executes the integer score on the visited boxes. -/
def verifyScore (peak : ℕ) : Bool := checkRoots (scoreLeaf peak) 11

theorem score_upper_triangle {P : ℝ → ℝ → Prop} (peak : ℕ)
    (hcheck : verifyScore peak = true)
    (hleaf : ∀ b : Box, onBoard b → b.ix ≤ b.iy → b.level ≤ 11 →
      Wavefront.IntegerRay.score (integerBox b) (slopeCount b) ≤ peak*slopeCount b →
      ∀ x y, x ≤ y → contains b x y → P x y) {x y : ℝ}
    (hx : x ∈ Set.Icc 0 1) (hy : y ∈ Set.Icc 0 1) (hxy : x ≤ y) : P x y := by
  apply upper_triangle_sound (leaf := scoreLeaf peak) (fuel := 11) _ hcheck hx hy hxy
  intro b hboard ho hb
  obtain ⟨hl,hs⟩ := of_decide_eq_true hb
  exact hleaf b hboard ho hl hs

end Wavefront.BoxCover
end Radial1505

/- FastIntegerRay -/
namespace Radial1505
namespace Wavefront.FastIntegerRay

open IntegerRay

def natSum (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => Nat.add (natSum f lo k) (f (Nat.add lo k))

def lowJump (x y d N a j L : ℕ) (up : Bool) : ℕ :=
  if j = y / Q then L
  else if up then x + (N * (j * Q - (y + d))) / (a + 1)
  else if a = 0 then M
  else x + d + (N * (j * Q - y) + a - 1) / a

def unsignedStrip (x y d N a startX : ℕ) (r s : Bool) (i : ℕ) : ℕ :=
  let L := max startX (i * Q)
  let R := (i + 1) * Q
  let first := y / Q
  natSum (fun j =>
    let old := if j = first then 0 else cellHeight r s i (j - 1)
    let v := cellHeight r s i j
    let cut := lowJump x y d N a j L (decide (old < v))
    let width := R - min R (max L cut)
    (31 * Q + v * width) - old * width) first (7 - first)

def fastRay (B : Box) (N a : ℕ) (r s : Bool) : ℤ :=
  let x := reflect r B.x B.width
  let y := reflect s B.y B.width
  let u := start x y B.width N a r s
  let i := u / Q
  let offset := 31 * Q * (7 - y / Q) * (6 - i)
  let plus := natSum (unsignedStrip x y B.width N a u r s) i (6 - i)
  (plus : ℤ) - offset

def fastScore (B : Box) (N : ℕ) : ℕ :=
  let part := fun axis neg =>
    let T := transpose B axis
    natSum (fun a =>
      let z := min (31 * (M : ℤ)) (fastRay T N a false neg + fastRay T N a true (!neg))
      z.natAbs ^ 2) 0 N
  (part 0 true + part 0 false) + (part 1 true + part 1 false)

theorem natSum_eq (f : ℕ → ℕ) (lo len : ℕ) :
    natSum f lo len = rangeSum f lo len := by
  induction len with
  | zero => rfl
  | succ k ih => exact congrArg (· + f (lo + k)) ih

private theorem sum_shift (f : ℕ → ℤ) (g : ℕ → ℕ) (offset : ℤ)
    (he : ∀ i, (g i : ℤ) = f i + offset) (lo len : ℕ) :
    (natSum g lo len : ℤ) = rangeSum f lo len + offset * len := by
  induction len with
  | zero => simp [natSum, rangeSum]
  | succ k ih =>
    change (↑(natSum g lo k + g (lo + k)) : ℤ) =
      rangeSum f lo k + f (lo + k) + offset * ↑(k + 1)
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, ih, he]
    ring

private theorem shifted_term (v old width : ℕ) (ho : old ≤ 31) (hw : width ≤ Q) :
    ((31 * Q + v * width - old * width : ℕ) : ℤ) =
      ((v : ℤ) - old) * width + (31 * Q : ℕ) := by
  have h := (Nat.mul_le_mul ho hw).trans (Nat.le_add_right (31 * Q) (v * width))
  rw [Nat.cast_sub h]
  push_cast
  ring

private theorem height_le (r s : Bool) (i j : ℕ) : cellHeight r s i j ≤ 31 := by
  unfold cellHeight
  split
  · exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 32))
  · decide

private theorem lowJump_eq (x y d N a j L v old : ℕ) :
    lowJump x y d N a j L (decide (old < v)) = crossing x y d N a j L ((v : ℤ) - old) := by
  simp [lowJump, crossing]

theorem unsignedStrip_eq (x y d N a startX : ℕ) (r s : Bool) (i : ℕ) :
    (unsignedStrip x y d N a startX r s i : ℤ) =
      strip x y d N a startX r s i + ((31 * Q : ℕ) : ℤ) * (7 - y / Q : ℕ) := by
  unfold unsignedStrip strip
  apply sum_shift
  intro j
  dsimp only
  rw [lowJump_eq]
  apply shifted_term
  · split
    · decide
    · apply height_le
  · have hl : i * Q ≤ max startX (i * Q) := le_max_right _ _
    have hr : (i + 1) * Q = i * Q + Q := Nat.succ_mul _ _
    omega

theorem fastRay_eq (B : Box) (N a : ℕ) (r s : Bool) :
    fastRay B N a r s = ray B N a r s := by
  unfold fastRay ray
  dsimp only
  rw [sum_shift _ _ _ (unsignedStrip_eq _ _ _ _ _ _ _ _)]
  push_cast
  ring

theorem fastScore_eq (B : Box) (N : ℕ) : fastScore B N = score B N := by
  simp only [fastScore, score, chord, binBound, natSum_eq, fastRay_eq]

end Wavefront.FastIntegerRay
end Radial1505

/- CornerScore -/
namespace Radial1505
/-! Four-corner integer scores for spatial interpolation of a ray. The original
corner order is lower left, lower right, upper left, upper right. Axis exchange
and reflections act on site coordinates while preserving those four labels. -/

namespace Wavefront.CornerScore

open IntegerRay

structure Four (α : Type*) where
  ll : α
  lr : α
  ul : α
  ur : α

namespace Four

def get {α : Type*} (p : Four α) (z : Fin 4) : α := ![p.ll,p.lr,p.ul,p.ur] z
def fill {α : Type*} (a : α) : Four α := ⟨a,a,a,a⟩
def map {α β : Type*} (f : α → β) (p : Four α) : Four β :=
  ⟨f p.ll, f p.lr, f p.ul, f p.ur⟩
def zip {α β γ : Type*} (f : α → β → γ) (p : Four α) (q : Four β) : Four γ :=
  ⟨f p.ll q.ll, f p.lr q.lr, f p.ul q.ul, f p.ur q.ur⟩
def sum {α : Type*} [Add α] (p : Four α) : α := (p.ll + p.lr) + (p.ul + p.ur)
def add {α : Type*} [Add α] (p q : Four α) : Four α := zip (· + ·) p q
def maxEntry (p : Four ℕ) : ℕ := max (max p.ll p.lr) (max p.ul p.ur)

theorem get_map {α β : Type*} (f : α → β) (p : Four α) (z : Fin 4) :
    (map f p).get z = f (p.get z) := by fin_cases z <;> rfl

theorem get_zip {α β γ : Type*} (f : α → β → γ) (p : Four α) (q : Four β) (z : Fin 4) :
    (zip f p q).get z = f (p.get z) (q.get z) := by fin_cases z <;> rfl

theorem get_fill {α : Type*} (a : α) (z : Fin 4) : (fill a).get z = a := by
  fin_cases z <;> rfl

theorem get_le_max (p : Four ℕ) (z : Fin 4) : p.get z ≤ p.maxEntry := by
  fin_cases z <;> simp [get, maxEntry]

end Four

def ceilDiv (a b : ℤ) : ℤ := -((-a) / b)

def vertexOffset (axis : Fin 2) (d : ℤ) : Four ℤ :=
  if axis.val = 0 then ⟨0,d,0,d⟩ else ⟨0,0,d,d⟩

def coordinates (b : IntegerRay.Box) (axis : Fin 2) (r s : Bool) : Four ℤ × Four ℤ :=
  let t := transpose b axis
  let xs := (vertexOffset axis b.width).map (fun d => if r then (M : ℤ) - t.x - d else t.x + d)
  let ys := (if axis.val = 0 then Four.mk (0 : ℤ) 0 b.width b.width else
    Four.mk 0 b.width 0 b.width).map (fun d => if s then (M : ℤ) - t.y - d else t.y + d)
  (xs,ys)

structure Setup where
  xs : Four ℤ
  ys : Four ℤ
  down : Four ℤ
  up : Four ℤ
  firstRow : ℕ

def setup (b : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (r s : Bool) : Setup :=
  let (xs,ys) := coordinates b axis r s
  let num := Four.zip (fun x y => 2 * (N : ℤ) *
    (N * ((corner r : ℤ) - x) + ((if s then a + 1 else a : ℕ) : ℤ) * ((corner s : ℤ) - y))) xs ys
  let denom : ℤ := N * (N : ℤ) + (a + 1 : ℤ) ^ 2
  ⟨xs,ys,Four.zip (fun x v => x + v / denom) xs num,
    Four.zip (fun x v => x + ceilDiv v denom) xs num,
    (reflect s (transpose b axis).y b.width) / Q⟩

/-- Candidate affine upper envelopes after taking their positive parts.
Strict comparison keeps the earliest candidate on ties. -/
def betterUpper (current next : Four ℤ) : Four ℤ :=
  let trial := next.map (max 0)
  if trial.sum < current.sum then trial else current

def takeLower (candidate : Four ℤ) : Four ℤ :=
  if 0 < candidate.sum then candidate else Four.fill 0

def crossingVec (p : Setup) (N a j : ℕ) (positive : Bool) : Four ℤ :=
  let numerator := p.ys.map (fun y => (N : ℤ) * (j * (Q : ℤ) - y))
  if positive then Four.zip (fun x v => x + v / ((a : ℤ) + 1)) p.xs numerator
  else if a = 0 then Four.fill M
  else Four.zip (fun x v => x + ceilDiv v a) p.xs numerator

def remaining (R : ℤ) (positions : Four ℤ) : Four ℤ := positions.map (R - ·)

def jumpVec (p : Setup) (N a i j : ℕ) (r s : Bool) : Four ℤ :=
  let old := if j = p.firstRow then 0 else cellHeight r s i (j - 1)
  let c : ℤ := (cellHeight r s i j : ℤ) - old
  if c = 0 then Four.fill 0 else
    let R : ℤ := (i + 1) * Q
    let base : Four ℤ := Four.fill Q
    let rx := remaining R p.xs
    let upper := 0 < c
    let rs := remaining R (if upper then p.down else p.up)
    let tail := if upper then
        let best := betterUpper (betterUpper base rx) rs
        if j = p.firstRow then best else betterUpper best (remaining R (crossingVec p N a j true))
      else
        let lo := Four.zip min (Four.zip min base rx) rs
        if j = p.firstRow then takeLower lo else
          takeLower (Four.zip min lo (remaining R (crossingVec p N a j false)))
    tail.map (c * ·)

def fourSum {α : Type*} [AddZeroClass α] (f : ℕ → Four α) (lo : ℕ) : ℕ → Four α
  | 0 => Four.fill 0
  | k + 1 => (fourSum f lo k).add (f (lo + k))

theorem fourSum_get {α : Type*} [AddCommMonoid α] (f : ℕ → Four α) (lo n : ℕ) (z : Fin 4) :
    (fourSum f lo n).get z = ∑ i ∈ Finset.range n, (f (lo+i)).get z := by
  induction n with
  | zero => simp [fourSum, Four.get_fill]
  | succ k ih => rw [fourSum, Four.add, Four.get_zip, ih, Finset.sum_range_succ]

def rayVec (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (r s : Bool) : Four ℤ :=
  let p := setup B N a axis r s
  fourSum (fun i => fourSum (fun j => jumpVec p N a i j r s) p.firstRow (7 - p.firstRow)) 0 6

def squareVec (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (neg : Bool) : Four ℕ :=
  let z := (rayVec B N a axis false neg).add (rayVec B N a axis true (!neg))
  let sq := z.map (fun x => x.natAbs ^ 2)
  let cap := (31 * M) ^ 2
  if 4 * cap < sq.sum then Four.fill cap else sq

def totals (B : IntegerRay.Box) (N : ℕ) : Four ℕ :=
  let part := fun axis neg => fourSum (fun a => squareVec B N a axis neg) 0 N
  ((part 0 true).add (part 0 false)).add ((part 1 true).add (part 1 false))

def score (B : IntegerRay.Box) (N : ℕ) : ℕ := (totals B N).maxEntry

theorem vertex_total_le_score (B : IntegerRay.Box) (N : ℕ) (z : Fin 4) :
    (∑ axis, ∑ neg, ∑ a ∈ Finset.range N, (squareVec B N a axis neg).get z) ≤ score B N := by
  have h := (totals B N).get_le_max z
  change _ ≤ (totals B N).maxEntry
  convert! h using 1
  simp [totals, Four.add, Four.get_zip, fourSum_get, Fin.sum_univ_two]

end Wavefront.CornerScore
end Radial1505

/- CornerBlocks -/
namespace Radial1505
/-! Independent contiguous angular blocks permit bounded-memory rechecking
of a large integer upper sum. -/
namespace Wavefront.CornerScore

deriving instance DecidableEq for Four

theorem Four.eq_of_get {α : Type*} {x y : Four α} (h : ∀ i, x.get i = y.get i) : x = y := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  cases x
  cases y
  congr

def block (B : IntegerRay.Box) (N lo len : ℕ) : Four ℕ :=
  let part := fun axis neg => fourSum (fun a => squareVec B N a axis neg) lo len
  ((part 0 true).add (part 0 false)).add ((part 1 true).add (part 1 false))

theorem block_add (B : IntegerRay.Box) (N lo n m : ℕ) :
    block B N lo (n+m) = (block B N lo n).add (block B N (lo+n) m) := by
  apply Four.eq_of_get
  intro v
  simp only [block,Four.add,Four.get_zip,fourSum_get,Finset.sum_range_add,Nat.add_assoc]
  omega

theorem join_blocks {B : IntegerRay.Box} {N lo n m : ℕ} {u w : Four ℕ}
    (h₁ : block B N lo n = u) (h₂ : block B N (lo+n) m = w) :
    block B N lo (n+m) = u.add w := by rw [block_add,h₁,h₂]

theorem score_of_block {B : IntegerRay.Box} {N : ℕ} {w : Four ℕ}
    (h : block B N 0 N = w) : score B N = w.maxEntry := by
  change (block B N 0 N).maxEntry = w.maxEntry
  rw [h]

end Wavefront.CornerScore
end Radial1505

/- CornerInterpolation -/
namespace Radial1505
/-! Shared spatial corner interpolation for the signed angular certificate.
Vertices are ordered lower-left, lower-right, upper-left, upper-right. -/

open Finset MeasureTheory Set
namespace Wavefront.Corners

structure Blend where
  weight : Fin 4 → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  total : ∑ i, weight i = 1

noncomputable def Blend.avg (w : Blend) (v : Fin 4 → ℝ) : ℝ :=
  ∑ i, w.weight i * v i

theorem Blend.mono (w : Blend) {u v : Fin 4 → ℝ} (h : ∀ i, u i ≤ v i) :
    w.avg u ≤ w.avg v :=
  sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (w.nonneg i))

theorem Blend.const (w : Blend) (c : ℝ) : w.avg (fun _ => c) = c := by
  rw [Blend.avg, ← sum_mul, w.total, one_mul]

theorem Blend.smul (w : Blend) (c : ℝ) (v : Fin 4 → ℝ) :
    w.avg (fun i => c*v i) = c*w.avg v := by
  simp only [Blend.avg, Finset.mul_sum]
  apply sum_congr rfl
  intro i _; ring

theorem Blend.add (w : Blend) (u v : Fin 4 → ℝ) :
    w.avg (fun i => u i+v i) = w.avg u + w.avg v := by simp [Blend.avg, mul_add, sum_add_distrib]

theorem Blend.sum {ι : Type*} (w : Blend) (S : Finset ι) (V : ι → Fin 4 → ℝ) :
    w.avg (fun i => ∑ j ∈ S, V j i) = ∑ j ∈ S, w.avg (V j) := by
  simp only [Blend.avg, Finset.mul_sum]
  exact sum_comm

theorem Blend.jensen_square (w : Blend) (v : Fin 4 → ℝ) :
    (w.avg v)^2 ≤ w.avg (fun i => (v i)^2) := by
  let a := w.avg v
  have hnon := w.mono (u := fun _ => 0) (v := fun i => (v i-a)^2) (fun i => sq_nonneg _)
  rw [w.const] at hnon
  have h : (fun i => (v i-a)^2) = fun i => (v i)^2 + ((-2*a)*v i + a^2) := by
    funext i; ring
  rw [h, w.add, w.add, w.smul, w.const] at hnon
  change a^2 ≤ _
  change 0 ≤ _ + ((-2*a)*a+a^2) at hnon
  linarith

noncomputable def bilinear (u v : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (hv : v ∈ Icc (0:ℝ) 1) : Blend where
  weight := ![(1-u)*(1-v), u*(1-v), (1-u)*v, u*v]
  nonneg := by
    rcases hu with ⟨hu₀,hu₁⟩
    rcases hv with ⟨hv₀,hv₁⟩
    intro i
    fin_cases i <;> simp <;> apply mul_nonneg <;> linarith
  total := by simp [Fin.sum_univ_succ]; ring

def cornerX (X d : ℝ) : Fin 4 → ℝ := ![X,X+d,X,X+d]
def cornerY (Y d : ℝ) : Fin 4 → ℝ := ![Y,Y,Y+d,Y+d]

theorem bilinear_affine (X Y d u v A B C : ℝ) (hu : u ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) :
    (bilinear u v hu hv).avg (fun i => A*cornerX X d i + B*cornerY Y d i + C) =
      A*(X+u*d) + B*(Y+v*d) + C := by
  simp [Blend.avg, bilinear, cornerX, cornerY, Fin.sum_univ_succ]
  ring

def min4 (A : Fin 4 → ℝ) : ℝ := min (min (A 0) (A 1)) (min (A 2) (A 3))

theorem min4_le (A : Fin 4 → ℝ) (j : Fin 4) : min4 A ≤ A j := by
  fin_cases j <;> unfold min4 <;> grind

theorem le_min4 {a : ℝ} {A : Fin 4 → ℝ} (h : ∀ j, a ≤ A j) : a ≤ min4 A :=
  le_min (le_min (h 0) (h 1)) (le_min (h 2) (h 3))

noncomputable def vertexJump (δ : ℝ) (pick : Fin 4) (useLower : Bool)
    (hi lo : Fin 4 → Fin 4 → ℝ) (v : Fin 4) : ℝ :=
  if 0 < δ then δ * max 0 (hi pick v)
  else δ * (if useLower then min4 (fun k => lo k v) else 0)

/-- Every fixed choice of the positive-jump branch and of the lower proxy
for a negative jump is valid throughout the box. Numerical minimization
merely improves the resulting bound. -/
theorem signed_jump_major (w : Blend) (δ : ℝ) (pick : Fin 4) (useLower : Bool)
    (A : Fin 4 → ℝ) (av hi lo : Fin 4 → Fin 4 → ℝ) (ha : ∀ k, A k = w.avg (av k))
    (hhi : ∀ k v, av k v ≤ hi k v) (hlo : ∀ k v, lo k v ≤ av k v) :
    δ * max 0 (min4 A) ≤ w.avg (vertexJump δ pick useLower hi lo) := by
  change δ * max 0 (min4 A) ≤ w.avg (fun v =>
    if 0 < δ then δ * max 0 (hi pick v)
    else δ * (if useLower then min4 (fun k => lo k v) else 0))
  by_cases hδ : 0 < δ
  · simp only [ite_eq_left hδ, w.smul]
    apply mul_le_mul_of_nonneg_left _ hδ.le
    apply max_le
    · exact (w.const 0).ge.trans (w.mono (fun _ => le_max_left _ _))
    · apply (min4_le A pick).trans
      rw [ha]
      exact w.mono (fun i => (hhi pick i).trans (le_max_right _ _))
  · simp only [ite_eq_right hδ, w.smul]
    apply mul_le_mul_of_nonpos_left _ (le_of_not_gt hδ)
    cases useLower with
    | false => simp [w.const]
    | true =>
      apply le_trans _ (le_max_right _ _)
      apply le_min4
      intro k
      rw [ha]
      exact w.mono (fun i => (min4_le (fun j => lo j i) k).trans (hlo k i))

/-- One common decision may cap a whole slope bin by the chord bound.
Without that decision Jensen bounds the squared convex average. -/
theorem square_bound (w : Blend) {f C : ℝ} (v : Fin 4 → ℝ) (useCap : Bool)
    (hf : 0 ≤ f) (hc : f ≤ C) (hv : f ≤ w.avg v) :
    f^2 ≤ w.avg (fun z => if useCap then C^2 else (v z)^2) := by
  cases useCap with
  | true => simpa [w.const] using pow_le_pow_left₀ hf hc 2
  | false => exact (pow_le_pow_left₀ hf hv 2).trans (w.jensen_square v)

theorem energy_of_corner_scores (w : Blend) {N M : ℕ} (hn : 0 < N) (hm : 0 < M)
    (f : Fin 2 → ℝ → ℝ) (Z : Fin 2 → Bool → ℕ → Fin 4 → ℕ) (peak : ℕ)
    (hf : ∀ axis, IntervalIntegrable (fun u => (f axis u)^2) volume (-1) 1)
    (hb : ∀ axis neg i, i < N → ∀ u ∈ Ioo ((i : ℝ)/N) (((i:ℝ)+1)/N),
      0 ≤ f axis (Angular.signedSlope neg u) ∧
      (10*M*f axis (Angular.signedSlope neg u))^2 ≤ w.avg (fun v => Z axis neg i v))
    (hscore : ∀ v, (∑ axis, ∑ neg, ∑ i ∈ range N, Z axis neg i v) ≤ N*peak) :
    Angular.angularEnergy f ≤ (peak:ℝ)/(100*M^2) := by
  let S axis neg i := w.avg (fun v => (Z axis neg i v : ℝ))
  have hnR : (0:ℝ) < N := by exact_mod_cast hn
  have hmR : (0:ℝ) < M := by exact_mod_cast hm
  have hnn axis neg i : 0 ≤ S axis neg i := by
    rw [← w.const 0]
    exact w.mono (fun v => Nat.cast_nonneg _)
  have hbound axis neg i (hi : i < N) u (hu : u ∈ Ioo ((i:ℝ)/N) (((i:ℝ)+1)/N)) :
      0 ≤ f axis (Angular.signedSlope neg u) ∧
      f axis (Angular.signedSlope neg u) ≤ Real.sqrt (S axis neg i)/(10*(M:ℝ)) := by
    obtain ⟨hpos,h⟩ := hb axis neg i hi u hu
    refine ⟨hpos, (le_div_iff₀ (by positivity)).mpr ?_⟩
    rw [mul_comm]
    exact (Real.le_sqrt (by positivity) (hnn axis neg i)).mpr h
  have integ := Angular.energy_le_bins hn f _ hf hbound
  have hsum : (∑ axis, ∑ neg, ∑ i ∈ range N, S axis neg i) ≤ (N:ℝ)*peak := by
    calc
      _ = w.avg (fun v => ∑ axis, ∑ neg, ∑ i ∈ range N, (Z axis neg i v:ℝ)) := by
        simp only [w.sum, S]
      _ ≤ w.avg (fun _ => (N:ℝ)*peak) := w.mono (fun v => by exact_mod_cast hscore v)
      _ = _ := w.const _
  simp only [div_pow, Real.sq_sqrt (hnn _ _ _), ← Finset.sum_div] at integ
  apply integ.trans
  calc
    _ ≤ ((N:ℝ)*peak)/(10*(M:ℝ))^2 / (N:ℝ) :=
      div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hsum (by positivity)) hnR.le
    _ = _ := by field_simp; ring

end Wavefront.Corners
end Radial1505

/- CornerChoices -/
namespace Radial1505
/-! Each signed four-corner jump uses one common branch across the four
vertices. The redundant fourth branch in the first row equals the strip width. -/

namespace Wavefront.CornerScore

open IntegerRay

def jumpHeight (p : Setup) (i j : ℕ) (r s : Bool) : ℤ :=
  (cellHeight r s i j : ℤ) - (if j = p.firstRow then 0 else cellHeight r s i (j-1) : ℕ)

def branchVectors (p : Setup) (N a i j : ℕ) (upper : Bool) : Fin 4 → Four ℤ :=
  let R : ℤ := (i+1)*Q
  ![Four.fill Q, remaining R p.xs, remaining R (if upper then p.down else p.up),
    if j = p.firstRow then Four.fill Q else remaining R (crossingVec p N a j upper)]

def bounds (p : Setup) (N a i j : ℕ) (upper : Bool) (k v : Fin 4) : ℝ :=
  ((branchVectors p N a i j upper k).get v : ℝ)

private theorem better_cases (x y : Four ℤ) :
    betterUpper x y = x ∨ betterUpper x y = y.map (max 0) := by
  by_cases h : (y.map (max 0)).sum < x.sum <;> simp [betterUpper,h]

private theorem upper_choice (f : Prop) [Decidable f] (x s t : Four ℤ) :
    let b := Four.fill (Q : ℤ)
    let u := betterUpper (betterUpper b x) s
    ∃ k : Fin 4, (if f then u else betterUpper u t) =
      (![b,x,s,if f then b else t] k).map (max 0) := by
  let b := Four.fill (Q : ℤ)
  let u := betterUpper (betterUpper b x) s
  change ∃ k : Fin 4, (if f then u else betterUpper u t) = _
  have hu : u = b ∨ u = x.map (max 0) ∨ u = s.map (max 0) := by
    rcases better_cases (betterUpper b x) s with h | h
    · rcases better_cases b x with e | e
      · exact Or.inl (h.trans e)
      · exact Or.inr (Or.inl (h.trans e))
    · exact Or.inr (Or.inr h)
  have haveU : ∃ k : Fin 4, u = (![b,x,s,if f then b else t] k).map (max 0) := by
    rcases hu with e | e | e
    · exact ⟨0,e⟩
    · exact ⟨1,e⟩
    · exact ⟨2,e⟩
  by_cases hf : f
  · rw [ite_eq_left hf]
    exact haveU
  · rw [ite_eq_right hf]
    rcases better_cases u t with e | e
    · rw [e]
      exact haveU
    · refine ⟨3,?_⟩
      change betterUpper u t = (if f then b else t).map (max 0)
      simpa only [ite_eq_right hf] using e

private theorem lower_choice (f : Prop) [Decidable f] (x s t : Four ℤ) :
    let b := Four.fill (Q : ℤ)
    let l := Four.zip min (Four.zip min b x) s
    let m : Fin 4 → Four ℤ := ![b,x,s,if f then b else t]
    ∃ choose : Bool, ∀ v, ((if f then takeLower l else takeLower (Four.zip min l t)).get v) =
      if choose then min (min ((m 0).get v) ((m 1).get v)) (min ((m 2).get v) ((m 3).get v))
      else 0 := by
  let b := Four.fill (Q : ℤ)
  let l := Four.zip min (Four.zip min b x) s
  let c := if f then l else Four.zip min l t
  refine ⟨decide (0 < c.sum),?_⟩
  intro v
  change (if f then takeLower l else takeLower (Four.zip min l t)).get v =
    if decide (0 < c.sum) then min (min (b.get v) (x.get v))
      (min (s.get v) ((if f then b else t).get v)) else 0
  by_cases hf : f <;> by_cases hc : 0 < c.sum <;>
    simp only [c,hf,ite_true,ite_false] at hc <;>
    simp only [c,hf,ite_true,ite_false,takeLower,hc,decide_true,decide_false,Bool.false_eq_true,
      l,Four.get_zip,Four.get_fill] <;> grind

/-- Every vertex uses the same candidate and the same decision to take a
strictly positive total lower proxy. Both witnesses may vary between jumps. -/
theorem jumpVec_eq_vertexJump (p : Setup) (N a i j : ℕ) (r s : Bool) :
    ∃ pick : Fin 4, ∃ useLower : Bool, ∀ v,
      ((jumpVec p N a i j r s).get v : ℝ) =
        Corners.vertexJump (jumpHeight p i j r s : ℝ) pick useLower
          (bounds p N a i j true) (bounds p N a i j false) v := by
  let c := jumpHeight p i j r s
  let R : ℤ := (i+1)*Q
  let base : Four ℤ := Four.fill Q
  let x := remaining R p.xs
  have hdef : ((cellHeight r s i j : ℤ) - ↑(if j=p.firstRow then 0 else cellHeight r s i (j-1) : ℕ)) = c := rfl
  by_cases hz : c = 0
  · refine ⟨0,false,?_⟩
    intro v
    change (↑((jumpVec p N a i j r s).get v) : ℝ) = Corners.vertexJump (c:ℝ) _ _ _ _ _
    simp only [jumpVec,hdef,hz,ite_true,
      Four.get_fill,Corners.vertexJump,Int.cast_zero,zero_mul,lt_irrefl,ite_false]
  by_cases hp : 0 < c
  · let sa := remaining R p.down
    let t := remaining R (crossingVec p N a j true)
    obtain ⟨k,hk⟩ := upper_choice (j=p.firstRow) x sa t
    refine ⟨k,false,?_⟩
    intro v
    have hr : (0:ℝ)<c := by exact_mod_cast hp
    change (↑((jumpVec p N a i j r s).get v) : ℝ) = Corners.vertexJump (c:ℝ) _ _ _ _ _
    simp only [jumpVec,hdef,hz,hp,ite_false,ite_true,
      Four.get_map,Corners.vertexJump,hr]
    change (↑(c * (if j=p.firstRow then betterUpper (betterUpper base x) sa
      else betterUpper (betterUpper (betterUpper base x) sa) t).get v) : ℝ) = _
    rw [hk,Four.get_map]
    push_cast
    rfl
  · let sa := remaining R p.up
    let t := remaining R (crossingVec p N a j false)
    obtain ⟨b,hb⟩ := lower_choice (j=p.firstRow) x sa t
    refine ⟨0,b,?_⟩
    intro v
    have hr : ¬ (0:ℝ)<c := by exact_mod_cast hp
    change (↑((jumpVec p N a i j r s).get v) : ℝ) = Corners.vertexJump (c:ℝ) _ _ _ _ _
    simp only [jumpVec,hdef,hz,hp,ite_false,
      Four.get_map,Corners.vertexJump,hr]
    change (↑(c * (if j=p.firstRow then takeLower (Four.zip min (Four.zip min base x) sa)
      else takeLower (Four.zip min (Four.zip min (Four.zip min base x) sa) t)).get v) : ℝ) = _
    rw [hb]
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,Corners.min4,Int.cast_mul,
      Int.cast_min,Int.cast_zero]; rfl

end Wavefront.CornerScore
end Radial1505

/- FastCornerScore -/
namespace Radial1505
/-! Zero columns and zero tails of the four-corner certificate have no
effect on any spatial vertex. -/
namespace Wavefront.CornerScore

open IntegerRay

private abbrev zeroVec : Four ℤ := Four.fill 0
private def nonneg4 (p : Four ℤ) : Prop := 0 ≤ p.ll ∧ 0 ≤ p.lr ∧ 0 ≤ p.ul ∧ 0 ≤ p.ur
private def nonpos4 (p : Four ℤ) : Prop := p.ll ≤ 0 ∧ p.lr ≤ 0 ∧ p.ul ≤ 0 ∧ p.ur ≤ 0

def minimum (p : Four ℤ) : ℤ := min (min p.ll p.lr) (min p.ul p.ur)

private theorem remaining_nonpos (R : ℤ) (p : Four ℤ) (h : R ≤ minimum p) :
    nonpos4 (remaining R p) := by
  simp [minimum,le_min_iff] at h
  simpa [nonpos4,remaining,Four.map,sub_nonpos] using h

private theorem sum_nonneg {p : Four ℤ} (h : nonneg4 p) : 0 ≤ p.sum := by
  unfold nonneg4 at h
  unfold Four.sum
  omega

private theorem zero_of_nonpos_sum {p : Four ℤ} (h : nonneg4 p) (e : p.sum ≤ 0) : p = zeroVec := by
  cases p with
  | mk a b c d =>
    change 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d at h
    change (a+b)+(c+d) ≤ 0 at e
    change Four.mk a b c d = Four.mk 0 0 0 0
    congr <;> omega

private theorem clip_nonneg (q : Four ℤ) : nonneg4 (q.map (max 0)) := by
  simp [nonneg4,Four.map]

private theorem clip_zero {q : Four ℤ} (h : nonpos4 q) : q.map (max 0) = zeroVec := by
  simp only [nonpos4] at h
  simp [Four.map,Four.fill,h]

private theorem better_nonneg {p : Four ℤ} (hp : nonneg4 p) (q : Four ℤ) :
    nonneg4 (betterUpper p q) := by
  by_cases h : (q.map (max 0)).sum < p.sum <;> simp [betterUpper,h,clip_nonneg,hp]

private theorem better_zero_first (q : Four ℤ) : betterUpper zeroVec q = zeroVec := by
  have h := sum_nonneg (clip_nonneg q)
  simp only [betterUpper,show zeroVec.sum = 0 from rfl,ite_eq_right (not_lt.mpr h)]

private theorem better_zero_second {p q : Four ℤ} (hp : nonneg4 p) (hq : nonpos4 q) :
    betterUpper p q = zeroVec := by
  simp only [betterUpper,clip_zero hq,show zeroVec.sum = 0 from rfl]
  split
  · rfl
  · exact zero_of_nonpos_sum hp (by omega)

private theorem min_nonpos_left {p : Four ℤ} (q : Four ℤ) (h : nonpos4 p) :
    nonpos4 (Four.zip min p q) := by
  simp [Four.zip,nonpos4] at *
  grind

private theorem min_nonpos_right (p : Four ℤ) {q : Four ℤ} (h : nonpos4 q) :
    nonpos4 (Four.zip min p q) := by
  simp [Four.zip,nonpos4] at *
  grind

private theorem take_zero {p : Four ℤ} (h : nonpos4 p) : takeLower p = zeroVec := by
  have hs : ¬ 0 < p.sum := by
    unfold nonpos4 at h
    unfold Four.sum
    omega
  simp [takeLower,hs]

private theorem better_zero_pair (x s : Four ℤ) (h : nonpos4 x ∨ nonpos4 s) :
    betterUpper (betterUpper (Four.fill (Q:ℤ)) x) s = zeroVec := by
  have hb : nonneg4 (Four.fill (Q:ℤ)) := by simp [nonneg4, Four.fill]
  rcases h with hx | hs
  · rw [better_zero_second hb hx,better_zero_first]
  · exact better_zero_second (better_nonneg hb _) hs

private theorem lower_zero_pair (x s : Four ℤ) (h : nonpos4 x ∨ nonpos4 s) :
    nonpos4 (Four.zip min (Four.zip min (Four.fill (Q:ℤ)) x) s) := by
  rcases h with hx | hs
  · exact min_nonpos_left _ (min_nonpos_right _ hx)
  · exact min_nonpos_right _ hs

def columnThreshold (p : Setup) : ℤ :=
  max (minimum p.xs) (min (minimum p.down) (minimum p.up))

theorem jumpVec_zero_cross (p : Setup) (N a i j : ℕ) (r s : Bool)
    (hj : j ≠ p.firstRow)
    (hpq : ((i:ℤ)+1)*Q ≤ minimum (crossingVec p N a j true))
    (hnq : ((i:ℤ)+1)*Q ≤ minimum (crossingVec p N a j false)) :
    jumpVec p N a i j r s = Four.fill 0 := by
  let c := jumpHeight p i j r s
  have hc : ((cellHeight r s i j : ℤ) - ↑(if j=p.firstRow then 0 else cellHeight r s i (j-1) : ℕ)) = c := rfl
  have map0 : zeroVec.map (c*·) = zeroVec := by simp [Four.map,Four.fill]
  by_cases hz : c=0
  · simp only [jumpVec,hc,hz,ite_true]
  by_cases hp : 0<c
  · have hb : nonneg4 (Four.fill (Q:ℤ)) := by simp [nonneg4, Four.fill]
    simp only [jumpVec,hc,hz,hp,ite_false,ite_true]
    simp only [ite_eq_right hj]
    rw [better_zero_second (better_nonneg (better_nonneg hb _) _) (remaining_nonpos _ _ hpq),map0]
  · simp only [jumpVec,hc,hz,hp,ite_false]
    simp only [ite_eq_right hj]
    rw [take_zero (min_nonpos_right _ (remaining_nonpos _ _ hnq)),map0]

theorem jumpVec_zero_column (p : Setup) (N a i j : ℕ) (r s : Bool)
    (h : ((i:ℤ)+1)*Q ≤ columnThreshold p) : jumpVec p N a i j r s = zeroVec := by
  let R : ℤ := (i+1)*Q
  have hh (t : Bool) : nonpos4 (remaining R p.xs) ∨
      nonpos4 (remaining R (if t then p.down else p.up)) := by
    rcases (le_max_iff.mp h) with hx | hs
    · exact Or.inl (remaining_nonpos _ _ hx)
    · right
      cases t
      · exact remaining_nonpos _ _ (le_min_iff.mp hs).2
      · exact remaining_nonpos _ _ (le_min_iff.mp hs).1
  let c := jumpHeight p i j r s
  have hc : ((cellHeight r s i j : ℤ) - ↑(if j=p.firstRow then 0 else cellHeight r s i (j-1) : ℕ)) = c := rfl
  have map0 : zeroVec.map (c*·) = zeroVec := by simp [Four.map,Four.fill]
  by_cases hz : c=0
  · simp only [jumpVec,hc,hz,ite_true]
  by_cases hp : 0<c
  · have hpos := better_zero_pair _ _ (hh true)
    simp only [ite_true] at hpos
    simp only [jumpVec,hc,hz,hp,ite_false,ite_true]
    rw [hpos,better_zero_first,ite_self,map0]
  · have hneg := lower_zero_pair _ _ (hh false)
    simp only [Bool.false_eq_true,ite_false] at hneg
    simp only [jumpVec,hc,hz,hp,ite_false]
    rw [take_zero hneg,take_zero (min_nonpos_left _ hneg),ite_self,map0]

def fastRayVec (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (r s : Bool) : Four ℤ :=
  let p := setup B N a axis r s
  fourSum (fun i => if ((i:ℤ)+1)*Q ≤ columnThreshold p then zeroVec else
    fourSum (fun j => jumpVec p N a i j r s) p.firstRow (7-p.firstRow)) 0 6

theorem fastRayVec_eq (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (r s : Bool) :
    fastRayVec B N a axis r s = rayVec B N a axis r s := by
  let p := setup B N a axis r s
  apply congrArg (fun f => fourSum f 0 6)
  funext i
  split
  · rename_i h
    apply Four.eq_of_get
    intro v
    have hh (j : ℕ) := jumpVec_zero_column (setup B N a axis r s) N a i j r s h
    simp only [fourSum_get,hh,Four.get_fill,Finset.sum_const_zero]
  · rfl

def fastSquareVec (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (neg : Bool) : Four ℕ :=
  let z := (fastRayVec B N a axis false neg).add (fastRayVec B N a axis true (!neg))
  let sq := z.map (fun x => x.natAbs ^ 2)
  let cap := (31 * M) ^ 2
  if 4 * cap < sq.sum then Four.fill cap else sq

theorem fastSquareVec_eq (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (neg : Bool) :
    fastSquareVec B N a axis neg = squareVec B N a axis neg := by
  simp only [fastSquareVec,squareVec,fastRayVec_eq]

def fastBlock (B : IntegerRay.Box) (N lo len : ℕ) : Four ℕ :=
  let part := fun axis neg => fourSum (fun a => fastSquareVec B N a axis neg) lo len
  ((part 0 true).add (part 0 false)).add ((part 1 true).add (part 1 false))

theorem fastBlock_eq (B : IntegerRay.Box) (N lo len : ℕ) :
    fastBlock B N lo len = block B N lo len := by
  simp only [fastBlock,block,fastSquareVec_eq]

end Wavefront.CornerScore
end Radial1505

/- CornerRows -/
namespace Radial1505
/-! A common linear crossing test eliminates the remaining strip rows whose
four corner tails vanish. It handles the horizontal bin endpoint separately. -/
namespace Wavefront.CornerScore

open IntegerRay

def maximum (p : Four ℤ) : ℤ := max (max p.ll p.lr) (max p.ul p.ur)

private theorem minimum_le_get (p : Four ℤ) (v : Fin 4) : minimum p ≤ p.get v := by
  fin_cases v <;> simp [minimum,Four.get]

private theorem get_le_maximum (p : Four ℤ) (v : Fin 4) : p.get v ≤ maximum p := by
  fin_cases v <;> simp [maximum,Four.get]

private theorem le_minimum {R : ℤ} {p : Four ℤ} (h : ∀ v, R ≤ p.get v) : R ≤ minimum p :=
  le_min (le_min (h 0) (h 1)) (le_min (h 2) (h 3))

private theorem floor_le_ceil_int (u d : ℤ) (hd : 0 < d) : u/d ≤ ceilDiv u d := by
  have hl := (Int.le_ediv_iff_mul_le hd).mp (le_rfl : u/d ≤ u/d)
  have hh := (Int.le_ediv_iff_mul_le hd).mp (le_rfl : (-u)/d ≤ (-u)/d)
  by_contra hn
  unfold ceilDiv at hn
  have hp : 0 < u/d + (-u)/d := by omega
  have hm := mul_pos hp hd
  rw [add_mul] at hm
  omega

def beyondCross (p : Setup) (N a i j : ℕ) : Bool :=
  let R : ℤ := (i+1)*Q
  let d := R-minimum p.xs
  decide (R ≤ M ∧ 0 ≤ d ∧ d*(a+1) ≤ (N:ℤ)*(j*(Q:ℤ)-maximum p.ys))

theorem beyondCross_sound (p : Setup) (N a i j : ℕ) (h : beyondCross p N a i j = true) :
    ((i:ℤ)+1)*Q ≤ minimum (crossingVec p N a j true) ∧
      ((i:ℤ)+1)*Q ≤ minimum (crossingVec p N a j false) := by
  let R : ℤ := (i+1)*Q
  let D := R-minimum p.xs
  obtain ⟨hb,hd,hbeyond⟩ : R ≤ M ∧ 0 ≤ D ∧ D*(a+1) ≤ (N:ℤ)*(j*(Q:ℤ)-maximum p.ys) :=
    of_decide_eq_true h
  have hnum (v : Fin 4) : D*(a+1) ≤ (N:ℤ)*(j*(Q:ℤ)-p.ys.get v) :=
    hbeyond.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left (get_le_maximum _ _) _) (by positivity))
  have hwidth (v : Fin 4) : R-p.xs.get v ≤ D := sub_le_sub_left (minimum_le_get _ _) _
  constructor
  · apply le_minimum
    intro v
    simp only [crossingVec,ite_true,Four.get_zip,Four.get_map]
    apply (sub_le_iff_le_add').1
    apply (Int.le_ediv_iff_mul_le (by positivity : 0 < (a:ℤ)+1)).2
    exact (mul_le_mul_of_nonneg_right (hwidth v) (by positivity)).trans (hnum v)
  · apply le_minimum
    intro v
    by_cases ha : a = 0
    · simpa only [crossingVec,Bool.false_eq_true,ite_false,ite_eq_left ha,Four.get_fill] using hb
    · simp only [crossingVec,Bool.false_eq_true,ite_false,ite_eq_right ha,Four.get_zip,Four.get_map]
      apply (sub_le_iff_le_add').1
      have hapos : 0 < (a:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero ha
      apply le_trans _ (floor_le_ceil_int _ _ hapos)
      apply (Int.le_ediv_iff_mul_le hapos).2
      exact (mul_le_mul_of_nonneg_right (hwidth v) hapos.le).trans
        ((mul_le_mul_of_nonneg_left (by omega : (a:ℤ) ≤ (a:ℤ)+1) hd).trans (hnum v))

def shortJump (p : Setup) (N a i j : ℕ) (r s : Bool) : Four ℤ :=
  if j ≠ p.firstRow ∧ beyondCross p N a i j then Four.fill 0 else jumpVec p N a i j r s

theorem shortJump_eq (p : Setup) (N a i j : ℕ) (r s : Bool) :
    shortJump p N a i j r s = jumpVec p N a i j r s := by
  unfold shortJump
  split
  · rename_i h
    have hc := beyondCross_sound p N a i j h.2
    exact (jumpVec_zero_cross p N a i j r s h.1 hc.1 hc.2).symm
  · rfl

def shortRay (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (r s : Bool) : Four ℤ :=
  let p := setup B N a axis r s
  fourSum (fun i => if ((i:ℤ)+1)*Q ≤ columnThreshold p then Four.fill 0 else
    fourSum (fun j => shortJump p N a i j r s) p.firstRow (7-p.firstRow)) 0 6

theorem shortRay_eq (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (r s : Bool) :
    shortRay B N a axis r s = rayVec B N a axis r s := by
  rw [← fastRayVec_eq]
  simp only [shortRay,fastRayVec,shortJump_eq]

def shortSquare (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (neg : Bool) : Four ℕ :=
  let z := (shortRay B N a axis false neg).add (shortRay B N a axis true (!neg))
  let sq := z.map (fun x => x.natAbs ^ 2)
  let cap := (31 * M) ^ 2
  if 4 * cap < sq.sum then Four.fill cap else sq

theorem shortSquare_eq (B : IntegerRay.Box) (N a : ℕ) (axis : Fin 2) (neg : Bool) :
    shortSquare B N a axis neg = squareVec B N a axis neg := by
  simp only [shortSquare,squareVec,shortRay_eq]

def shortBlock (B : IntegerRay.Box) (N lo len : ℕ) : Four ℕ :=
  let part := fun axis neg => fourSum (fun a => shortSquare B N a axis neg) lo len
  ((part 0 true).add (part 0 false)).add ((part 1 true).add (part 1 false))

theorem shortBlock_eq (B : IntegerRay.Box) (N lo len : ℕ) :
    shortBlock B N lo len = block B N lo len := by
  simp only [shortBlock,block,shortSquare_eq]

end Wavefront.CornerScore
end Radial1505

/- RegionalScores -/
namespace Radial1505
/-! Kernel-verified integer scores for spatial regions of the six-cell array.
Each box may use its own uniform partition of the slope interval. -/

namespace Wavefront.RegionalScores

open BoxCover

def peak : ℕ := 12678736196647

def leaf (b : Box) : Bool :=
  decide (b.level ≤ 11 ∧ ∃ n : Fin 32769, 0 < n.val ∧
    IntegerRay.score (integerBox b) n.val ≤ peak * n.val)

theorem from_score (b : Box) (n depth : ℕ) (hl : b.level ≤ 11)
    (hn : 0 < n) (hmax : n < 32769)
    (hs : IntegerRay.score (integerBox b) n ≤ peak * n) : check leaf depth b = true :=
  check_of_leaf (decide_eq_true ⟨hl, ⟨n, hmax⟩, hn, hs⟩) depth

theorem combine (b : Box) (d : ℕ)
    (h00 : check leaf d (child b 0 0) = true) (h01 : check leaf d (child b 0 1) = true)
    (h10 : check leaf d (child b 1 0) = true) (h11 : check leaf d (child b 1 1) = true) :
    check leaf (d+1) b = true := by
  apply check_of_children
  intro i j
  fin_cases i <;> fin_cases j <;> assumption

end Wavefront.RegionalScores
end Radial1505

/- RegionalWideScores -/
namespace Radial1505
namespace Wavefront.RegionalWideScores

open BoxCover

def peak : ℕ := 328014 * IntegerRay.M ^ 2 / 1000

def leaf (b : Box) : Bool :=
  decide (b.level ≤ 11 ∧ ∃ n : Fin 32769, 0 < n.val ∧
    IntegerRay.score (integerBox b) n.val ≤ peak * n.val)

theorem from_score (b : Box) (n depth : ℕ) (hl : b.level ≤ 11)
    (hn : 0 < n) (hmax : n < 32769)
    (hs : IntegerRay.score (integerBox b) n ≤ peak * n) : check leaf depth b = true :=
  check_of_leaf (decide_eq_true ⟨hl, ⟨n, hmax⟩, hn, hs⟩) depth

theorem combine (b : Box) (d : ℕ)
    (h00 : check leaf d (child b 0 0) = true) (h01 : check leaf d (child b 0 1) = true)
    (h10 : check leaf d (child b 1 0) = true) (h11 : check leaf d (child b 1 1) = true) :
    check leaf (d+1) b = true := by
  apply check_of_children
  intro i j
  fin_cases i <;> fin_cases j <;> assumption

theorem of_strong_leaf {b : Box} (h : RegionalScores.leaf b = true) : leaf b = true := by
  obtain ⟨hl, n, hn, hv⟩ := of_decide_eq_true h
  apply decide_eq_true
  refine ⟨hl, n, hn, hv.trans ?_⟩
  exact Nat.mul_le_mul_right _ (by decide : RegionalScores.peak ≤ peak)

end Wavefront.RegionalWideScores
end Radial1505

/- CornerRegions -/
namespace Radial1505
namespace Wavefront.CornerRegions

open BoxCover

def leaf (b : Box) : Bool :=
  decide (b.level ≤ 11 ∧ ∃ n : Fin 32769, 0 < n.val ∧
    CornerScore.score (integerBox b) n.val ≤ RegionalWideScores.peak * n.val)

theorem from_score (b : Box) (n depth : ℕ) (hl : b.level ≤ 11)
    (hn : 0 < n) (hmax : n < 32769)
    (hs : CornerScore.score (integerBox b) n ≤ RegionalWideScores.peak * n) :
    check leaf depth b = true :=
  check_of_leaf (decide_eq_true ⟨hl, ⟨n, hmax⟩, hn, hs⟩) depth

theorem combine (b : Box) (d : ℕ)
    (h00 : check leaf d (child b 0 0) = true) (h01 : check leaf d (child b 0 1) = true)
    (h10 : check leaf d (child b 1 0) = true) (h11 : check leaf d (child b 1 1) = true) :
    check leaf (d+1) b = true := by
  apply check_of_children
  intro i j
  fin_cases i <;> fin_cases j <;> assumption

end Wavefront.CornerRegions
end Radial1505

/- CornerCompact -/
namespace Radial1505
/-! Small proof terms for concatenating concrete angular blocks. Only the
four counts of each disjoint base block need to appear in the certificate. -/
namespace Wavefront.CornerRegions
open CornerScore BoxCover

theorem chunk {B : IntegerRay.Box} {N lo len : ℕ} (u : Four ℕ) (h : shortBlock B N lo len = u) :
    block B N lo len = u := (shortBlock_eq _ _ _ _).symm.trans h

theorem stitch {B : IntegerRay.Box} {N lo : ℕ} {u w : Four ℕ} (n m : ℕ)
    (hl : block B N lo n = u) (hr : block B N (lo+n) m = w) : block B N lo (n+m) = u.add w :=
  join_blocks hl hr

theorem from_blocks (b : Box) (n depth : ℕ) (hl : b.level ≤ 11)
    (hn : 0 < n) (hmax : n < 32769) {u : Four ℕ} (h : block (integerBox b) n 0 n = u)
    (hu : u.maxEntry ≤ RegionalWideScores.peak*n) : check leaf depth b = true :=
  from_score _ _ _ hl hn hmax (by rw [score_of_block h]; exact hu)

end Wavefront.CornerRegions
end Radial1505

/- CornerRootAssembly -/
namespace Radial1505
/-! Accepting a finite spatial subdivision remains valid after raising the
maximum subdivision depth. This aligns the individual root certificates. -/
namespace Wavefront.BoxCover

theorem check_grow {leaf : Box → Bool} {n m : ℕ} {b : Box} (hnm : n ≤ m)
    (h : check leaf n b = true) : check leaf m b = true := by
  induction n generalizing m b with
  | zero =>
    by_cases hpr : b.iy < b.ix
    · exact check_of_pruning hpr m
    · exact check_of_leaf (by simpa only [check,ite_eq_right hpr] using h) m
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      by_cases hpr : b.iy < b.ix
      · exact check_of_pruning hpr _
      by_cases hl : leaf b = true
      · exact check_of_leaf hl _
      have hnext : ∀ a c : Fin 2, check leaf n (child b a c) = true := by
        simpa [check,hpr,hl] using h
      exact check_of_children (fun a c => ih (by omega) (hnext a c))

end Wavefront.BoxCover

namespace Wavefront.CornerRegions
open BoxCover

end Wavefront.CornerRegions
end Radial1505
