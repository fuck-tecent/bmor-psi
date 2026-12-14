import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part032Uniformization
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part035Reindex
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part091Perfect
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part096Riemann
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part001Poisson
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part019Siegel
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part021ThetaNorm
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part026Plane
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part042Complement
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part048SumTransfer

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Schanuel.Cube.Grid
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Finset
open scoped Classical BigOperators

abbrev Vec := EuclideanSpace ℝ (Fin 2)

/-- Half-open grid. -/
def grid (ι : Type) [Fintype ι] (n : ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun _ => range n

/-- Closed grid. -/
def box (ι : Type) [Fintype ι] (n : ℕ) : Finset (ι → ℕ) := grid ι (n+1)

/-- Unit direction, with arbitrary step length. -/
def step {ι : Type} (i : ι) (k : ℕ) : ι → ℕ := fun j => if j = i then k else 0

variable {ι : Type}

@[simp] lemma step_self (i : ι) (k : ℕ) : step i k i = k := ite_eq_left rfl

lemma step_of_ne {j i : ι} (h : j ≠ i) (k : ℕ) : step i k j = 0 := ite_eq_right h

lemma step_le (i : ι) (k : ℕ) (j : ι) : step i k j ≤ k := by
  unfold step; split <;> simp

lemma step_add (i : ι) (k l : ℕ) : step i (k+l) = step i k + step i l := by
  ext j
  by_cases h : j = i <;> simp [step, h]

variable [Fintype ι] {m n : ℕ} {x y : ι → ℕ}

lemma mem_grid : x ∈ grid ι n ↔ ∀ i, x i < n := by simp [grid]

lemma mem_box : x ∈ box ι n ↔ ∀ i, x i ≤ n := by simp [box, mem_grid]

lemma zero_grid (hn : 0 < n) : (0 : ι → ℕ) ∈ grid ι n := mem_grid.mpr fun _ => hn

lemma grid_nonempty (hn : 0 < n) : (grid ι n).Nonempty := ⟨0, zero_grid hn⟩

lemma zero_box (n : ℕ) : (0 : ι → ℕ) ∈ box ι n := zero_grid n.succ_pos

lemma card_grid (ι : Type) [Fintype ι] (n : ℕ) :
    Finset.card (grid ι n) = n ^ Fintype.card ι := by simp [grid]

lemma grid_box (hx : x ∈ grid ι n) : x ∈ box ι n :=
  mem_box.mpr fun i => (mem_grid.mp hx i).le

lemma grid_unit_step (hx : x ∈ grid ι n) (i : ι) : x + step i 1 ∈ box ι n :=
  mem_box.mpr fun j => (Nat.add_le_add_left (step_le i 1 j) _).trans (mem_grid.mp hx j)

lemma box_add (hx : x ∈ box ι m) (hy : y ∈ box ι n) : x+y ∈ box ι (m+n) :=
  mem_box.mpr fun i => Nat.add_le_add (mem_box.mp hx i) (mem_box.mp hy i)

section Telescoping

open Function

lemma expect_reset (hn : 0 < n) (f : (ι → ℕ) → ℝ) (i : ι) :
    (𝔼 x ∈ grid ι n, f x) = 𝔼 x ∈ grid ι n, 𝔼 k ∈ range n, f (update x i k) := by
  symm
  let σ : (ι → ℕ) × ℕ → _ := fun ⟨x,k⟩ => (update x i k, x i)
  let t := grid ι n ×ˢ range n
  have inv : ∀ a ∈ t, σ (σ a) = a := by
    rintro ⟨x,k⟩ -
    simp [σ]
  have mem : ∀ a ∈ t, σ a ∈ t := by
    simp only [σ, t, Prod.forall, mem_product, mem_grid, mem_range]
    rintro x k ⟨hx,hk⟩
    refine ⟨fun j => ?_, hx _⟩
    by_cases h : j = i
    · simpa [h]
    rw [update_of_ne h]; exact hx j
  rw [← expect_product']
  refine (expect_nbij' (g := fun p => f p.1) σ σ mem mem inv inv (fun _ _ => rfl)).trans ?_
  simp [t, expect_product, expect_const (nonempty_range_iff.mpr hn.ne')]

lemma expect_derivative_bound (hm : 0 < m) (hn : n ≤ 2*m) (i : ι)
    {f : (ι → ℕ) → ℝ} {C : ℝ} (hf : ∀ x ∈ box ι m, |f x| ≤ C) :
    |𝔼 x ∈ grid ι m, (n:ℝ) * (f x - f (x + step i 1))| ≤ 4*C := by
  have hc := (abs_nonneg _).trans (hf 0 (zero_box _))
  rw [expect_reset hm _ i]
  refine (abs_expect_le ..).trans (expect_le (grid_nonempty hm) fun x hx => ?_)
  have e (k : ℕ) : update x i k + step i 1 = update x i (k+1) := by
    ext j
    by_cases h : j = i
    · simp [h]
    simp [update_of_ne h, step_of_ne h]
  rw [← mul_expect, expect_eq_sum_div_card, card_range]
  simp_rw [e]
  rw [sum_range_sub' (fun k => f (update x i k))]
  have hx' (k : ℕ) (hk : k ≤ m) : update x i k ∈ box ι m := by
    apply mem_box.mpr
    intro j
    by_cases h : j = i
    · simpa [h]
    rw [update_of_ne h]
    exact (mem_grid.mp hx _).le
  rw [← mul_div_assoc, abs_div, abs_mul, Nat.abs_cast, Nat.abs_cast, div_le_iff₀ (by positivity)]
  calc
    _ ≤ (2*m : ℝ) * (C+C) :=
      mul_le_mul (by exact_mod_cast hn)
        ((abs_sub ..).trans (add_le_add (hf _ (hx' _ (by omega))) (hf _ (hx' _ le_rfl))))
        (by positivity) (by positivity)
    _ = _ := by ring

end Telescoping

section Positions

variable (v : ι → Vec)

/-- Position for a grid with `n` steps per axis. -/
def pos (n : ℕ) (x : ι → ℕ) : Vec := ∑ i, ((x i : ℝ) / n) • v i

def extent : ℝ := ∑ i, ‖v i‖

lemma extent_nonneg : 0 ≤ extent v := sum_nonneg fun _ _ => norm_nonneg _

lemma norm_le_extent (i : ι) : ‖v i‖ ≤ extent v :=
  single_le_sum (f := fun i => ‖v i‖) (fun _ _ => norm_nonneg _) (mem_univ _)

lemma pos_add (n : ℕ) (x y : ι → ℕ) : pos v n (x+y) = pos v n x + pos v n y := by
  simp [pos, add_div, add_smul, sum_add_distrib]

lemma pos_step (n : ℕ) (i : ι) (k : ℕ) :
    pos v n (step i k) = ((k:ℝ)/n) • v i := by
  unfold pos
  rw [sum_eq_single i]
  · rw [step_self]
  · intro j _ h
    simp [step_of_ne h]
  · simp

lemma dist_pos_step (n : ℕ) (x : ι → ℕ) (i : ι) (k : ℕ) :
    dist (pos v n x) (pos v n (x + step i k)) = ((k:ℝ)/n) * ‖v i‖ := by
  rw [dist_comm, pos_add, dist_eq_norm, add_sub_cancel_left, pos_step,
    norm_smul, Real.norm_of_nonneg (by positivity)]

lemma norm_pos (hx : x ∈ box ι m) (n : ℕ) :
    ‖pos v n x‖ ≤ ((m : ℝ)/n) * extent v := by
  refine (norm_sum_le ..).trans ?_
  rw [extent, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  gcongr
  exact mem_box.mp hx i

lemma norm_pos_self (hn : 0 < n) (hx : x ∈ box ι n) : ‖pos v n x‖ ≤ extent v := by
  simpa [show (n:ℝ) ≠ 0 by positivity] using norm_pos v hx n

lemma dist_pos_add (x : ι → ℕ) (hy : y ∈ box ι m) (n : ℕ) :
    dist (pos v n x) (pos v n (x+y)) ≤ ((m : ℝ)/n) * extent v := by
  rw [dist_comm, pos_add, dist_eq_norm, add_sub_cancel_left]
  exact norm_pos v hy n

end Positions

section Cells

variable {b : ℕ}

/-- Cell index with bin length `b`. -/
def cell (b : ℕ) (x : ι → ℕ) : ι → ℕ := fun i => x i / b

lemma cell_box (hb : 0 < b) (hx : x ∈ box ι (n*b)) : cell b x ∈ box ι n :=
  mem_box.mpr fun i => (Nat.div_le_div_right (mem_box.mp hx i)).trans (Nat.mul_div_cancel _ hb).le

omit [Fintype ι] in
lemma cell_step (hb : 0 < b) (x : ι → ℕ) (i : ι) (l : ℕ) :
    cell b (x + step i (l*b)) = cell b x + step i l := by
  ext j
  by_cases h : j = i
  · simp [cell, h, Nat.add_mul_div_right _ _ hb]
  · simp [cell, step_of_ne h]

lemma cell_add (hb : 0 < b) (x : ι → ℕ) (hy : y ∈ box ι b) :
    ∃ z ∈ box ι 1, cell b (x+y) = cell b x + z := by
  have h (i) : cell b x i ≤ cell b (x+y) i := Nat.div_le_div_right (Nat.le_add_right ..)
  refine ⟨cell b (x+y) - cell b x, mem_box.mpr (fun i => ?_), ?_⟩
  · have : cell b (x+y) i ≤ cell b x i + 1 := by
      calc
        _ ≤ (x i + b)/b := Nat.div_le_div_right (Nat.add_le_add_left (mem_box.mp hy i) _)
        _ = _ := Nat.add_div_right _ hb
    simp only [Pi.sub_apply]; omega
  · ext i; exact (Nat.add_sub_of_le (h i)).symm

lemma cell_dist (hb : 0 < b) (v : ι → Vec) (n : ℕ) (x : ι → ℕ) :
    dist (pos v n (cell b x)) (pos v (n*b) x) ≤ (n:ℝ)⁻¹ * extent v := by
  let y : ι → ℕ := fun i => cell b x i * b
  let z : ι → ℕ := fun i => x i % b
  have py : pos v n (cell b x) = pos v (n*b) y := by
    simp [pos, y, mul_div_mul_right _ _ (show (b:ℝ) ≠ 0 by positivity)]
  have hz : z ∈ box ι b := mem_box.mpr fun _ => (Nat.mod_lt _ hb).le
  have e : y+z = x := by
    ext i
    change (x i / b) * b + _ = _
    rw [Nat.mul_comm]
    exact Nat.div_add_mod ..
  rw [py]
  have := dist_pos_add v y hz (n*b)
  rw [e, Nat.cast_mul, div_mul_eq_div_div_swap, div_self (by positivity), one_div] at this
  exact this

end Cells

/-! ### Parameters for the two meshes -/

/-- A dyadic length. -/
structure Batch where
  n : ℕ
  pow : ∃ k : ℕ, n = 2^k
  two_le : 2 ≤ n

variable (r b : Batch)

/-- Reciprocal length. -/
def Batch.h : ℝ := (r.n:ℝ)⁻¹

/-- Side in cells for the anchor grid (we allow an extra cell). -/
def Batch.side : ℕ := r.n*r.n

/-- Side in steps for the tile grid. A cell has `b.n` steps per side. -/
def N : ℕ := r.side * b.n

/-- Smoothing length (for the lower bound). -/
def L : ℕ := r.n * b.n

/-- Trimmed side, after removing a strip to allow smoothing. -/
def core : ℕ := N r b - L r b

lemma Batch.pos : 0 < r.n := by have := r.two_le; omega

lemma Batch.pos_real : 0 < (r.n:ℝ) := Nat.cast_pos.mpr r.pos

lemma Batch.one_le : 1 ≤ (r.n:ℝ) := by exact_mod_cast r.pos

lemma Batch.hpos : 0 < r.h := inv_pos.mpr r.pos_real

lemma Batch.h_le : r.h ≤ 1 := inv_le_one_of_one_le₀ r.one_le

lemma Batch.side_pos : 0 < r.side := Nat.mul_pos r.pos r.pos

lemma Batch.inv_side : (r.side:ℝ)⁻¹ = r.h^2 := by simp [Batch.side, Batch.h, sq]

lemma Batch.n_mul_h : (r.n:ℝ) * r.h = 1 := mul_inv_cancel₀ r.pos_real.ne'

lemma N_pos : 0 < N r b := Nat.mul_pos r.side_pos b.pos

lemma L_pow : ∃ k : ℕ, L r b = 2^k := by
  obtain ⟨i, hi⟩ := r.pow
  obtain ⟨j, hj⟩ := b.pow
  exact ⟨i+j, by rw [L, hi, hj, pow_add]⟩

lemma L_pos : 0 < L r b := Nat.mul_pos r.pos b.pos

lemma n_le_N : b.n ≤ N r b := Nat.le_mul_of_pos_left _ r.side_pos

lemma twice_L_le : 2 * L r b ≤ N r b := by
  rw [L, N, Batch.side, mul_assoc]
  exact Nat.mul_le_mul_right _ r.two_le

lemma core_le : core r b ≤ N r b := Nat.sub_le ..

lemma core_twice : N r b ≤ 2*core r b := by
  have := twice_L_le r b
  unfold core
  omega

lemma core_pos : 0 < core r b := by
  have := N_pos r b
  have := core_twice r b
  omega

lemma core_L : core r b + L r b = N r b := by
  have := twice_L_le r b
  unfold core; omega

lemma L_div_N : (L r b : ℝ)/(N r b) = r.h := by
  have hn : N r b = r.n * L r b := mul_assoc ..
  rw [hn, Nat.cast_mul, div_mul_eq_div_div_swap,
    div_self (by exact_mod_cast (L_pos r b).ne'), one_div]
  rfl

lemma cell_div_N : (b.n:ℝ)/(N r b) = r.h^2 := by
  rw [N, Nat.cast_mul, div_mul_eq_div_div_swap,
    div_self b.pos_real.ne', one_div, r.inv_side]

lemma core_div_N : (core r b : ℝ)/(N r b) = 1-r.h := by
  apply eq_sub_of_add_eq
  rw [← L_div_N r b, ← add_div, ← Nat.cast_add, core_L,
    div_self (by exact_mod_cast (N_pos r b).ne')]

def Batch.of (k : ℕ) : Batch where
  n := 2^(k+1)
  pow := ⟨k+1, rfl⟩
  two_le := by rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (by positivity)

lemma Batch.exists_ge (k : ℕ) : ∃ b : Batch, k ≤ b.n :=
  ⟨of k, le_trans (Nat.le_succ _) (Nat.lt_two_pow_self).le⟩

open Filter Topology

lemma Batch.tendsto_h : Tendsto (fun k => (of k).h) atTop (𝓝 0) := by
  unfold h
  apply Tendsto.inv_tendsto_atTop
  exact tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (f := id)
    (fun k => le_trans (Nat.le_succ _) Nat.lt_two_pow_self.le) tendsto_id)

/-! ### Sites

The boundary (anchors plus remote test points) depends only on `r` and
will be fixed before `b` gets large. -/

abbrev BP (ι : Type) [Fintype ι] (n : ℕ) := ↥(box ι n)

def boxZero : BP ι n := ⟨0, zero_box _⟩

instance boxPointNonempty : Nonempty ↥(box ι n) := ⟨boxZero⟩

def clip (n : ℕ) (x : ι → ℕ) : BP ι n :=
  if h : x ∈ box ι n then ⟨x,h⟩ else boxZero

lemma val_clip (hx : x ∈ box ι n) : (clip n x).val = x := by simp [clip, hx]

@[simp] lemma clip_val (x : BP ι n) : clip n x.val = x :=
  Subtype.ext (val_clip x.property)

variable (ι)
abbrev Cell (r : Batch) := BP ι r.side
abbrev Corner := BP ι 1
abbrev Boundary (r : Batch) := BP ι (r.side+1) ⊕ Option ι
abbrev Hidden (r b : Batch) := BP ι (N r b)
abbrev Tile (r b : Batch) := ↥(grid ι (N r b))
abbrev Sites (r b : Batch) := Boundary ι r ⊕ Hidden ι r b
variable {ι}

def anchor (x : ι → ℕ) : Boundary ι r := .inl (clip _ x)

def far (i : ι) : Boundary ι r := .inr (some i)

/-- Reference placement. -/
def refPos (v : ι → Vec) : Boundary ι r → Vec
  | .inl x => pos v r.side x.val
  | .inr (some i) => (r.n:ℝ) • v i
  | .inr none => EuclideanSpace.single 0 1

variable {r b}

lemma ref_anchor (v : ι → Vec) (hx : x ∈ box ι (r.side+1)) :
    refPos r v (anchor r x) = pos v r.side x := by
  simp [anchor, refPos, val_clip hx]

lemma ref_unit (r) (v : ι → Vec) :
    dist (refPos r v (anchor r 0)) (refPos r v (.inr none)) = 1 := by
  rw [ref_anchor _ (zero_box ..)]
  simp [pos, refPos]

/-- Legs of the corner label. -/
def pins (c : Cell ι r) (z : Corner ι) : Boundary ι r :=
  anchor r (c.val + z.val)

lemma pins_zero (c : Cell ι r) : pins c boxZero = anchor r c.val := by
  simp [pins, boxZero]

lemma pins_mem (c : Cell ι r) (z : Corner ι) :
    c.val + z.val ∈ box ι (r.side+1) := box_add c.property z.property

lemma cell_plus (c : Cell ι r) : c.val ∈ box ι (r.side+1) :=
  mem_box.mpr fun i => Nat.le_succ_of_le (mem_box.mp c.property i)

lemma ref_pins (v : ι → Vec) (c : Cell ι r) (z : Corner ι) :
    dist (refPos r v (anchor r c.val)) (refPos r v (pins c z)) ≤ r.h^2 * extent v := by
  rw [ref_anchor _ (cell_plus c), pins, ref_anchor _ (pins_mem c z), ← r.inv_side]
  simpa only [Nat.cast_one, one_div] using dist_pos_add v c.val z.property r.side

abbrev Posts (b : Batch) (c : Cell ι r) :=
  Corner ι ⊕ {x : Hidden ι r b // cell b.n x.val = c.val}

/-- Legs of a full scaffold label. -/
def span (b) (c : Cell ι r) : Posts b c → Sites ι r b
  | .inl z => .inl (pins c z)
  | .inr x => .inr x.val

/-- The grid stencil. -/
def place (x : Tile ι r b) (i : ι) : Hidden ι r b :=
  ⟨x.val + step i 1, grid_unit_step x.property i⟩

end OAI.NumberTheory.Transcendence.Schanuel.Cube

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn.FiniteCover
section

/-!
# Finite covers from representations of the deck group

Given a quotient covering of a punctured line and a homomorphism from
its deck group to a finite group, equivariant maps on each fiber form
a finite path action. Riemann existence realizes it by an étale cover.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn
open OAI.NumberTheory.Transcendence.Schanuel.Meromorphic Curves Filter Set Topology

variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k}
variable {H : Type} [TopologicalSpace H] {p : H → Base L}
variable {D G : Type} [Group D] [MulAction D H] [Group G]

private lemma realize_action [Cover.RET] [IsAlgClosed k] {F : Base L → Type}
    [∀ y, Finite (F y)] (T : PathAction F) :
    ∃ A : Cover L, Nonempty (T.Iso (A.pathAction (algebraMap k ℂ))) := by
  have := Analytic.CManifold.slc ℂ
  have := (isOpen_U (poles L)).stronglyLocallyContractibleSpace
  obtain ⟨E, _, q, hq, ⟨i⟩⟩ := T.exists_finCovering
  obtain ⟨A, e, he⟩ := Cover.RET.ess_surj L (algebraMap k ℂ) q hq.covering hq.finite_fiber
  exact ⟨A, ⟨(i.trans (Covering.isoFiberOver _ _ e he)).trans (A.pathActionIso _)⟩⟩

variable (hp : IsQuotientCoveringMap p D) (ψ : D →* G)

namespace MarkedCover

abbrev FiberLabel (y : Base L) :=
  { f : Pfiber p y → G // ∀ g x, f (hp.toPermFiber y g x) = ψ g * f x }

variable {hp ψ}

lemma eval_injective {y : Base L} (x : Pfiber p y) :
    Function.Injective (fun f : FiberLabel hp ψ y => f.val x) := by
  intro f g h
  refine Subtype.ext (funext fun z => ?_)
  obtain ⟨d, rfl⟩ := hp.exists_toPermFiber_eq x z
  rw [f.2, g.2, show f.val x = g.val x from h]

lemma eval_surjective {y : Base L} (x : Pfiber p y) :
    Function.Surjective (fun f : FiberLabel hp ψ y => f.val x) := by
  intro a
  refine ⟨⟨fun z => ψ (hp.fiberEquivGroup x z) * a, ?_⟩, by simp⟩
  intro g z
  have h : hp.fiberEquivGroup x (hp.toPermFiber y g z) = g * hp.fiberEquivGroup x z := by
    rw [hp.fiberEquivGroup_eq_iff, mul_smul, hp.fiberEquivGroup_smul_self]
    rfl
  dsimp only
  rw [h, map_mul, mul_assoc]

variable (hp ψ)

lemma finite_fiberLabel [Finite G] (y : Base L) : Finite (FiberLabel hp ψ y) :=
  Finite.of_injective _ (eval_injective ⟨_, (hp.surjective y).choose_spec⟩)

def carry {x y : Base L} (a : πpath x y) (t : FiberLabel hp ψ x) :
    FiberLabel hp ψ y :=
  ⟨fun z => t.val (hp.isCoveringMap.monodromy a.symm z),
   fun g z => by dsimp only; rw [hp.monodromy_toPermFiber, t.2]⟩

def action : PathAction (FiberLabel hp ψ) where
  act a := {
    toFun := carry hp ψ a
    invFun := carry hp ψ a.symm
    left_inv := fun t => Subtype.ext (funext fun z => by
      dsimp only [carry]
      simp only [← Covering.act]
      rw [← PathAction.act_trans]
      simp)
    right_inv := fun t => Subtype.ext (funext fun z => by
      dsimp only [carry]
      simp only [← Covering.act]
      rw [← PathAction.act_trans]
      simp)
  }
  act_trans a b t := Subtype.ext (funext fun z => by
    dsimp only [Equiv.coe_fn_mk, carry]
    simp only [← Covering.act]
    rw [← PathAction.act_trans]
    simp)

lemma read {x y : Base L} (a : πpath x y) (t : FiberLabel hp ψ x) (z : Pfiber p x) :
    ((action hp ψ).act a t).val (hp.isCoveringMap.monodromy a z) = t.val z := by
  change t.val _ = _
  simp only [← Covering.act]
  rw [← PathAction.act_trans]
  simp

end MarkedCover

structure MarkedCover where
  cover : Cover L
  iso : (cover.pathAction (algebraMap k ℂ)).Iso (MarkedCover.action hp ψ)

lemma exists_markedCover [Finite G] [IsAlgClosed k] [Cover.RET] : Nonempty (MarkedCover hp ψ) := by
  have := MarkedCover.finite_fiberLabel hp ψ
  obtain ⟨A, ⟨i⟩⟩ := realize_action (MarkedCover.action hp ψ)
  exact ⟨A, i.symm⟩

namespace MarkedCover
open Equiv

variable {hp ψ}
variable (b : MarkedCover hp ψ) {Z : Type*} (ρ : G →* Perm Z)

def atFiber {y : Base L} (x : Pfiber p y) : Point b.cover Z :=
  ⟨y, fun t => ρ ((b.iso.e y t).val x)⟩

def pt (x : H) : Point b.cover Z := b.atFiber ρ ⟨x, rfl⟩

lemma atFiber_eq {y : Base L} (x : Pfiber p y) :
    b.atFiber ρ x = b.pt ρ x.val := by
  rcases x with ⟨x, (h : p x = y)⟩
  subst y
  rfl

lemma z (x : H) : (b.pt ρ x).z = p x := rfl

lemma mark (x : H) : Set.range (b.pt ρ x).mark = Set.range ρ := by
  refine Set.Subset.antisymm (by rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩) ?_
  rintro _ ⟨g, rfl⟩
  obtain ⟨t, rfl⟩ := (eval_surjective ⟨x, rfl⟩).comp (b.iso.e (p x)).surjective g
  exact ⟨t, rfl⟩

lemma deg_pos : 0 < b.cover.deg := by
  let y : Base L := toU _ 0
  rw [← b.cover.card_fiber_proj _ y, Nat.card_congr (b.cover.projFiber _ y)]
  obtain ⟨x, hx⟩ := hp.surjective y
  have : Nonempty _ :=
    ((eval_surjective ⟨x, hx⟩).comp (b.iso.e y).surjective).nonempty
  exact Nat.card_pos

lemma equivariant (d : D) (x : H) :
    b.pt ρ (d • x) = (b.pt ρ x).shift (ρ (ψ d)) := by
  refine (b.atFiber_eq ρ (hp.toPermFiber (p x) d ⟨x, rfl⟩)).symm.trans ?_
  refine congrArg (Point.mk (p x)) (funext fun t => ?_)
  exact ((congrArg ρ ((b.iso.e (p x) t).2 d ⟨x, rfl⟩)).trans (map_mul _ _ _))

end MarkedCover

def Near (x y : H) : Prop :=
  hp.isCoveringMap.monodromy (direct (p x) (p y)) ⟨x, rfl⟩ = ⟨y, rfl⟩

variable {hp ψ}

lemma MarkedCover.move (b : MarkedCover hp ψ) {Z : Type*} (ρ : G →* Equiv.Perm Z) {x y : H}
    (h : Near hp x y) :
    b.pt ρ y = (b.pt ρ x).move (p y) := by
  rw [Point.move_coe]
  refine congrArg (Point.mk (p y)) (funext fun t => ?_)
  obtain ⟨t, rfl⟩ := (b.cover.monodromy (direct (p x) (p y))).surjective t
  refine Eq.trans ?_ (congrArg (b.pt ρ x).mark
    ((b.cover.monodromy (direct (p x) (p y))).symm_apply_apply t).symm)
  have e := MarkedCover.read hp ψ (direct (p x) (p y)) (b.iso.e (p x) t) ⟨x, rfl⟩
  unfold Near at h
  rw [b.iso.commutes, h] at e
  exact congrArg ρ e

variable (hp)

lemma near_eventually (x : H) : ∀ᶠ y in 𝓝 x, Near hp x y :=
  hp.isCoveringMap.eventually_monodromy_direct x

/-- On compacta, a radius for straight transport; simultaneous control
of base displacement. The auxiliary coordinate specifies the metric
used, e.g. Euclidean instead of hyperbolic distance on ℍ. -/
lemma near_uniform {f : H → ℂ} (hf : IsInducing f) {s : Set H} (hs : IsCompact s)
    {ε : ℝ} (he : 0 < ε) :
    ∃ r > 0, ∀ x ∈ s, ∀ y, dist (f y) (f x) < r →
      Near hp x y ∧ dist (p y : ℂ) (p x) < ε := by
  have h (a : H) : ∃ u, IsOpen u ∧ f a ∈ u ∧ ∀ x y, f x ∈ u → f y ∈ u →
      Near hp x y ∧ dist (p y : ℂ) (p x) < ε := by
    obtain ⟨δ, hd, hball⟩ := Metric.mem_nhds_iff.mp
      (inter_mem ((isOpen_U _).mem_nhds (p a).property)
        (Metric.ball_mem_nhds _ (half_pos he)))
    have ht := (near_eventually hp a).and
      ((continuous_subtype_val.comp hp.continuous).continuousAt.eventually
        (Metric.eventually_nhds_iff.mpr ⟨δ, hd, fun _ h => Metric.mem_ball.mpr h⟩))
    rw [hf.nhds_eq_comap] at ht
    obtain ⟨t, ht, ht'⟩ := ht
    refine ⟨interior t, isOpen_interior, mem_interior_iff_mem_nhds.mpr ht, ?_⟩
    intro x y hx hy
    obtain ⟨hx, hx'⟩ := ht' (show x ∈ f ⁻¹' t from mem_preimage.mpr (interior_subset hx))
    obtain ⟨hy, hy'⟩ := ht' (show y ∈ f ⁻¹' t from mem_preimage.mpr (interior_subset hy))
    constructor
    · unfold Near at hx hy ⊢
      simp only [← Covering.act] at hx hy ⊢
      rw [← hx, ← PathAction.act_trans, direct_trans (convex_ball _ _)
        (hball.trans inter_subset_left) (Metric.mem_ball_self hd) hx' hy']
      exact hy
    · calc
        _ ≤ _ := dist_triangle_right _ _ (p a : ℂ)
        _ < ε/2 + ε/2 := add_lt_add (hball hy').2 (hball hx').2
        _ = ε := add_halves _
  choose u hu hmem gu using h
  obtain ⟨r, hr, gr⟩ := lebesgue_number_lemma_of_metric (hs.image hf.continuous)
    hu (by rintro _ ⟨a, -, rfl⟩; exact mem_iUnion.mpr ⟨a, hmem a⟩)
  refine ⟨r, hr, fun x hx y hy => ?_⟩
  obtain ⟨a, ga⟩ := gr _ (mem_image_of_mem _ hx)
  exact gu _ _ _ (ga (Metric.mem_ball_self hr)) (ga hy)

/-- The line used below. -/
def rail : Line ℂ := .punctured {0, 1}

open Polynomial in
lemma mem_base_rail (z : ℂ) : z ∈ Base rail ↔ z ≠ 0 ∧ z ≠ 1 := by
  rw [Base, U, Set.mem_compl_iff, Finset.mem_coe, poles, Line.mem_poles]
  simp [rail, Line.punctured, sub_eq_zero]

lemma into_core {s : Set ℂ} (hs : IsCompact s) (h : s ⊆ Base L) :
    ∀ᶠ b in atTop, ∀ z ∈ s, Core L b z := by
  obtain ⟨r, hr, g⟩ := hs.exists_thickening_subset_open (isOpen_U _) h
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn continuousOn_id
  filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually (ge_mem_nhds hr),
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop C)] with b hb hb'
  intro z hz
  refine ⟨(hC z hz).trans hb', fun x hx => hb.trans ?_⟩
  by_contra! e
  exact g (Metric.mem_thickening_iff.mpr ⟨z, hz, (dist_comm x z).trans_lt e⟩) hx

end OAI.NumberTheory.Transcendence.Schanuel.EllipticReturn

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.DiskReturn.Basic
section

/-!
# Disk returns to a small hole

In a line with 1 or 2 punctures. We specify

* a base lemma returning analytic disks visiting the tiny target
  on a large part of their boundary, with depth under control;
* a cut lemma for further controlling lifted quantities on the
  entire disk, given an appropriate potential.

For example, given a cover and a height to control on its sheets,
use base, lift to the cover, then supply as cut potential a positive
(super)harmonic function on the base disk dominating the lift's
height after normalization.

The main assembly node is `StoppingDisks`.
-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.DiskReturn

open Metric Set Real

/-- Not too close to any puncture (including infinity). -/
def Clear (p : Bool → ℂ) (D : ℝ) (z : ℂ) : Prop :=
  ∀ i, exp (-D) ≤ dist z (p i) ∧ dist z (p i) ≤ exp D

theorem Clear.mono {p : Bool → ℂ} {D D' : ℝ} {z : ℂ}
    (h : Clear p D z) (hd : D ≤ D') : Clear p D' z :=
  fun i => ⟨(exp_le_exp.mpr (neg_le_neg hd)).trans (h i).1,
    (h i).2.trans (exp_le_exp.mpr hd)⟩

theorem Clear.ne {p : Bool → ℂ} {D : ℝ} {z : ℂ}
    (h : Clear p D z) (i : Bool) : z ≠ p i :=
  dist_pos.mp ((exp_pos _).trans_le (h i).1)

/-- A return disk. Its projection avoids the target's inner disk
(or a smaller disk if starting too close) and reaches the outer disk
on most of the boundary. -/
structure Returns (p : Bool → ℂ) (H B ε : ℝ) (x t : ℂ) (f : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ f (closedBall 0 1)
  center : f 0 = x
  core : ∀ z ∈ closedBall 0 1, Clear p (B * H) (f z)
  avoid : ∀ z ∈ closedBall 0 1, min (dist x t) (exp (-4.75 * H)) ≤ dist (f z) t
  hit : ∃ q : C(Circle, ℝ), (∀ z, 0 ≤ q z) ∧ (∫ z, q z ∂circleMeasure) < ε ∧
    ∀ z, q z < 1 → dist (f z) t < exp (-4.25 * H)

theorem Returns.mono {p : Bool → ℂ} {H B B' ε ε' : ℝ} {x t : ℂ} {f : ℂ → ℂ}
    (h : Returns p H B ε x t f) (hBH : B * H ≤ B' * H) (he : ε ≤ ε') :
    Returns p H B' ε' x t f := by
  obtain ⟨q, hq, hav, hc⟩ := h.hit
  exact ⟨h.analytic, h.center, fun z hz => (h.core z hz).mono hBH,
    h.avoid, q, hq, hav.trans_le he, hc⟩

/-- Base lemma plus cut lemma. Duplicate a puncture if needed.

All quantifiers are finite-scale in H; the coefficient B needn't depend
on the scale or geometry, only the desired failure probability bound ε
and the input budget coefficient A. -/
structure StoppingDisks : Prop where
  base : ∀ A : ℝ, 1 ≤ A → ∀ ε : ℝ, 0 < ε →
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ p : Bool → ℂ, ∀ H : ℝ, 1 ≤ H → ∀ x t : ℂ,
        Clear p (A * H) x → dist x t ≤ exp (A * H) →
          ∃ f, Returns p H B ε x t f
  cut : ∀ {p : Bool → ℂ} {H B ε : ℝ} {x t : ℂ} {f : ℂ → ℂ},
    Returns p H B ε x t f →
    ∀ V : ℂ → ℝ, ContinuousOn V (closedBall 0 1) →
      (∀ z ∈ closedBall 0 1, 0 ≤ V z) → V 0 < 1 →
      Subharmonic (-V) {z ∈ closedBall 0 1 | V z ≤ 1} →
        ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall 0 1) ∧ g 0 = 0 ∧
          MapsTo g (closedBall 0 1) (ball 0 1) ∧
          (∀ z ∈ closedBall 0 1, V (g z) < 1) ∧
          Returns p H B (ε + V 0) x t (f ∘ g)

/-- Additional assembly node, for the cylinder case. Logarithmic
coordinate controlled on the whole disk. -/
def CylinderReturns : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ H : ℝ, 1 ≤ H → ∀ x t : ℂ, ‖x‖ ≤ H → ‖t‖ ≤ exp H →
        ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (closedBall 0 1) ∧ f 0 = x ∧
          (∀ z ∈ closedBall 0 1, ‖f z‖ ≤ B * H) ∧
          Returns 0 H B ε (Complex.exp x) t (Complex.exp ∘ f)

end OAI.NumberTheory.Transcendence.Schanuel.DiskReturn

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Cube.Displacement
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Finset CAT
open scoped Classical BigOperators RealInnerProductSpace unitInterval

variable {ι : Type} [Fintype ι]

structure Frame (v : ι → Vec) (r b : Batch) (t : ℝ) (X : Type) [MetricSpace X] where
  m : ℕ
  m_le : m ≤ N r b
  twice : N r b ≤ 2*m
  g : (ι → ℕ) → X
  F : ι → X
  tol : r.h ≤ t
  axis : ∀ x ∈ grid ι m, ∀ i,
    (N r b : ℝ) * dist (g x) (g (x + step i 1)) ≤ ‖v i‖ + t
  geo : ∀ x ∈ box ι m, ∀ i,
    |dist (g x) (F i) - dist (pos v (N r b) x) ((r.n:ℝ) • v i)| ≤ t
  span : ∀ i j, r.h * dist (F i) (F j) ≤ dist (v i) (v j) + t

namespace Frame

variable {v : ι → Vec} {r b : Batch} {t : ℝ} {X : Type} [MetricSpace X]
variable (D : Frame v r b t X) {x : ι → ℕ} (i j : ι)

include D in
lemma tol_pos : 0 < t := r.hpos.trans_le D.tol

lemma m_pos : 0 < D.m := by
  have := D.twice
  have := N_pos r b
  omega

def reach (v : ι → Vec) (i : ι) (t : ℝ) : ℝ :=
  ‖v i‖ + t * extent v + t*t

def err (v : ι → Vec) (i : ι) (t : ℝ) : ℝ :=
  t * (reach v i t + reach v i t) + t * (extent v)^2

def pot (i : ι) (x : ι → ℕ) : ℝ :=
  r.h * dist (D.g x) (D.F i) ^ 2

-- Include a constant to absorb the large offset.
def trend (v : ι → Vec) (r b : Batch) (i : ι) (x : ι → ℕ) : ℝ :=
  r.h * ‖(r.n:ℝ) • v i‖^2 - 2*⟪pos v (N r b) x, v i⟫

lemma reach_and_pot (hx : x ∈ box ι D.m) :
    r.h * dist (D.g x) (D.F i) ≤ reach v i t ∧
    |D.pot i x - trend v r b i x| ≤ err v i t := by
  let u := pos v (N r b) x
  let a := dist u ((r.n:ℝ) • v i)
  let d := dist (D.g x) (D.F i)
  have ha : 0 ≤ a := dist_nonneg
  have hd : 0 ≤ d := dist_nonneg
  have ht := D.tol_pos
  have hr := r.hpos
  have diff : |d - a| ≤ t := D.geo _ hx i
  have hu : ‖u‖ ≤ extent v :=
    norm_pos_self v (N_pos ..) (mem_box.mpr fun k => (mem_box.mp hx k).trans D.m_le)
  have ha' : r.h*a ≤ ‖v i‖ + t * extent v := by
    have h : a ≤ ‖u‖ + r.n * ‖v i‖ := by
      rw [← Real.norm_of_nonneg (show 0 ≤ (r.n:ℝ) from r.pos_real.le), ← norm_smul]
      exact dist_le_norm_add_norm ..
    have e : r.h * ‖u‖ ≤ t * extent v :=
      mul_le_mul D.tol hu (norm_nonneg _) ht.le
    linear_combination e + r.h*h + ‖v i‖ * r.n_mul_h
  have ha'' : r.h*a ≤ reach v i t :=
    ha'.trans (le_add_of_nonneg_right (by positivity))
  have hd' : r.h * d ≤ reach v i t := by
    have e : r.h*(d-a) ≤ t*t :=
      (mul_le_mul_of_nonneg_left (le_trans (le_abs_self _) diff) hr.le).trans
        (mul_le_mul_of_nonneg_right D.tol ht.le)
    unfold reach
    linear_combination e + ha'
  refine ⟨hd', ?_⟩
  refine (abs_sub_le _ (r.h * a^2) _).trans (add_le_add ?_ ?_)
  · change |r.h * d^2 - _| ≤ _
    rw [show r.h * d^2 - r.h * a^2 = (d-a)*(r.h*d+r.h*a) by ring,
      abs_mul, abs_of_nonneg (show 0 ≤ r.h*d+r.h*a by positivity)]
    exact mul_le_mul diff (add_le_add hd' ha'') (by positivity) ht.le
  · have e : r.h * a^2 - trend v r b i x = r.h * ‖u‖^2 := by
      unfold a trend
      rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_right]
      linear_combination -2 * ⟪u, v i⟫ * r.n_mul_h
    rw [e, abs_of_nonneg (by positivity)]
    exact mul_le_mul D.tol (pow_le_pow_left₀ (norm_nonneg _) hu 2) (by positivity) ht.le

/-- Scaled progress towards `F j` in step `i`. -/
def progress (i j : ι) (x : ι → ℕ) : ℝ :=
  N r b * (D.pot j x - D.pot j (x + step i 1))

lemma mean_progress :
    |(𝔼 x ∈ grid ι D.m, D.progress i j x) - 2*⟪v i, v j⟫| ≤ 4*err v j t := by
  rw [← expect_const (grid_nonempty (ι:=ι) D.m_pos) (2*_), ← expect_sub_distrib]
  refine Eq.trans_le ?_ (expect_derivative_bound D.m_pos D.twice i
    (f := fun x => D.pot j x - trend v r b j x)
    (fun _ hx => (D.reach_and_pot _ hx).2))
  congr 1
  apply expect_congr rfl
  intro x _
  unfold progress trend
  rw [pos_add, pos_step, inner_add_left, real_inner_smul_left, Nat.cast_one]
  have hN : (N r b : ℝ) ≠ 0 := by exact_mod_cast (N_pos ..).ne'
  linear_combination 2 * ⟪v i, v j⟫ * (mul_inv_cancel₀ hN)

def time (r b : Batch) : I :=
  ⟨r.h / N r b, by
    have hp : (1:ℝ) ≤ N r b := by exact_mod_cast N_pos r b
    exact ⟨div_nonneg r.hpos.le (by positivity),
      div_le_one_of_le₀ (r.h_le.trans hp) (by positivity)⟩⟩

lemma n_mul_time (r b : Batch) : N r b * ((time r b):ℝ) = r.h :=
  mul_div_cancel₀ _ (by exact_mod_cast (N_pos ..).ne')

variable [Space X]

/-- Replacement sites: points on reference chords. -/
def y (x : ι → ℕ) (i : ι) : X := chord (D.g x) (D.F i) (time r b)

/-- Loss from replacement (scaled displacement). -/
def loss (x : ι → ℕ) (i : ι) : ℝ :=
  N r b * dist (D.g (x + step i 1)) (D.y x i)

lemma loss_nonneg (x : ι → ℕ) (i : ι) : 0 ≤ D.loss x i := by unfold loss; positivity

/-- Pairwise distances, scaled back up. -/
def pair (x : ι → ℕ) (i j : ι) : ℝ :=
  N r b * dist (D.y x i) (D.y x j)

lemma pair_nonneg (x : ι → ℕ) (i j : ι) : 0 ≤ D.pair x i j := by unfold pair; positivity

lemma pair_le (x : ι → ℕ) (i j : ι) :
    D.pair x i j ≤ dist (v i) (v j) + t := by
  apply le_trans _ (D.span ..)
  rw [← n_mul_time r b, mul_assoc]
  exact mul_le_mul_of_nonneg_left (dist_chord_tip ..) (by positivity)

/-- Deterministic replacement estimate. Compare to the opposite tip
of the distant chord; write the result in terms of progress. -/
lemma loss_step (hx : x ∈ grid ι D.m) :
    D.loss x i ^ 2 + D.progress i i x ≤ (‖v i‖ + t)^2 + (reach v i t)^2 := by
  have ha := pow_le_pow_left₀ (by positivity) (D.axis _ hx i) 2
  rw [dist_comm] at ha
  have hr := (D.reach_and_pot i (grid_box hx)).1
  rw [← n_mul_time r b] at hr
  have ht := (time r b).property.1
  have hb := pow_le_pow_left₀ (by positivity) hr 2
  have hc : 0 ≤ ((time r b):ℝ) *
      (N r b * dist (D.g (x+step i 1)) (D.g x)) ^ 2 := by positivity
  unfold loss y progress pot
  rw [← n_mul_time r b]
  linear_combination (N r b : ℝ)^2 *
    cn (D.g x) (D.F i) (time r b) (D.g (x+step i 1)) + ha + hb + hc

def lossBound (v : ι → Vec) (i : ι) (t : ℝ) : ℝ :=
  Real.sqrt ((‖v i‖ + t)^2 + (reach v i t)^2 - 2*‖v i‖^2 + 4*err v i t)

lemma loss_avg : (𝔼 x ∈ grid ι D.m, D.loss x i) ≤ lossBound v i t := by
  have ne := grid_nonempty (ι := ι) D.m_pos
  have h := expect_mul_sq_le_sq_mul_sq (grid ι D.m)
    (fun x => D.loss x i) (fun _ => 1)
  simp only [mul_one, one_pow, expect_const ne] at h
  refine Real.le_sqrt_of_sq_le (h.trans ?_)
  have hl := expect_le ne (fun x hx => D.loss_step i hx)
  rw [expect_add_distrib] at hl
  have hp := (abs_le.mp (D.mean_progress i i)).1
  rw [real_inner_self_eq_norm_sq] at hp
  linear_combination hl + hp

def skew (i j : ι) (x : ι → ℕ) : ℝ :=
  D.progress i i x + D.progress j j x - D.progress i j x - D.progress j i x

omit [Space X] in
lemma skew_avg :
    2*dist (v i) (v j)^2 - 8*(err v i t + err v j t) ≤ 𝔼 x ∈ grid ι D.m, D.skew i j x := by
  simp only [skew, expect_sub_distrib, expect_add_distrib]
  rw [dist_eq_norm, norm_sub_sq_real]
  have ii := (abs_le.mp (D.mean_progress i i)).1
  have jj := (abs_le.mp (D.mean_progress j j)).1
  have ij := (abs_le.mp (D.mean_progress i j)).2
  have ji := (abs_le.mp (D.mean_progress j i)).2
  rw [real_inner_self_eq_norm_sq] at ii jj
  rw [real_inner_comm] at ji
  linear_combination ii + jj + ij + ji

lemma skew_le (x : ι → ℕ) :
    D.skew i j x / 2 ≤ (D.loss x i + D.pair x i j + D.loss x j) * (dist (v i) (v j) + t) := by
  let a := D.g (x + step i 1)
  let c := D.g (x + step j 1)
  have he : D.skew i j x / 2 =
      N r b * r.h * cross a c (D.F i) (D.F j) := by
    unfold skew progress pot cross a c
    ring
  have ht := D.tol_pos
  have hr := r.hpos
  calc
    _ ≤ N r b * r.h * (dist a c * dist (D.F i) (D.F j)) :=
      he.trans_le (mul_le_mul_of_nonneg_left (cross_le ..) (by positivity))
    _ = (N r b * dist a c) * (r.h * dist (D.F i) (D.F j)) := by ring
    _ ≤ _ := by
      refine mul_le_mul ?_ (D.span ..) (by positivity) ?_
      · unfold loss pair
        simp only [← mul_add]
        exact mul_le_mul_of_nonneg_left
          ((dist_triangle_right a c (D.y x j)).trans
            (add_le_add_left (dist_triangle a (D.y x i) (D.y x j)) _)) (by positivity)
      · unfold loss pair; positivity

def pairBound (v : ι → Vec) (i j : ι) (t : ℝ) : ℝ :=
  let d := dist (v i) (v j)
  (d+t)^2 - d^2 + 2*t*(d+t) + 2*(d+t)*(lossBound v i t + lossBound v j t) +
    8*(err v i t + err v j t)

lemma pair_avg :
    (𝔼 x ∈ grid ι D.m, (D.pair x i j - dist (v i) (v j))^2) ≤ pairBound v i j t := by
  have ht := D.tol_pos
  let d := dist (v i) (v j)
  have pt (x : ι → ℕ) (_ : x ∈ grid ι D.m) :
      (D.pair x i j - d)^2 + D.skew i j x ≤
      ((d+t)^2 + d^2 + 2*t*(d+t)) + 2*(d+t) * (D.loss x i + D.loss x j) := by
    dsimp [d]
    have h := D.pair_le x i j
    linear_combination 2 * D.skew_le i j x +
      pow_le_pow_left₀ (D.pair_nonneg ..) h 2 + 2*t*h
  have h := expect_le_expect pt
  rw [expect_add_distrib, expect_add_distrib, expect_const (grid_nonempty D.m_pos),
    ← mul_expect, expect_add_distrib] at h
  dsimp only [d] at h
  dsimp only [pairBound]
  linear_combination h + D.skew_avg i j +
    2*(dist (v i) (v j) + t) * D.loss_avg i + 2*(dist (v i) (v j) + t) * D.loss_avg j

/-- Geometric error budget for the stencil at x. -/
def bill (x : ι → ℕ) : ℝ :=
  (∑ i, D.loss x i) + ∑ i, ∑ j, (D.pair x i j - dist (v i) (v j))^2

lemma loss_le_bill (x : ι → ℕ) : (∑ i, D.loss x i) ≤ D.bill x := by
  unfold bill
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

lemma bill_nonneg (x : ι → ℕ) : 0 ≤ D.bill x :=
  (sum_nonneg fun _ _ => D.loss_nonneg ..).trans (D.loss_le_bill x)

lemma pair_le_bill (x : ι → ℕ) (i j : ι) :
    (D.pair x i j - dist (v i) (v j))^2 ≤ D.bill x := by
  unfold bill
  refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => D.loss_nonneg ..) ?_
  refine le_trans ?_ (single_le_sum (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ i))
  exact single_le_sum (f := fun k => (D.pair x i k - dist (v i) (v k))^2)
    (fun _ _ => sq_nonneg _) (mem_univ j)

def billBound (v : ι → Vec) (t : ℝ) : ℝ :=
  (∑ i, lossBound v i t) + ∑ i, ∑ j, pairBound v i j t

lemma bill_avg : (𝔼 x ∈ grid ι D.m, D.bill x) ≤ billBound v t := by
  simp only [bill, expect_add_distrib, expect_sum_comm]
  exact add_le_add (sum_le_sum fun _ _ => D.loss_avg _)
    (sum_le_sum fun _ _ => sum_le_sum fun _ _ => D.pair_avg ..)

lemma continuous_billBound (v : ι → Vec) : Continuous (billBound v) := by
  unfold billBound pairBound lossBound err reach
  fun_prop

lemma billBound_zero (v : ι → Vec) : billBound v 0 = 0 := by
  have herr (i : ι) : err v i 0 = 0 := by simp [err]
  have hl (i : ι) : lossBound v i 0 = 0 := by
    unfold lossBound
    rw [herr]
    unfold reach
    convert Real.sqrt_zero using 1
    congr 1; ring
  simp [billBound, pairBound, herr, hl]

end Frame

/-! ## Discrete regularization

We have values on a fine grid in a CAT(0) space. If these values satisfy
axis Lipschitz bounds for steps of some dyadic length `l` then we can
smooth them to obtain the same Lip bounds on steps of length 1 (on a
trimmed grid). We use only midpoints to smooth. In effect these are
dyadic means over cubes of translates; to get the needed coupling under
translations, the means can be taken recursively by averaging the two
submeans for offsets even and odd on one axis.
-/

section Regularize

variable {X : Type} [MetricSpace X] [Space X]

abbrev Mesh (ι X : Type) := (ι → ℕ) → X

def mid (f g : Mesh ι X) : Mesh ι X :=
  fun x => chord (f x) (g x) halfTime

/-- Axis Lip bounds at specified step lengths, allowing a padding also
determined by the lengths. -/
def Axis (m n : ℕ) (p : ι → ℝ) (h : ι → ℕ) (g : Mesh ι X) : Prop :=
  ∀ (i : ι) (x : ι → ℕ), (∀ j, (x + step i (h i)) j ≤ m + h j) →
    n * dist (g x) (g (x + step i (h i))) ≤ h i * p i

/-- `g` obtained using pointwise midpoints of shifted inputs. -/
def Smooth (l : ℕ) (f g : Mesh ι X) : Prop :=
  ∀ P : Mesh ι X → Prop, (∀ y ∈ box ι l, P (fun x => f (x + y))) →
    (∀ u v, P u → P v → P (mid u v)) →
    P g

omit [Fintype ι] in
private lemma halve {m n : ℕ} {p : ι → ℝ} {h : ι → ℕ} (k : ι) {g : Mesh ι X}
    (hg : Axis m n p (h + step k (h k)) g) :
    Axis m n p h (mid g (fun x => g (x + step k (h k)))) := by
  intro i x hx
  let s := step k (h k)
  have bound (j) : (x + step i (h i) + s) j ≤ m + (h + s) j := by
    rw [Pi.add_apply, Pi.add_apply h, ← add_assoc]
    gcongr; exact hx j
  have hn : (0:ℝ) ≤ n := by positivity
  unfold mid
  by_cases hik : i = k
  · subst i
    rw [chord_halfTime_symm]
    refine (mul_le_mul_of_nonneg_left (dist_chord_tip ..) hn).trans ?_
    specialize hg k x
    rw [Pi.add_apply h _ k, step_self, step_add, ← add_assoc] at hg
    rw [coe_halfTime]
    specialize hg bound
    push_cast at hg
    linear_combination hg / 2

  · specialize hg i
    simp only [Pi.add_apply h _ i, step_of_ne hik, add_zero] at hg
    refine (mul_le_mul_of_nonneg_left (dist_chord_le ..) hn).trans ?_
    have h0 := hg x (fun j => (Nat.le_add_right ..).trans (bound j))
    have h1 := hg (x+s)
    rw [add_right_comm] at h1
    rw [coe_halfTime]
    linear_combination h0/2 + h1 bound /2

private lemma descent {l : ℕ} (hl : ∃ k : ℕ, l = 2^k) (P : (ι → ℕ) → Prop)
    (base : P (fun _ => l))
    (move : ∀ h i, P (h + step i (h i)) → P h) :
    P (fun _ => 1) := by
  obtain ⟨a,ha⟩ := hl
  have lp : 0 < l := by rw [ha]; positivity
  by_contra bad
  let ok (h : ι → ℕ) := ∀ i, ∃ k : ℕ, h i * 2^k = l
  let s := (box ι l).filter fun h => ok h ∧ ¬ P h
  have mem (h) : h ∈ s ↔ ok h ∧ ¬ P h := by
    rw [mem_filter, and_iff_right_iff_imp]
    intro hh
    refine mem_box.mpr fun i => ?_
    obtain ⟨k,e⟩ := hh.1 i
    exact e ▸ Nat.le_mul_of_pos_right _ (by positivity)
  obtain ⟨h, hh, hmax⟩ := exists_maximal (s := s)
    ⟨fun _ => 1, (mem _).mpr ⟨fun i => ⟨a, by rw [one_mul, ha]⟩, bad⟩⟩
  obtain ⟨okh, nh⟩ := (mem _).mp hh
  obtain ⟨i, ne⟩ : ∃ i, h i ≠ l := by
    by_contra! e
    exact nh (funext e ▸ base)
  obtain ⟨_ | k,e⟩ := okh i
  · simp at e; contradiction
  let h' := h + step i (h i)
  have ok' : ok h' := by
    intro j
    by_cases he : j = i
    · subst j
      refine ⟨k, (?_ : _ = _).trans e⟩
      rw [show h' i = h i + h i by simp [h'], pow_succ]
      ring
    · simpa [h', step_of_ne he] using okh j
  have hle : h ≤ h' := fun _ => Nat.le_add_right ..
  have hh' : h' ∈ s := (mem _).mpr ⟨ok', mt (move h i) nh⟩
  have hle' := hmax hh' hle i
  simp [h'] at hle'
  rw [hle', zero_mul] at e
  omega

lemma smooth {m n l : ℕ} {p : ι → ℝ} {f : Mesh ι X}
    (hl : ∃ k : ℕ, l = 2^k) (hf : Axis m n p (fun _ => l) f) :
    ∃ g, Axis m n p (fun _ => 1) g ∧ Smooth l f g := by
  let P (h : ι → ℕ) := ∃ g, Axis m n p h g ∧ ∀ y ≤ h, Smooth l f (fun x => g (x+y))
  suffices hp : P (fun _ => 1) by
    obtain ⟨g,hg,H⟩ := hp
    exact ⟨g,hg,by simpa using H 0 (fun _ => Nat.zero_le _)⟩
  apply descent hl P
  · exact ⟨f,hf, fun y hy _ root _ => root y (mem_box.mpr hy)⟩
  · rintro h i ⟨g,hg,H⟩
    refine ⟨_, halve i hg, ?_⟩
    intro y hy Q base move
    let s := step i (h i)
    have h1 := H y (hy.trans fun _ => Nat.le_add_right ..) Q base move
    have h2 := H (y + s) (add_le_add hy le_rfl) Q base move
    simp only [← add_assoc] at h2
    exact move _ _ h1 h2

omit [Space X] in
lemma Axis.fine {m n : ℕ} {p : ι → ℝ} {g : Mesh ι X}
    (hg : Axis m n p (fun _ => 1) g)
    (x) (hx : x ∈ grid ι m) (i : ι) :
    n * dist (g x) (g (x + step i 1)) ≤ p i := by
  simpa using hg i x (fun j => Nat.le_succ_of_le (mem_box.mp (grid_unit_step hx i) j))

end Regularize

/-! ### Constructing frames given anchor data -/

section Setup

variable {X : Type} [MetricSpace X] {r b : Batch} {v : ι → Vec}

def tol (v : ι → Vec) (C h : ℝ) : ℝ :=
  h * (2*C + 2 + 4*extent v)

/-- Anchor and reference sites almost have their intended distances.
Ask for high precision to have plenty of control of the finest anchor increments. -/
def Net (v : ι → Vec) (A : Boundary ι r → X) : Prop :=
  ∀ a b, |dist (A a) (A b) - dist (refPos r v a) (refPos r v b)| ≤ r.h^3

def mark (r b : Batch) (x : ι → ℕ) : Boundary ι r :=
  anchor r (cell b.n x)

lemma Batch.sq_le (r : Batch) : r.h^2 ≤ r.h := pow_le_of_le_one r.hpos.le r.h_le (by decide)

lemma Batch.cube_le (r : Batch) : r.h^3 ≤ r.h := pow_le_of_le_one r.hpos.le r.h_le (by decide)

variable {A : Boundary ι r → X}

lemma Net.bound (h : Net v A) (a b) :
    dist (A a) (A b) ≤ dist (refPos r v a) (refPos r v b) + r.h^3 :=
  sub_le_iff_le_add'.mp (abs_le.mp (h a b)).2

lemma le_tol {C : ℝ} (hc : 0 ≤ C) (v : ι → Vec) (r : Batch) :
    r.h ≤ tol v C r.h := by
  have hw := extent_nonneg v
  exact le_mul_of_one_le_right r.hpos.le (by linarith)

private lemma Net.frame_aux [Space X] (h : Net v A) {m l : ℕ}
    (hm : m ≤ N r b) (hm2 : N r b ≤ 2*m)
    (hl : ∃ k : ℕ, l = 2^k)
    (hd : ∃ d, l = d*b.n)
    (pad : m+l ≤ N r b + b.n)
    (vlo : r.h^2 ≤ (l:ℝ)/(N r b))
    (vhi : (l:ℝ)/(N r b) ≤ r.h)
    {C : ℝ} (hc : 0 ≤ C) {f : Mesh ι X}
    (hf : ∀ x ∈ box ι (m+l),
      dist (f x) (A (mark r b x)) ≤ (l/(N r b):ℝ) * (C*r.h)) :
    ∃ D : Frame v r b (tol v C r.h) X,
      D.m = m ∧ D.F = A ∘ far r ∧ Smooth l f D.g := by
  have hn : (0:ℝ) < N r b := by exact_mod_cast N_pos ..
  let q := (l:ℝ) / N r b
  have hq : 0 ≤ q := (sq_nonneg _).trans vlo
  have hr := r.hpos
  have hw := extent_nonneg v
  have er (x) (hx : x ∈ box ι (m+l)) :
      refPos r v (mark r b x) = pos v r.side (cell b.n x) := by
    apply ref_anchor
    apply cell_box b.pos
    rw [Nat.add_mul, Nat.one_mul]
    exact mem_box.mpr fun i => (mem_box.mp hx i).trans pad
  have hax : Axis m (N r b) (fun i => ‖v i‖ + tol v C r.h) (fun _ => l) f := by
    obtain ⟨d,he⟩ := hd
    have hqd : q = (d:ℝ)/r.side := by
      rw [show q = (l:ℝ) / N r b from rfl, he, N, Nat.cast_mul, Nat.cast_mul,
        mul_div_mul_right _ _ b.pos_real.ne']
    intro i x hx
    let y := x + step i l
    have hy : y ∈ box ι (m+l) := mem_box.mpr hx
    have hx0 : x ∈ box ι (m+l) :=
      mem_box.mpr fun j => (Nat.le_add_right ..).trans (hx j)
    suffices hxy : dist (f x) (f y) ≤ q * (‖v i‖ + tol v C r.h) by
      calc
        _ ≤ (N r b : ℝ) * (q * (‖v i‖ + tol v C r.h)) :=
          mul_le_mul_of_nonneg_left hxy hn.le
        _ = _ := by rw [← mul_assoc, show q = (l:ℝ) / N r b from rfl, mul_div_cancel₀ _ hn.ne']
    have hh := h.bound (mark r b x) (mark r b y)
    have ey : cell b.n y = cell b.n x + step i d := by
      unfold y
      rw [he, cell_step b.pos]
    rw [er _ hx0, er _ hy, ey, dist_pos_step, ← hqd] at hh

    refine (dist_triangle4 _ (A (mark r b x)) (A (mark r b y)) _).trans ?_
    rw [dist_comm _ (f y)]
    unfold tol
    have slack : 0 ≤ q*r.h*(1+4*extent v) := by positivity
    change ∀ x ∈ _, _ ≤ q * _ at hf
    change _ ≤ q at vlo
    linear_combination hf x hx0 + hh + hf y hy + r.h*vlo + slack
  obtain ⟨g,hg,hs⟩ := smooth hl hax
  refine ⟨⟨m,hm,hm2,g, A ∘ far r, le_tol hc .., hg.fine, ?_, ?_⟩,rfl,rfl,hs⟩
  · intro x hx i
    have hx' : x ∈ box ι (m+l) :=
      mem_box.mpr fun j => (mem_box.mp hx j).trans (Nat.le_add_right ..)
    have ha z (hz : z ∈ box ι (m+l)) :
        dist (refPos r v (mark r b z)) (pos v (N r b) z) ≤ r.h * extent v := by
      rw [er z hz]
      refine (cell_dist b.pos v r.side z).trans ?_
      rw [r.inv_side]
      exact mul_le_mul_of_nonneg_right r.sq_le hw
    have hg0 : dist (g x) (A (mark r b x)) ≤ r.h * (C+1+3*extent v) := by
      refine hs (fun g => dist (g x) (A (mark r b x)) ≤ _) (fun y hy => ?_)
        (fun u v hu hv => Geoconvex.closedBall _ _ hu hv halfTime)
      have hz := box_add hx hy
      apply (dist_triangle _ (A (mark r b (x+y))) _).trans
      rw [dist_comm _ (A (mark r b x))]
      have dz := ha _ hz
      rw [dist_comm] at dz
      have hxy := dist_triangle4 (refPos r v (mark r b x)) (pos v (N r b) x)
        (pos v (N r b) (x+y)) (refPos r v (mark r b (x+y)))
      linear_combination hf _ hz + (C*r.h)*(vhi.trans r.h_le) +
        h.bound (mark r b x) (mark r b (x+y)) + r.cube_le +
        hxy + ha _ hx' + dz + dist_pos_add v x hy (N r b) + (extent v)*vhi

    calc
      _ ≤ r.h*(C+1+3*extent v) + (r.h^3 + r.h * extent v) := by
        refine (abs_sub_le _ (dist (A (mark r b x)) (A (far r i))) _).trans (add_le_add
          ((abs_dist_sub_le ..).trans hg0) ?_)
        exact (abs_sub_le _ (dist (refPos r v (mark r b x)) (refPos r v (far r i))) _).trans
          (add_le_add (h ..) ((abs_dist_sub_le ..).trans (ha _ hx')))
      _ ≤ _ := by unfold tol; linear_combination r.cube_le + r.h*hc
  · intro i j
    refine (mul_le_mul_of_nonneg_left (h.bound (far r i) (far r j)) hr.le).trans ?_
    simp only [far, refPos, dist_smul₀, Real.norm_of_nonneg r.pos_real.le]
    rw [mul_add, ← mul_assoc, mul_comm r.h (r.n:ℝ), r.n_mul_h, one_mul]
    exact add_le_add le_rfl
      ((mul_le_of_le_one_right hr.le (r.cube_le.trans r.h_le)).trans (le_tol hc ..))

/-- Frame for the lower price estimate. The field of hidden sites of
a putative bad extension lands close to the anchors; smooth with
a step through many cells to rectify microscopic distances.
-/
lemma Net.lower [Space X] (h : Net v A)
    {C : ℝ} (hc : 0 ≤ C) {f : Mesh ι X}
    (hf : ∀ x ∈ box ι (N r b),
      dist (f x) (A (mark r b x)) ≤ r.h^2*C) :
    ∃ D : Frame v r b (tol v C r.h) X,
      D.m = core r b ∧ D.F = A ∘ far r ∧ Smooth (L r b) f D.g := by
  refine h.frame_aux (core_le ..) (core_twice ..) (L_pow ..)
    ⟨r.n,rfl⟩ (by rw [core_L]; omega) (by rw [L_div_N]; exact r.sq_le)
    (L_div_N ..).le hc ?_
  rw [core_L, L_div_N]
  exact fun x hx => (hf x hx).trans_eq (by ring)

/-- Frame for the upper price estimate. Interpolate directly on the
anchors by smoothing with a step of one cell. -/
lemma Net.upper [Space X] (h : Net v A) (b : Batch)
    {C : ℝ} (hc : 0 ≤ C) :
    ∃ D : Frame v r b (tol v C r.h) X,
      D.m = N r b ∧ D.F = A ∘ far r ∧ Smooth b.n (A ∘ mark r b) D.g := by
  refine h.frame_aux le_rfl (by omega) b.pow ⟨1,(one_mul _).symm⟩ le_rfl
    (cell_div_N ..).ge ((cell_div_N ..).trans_le r.sq_le) hc ?_
  intro x _
  rw [Function.comp_apply, dist_self]
  have := r.hpos
  positivity

end Setup

end OAI.NumberTheory.Transcendence.Schanuel.Cube

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Monodromy
section

/-!
# Return disks with cyclic monodromy

Geometry for calibrating a cylinder using Leakage. From a finite group and
a chosen element, build an algebraic cover with markings in log coordinates.
Then make return disks on the base with controlled log lifts.

Not a result claim on its own.
-/

section
noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Turn

open Meromorphic Curves Equiv
open Metric Filter Set
open scoped Topology
open Real (exp)

def line : Line ℂ := .punctured {0}

structure Tower {G : Type} [Group G] (g : G) where
  cover : Cover line
  positive : 0 < cover.deg
  pt {Z : Type} : (G →* Perm Z) → ℂ → Point cover Z
  z {Z : Type} (ρ : G →* Perm Z) (x : ℂ) : (pt ρ x).z = (Complex.exp) x
  mark {Z : Type} (ρ : G →* Perm Z) (x : ℂ) : range (pt ρ x).mark = range ρ
  move {Z : Type} (ρ : G →* Perm Z) (x y : ℂ) : dist y x < 1 / 2 →
    pt ρ y = (pt ρ x).move ((Complex.exp) y)
  shift {Z : Type} (ρ : G →* Perm Z) (x : ℂ) (n : ℤ) :
    pt ρ (x + n * tatePeriod) = (pt ρ x).shift (ρ (g ^ n))

lemma pole_iff (z : ℂ) : z ∈ poles line ↔ z = 0 := by
  rw [poles, Line.mem_poles]
  simp [line, Line.punctured]

lemma mem_base (z : ℂ) : z ∈ Base line ↔ z ≠ 0 := by
  rw [Base, U, mem_compl_iff, Finset.mem_coe, pole_iff]

lemma exp_mem (x : ℂ) : (Complex.exp) x ∈ Base line := (mem_base _).2 (Complex.exp_ne_zero _)

lemma core {x : ℂ} {H : ℝ} (hx : ‖x‖ ≤ H) : Core line H ((Complex.exp) x) := by
  refine ⟨?_, fun z hz => ?_⟩
  · rw [Complex.norm_exp, Real.exp_le_exp]
    exact (Complex.re_le_norm x).trans hx
  · rw [(pole_iff z).1 hz, dist_zero_right, Complex.norm_exp, Real.exp_le_exp]
    exact (abs_le.mp ((Complex.abs_re_le_norm x).trans hx)).1

private def down (x : ℂ) : Base line := ⟨(Complex.exp) x, exp_mem x⟩

private abbrev multiples := AddSubgroup.zmultiples tatePeriod
private abbrev groupD := Multiplicative multiples

private lemma quotient : IsQuotientCoveringMap down groupD := by
  apply IsAddQuotientCoveringMap.toMultiplicative
  suffices ∀ s : Set ℂ, s = {z | z ≠ 0} → (h : ∀ x, (Complex.exp) x ∈ s) →
      IsAddQuotientCoveringMap (fun x => (⟨(Complex.exp) x, h x⟩ : s)) multiples from
    this (Base line) (Set.ext mem_base) exp_mem
  rintro _ rfl h
  exact Complex.isAddQuotientCoveringMap_exp

private def deck : ℤ ≃+ multiples :=
  .ofBijective ((zmultiplesHom ℂ tatePeriod).codRestrict multiples (fun n =>
    AddSubgroup.mem_zmultiples_iff.mpr ⟨n, rfl⟩)) (by
    constructor
    · intro n m h
      have h : n • tatePeriod = m • tatePeriod := congrArg Subtype.val h
      simpa [zsmul_eq_mul] using h
    · rintro ⟨x, hx⟩
      obtain ⟨n, h⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      exact ⟨n, Subtype.ext h⟩)

private lemma near (x y : ℂ) (h : dist y x < 1 / 2) : EllipticReturn.Near quotient x y := by
  have h₀ : x ∈ ball x (1 / 2) := mem_ball_self (by norm_num)
  obtain ⟨γ, hγ⟩ := ((convex_ball _ _).isPathConnected ⟨x, h₀⟩).joinedIn x h₀ y h
  have sub : ball ((Complex.exp) x) ‖(Complex.exp) x‖ ⊆ Base line := by
    intro z hz
    rw [mem_base]
    rintro rfl
    exact (mem_ball.mp hz).ne (dist_zero_left _)
  have range (t : unitInterval) : (Complex.exp) (γ t) ∈ ball ((Complex.exp) x) ‖(Complex.exp) x‖ := by
    have eq : (Complex.exp) (γ t) - (Complex.exp) x = ((Complex.exp) (γ t - x) - 1) * (Complex.exp) x := by
      rw [sub_mul, ← Complex.exp_add, sub_add_cancel, one_mul]
    rw [mem_ball, dist_eq_norm_sub, eq, norm_mul]
    have ht : ‖γ t - x‖ < 1 / 2 := (dist_eq_norm_sub _ _).symm.trans_lt (hγ t)
    apply mul_lt_of_lt_one_left (norm_pos_iff.mpr (Complex.exp_ne_zero x))
    exact (Complex.norm_exp_sub_one_le (ht.le.trans (by norm_num))).trans_lt (by linarith)
  -- Follow IsCoveringMap.eventually_monodromy_direct (Curves.Cover.Tame).
  unfold EllipticReturn.Near
  rw [← eq_direct (p := γ.map quotient.continuous) (convex_ball _ _) sub range]
  exact quotient.isCoveringMap.monodromy_map (.mk γ)

theorem tower [Cover.RET] {G : Type} [Group G] [Finite G] (g : G) : Nonempty (Tower g) := by
  let e := AddEquiv.toMultiplicative deck
  let ψ := (zpowersHom G g).comp (e.symm : groupD →* Multiplicative ℤ)
  obtain ⟨b⟩ := EllipticReturn.exists_markedCover quotient ψ
  refine ⟨⟨b.cover, b.deg_pos, b.pt, b.z, b.mark, ?_, ?_⟩⟩
  · exact fun ρ x y hy => b.move ρ (near x y hy)
  · intro Z ρ x n
    have eq : x + n * tatePeriod = e (Multiplicative.ofAdd n) • x :=
      (add_comm ..).trans (congrArg (· + x) (zsmul_eq_mul tatePeriod n).symm)
    have val : ψ (e (Multiplicative.ofAdd n)) = g ^ n := by simp [ψ]
    rw [eq, b.equivariant, val]

variable {x y z : ℂ} {H : ℝ}

lemma small (h : 4 ≤ H) : exp (-H) < 1 / 2 := by
  rw [Real.exp_neg, inv_eq_one_div]
  have : 2 < exp H := by linarith [Real.add_one_le_exp H]
  gcongr

private lemma local_log (hx : ‖x‖ ≤ H / 2) (h : 4 ≤ H)
    (hz : dist z ((Complex.exp) x) ≤ exp (-2 * H)) :
    ∃ w : ℂ, (Complex.exp) w = z ∧ dist w x ≤ exp (-H) := by
  let q := (z - (Complex.exp) x) / (Complex.exp) x
  have hq : 2 * ‖q‖ ≤ exp (-H) := by
    dsimp only [q]
    rw [norm_div, ← dist_eq_norm_sub, Complex.norm_exp,
      ← mul_div_assoc, div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    calc
      _ ≤ exp 1 * exp (-2 * H) := by
        have : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
        gcongr
      _ ≤ _ := by
        rw [← Real.exp_add, Real.exp_le_exp]
        linarith [(abs_le.mp (Complex.abs_re_le_norm x)).1]
  have hhalf : ‖q‖ ≤ 1 / 2 := by linarith [small h]
  refine ⟨x + Complex.log (1 + q), ?_, ?_⟩
  · rw [Complex.exp_add, Complex.exp_log]
    · dsimp only [q]
      rw [mul_add, mul_one, mul_div_cancel₀ _ (Complex.exp_ne_zero x)]
      abel
    · exact Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one
        (hhalf.trans_lt (by norm_num)))
  · rw [dist_eq_norm_sub, add_sub_cancel_left]
    linarith [Complex.norm_log_one_add_half_le_self hhalf, norm_nonneg q]

private lemma hit (hx : ‖x‖ ≤ H / 2) (h : 4 ≤ H)
    (hz : dist ((Complex.exp) z) ((Complex.exp) x) ≤ exp (-4 * H)) :
    ∃ n : ℤ, dist z (x + n * tatePeriod) ≤ exp (-H) := by
  obtain ⟨w, hw, hclose⟩ := local_log hx h
    (hz.trans (Real.exp_le_exp.mpr (by linarith)))
  obtain ⟨n, (hn : z = w + n * tatePeriod)⟩ :=
    Complex.exp_eq_exp_iff_exists_int.mp hw.symm
  exact ⟨n, by rw [hn, dist_add_right]; exact hclose⟩

private lemma unique {m n : ℤ} (hm : dist z (x + m * tatePeriod) < 1 / 2)
    (hn : dist z (x + n * tatePeriod) < 1 / 2) : m = n := by
  by_contra h
  have one : 1 ≤ ‖(m : ℂ) - (n : ℂ)‖ := by
    rw [← Int.cast_sub, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr h)
  have big : 1 ≤ ‖tatePeriod‖ := by
    simp [tatePeriod, abs_of_pos Real.pi_pos]
    linarith [Real.two_le_pi]
  have lt := (dist_triangle_left _ _ _).trans_lt (add_lt_add hm hn)
  rw [dist_add_left, dist_eq_norm_sub, ← sub_mul, norm_mul] at lt
  linarith [one_le_mul_of_one_le_of_one_le one big]

/-- A disk visit: starting in the outer ring of x or y (the caller can
pass y=x), reach near x over the good boundary. Both in log coordinates.
The turn labels specify the return marking. -/
structure Disk (M ω H : ℝ) (x y z : ℂ) where
  f : ℂ → ℂ
  good : Set Circle
  turn : Circle → ℤ
  analytic : AnalyticOnNhd ℂ f (closedBall 0 1)
  center : (Complex.exp) (f 0) = z
  bound (t : ℂ) : t ∈ closedBall 0 1 → ‖f t‖ ≤ M * H
  away (t : ℂ) : t ∈ closedBall 0 1 → exp (-5 * H) ≤ dist ((Complex.exp) (f t)) ((Complex.exp) x)
  close (t : Circle) : t ∈ good → dist ((Complex.exp) (f t)) ((Complex.exp) x) ≤ exp (-4 * H)
  small_bad : circleMeasure.real goodᶜ ≤ ω
  locally_eq (t : Circle) : t ∈ good → ∀ᶠ t' in 𝓝 t, t' ∈ good ∧ turn t' = turn t
  start : dist (f 0) y ≤ exp (-H)
  hit (t : Circle) : t ∈ good → dist (f t) (x + turn t * tatePeriod) ≤ exp (-H)

def HasDisks (M ω H : ℝ) : Prop :=
  ∀ x y z : ℂ, ‖x‖ ≤ H / 2 → ‖y‖ ≤ H / 2 → dist z ((Complex.exp) y) ≤ exp (-2 * H) →
    exp (-3 * H) ≤ dist z ((Complex.exp) x) → Nonempty (Disk M ω H x y z)

theorem disks (c : DiskReturn.CylinderReturns) (ω : ℝ) (hω : 0 < ω) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ H : ℝ, 4 ≤ H → HasDisks M ω H := by
  obtain ⟨M, hM, go⟩ := c ω hω
  refine ⟨M, hM, fun H hH x y z hx hy hz sep => ?_⟩
  obtain ⟨w, hw, hwy⟩ := local_log hy hH hz
  have bw : ‖w‖ ≤ H := by
    linarith [(norm_sub_norm_le w y).trans_eq (dist_eq_norm_sub _ _).symm, small hH]
  obtain ⟨f, an, f₀, bnd, r⟩ := go H (by linarith) w ((Complex.exp) x) bw (core (hx.trans (by linarith))).1
  obtain ⟨q, nn, avg, hitq⟩ := r.hit
  let good := {t | q t < 1}
  have close (t : Circle) (ht : t ∈ good) :
      dist ((Complex.exp) (f t)) ((Complex.exp) x) ≤ exp (-4 * H) :=
    (hitq t ht).le.trans (Real.exp_le_exp.mpr (by linarith))
  choose! n hn using fun t ht => hit hx hH (close t ht)
  refine ⟨⟨f, good, n, an, by rw [f₀, hw], bnd, ?_, close, ?_, ?_, by rwa [f₀], hn⟩⟩
  · intro t ht
    refine (le_min ?_ ?_).trans (r.avoid t ht)
    · rw [hw]
      exact (Real.exp_le_exp.mpr (by linarith : -5 * H ≤ -3 * H)).trans sep
    · exact Real.exp_le_exp.mpr (by linarith)
  · have intq : MeasureTheory.Integrable q circleMeasure :=
      q.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have eq : goodᶜ = {t | 1 ≤ q t} := by ext; simp [good]
    rw [eq, ← one_mul (circleMeasure.real _)]
    exact (MeasureTheory.mul_meas_ge_le_integral_of_nonneg (.of_forall nn) intq 1).trans avg.le
  · intro t ht
    have cont : ContinuousAt (fun a : Circle => dist (f a) (x + n t * tatePeriod)) t :=
      ((an t (by simp)).continuousAt.comp continuous_subtype_val.continuousAt).dist
        continuousAt_const
    filter_upwards [(isOpen_lt q.continuous continuous_const).mem_nhds ht,
      cont.eventually (gt_mem_nhds ((hn t ht).trans_lt (small hH)))] with t' ht' hd
    exact ⟨ht', unique ((hn t' ht').trans_lt (small hH)) hd⟩

end OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Turn

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.DiskReturn.Stopping
section

/-!
# Stopping disks with a barrier

Main result: `StoppingDisks.of_estimates`. We use the existing planar exit
disk lemma (`DiskExit`) and Subharmonic theory. To stop not quite at boundary
but still reach an open target, we give a criterion via a nonnegative
continuous superharmonic barrier dominating 1 on all bad exits.
It suffices for the two settings needed here:

* exiting a truncated punctured line, with a logarithmic barrier;
* cutting a disk again to enforce further running constraints:
  combine a barrier for those with a Poisson extension of the
  previous boundary penalty.
-/

noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.DiskReturn

open Metric Set Real InnerProductSpace

private lemma level {K : Set ℂ} (hK : IsCompact K) {f : ℂ → ℝ}
    (hf : ContinuousOn f K) (a : ℝ) : IsCompact {z ∈ K | f z ≤ a} :=
  hK.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic) (fun _ h => h.1)

private lemma stop {K U : Set ℂ} {x : ℂ} {V test : ℂ → ℝ} {r ε : ℝ}
    (hK : IsCompact K) (ho : IsOpen U) (hu : U ⊆ K) (hx : x ∈ U)
    (hv : Subharmonic (-V) K) (hv0 : ∀ z ∈ K, 0 ≤ V z) (he : V x < ε)
    (hc : ContinuousOn test K)
    (hedge : ∀ z ∈ K, z ∉ U → V z < 1 → test z < r) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall (0 : ℂ) 1) ∧ g 0 = x ∧ MapsTo g (closedBall (0 : ℂ) 1) U ∧
      ∃ q : C(Circle, ℝ), (∀ z, 0 ≤ q z) ∧ (∫ z, q z ∂circleMeasure) < ε ∧
        ∀ z, q z < 1 → test (g z) < r := by
  let δ := (ε - V x) / 2
  have hd : 0 < δ := half_pos (sub_pos.mpr he)
  have cv : ContinuousOn V K := by simpa using hv.continuousOn.neg
  have nne : Uᶜ.Nonempty := (nonempty_compl.mpr hK.ne_univ).mono (compl_subset_compl.mpr hu)
  let d z := infDist z Uᶜ ^ 2
  have cd : Continuous d := (continuous_infDist_pt _).pow _
  let L := {z ∈ {w ∈ K | V w ≤ 1 - δ} | (-test) z ≤ -r}
  have hL : IsCompact L :=
    level (level hK cv _) (hc.neg.mono (fun _ h => h.1)) _
  have hp : ∀ z ∈ L, 0 < d z := by
    rintro z ⟨⟨hz, hzv⟩, hzt⟩
    refine pow_pos ((ho.isClosed_compl.notMem_iff_infDist_pos nne).mp fun hz' => ?_) _
    exact (hedge z hz hz' (hzv.trans_lt (sub_lt_self _ hd))).not_ge (neg_le_neg_iff.mp hzt)
  obtain ⟨c, hc0, hcl⟩ := hL.exists_forall_le' cd.continuousOn hp
  obtain ⟨g, hg, h0, hm, hav⟩ :=
    DiskExit.approx.escape_of_bounded ho (hK.isBounded.subset hu) x hx (c * δ) (mul_pos hc0 hd)
  let w z := c⁻¹ • d (g z)
  let q z := V (g z) + δ + w z
  have cw : ContinuousOn w (closedBall (0 : ℂ) 1) :=
    (continuousOn_const (c := c⁻¹)).smul (cd.comp_continuousOn hg.continuousOn)
  have hmk : MapsTo g (closedBall (0 : ℂ) 1) K := hm.mono_right hu
  have cvg : ContinuousOn (fun z => V (g z)) (closedBall (0 : ℂ) 1) := cv.comp hg.continuousOn hmk
  have cq : ContinuousOn q (closedBall (0 : ℂ) 1) := (cvg.add continuousOn_const).add cw
  have cm (z : Circle) : g z ∈ K := hmk (sphere_subset_closedBall z.property)
  have pw (z) : 0 ≤ w z := mul_nonneg (by positivity) (sq_nonneg _)
  refine ⟨g, hg, h0, hm, ⟨_, (cq.mono sphere_subset_closedBall).domRestrict⟩, ?_, ?_, ?_⟩
  · exact fun z => add_nonneg (add_nonneg (hv0 _ (cm z)) hd.le) (pw _)
  · apply lt_of_eq_of_lt (avg_eq_integral_one q).symm
    have ci {s : ℂ → ℝ} (h : ContinuousOn s (closedBall (0 : ℂ) 1)) :=
      (h.mono sphere_subset_closedBall).circleIntegrable zero_le_one
    unfold q
    have ha : ContinuousOn (fun z => V (g z) + δ) (closedBall (0 : ℂ) 1) := cvg.add continuousOn_const
    rw [circleAverage_fun_add (ci ha) (ci cw),
      circleAverage_fun_add (ci cvg) (ci continuousOn_const), circleAverage_const]
    have ht := (hv.comp_analytic hg hmk).le_avg one_pos
    rw [show (-V) ∘ g = (-1 : ℝ) • (fun z => V (g z)) from
          funext fun z => (neg_one_smul ℝ _).symm,
      circleAverage_smul, Pi.smul_apply, h0, smul_eq_mul, smul_eq_mul] at ht
    have : circleAverage w 0 1 < δ := by
      rw [circleAverage_fun_smul, smul_eq_mul, inv_mul_lt_iff₀ hc0]
      exact hav
    linarith only [this, ht, show δ = (ε - V x) / 2 from rfl]
  · intro z hz
    change V (g z) + δ + w z < 1 at hz
    by_contra! hn
    have : 1 ≤ w z := by
      rw [show w z = c⁻¹ * d (g z) from rfl, le_inv_mul_iff₀ hc0, mul_one]
      exact hcl _ ⟨⟨cm z, by linarith only [hz, pw z]⟩, neg_le_neg hn⟩
    linarith only [hz, hd, this, hv0 _ (cm z)]

private lemma pay (q : C(Circle, ℝ)) (hq : ∀ z, 0 ≤ q z) :
    ∃ P : ℂ → ℝ, Subharmonic (-P) (closedBall (0 : ℂ) 1) ∧ (∀ z ∈ (closedBall (0 : ℂ) 1), 0 ≤ P z) ∧
      P 0 = (∫ z, q z ∂circleMeasure) ∧ ∀ z : Circle, P z = q z := by
  classical
  let u z := if h : z ∈ sphere 0 1 then q ⟨z, h⟩ else 0
  have ue : (fun z : Circle => u z) = ⇑q :=
    funext fun z => dite_eq_left z.property
  have cu : ContinuousOn u (sphere 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun z : Circle => u z)
    exact ue.symm ▸ q.continuous
  have hp : Subharmonic (-(poisson u 0 1)) (closedBall (0 : ℂ) 1) := Subharmonic.harmonic (poisson.continuousOn cu).neg (by
    rw [interior_closedBall _ one_ne_zero]
    exact (poisson.harmonic cu).neg)
  have doneQ (z : Circle) : poisson u 0 1 z = q z :=
    (poisson.of_sphere z.property).trans (congrFun ue z)
  refine ⟨_, hp, fun z hz => ?_, ?_, doneQ⟩
  · refine neg_nonpos.mp (hp.le_const_closedBall one_pos (fun w hw => ?_) z hz)
    exact neg_nonpos.mpr ((hq _).trans_eq (doneQ ⟨w, hw⟩).symm)
  · rw [poisson.center cu one_pos, avg_eq_integral_one, ue]

private lemma cut {p : Bool → ℂ} {H B ε : ℝ} {x t : ℂ} {f : ℂ → ℂ}
    (hf : Returns p H B ε x t f)
    (V : ℂ → ℝ) (cv : ContinuousOn V (closedBall (0 : ℂ) 1)) (hvn : ∀ z ∈ (closedBall (0 : ℂ) 1), 0 ≤ V z)
    (h0 : V 0 < 1) (hv : Subharmonic (-V) {z ∈ (closedBall (0 : ℂ) 1) | V z ≤ 1}) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (closedBall (0 : ℂ) 1) ∧ g 0 = 0 ∧ MapsTo g (closedBall (0 : ℂ) 1) (ball 0 1) ∧
      (∀ z ∈ (closedBall (0 : ℂ) 1), V (g z) < 1) ∧ Returns p H B (ε + V 0) x t (f ∘ g) := by
  obtain ⟨q, hq, hav, hhit⟩ := hf.hit
  obtain ⟨P, hp, hpn, hp0, hpeq⟩ := pay q hq
  let U := {z ∈ ball 0 1 | V z < 1}
  let K := {z ∈ (closedBall (0 : ℂ) 1) | V z ≤ 1}
  have ho : IsOpen U :=
    (cv.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball isOpen_Iio
  have hu : U ⊆ K := fun z hz => ⟨ball_subset_closedBall hz.1, hz.2.le⟩
  have hs : K ⊆ (closedBall (0 : ℂ) 1) := (fun _ h => h.1)
  have hps : Subharmonic (-(P + V)) K := by
    rw [neg_add]
    exact (hp.mono hs).add hv
  have he : (P + V) 0 < ε + V 0 := by simpa only [Pi.add_apply, hp0, add_lt_add_iff_right]
  have edge z (hz : z ∈ K) (hz' : z ∉ U) (hc : (P + V) z < 1) :
      dist (f z) t < exp (-4.25 * H) := by
    rw [Pi.add_apply] at hc
    have h1 : V z < 1 := (le_add_of_nonneg_left (hpn _ hz.1)).trans_lt hc
    have h2 : P z < 1 := (le_add_of_nonneg_right (hvn _ hz.1)).trans_lt hc
    have hsph : z ∈ sphere 0 1 :=
      le_antisymm (mem_closedBall.mp hz.1) (le_of_not_gt fun h => hz' ⟨h, h1⟩)
    exact hhit ⟨z, hsph⟩ ((hpeq _).symm.trans_lt h2)
  obtain ⟨g, hg, hg0, hm, hb⟩ :=
    stop (level (isCompact_closedBall ..) cv _) ho hu ⟨mem_ball_self one_pos, h0⟩
      hps (fun z hz => add_nonneg (hpn _ hz.1) (hvn _ hz.1)) he
      ((continuous_id.dist (continuous_const (y := t))).comp_continuousOn
        (hf.analytic.continuousOn.mono hs)) edge
  have hmd : MapsTo g (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := hm.mono_right (hu.trans hs)
  refine ⟨g, hg, hg0, fun _ hz => (hm hz).1, fun z hz => (hm hz).2, ?_⟩
  exact ⟨hf.analytic.comp hg hmd, by simp [hg0, hf.center],
    fun _ hz => hf.core _ (hmd hz), fun _ hz => hf.avoid _ (hmd hz), hb⟩

private abbrev ld (p z : ℂ) := log (dist z p)

private lemma harm_ld (p : ℂ) {K : Set ℂ} (h : ∀ z ∈ K, 0 < dist z p) :
    HarmonicOnNhd (ld p) K := by
  unfold ld
  simp_rw [dist_eq_norm]
  exact fun z hz => (analyticAt_id.sub analyticAt_const).harmonicAt_log_norm
    (sub_ne_zero.mpr (dist_pos.mp (h z hz)))

private lemma ld_upper {x t p z : ℂ} {A H : ℝ} (ha : 0 ≤ A * H) (hh : 1 ≤ H)
    (ht : dist x t ≤ exp (A * H)) (hp : dist x p ≤ exp (A * H))
    (hz : -4.75 * H ≤ ld t z) (hzt : 0 < dist z t) (hzp : 0 < dist z p) :
    ld p z ≤ ld t z + (A + 7) * H := by
  let y := ld t z + (A + 7) * H
  apply (log_le_iff_le_exp hzp).mpr
  have hp' : exp (A * H) ≤ exp (y - 2) := exp_le_exp.mpr (by dsimp [y]; linarith)
  have hz' : dist z t ≤ exp (y - 2) :=
    (log_le_iff_le_exp hzt).mp (by dsimp [y, ld]; linarith)
  calc
    _ ≤ dist z t + dist t x + dist x p :=
      (dist_triangle z x p).trans (by gcongr; exact dist_triangle z t x)
    _ ≤ 3 * exp (y - 2) := by rw [dist_comm t x]; linarith
    _ ≤ exp 2 * exp (y - 2) := by gcongr; linarith [add_one_le_exp 2]
    _ = exp y := by rw [← exp_add, add_sub_cancel]

private def pot (p : Bool → ℂ) (t : ℂ) (A H : ℝ) :=
  (3:ℝ) • ld t + (fun _ => (3 * A + 30) * H) - ld (p false) - ld (p true)

private lemma pot_bound {x t z : ℂ} {p : Bool → ℂ} {A H : ℝ}
    (ha : 0 ≤ A * H) (hh : 1 ≤ H)
    (hx : Clear p (A * H) x) (ht : dist x t ≤ exp (A * H))
    (hzt : exp (-4.75 * H) ≤ dist z t) (hzp : ∀ i, 0 < dist z (p i)) (i) :
    |ld (p i) z| ≤ pot p t A H z := by
  have hz := (exp_pos _).trans_le hzt
  have hl : -4.75 * H ≤ ld t z := (le_log_iff_exp_le hz).mpr hzt
  have hf j := ld_upper ha hh ht (hx j).2 hl hz (hzp j)
  simp only [pot, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  cases i <;> exact abs_le.mpr ⟨by linarith [hf true, hf false], by linarith [hf true, hf false]⟩

private lemma pot_small {x t : ℂ} {p : Bool → ℂ} {A H : ℝ}
    (hx : Clear p (A * H) x) (ht : dist x t ≤ exp (A * H)) (hxt : 0 < dist x t) :
    pot p t A H x ≤ (8 * A + 30) * H := by
  have l i : -(A * H) ≤ ld (p i) x :=
    (le_log_iff_exp_le (dist_pos.mpr (hx.ne i))).mpr (hx i).1
  have u : ld t x ≤ A * H := (log_le_iff_le_exp hxt).mpr ht
  simp only [pot, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith only [u, l false, l true]

private lemma base (p : Bool → ℂ) {A B H ε : ℝ} (ha : 1 ≤ A) (hab : A < B) (hh : 1 ≤ H)
    (hb : 8 * A + 30 < B * ε) (he : 0 < ε)
    (x t : ℂ) (hx : Clear p (A * H) x) (ht : dist x t ≤ exp (A * H)) :
    ∃ f, Returns p H B ε x t f := by
  have hp := zero_lt_one.trans_le hh
  have hah := mul_pos (zero_lt_one.trans_le ha) hp
  have habh := mul_lt_mul_of_pos_right hab hp
  have hbh := hah.trans habh
  have hr : exp (-4.75 * H) < exp (-4.25 * H) := exp_lt_exp.mpr (by linarith)
  by_cases close : dist x t ≤ exp (-4.75 * H)
  · exact ⟨fun _ => x, analyticOnNhd_const, rfl, fun _ _ => hx.mono habh.le,
      fun _ _ => min_le_left .., 0, by simp, by simpa, fun _ _ => close.trans_lt hr⟩
  let r := exp (-4.75 * H)
  let K := {z | r ≤ dist z t ∧ Clear p (B * H) z}
  let U := {z | r < dist z t ∧
    ∀ i, exp (-(B * H)) < dist z (p i) ∧ dist z (p i) < exp (B * H)}
  have cd (a : ℂ) : Continuous (fun z => dist z a) := continuous_id.dist continuous_const
  have hK : IsCompact K := by
    refine (isCompact_closedBall (p false) (exp (B * H))).of_isClosed_subset
      ?_ (fun z hz => (hz.2 false).2)
    unfold K Clear
    rw [ofPred_and, ofPred_forall]
    exact (isClosed_le continuous_const (cd _)).inter (isClosed_iInter fun i =>
      (isClosed_le continuous_const (cd _)).inter (isClosed_le (cd _) continuous_const))
  have ho : IsOpen U := by
    unfold U
    rw [ofPred_and, ofPred_forall]
    exact (isOpen_lt continuous_const (cd _)).inter (isOpen_iInter_of_finite fun i =>
      (isOpen_lt continuous_const (cd _)).inter (isOpen_lt (cd _) continuous_const))
  have hu : U ⊆ K :=
    fun _ hz => ⟨hz.1.le, fun i => ⟨(hz.2 i).1.le, (hz.2 i).2.le⟩⟩
  have hxu : x ∈ U :=
    ⟨lt_of_not_ge close, fun i =>
      ⟨(exp_lt_exp.mpr (neg_lt_neg habh)).trans_le (hx i).1,
        (hx i).2.trans_lt (exp_lt_exp.mpr habh)⟩⟩
  have post z (hz : z ∈ K) := (exp_pos _).trans_le hz.1
  have pos z (hz : z ∈ K) i := dist_pos.mpr (hz.2.ne i)
  let V := (B * H)⁻¹ • pot p t A H
  have harm : HarmonicOnNhd V K := by
    have hl i := harm_ld (p i) (fun z hz => pos z hz i)
    exact ((((harm_ld _ post).const_smul.add (harmonicOnNhd_const _)).sub
      (hl false)).sub (hl true)).const_smul
  have pb z (hz : z ∈ K) := pot_bound hah.le hh hx ht hz.1 (pos z hz)
  have hpos z (hz : z ∈ K) : 0 ≤ V z :=
    mul_nonneg (inv_nonneg.mpr hbh.le) ((abs_nonneg _).trans (pb z hz false))
  have hsmall : V x < ε := by
    refine (inv_mul_lt_iff₀ hbh).mpr ((pot_small hx ht (post _ (hu hxu))).trans_lt ?_)
    rw [mul_right_comm B]
    exact mul_lt_mul_of_pos_right hb hp
  have edge z (hz : z ∈ K) (hz' : z ∉ U) (hv : V z < 1) : dist z t < exp (-4.25 * H) := by
    have hb' : pot p t A H z < B * H := by simpa using (inv_mul_lt_iff₀ hbh).mp hv
    by_contra! hn
    refine hz' ⟨hr.trans_le hn, fun i => ?_⟩
    obtain ⟨l, u⟩ := abs_lt.mp ((pb z hz i).trans_lt hb')
    exact ⟨(lt_log_iff_exp_lt (pos z hz i)).mp l, (log_lt_iff_lt_exp (pos z hz i)).mp u⟩
  obtain ⟨g, hg, h0, hm, hq⟩ := stop hK ho hu hxu (Subharmonic.harmonicOnNhd harm.neg)
    hpos hsmall (cd t).continuousOn edge
  exact ⟨g, hg, h0, fun _ hz => (hu (hm hz)).2,
    fun _ hz => (min_le_right ..).trans (hu (hm hz)).1, hq⟩

theorem StoppingDisks.of_estimates : StoppingDisks := by
  refine ⟨?_, DiskReturn.cut⟩
  intro A ha ε he
  obtain ⟨B, hb⟩ := exists_gt (max A ((8 * A + 30) / ε))
  obtain ⟨hab, hb⟩ := max_lt_iff.mp hb
  exact ⟨B, ha.trans hab.le, fun p H hh =>
    DiskReturn.base p ha hab hh ((div_lt_iff₀ he).mp hb) he⟩

/-! ## Cylinder -/

open Filter
open scoped Topology

theorem Returns.congr {p : Bool → ℂ} {H B ε : ℝ} {x t : ℂ} {f g : ℂ → ℂ}
    (h : Returns p H B ε x t f)
    (he : ∀ z ∈ (closedBall (0 : ℂ) 1), g =ᶠ[𝓝 z] f) : Returns p H B ε x t g := by
  have e z hz := (he z hz).self_of_nhds
  obtain ⟨q, hp, ha, hq⟩ := h.hit
  refine ⟨fun z hz => (h.analytic z hz).congr (he z hz).symm,
    (e 0 (by simp)).trans h.center, ?_, ?_, q, hp, ha, ?_⟩
  · intro z hz; rw [e z hz]; exact h.core z hz
  · intro z hz; rw [e z hz]; exact h.avoid z hz
  · intro z hz; rw [e z (sphere_subset_closedBall z.property)]; exact hq z hz

theorem thicken {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1))
    {S : Set ℂ} (ho : IsOpen S) (hm : MapsTo f (closedBall (0 : ℂ) 1) S) :
    ∃ R > 1, AnalyticOnNhd ℂ f (ball 0 R) ∧ MapsTo f (ball 0 R) S := by
  let U := {z | AnalyticAt ℂ f z ∧ f z ∈ S}
  have hu : (closedBall (0 : ℂ) 1) ⊆ interior U := by
    intro z hz
    exact mem_interior_iff_mem_nhds.mpr ((hf z hz).eventually_analyticAt.and
      ((hf z hz).continuousAt (ho.mem_nhds (hm hz))))
  obtain ⟨δ, hd, h⟩ := (isCompact_closedBall ..).exists_thickening_subset_open
    isOpen_interior hu
  rw [thickening_closedBall hd zero_le_one] at h
  exact ⟨δ + 1, by linarith, fun _ hz => (interior_subset (h hz)).1,
    fun _ hz => (interior_subset (h hz)).2⟩

theorem liftLog {f : ℂ → ℂ} {x : ℂ} (hf : AnalyticOnNhd ℂ f (closedBall (0 : ℂ) 1))
    (hn : ∀ z ∈ (closedBall (0 : ℂ) 1), f z ≠ 0) (hx : Complex.exp x = f 0) :
    ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u (closedBall (0 : ℂ) 1) ∧ u 0 = x ∧
      ∀ z ∈ (closedBall (0 : ℂ) 1), Complex.exp ∘ u =ᶠ[𝓝 z] f := by
  obtain ⟨R, hr, ha, hm⟩ := thicken hf isOpen_compl_singleton (fun z hz => hn z hz)
  have hs : (closedBall (0 : ℂ) 1) ⊆ ball 0 R := closedBall_subset_ball hr
  obtain ⟨g, hg, he, -⟩ := Curves.Kernel.Disc.exists_log (one_pos.trans hr)
    ha.differentiableOn (fun z hz => hm hz)
  refine ⟨fun z => x - g 0 + g z, analyticOnNhd_const.add
    ((hg.analyticOnNhd isOpen_ball).mono hs), sub_add_cancel .., fun z hz => ?_⟩
  filter_upwards [isOpen_ball.mem_nhds (hs hz)] with w hw
  have hz0 : (0 : ℂ) ∈ (closedBall (0 : ℂ) 1) := by simp
  rw [Function.comp_apply, Complex.exp_add, Complex.exp_sub, hx, he 0 (hs hz0),
    div_self (hn _ hz0), one_mul, he w hw]

private lemma real_clear (D' : ℝ) (z : ℂ) :
    Clear 0 D' (Complex.exp z) ↔ |z.re| ≤ D' := by
  simp [Clear, Complex.norm_exp, abs_le]

private lemma re_bound {w : ℂ} {L : ℝ} (h : |w.re| ≤ L) :
    ‖w‖ ^ 2 ≤ 2 * L ^ 2 - (w ^ 2).re := by
  rw [Complex.sq_norm, Complex.normSq_apply, sq w, Complex.mul_re]
  nlinarith [sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2]

private lemma choose_large {A y : ℝ} (ha : 1 ≤ A) (hy : 0 < y) :
    ∃ B, A ≤ B ∧ 2 * A ^ 2 + 1 < B ^ 2 * y := by
  obtain ⟨B, h⟩ := exists_gt (max A ((2 * A ^ 2 + 1)/y))
  obtain ⟨hab, hb⟩ := max_lt_iff.mp h
  exact ⟨B, hab.le, (div_lt_iff₀ hy).mp
    (hb.trans_le (by nlinarith [ha.trans_lt hab]))⟩

theorem CylinderReturns.of_estimates (w : StoppingDisks) : CylinderReturns := by
  intro ε he
  obtain ⟨A, ha, hA⟩ := w.base 2 (by norm_num) (ε / 2) (by positivity)
  obtain ⟨B, hab, hb⟩ := choose_large ha (y := min (ε / 2) 1) (by positivity)
  refine ⟨B, ha.trans hab, fun H hh x t hx ht => ?_⟩
  have hr := (Complex.abs_re_le_norm x).trans hx
  have hc := (real_clear _ x).mpr (hr.trans (show H ≤ 2 * H by linarith))
  have hd : dist (Complex.exp x) t ≤ exp (2 * H) := calc
    _ ≤ ‖Complex.exp x‖ + ‖t‖ := dist_le_norm_add_norm ..
    _ ≤ exp H + exp H := add_le_add (by
      rw [Complex.norm_exp]; exact exp_le_exp.mpr (abs_le.mp hr).2) ht
    _ ≤ _ := by
      rw [two_mul, exp_add, ← two_mul]
      gcongr
      linarith [add_one_le_exp H]
  obtain ⟨f, hf⟩ := hA 0 H hh _ _ hc hd
  obtain ⟨u, hu, h0, hu'⟩ := liftLog hf.analytic
    (fun z hz => (hf.core z hz).ne false) hf.center.symm
  have hret := hf.congr hu'
  let V z := ((B * H)^2)⁻¹ * (2 * (A * H)^2 - (u z ^ 2).re)
  have harm : HarmonicOnNhd V (closedBall (0 : ℂ) 1) :=
    ((harmonicOnNhd_const _).sub (fun z hz => ((hu z hz).pow 2).harmonicAt_re)).const_smul
  have hh0 := zero_lt_one.trans_le hh
  have hb0 := mul_pos (zero_lt_one.trans_le (ha.trans hab)) hh0
  have hvb z (hz : z ∈ (closedBall (0 : ℂ) 1)) := re_bound ((real_clear _ _).mp (hret.core z hz))
  have hvn z (hz : z ∈ (closedBall (0 : ℂ) 1)) : 0 ≤ V z :=
    mul_nonneg (by positivity) ((sq_nonneg _).trans (hvb z hz))
  have hv : V 0 < min (ε / 2) 1 := by
    apply (inv_mul_lt_iff₀ (sq_pos_of_pos hb0)).mpr
    rw [h0]
    calc
      _ ≤ (2 * A ^ 2 + 1) * H ^ 2 := by
        have : -(x ^ 2).re ≤ H ^ 2 := (neg_le_abs _).trans
          ((Complex.abs_re_le_norm _).trans (by rw [norm_pow]; gcongr))
        linarith only [this]
      _ < _ := by rw [mul_pow B, mul_right_comm]; gcongr
  obtain ⟨hve, hv1⟩ := lt_min_iff.mp hv
  obtain ⟨g, hg, hg0, hm, hgv, hfin⟩ := w.cut hret V harm.continuousOn hvn hv1
    ((Subharmonic.harmonicOnNhd harm.neg).mono (fun _ h => h.1))
  have hmd := hm.mono_right ball_subset_closedBall
  refine ⟨u ∘ g, hu.comp hg hmd, by simpa [hg0], ?_, hfin.mono (by gcongr) (by linarith)⟩
  intro z hz
  apply le_of_sq_le_sq _ hb0.le
  refine (hvb _ (hmd hz)).trans ?_
  simpa using ((inv_mul_lt_iff₀ (sq_pos_of_pos hb0)).mp (hgv z hz)).le

end OAI.NumberTheory.Transcendence.Schanuel.DiskReturn

end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Cube.Scaffold
section

/-!
## Scaffold

Labels per bin, covering boundary pins as well as hidden sites,
repeated. On top of the expense of pin-only labels (β, or close),
an extension can spend some excess; but if the excess is moderate then
every hidden site is close to its bin's pin. This is the role of the
repetition.

Also here: preparation of the neighborhood and device.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Tensor TensorPrice Finset Filter Topology
open Geodesic (Geometry)
open scoped Classical

variable {K ι : Type} [Field K] [Fintype ι] (r b : Batch)

/-- Surface scale. -/
def J (ι : Type) [Fintype ι] (r b : Batch) := N r b ^ (Fintype.card ι - 1)

/-- Total label count divided by J. -/
def budget (ι : Type) [Fintype ι] (r : Batch) := Fintype.card (Cell ι r) * r.side

lemma J_pos (ι : Type) [Fintype ι] (r b : Batch) : 0 < J ι r b := pow_pos (N_pos ..) _

lemma tiles [Nonempty ι] : Fintype.card (Tile ι r b) = N r b * J ι r b := by
  unfold Tile
  rw [Fintype.card_coe, card_grid, J, ← pow_succ', Nat.sub_add_cancel Fintype.card_pos]

abbrev Slots (ι : Type) [Fintype ι] (r b : Batch) :=
  Cell ι r × Fin (r.side * J ι r b)

variable (K ι)

abbrev scaffold : Raw K (Sites ι r b) :=
  Raw.pi fun s : Slots ι r b => Raw.label K (span b s.1) (Fin 2)

lemma support (x : (scaffold K ι r b).X) (h : (scaffold K ι r b).val x ≠ 0) :
    (scaffold K ι r b).val x = 1 ∧
      ∃ f : Slots ι r b → Fin 2, x = fun s _ => f s := by
  change (∏ s, shared _ _ K (x s)) ≠ 0 at h
  have k (s) : ∀ i j, x s i = x s j := by
    by_contra e
    exact prod_ne_zero_iff.mp h s (mem_univ _) (ite_eq_right e)
  constructor
  · apply prod_eq_one
    intro s _
    exact ite_eq_left (k s)
  · exact ⟨fun s => x s (.inl boxZero), funext fun s => funext fun _ => k ..⟩

lemma sparse : (Function.support (scaffold K ι r b).val).ncard ≤
    2 ^ (budget ι r * J ι r b) := by
  let g (f : Slots ι r b → Fin 2) : (scaffold K ι r b).X := fun s _ => f s
  have sub : Function.support (scaffold K ι r b).val ⊆ g '' Set.univ := by
    intro x hx
    obtain ⟨f, rfl⟩ := (support K ι r b x hx).2
    exact ⟨f, trivial, rfl⟩
  apply (Set.ncard_le_ncard sub).trans
  apply (Set.ncard_image_le (Set.finite_univ)).trans
  simp only [Set.ncard_univ, Nat.card_eq_fintype_card, Slots, Fintype.card_fun,
    Fintype.card_prod, Fintype.card_fin, budget, mul_assoc, le_refl]

abbrev device [Nonempty ι] : Device K ι (Boundary ι r) where
  N := N r b
  J := J ι r b
  Npos := N_pos ..
  Jpos := J_pos ..
  Tile := Tile ι r b
  card := tiles ..
  X := Hidden ι r b
  tile := place
  scaffold := scaffold K ι r b
  live := by
    unfold scaffold
    rw [Raw.pi_obj]
    exact prod_ne_zero_iff.mpr fun _ _ => Raw.label_ne _ _ _
  indicator x := or_iff_not_imp_left.mpr fun h => (support _ _ _ _ x h).1

variable {K ι r b}

/-- Baseline expense from corners (divided by J). -/
def baseline (p : Price K (Boundary ι r)) : ℝ :=
  r.side * ∑ c, p.width (pins c)

lemma baseline_nonneg (p : Price K (Boundary ι r)) : 0 ≤ baseline p :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => p.width_nonneg _)

lemma continuous_baseline : Continuous (baseline : Price K (Boundary ι r) → _) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ => Price.continuous_eval _)

lemma expense (q : Price K (Sites ι r b)) :
    q (scaffold K ι r b).obj =
      J ι r b * (r.side * ∑ c, q.width (span b c)) := by
  unfold scaffold
  rw [Raw.pi_obj, q.prod, Fintype.sum_prod_type]
  change (∑ c, ∑ _ : Fin (r.side * J ι r b), q.width (span b c)) = _
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
    ← mul_sum]
  ring
  exact fun _ _ => Raw.label_ne _ _ _

lemma expense_le (q : Price K (Sites ι r b))
    (h : ∀ c, q.width (span b c) ≤ (q.pull Sum.inl).width (pins c)) :
    q (scaffold K ι r b).obj ≤ J ι r b * baseline (q.pull Sum.inl) := by
  rw [expense, baseline]
  gcongr with c
  exact h c

lemma pins_le [Laws] (q : Price K (Sites ι r b)) (c) :
    (q.pull Sum.inl).width (pins c) ≤ q.width (span b c) := by
  rw [Price.width_pull]
  apply Laws.width_mono
  rintro _ ⟨z, rfl⟩
  exact ⟨.inl z, rfl⟩

lemma expense_ge [Laws] (q : Price K (Sites ι r b)) :
    J ι r b * baseline (q.pull Sum.inl) ≤ q (scaffold K ι r b).obj := by
  rw [expense, baseline]
  gcongr with c
  exact pins_le q c

lemma width_gap [Laws] (q : Price K (Sites ι r b)) {g : ℝ}
    (h : q (scaffold K ι r b).obj ≤ J ι r b * (baseline (q.pull Sum.inl) + g)) (c) :
    q.width (span b c) - (q.pull Sum.inl).width (pins c) ≤ r.h ^ 2 * g := by
  rw [expense, mul_le_mul_iff_right₀ (Nat.cast_pos.mpr (J_pos ..)), ← sub_le_iff_le_add',
    baseline, ← mul_sub, ← sum_sub_distrib] at h
  rw [← r.inv_side, le_inv_mul_iff₀ (Nat.cast_pos.mpr r.side_pos)]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) h
  exact single_le_sum (fun i _ => sub_nonneg.mpr (pins_le q i)) (mem_univ c)

lemma rough [Laws] [Nonempty ι] {B' : Type}
    (f : Boundary ι r → B') (p : Price K B') :
    ∃ q' : Price K (B' ⊕ Hidden ι r b), q'.pull Sum.inl = p ∧
      let q := q'.pull (Sum.map f id)
      q (scaffold K ι r b).obj ≤ (budget ι r:ℝ) * J ι r b * p.width f ∧
        ∀ i W, q ((device K ι r b).place i W) = 0 := by
  let a := anchor (ι := ι) r 0
  let k : B' ⊕ Hidden ι r b → B' := Sum.elim id (fun _ => f a)
  refine ⟨p.pull k, by rw [← Price.pull_comp]; exact Geodesic.pull_id p, ?_⟩
  dsimp only
  rw [← Price.pull_comp]
  let q := p.pull (k ∘ Sum.map f id)
  have hw (c : Cell ι r) : q.width (span b c) ≤ p.width f := by
    unfold q
    rw [Price.width_pull]
    apply Laws.width_mono
    rintro _ ⟨z|x, rfl⟩
    · exact ⟨pins c z, rfl⟩
    · exact ⟨a, rfl⟩
  constructor
  · rw [expense]
    calc
      _ ≤ J ι r b * (r.side * ∑ _ : Cell ι r, p.width f) := by
        gcongr with c; exact hw c
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, budget, Nat.cast_mul]; ring
  · intro i W
    rw [Price.pull_apply, Device.place, Obj.map_map]
    exact Laws.colocate p W (f a)

namespace Challenge

variable (c : Challenge K ι)

def price : Price K ι := c.H.pull c.v

def ref (r) := c.H.pull (refPos r c.v)

/-- Boundary price close to reference tests. -/
structure Near (p : Price K (Boundary ι r)) : Prop where
  pairs (i j) : |p.d i j - dist (refPos r c.v i) (refPos r c.v j)| ≤ r.h ^ 3
  estimate : |baseline p - baseline (c.ref r)| ≤ 1/8
  remote (W) : W ∈ c.L → r.h * p.pull (far r) W ≤ c.price W + c.η

lemma ref_remote [Laws] [Geometry K] (r) (W) :
    r.h * (c.ref r).pull (far r) W = c.price W := by
  rw [ref, ← Price.pull_comp]
  have e : refPos r c.v ∘ far r = fun i => (r.n:ℝ) • c.v i := rfl
  rw [e, c.base.homog.place r.pos_real.le, ← mul_assoc, mul_comm r.h,
    r.n_mul_h, one_mul, price]

private lemma eventually_abs {A : Type*} [TopologicalSpace A] (x : A) {f : A → ℝ}
    (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, |f y - f x| ≤ ε :=
  (hf.tendsto x).eventually (Metric.closedBall_mem_nhds _ hε)

lemma nhds [Laws] [Geometry K] (r) : ∀ᶠ p in 𝓝 (c.ref r), c.Near p := by
  have hp : ∀ᶠ p in 𝓝 (c.ref r), ∀ i j,
      |p.d i j - dist (refPos r c.v i) (refPos r c.v j)| ≤ r.h ^ 3 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    rw [← c.base.dist, ← Price.d_pull]
    exact eventually_abs _ (Price.continuous_d i j) (pow_pos r.hpos _)
  have h : ∀ᶠ p in 𝓝 (c.ref r), ∀ W ∈ c.L, r.h * p.pull (far r) W ≤ c.price W + c.η := by
    refine (eventually_all_finset _).mpr fun W _ => ?_
    have cont : Continuous (fun p : Price K (Boundary ι r) => r.h * p.pull (far r) W) :=
      continuous_const.mul (Price.continuous_eval _)
    exact (cont.tendsto _).eventually (ge_mem_nhds (by rw [c.ref_remote]; exact lt_add_of_pos_right _ c.pos))
  filter_upwards [hp, eventually_abs (c.ref r) continuous_baseline (ε := 1/8) (by norm_num), h]
    with p hp' hb h'
  exact ⟨hp', hb, h'⟩

abbrev outline [Laws] [Geometry K] (r : Batch) : Outline c.H where
  B := Boundary ι r
  b := refPos r c.v
  unit := ⟨_, _, ref_unit ..⟩
  U := {p | c.Near p}
  nhds := c.nhds r
  β := baseline (c.ref r)
  nonneg := baseline_nonneg _
  C := budget ι r

/-- Coefficient of allowed distance to designated anchor, in bin units. -/
def allowance : ℝ :=
  Fintype.card (Corner ι) * (extent c.v + 1) + c.price c.T

lemma allowance_nonneg : 0 ≤ c.allowance := by
  have := extent_nonneg c.v
  have := c.price.nonneg c.T
  unfold allowance; positivity

variable {c}

lemma Near.pins_bound [Laws] {p : Price K (Boundary ι r)} (h : c.Near p) (i) :
    p.width (pins i) ≤ r.h^2 * (Fintype.card (Corner ι) * (extent c.v + 1)) := by
  refine (Laws.width_star p _ (anchor r i.val)).trans ?_
  calc
    _ ≤ ∑ _ : Corner ι, (r.h^2 * extent c.v + r.h^2) := by
      apply sum_le_sum
      intro z _
      refine (sub_le_iff_le_add'.mp (abs_le.mp (h.pairs _ _)).2).trans ?_
      exact add_le_add (ref_pins c.v i z)
        (pow_le_pow_of_le_one r.hpos.le r.h_le (by decide : 2 ≤ 3))
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

lemma Near.close [Laws] {q : Price K (Sites ι r b)} (h : c.Near (q.pull Sum.inl))
    (low : q (scaffold K ι r b).obj ≤
      J ι r b * (baseline (q.pull Sum.inl) + c.price c.T)) (x : Hidden ι r b) :
    q.d (.inr x) (.inl (mark r b x.val)) ≤ r.h^2 * c.allowance := by
  let i : Cell ι r := ⟨_, cell_box b.pos x.2⟩
  have w : q.width (span b i) ≤ r.h^2 * c.allowance := by
    rw [allowance, mul_add]
    exact (sub_le_iff_le_add'.mp (width_gap q low i)).trans (add_le_add (h.pins_bound _) le_rfl)
  change q.d _ (.inl (anchor r i.val)) ≤ _
  rw [← pins_zero]
  exact (Laws.d_width q (span b i) (.inr ⟨x, rfl⟩) (.inl boxZero)).trans w

lemma Near.net {X : Type} [MetricSpace X] {p : Price K X} (e : p.d = dist)
    {A : Boundary ι r → X} (h : c.Near (p.pull A)) : Net c.v A := by
  intro a b
  rw [← e, ← Price.d_pull]
  exact h.pairs ..

end Challenge

/-! ### Smoothing controls prices -/

def stencil {ι X : Type} (g : Mesh ι X) (x : ι → ℕ) : ι → X :=
  fun i => g (x + step i 1)

variable {X : Type}

/-- Fill in hidden positions. -/
def fill (b) (A : Boundary ι r → X) (g : Mesh ι X) : Sites ι r b → X :=
  Sum.elim A (fun x => g x.val)

lemma tile_fill [Nonempty ι] (p : Price K X)
    (A : Boundary ι r → X) (g : Mesh ι X) (x : Tile ι r b) (T) :
    p.pull (fill b A g) ((device K ι r b).place x T) =
      p.pull (stencil g x.val) T := by
  rw [Device.place, Price.pull_apply, Obj.map_map]
  rfl

open CAT

variable [Laws] [Geometry K] [MetricSpace X] [Space X] {p : Price K X}

lemma Smooth.sum (e : p.d = dist) {l m n : ℕ} {f g : Mesh ι X}
    (h : Smooth l f g) (hm : m+l ≤ n) (T) :
    ∑ x ∈ grid ι m, p.pull (stencil g x) T ≤
      ∑ x ∈ grid ι n, p.pull (stencil f x) T := by
  refine h (fun g => (∑ x ∈ grid ι m, p.pull (stencil g x) T) ≤
      ∑ x ∈ grid ι n, p.pull (stencil f x) T) ?_ ?_
  · intro y hy
    calc
      _ = ∑ z ∈ (grid ι m).image (· + y), p.pull (stencil f z) T := by
        rw [sum_image (fun _ _ _ _ he => add_right_cancel he)]
        refine sum_congr rfl fun x _ => ?_
        rw [show stencil (fun t => f (t + y)) x = stencil f (x+y) from
          funext fun i => congrArg f (add_right_comm ..)]
      _ ≤ _ := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Price.nonneg ..)
        intro z hz
        obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
        exact mem_grid.mpr fun i =>
          (add_lt_add_of_lt_of_le (mem_grid.mp hx i) (mem_box.mp hy i)).trans_le hm
  · intro u v hu hv
    refine (sum_le_sum (fun x _ =>
      Geodesic.chord p e (stencil u x) (stencil v x) halfTime T)).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, coe_halfTime]
    linarith only [hu, hv]

omit [Laws] [Geometry K] [MetricSpace X] [Space X] in
lemma boundary_fill (b) (A : Boundary ι r → X) (g : Mesh ι X) :
    (p.pull (fill b A g)).pull Sum.inl = p.pull A :=
  (Price.pull_comp ..).symm

lemma Smooth.expense (e : p.d = dist) {A : Boundary ι r → X} {g}
    (h : Smooth b.n (A ∘ mark r b) g) :
    p.pull (fill b A g) (scaffold K ι r b).obj ≤
      J ι r b * baseline (p.pull A) := by
  refine h (fun g => p.pull (fill b A g) _ ≤ _) ?_ ?_
  · intro y hy
    rw [← boundary_fill b A (fun x => (A ∘ mark r b) (x+y))]
    apply expense_le
    intro c
    rw [boundary_fill, Price.width_pull, Price.width_pull]
    apply Laws.width_mono
    rintro _ ⟨z|x, rfl⟩
    · exact ⟨z, rfl⟩
    · obtain ⟨z, hz, eq⟩ := cell_add b.pos x.val.val hy
      refine ⟨⟨z, hz⟩, ?_⟩
      change A (anchor r (c.val + z)) = A (anchor r (cell b.n (x.val.val+y)))
      rw [eq, x.property]
  · intro u v hu hv
    have eq : fill b A (mid u v) =
        fun i => chord (fill b A u i) (fill b A v i) halfTime := by
      ext i
      cases i with
      | inl i => exact (chord_same (A i) halfTime).symm
      | inr => rfl
    rw [eq]
    refine (Geodesic.chord p e ..).trans ?_
    rw [coe_halfTime]
    linarith only [hu, hv]

end OAI.NumberTheory.Transcendence.Schanuel.Cube

end
end
end

-- OAI.NumberTheory.Transcendence.Schanuel.Cube.Amplification
section

namespace OAI.NumberTheory.Transcendence.Schanuel.Cube

open Tensor TensorPrice CAT Finset Filter Topology
open Geodesic (Geometry)
open scoped Classical BigOperators

namespace Challenge

variable {K ι : Type} [Field K] [Fintype ι]

/-- Requirements on coefficient A and coarse grid r. -/
structure Ready (c : Challenge K ι) (A : ℝ) (r : Batch) : Prop where
  nn : 0 ≤ A
  motion {X : Type} (p : Price K X) (f g : ι → X) {W} :
    W ∈ c.L → p.pull f W ≤ p.pull g W + (∑ i, p.d (f i) (g i)) * A
  pay : c.price c.T ≤ c.η ^ 2 * A
  small : Frame.billBound c.v (tol c.v c.allowance r.h) * A ≤ 1/4
  core :
    c.price c.T - 3/4 ≤ (1 - r.h) ^ Fintype.card ι * (c.price c.T - 1/2)

lemma prep [Laws] (c : Challenge K ι) : ∃ A r, Ready c A r := by
  choose m nn move using fun W : Obj K ι => obj_motion W
  let A := max (∑ W ∈ c.L, m W) (c.price c.T / c.η^2)
  let fee h := Frame.billBound c.v (tol c.v c.allowance h) * A
  let floor h := ((1:ℝ)-h) ^ Fintype.card ι * (c.price c.T - 1/2)
  have f₀ : fee 0 = 0 := by simp [fee, tol, Frame.billBound_zero]
  have hi : c.price c.T - 3/4 < floor 0 := by simp [floor]; norm_num
  have lim (f : ℝ → ℝ) (hf : Continuous f) :
      Tendsto (fun k => f (Batch.of k).h) atTop (𝓝 (f 0)) :=
    (hf.tendsto _).comp Batch.tendsto_h
  obtain ⟨k, hs, hc⟩ := (((lim fee (by unfold fee tol; exact ((Frame.continuous_billBound _).comp (continuous_id.mul continuous_const)).mul continuous_const)).eventually
    (ge_mem_nhds (show fee 0 < 1/4 by rw [f₀]; norm_num))).and
    ((lim floor (by unfold floor; fun_prop)).eventually (le_mem_nhds hi))).exists
  refine ⟨A, Batch.of k, ⟨?_, ?_, ?_, hs, hc⟩⟩
  · exact (sum_nonneg (fun W _ => nn W)).trans (le_max_left ..)
  · intro X p f g W hW
    exact (move W p f g).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((single_le_sum (fun x _ => nn x) hW).trans (le_max_left ..))
      (sum_nonneg fun _ _ => p.d_nonneg ..)))
  · rw [← div_le_iff₀' (pow_pos c.pos _)]
    exact le_max_right ..

variable [Laws] [Geometry K] {c : Challenge K ι} {A : ℝ} {r b : Batch}

/-- Microscopic prices on a regularized stencil, with small mean error. -/
lemma Ready.frame (ok : Ready c A r)
    {X : Type} [MetricSpace X] [Space X] {p : Price K X} (e : p.d = dist)
    {a : Boundary ι r → X} (near : c.Near (p.pull a))
    (D : Frame c.v r b (tol c.v c.allowance r.h) X)
    (hF : D.F = a ∘ far r) :
    ∃ err : (ι → ℕ) → ℝ, (∀ x, 0 ≤ err x) ∧
      (𝔼 x ∈ grid ι D.m, err x) ≤ 1/2 ∧
      ∀ x,
        c.price c.T ≤ N r b * p.pull (stencil D.g x) c.T + err x ∧
        ∀ W ∈ c.L, N r b * p.pull (stencil D.g x) W ≤ c.price W + err x := by
  refine ⟨fun x => 1/4 + D.bill x * A, fun x => add_nonneg (by norm_num)
    (mul_nonneg (D.bill_nonneg x) ok.nn), ?_, ?_⟩
  · rw [expect_add_distrib, expect_const (grid_nonempty D.m_pos), ← expect_mul]
    have := (mul_le_mul_of_nonneg_right D.bill_avg ok.nn).trans ok.small
    linarith only [this]
  intro x
  let q := p.scale (N r b) (by positivity)
  let f := stencil D.g x
  let g := D.y x
  -- Price upper bounds for the chord positions.
  have up W (hW : W ∈ c.L) : q.pull g W ≤ c.price W + c.η := by
    have t := Geodesic.chord p e (fun _ => D.g x) D.F (Frame.time r b) W
    rw [show p.pull (fun _ => D.g x) W = 0 from Laws.colocate .., mul_zero, zero_add] at t
    refine (mul_le_mul_of_nonneg_left t (show (0:ℝ) ≤ N r b by positivity)).trans ?_
    rw [← mul_assoc, Frame.n_mul_time, hF, Price.pull_comp]
    exact near.remote _ hW
  have d i j : q.d i j = N r b * dist i j := by rw [← e]; rfl
  have bill : (∑ i, q.d (f i) (g i)) * A ≤ D.bill x * A := by
    simp_rw [d]
    exact mul_le_mul_of_nonneg_right (D.loss_le_bill x) ok.nn
  constructor
  · change c.price c.T ≤ q.pull f c.T + _
    rcases le_total (D.bill x) (c.η^2) with small|big
    · -- The scaled-back chord configuration passes the finite test.
      have l : c.price c.T - 1/8 ≤ q.pull g c.T := by
        refine c.cert _ (fun i j => ?_) up
        rw [Price.d_pull, d]
        exact le_of_sq_le_sq (by rw [sq_abs]; exact (D.pair_le_bill x i j).trans small) c.pos.le
      have h := ok.motion q g f c.target
      simp_rw [show ∀ i, q.d (g i) (f i) = q.d (f i) (g i)
        from fun _ => (Geometry.wirelaws q).comm ..] at h
      linarith only [bill, l, h]
    · -- Outlier; charge the entire target.
      linarith only [ok.pay.trans (mul_le_mul_of_nonneg_right big ok.nn),
        (q.pull f).nonneg c.T]
  · intro W hW
    change q.pull f W ≤ _
    linarith only [ok.motion q f g hW, up W hW, c.le, bill]

variable [Nonempty ι]

omit [Laws] in
lemma tiles_real (r b : Batch) :
    (#(grid ι (N r b)):ℝ) = N r b * (J ι r b:ℝ) := by
  rw [← Fintype.card_coe]
  exact_mod_cast tiles (ι := ι) r b

omit [Laws] in
lemma core_real (r b : Batch) :
    (#(grid ι (Cube.core r b)):ℝ) =
      N r b * (J ι r b:ℝ) * (1-r.h)^Fintype.card ι := by
  rw [← tiles_real, card_grid, card_grid, Nat.cast_pow, Nat.cast_pow,
    ← mul_pow, ← core_div_N r b, mul_div_cancel₀ _ (by exact_mod_cast (N_pos ..).ne')]

omit [Nonempty ι] in
lemma hull (q : Price K (Sites ι r b)) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Space X) (p : Price K X)
      (a : Boundary ι r → X) (f : Mesh ι X),
      p.d = dist ∧ p.pull (fill b a f) = q := by
  obtain ⟨X, _, _, p, t, e, h⟩ := Geodesic.realize q
  let a := t ∘ Sum.inl
  let f x := t (.inr (clip _ x))
  refine ⟨X, inferInstance, inferInstance, p, a, f, e, ?_⟩
  have eq : fill b a f = t := by
    ext i
    cases i with
    | inl => rfl
    | inr x =>
      change t (.inr (clip _ x.val)) = _
      rw [clip_val]
  rwa [eq]

/-- Tile lower bound given moderate scaffold excess. -/
lemma Ready.tile_bound (ok : Ready c A r) (q : Price K (Sites ι r b))
    (h : c.Near (q.pull Sum.inl))
    (cheap : q (scaffold K ι r b).obj ≤
      J ι r b * (baseline (q.pull Sum.inl) + c.price c.T)) :
    J ι r b * (c.price c.T - 3/4) ≤
      ∑ x : Tile ι r b, q ((device K ι r b).place x c.T) := by
  obtain ⟨X, _, _, p, a, f, e, rfl⟩ := hull q
  have near : c.Near (p.pull a) := by rwa [boundary_fill] at h
  have close : ∀ x ∈ box ι (N r b),
      dist (f x) (a (mark r b x)) ≤ r.h^2 * c.allowance := by
    intro x hx
    have t := h.close cheap (⟨x, hx⟩ : Hidden ι r b)
    rw [Price.d_pull, e] at t
    exact t
  obtain ⟨D, hm, hF, smooth⟩ := (near.net e).lower c.allowance_nonneg close
  obtain ⟨err, _, avg, good⟩ := ok.frame e near D hF
  let price x := p.pull (stencil D.g x) c.T
  have lo : c.price c.T - 1/2 ≤ N r b * 𝔼 x ∈ grid ι D.m, price x := by
    have hl := expect_le_expect (s := grid ι D.m) (fun x _ => (good x).1)
    rw [expect_const (grid_nonempty D.m_pos), expect_add_distrib, ← mul_expect] at hl
    exact sub_le_iff_le_add.mpr (hl.trans (add_le_add le_rfl avg))
  calc
    _ ≤ J ι r b * ((1-r.h)^Fintype.card ι * (N r b * 𝔼 x ∈ grid ι D.m, price x)) :=
      mul_le_mul_of_nonneg_left (ok.core.trans
        (mul_le_mul_of_nonneg_left lo (pow_nonneg (sub_nonneg.mpr r.h_le) _))) (by positivity)
    _ = ∑ x ∈ grid ι D.m, price x := by
      rw [← card_mul_expect, hm, core_real]
      ring
    _ ≤ ∑ x ∈ grid ι (N r b), p.pull (stencil f x) c.T :=
      smooth.sum e (by rw [hm, core_L]) c.T
    _ = _ := by
      rw [← sum_attach]
      exact sum_congr rfl fun x _ => (tile_fill p a f x c.T).symm

lemma Ready.lower (ok : Ready c A r) (q : Price K (Sites ι r b))
    (h : c.Near (q.pull Sum.inl)) :
    J ι r b * (baseline (c.ref r) + c.price c.T - 1) ≤
      q (scaffold K ι r b).obj + ∑ x : Tile ι r b, q ((device K ι r b).place x c.T) := by
  have est := (abs_le.mp h.estimate).1
  rcases le_total (q (scaffold K ι r b).obj)
      (J ι r b * (baseline (q.pull Sum.inl) + c.price c.T)) with cheap|expensive
  · refine le_trans ?_ (add_le_add (expense_ge q) (ok.tile_bound q h cheap))
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [est]) (by positivity)
  · refine le_add_of_le_of_nonneg (le_trans ?_ expensive) (sum_nonneg fun _ _ => q.nonneg _)
    exact mul_le_mul_of_nonneg_left (by linarith only [est]) (by positivity)

lemma Ready.good (ok : Ready c A r) (b) :
    Good (c.outline r) c.v c.T c.L (device K ι r b) where
  sparse := sparse ..
  rough f p := rough f p
  lower := ok.lower
  upper := by
    intro B' _ f q h
    change Boundary ι r → B' at f
    change c.Near (q.pull f) at h
    have : Nonempty B' := ⟨f (anchor r 0)⟩
    obtain ⟨X, _, _, p, k, e, rfl⟩ := Geodesic.realize q
    rw [← Price.pull_comp] at h
    obtain ⟨D, hm, hF, smooth⟩ := (h.net e).upper b c.allowance_nonneg
    obtain ⟨err, nn, avg, good⟩ := ok.frame e h D hF
    let F : B' ⊕ Hidden ι r b → X := Sum.elim k (fun x => D.g x.val)
    refine ⟨p.pull F, (Price.pull_comp ..).symm, ?_⟩
    have eq : (p.pull F).pull (Sum.map f id) = p.pull (fill b (k ∘ f) D.g) := by
      rw [← Price.pull_comp]
      congr 1
      funext i
      cases i <;> rfl
    rw [eq]
    refine ⟨?_, fun x : Tile ι r b => err x.val, fun x => nn _, ?_, ?_⟩
    · refine (smooth.expense e).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      change _ ≤ baseline (c.ref r) + 1
      linarith only [(abs_le.mp h.estimate).2]
    · refine le_trans (sum_attach (grid ι (N r b)) err).le ?_
      change _ ≤ (N r b : ℝ) * (J ι r b:ℝ)
      rw [← tiles_real, ← hm, ← card_mul_expect]
      exact mul_le_of_le_one_right (by positivity) (avg.trans (by norm_num))
    · intro x W hW
      rw [tile_fill]
      exact (good x.val).2 W hW

lemma wins (c : Challenge K ι) : c.Won := by
  obtain ⟨_, r, ok⟩ := prep c
  refine ⟨c.outline r, fun t => ?_⟩
  obtain ⟨b, hb⟩ := Batch.exists_ge t
  exact ⟨device K ι r b, hb.trans (n_le_N ..), ok.good b⟩

end Challenge

/-- Assembly step: cube amplifier. -/
theorem of_estimates [Laws] : Amplification := by
  intro K _ _ e
  have := Geodesic.geometry e
  obtain ⟨H, h⟩ := base (K := K)
  exact ⟨H, h.dist, reduction Challenge.wins h, h.profile e⟩

end OAI.NumberTheory.Transcendence.Schanuel.Cube

end
