import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part013Grid
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part053CoeffsSubring
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part063Samples
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part100Height
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Compiler.Slots.Spec
section

/-!
# Slot compiler interface

A wrapper for the case of block-diagonal gates (labels and copies)
with tensor products of independent slots on each block. Poly state
and memory widths, as well as the number of sectors, are controlled
up to a slack factor. The wrapper takes care of
* packing, slot dimensions, rank and precision,
* costs for finite alphabets of terminal kernels,
* the numerical hypotheses of the underlying compiler.

The rules consume **single-slot** witnesses:
a good witness affirms the reading action on selected sectors, with
an error+rank guarantee in ideal coordinates;
a terminal witness gives an expansion with the same kernel over all
blocks and allows an error+rank deviation after state gauges;
bridges allow comparison to arbitrary new gates via state gauges.
Slots may be correlated (the same outer index picks one matrix for each
slot; the sample conditions are joint), but memories never mix between
slots.

Everything uses natural logs.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

namespace Slots

open Tensor.Sensor MatrixApprox
open MumfordTate.L (layout)
open Fintype (card)

/-- Common parameters.
* `a`: slack, `A`: larger cost allowance;
* `k`: sample side scale;
* `m`: log allowance;
* `N`: number of idle labels required in the good criterion.
-/
structure Scale where
  a : ℝ
  A : ℝ
  k : ℕ
  m : ℝ
  N : ℕ

namespace Scale

variable (p : Scale)

/-- Parameter hypotheses for base width b, state width h, slot count s. -/
structure Valid (b h s : ℕ) : Prop where
  base_pos : 0 < b
  slot_pos : 0 < s
  base : (b : ℝ) ≤ p.a
  state : (h : ℝ) ≤ p.a
  slots : (s : ℝ) ≤ p.a
  plenty : 100 ≤ p.a
  allowance : Real.exp (p.a ^ 1000) ≤ p.A
  size : Real.exp (p.a ^ 1000) ≤ p.k
  length : (p.k : ℝ)^((b+h)*s+4) ≤ p.m
  idle_pos : 0 < p.N
  idle : (p.N : ℝ) ≤ Real.exp (p.a * p.m)

/-- Sector-control footprint of a single slot, with z sectors. -/
def mass (b h : ℕ) (z : ℝ) : ℝ :=
  z * (p.k : ℝ) ^ (b + 2*h)

/-- Rank allowance for a single slot. -/
def rank (b h : ℕ) (z : ℝ) : ℝ := p.mass b h z / p.A ^ 2

/-- Upper bound on total sector count. -/
def cap (b s : ℕ) : ℝ :=
  p.a * p.N * (p.k : ℝ) ^ (b*s)

/-- Rank unit on the packed gate. -/
def fee (b h s : ℕ) : ℝ :=
  p.N * (p.k : ℝ) ^ (2*(b+h)*s) / p.A

/-- Precision required in single slots for good criterion. -/
def target : ℝ := p.A ^ 2 * p.m

/-- Precision required for packed precision P at log scale v. -/
def prec (v P : ℝ) : ℝ := P + p.A * (p.m + v)

/-- The game format we use. -/
abbrev Arena := Game (p.A * p.m) p.A

/-! ## Single-slot hypotheses -/

/-- The state and memory widths fit. -/
structure Fits (b h : ℕ) (Y M Y' M' : Type)
    [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M'] : Prop where
  state : (card Y : ℝ) ≤ p.a * (p.k : ℝ)^h
  state' : (card Y' : ℝ) ≤ p.a * (p.k : ℝ)^h
  mem : (card M : ℝ) ≤ p.a * (p.k : ℝ)^(b+h)
  mem' : (card M' : ℝ) ≤ p.a * (p.k : ℝ)^(b+h)

/-- State and memory exponents. -/
structure Chart (B H Y M Y' M' : Type) where
  y : Y → H →₀ ℕ
  x : M → B ⊕ H →₀ ℕ
  y' : Y' → H →₀ ℕ
  x' : M' → B ⊕ H →₀ ℕ
  state : Spans (p.k - 1) y
  memory : Spans (p.k - 1) x
  degree : ∃ d : ℕ, (d : ℝ) ≤ p.a * p.k ∧ BoundedDeg d y' ∧ BoundedDeg d x'

section

variable {B H Z Y M Y' M' A C : Type}
  [Fintype B] [Fintype H] [Fintype Z]
  [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
  [Fintype A] [Fintype C]

/-- After state gauges, approximate an ideal gate reading on all the
required sectors. -/
def Ready (e : p.Chart B H Y M Y' M') (pick : Z → (B → ℂ) → Prop)
    (T : Matrix (C × M') (A × M) ℂ) : Prop :=
  ∃ (L : Matrix (Z × Y') C ℂ) (R : Matrix A (Z × Y) ℂ)
      (U : Matrix (Z × Y' × M') (Z × Y × M) ℂ),
    Near (p.rank (card B) (card H) (card Z)) (-p.target)
      (warp L R T) (layout U) ∧
    MatSmall (p.a * p.m) (layout U) ∧
    ∀ i w, pick i w → Reads U e.y' e.x' e.y e.x i w

/-- A small enough kernel. -/
structure Cheap (K : Kernel B (Y' × M') (Y × M)) : Prop where
  degree : ∃ d : ℕ, (d : ℝ) ≤ p.a * p.k ∧ K.LowDeg d
  alphabet : ∃ q : ℝ, (K.size : ℝ) ≤ Real.exp q ∧ 0 ≤ q ∧ q ^ 8 ≤ Real.log p.k

/-- Approximate a gate obtained from the terminal expansion. -/
def Ends (h : ℕ) (P : ℝ) (K : Kernel B (Y' × M') (Y × M))
    (w : Z → B → ℂ) (T : Matrix (C × M') (A × M) ℂ) : Prop :=
  ∃ (L : Matrix C (Z × Y') ℂ) (R : Matrix (Z × Y) A ℂ)
      (U : Matrix (Z × Y' × M') (Z × Y × M) ℂ),
    Expands w K U ∧
    Near (p.rank (card B) h (card Z)) (-P)
      T (warp L R (layout U))

/-- Dimension hypothesis used to pay for ranks when tensoring. -/
def Input (b h : ℕ) (z : ℝ) (A M : Type) [Fintype A] [Fintype M] : Prop :=
  (card (A × M) : ℝ) ≤ p.a ^ 2 * p.mass b h z

end

/-- The marked sectors attain rich samples on disjoint blocks. -/
def Rich {Z D : Type} [Fintype D] (pick : Z → (D → ℂ) → Prop) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J)
    (f : I × J → Z) (w : I → J → D → ℂ),
    p.N ≤ card I ∧ Function.Injective f ∧
    (∀ i j, pick (f (i,j)) (w i j)) ∧
    (∀ i, Samples.Resolves (p.k - 1) p.m (w i)) ∧
    (∀ i j d, ‖w i j d‖ ≤ Real.exp (p.m / p.k))

/-! ## Conclusions and packing conventions -/

end Scale

/-- A slot approximates a state warp, including an absolute rank allowance. -/
def CloseFrom {F : Type} [NormedField F] {A M C M' A' C' : Type}
    [Fintype A] [Fintype M] [Fintype A'] [Fintype C']
    (r h : ℝ) (T : Matrix (C × M') (A × M) F)
    (U : Matrix (C' × M') (A' × M) F) : Prop :=
  ∃ L R, Near r h T (warp L R U)

/-- Approximate defeat (to be used in `Game.step` or `Game.step_poly`). -/
def Falters {l cost : ℝ} (g : Game l cost) {F : Type} [NormedField F] [CharZero F]
    {A M C M' : Type} [Fintype A] [Fintype M] [Fintype C] [Fintype M']
    (t r P : ℝ) (T : Matrix (C × M') (A × M) F) : Prop :=
  ∃ D, g.lost t r D ∧ MatSmall (-P) (T - D)

/-- Picked global sector if all slot sectors read. -/
def picks {X B S : Type} {Z : S → Type}
    (pick : X → ∀ i, Z i → (B → ℂ) → Prop) (z : X × (∀ i, Z i)) (w : B × S → ℂ) :
    Prop :=
  ∀ i, pick z.1 i (z.2 i) (fun b => w (b,i))

/-- Point of a global sector. -/
def points {X B S : Type} {Z : S → Type}
    (w : X → ∀ i, Z i → B → ℂ) (z : X × (∀ i, Z i)) (bs : B × S) : ℂ :=
  w z.1 bs.2 (z.2 bs.2) bs.1

/-! ## Single and multi selectors -/

structure Single (p : Scale) (B H : Type) [Fintype B] [Fintype H]
    (g : p.Arena) : Prop where
  good {X Z Y M Y' M' A C : Type}
      [Fintype X] [DecidableEq X] [Fintype Z]
      [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M'] [Fintype A] [Fintype C]
      {T : X → Matrix (C × M') (A × M) ℂ}
      {e : p.Chart B H Y M Y' M'}
      {pick : X → Z → (B → ℂ) → Prop}
      (fits : p.Fits (card B) (card H) Y M Y' M')
      (sectors : (card X : ℝ) * card Z ≤ p.cap (card B) 1)
      (ready : ∀ x, p.Ready e (pick x) (T x))
      (rich : p.Rich (fun z : X × Z => pick z.1 z.2)) :
      ¬ g.lost 0 (p.fee (card B) (card H) 1) (stack T)
  terminal {X Z Y M Y' M' A C : Type}
      [Fintype X] [DecidableEq X] [Fintype Z]
      [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M'] [Fintype A] [Fintype C]
      {T : X → Matrix (C × M') (A × M) ℂ}
      {P : ℝ}
      {K : Kernel B (Y' × M') (Y × M)}
      {w : X → Z → B → ℂ}
      (fits : p.Fits (card B) (card H) Y M Y' M')
      (sectors : (card X : ℝ) * card Z ≤ p.cap (card B) 1)
      (cheap : p.Cheap K)
      (ends : ∀ x, p.Ends (card H) P K (w x) (T x))
      (thin : Samples.Thin p.a p.k (fun z : X × Z => w z.1 z.2)) :
      Falters g 1 (4 * p.fee (card B) (card H) 1) P (stack T)

structure Multi (p : Scale) (B H S : Type)
    [Fintype B] [Fintype H] [Fintype S] [DecidableEq S] (g : p.Arena) :
    Prop where
  good {X Y M Y' M' : Type} {Z A C : S → Type}
      [Fintype X] [DecidableEq X] [∀ i, Fintype (Z i)]
      [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
      [∀ i, Fintype (A i)] [∀ i, Fintype (C i)]
      {T : X → ∀ i, Matrix (C i × M') (A i × M) ℂ}
      {e : p.Chart B H Y M Y' M'}
      {pick : X → ∀ i, Z i → (B → ℂ) → Prop}
      (fits : p.Fits (card B) (card H) Y M Y' M')
      (sectors : (card X : ℝ) * (∏ i, (card (Z i) : ℝ)) ≤ p.cap (card B) (card S))
      (ready : ∀ x i, p.Ready e (pick x i) (T x i))
      (rich : p.Rich (picks pick)) :
      ¬ g.lost 0 (p.fee (card B) (card H) (card S)) (mount T)
  terminal {X Y M Y' M' : Type} {Z A C : S → Type}
      [Fintype X] [DecidableEq X] [∀ i, Fintype (Z i)]
      [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
      [∀ i, Fintype (A i)] [∀ i, Fintype (C i)]
      {T : X → ∀ i, Matrix (C i × M') (A i × M) ℂ}
      {v P : ℝ}
      {K : S → Kernel B (Y' × M') (Y × M)}
      {w : X → ∀ i, Z i → B → ℂ}
      (hv : 0 ≤ v) (hP : 0 ≤ P)
      (fits : p.Fits (card B) (card H) Y M Y' M')
      (sectors : (card X : ℝ) * (∏ i, (card (Z i) : ℝ)) ≤ p.cap (card B) (card S))
      (input : ∀ i, p.Input (card B) (card H) (card (Z i)) (A i) M)
      (cheap : ∀ i, p.Cheap (K i))
      (ends : ∀ x i, p.Ends (card H) (p.prec v P) (K i) (w x i) (T x i))
      (small : ∀ x i, MatSmall v (T x i))
      (thin : Samples.Thin p.a p.k (points w)) :
      Falters g 1 (4 * p.fee (card B) (card H) (card S)) P (mount T)
  bridge {F : Type} [NormedField F] [CharZero F]
      {X M M' : Type} {A C A' C' : S → Type}
      [Fintype X] [DecidableEq X]
      [Fintype M] [Fintype M']
      [∀ i, Fintype (A i)] [∀ i, Fintype (C i)]
      [∀ i, Fintype (A' i)] [∀ i, Fintype (C' i)]
      {T : X → ∀ i, Matrix (C i × M') (A i × M) F}
      {U : X → ∀ i, Matrix (C' i × M') (A' i × M) F}
      {z : S → ℝ} {v P ρ t r r' : ℝ}
      (hv : 0 ≤ v) (hP : 0 ≤ P) (hρ : 0 ≤ ρ) (hz : ∀ i, 0 ≤ z i)
      (sectors : (card X : ℝ) * (∏ i, z i) ≤ p.cap (card B) (card S))
      (input : ∀ i, p.Input (card B) (card H) (z i) (A i) M)
      (small : ∀ x i, MatSmall v (T x i))
      (localStep : ∀ x i, CloseFrom (ρ * p.rank (card B) (card H) (z i))
        (-p.prec v P) (T x i) (U x i))
      (cost : r + ρ * p.fee (card B) (card H) (card S) ≤ r')
      (loss : g.lost t r' (mount U)) :
      Falters g t r P (mount T)

/-- Slot compiler. -/
class PackingPrinciple : Prop where
  single (p : Scale) (B H : Type) [Fintype B] [Fintype H] :
    p.Valid (card B) (card H) 1 → ∃ g, Single p B H g
  multi (p : Scale) (B H S : Type)
      [Fintype B] [Fintype H] [Fintype S] [DecidableEq S] :
    p.Valid (card B) (card H) (card S) → ∃ g, Multi p B H S g

end Slots

end OAI.NumberTheory.Transcendence.Compiler

end
end
end

-- OAI.NumberTheory.Transcendence.Compiler.Slots.Packing
section

/-!
# Packing slots: stacks and coordinates

Warp estimates and stack closure for the three slot predicates:
* `CloseFrom` for bridges (also useful independent of slots)
* `Ready` for reading at the good node
* `Ends` for the terminal nodes

Stacks preserve `Ready` and `Ends` without cost (given a common kernel
at the end). This includes stacking idle copies.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Compiler MatrixApprox
open Fintype (card)
open MumfordTate.L (layout)

/-! ## Warp estimates -/

section

variable {F X A C A' C' M M' : Type}

theorem Compiler.submatrix_warp [Semiring F] [Fintype A] [Fintype C]
    {A'' C'' : Type} (f : C'' → C') (g : A'' → A')
    (L : Matrix C' C F) (R : Matrix A A' F) (T : Matrix (C × M') (A × M) F) :
    (warp L R T).submatrix (Prod.map f id) (Prod.map g id) =
      warp (L.submatrix f id) (R.submatrix id g) T := rfl

theorem Compiler.warp_sub [Ring F] [Fintype A] [Fintype C]
    (L : Matrix C' C F) (R : Matrix A A' F) (T U : Matrix (C × M') (A × M) F) :
    warp L R (T - U) = warp L R T - warp L R U := by
  ext
  simp only [warp_apply, Matrix.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

namespace MatrixApprox

variable {h r a b : ℝ}
  {T U : Matrix (C × M') (A × M) F} {L : Matrix C' C F} {R : Matrix A A' F}

section
variable [Fintype A] [Fintype C]

theorem MatSmall.warp [NormedField F]
    (g : MatSmall h T) (l : MatSmall a L) (m : MatSmall b R) :
    MatSmall (h + a + b + Real.log (card C) + Real.log (card A)) (warp L R T) := by
  rintro ⟨i,y⟩ ⟨j,x⟩
  change ‖cut y x (Compiler.warp L R T) i j‖ ≤ _
  rw [cut_warp]
  have : MatSmall h (cut y x T) := g.submatrix _ _
  exact ((l.mul this).mul m).mono (by linarith) i j

variable [Fintype A'] [Fintype M] [Fintype M']

theorem LowRank.warp [Field F] (g : LowRank r T) (L : Matrix C' C F) (R : Matrix A A' F) :
    LowRank r (warp L R T) := by
  classical
  rw [warp_eq_kron]
  exact (g.mul_left _).mul_right _

theorem Near.warp [NormedField F]
    (g : Near r h T U) (l : MatSmall a L) (m : MatSmall b R) :
    Near r (h + a + b + Real.log (card C) + Real.log (card A)) (warp L R T) (warp L R U) := by
  obtain ⟨X, low, small⟩ := g
  exact ⟨_, low.warp L R, by simpa only [warp_sub] using small.warp l m⟩

end

/-! ## Stack estimates -/

variable [DecidableEq X] {d : X → ℝ} {P Q : X → Matrix (C × M') (A × M) F}

theorem MatSmall.stack [NormedField F] (g : ∀ x, MatSmall h (P x)) :
    MatSmall h (stack P) :=
  (MatSmall.blockDiagonal g).submatrix _ _

variable [Fintype X] [Fintype A] [Fintype C] [Fintype M] [Fintype M']

theorem LowRank.stack [Field F] (g : ∀ x, LowRank (d x) (P x)) :
    LowRank (∑ x, d x) (stack P) :=
  (LowRank.blockDiagonal g).submatrix _ _

theorem Near.stack [NormedField F] (g : ∀ x, Near (d x) h (P x) (Q x)) :
    Near (∑ x, d x) h (stack P) (stack Q) :=
  (Near.blockDiagonal g).submatrix _ _

end MatrixApprox
end

/-! ## Approximation under warps -/

namespace Compiler.Slots

namespace CloseFrom

variable {F : Type} [NormedField F] {A C M M' A' C' A'' C'' : Type}
  [Fintype A] [Fintype M] [Fintype A'] [Fintype C']
  {T : Matrix (C × M') (A × M) F}
  {U : Matrix (C' × M') (A' × M) F}
  {V : Matrix (C'' × M') (A'' × M) F}
  {r h s k : ℝ}

theorem mono (g : CloseFrom r h T U) (hr : r ≤ s) (hk : h ≤ k) : CloseFrom s k T U := by
  obtain ⟨_,_,ne⟩ := g
  exact ⟨_,_,ne.mono hr hk⟩

theorem of_near [Fintype C] {Y : Matrix (C × M') (A × M) F}
    (g : Near r h T Y) : CloseFrom r h T Y := by
  classical
  exact ⟨1,1, by rw [warp_one]; exact g⟩

theorem of_warp {L : Matrix C C' F} {R : Matrix A' A F}
    (e : T = warp L R U) (hr : 0 ≤ r) :
    CloseFrom r h T U :=
  ⟨L, R, by rw [e]; exact (Near.refl h _).mono hr le_rfl⟩

theorem of_near_left {Y : Matrix (C × M') (A × M) F}
    (g : CloseFrom r h T U) (n : Near s k Y T) :
    CloseFrom (s+r) (max k h + 1) Y U := by
  obtain ⟨_,_,ne⟩ := g
  exact ⟨_,_,n.trans ne⟩

variable [Fintype A'']

theorem trans_exact [Fintype C''] (g : CloseFrom r h T U)
    {L : Matrix C' C'' F} {R : Matrix A'' A' F} (e : U = warp L R V) :
    CloseFrom r h T V := by
  obtain ⟨_,_,ne⟩ := g
  rw [e, warp_warp] at ne
  exact ⟨_,_,ne⟩

theorem trans_submatrix [Fintype C''] (g : CloseFrom r h T U)
    {f : C' → C''} {j : A' → A''}
    (e : U = V.submatrix (Prod.map f id) (Prod.map j id)) :
    CloseFrom r h T V := by
  classical
  exact g.trans_exact (e.trans (warp_pick V f j).symm)

theorem submatrix (g : CloseFrom r h T U) (f : C'' → C) (j : A'' → A) :
    CloseFrom r h (T.submatrix (Prod.map f id) (Prod.map j id)) U := by
  obtain ⟨L,R,ne⟩ := g
  exact ⟨L.submatrix f id, R.submatrix id j, ne.submatrix _ _⟩

variable [Fintype C] [Fintype M']

theorem warp (g : CloseFrom r h T U)
    {L : Matrix C'' C F} {R : Matrix A A'' F}
    {a b : ℝ} (l : MatSmall a L) (m : MatSmall b R) :
    CloseFrom r (h + a + b + Real.log (card C) + Real.log (card A)) (warp L R T) U := by
  obtain ⟨_,_,ne⟩ := g
  have := ne.warp l m
  rw [warp_warp] at this
  exact ⟨_,_,this⟩

theorem falters [CharZero F] {t d P c b : ℝ} {G : Tensor.Sensor.Game b c}
    (g : CloseFrom d (-P) T U) (cost : r + d ≤ s) (loss : G.lost t s U) :
    Falters G t r P T := by
  obtain ⟨L,R,ne⟩ := g
  exact (loss.warp L R).near ne cost

variable {X : Type} [Fintype X] [DecidableEq X]
  {P : X → Matrix (C × M') (A × M) F}
  {Q : X → Matrix (C' × M') (A' × M) F}

theorem stack_sum {d : X → ℝ} (g : ∀ x, CloseFrom (d x) h (P x) (Q x)) :
    CloseFrom (∑ x, d x) h (stack P) (stack Q) := by
  choose L R ne using g
  exact ⟨_,_, stack_warp L R Q ▸ Near.stack ne⟩

theorem stack (g : ∀ x, CloseFrom r h (P x) (Q x)) :
    CloseFrom (card X * r) h (stack P) (stack Q) := by
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using stack_sum g

end CloseFrom
end Compiler.Slots

namespace Compiler

/-! ## Stack actions

`stack` applied to a kernel-indexed gate has exactly the desired
sector layout.
-/

section
variable {X Z : Type} [DecidableEq X] {B H V U Y M Y' M' : Type}

theorem Plays.stack {R : Type} [Semiring R] [Fintype V]
    {A : X → Matrix (Z × V) (Z × U) R} {x : X}
    {i j : Z} {v : V → R} {u : U → R}
    (h : Plays (A x) i v j u) :
    Plays (stack A) (x,i) v (x,j) u := by
  apply h.lift (Prod.mk x) (by intro _ _ e; exact congrArg Prod.snd e)
  · simp [stack_apply]
  · rintro ⟨y,k⟩ hy v u
    have : x ≠ y := by rintro rfl; exact hy ⟨k,rfl⟩
    simp [stack_apply, this]

theorem Reads.stack [Fintype Y'] [Fintype M']
    {A : X → Matrix (Z × Y' × M') (Z × Y × M) ℂ} {x : X}
    {y' : Y' → H →₀ ℕ} {m' : M' → B ⊕ H →₀ ℕ}
    {y : Y → H →₀ ℕ} {m : M → B ⊕ H →₀ ℕ}
    {i : Z} {w : B → ℂ}
    (h : Reads (A x) y' m' y m i w) :
    Reads (stack A) y' m' y m (x,i) w :=
  fun v b t => (h v b t).stack

theorem Expands.stack {A : X → Matrix (Z × V) (Z × U) ℂ}
    {w : X → Z → B → ℂ} {K : Kernel B V U}
    (h : ∀ x, Expands (w x) K (A x)) :
    Expands (fun z => w z.1 z.2) K (stack A) := by
  choose a r e using h
  refine ⟨fun t => stackWire (fun x => a x t), ?_, ?_⟩
  · rintro t ⟨x,i⟩ ⟨y,j⟩
    by_cases hy : x = y
    · subst y
      simpa only [stackWire_apply, ite_true] using r x t i j
    · simp [stackWire_apply, hy]
  · rintro ⟨x,i⟩ ⟨y,j⟩ v u
    by_cases hy : x = y <;> simp [stack_apply, stackWire_apply, hy, e]

variable {R : Type} [Zero R]

theorem layout_stack (A : X → Matrix (Z × Y' × M') (Z × Y × M) R) :
    layout (stack A) = (stack (fun x => layout (A x))).submatrix
      (Prod.map (Equiv.prodAssoc ..) id) (Prod.map (Equiv.prodAssoc ..) id) := by
  ext
  simp only [MumfordTate.L.layout, Matrix.submatrix_apply, stack_apply]
  rfl

theorem stack_layout (A : X → Matrix (Z × Y' × M') (Z × Y × M) R) :
    stack (fun x => layout (A x)) = (layout (stack A)).submatrix
      (Prod.map (Equiv.prodAssoc ..).symm id) (Prod.map (Equiv.prodAssoc ..).symm id) := by
  rw [layout_stack]
  rfl

end

/-! ## Slot stacks -/

namespace Slots.Scale

variable {p : Scale}

theorem rank_mul (p : Scale) (b h : ℕ) (x z : ℝ) :
    p.rank b h (x*z) = x * p.rank b h z := by
  simp only [rank, mass, div_eq_mul_inv, mul_assoc]

theorem rank_prod (p : Scale) (b h : ℕ) (X Z : Type) [Fintype X] [Fintype Z] :
    p.rank b h (card (X × Z)) = card X * p.rank b h (card Z) := by
  rw [Fintype.card_prod, Nat.cast_mul, rank_mul]

variable {X B H Z Y M Y' M' A C A' C' : Type}
  [Fintype X] [DecidableEq X] [Fintype B] [Fintype H] [Fintype Z]
  [Fintype Y] [Fintype M] [Fintype Y'] [Fintype A] [Fintype A']
  {T : Matrix (C × M') (A × M) ℂ}
  {T' : Matrix (C' × M') (A' × M) ℂ}
  {F : X → Matrix (C × M') (A × M) ℂ}

section
variable [Fintype M'] [Fintype C] [Fintype C']
  {e : p.Chart B H Y M Y' M'}
  {pick : Z → (B → ℂ) → Prop}

theorem ready_iff :
    p.Ready e pick T ↔
    ∃ U : Matrix (Z × Y' × M') (Z × Y × M) ℂ,
      CloseFrom (p.rank (card B) (card H) (card Z)) (-p.target) (layout U) T ∧
      MatSmall (p.a * p.m) (layout U) ∧
      ∀ i w, pick i w → Reads U e.y' e.x' e.y e.x i w := by
  constructor
  · rintro ⟨_,_,_,n,s,r⟩
    exact ⟨_, ⟨_,_,n.symm⟩, s, r⟩
  · rintro ⟨_,⟨_,_,n⟩,s,r⟩
    exact ⟨_,_,_,n.symm,s,r⟩

theorem Ready.mono {pick' : Z → (B → ℂ) → Prop}
    (g : p.Ready e pick T) (sub : ∀ i w, pick' i w → pick i w) :
    p.Ready e pick' T := by
  obtain ⟨_,_,_,n,s,r⟩ := g
  exact ⟨_,_,_,n,s,fun i w h => r i w (sub i w h)⟩

theorem Ready.of_warp (g : p.Ready e pick T)
    {L : Matrix C C' ℂ} {R : Matrix A' A ℂ} (eq : T = warp L R T') :
    p.Ready e pick T' := by
  obtain ⟨_,n,s,r⟩ := ready_iff.mp g
  exact ready_iff.mpr ⟨_, n.trans_exact eq, s, r⟩

theorem Ready.stack {pick : X → Z → (B → ℂ) → Prop}
    (g : ∀ x, p.Ready e (pick x) (F x)) :
    p.Ready e (fun z : X × Z => pick z.1 z.2) (stack F) := by
  choose U ne s r using fun x => ready_iff.mp (g x)
  refine ready_iff.mpr ⟨Compiler.stack U, ?_, ?_, fun i w h =>
    Reads.stack (r i.1 i.2 w h)⟩
  · rw [rank_prod, layout_stack]
    exact (CloseFrom.stack ne).submatrix _ _
  · rw [layout_stack]
    exact (MatSmall.stack s).submatrix _ _

end

variable {h : ℕ} {P Q : ℝ} {K : Kernel B (Y' × M') (Y × M)}
  {w : Z → B → ℂ}

theorem ends_iff :
    p.Ends h P K w T ↔
    ∃ U, Expands w K U ∧
      CloseFrom (p.rank (card B) h (card Z)) (-P) T (layout U) := by
  constructor
  · rintro ⟨_,_,_,a,n⟩
    exact ⟨_, a, _, _, n⟩
  · rintro ⟨_,a,_,_,n⟩
    exact ⟨_,_,_,a,n⟩

theorem Ends.mono (g : p.Ends h P K w T) (le : Q ≤ P) : p.Ends h Q K w T := by
  obtain ⟨_,_,_,a,n⟩ := g
  exact ⟨_,_,_,a,n.mono le_rfl (neg_le_neg le)⟩

theorem Ends.submatrix (g : p.Ends h P K w T) (f : C' → C) (j : A' → A) :
    p.Ends h P K w (T.submatrix (Prod.map f id) (Prod.map j id)) := by
  obtain ⟨_,a,n⟩ := ends_iff.mp g
  exact ends_iff.mpr ⟨_, a, n.submatrix f j⟩

variable [Fintype M'] [Fintype C]

theorem Ends.warp (g : p.Ends h P K w T)
    {L : Matrix C' C ℂ} {R : Matrix A A' ℂ}
    {a b : ℝ} (l : MatSmall a L) (m : MatSmall b R)
    (le : Q + a + b + Real.log (card C) + Real.log (card A) ≤ P) :
    p.Ends h Q K w (warp L R T) := by
  obtain ⟨_,e,n⟩ := ends_iff.mp g
  exact ends_iff.mpr ⟨_, e, (n.warp l m).mono le_rfl (by linarith only [le])⟩

theorem Ends.stack {w : X → Z → B → ℂ} (g : ∀ x, p.Ends h P K (w x) (F x)) :
    p.Ends h P K (fun z : X × Z => w z.1 z.2) (stack F) := by
  choose U a ne using fun x => ends_iff.mp (g x)
  refine ends_iff.mpr ⟨Compiler.stack U, Expands.stack a, ?_⟩
  rw [rank_prod]
  exact (CloseFrom.stack ne).trans_submatrix (stack_layout U)

end Slots.Scale
end Compiler

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Compiler.Core.Idle
section

/-!
# Permanent idle copies

Lift a Sensor game on *inflated* gates to a game on ordinary gates,
identifying a gate with that gate carrying an extra idle wire (i.e.,
stacked copies). Rank tolerance scales accordingly. This allows a
permanent catalyst of idle copies throughout all good-node and
terminal-node tests, invisible in the interface. Useful because a
packing grid in a terminal node may be bootstrapped out of such copies
without changing the precision hypotheses.

We also prove that to contradict the good-node condition for the inflated
gate it suffices to reach a target defined without these copies.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

namespace Idle

open Tensor.Sensor MatrixApprox
open scoped Kronecker

variable (D : Type) [Fintype D] [DecidableEq D]
variable {p q : Ports} {K K' : Type} {L cost : ℝ}

abbrev ports (p : Ports) : Ports where
  A := D × p.A
  C := D × p.C
  W := p.W
  B := p.B

def inflate [Zero K] (M : Gate p K) : Gate (ports D p) K :=
  stack (fun _ : D => M)

theorem add [AddMonoid K] (M N : Gate p K) :
    inflate D (M + N) = inflate D M + inflate D N := by
  ext cb aw
  simp only [inflate, ports, stack_apply, Matrix.add_apply]
  split
  · rfl
  · rw [add_zero]

theorem sub [AddGroup K] (M N : Gate p K) :
    inflate D (M - N) = inflate D M - inflate D N :=
  eq_sub_of_add_eq (by rw [← add, sub_add_cancel])

theorem map [Semiring K] [Semiring K'] (M : Gate p K) (f : K →+* K') :
    inflate D (p := p) (M.map f) = (inflate D M).map f :=
  (map_stack f (map_zero f) (fun _ : D => M)).symm

theorem lowRank [Field K] {M : Gate p K} {r : ℝ} (h : LowRank r M) :
    LowRank (Fintype.card D * r) (inflate D M) := by
  simpa [inflate] using LowRank.stack (fun _ : D => h)

theorem small [NormedField K] {M : Gate p K} {r : ℝ} (h : MatSmall r M) :
    MatSmall r (inflate D M) :=
  MatSmall.stack (fun _ : D => h)

def restr [Zero K] (g : Restr p q K) : Restr (ports D p) (ports D q) K where
  a := stackWire (fun _ => g.a)
  c := stackWire (fun _ => g.c)
  b := g.b
  w := g.w

omit [Fintype D] in
theorem stack_kron {C C' B B' : Type} [Semiring K]
    (a : D → Matrix C' C K) (b : Matrix B' B K) :
    stack (fun i => a i ⊗ₖ b) = (stackWire a) ⊗ₖ b := by
  ext cb aw
  simp [stack_apply, stackWire_apply, ite_mul]

theorem act [Semiring K] (g : Restr p q K) (M : Gate p K) :
    inflate D (g.act M) = (restr D g).act (inflate D M) := by
  simp only [inflate, Restr.act, restr, ports, Matrix.kronecker]
  rw [stack_mul _ _, stack_mul _ _, stack_kron D (fun _ => g.c),
    stack_kron D (fun _ => g.a)]

open MvPolynomial in
theorem mem_zcl [Field K] {S : Set (Gate (ports D p) K)} {M : Gate p K}
    (h : M.asFn ∈ zcl (Gate.asFn '' {A | inflate D A ∈ S})) :
    (inflate D M).asFn ∈ zcl (Gate.asFn '' S) := by
  let indet : Gate p (MvPolynomial p.Index K) := Matrix.of fun i j => X (i,j)
  have he (A : Gate p K) :
      (fun i => eval A.asFn ((inflate D indet).asFn i)) = (inflate D A).asFn := by
    have eq : indet.map (eval A.asFn) = A := Matrix.ext fun _ _ => eval_X _
    change Gate.asFn ((inflate D indet).map (eval A.asFn)) = _
    rw [← map, eq]
  rw [← he]
  apply mapsTo_zcl_of_polynomial _ _ h
  rintro _ ⟨A,hA,rfl⟩
  exact ⟨_, hA, (he A).symm⟩

def game (G : Game L cost) : Game L cost where
  defeated t r M := G.defeated t (Fintype.card D * r) (inflate D M)
  mono ht hr := G.mono ht (mul_le_mul_of_nonneg_left hr (by positivity))
  restrict g h := by
    rw [act]
    exact G.restrict _ h
  rank_add_move h hl := by
    rw [add]
    refine G.rank_add_move ?_ (lowRank D hl)
    rwa [← mul_add]
  map_iff φ := by
    intros
    rw [map]
    exact G.map_iff _
  of_mem_zcl h := G.of_mem_zcl (mem_zcl D h)
  step H P ht₀ ht ht₁ hH hP hH₀ hP₀ hcost hheight hstep :=
    G.step H P ht₀ ht ht₁ hH hP hH₀ hP₀ hcost
      (fun v => by rw [← map]; exact small D (hheight v))
      (by
        intro v hv
        obtain ⟨N,hN,hm⟩ := hstep v hv
        exact ⟨_, hN, by rw [← map, ← sub]; exact small D hm⟩)

theorem defeated (G : Game L cost) {t r : ℝ} [Field K] [CharZero K] (M : Gate p K) :
    (game D G).defeated t r M ↔ G.defeated t (Fintype.card D * r) (inflate D M) := Iff.rfl

abbrev target (s : Target) : Target := { s with I := D × s.I, finI := inferInstance }

def split (s : Target) : (target D s).ports.A ≃ D × s.ports.A :=
  Equiv.prodAssoc D s.I _

theorem split_ideal (s : Target) [Zero K] [One K] :
    (target D s).ideal K = (inflate D (s.ideal K)).submatrix
      (Prod.map (split D s) id) (Prod.map (split D s) id) := by
  ext ⟨⟨⟨d',i'⟩,w',y'⟩,z,h'⟩ ⟨⟨⟨d,i⟩,w,h⟩,x,y⟩
  simp only [Target.ideal, target, ports, Target.ports, Matrix.of_apply, inflate,
    Matrix.submatrix_apply, stack_apply, Prod.map, split, Equiv.prodAssoc_apply, id_eq]
  split_ifs with h₁ h₂ h₃ h₂ h₃ <;> try rfl
  · cases h₁; exact (h₃ rfl).elim
  · cases h₁; exact (h₂ rfl).elim
  · cases h₃; cases h₂; exact (h₁ rfl).elim

theorem good {s : Target} (G : Defender (target D s)) {M : Gate s.ports ℂ}
    (h : (game D G.toGame).defeated 0 0 M)
    (he : MatSmall (-(s.R ^ 100 * s.L)) (M - s.ideal ℂ)) : False := by
  let f := Prod.map (split D s) (@id s.ports.B)
  let g := Prod.map (split D s) (@id s.ports.W)
  apply G.good (M := (inflate D M).submatrix f g)
  · rw [defeated, mul_zero] at h
    exact Game.lost.submatrix h (split D s) id (split D s) id
  · have e := small D he
    rw [sub] at e
    rw [split_ideal]
    exact fun i j => e (f i) (g j)

end Idle

end OAI.NumberTheory.Transcendence.Compiler

end
end
end

-- OAI.NumberTheory.Transcendence.Compiler.Core.Numeric
section

/-!
# Parameters and bit costs for the Sensor target
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

namespace Setup

open Classical
open Tensor.Sensor Real
open Fintype (card)

variable (s : Setup)

abbrev XGrid := s.B → Fin s.k
abbrev YGrid := s.H → Fin s.k
abbrev ZGrid := s.B → Fin (2*s.k)
abbrev Extra := Fin (s.k ^ s.b)

def plus (x y : s.XGrid) : s.ZGrid :=
  fun i => ⟨(x i).val + (y i).val, by have := (x i).isLt; have := (y i).isLt; omega⟩

def bits := logb 2 s.k

abbrev raw : Target where
  I := s.I
  X := s.XGrid
  Y := s.YGrid
  Z := s.ZGrid
  add := s.plus
  γ := s.Λ ^ 8 / s.bits
  ν := (s.b - s.Λ⁻¹ / 2) * s.bits
  τ := (s.h + s.Λ⁻¹ / 8) * s.bits
  C := s.Λ ^ 4
  R := s.R
  L := s.L

abbrev sensor : Target := Idle.target s.Extra s.raw

def inducedGame (G : Defender s.sensor) : Game s.L s.cost := Idle.game s.Extra G.toGame

theorem cardI : (card s.sensor.I : ℝ) = (s.k : ℝ)^s.b * card s.I := by
  simp [sensor, Idle.target, raw, Extra]

theorem cardX : (card s.sensor.X : ℝ) = (s.k : ℝ)^s.b := by
  simp [sensor, Idle.target, raw, XGrid, b]

theorem cardY : (card s.sensor.Y : ℝ) = (s.k : ℝ)^s.h := by
  simp [sensor, Idle.target, raw, YGrid, h]

theorem cardZ : (card s.sensor.Z : ℝ) = (2*(s.k : ℝ))^s.b := by
  simp [sensor, Idle.target, raw, ZGrid, b]

theorem bitX : s.sensor.bitX = s.b * s.bits := by
  rw [Target.bitX, s.cardX, logb_pow]
  rfl

theorem bitY : s.sensor.bitY = s.h * s.bits := by
  rw [Target.bitY, s.cardY, logb_pow]
  rfl

private theorem log2_low : 1/2 ≤ log 2 := by
  have := log_le_sub_one_of_pos (x := (2:ℝ)⁻¹) (by norm_num)
  rw [log_inv] at this
  linarith

private theorem log2_pos : 0 < log 2 := log_pos (by norm_num)

private theorem log2_high : log 2 ≤ 1 := by
  linarith [log_le_sub_one_of_pos (x := (2:ℝ)) (by norm_num)]

private theorem logb_high {x : ℝ} (hx : 0 ≤ log x) : logb 2 x ≤ 2 * log x := by
  rw [logb, div_le_iff₀ log2_pos]
  nlinarith [log2_low]

private theorem rate (w : ℝ) : (2 : ℝ) ^ (w * s.bits) = exp (w * log s.k) := by
  rw [rpow_def_of_pos (by norm_num), bits, logb]
  congr 1
  field_simp [log2_pos.ne']

namespace Valid

variable {s} (v : s.Valid)
include v

theorem slack100 : 100 ≤ s.Λ := by
  have hb : (0 : ℝ) ≤ s.b := by positivity
  have hh : (0 : ℝ) ≤ s.h := by positivity
  linarith [v.slack]

theorem slack1 : 1 ≤ s.Λ := (by norm_num : (1 : ℝ) ≤ 100).trans v.slack100

theorem slack0 : 0 < s.Λ := zero_lt_one.trans_le v.slack1

theorem slack_sum : (s.b : ℝ) + s.h ≤ s.Λ := by linarith [v.slack]

theorem slack_b : (s.b : ℝ) ≤ s.Λ :=
  (le_add_of_nonneg_right (by positivity)).trans v.slack_sum

theorem slack_h : (s.h : ℝ) ≤ s.Λ :=
  (le_add_of_nonneg_left (by positivity)).trans v.slack_sum

theorem rise {n : ℕ} (hn : 1 ≤ n) : s.Λ ≤ s.Λ^n := by
  simpa using pow_le_pow_right₀ v.slack1 hn

theorem square_big : 10000 ≤ s.Λ^2 := by nlinarith [v.slack100]

theorem log_low {n : ℕ} (hn : n ≤ 100) : s.Λ^n ≤ log s.k :=
  (pow_le_pow_right₀ v.slack1 hn).trans v.size

theorem log_slack : s.Λ ≤ log s.k := (v.rise (by decide)).trans v.size

theorem log_pos : 0 < log s.k := v.slack0.trans_le v.log_slack

theorem k_one : (1 : ℝ) ≤ s.k :=
  (lt_of_not_ge fun e => v.log_pos.not_ge (log_nonpos (by positivity) e)).le

theorem k_pos : (0 : ℝ) < s.k := zero_lt_one.trans_le v.k_one

theorem k_nat : 0 < s.k := by exact_mod_cast v.k_pos

theorem k_log : log s.k ≤ (s.k : ℝ) :=
  (log_le_sub_one_of_pos v.k_pos).trans (sub_le_self _ zero_le_one)

theorem k_slack : s.Λ ≤ s.k := v.log_slack.trans v.k_log

theorem idle_one : (1 : ℝ) ≤ card s.I := by
  let := v.idle
  exact_mod_cast (Fintype.card_pos (α := s.I))

theorem idle_pos : (0 : ℝ) < card s.I := zero_lt_one.trans_le v.idle_one

theorem L_pow {n : ℕ} (hn : n ≤ s.b + 1) : (s.k : ℝ)^n ≤ s.L := by
  apply (pow_le_pow_right₀ v.k_one hn).trans
  apply le_trans _ v.length
  have kp := pow_nonneg v.k_pos.le (s.b+1)
  linarith [log_nonneg v.idle_one]

theorem L_sq : (s.k : ℝ)^2 ≤ s.L :=
  v.L_pow (by have := v.pos; omega)

theorem L_k : (s.k : ℝ) ≤ s.L := by
  simpa using (v.L_pow (n := 1) (by omega))

theorem L_pos : 0 < s.L := v.k_pos.trans_le v.L_k

theorem log_bits : log s.k ≤ s.bits := by
  rw [bits, logb, le_div_iff₀ log2_pos]
  exact mul_le_of_le_one_right v.log_pos.le log2_high

theorem bits_pos : 0 < s.bits := v.log_pos.trans_le v.log_bits

theorem bitI : s.sensor.bitI = s.b * s.bits + logb 2 (card s.I) := by
  rw [Target.bitI, s.cardI, logb_mul (pow_ne_zero _ v.k_pos.ne') v.idle_pos.ne', logb_pow]
  rfl

theorem bitZ : s.sensor.bitZ = s.b + s.sensor.bitX := by
  have log2 : logb 2 2 = 1 := div_self log2_pos.ne'
  rw [Target.bitZ, s.cardZ, logb_pow, logb_mul (by norm_num) v.k_pos.ne',
    log2, mul_add, mul_one, s.bitX]
  rfl

theorem gamma_pos : 0 < s.sensor.γ :=
  div_pos (pow_pos v.slack0 _) v.bits_pos

theorem state : s.sensor.N ≤ s.sensor.L := by
  rw [Target.N, Target.M, v.bitI, s.bitX, s.bitY, ← add_mul]
  have hid := log_nonneg v.idle_one
  have I := logb_high hid
  have bits := v.bits_pos
  have sq := pow_le_pow_right₀ v.k_one (show 2 ≤ s.b + 1 by have := v.pos; omega)
  have B : s.Λ * s.bits ≤ 2 * (s.k : ℝ)^2 := calc
    _ ≤ (s.k : ℝ) * (2 * (s.k : ℝ)) :=
      mul_le_mul v.k_slack
        ((logb_high v.log_pos.le).trans (by gcongr; exact v.k_log))
        bits.le v.k_pos.le
    _ = _ := by ring
  change _ ≤ s.L
  linarith [mul_le_mul_of_nonneg_right v.slack_sum bits.le,
    mul_le_mul_of_nonneg_right v.slack_b bits.le, v.length, sq_nonneg (s.k : ℝ)]

theorem gap : 1000 * s.sensor.C ≤
    s.sensor.γ * (s.sensor.bitX + 2 * s.sensor.bitY - s.sensor.ν - 2 * s.sensor.τ) := by
  rw [s.bitX, s.bitY]
  have f := v.slack0
  have b := v.bits_pos
  simp only
  have cube : 4000 ≤ s.Λ^3 := calc
    _ ≤ s.Λ^2 := le_trans (by norm_num) v.square_big
    _ ≤ _ := pow_le_pow_right₀ v.slack1 (by decide)
  calc
    _ ≤ s.Λ^3 / 4 * s.Λ^4 := by gcongr; linarith
    _ = _ := by field_simp; ring

theorem excess : s.sensor.γ * s.sensor.M ≤ s.sensor.R := by
  have b := v.bits_pos
  rw [Target.M, s.bitX, s.bitY, ← add_mul]
  simp only [R]
  calc
    _ = s.Λ^8 * ((s.b : ℝ) + s.h) := by field_simp
    _ ≤ s.Λ^8 * s.Λ^2 :=
      mul_le_mul_of_nonneg_left (v.slack_sum.trans (v.rise (by decide)))
        (pow_nonneg v.slack0.le _)
    _ = _ := by ring

theorem valid_sensor : s.sensor.Valid where
  idle := by
    have : (0 : ℝ) < card s.sensor.I := by
      rw [s.cardI]
      exact mul_pos (pow_pos v.k_pos _) v.idle_pos
    exact Fintype.card_pos_iff.mp (by exact_mod_cast this)
  read := ⟨fun _ => ⟨0,v.k_nat⟩⟩
  swap := ⟨fun _ => ⟨0,v.k_nat⟩⟩
  inj_left w x y e := by
    funext i
    have h := congrArg (fun z : s.ZGrid => (z i).val) e
    exact Fin.ext (Nat.add_right_cancel (m := (w i).val) h)
  inj_right x w y e := by
    funext i
    have h := congrArg (fun z : s.ZGrid => (z i).val) e
    exact Fin.ext (Nat.add_left_cancel (n := (x i).val) h)
  expansion := by
    rw [v.bitZ, add_comm]
    exact add_le_add le_rfl (v.slack_b.trans (v.rise (n := 4) (by decide)))
  slope_pos := v.gamma_pos
  slope := by
    rw [show s.sensor.γ = _ / s.bits from rfl, div_le_iff₀ v.bits_pos]
    have low := (v.log_low (n := 9) (by decide)).trans v.log_bits
    have nn := pow_nonneg v.slack0.le 8
    linarith [mul_le_mul_of_nonneg_right v.slack100 nn]
  cells := by
    have hb : (1 : ℝ) ≤ s.b := by exact_mod_cast v.pos
    change 0 ≤ (_ - _) * s.bits
    exact mul_nonneg (by linarith [inv_le_one_of_one_le₀ v.slack1]) v.bits_pos.le
  slants := by
    have := v.slack0
    have := v.bits_pos
    change 0 ≤ (_ + _) * s.bits
    positivity
  slack := by
    change 10 ≤ s.Λ^4
    linarith [v.slack100, v.rise (n := 4) (by decide)]
  gap := v.gap
  slack_le := pow_le_pow_right₀ v.slack1 (by decide : 4 ≤ 10)
  excess := v.excess
  excess_le := (v.log_low (n := 10) (by decide)).trans (v.k_log.trans v.L_k)
  state := v.state
  catalyst := by
    rw [s.cardX]
    exact v.L_pow (by omega)

theorem M_eq : (2 : ℝ)^s.sensor.M = (s.k : ℝ)^(s.b+s.h) := by
  rw [Target.M, rpow_add (by norm_num), Target.bitX, Target.bitY, s.cardX, s.cardY,
    rpow_logb (by norm_num) (by norm_num) (pow_pos v.k_pos _),
    rpow_logb (by norm_num) (by norm_num) (pow_pos v.k_pos _), pow_add]

theorem N_eq : (2 : ℝ)^s.sensor.N =
    (s.k : ℝ)^s.b * card s.I * (s.k : ℝ)^(s.b+s.h) := by
  rw [Target.N, rpow_add (by norm_num), Target.bitI, s.cardI, v.M_eq,
    rpow_logb (by norm_num) (by norm_num) (mul_pos (pow_pos v.k_pos _) v.idle_pos)]

theorem budget_sensor :
    card s.Extra * s.budget ≤ s.sensor.rankBudget := by
  have loss : exp (-(s.Λ^12)) ≤ (2 : ℝ)^(-(1000*s.sensor.R)) := by
    rw [rpow_def_of_pos (by norm_num), exp_le_exp, mul_neg, neg_le_neg_iff]
    change log 2 * (1000 * s.Λ^10) ≤ s.Λ^12
    rw [← mul_assoc, show s.Λ^12 = s.Λ^2 * s.Λ^10 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith [log2_high, v.square_big])
      (pow_nonneg v.slack0.le _)
  rw [budget, Target.rankBudget, sub_eq_add_neg, rpow_add (by norm_num),
    rpow_add (by norm_num), v.N_eq, v.M_eq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left loss (by positivity))
  simp only [Extra, Fintype.card_fin, Nat.cast_pow, two_mul, pow_add]
  apply le_of_eq
  ring

/-! ## Terminal costs -/

private theorem pad {n : ℕ} (hn : (n : ℝ) ≤ exp s.Λ * s.k) (d : ℕ) (hd : d ≤ s.b) :
    ((s.k : ℝ) + n)^d ≤ exp (2*s.Λ^2) * (s.k : ℝ)^d := by
  have sum : (s.k : ℝ) + n ≤ exp (2*s.Λ) * s.k := by
    calc
      _ ≤ (1 + exp s.Λ) * s.k := by linarith
      _ ≤ _ := by
        rw [two_mul, exp_add]
        have h : 2 ≤ exp s.Λ := by linarith [v.slack1, add_one_le_exp s.Λ]
        exact mul_le_mul_of_nonneg_right (by nlinarith) v.k_pos.le
  refine (pow_le_pow_left₀ (by positivity) sum _).trans ?_
  rw [mul_pow, ← exp_nat_mul]
  have : (d : ℝ) ≤ s.Λ := (Nat.cast_le.mpr hd).trans v.slack_b
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (by nlinarith [v.slack0]))
    (by positivity)

private theorem reserve : 100*s.Λ^2 ≤ s.Λ⁻¹ * log s.k := by
  rw [← div_eq_inv_mul, le_div_iff₀ v.slack0]
  have low := v.log_low (n := 4) (by decide)
  linarith [mul_le_mul_of_nonneg_right v.slack100 (pow_nonneg v.slack0.le 3)]

theorem count {n d : ℕ} {g : ℝ} (hn : (n : ℝ) ≤ exp s.Λ * s.k) (hd : d ≤ s.b)
    (hg₀ : 0 ≤ g)
    (hg : g * (s.k : ℝ)^d ≤ exp (((s.b : ℝ) - s.Λ⁻¹) * log s.k)) :
    g * ((s.k : ℝ) + n)^d ≤ (2 : ℝ)^s.sensor.ν := by
  refine (mul_le_mul_of_nonneg_left (v.pad hn d hd) hg₀).trans ?_
  rw [mul_left_comm]
  refine (mul_le_mul_of_nonneg_left hg (exp_pos _).le).trans ?_
  rw [← exp_add, show s.sensor.ν = _ * s.bits from rfl, s.rate, exp_le_exp]
  linarith [v.reserve, v.square_big]

private theorem double : 2 * exp s.Λ ≤ exp (2*s.Λ) := by
  rw [two_mul s.Λ, exp_add]
  exact mul_le_mul_of_nonneg_right
    (by linarith [v.slack1, add_one_le_exp s.Λ]) (exp_pos _).le

theorem slant : 2 * exp s.Λ * (s.k : ℝ)^s.h ≤ (2 : ℝ)^s.sensor.τ := by
  refine (mul_le_mul_of_nonneg_right v.double (by positivity)).trans ?_
  conv_lhs => rhs; rw [← exp_log v.k_pos, ← exp_nat_mul]
  rw [← exp_add, show s.sensor.τ = _ * s.bits from rfl, s.rate, exp_le_exp]
  linarith [v.reserve, v.rise (n := 2) (by decide), v.slack0]

/-- Mass bound using actual slant, not its budget. -/
theorem mass {n d : ℕ} (hn : (n : ℝ) ≤ exp s.Λ * s.k) (hd : d ≤ s.b) :
    ((s.k : ℝ)+n)^d *
      ((s.k : ℝ)^(s.b-d) * (exp s.Λ * card s.I * (s.k : ℝ)^s.b)) *
      (2 * exp s.Λ * (s.k : ℝ)^s.h)
      ≤ (2 : ℝ)^(s.sensor.N + s.sensor.C) := by
  have cost : exp (2*s.Λ^2) * exp s.Λ * (2 * exp s.Λ) ≤ (2 : ℝ)^s.sensor.C := by
    refine (mul_le_mul_of_nonneg_left v.double (by positivity)).trans ?_
    rw [← exp_add, ← exp_add, rpow_def_of_pos (by norm_num), exp_le_exp]
    change _ ≤ log 2 * s.Λ^4
    have h4 := pow_nonneg v.slack0.le 4
    linarith [mul_le_mul_of_nonneg_right v.square_big (sq_nonneg s.Λ),
      v.rise (n := 2) (by decide), mul_le_mul_of_nonneg_right log2_low h4]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (v.pad hn d hd) (by positivity)) (by positivity)).trans ?_
  rw [rpow_add (by norm_num)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left cost (by positivity))
  rw [v.N_eq, pow_add]
  conv_rhs =>
    lhs; lhs; lhs
    rw [← Nat.sub_add_cancel hd, pow_add]
  apply le_of_eq
  ring

theorem vertical {n : ℕ} (hn : log n ^ 4 ≤ log s.k) :
    2 * √s.sensor.γ * logb 2 n ≤ s.sensor.C ∧ logb 2 n ≤ s.sensor.L := by
  have hn₀ : 0 ≤ log n := by
    rcases Nat.eq_zero_or_pos n with e|h
    · simp [e]
    · exact log_nonneg (by exact_mod_cast h)
  have a : 16 * log n ^ 2 ≤ log s.k := by
    have low := v.log_low (n := 2) (by decide)
    linarith [sq_nonneg (log n ^ 2 - 16), v.square_big]
  constructor
  · refine (mul_le_mul_of_nonneg_left (logb_high hn₀) (by positivity)).trans ?_
    have c : 0 ≤ s.sensor.C := pow_nonneg v.slack0.le 4
    apply (sq_le_sq₀ (by positivity) c).mp
    rw [mul_pow, mul_pow, sq_sqrt v.gamma_pos.le]
    calc
      _ = s.sensor.γ * (16 * log n ^ 2) := by ring
      _ ≤ s.sensor.γ * s.bits :=
        mul_le_mul_of_nonneg_left (a.trans v.log_bits) v.gamma_pos.le
      _ = _ := by
        change s.Λ ^ 8 / s.bits * s.bits = (s.Λ^4)^2
        rw [div_mul_cancel₀ _ v.bits_pos.ne', ← pow_mul]
  · apply (logb_high hn₀).trans
    apply le_trans _ (v.k_log.trans v.L_k)
    linarith [v.log_slack, v.slack100, sq_nonneg (log n - 1)]

end Valid

/-! ## Good costs -/

def fee (q : ℝ) : ℝ := s.Λ ^ 2 * (s.L + q)

namespace Valid
variable {s} (v : s.Valid) {q : ℝ}
include v

theorem fee_ge (hq : 0 ≤ q) : q ≤ s.fee q := by
  have add : q ≤ s.L + q := le_add_of_nonneg_left v.L_pos.le
  exact add.trans (le_mul_of_one_le_left (hq.trans add) (one_le_pow₀ v.slack1))

theorem coeff_cost (hq : 0 ≤ q) {a r : ℕ} (ha₁ : (a : ℝ) ≤ s.Λ) (hr : r ≤ 3*s.k) :
    a * (r * (2 * ((3*s.k : ℕ) : ℝ) + 1)) ≤ s.fee q := by
  have slack := v.slack0
  have r' : (r : ℝ) ≤ 3*s.k := by exact_mod_cast hr
  push_cast
  calc
    _ ≤ s.Λ * ((3*s.k) * (7*s.k)) := by
      gcongr
      linarith [v.k_one]
    _ = s.Λ * 21 * (s.k : ℝ)^2 := by ring
    _ ≤ s.Λ^2 * (s.L + q) := by
      rw [sq s.Λ]
      gcongr
      · linarith [v.slack100]
      · linarith [v.L_sq]

theorem sample_cost (hq : 0 ≤ q) :
    s.b * (s.k * (2 * ((3*s.k : ℕ) : ℝ) + 2) + ((s.k - 1 : ℕ) : ℝ) * (q / s.k))
      ≤ s.fee q := by
  have slack := v.slack0
  have qk := div_nonneg hq v.k_pos.le
  rw [Nat.cast_mul, Nat.cast_ofNat]
  calc
    _ ≤ s.Λ * (s.k * (8*s.k) + s.k * (q / s.k)) := by
      gcongr
      · exact v.slack_b
      · linarith [v.k_one]
      · omega
    _ = s.Λ * (8 * (s.k : ℝ)^2 + q) := by
      rw [mul_div_cancel₀ _ v.k_pos.ne']
      ring
    _ ≤ s.Λ * (s.Λ * (s.L + q)) := by
      rw [mul_add _ s.L]
      gcongr
      · linarith [v.slack100]
      · exact v.L_sq
      · exact le_mul_of_one_le_left hq v.slack1
    _ = _ := by rw [← mul_assoc, ← sq, fee]

theorem threshold_fee (hq : 0 ≤ q) :
    14 * s.fee q + s.R^100 * s.L ≤ s.threshold q := by
  have big := v.rise (n := 10) (by decide)
  have R₂ : s.Λ ^ 2 ≤ s.R := pow_le_pow_right₀ v.slack1 (by decide)
  have R₁ : 1 ≤ s.R := v.slack1.trans big
  have R₀ := pow_nonneg (zero_le_one.trans R₁) 100
  have le : s.Λ^2 ≤ s.R^100 := by
    apply R₂.trans
    simpa using pow_le_pow_right₀ R₁ (show 1 ≤ 100 by decide)
  have c : 14 * s.Λ^2 + s.R^100 ≤ s.R^101 := calc
    _ ≤ s.R^100 * 15 := by linarith
    _ ≤ s.R^100 * s.R := mul_le_mul_of_nonneg_left
      (le_trans (by norm_num) (v.slack100.trans big)) R₀
    _ = _ := (pow_succ _ _).symm
  calc
    _ ≤ (14 * s.Λ^2 + s.R^100) * (s.L + q) := by
      rw [add_mul, mul_assoc, fee]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hq) R₀)
    _ ≤ _ := mul_le_mul_of_nonneg_right c (add_nonneg v.L_pos.le hq)

end Valid
end Setup

end OAI.NumberTheory.Transcendence.Compiler

end
end
end

-- OAI.NumberTheory.Transcendence.Compiler.Core.Encode
section

/-!
# Polynomials for the reading operation

Use two nested cube grids, both in the unit polydisk, of width k
and 3k. The latter provides padding so that evaluating at `z - w`
always lands exactly on-grid at target queries w and z.

`pin` is the small-grid Lagrange indicator (used both on the base
point and on the exchanging state variable).
`ask` is a joint large-grid Lagrange indicator (on both memory
variables).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open MvPolynomial
open Fintype (card)
open Real (exp)

/-! ## Coefficients in spanning exponents -/

theorem norm_extend {A B V : Type} [SeminormedAddCommGroup V]
    {h : ℝ} (f : A → B) (g : A → V)
    (hg : ∀ a, ‖g a‖ ≤ exp h) (b : B) :
    ‖Function.extend f g (fun _ => 0) b‖ ≤ exp h := by
  rw [Function.extend]
  split
  · exact hg _
  · rw [norm_zero]
    exact (Real.exp_pos _).le

namespace Spans
open PolyAction

variable {σ U : Type} {d : ℕ} {a : U → σ →₀ ℕ} (h : Spans d a)

def letter (h : Spans d a) (m : Mon σ d) : U := (h m.val m.le).choose

theorem letter_val (m : Mon σ d) : a (h.letter m) = m.val := (h m.val m.le).choose_spec

theorem inj : Function.Injective h.letter := by
  intro m n e
  apply Mon.ext
  rw [← letter_val h, ← letter_val h, e]

def encode (h : Spans d a) (p : MvPolynomial σ ℂ) : U → ℂ :=
  Function.extend h.letter (fun m => coeff m.val p) (fun _ => 0)

theorem norm_encode {p : MvPolynomial σ ℂ} {t : ℝ} (hp : ∀ m, ‖coeff m p‖ ≤ exp t)
    (u : U) : ‖h.encode p u‖ ≤ exp t :=
  norm_extend _ _ (fun _ => hp _) u

theorem decode [Finite σ] [Fintype U] {p : MvPolynomial σ ℂ} (hp : p.totalDegree ≤ d)
    (x : σ → ℂ) :
    ∑ u, powMon (a u) x * h.encode p u = eval x p := by
  rw [← coeffVec_dotProduct x hp]
  symm
  unfold dotProduct
  refine Fintype.sum_of_injective h.letter h.inj _ _ ?_ ?_
  · intro u hu
    rw [encode, Function.extend_apply' _ _ _ hu, mul_zero]
  · intro m
    rw [h.letter_val, encode, h.inj.extend_apply, mul_comm]
    rfl

end Spans

theorem norm_powMon_le_one {σ : Type} (m : σ →₀ ℕ) {x : σ → ℂ} (hx : ∀ i, ‖x i‖ ≤ 1) :
    ‖powMon m x‖ ≤ 1 := by
  rw [powMon, Finsupp.prod, norm_prod]
  apply Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
  intro i _
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hx _)

/-! ## Nested grids -/

namespace Setup

open Classical Grid
variable (s : Setup) {σ : Type}

def shortFin (i : Fin s.k) : Fin (3*s.k) := ⟨i, by have := i.isLt; omega⟩

def tiny (i : Fin s.k) := unitPoint (3*s.k) (s.shortFin i)

theorem tiny_tame : Tame ((3*s.k : ℕ) : ℝ) s.tiny where
  nonneg := by positivity
  norm_le i := (unitPoint_tame _).norm_le _
  sep i j h := (unitPoint_tame _).sep _ _ (fun e => by
    have t := congrArg Fin.val e
    exact h (Fin.ext t))

def node (x : σ → Fin s.k) : σ → ℂ := fun i => s.tiny (x i)

theorem node_norm (x : σ → Fin s.k) (i : σ) : ‖s.node x i‖ ≤ 1 := unitPoint_norm _

def zShift (z : s.ZGrid) (i : s.B) : Fin (3*s.k) :=
  ⟨(z i).val + s.k, by have := (z i).isLt; omega⟩

def zNode (z : s.ZGrid) : s.B → ℂ := fun i => unitPoint _ (s.zShift z i)

theorem zNode_norm (z : s.ZGrid) (i) : ‖s.zNode z i‖ ≤ 1 := unitPoint_norm _

def joint (x : s.XGrid) (y : s.YGrid) : s.B ⊕ s.H → Fin (3*s.k) :=
  Sum.elim (fun i => ⟨(x i).val + s.k, by have := (x i).isLt; omega⟩)
    (fun i => s.shortFin (y i))

def diff (z : s.ZGrid) (w : s.XGrid) (y : s.YGrid) : s.B ⊕ s.H → Fin (3*s.k) :=
  Sum.elim (fun i => ⟨(s.zShift z i).val - (w i).val,
    (Nat.sub_le ..).trans_lt (s.zShift z i).isLt⟩)
    (fun i => s.shortFin (y i))

theorem joint_diff (z : s.ZGrid) (w x : s.XGrid) (y t : s.YGrid) :
    s.diff z w t = s.joint x y ↔ z = s.plus x w ∧ t = y := by
  constructor
  · intro h
    constructor
    · funext i
      have hi := congrArg Fin.val (congrFun h (.inl i))
      simp only [diff, joint, zShift, Sum.elim_inl] at hi
      apply Fin.ext
      change (z i).val = (x i).val + (w i).val
      have := (w i).isLt
      omega
    · funext i
      have hi := congrArg Fin.val (congrFun h (.inr i))
      exact Fin.ext hi
  · rintro ⟨rfl,rfl⟩
    funext i
    cases i with
    | inr => rfl
    | inl i =>
      apply Fin.ext
      simp only [diff, joint, Sum.elim_inl, zShift, plus]
      omega

theorem query_diff (z : s.ZGrid) (w : s.XGrid) (t : s.YGrid) :
    Sum.elim (s.zNode z - s.node w) (s.node t) =
      fun i => unitPoint _ (s.diff z w t i) := by
  funext i
  cases i with
  | inr => rfl
  | inl i =>
    have le : (w i).val ≤ (s.zShift z i).val :=
      (w i).isLt.le.trans (Nat.le_add_left ..)
    simp only [Sum.elim_inl, Pi.sub_apply, zNode, unitPoint, node, tiny, shortFin, diff,
      Nat.cast_sub le, sub_div]

variable [Fintype σ]

def pin (x : σ → Fin s.k) : MvPolynomial σ ℂ := mvL (fun _ => s.tiny) x

def ask (x : s.XGrid) (y : s.YGrid) : MvPolynomial (s.B ⊕ s.H) ℂ :=
  mvL (fun _ => unitPoint _) (s.joint x y)

theorem pin_eval (x w : σ → Fin s.k) :
    eval (s.node w) (s.pin x) = if w = x then 1 else 0 :=
  eval_mvL_grid x (fun _ => s.tiny_tame.injective) w

theorem ask_eval (z : s.ZGrid) (w x : s.XGrid) (y t : s.YGrid) :
    eval (Sum.elim (s.zNode z - s.node w) (s.node t)) (s.ask x y) =
      if z = s.plus x w ∧ t = y then 1 else 0 := by
  rw [s.query_diff]
  exact (eval_mvL_grid (s.joint x y) (fun _ => (unitPoint_tame _).injective) (s.diff z w t)).trans
    (if_congr (s.joint_diff ..) rfl rfl)

theorem pin_deg (x : σ → Fin s.k) :
    (s.pin x).totalDegree ≤ card σ * s.k := by
  refine (totalDegree_mvL _ x).trans ?_
  rw [Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.sub_le ..)

theorem ask_deg (x : s.XGrid) (y : s.YGrid) :
    (s.ask x y).totalDegree ≤ (s.b+s.h) * (3*s.k) := by
  refine (totalDegree_mvL _ (s.joint x y)).trans ?_
  rw [Fintype.card_sum, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ (Nat.sub_le ..)

theorem pin_ok (y : s.YGrid) : (s.pin y).totalDegree ≤ s.degree :=
  (s.pin_deg y).trans
    (Nat.mul_le_mul_right _ (show s.h ≤ 4 * (s.b+s.h) by omega))

theorem combined_deg :
    s.b * s.k + (s.b+s.h) * (3*s.k) ≤ s.degree := by
  calc
    _ ≤ (s.b+s.h) * s.k + (s.b+s.h) * (3*s.k) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) le_rfl
    _ = _ := by unfold degree; ring

theorem ask_ok (x : s.XGrid) (y : s.YGrid) :
    (s.ask x y).totalDegree ≤ s.degree :=
  (s.ask_deg x y).trans ((Nat.le_add_left ..).trans s.combined_deg)

theorem response (w x : s.XGrid) (y : s.YGrid) (z : s.ZGrid) (t : s.YGrid) :
    ∃ p : MvPolynomial s.B ℂ, p.totalDegree ≤ s.degree ∧
      ∀ u, eval u p = eval u (s.pin w) *
        eval (Sum.elim (s.zNode z - u) (s.node t)) (s.ask x y) := by
  let f : s.B ⊕ s.H → MvPolynomial s.B ℂ :=
    Sum.elim (fun i => C (s.zNode z i) - X i) (fun i => C (s.node t i))
  refine ⟨s.pin w * bind₁ f (s.ask x y), ?_, fun u => ?_⟩
  · have hf (i) : (f i).totalDegree ≤ 1 := by
      cases i with
      | inl => exact (totalDegree_sub _ _).trans (by simp)
      | inr => simp [f]
    have hg := totalDegree_bind₁_le hf (s.ask x y)
    rw [mul_one] at hg
    exact (totalDegree_mul _ _).trans
      ((Nat.add_le_add (s.pin_deg w) (hg.trans (s.ask_deg x y))).trans s.combined_deg)
  · have e : Sum.elim (s.zNode z - u) (s.node t) = fun i => eval u (f i) := by
      funext i
      cases i <;> simp [f]
    rw [map_mul, e]
    exact congrArg (_ * ·) (eval₂Hom_bind₁ (.id ℂ) u f _)

namespace Valid

variable {s} (v : s.Valid) {q : ℝ}
include v

theorem pin_cost (hq : 0 ≤ q) (y : s.YGrid) (m) :
    ‖coeff m (s.pin y)‖ ≤ exp (s.fee q) := by
  refine (norm_coeff_mvL (fun _ => s.tiny_tame) y m).trans ?_
  rw [Fintype.card_fin]
  exact Real.exp_le_exp.mpr (v.coeff_cost hq v.slack_h (by omega))

theorem ask_cost (hq : 0 ≤ q) (x : s.XGrid) (y : s.YGrid) (m) :
    ‖coeff m (s.ask x y)‖ ≤ exp (s.fee q) := by
  refine (norm_coeff_mvL (fun _ => unitPoint_tame _) (s.joint x y) m).trans ?_
  rw [Fintype.card_sum, Fintype.card_fin]
  exact Real.exp_le_exp.mpr (v.coeff_cost hq (by rw [Nat.cast_add]; exact v.slack_sum) le_rfl)

theorem base_cost (hq : 0 ≤ q) (w : s.XGrid)
    {u : s.B → ℂ} (hu : ∀ i, ‖u i‖ ≤ exp (q / s.k)) :
    ‖eval u (s.pin w)‖ ≤ exp (s.fee q) := by
  refine (norm_eval_mvL (fun _ => s.tiny_tame)
    (div_nonneg hq v.k_pos.le) hu w).trans ?_
  rw [Fintype.card_fin]
  exact Real.exp_le_exp.mpr (v.sample_cost hq)

end Valid
end Setup

end OAI.NumberTheory.Transcendence.Compiler

end
end
end

-- OAI.NumberTheory.Transcendence.Compiler.Core.Extract
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open Classical
open Tensor.Sensor MatrixApprox MvPolynomial
open MumfordTate.L (layout)
open Real (exp)

variable {S Y M Y' M' : Type}
variable [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
variable {A : Matrix (S × Y' × M') (S × Y × M) ℂ}

theorem Plays.contract {i j : S} {x y}
    (h : Plays A i x j y)
    {U : Type} (R : Matrix ((S × Y) × M) U ℂ) (u : U) :
    ∑ v : Y' × M', x v * (layout A * R) ((i,v.1),v.2) u =
      ∑ b, ∑ m, y (b,m) * R ((j,b),m) u := by
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [layout, Matrix.submatrix_apply, Equiv.prodAssoc_apply, Prod.mk.eta,
    ← mul_assoc, ← Finset.sum_mul, h.coeff, ite_mul, zero_mul, ← Finset.ite_sum_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

namespace Setup.Demonstration

variable {s : Setup} {q : ℝ} (d : s.Demonstration A q)

theorem recovers (i : s.I) (w : s.XGrid) :
    Samples.Recovers s.degree q (d.sample i) (s.node w) := by
  simpa [Samples.Recovers] using d.solves i 0 le_rfl (s.node w)
    (fun b => (s.node_norm w b).trans (Real.exp_zero.symm.le))

def weight (i : s.I) (w : s.XGrid) : d.J → ℂ := (d.recovers i w).choose

def sector (i : s.I) (j : d.J) := d.pick (i,j)

theorem sector_inj (i : s.I) : Function.Injective (d.sector i) :=
  fun _ _ e => (Prod.mk.inj (d.inj e)).2

-- Explicit d binder, because predicate/term returns fixed type.
def extraction (d : s.Demonstration A q) :
    Restr ⟨S × Y, M, S × Y', M'⟩ s.raw.ports ℂ where
  a := Matrix.of fun ky iwh =>
    Function.extend d.pick
      (fun ij =>
        if ij.1 = iwh.1 then
          eval (d.sample ij.1 ij.2) (s.pin iwh.2.1) *
          d.states.encode (s.pin iwh.2.2) ky.2
        else 0)
      (fun _ => 0) ky.1
  w := Matrix.of fun m xy => d.memory.encode (s.ask xy.1 xy.2) m
  c := Matrix.of fun iwt ky =>
    Function.extend (d.sector iwt.1)
      (fun j => d.weight iwt.1 iwt.2.1 j * powMon (d.y' ky.2) (s.node iwt.2.2))
      (fun _ => 0) ky.1
  b := Matrix.of fun zv m =>
    powMon (d.m' m) (Sum.elim (s.zNode zv.1) (s.node zv.2))

/-! ## Decoding reduces to selected sectors -/

theorem decode (i : s.I) (w : s.XGrid) (t : s.YGrid) (z : s.ZGrid) (v : s.YGrid)
    {U : Type} (T : Matrix ((S × Y') × M') U ℂ) (u : U) :
    (d.extraction.c.kronecker d.extraction.b * T) ((i,w,t), z,v) u =
      ∑ j, d.weight i w j *
        ∑ m : Y' × M',
          ev₂ d.y' d.m' (s.node t) (Sum.elim (s.zNode z) (s.node v)) m *
          T ((d.sector i j,m.1),m.2) u := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [extraction, Matrix.kroneckerMap_apply, Matrix.kronecker, Matrix.of_apply]
  symm
  refine Fintype.sum_of_injective (d.sector i) (d.sector_inj i) _ _ ?_ ?_
  · intro k hk
    simp [Function.extend_apply' _ _ _ (show ¬∃ j, d.sector i j = k from hk)]
  · intro j
    simp only [(d.sector_inj i).extend_apply, Fintype.sum_prod_type, Finset.mul_sum,
      ev₂, mul_assoc]

/-! ## Reading at one sample -/

theorem play (i : s.I) (j : d.J) (r : s.H → ℂ) (p : s.B → ℂ) (l : s.H → ℂ)
    (k : s.I) (w : s.XGrid) (h : s.YGrid) (x : s.XGrid) (y : s.YGrid) :
    ∑ m : Y' × M',
      ev₂ d.y' d.m' r (Sum.elim p l) m *
      (layout A * d.extraction.a.kronecker d.extraction.w)
        ((d.sector i j,m.1),m.2) ((k,w,h), x,y) =
    if i = k then
      (eval (d.sample i j) (s.pin w) *
        eval (Sum.elim (p - d.sample i j) r) (s.ask x y)) *
      eval l (s.pin h)
    else 0 := by
  rw [sector, (d.action i j r p l).contract]
  simp only [Matrix.kronecker, Matrix.kroneckerMap_apply, extraction, Matrix.of_apply,
    d.inj.extend_apply, ev₂]
  by_cases e : i = k
  · simp only [ite_eq_left e]
    rw [← d.memory.decode (s.ask_ok x y), ← d.states.decode (s.pin_ok h)]
    conv_rhs => rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  · simp [e]

/-! ## Interpolate -/

theorem at_node (i k : s.I) (w u : s.XGrid) (t : s.YGrid) (z : s.ZGrid)
    (v h : s.YGrid) (x : s.XGrid) (y : s.YGrid) :
    d.extraction.act (layout A) ((i,w,t), z,v) ((k,u,h), x,y) =
    if i = k then
      (eval (s.node w) (s.pin u) *
        eval (Sum.elim (s.zNode z - s.node w) (s.node t)) (s.ask x y)) *
      eval (s.node v) (s.pin h)
    else 0 := by
  rw [Restr.act, Matrix.mul_assoc, d.decode]
  simp_rw [d.play]
  by_cases e : i = k
  · obtain ⟨p,hp,h⟩ := s.response u x y z t
    simp only [ite_eq_left e, ← h]
    rw [(d.recovers i w).choose_spec.2 p hp, Finset.sum_mul]
    simp only [weight, mul_assoc]
  · simp [e]

theorem extraction_eq : d.extraction.act (layout A) = s.raw.ideal ℂ := by
  apply Matrix.ext
  rintro ⟨⟨i,w,t⟩, z,v⟩ ⟨⟨k,u,h⟩, x,y⟩
  rw [d.at_node, s.pin_eval, s.ask_eval, s.pin_eval]
  simp only [Target.ideal, raw, Target.ports, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  simp only [← ite_and]
  split_ifs with left right right <;> try rfl
  · obtain ⟨rfl,rfl,⟨rfl,rfl⟩,rfl⟩ := left
    exact (right rfl).elim
  · cases right
    exact (left ⟨rfl,rfl,⟨rfl,rfl⟩,rfl⟩).elim

/-! ## Bounds on the restriction -/

theorem weight_cost (i : s.I) (w : s.XGrid) (j : d.J) :
    ‖d.weight i w j‖ ≤ exp q :=
  (Finset.single_le_sum (f := fun k => ‖d.weight i w k‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
      (d.recovers i w).choose_spec.1

theorem c_cost : MatSmall q d.extraction.c := by
  rintro ⟨i,w,t⟩ ⟨k,m⟩
  rw [extraction]
  simp only [Matrix.of_apply]
  refine norm_extend _ _ (fun j => ?_) k
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (norm_powMon_le_one _ (s.node_norm t))).trans (d.weight_cost i w j)

theorem b_cost : MatSmall 0 d.extraction.b := by
  rintro ⟨z,v⟩ m
  rw [Real.exp_zero]
  change ‖powMon _ (Sum.elim (s.zNode z) (s.node v))‖ ≤ 1
  apply norm_powMon_le_one
  rintro (i|i)
  · exact s.zNode_norm z i
  · exact s.node_norm v i

theorem a_cost (v : s.Valid) : MatSmall (s.fee q + s.fee q) d.extraction.a := by
  rintro ⟨k,m⟩ ⟨i,w,h⟩
  rw [extraction]
  simp only [Matrix.of_apply]
  refine norm_extend _ _ (fun ij => ?_) k
  split
  · exact norm_mul_le_exp
      (v.base_cost d.sufficient w (d.size _ _))
      (d.states.norm_encode (v.pin_cost d.sufficient h) m)
  · rw [norm_zero]
    exact (Real.exp_pos _).le

theorem w_cost (v : s.Valid) : MatSmall (s.fee q) d.extraction.w := by
  rintro m ⟨x,y⟩
  exact d.memory.norm_encode (v.ask_cost d.sufficient x y) m

open Fintype (card)

private theorem log_format (hq : 0 ≤ q)
    (hs : (card S : ℝ) ≤ exp q) (hy : (card Y : ℝ) ≤ exp q) (hm : (card M : ℝ) ≤ exp q) :
    Real.log (card ((S × Y) × M)) ≤ q + q + q := by
  rcases (Nat.cast_nonneg (α := ℝ) (card ((S × Y) × M))).eq_or_lt with e|p
  · rw [← e, Real.log_zero]
    positivity
  rw [Real.log_le_iff_le_exp p, Real.exp_add, Real.exp_add,
    Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul]
  gcongr

theorem stable (v : s.Valid)
    {T : Matrix ((S × Y') × M') ((S × Y) × M) ℂ}
    (he : MatSmall (-s.threshold q) (layout A - T)) :
    MatSmall (-(s.R^100 * s.L)) (d.extraction.act T - s.raw.ideal ℂ) := by
  rw [← d.extraction_eq, Restr.act, Restr.act, ← Matrix.sub_mul, ← Matrix.mul_sub,
    ← neg_sub (layout A) T]
  apply (((d.c_cost.kronecker d.b_cost).mul he.neg).mul
    ((d.a_cost v).kronecker (d.w_cost v))).mono
  have Li := log_format d.sufficient d.sectors d.stateIn d.memIn
  have Lo := log_format d.sufficient d.sectors d.stateOut d.memOut
  linarith [d.sufficient, v.fee_ge d.sufficient, v.threshold_fee d.sufficient]

include d in
theorem good (v : s.Valid) (G : Defender s.sensor)
    {N : Matrix ((S × Y') × M') ((S × Y) × M) ℂ} {r : ℝ}
    (hn : Near r (-s.threshold q) N (layout A)) :
    ¬ (s.inducedGame G).lost 0 r N := by
  intro h
  obtain ⟨T,hT,he⟩ := h.near hn.symm (show 0 + r ≤ r by simp)
  apply Idle.good s.Extra (s := s.raw) G (M := d.extraction.act T)
  · exact (s.inducedGame G).restrict d.extraction hT
  · exact d.stable v he

end Setup.Demonstration

end OAI.NumberTheory.Transcendence.Compiler

end
end
end

-- OAI.NumberTheory.Transcendence.Compiler.Core.Pack
section

/-!
# Terminal packing by degeneration

Given a terminal expansion, cover the sector points by planes, and
choose lifts to plane coordinates consistently within each sector-point
fiber. Each plane gets a standard interpolation grid. We cannot pay the
grid cardinality factor in horizontal mass without somehow packing. But it may be
impossible to choose a grid that physically contains the sector points!
Our solution:

* Borrow k^d permanent idle copies (one small grid of plane coordinates).
* Use these to split each sector point into a tiny grid in plane
  coordinates. Perturb the plane kernel accordingly; we only have to
  pack this perturbed gate since it tends to the desired one.
* Interpolate between the tiny and standard grids, allowing degree
  padding by the degree of the kernel.
* Thus make one cell per plane and standard-grid point on it.
  The horizontal only carries a sector (and remaining copies), and
  the slants only state letters other than sector. The vertical carries
  the terminal tag.

No size estimates on the planes, kernels, or interpolants are needed.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

namespace Setup

open Classical
open Tensor.Sensor MvPolynomial Grid PolyAction
open MumfordTate.L (layout)
open Fintype (card)
open Real (exp log)
open scoped Matrix

/-! ## Cell lemma -/

theorem wired_cell {p : Ports}
    {P U V : Type} [Fintype P] [Fintype U] [Fintype V]
    (ok : P → Prop) [DecidablePred ok]
    (ai : p.A → P) (ci : p.C → P) (ax : p.A → U) (cy : p.C → U)
    (α : p.A → ℂ) (β : p.C → ℂ)
    (D : P → P → V → ℂ)
    (E : p.B → p.W → U → U → V → ℂ)
    {T : Gate p ℂ}
    (h : ∀ c b a w, T (c,b) (a,w) =
      if ok (ai a) ∧ ok (ci c) then
        ∑ v, α a * β c * D (ai a) (ci c) v * E b w (ax a) (cy c) v
      else 0) :
    IsCell ⟨Subtype ok, U, V⟩ T := by
  let A (a) (i : Subtype ok) (x) :=
    if ha : ok (ai a) then
      if (⟨ai a,ha⟩ : Subtype ok) = i then
        if ax a = x then α a else 0
      else 0
    else 0
  let C (c) (j : Subtype ok) (y) :=
    if hc : ok (ci c) then
      if (⟨ci c,hc⟩ : Subtype ok) = j then
        if cy c = y then β c else 0
      else 0
    else 0
  refine ⟨A, C, fun i j => D i.val j.val, E, fun c b a w => ?_⟩
  rw [h]
  by_cases ha : ok (ai a)
  · by_cases hc : ok (ci c)
    · rw [ite_eq_left ⟨ha,hc⟩]
      simp only [C, dite_eq_left hc, mul_ite, mul_zero, ite_mul, zero_mul, ← Finset.ite_sum_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp only [A, dite_eq_left ha, ite_mul, zero_mul, ← Finset.ite_sum_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    · simp [C, hc]
  · simp [A, ha]

/-! ## The grid interpolation identity -/

namespace Tiny

variable {d k n : ℕ}

abbrev Point (d k : ℕ) := Fin d → Fin k

def std (_ : Fin d) (i : Fin k) : ℂ := i.val

def axis (z : Fin d → ℂ) (ε : ℂ) (b : Fin d) (i : Fin k) : ℂ :=
  z b + ε * i.val

def coord (m : Point d k) : Fin d → ℂ := fun b => std b (m b)

def shift (z : Fin d → ℂ) (ε : ℂ) (a : Point d k) : Fin d → ℂ :=
  fun b => axis z ε b (a b)

theorem shift_zero (z : Fin d → ℂ) (a : Point d k) : shift z 0 a = z := by
  funext b; simp [shift, axis]

theorem cont_shift (z : Fin d → ℂ) (a : Point d k) :
    Continuous (fun ε => shift z ε a) :=
  continuous_pi fun _ => continuous_const.add (continuous_id.mul continuous_const)

def left (z : Fin d → ℂ) (ε : ℂ) (a : Point d k) (m : Point d (k+n)) :=
  eval (coord m) (mvL (axis z ε) a)

def right (z : Fin d → ℂ) (ε : ℂ) (a : Point d k) (m : Point d (k+n)) :=
  eval (shift z ε a) (mvL std m)

theorem pack {ε : ℂ} (hε : ε ≠ 0) (z : Fin d → ℂ) (x : ℂ)
    (p : MvPolynomial (Fin d) ℂ) (hp : p.totalDegree ≤ n) (a b : Point d k) :
    ∑ m : Point d (k+n), left z ε a m * right z ε b m * x * eval (coord m) p =
      if b = a then x * eval (shift z ε b) p else 0 := by
  have hs i : Function.Injective (@std d (k+n) i) := by
    intro u v h
    apply Fin.ext
    unfold std at h
    exact_mod_cast h
  have ht i : Function.Injective (@axis d k z ε i) := by
    intro u v h
    apply Fin.ext
    unfold axis at h
    have e := mul_left_cancel₀ hε (add_left_cancel h)
    exact_mod_cast e
  let f := mvL (axis z ε) a
  have hd i : degreeOf i (f * p) < card (Fin (k+n)) := by
    have hi : degreeOf i f < k := by
      simpa using degreeOf_mvL (axis z ε) a i
    rw [Fintype.card_fin]
    exact (degreeOf_mul_le ..).trans_lt
      (Nat.add_lt_add_of_lt_of_le hi ((degreeOf_le_totalDegree ..).trans hp))
  calc
    _ = x * eval (shift z ε b) (f*p) := by
      rw [← eval_mvL_interp hs hd, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      simp only [left, right, f, map_mul]
      unfold coord
      ring
    _ = _ := by
      have e : eval (shift z ε b) f = if b = a then 1 else 0 := eval_mvL_grid a ht b
      rw [map_mul, e]
      split <;> simp

end Tiny

/-! ## Planar model -/

variable {D S Y M Y' M' : Type}
variable {W : S → D → ℂ}
variable [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']

structure Plan (s : Setup) (E : Expansion W (Y' × M') (Y × M)) where
  terminal : s.Terminal E
  n : ℕ
  hn : (n : ℝ) ≤ exp s.Λ * s.k
  d : ℕ
  hd : d ≤ s.b
  G : Type
  [finiteG : Fintype G]
  hg : card G * (s.k : ℝ)^d ≤ exp (((s.b : ℝ) - s.Λ⁻¹) * log s.k)
  group : S → G
  pos : S → Fin d → ℂ
  consistent : ∀ t i j, E.aux t i j ≠ 0 → group i = group j ∧ pos i = pos j
  poly : G → E.Tag → Y' × M' → Y × M → MvPolynomial (Fin d) ℂ
  deg : ∀ g t u v, (poly g t u v).totalDegree ≤ n
  center : ∀ i t u v, eval (pos i) (poly (group i) t u v) = eval (W i) (E.ker t u v)

instance fieldb284p0 : OAI.projectionType (@Plan.finiteG) := @Plan.finiteG

variable {s : Setup} {E : Expansion W (Y' × M') (Y × M)}

omit [Fintype M] [Fintype M'] in
theorem Terminal.plan (h : s.Terminal E) : Nonempty (Plan s E) := by
  obtain ⟨n,hn,hk⟩ := h.kernel
  obtain ⟨d,hd,_,hg,G,hG,hc,L,c,hl⟩ := h.planes
  have lift (w : Set.range W) : ∃ g z, w.val = L g *ᵥ z + c g := by
    rcases w with ⟨_,i,rfl⟩
    exact hl i
  choose group pos spec using lift
  let a : S → Set.range W := fun i => ⟨W i,i,rfl⟩
  exact ⟨{
    terminal := h
    n := n
    hn := hn
    d := d
    hd := hd
    G := G
    hg := (mul_le_mul_of_nonneg_right hc (by positivity)).trans hg
    group := fun i => group (a i)
    pos := fun i => pos (a i)
    consistent := fun t i j ne => by
      have eq : a i = a j := Subtype.ext (E.respect t i j ne)
      exact ⟨congrArg group eq, congrArg pos eq⟩
    poly := fun g t u v => bind₁ (affine (L g) (c g)) (E.ker t u v)
    deg := fun _ t u v => (totalDegree_bind₁_affine_le ..).trans (hk t u v)
    center := fun i t u v => by
      have e : W i = fun j => eval (pos (a i)) (affine (L (group (a i))) (c (group (a i))) j) :=
        (spec (a i)).trans (funext fun j => (eval_affine ..).symm)
      rw [e]
      exact eval₂Hom_bind₁ (.id ℂ) _ _ _
  }⟩

abbrev portsOf (s : Setup) (_E : Expansion W (Y' × M') (Y × M)) : Ports :=
  Idle.ports s.Extra ⟨S × Y, M, S × Y', M'⟩

namespace Plan

variable (p : Plan s E)

abbrev Rest := Fin (s.k^(s.b-p.d))

def idle : s.Extra ≃ p.Rest × Tiny.Point p.d s.k :=
  Fintype.equivOfCardEq (by
    simp [Extra, Rest, Tiny.Point, ← pow_add, Nat.sub_add_cancel p.hd])

/-- Inflate the gate; use each copy's own perturbed point. -/
def perturbed (ε : ℂ) : Gate (s.portsOf E) ℂ :=
  Matrix.of fun ((b,i,y'),w') ((a,j,y),w) =>
    if b = a then
      ∑ t, E.aux t i j * eval (Tiny.shift (p.pos i) ε (p.idle b).2)
        (p.poly (p.group i) t (y',w') (y,w))
    else 0

theorem perturbed_zero :
    p.perturbed 0 =
      Idle.inflate s.Extra (p := ⟨S × Y, M, S × Y', M'⟩) (layout E.mat) := by
  apply Matrix.ext
  rintro ⟨⟨b,i,y'⟩,w'⟩ ⟨⟨a,j,y⟩,w⟩
  simp only [perturbed, Matrix.of_apply, Tiny.shift_zero, p.center, Idle.inflate, Idle.ports,
    stack_apply, portsOf]
  rfl

theorem continuous : Continuous p.perturbed := by
  apply continuous_matrix
  rintro ⟨⟨b,i,y'⟩,w'⟩ ⟨⟨a,j,y⟩,w⟩
  simp only [perturbed, Matrix.of_apply]
  by_cases e : b = a
  · simp only [ite_eq_left e]
    exact continuous_finsetSum _ fun t _ =>
      continuous_const.mul ((continuous_eval _).comp (Tiny.cont_shift _ _))
  · simp only [ite_eq_right e]
    exact continuous_const

/-! ## Cells -/

abbrev Index := p.G × Tiny.Point p.d (s.k+p.n)
abbrev Wire := p.Rest × S

def shape (l : p.Index) : CellShape where
  P := {w : p.Wire // p.group w.2 = l.1}
  U := Y ⊕ Y'
  V := E.Tag

def wireCoeff (j i : p.Wire) (t : E.Tag) : ℂ :=
  if i.1 = j.1 then E.aux t i.2 j.2 else 0

def cell (ε : ℂ) (l : p.Index) : Gate (s.portsOf E) ℂ :=
  Matrix.of fun ((b,i,y'),w') ((a,j,y),w) =>
    if p.group i = l.1 then
      ∑ t,
        Tiny.left (p.pos i) ε (p.idle a).2 l.2 *
        Tiny.right (p.pos i) ε (p.idle b).2 l.2 *
        p.wireCoeff ((p.idle a).1,j) ((p.idle b).1,i) t *
        eval (Tiny.coord l.2) (p.poly (p.group i) t (y',w') (y,w))
    else 0

theorem isCell (ε : ℂ) (l : p.Index) : IsCell (p.shape l) (p.cell ε l) := by
  refine wired_cell (p := s.portsOf E) (U := Y ⊕ Y')
    (fun i : p.Wire => p.group i.2 = l.1)
    (fun a => ((p.idle a.1).1,a.2.1))
    (fun b => ((p.idle b.1).1,b.2.1))
    (fun a => .inl a.2.2) (fun b => .inr b.2.2)
    (fun a => Tiny.left (p.pos a.2.1) ε (p.idle a.1).2 l.2)
    (fun b => Tiny.right (p.pos b.2.1) ε (p.idle b.1).2 l.2)
    p.wireCoeff
    (fun w' w x y t =>
      Sum.elim (fun a => Sum.elim (fun _ => 0)
        (fun b => eval (Tiny.coord l.2) (p.poly l.1 t (b,w') (a,w))) y)
        (fun _ => 0) x) ?_
  rintro ⟨b,i,y'⟩ w' ⟨a,j,y⟩ w
  simp only [cell, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  rw [Finset.ite_sum_zero, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  by_cases e : E.aux t i j = 0
  · simp [wireCoeff, e]
  obtain ⟨eg,ez⟩ := p.consistent t i j e
  simp only [← eg, and_self, ← ez]
  split
  · rename_i eq; rw [eq]
  · rfl

theorem sum_cells {ε : ℂ} (hε : ε ≠ 0) : ∑ l, p.cell ε l = p.perturbed ε := by
  apply Matrix.ext
  rintro ⟨⟨b,i,y'⟩,w'⟩ ⟨⟨a,j,y⟩,w⟩
  rw [Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [cell, perturbed, Matrix.of_apply, ← Finset.ite_sum_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  rw [Finset.sum_comm, Finset.ite_sum_zero]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  rw [Tiny.pack hε _ _ _ (p.deg ..)]
  simp only [wireCoeff, ite_mul, zero_mul, ← ite_and]
  apply if_congr _ rfl rfl
  exact ⟨fun e => p.idle.injective (Prod.ext e.2 e.1), by rintro rfl; exact ⟨rfl,rfl⟩⟩

/-! ## Accounting -/

omit [Fintype M] [Fintype M'] in
include p in
theorem slant :
    (card (Y ⊕ Y') : ℝ) ≤ 2 * exp s.Λ * (s.k : ℝ)^s.h := by
  rw [Fintype.card_sum, Nat.cast_add]
  linarith [p.terminal.slopeIn, p.terminal.slopeOut]

omit [Fintype M] [Fintype M'] in
theorem wire_sum :
    ∑ l, (card (p.shape l).P : ℝ) =
      ((s.k : ℝ) + p.n)^p.d * ((s.k : ℝ)^(s.b - p.d) * card S) := by
  have h : ∑ g, (card {w : p.Wire // p.group w.2 = g} : ℝ) = card p.Wire := by
    rw [← Nat.cast_sum, ← Fintype.card_sigma,
      Fintype.card_congr (Equiv.sigmaFiberEquiv (fun w : p.Wire => p.group w.2))]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  change ∑ _ : Tiny.Point p.d (s.k+p.n),
    ∑ g, (card {w : p.Wire // p.group w.2 = g} : ℝ) = _
  rw [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp [Tiny.Point, Wire, Rest]

omit [Fintype M] [Fintype M'] in
theorem bounds (v : s.Valid) : CellBounds s.sensor p.shape where
  count := by
    simpa [Index, Tiny.Point] using v.count p.hn p.hd (by positivity) p.hg
  slant _ := p.slant.trans v.slant
  vertical _ := (v.vertical p.terminal.alphabet).1
  tag _ := (v.vertical p.terminal.alphabet).2
  mass := by
    change ∑ l, (card (p.shape l).P : ℝ) * card (Y ⊕ Y') ≤ _
    rw [← Finset.sum_mul, p.wire_sum]
    apply le_trans _ (v.mass p.hn p.hd)
    gcongr
    · exact p.terminal.sectors
    · exact p.slant

theorem seam (v : s.Valid) {ε : ℂ} (hε : ε ≠ 0) :
    Seam s.sensor (p.perturbed ε) :=
  ⟨p.Index, inferInstance, p.shape, p.cell ε,
    p.bounds v, p.isCell ε, (p.sum_cells hε).symm⟩

end Plan

theorem Terminal.lost (h : s.Terminal E) (v : s.Valid) (G : Defender s.sensor)
    {t r : ℝ} (ht : t ≤ 1) (hr : r ≤ s.budget) :
    (s.inducedGame G).lost t r (layout E.mat) := by
  obtain ⟨p⟩ := h.plan
  rw [inducedGame, Game.lost]
  erw [Idle.defeated, ← p.perturbed_zero]
  let r' : ℝ := card s.Extra * r
  have hr' : r' ≤ s.sensor.rankBudget :=
    (mul_le_mul_of_nonneg_left hr (by positivity)).trans v.budget_sensor
  have c : IsClosed {ε | G.defeated t r' (p.perturbed ε)} :=
    G.toGame.isClosed_defeated.preimage p.continuous
  refine closure_minimal ?_ c (dense_compl_singleton (0 : ℂ) 0)
  exact fun ε hε => G.terminal ht hr' (p.seam v hε)

end Setup

/-! ## Compiler principle -/

theorem Principle.assemblyStep [Tensor.Sensor.SensorPrinciple] : Principle := by
  constructor
  intro s v
  obtain ⟨G⟩ := Tensor.Sensor.SensorPrinciple.defender s.sensor v.valid_sensor
  exact ⟨{
    toGame := s.inducedGame G
    terminal := fun h => h.lost v G
    good := fun d => d.good v G
  }⟩

end OAI.NumberTheory.Transcendence.Compiler

end
end
end
