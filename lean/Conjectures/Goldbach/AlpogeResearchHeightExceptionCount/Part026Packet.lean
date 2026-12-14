import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.ZMod.Basic
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.FrameTypes

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Exponential.Probe.Basic
section

/-!
# Displacement boards, phases and reads

Fixed finite combinatorial data for the probes in the exponential argument (paper 4).
Our proof has a nonlinear variant of the masking mechanism; see later modules.

A slot consists of one A island followed by `ib` B islands. Displacements `T` and
the modulus `n` are independent of Galois place. At each place we will also have a
`Pad`, a not-necessarily-linear map. The reads are the probe outcomes on the final
r-by-c grid (each cell labeled independently).

The reference condition will be used just at the distinguished complex realization.
It says all probe outputs in one slot are jointly uniform (for uniform labels).
-/

section

namespace OAI.NumberTheory.Transcendence.Exponential.Probe

structure Board where
  s : ℕ
  b : ℕ
  n : ℕ
  m : ℕ
  U : ℕ
  L : ℕ
  stride : ℕ
  ib : ℕ
  r : ℕ
  c : ℕ
  I : Option (Fin ib) → Type
  W : Type
  M : Type
  T : (i : Option (Fin ib)) → Fin L → Matrix W (I i) ℤ
  [nz_s : NeZero s]
  [nz_b : NeZero b]
  [nz_n : NeZero n]
  [nz_m : NeZero m]
  [nz_U : NeZero U]
  [nz_L : NeZero L]
  [nz_stride : NeZero stride]
  [nz_ib : NeZero ib]
  [nz_r : NeZero r]
  [nz_c : NeZero c]
  [finI : ∀ i, Fintype (I i)]
  [finW : Fintype W]
  [finM : Fintype M]
  [decI : ∀ i, DecidableEq (I i)]
  [decW : DecidableEq W]
  [decM : DecidableEq M]
  [neI : ∀ i, Nonempty (I i)]

namespace Board

instance fieldvojpack26p0 : OAI.linearFormFieldType (@nz_s) := @nz_s
instance fieldvojpack26p1 : OAI.linearFormFieldType (@nz_b) := @nz_b
instance fieldvojpack26p2 : OAI.linearFormFieldType (@nz_n) := @nz_n
instance fieldvojpack26p3 : OAI.linearFormFieldType (@nz_m) := @nz_m
instance fieldvojpack26p4 : OAI.linearFormFieldType (@nz_U) := @nz_U
instance fieldvojpack26p5 : OAI.linearFormFieldType (@nz_L) := @nz_L
instance fieldvojpack26p6 : OAI.linearFormFieldType (@nz_stride) := @nz_stride
instance fieldvojpack26p7 : OAI.linearFormFieldType (@nz_ib) := @nz_ib
instance fieldvojpack26p8 : OAI.linearFormFieldType (@nz_r) := @nz_r
instance fieldvojpack26p9 : OAI.linearFormFieldType (@nz_c) := @nz_c
instance fieldvojpack26p10 : OAI.linearFormFieldType (@finI) := @finI
instance fieldvojpack26p11 : OAI.linearFormFieldType (@finW) := @finW
instance fieldvojpack26p12 : OAI.linearFormFieldType (@finM) := @finM
instance fieldvojpack26p13 : OAI.linearFormFieldType (@decI) := @decI
instance fieldvojpack26p14 : OAI.linearFormFieldType (@decW) := @decW
instance fieldvojpack26p15 : OAI.linearFormFieldType (@decM) := @decM
instance fieldvojpack26p16 : OAI.linearFormFieldType (@neI) := @neI

open scoped Matrix

variable (B : Board)

/-- `none` is A, `some j` the j-th B. -/
abbrev Island := Option (Fin B.ib)

abbrev Slot := Fin B.L
abbrev Row := Fin B.r
abbrev Col := Fin B.c
abbrev Cell := B.Row × B.Col

/-- Positional exponent used in the exponential kernel. -/
def pos (i : B.Island) (k : B.Slot) : ℕ :=
  k.val * B.stride + i.elim 0 (fun j => j.val + 1)

abbrev Pad := (i : B.Island) → (B.M → ZMod B.n) → B.I i → ZMod B.n
abbrev Label := (B.W → ZMod B.n) × (B.M → ZMod B.n)
abbrev Sig := B.Cell → B.Label

abbrev Arg (i : B.Island) := B.Cell → B.I i → Fin B.U
abbrev Reads (i : B.Island) := B.Cell → B.I i → ZMod B.n

abbrev Ia := B.Cell × B.I none
abbrev Ib := (j : Fin B.ib) × B.Cell × B.I (some j)
abbrev PayloadA := B.Ia → Fin B.m
abbrev PayloadB := B.Ib → Fin B.m
abbrev RailA := B.Ia → Fin B.U
abbrev RailB := B.Ib → Fin B.U

noncomputable def probe (pad : B.Pad) (i : B.Island) (k : B.Slot) (z : B.Label) :
    B.I i → ZMod B.n :=
  z.1 ᵥ* (B.T i k).map (fun a => (a : ZMod B.n)) + pad i z.2

noncomputable def reads (pad : B.Pad) (i : B.Island) (k : B.Slot) (z : B.Sig) : B.Reads i :=
  fun x => B.probe pad i k (z x)

def Reference (pad : B.Pad) : Prop :=
  ∃ t > 0, ∀ k : B.Slot, ∃ e : B.Sig ≃ ((i : B.Island) → B.Reads i) × Fin t,
    ∀ z i, (e z).1 i = B.reads pad i k z

theorem nonempty_ib : Nonempty B.Ib :=
  ⟨⟨0, Classical.choice inferInstance⟩⟩

end Board
end OAI.NumberTheory.Transcendence.Exponential.Probe

end
end

-- OAI.NumberTheory.Transcendence.Exponential.Probe.Packet
section

/-!
# Single-prime displacement packet

Interface after eliminating the polynomial geometry. Only linear-algebraic facts
about reductions of the integer displacement maps `T` are used downstream.

Several primes will be packaged together by Chinese remaindering. At this stage
the fields `n,m,U,r,c` of the board are irrelevant.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Probe.Board

open scoped Matrix

variable (B : Board)

/-- Reduction of row transport, at any modulus (implicit). -/
def push {q : ℕ} (i : B.Island) (k : B.Slot) (v : B.W → ZMod q) : B.I i → ZMod q :=
  v ᵥ* (B.T i k).map (fun a => (a : ZMod q))

/-- Push on island A, restricted to rows supported in `F`. -/
def InF {q : ℕ} (F : Finset B.W) (k : B.Slot) (u : B.I none → ZMod q) : Prop :=
  ∃ v : B.W → ZMod q, (∀ w, w ∉ F → v w = 0) ∧ B.push none k v = u

/-- Linear and quadratic directions indexed by pad coordinates `x : M`.
`Γ` indexes places; `1` is the reference place.
-/
structure Packet (q : ℕ) (Γ : Type) [One Γ] where
  F : Finset B.W
  d : Γ → B.M → B.I none → ZMod q
  b : Γ → B.M → B.I none → ZMod q
  surj_A (k) (r : B.I none → ZMod q) : ∃ v, B.push none k v = r
  surj_B (k) (r : (i : Fin B.ib) → B.I (some i) → ZMod q) :
    ∃ v, ∀ i, B.push (some i) k v = r i
  zero_B (k) (v : B.W → ZMod q) : (∀ w, w ∉ F → v w = 0) → ∀ i, B.push (some i) k v = 0
  fill_A (k) (r : B.I none → ZMod q) :
    ∃ t : B.M → ZMod q, B.InF F k (r - ∑ x, t x • d 1 x)
  absorbed_A (k x) : B.InF F k (b 1 x)

/-- Success for a single prime and pad coordinate, at place `σ`: the linear
direction can be canceled by the quadratic direction modulo the F image.
This produces pair collisions by a reflection (`t ↔ a - t`) simultaneous
across all slots.
-/
def Packet.Good {B : Board} {q : ℕ} {Γ : Type} [One Γ] (P : B.Packet q Γ)
    (σ : Γ) (x : B.M) : Prop :=
  ∃ a : ZMod q, ∀ k, B.InF P.F k (P.d σ x + a • P.b σ x)

/-- Size rules at the packet stage (`C` fixed, `s` large). `d` and `d'` are
dimensions before and after slight enlargement. The F sizes will be `e*d'`. -/
structure Model (C e d d' : ℕ) : Prop where
  e_pos : 0 < e
  e_le : e ≤ C
  d_le : d ≤ d'
  d_gap : (d' - d) * B.s ^ 100 ≤ d
  b_low : B.s ^ 100000000 ≤ B.b
  b_high : B.b ≤ B.s ^ C
  L_eq : B.L = B.s ^ 100000000
  stride_low : 10 ^ 1000 ≤ B.stride
  stride_high : B.stride ≤ B.b
  ib_eq : B.ib = 2 * e
  card_M : Nat.card B.M = d
  card_W : Nat.card B.W = (2 * e ^ 2 + e) * d'
  card_A : Nat.card (B.I none) = (e + 1) * d
  card_B (i) : Nat.card (B.I (some i)) = e * d
  width : Nat.card B.W ≤ B.b
  T_le (i k w j) : |(B.T i k w j : ℝ)| ≤ Real.exp B.b

end OAI.NumberTheory.Transcendence.Exponential.Probe.Board

end
end
end
