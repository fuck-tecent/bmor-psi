import Mathlib
-- OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0 (see LICENSE).
-- Modified for version 4.36.0. Merged, pruned and adapted for B14.
-- Adapted for the Goldbach module layout and strict checks.

-- Compiler.Basic
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open scoped Matrix

namespace Samples

def Resolves {B S : Type} [Fintype B] [Fintype S]
    (d : ℕ) (h : ℝ) (W : S → B → ℂ) : Prop :=
  ∀ (t : ℝ), 0 ≤ t → ∀ z : B → ℂ, (∀ b, ‖z b‖ ≤ Real.exp t) →
    ∃ a : S → ℂ,
      (∑ i, ‖a i‖) ≤ Real.exp (h + Fintype.card B * (d : ℝ) * t) ∧
      ∀ p : MvPolynomial B ℂ, p.totalDegree ≤ d →
        MvPolynomial.eval z p = ∑ i, a i * MvPolynomial.eval (W i) p

def Covered {B S : Type} (d : ℕ) (g : ℝ) (W : S → B → ℂ) : Prop :=
  ∃ G : Type, ∃ _ : Fintype G, (Fintype.card G : ℝ) ≤ g ∧
    ∃ (M : G → Matrix B (Fin d) ℂ) (c : G → B → ℂ),
      ∀ i, ∃ (j : G) (z : Fin d → ℂ), W i = M j *ᵥ z + c j

end Samples

section Expansion

variable {S B V U : Type} {W : S → B → ℂ}

structure Expansion (W : S → B → ℂ) (V U : Type) where
  Tag : Type
  [finiteTag : Fintype Tag]
  aux : Tag → Matrix S S ℂ
  respect : ∀ t i j, aux t i j ≠ 0 → W i = W j
  ker : Tag → Matrix V U (MvPolynomial B ℂ)

instance b14ExpansionfiniteTag (e : Expansion W V U) : Fintype e.Tag := e.finiteTag

def Expansion.mat (E : Expansion W V U) : Matrix (S × V) (S × U) ℂ :=
  Matrix.of fun i j =>
    ∑ t, E.aux t i.1 j.1 * MvPolynomial.eval (W i.1) (E.ker t i.2 j.2)

def Expansion.LowDeg (E : Expansion W V U) (d : ℕ) : Prop :=
  ∀ t i j, (E.ker t i j).totalDegree ≤ d

open Classical in

def Plays {R : Type} [Semiring R] [Fintype V]
    (A : Matrix (S × V) (S × U) R) (i : S) (x : V → R) (j : S) (y : U → R) : Prop :=
  ∀ k u, ∑ v, x v * A (i, v) (k, u) = if j = k then y u else 0

def powMon {σ R : Type} [CommMonoid R] (m : σ →₀ ℕ) (x : σ → R) : R :=
  m.prod (fun j n => (x j)^n)

def ev₂ {σ τ R : Type} [CommMonoid R] (a : V → σ →₀ ℕ) (b : U → τ →₀ ℕ)
    (x : σ → R) (y : τ → R) (i : V × U) : R :=
  powMon (a i.1) x * powMon (b i.2) y

def Spans {σ : Type} (d : ℕ) (a : V → σ →₀ ℕ) : Prop :=
  ∀ m : σ →₀ ℕ, Finsupp.degree m ≤ d → ∃ i, a i = m

def BoundedDeg {σ : Type} (d : ℕ) (a : V → σ →₀ ℕ) : Prop :=
  ∀ i, Finsupp.degree (a i) ≤ d

def Reads {H Y Y' M M' : Type} [Fintype Y'] [Fintype M']
    (A : Matrix (S × Y' × M') (S × Y × M) ℂ)
    (y' : Y' → H →₀ ℕ) (m' : M' → B ⊕ H →₀ ℕ)
    (y : Y → H →₀ ℕ) (m : M → B ⊕ H →₀ ℕ)
    (i : S) (w : B → ℂ) : Prop :=
  ∀ v x t, Plays A i (ev₂ y' m' v (Sum.elim x t)) i (ev₂ y m t (Sum.elim (x - w) v))

end Expansion

structure Setup where
  B : Type
  H : Type
  I : Type
  [finB : Fintype B]
  [finH : Fintype H]
  [finI : Fintype I]
  k : ℕ
  Λ : ℝ
  L : ℝ

instance b14SetupfinB (x : Setup) : Fintype x.B := x.finB
instance b14SetupfinH (x : Setup) : Fintype x.H := x.finH
instance b14SetupfinI (x : Setup) : Fintype x.I := x.finI

namespace Setup

variable (s : Setup)

def b := Fintype.card s.B
def h := Fintype.card s.H

structure Valid : Prop where
  pos : 0 < s.b
  idle : Nonempty s.I
  slack : 100 + (s.b : ℝ) + (s.h : ℝ) ≤ s.Λ
  size : s.Λ ^ 100 ≤ Real.log s.k
  length : 10 * ((s.k : ℝ) ^ (s.b + 1) + Real.log (Fintype.card s.I)) ≤ s.L

def R : ℝ := s.Λ ^ 10

def cost : ℝ := s.R ^ 100

def budget : ℝ :=
  Real.exp (-(s.Λ ^ 12)) * Fintype.card s.I * (s.k : ℝ) ^ (2 * (s.b + s.h))

def degree : ℕ := 4 * (s.b + s.h) * s.k

variable {S Y M Y' M' : Type}
variable [Fintype S] [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']

structure Terminal {D : Type} {W : S → D → ℂ} (E : Expansion W (Y' × M') (Y × M)) : Prop where
  sectors :
    (Fintype.card S : ℝ) ≤ Real.exp s.Λ * Fintype.card s.I * (s.k : ℝ) ^ s.b
  slopeIn : (Fintype.card Y : ℝ) ≤ Real.exp s.Λ * (s.k : ℝ) ^ s.h
  slopeOut : (Fintype.card Y' : ℝ) ≤ Real.exp s.Λ * (s.k : ℝ) ^ s.h
  kernel : ∃ n : ℕ, (n : ℝ) ≤ Real.exp s.Λ * s.k ∧ E.LowDeg n
  alphabet : Real.log (Fintype.card E.Tag) ^ 4 ≤ Real.log s.k
  planes : ∃ d ≤ s.b, ∃ g : ℝ,
    g * (s.k : ℝ) ^ d ≤ Real.exp (((s.b : ℝ) - s.Λ⁻¹) * Real.log s.k) ∧
    Samples.Covered d g W

structure Demonstration (A : Matrix (S × Y' × M') (S × Y × M) ℂ) (q : ℝ) where
  y' : Y' → s.H →₀ ℕ
  m' : M' → s.B ⊕ s.H →₀ ℕ
  y : Y → s.H →₀ ℕ
  m : M → s.B ⊕ s.H →₀ ℕ
  states : Spans s.degree y
  memory : Spans s.degree m
  J : Type
  [finJ : Fintype J]
  pick : s.I × J → S
  inj : Function.Injective pick
  sample : s.I → J → s.B → ℂ
  solves : ∀ i, Samples.Resolves s.degree q (sample i)
  action : ∀ i j, Reads A y' m' y m (pick (i, j)) (sample i j)
  size : ∀ i j l, ‖sample i j l‖ ≤ Real.exp (q / s.k)
  sufficient : 0 ≤ q
  widths :
    ∃ d : ℕ, (s.k : ℝ) * d ≤ q ∧ BoundedDeg d y' ∧ BoundedDeg d m'
  sectors : (Fintype.card S : ℝ) ≤ Real.exp q
  stateIn : (Fintype.card Y : ℝ) ≤ Real.exp q
  stateOut : (Fintype.card Y' : ℝ) ≤ Real.exp q
  memIn : (Fintype.card M : ℝ) ≤ Real.exp q
  memOut : (Fintype.card M' : ℝ) ≤ Real.exp q

instance b14DemonstrationfinJ {s : Setup}
    {A : Matrix (S × Y' × M') (S × Y × M) ℂ} {q : ℝ}
    (d : Demonstration s A q) : Fintype d.J := d.finJ

def threshold (q : ℝ) : ℝ := s.R ^ 101 * (s.L + q)

end Setup

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

-- Compiler.Recipe.Defs
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

open scoped Matrix

inductive Cmd (M R W : Type)
  | read (j : M) (r : R)
  | write (j : M) (w : W)
  | shift (j : M)
  | scale (j : M)

namespace Cmd

variable {M R W H : Type} {K : Type*}

def Station : Cmd M R W → Prop
  | .read .. => True
  | .write .. => True
  | _ => False

open Classical in

def act [Semiring K] (cmd : Cmd M R W)
    (r : R → (H → K) → K) (w : W → H → K) (a : K)
    (y : H → K) (m : M → K) : (H → K) × (M → K) :=
  match cmd with
  | .read j t =>
      (y, fun i => if i = j then m i + a * r t y else m i)
  | .write j t =>
      (fun h => y h + (a * m j) * w t h, m)
  | .shift j =>
      (y, fun i => if i = j then m i + a else m i)
  | .scale j =>
      (y, fun i => if i = j then a * m i else m i)

def exec [Semiring K] (c : ℕ → Cmd M R W)
    (r : R → (H → K) → K) (w : W → H → K) (a : ℕ → K) :
    ℕ → (H → K) → (M → K) → (H → K) × (M → K)
  | 0, y, m => (y, m)
  | n+1, y, m =>
      let z := (c n).act r w (a n) y m
      exec c r w a n z.1 z.2

end Cmd

section Decode

variable {B H R W : Type} [Fintype R] [Fintype W]

def DecodesRead (L : Matrix (B ⊕ H) R ℂ) (d : B ⊕ H → ℂ)
    (r : R → (H → ℂ) → ℂ) (z : B → ℂ) : Prop :=
  ∀ y, L *ᵥ (fun i => r i y) + d = Sum.elim z y

open Classical in

def DecodesWrite (L : Matrix H W ℂ) (w : W → H → ℂ) : Prop :=
  ∀ j h, ∑ i, L j i * w i h = if h = j then 1 else 0

def Programmable (c : ℕ → Cmd (B ⊕ H) R W) (len : ℕ) : Prop :=
  ∀ (Lr : Matrix (B ⊕ H) R ℂ) (d : B ⊕ H → ℂ)
    (Lw : Matrix H W ℂ) (E : ℝ), 1 ≤ E →
    (∀ i j, ‖Lr i j‖ ≤ E) →
    (∀ i, ‖d i‖ ≤ E) →
    (∀ i j, ‖Lw i j‖ ≤ E) →
    ∃ a : ℕ → ℂ,
      (∀ n, ‖a n‖ ≤ 2 * E) ∧
      (∀ n, (c n).Station → a n = 1) ∧
      ∀ r w z, DecodesRead Lr d r z → DecodesWrite Lw w →
      ∀ y x t, Cmd.exec c r w a len y (Sum.elim x t) =
        (t, Sum.elim (x - z) y)

end Decode

structure Recipe (B H R W : Type) [Fintype B] [Fintype H] [Fintype R] [Fintype W] where
  len : ℕ
  cmds : ℕ → Cmd (B ⊕ H) R W
  short : len ≤
    100 * (Fintype.card B + Fintype.card H) * (Fintype.card R + Fintype.card W + 1)
  works : Programmable cmds len

class HasRecipes : Prop where
  make (B H R W : Type) [Fintype B] [Fintype H] [Fintype R] [Fintype W] :
    Nonempty B → Nonempty (Recipe B H R W)

end OAI.NumberTheory.Transcendence.Compiler
end
end
end

-- Compiler.Thin
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler.Samples

variable {T S I : Type} [Fintype T]

def Thin (a : ℝ) (k : ℕ) (W : S → T → ℂ) : Prop :=
  ∃ d ≤ Fintype.card T, Covered d ((k : ℝ) ^ ((Fintype.card T : ℝ) - d - a⁻¹)) W

variable {a b : ℝ} {k : ℕ} {W : S → T → ℂ}

lemma Thin.mono (h : Thin a k W) (hk : 1 ≤ k) (ha : 0 < a) (hab : a ≤ b) : Thin b k W := by
  obtain ⟨d, hd, G, f, hG, hw⟩ := h
  exact ⟨d, hd, G, f, hG.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hk)
    (sub_le_sub_left ((inv_le_inv₀ (ha.trans_le hab) ha).mpr hab) _)), hw⟩

lemma Thin.comp (h : Thin a k W) (j : I → S) : Thin a k (W ∘ j) := by
  obtain ⟨d, hd, G, f, hG, M, c, hw⟩ := h
  exact ⟨d, hd, G, f, hG, M, c, fun i => hw (j i)⟩

lemma Thin.reindex (h : Thin a k W) {T' : Type} [Fintype T'] (e : T ≃ T') :
    Thin a k (fun i => W i ∘ e.symm) := by
  obtain ⟨d, hd, G, f, hG, M, c, hw⟩ := h
  rw [Thin, ← Fintype.card_congr e]
  refine ⟨d, hd, G, f, hG, fun g => (M g).submatrix e.symm id,
    fun g => c g ∘ e.symm, fun i => ?_⟩
  obtain ⟨g, z, eq⟩ := hw i
  exact ⟨g, z, congrArg (fun f : T → ℂ => f ∘ e.symm) eq⟩

end OAI.NumberTheory.Transcendence.Compiler.Samples
end
end
end
