import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part013Grid
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Conjectures.Goldbach.OaiDec12B12AlgebraicindependentLogarithms.Projections

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Shared.LogCard
section

/-!
# Natural logarithm of a finite cardinality

Used to track dimensions and capacities in large circuits.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

/-- Natural logarithm of a finite cardinality; returns zero on empty or infinite types. -/
def logCard (α : Type*) : ℝ := Real.log (Nat.card α)

variable (α β : Type*)

theorem logCard_nonneg : 0 ≤ logCard α := Real.log_natCast_nonneg _

theorem logCard_pos [Nontrivial α] [Finite α] : 0 < logCard α := by
  let := Fintype.ofFinite α
  apply Real.log_pos
  rw [Nat.card_eq_fintype_card]
  exact_mod_cast Fintype.one_lt_card

theorem exp_logCard [Nonempty α] [Finite α] : Real.exp (logCard α) = Nat.card α :=
  Real.exp_log (Nat.cast_pos.mpr Nat.card_pos)

theorem card_le_exp_logCard : (Nat.card α : ℝ) ≤ Real.exp (logCard α) := by
  rcases Nat.eq_zero_or_pos (Nat.card α) with h | h
  · rw [h, Nat.cast_zero]
    exact (Real.exp_pos _).le
  · exact (Real.exp_log (Nat.cast_pos.mpr h)).symm.le

variable {α β}

theorem logCard_congr (e : α ≃ β) : logCard α = logCard β := by
  simp only [logCard, Nat.card_congr e]

theorem logCard_le_logCard (h : Nat.card α ≤ Nat.card β) : logCard α ≤ logCard β := by
  rcases Nat.eq_zero_or_pos (Nat.card α) with hz | hp
  · simp only [logCard, hz, Nat.cast_zero, Real.log_zero]
    exact logCard_nonneg β
  · exact Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr h)

theorem logCard_le_of_injective [Finite β] {f : α → β} (hf : Function.Injective f) :
    logCard α ≤ logCard β :=
  logCard_le_logCard (Nat.card_le_card_of_injective _ hf)

theorem logCard_le_of_surjective [Finite α] {f : α → β} (hf : Function.Surjective f) :
    logCard β ≤ logCard α :=
  logCard_le_logCard (Nat.card_le_card_of_surjective _ hf)

theorem logCard_le_iff_le_exp [Nonempty α] [Finite α] {x : ℝ} :
    logCard α ≤ x ↔ (Nat.card α : ℝ) ≤ Real.exp x :=
  Real.log_le_iff_le_exp (Nat.cast_pos.mpr Nat.card_pos)

theorem le_logCard_iff_exp_le [Nonempty α] [Finite α] {x : ℝ} :
    x ≤ logCard α ↔ Real.exp x ≤ (Nat.card α : ℝ) :=
  Real.le_log_iff_exp_le (Nat.cast_pos.mpr Nat.card_pos)

theorem logCard_fin (n : ℕ) : logCard (Fin n) = Real.log n := by
  rw [logCard, Nat.card_fin]

theorem logCard_zmod (n : ℕ) : logCard (ZMod n) = Real.log n := by
  rw [logCard, Nat.card_zmod]

theorem logCard_punit : logCard PUnit = 0 := by simp [logCard]

theorem logCard_unit : logCard Unit = 0 := logCard_punit

variable (α β)

theorem logCard_prod [Nonempty α] [Finite α] [Nonempty β] [Finite β] :
    logCard (α × β) = logCard α + logCard β := by
  unfold logCard
  rw [Nat.card_prod, Nat.cast_mul]
  exact Real.log_mul (Nat.cast_pos.mpr Nat.card_pos).ne' (Nat.cast_pos.mpr Nat.card_pos).ne'

theorem logCard_fun [Finite α] :
    logCard (α → β) = Nat.card α * logCard β := by
  rw [logCard, Nat.card_fun, Nat.cast_pow, Real.log_pow]
  rfl

theorem logCard_pi {ι : Type*} [Fintype ι] (A : ι → Type*)
    [∀ i, Nonempty (A i)] [∀ i, Finite (A i)] :
    logCard ((i : ι) → A i) = ∑ i, logCard (A i) := by
  unfold logCard
  rw [Nat.card_pi, Nat.cast_prod]
  exact Real.log_prod fun _ _ => (Nat.cast_pos.mpr Nat.card_pos).ne'

theorem logCard_eq_log_fintype_card [Fintype α] :
    logCard α = Real.log (Fintype.card α) := by
  rw [logCard, Nat.card_eq_fintype_card]

end OAI.NumberTheory.Transcendence

end
end
end

-- OAI.NumberTheory.Transcendence.Exponential.Braid.Mask
section

/-!
# Mask interface for exponential circuits (P3/P4)

This shared interface abstracts the two-stage read restrictions used to obtain
an embedding-local price drop in P4, §§12–14. A label splits (up to tiny padding)
into controllers (`c`, `d`) and followers (`E`, `F`). The first phase A may read
the followers, each translated by the corresponding mask `μ` or `ν` depending
on slot and controllers (both controllers for `F`, just `c` for `E`). The
second phase B may read `c` and the untranslated `E`.

We allow arbitrary masks and no exceptions (a simplification in applications).
To handle wraps, the pricing argument internally adds catalysts.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Braid

/-- Digits in pairs, for a follower step via a chord and a detour wire. -/
abbrev Digs (n e : ℕ) := Fin e → ZMod n × ZMod n

theorem logCard_digs (n e : ℕ) [NeZero n] :
    logCard (Digs n e) = e * (2 * Real.log n) := by
  rw [logCard_fun, Nat.card_fin, logCard_prod, logCard_zmod, two_mul]

/-- Read restriction data for labels `I`, slots `K`. -/
structure Mask (n : ℕ) (I K : Type) where
  C : Type
  D : Type
  [finC : Fintype C]
  [finD : Fintype D]
  [neC : Nonempty C]
  [neD : Nonempty D]
  e : ℕ
  f : ℕ
  c : I → C
  d : I → D
  E : I → Digs n e
  F : I → Digs n f
  μ : K → C → Digs n e
  ν : K → C → D → Digs n f
  inj : Function.Injective (fun i => (c i, d i, E i, F i))

instance fieldbexp1p0 : OAI.expProjectionType (@Mask.finC) := @Mask.finC
instance fieldbexp1p1 : OAI.expProjectionType (@Mask.finD) := @Mask.finD
instance fieldbexp1p2 : OAI.expProjectionType (@Mask.neC) := @Mask.neC
instance fieldbexp1p3 : OAI.expProjectionType (@Mask.neD) := @Mask.neD

namespace Mask

variable {n : ℕ} {I K : Type} (L : Mask n I K)

/-- First phase read, controlled by slot. -/
def front (k : K) (i : I) : Digs n L.e × Digs n L.f :=
  (L.E i + L.μ k (L.c i), L.F i + L.ν k (L.c i) (L.d i))

/-- Second phase read. -/
def back (i : I) : L.C × Digs n L.e :=
  (L.c i, L.E i)

/-- Capacity conditions; A payload `a`, total payload `N` (both in nats). -/
structure Valid (s : ℕ) (a N : ℝ) : Prop where
  padding : logCard L.C + logCard L.D + logCard (Digs n L.e) + logCard (Digs n L.f)
    ≤ logCard I + (s : ℝ) ^ (-30 : ℤ)
  budget : logCard (Digs n L.e) + logCard (Digs n L.f) ≤ a + N / (s : ℝ)^30
  saving : N / (s : ℝ)^2 ≤ logCard L.D

end Mask

end OAI.NumberTheory.Transcendence.Exponential.Braid

end
end
end

-- OAI.NumberTheory.Transcendence.Exponential.Braid.Clean
section

/-!
# Clean approximations for exponential circuits

Abstraction of P4 §13's clean seams in a simplified regime: a pair of
gates, approximated up to low rank and tiny error by *clean* operators
after gauge change. Unlike the deeper circuits considered in the manuscript,
we work at the level of the composite gate of each phase (available here
thanks to simplifications of probes, island locations, and readout).

Clean states are indexed by:

* a label `I` read subject to a `Mask`;
* a small workspace `M` with slot taking values in `K`;
* a large spine `Z`, communicating through a small port `P`.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Braid

open MatrixApprox

open scoped Classical in
/-- Port decomposition of a sharp gate. The label and slot are preserved;
at a given slot, dependence on the label is only via its read.
(Instantiate with a constant slot function if allowing all transitions in `M`.) -/
def Ported {X I M Z K R : Type}
    (slot : M → K) (read : K → I → R) (b : ℝ)
    (g : X → Matrix (I × M × Z) (I × M × Z) ℂ) : Prop :=
  ∃ (P : Type) (_ : Fintype P) (_ : Nonempty P), logCard P ≤ b ∧
  ∃ (U : P → X → R → Matrix M M ℂ) (V : P → Matrix Z Z ℂ),
    ∀ x i' m' z' i m z, g x (i', m', z') (i, m, z) =
      if i' = i ∧ slot m' = slot m then
        ∑ p, U p x (read (slot m) i) m' m * V p z' z
      else 0

/-- Nearness of both gates to a clean pair in compatible gauges. A payload `a`,
total payload `N`, absolute rank `r`, log error `h`; payload measured in nats. -/
def CleanNear (s n : ℕ) (a N r h : ℝ)
    {S X Y : Type} [Fintype S] (ga : X → Matrix S S ℂ) (gb : Y → Matrix S S ℂ) : Prop :=
  ∃ (I M Z K : Type) (_ : Fintype I) (_ : Fintype M) (_ : Fintype Z)
      (slot : M → K) (L : Mask n I K),
    logCard I ≤ N * (1 + (s : ℝ) ^ (-30 : ℤ)) ∧
    logCard M ≤ N / (s : ℝ)^30 ∧
    L.Valid s a N ∧
    ∃ (A : X → Matrix (I × M × Z) (I × M × Z) ℂ)
      (B : Y → Matrix (I × M × Z) (I × M × Z) ℂ)
      (g₀ g₁ g₂ : Coord (I × M × Z) S ℂ),
      Ported slot L.front (√N / (s : ℝ)^30) A ∧
      Ported (fun _ => ()) (fun _ => L.back) (√N / (s : ℝ)^30) B ∧
      (∀ x, Near r h (ga x) (g₁.inv * A x * g₀.mat)) ∧
      (∀ y, Near r h (gb y) (g₂.inv * B y * g₁.mat))

end OAI.NumberTheory.Transcendence.Exponential.Braid

end
end
end
