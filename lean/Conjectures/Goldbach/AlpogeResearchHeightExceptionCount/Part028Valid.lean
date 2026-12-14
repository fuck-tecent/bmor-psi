import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.FrameTypes
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part026Packet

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

instance fieldvojpack29p0 : OAI.linearFormFieldType (@Mask.finC) := @Mask.finC
instance fieldvojpack29p1 : OAI.linearFormFieldType (@Mask.finD) := @Mask.finD
instance fieldvojpack29p2 : OAI.linearFormFieldType (@Mask.neC) := @Mask.neC
instance fieldvojpack29p3 : OAI.linearFormFieldType (@Mask.neD) := @Mask.neD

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

-- OAI.NumberTheory.Transcendence.Exponential.Probe.Valid
section

/-!
# Numerical conditions and masks on displacement boards

Logs are natural. `Board.Valid` uses only bounds needed downstream (plus convenience
bounds). `Board.Masked` is the saving certificate expected at sufficiently many
Galois places.

Scales: `s` the main (very slow) precision parameter, `b` an envelope dominating
structural costs. Both precede the inner transcendence scale.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Probe.Board

variable (B : Board)

def payloadA : ℝ := logCard B.PayloadA
def payloadB : ℝ := logCard B.PayloadB
def N : ℝ := B.payloadA + B.payloadB

/-- Finite mask restriction: the reads factor through front/back data. Note that
all back reads at all slots factor through *the same* data. -/
def Masked (pad : B.Pad) : Prop :=
  ∃ C : Braid.Mask B.n B.Sig B.Slot, C.Valid B.s B.payloadA B.N ∧
    (∀ k z z', C.front k z = C.front k z' →
      B.reads pad none k z = B.reads pad none k z') ∧
    (∀ i k z z', C.back z = C.back z' →
      B.reads pad (some i) k z = B.reads pad (some i) k z')

structure Valid : Prop where
  s_low : 2 ≤ B.s
  b_low : B.s ^ 100000000 ≤ B.b
  L_eq : B.L = B.s ^ 100000000
  r_eq : B.r = 2 * B.b ^ 10000
  c_eq : B.c = B.b ^ 500
  stride_low : 10 ^ 1000 ≤ B.stride
  stride_high : B.stride ≤ B.b
  ib_le : B.ib ≤ B.s
  n_low : (B.b : ℝ) ^ 100 ≤ Real.log B.n
  n_high : Real.log B.n ≤ (B.b : ℝ) ^ 101
  m_dvd : B.m ∣ B.n
  m_low : 2 ≤ B.m
  m_lt_U : B.m < B.U
  U_lt_n : B.U < B.n
  m_gap : Real.log B.n - Real.log B.m ≤ (B.b : ℝ) ^ 60
  U_gap : (B.b : ℝ) ^ 50 ≤ Real.log B.n - Real.log B.U
  m_U_gap : (B.b : ℝ) ^ 50 ≤ Real.log B.U - Real.log B.m
  card_W : Nat.card B.W ≤ B.b
  card_M : Nat.card B.M ≤ B.b
  card_I (i : B.Island) : Nat.card (B.I i) ≤ B.b
  T_le (i k w j) : |(B.T i k w j : ℝ)| ≤ Real.exp B.b
  N_pos : 0 < B.N
  N_s : (B.s : ℝ) ^ 100000000 ≤ B.N
  N_low : (B.r : ℝ) * B.c * (B.b : ℝ) ^ 99 ≤ B.N
  N_high : B.N ≤ (B.b : ℝ) ^ 10610
  log_N : Real.log B.N ≤ Real.log B.n / (B.s : ℝ) ^ 30
  logCard_sig : logCard B.Sig ≤ B.N * (1 + (B.s : ℝ) ^ (-30 : ℤ))
  U_tiny : ((Nat.card B.Ia : ℝ) + Nat.card B.Ib) * B.U / B.n ≤
    (B.s : ℝ) ^ (-3000000 : ℤ)
  m_tiny : ((Nat.card B.Ia : ℝ) + Nat.card B.Ib) * B.m / B.U ≤
    (B.s : ℝ) ^ (-100 : ℤ)
  log_U : Real.log B.U ≤ 2 * Real.log B.m

end OAI.NumberTheory.Transcendence.Exponential.Probe.Board

end
end
end
