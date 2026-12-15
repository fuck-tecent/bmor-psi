import Conjectures.Erdos.Oai14Beal.NumericsPart01
import Conjectures.Erdos.Oai14Beal.EisensteinPart01
import Conjectures.Erdos.Oai14Beal.JetsPart01
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Tactic.LinearCombination

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, expand tactics and check certificates.
-/
open OAI.NumberTheory.Beal.Numerics

/- OAI/NumberTheory/Beal/Cyclic/Cover.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic

scoped instance (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

inductive Shape
  | square
  | hex
  deriving DecidableEq

namespace Shape

def n : Shape → ℕ
  | .square => 2
  | .hex => 3

def e : Shape → ℕ
  | .square => 0
  | .hex => 1

def Root (s : Shape) {K : Type*} [Field K] (w : K) : Prop :=
  w^2 + (s.e : K) * w + 1 = 0

def row (s : Shape) {K : Type*} [Field K] (w z : K) : Fin 2 → K :=
  ![1 - z, w - (-w - s.e)*z]

def delta (s : Shape) : ℝ :=
  Real.log (Real.sqrt (4 - (s.e : ℝ)^2))

def weightLog : Shape → (short : Bool) → ℝ
  | .square, true => 0
  | .square, false => Real.log 2 / 2
  | .hex, true => Real.log (4/3) / 4
  | .hex, false => Real.log 12 / 4

end Shape

end OAI.NumberTheory.Beal.Cyclic

end
end
end

/- OAI/NumberTheory/Beal/Cyclic/Global.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic

open Real

abbrev Qbar := AlgebraicClosure ℚ

def primeSum (g : Nat.Primes → ℝ) : ℝ :=
  ∑ᶠ p : Nat.Primes, g p * log p.val

def budget (q : ℝ) : ℝ :=
  2 * log q + 2 * (q / (q-1) * log q - log (q-1)) - 4.83

abbrev LocalPred :=
  Shape → (p : Nat.Primes) → ℝ → PadicAlgCl p.val → ℝ → Prop

def inverseStable (w : Qbar) (R : Finset Qbar) : Prop :=
  ∀ t ∈ R, ∀ σ : Qbar →+* Qbar,
    (σ w = w → σ t ∈ R) ∧ (σ w ≠ w → (σ t)⁻¹ ∈ R)

def padVal {p : ℕ} [Fact p.Prime] (x : PadicAlgCl p) : ℝ :=
  -log ‖x‖ / log p

def Shape.padMin (s : Shape) {p : ℕ} [Fact p.Prime] (a b : PadicAlgCl p) : ℝ :=
  2 / s.n * min (padVal a) (padVal b)

def Global (Local : LocalPred) : Prop :=
  ∀ (s : Shape) (w : Qbar) (R : Finset Qbar)
    {ι : Type} [Fintype ι] [Nonempty ι]
    (a b : ι → Qbar) (q A : ℝ) (g cap : Nat.Primes → ℝ),
    s.Root w →
    inverseStable w R →
    (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) →
    (∀ i, a i / b i ∈ R) →
    1 < q →
    g.HasFiniteSupport → cap.HasFiniteSupport →
    (∀ i (σ : Qbar →+* ℂ),
      log (‖σ (a i)‖ ^ ((2:ℝ)/s.n) + ‖σ (b i)‖ ^ ((2:ℝ)/s.n)) ≤ A) →
    (∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ d : ι → ℝ,
        (∀ i, Local s p q (σ (a i) / σ (b i)) (d i) ∧
          s.padMin (σ (a i)) (σ (b i)) ≤ cap p) ∧
        Fintype.card ι * g p ≤
          ∑ i, (d i + s.padMin (σ (a i)) (σ (b i)))) →

    9 + primeSum cap ≤ A →
    primeSum g ≤
      A + s.delta + max 0 (log ((s.n : ℝ) * R.card / 2) + budget q)

end OAI.NumberTheory.Beal.Cyclic

end
end
end

/- OAI/NumberTheory/Beal/Cyclic/Shape.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic.Shape

variable (s : Shape) {K L : Type*} [Field K] [Field L]

lemma n_prime : s.n.Prime := by cases s <;> unfold n <;> decide

lemma n_pos : 0 < s.n := s.n_prime.pos

lemma map_row (σ : K →+* L) (w z : K) (i : Fin 2) :
    σ (s.row w z i) = s.row (σ w) (σ z) i := by
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;> simp [row]

lemma exists_root (K : Type*) [Field K] [CharZero K] [IsAlgClosed K] :
    ∃ w : K, s.Root w := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq ((s.e:K)^2 - 4) (show 0 < 2 by decide)
  exact ⟨(d - s.e)/2, by unfold Root; linear_combination hd / 4⟩

lemma no_real_root (w : ℝ) : ¬ s.Root w := by
  cases s <;> simp [Root, e] <;> nlinarith [sq_nonneg (w + 1/2)]

namespace Root

variable {s} {w z : K}

lemma map (h : s.Root w) (σ : K →+* L) : s.Root (σ w) := by
  simpa [Root] using congrArg σ h

lemma cases (h : s.Root w) (hz : s.Root z) : z = w ∨ z = -w - s.e := by
  rw [← sub_eq_zero (a := z), ← sub_eq_zero (a := z) (b := -w - _), ← mul_eq_zero]
  unfold Root at *
  linear_combination hz - h

lemma mul (h : s.Root w) : w * (-w - s.e) = 1 := by
  unfold Root at *
  linear_combination -h

lemma inv (h : s.Root w) : w⁻¹ = -w - s.e := inv_eq_of_mul_eq_one_right h.mul

lemma ne_zero (h : s.Root w) : w ≠ 0 := by rintro rfl; simp [Root] at h

open scoped ComplexConjugate

lemma conj_ne {w : ℂ} (h : s.Root w) : conj w ≠ w := by
  intro he
  obtain ⟨x, rfl⟩ := Complex.conj_eq_iff_real.mp he
  apply s.no_real_root x
  unfold Root at *
  exact_mod_cast h

lemma conjValue {w : ℂ} (h : s.Root w) : conj w = -w - s.e :=
  (h.cases (h.map (starRingEnd ℂ))).resolve_left h.conj_ne

lemma norm {w : ℂ} (h : s.Root w) : ‖w‖ = 1 := by
  have hh := congrArg (‖·‖) h.mul
  rw [← h.conjValue, norm_mul, norm_one, Complex.norm_conj] at hh
  nlinarith [norm_nonneg w]

end Root
end OAI.NumberTheory.Beal.Cyclic.Shape

end
end
end

/- OAI/NumberTheory/Beal/Cyclic/DegreeSix.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic

open Real

inductive ShortWeight : ℕ → ℝ → Prop where
  | four : ShortWeight 4 0.22362
  | five : ShortWeight 5 0.25609
  | seven : ShortWeight 7 0.28297
  | eleven : ShortWeight 11 0.29906

inductive LongWeight : ℕ → ℝ → Prop where
  | four : LongWeight 4 0.08986
  | five : LongWeight 5 0.11453
  | seven : LongWeight 7 0.13496
  | eleven : LongWeight 11 0.14718

structure DegreeSix : Prop where
  bound {A J C a b : ℕ} {i j : ℝ} :
    PrimitiveSum A J C → ShortWeight a i → LongWeight b j →
    Full a A → Full b J → Full 3 C →
    i * log A + j * log J ≤ max (logHt A J C / 3) 10 + 2.333

end OAI.NumberTheory.Beal.Cyclic

end
end
end

/- OAI/NumberTheory/Beal/Cyclic/RationalBounds.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic

open Real

structure RationalBounds : Prop where
  c4_lt {T U V : ℕ} :
    PrimitiveSum T U V → Full 4 T → Full 4 U → Full 4 V →
    max T (max U V) < 2^74
  c6 {T U V : ℕ} :
    PrimitiveSum T U V → Full 3 T → Full 5 U → Full 6 V →
    0.40026 * log T ≤
      log ((U : ℝ) ^ ((1:ℝ)/3) + (V : ℝ) ^ ((1:ℝ)/3)) + 3.002 + log U / 30

  c3_lt {T U V : ℕ} :
    PrimitiveSum T U V → Full 7 T → Full 3 U → Full 3 V →
    max U V ≤ 2*T → max T (max U V) < 2^112

end OAI.NumberTheory.Beal.Cyclic

end
end
end

/- OAI/NumberTheory/Beal/Cyclic/Local.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real

def wild (s : Shape) (p : ℕ) : ℝ := if p = s.n then 1 else 0

def vd (s : Shape) (p : ℕ) : ℝ :=
  match s with
  | .square => s.wild p
  | .hex => s.wild p / 2

def vf (s : Shape) (p : ℕ) (short : Bool) : ℝ :=
  if short then s.vd p else if s = .square then s.vd p / 2 else 0

def depth (s : Shape) (p : ℕ) (short : Bool) (m : ℝ) : ℝ :=
  m - s.wild p + s.vd p - 2 * s.vf p short

def ε {R : Type*} [One R] [Neg R] (short : Bool) : R :=
  if short then 1 else -1

def score (q σ c d : ℝ) : ℝ :=
  2 * (exp (-σ / 2) * sqrt q * sqrt (d * (2*c - d)) - c) / (q - 1)

inductive Local (s : Shape) (p : Nat.Primes) (q : ℝ) (x : PadicAlgCl p.val) (gain : ℝ) : Prop where
  | inactive {m D : ℝ} (h : JExact x m (m - D)) (hD : 0 ≤ D)
      (hg : gain ≤ min (-s.vd p.val)
        (s.vd p.val - s.wild p.val - D + |m|/s.n))
  | active (short : Bool) {m : ℝ} (c d : ℝ)
      (h : JBound (x - ε short) m (m - 1))
      (hm : s.vd p.val < m - s.wild p.val)
      (hc : c ≤ s.depth p.val short m)
      (hd : d ≤ s.depth p.val short m - 1)
      (hd0 : 0 ≤ d)
      (hdc : d ≤ c)
      (hg : gain ≤ 2 * s.vf p.val short + score q (s.weightLog short) c d)
  | light (short : Bool) {m : ℝ}
      (h : JBound (x - ε short) m (m - 1))
      (hm : s.vd p.val < m - s.wild p.val)
      (hg : gain ≤ 2 * s.vf p.val short + min 0 (s.depth p.val short m - 1))

theorem Local.mono {s : Shape} {p : Nat.Primes} {q : ℝ} {x : PadicAlgCl p.val} {g g' : ℝ}
    (h : Local s p q x g) (hle : g' ≤ g) : Local s p q x g' := by
  cases h with
  | inactive h hd hg => exact .inactive h hd (hle.trans hg)
  | active b c d h hm hc hd hd₀ hdc hg =>
      exact .active b c d h hm hc hd hd₀ hdc (hle.trans hg)
  | light b h hm hg => exact .light b h hm (hle.trans hg)

end OAI.NumberTheory.Beal.Cyclic.Shape

end
end
end

/- OAI/NumberTheory/Beal/Cyclic/PrimeSum.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic

open Real Function

structure HasPrimeSum (f : Nat.Primes → ℝ) (x : ℝ) : Prop where
  fin : f.HasFiniteSupport
  eq : primeSum f = x

namespace HasPrimeSum

variable {f g : Nat.Primes → ℝ} {x y : ℝ}

lemma congr (h : HasPrimeSum f x) (eq : ∀ p, f p = g p) : HasPrimeSum g x :=
  funext eq ▸ h

lemma zero : HasPrimeSum (fun _ => 0) 0 :=
  ⟨hasFiniteSupport_zero, by simp [primeSum]⟩

lemma add (h : HasPrimeSum f x) (k : HasPrimeSum g y) :
    HasPrimeSum (fun p => f p + g p) (x + y) := by
  refine ⟨h.fin.add k.fin, ?_⟩
  rw [← h.eq, ← k.eq]
  simp only [primeSum, add_mul]
  exact finsum_add_distrib (h.fin.mul_left _) (k.fin.mul_left _)

lemma neg (h : HasPrimeSum f x) : HasPrimeSum (fun p => -f p) (-x) := by
  refine ⟨h.fin.neg, ?_⟩
  rw [← h.eq]
  simp only [primeSum, neg_mul, finsum_neg_distrib]

lemma sub (h : HasPrimeSum f x) (k : HasPrimeSum g y) :
    HasPrimeSum (fun p => f p - g p) (x - y) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

lemma const_mul (r : ℝ) (h : HasPrimeSum f x) :
    HasPrimeSum (fun p => r * f p) (r * x) := by
  refine ⟨h.fin.mul_right (fun _ => r), ?_⟩
  rw [← h.eq]
  simp only [primeSum, mul_assoc, ← mul_finsum]

lemma div_const (h : HasPrimeSum f x) (r : ℝ) :
    HasPrimeSum (fun p => f p / r) (x / r) := by
  simpa only [div_eq_inv_mul] using h.const_mul r⁻¹

lemma factorization (n : ℕ) :
    HasPrimeSum (fun p => (n.factorization p.val : ℝ)) (log n) := by
  constructor
  · exact (n.factorization.hasFiniteSupport.comp (g := fun a : ℕ => (a : ℝ)) (by simp))
      |>.comp_of_injective (g := fun p : Nat.Primes => p.val) Subtype.val_injective
  · rw [log_nat_eq_sum_factorization]
    refine (finsum_subtype_eq_finsum_cond (f := fun p => (n.factorization p : ℝ) * log p)
      Nat.Prime).trans (finsum_cond_eq_sum_of_cond_iff _ ?_)
    intro p hp
    have ne : n.factorization p ≠ 0 := by intro h; simp [h] at hp
    exact iff_of_true (by by_contra h; exact ne (Nat.factorization_eq_zero_of_not_prime n h))
      (Finsupp.mem_support_iff.mpr ne)

lemma single {p : ℕ} (hp : p.Prime) (x : ℝ) :
    HasPrimeSum (fun q => if q.val = p then x else 0) (x * log p) := by
  let r : Nat.Primes := ⟨p, hp⟩
  have ne (q : Nat.Primes) (h : q ≠ r) : q.val ≠ p := fun e => h (Subtype.ext e)
  constructor
  · refine (Set.finite_singleton r).subset ?_
    intro q h
    by_contra e
    exact h (ite_eq_right (ne q (by simpa using e)))
  · rw [primeSum, finsum_eq_single _ r]
    · simp [r]
    · exact fun q h => by simp [ne q h]

lemma one {p : ℕ} (hp : p.Prime) :
    HasPrimeSum (fun q => if q.val = p then 1 else 0) (log p) := by
  simpa only [one_mul] using single hp 1

lemma two : HasPrimeSum (fun q => if q.val = 2 then 1 else 0) (log 2) := by
  simpa only [Nat.cast_ofNat] using one Nat.prime_two

lemma three : HasPrimeSum (fun q => if q.val = 3 then 1 else 0) (log 3) := by
  simpa only [Nat.cast_ofNat] using one Nat.prime_three

end HasPrimeSum

variable {p : ℕ} [hp : Fact p.Prime] {x : PadicAlgCl p} {c d : ℝ}

lemma VExact.padVal (h : VExact p x c) : padVal x = c := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  rw [Cyclic.padVal, h, log_rpow (by linarith), neg_mul, neg_neg,
      mul_div_cancel_right₀ _ (log_pos hp').ne']

lemma JExact.padVal (h : JExact x c d) : padVal x = c := VExact.padVal h.val

lemma vExact_padVal (hx : x ≠ 0) : VExact p x (padVal x) := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  rw [VExact, padVal, neg_div, neg_neg, rpow_def_of_pos (by linarith),
    mul_div_cancel₀ _ (log_pos hp').ne', exp_log (norm_pos_iff.mpr hx)]

end OAI.NumberTheory.Beal.Cyclic

namespace OAI.NumberTheory.Beal.VExact
export OAI.NumberTheory.Beal.Cyclic.VExact (padVal)
end OAI.NumberTheory.Beal.VExact

namespace OAI.NumberTheory.Beal.JExact
export OAI.NumberTheory.Beal.Cyclic.JExact (padVal)
end OAI.NumberTheory.Beal.JExact

end
end
end

/- OAI/NumberTheory/Beal/Cyclic/Score.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Real

theorem score_scale (q σ c d : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    score q σ (t*c) (t*d) = t * score q σ c d := by
  unfold score
  rw [show t*d * (2*(t*c)-t*d) = t^2 * (d * (2*c-d)) by ring,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  ring

theorem score_scale_one (q σ d : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    score q σ t (t*d) = t * score q σ 1 d := by
  simpa using score_scale q σ 1 d ht

theorem Local.scaled {s : Shape} {p : Nat.Primes} {q : ℝ} {x : PadicAlgCl p.val} {gain : ℝ}
    (short : Bool) {m : ℝ} (t d j : ℝ)
    (h : JBound (x - ε short) m (m - 1))
    (hm : s.vd p.val < m - s.wild p.val)
    (ht : 0 ≤ t) (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hc : t ≤ s.depth p.val short m)
    (hd : t*d ≤ s.depth p.val short m - 1)
    (hj : j ≤ score q (s.weightLog short) 1 d)
    (hg : gain ≤ 2 * s.vf p.val short + t * j) :
    Local s p q x gain := by
  apply Local.active short t (t*d) h hm hc hd (by positivity) (mul_le_of_le_one_right ht hd1)
  rw [score_scale_one _ _ _ ht]
  exact hg.trans (by gcongr)

end OAI.NumberTheory.Beal.Cyclic.Shape

end
end
end

/- OAI/NumberTheory/Beal/Cyclic/DegreeSixBound.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic

open Shape Real

namespace DegreeSix

variable {A J C a b : ℕ} {i j : ℝ} {p : Nat.Primes}

def w (p : Nat.Primes) : ℝ := if p.val = 2 then 1 else 0
def cap (p : Nat.Primes) := 2 / 3 * w p

lemma two (p : Nat.Primes) : VExact p.val ((2:ℕ) : PadicAlgCl p.val) (w p) :=
  VExact.prime Nat.prime_two

lemma w_bounds (p : Nat.Primes) : 0 ≤ w p ∧ w p ≤ 1 := by
  unfold w; split <;> norm_num

lemma wild_hex (p : Nat.Primes) : hex.wild p.val = 2 * hex.vd p.val := by
  rw [vd]; ring

def Rate (s : Bool) (M i : ℝ) : Prop :=
  4 ≤ M ∧ 2*i ≤ 1 - 2/M ∧ 2*i ≤ score 4 (hex.weightLog s) 1 (1 - 2/M)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma short (h : ShortWeight a i) : Rate true a i := by
  cases h <;> simp only [Rate, score, weightLog]
  · exact ⟨(P.le (P.natCast 4) (P.natCast 4) rfl),
      (P.le (P.mul (P.natCast 2) (P.sci 22362 true 5)) (P.sub P.one (P.div (P.natCast 2) (P.natCast 4) rfl)) rfl),
      (P.le (P.mul (P.natCast 2) (P.sci 22362 true 5)) (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.div (P.natCast 4) (P.natCast 3) rfl) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨339635044167191787579,1180591620717411303424⟩,⟨339635044167191787580,1180591620717411303424⟩⟩ rfl) (P.natCast 4) rfl)) (P.natCast 2) rfl) 72 5986310706507378352962293074805895248510699696029695 rfl) (P.sqrt (P.natCast 4) ⟨⟨2535301200456458802993406410752,1267650600228229401496703205376⟩,⟨2535301200456458802993406410752,1267650600228229401496703205376⟩⟩ rfl)) (P.sqrt (P.mul (P.sub P.one (P.div (P.natCast 2) (P.natCast 4) rfl)) (P.sub (P.mul (P.natCast 2) P.one) (P.sub P.one (P.div (P.natCast 2) (P.natCast 4) rfl)))) ⟨⟨1097817622920238380819884895107,1267650600228229401496703205376⟩,⟨1097817622920238380819884895108,1267650600228229401496703205376⟩⟩ rfl)) P.one)) (P.sub (P.natCast 4) P.one) rfl) rfl)⟩
  · exact ⟨(P.le (P.natCast 4) (P.natCast 5) rfl),
      (P.le (P.mul (P.natCast 2) (P.sci 25609 true 5)) (P.sub P.one (P.div (P.natCast 2) (P.natCast 5) rfl)) rfl),
      (P.le (P.mul (P.natCast 2) (P.sci 25609 true 5)) (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.div (P.natCast 4) (P.natCast 3) rfl) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨339635044167191787579,1180591620717411303424⟩,⟨339635044167191787580,1180591620717411303424⟩⟩ rfl) (P.natCast 4) rfl)) (P.natCast 2) rfl) 72 5986310706507378352962293074805895248510699696029695 rfl) (P.sqrt (P.natCast 4) ⟨⟨2535301200456458802993406410752,1267650600228229401496703205376⟩,⟨2535301200456458802993406410752,1267650600228229401496703205376⟩⟩ rfl)) (P.sqrt (P.mul (P.sub P.one (P.div (P.natCast 2) (P.natCast 5) rfl)) (P.sub (P.mul (P.natCast 2) P.one) (P.sub P.one (P.div (P.natCast 2) (P.natCast 5) rfl)))) ⟨⟨1161820966060413213205690420135,1267650600228229401496703205376⟩,⟨1161820966060413213205690420136,1267650600228229401496703205376⟩⟩ rfl)) P.one)) (P.sub (P.natCast 4) P.one) rfl) rfl)⟩
  · exact ⟨(P.le (P.natCast 4) (P.natCast 7) rfl),
      (P.le (P.mul (P.natCast 2) (P.sci 28297 true 5)) (P.sub P.one (P.div (P.natCast 2) (P.natCast 7) rfl)) rfl),
      (P.le (P.mul (P.natCast 2) (P.sci 28297 true 5)) (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.div (P.natCast 4) (P.natCast 3) rfl) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨339635044167191787579,1180591620717411303424⟩,⟨339635044167191787580,1180591620717411303424⟩⟩ rfl) (P.natCast 4) rfl)) (P.natCast 2) rfl) 72 5986310706507378352962293074805895248510699696029695 rfl) (P.sqrt (P.natCast 4) ⟨⟨2535301200456458802993406410752,1267650600228229401496703205376⟩,⟨2535301200456458802993406410752,1267650600228229401496703205376⟩⟩ rfl)) (P.sqrt (P.mul (P.sub P.one (P.div (P.natCast 2) (P.natCast 7) rfl)) (P.sub (P.mul (P.natCast 2) P.one) (P.sub P.one (P.div (P.natCast 2) (P.natCast 7) rfl)))) ⟨⟨1214808391640884870601840339387,1267650600228229401496703205376⟩,⟨1214808391640884870601840339388,1267650600228229401496703205376⟩⟩ rfl)) P.one)) (P.sub (P.natCast 4) P.one) rfl) rfl)⟩
  · exact ⟨(P.le (P.natCast 4) (P.natCast 11) rfl),
      (P.le (P.mul (P.natCast 2) (P.sci 29906 true 5)) (P.sub P.one (P.div (P.natCast 2) (P.natCast 11) rfl)) rfl),
      (P.le (P.mul (P.natCast 2) (P.sci 29906 true 5)) (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.div (P.natCast 4) (P.natCast 3) rfl) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨339635044167191787579,1180591620717411303424⟩,⟨339635044167191787580,1180591620717411303424⟩⟩ rfl) (P.natCast 4) rfl)) (P.natCast 2) rfl) 72 5986310706507378352962293074805895248510699696029695 rfl) (P.sqrt (P.natCast 4) ⟨⟨2535301200456458802993406410752,1267650600228229401496703205376⟩,⟨2535301200456458802993406410752,1267650600228229401496703205376⟩⟩ rfl)) (P.sqrt (P.mul (P.sub P.one (P.div (P.natCast 2) (P.natCast 11) rfl)) (P.sub (P.mul (P.natCast 2) P.one) (P.sub P.one (P.div (P.natCast 2) (P.natCast 11) rfl)))) ⟨⟨1246521610498795667858448507368,1267650600228229401496703205376⟩,⟨1246521610498795667858448507369,1267650600228229401496703205376⟩⟩ rfl)) P.one)) (P.sub (P.natCast 4) P.one) rfl) rfl)⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma long (h : LongWeight b j) : Rate false b j := by
  cases h <;> simp only [Rate, score, weightLog]
  · exact ⟨(P.le (P.natCast 4) (P.natCast 4) rfl),
      (P.le (P.mul (P.natCast 2) (P.sci 8986 true 5)) (P.sub P.one (P.div (P.natCast 2) (P.natCast 4) rfl)) rfl),
      (P.le (P.mul (P.natCast 2) (P.sci 8986 true 5)) (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.natCast 12) 72 1532495540865888858358347027150309183618739122183602175 ⟨⟨2933659969004688061325,1180591620717411303424⟩,⟨2933659969004688061327,1180591620717411303424⟩⟩ rfl) (P.natCast 4) rfl)) (P.natCast 2) rfl) 72 5986310706507378352962293074805895248510699696029695 rfl) (P.sqrt (P.natCast 4) ⟨⟨2535301200456458802993406410752,1267650600228229401496703205376⟩,⟨2535301200456458802993406410752,1267650600228229401496703205376⟩⟩ rfl)) (P.sqrt (P.mul (P.sub P.one (P.div (P.natCast 2) (P.natCast 4) rfl)) (P.sub (P.mul (P.natCast 2) P.one) (P.sub P.one (P.div (P.natCast 2) (P.natCast 4) rfl)))) ⟨⟨1097817622920238380819884895107,1267650600228229401496703205376⟩,⟨1097817622920238380819884895108,1267650600228229401496703205376⟩⟩ rfl)) P.one)) (P.sub (P.natCast 4) P.one) rfl) rfl)⟩
  · exact ⟨(P.le (P.natCast 4) (P.natCast 5) rfl),
      (P.le (P.mul (P.natCast 2) (P.sci 11453 true 5)) (P.sub P.one (P.div (P.natCast 2) (P.natCast 5) rfl)) rfl),
      (P.le (P.mul (P.natCast 2) (P.sci 11453 true 5)) (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.natCast 12) 72 1532495540865888858358347027150309183618739122183602175 ⟨⟨2933659969004688061325,1180591620717411303424⟩,⟨2933659969004688061327,1180591620717411303424⟩⟩ rfl) (P.natCast 4) rfl)) (P.natCast 2) rfl) 72 5986310706507378352962293074805895248510699696029695 rfl) (P.sqrt (P.natCast 4) ⟨⟨2535301200456458802993406410752,1267650600228229401496703205376⟩,⟨2535301200456458802993406410752,1267650600228229401496703205376⟩⟩ rfl)) (P.sqrt (P.mul (P.sub P.one (P.div (P.natCast 2) (P.natCast 5) rfl)) (P.sub (P.mul (P.natCast 2) P.one) (P.sub P.one (P.div (P.natCast 2) (P.natCast 5) rfl)))) ⟨⟨1161820966060413213205690420135,1267650600228229401496703205376⟩,⟨1161820966060413213205690420136,1267650600228229401496703205376⟩⟩ rfl)) P.one)) (P.sub (P.natCast 4) P.one) rfl) rfl)⟩
  · exact ⟨(P.le (P.natCast 4) (P.natCast 7) rfl),
      (P.le (P.mul (P.natCast 2) (P.sci 13496 true 5)) (P.sub P.one (P.div (P.natCast 2) (P.natCast 7) rfl)) rfl),
      (P.le (P.mul (P.natCast 2) (P.sci 13496 true 5)) (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.natCast 12) 72 1532495540865888858358347027150309183618739122183602175 ⟨⟨2933659969004688061325,1180591620717411303424⟩,⟨2933659969004688061327,1180591620717411303424⟩⟩ rfl) (P.natCast 4) rfl)) (P.natCast 2) rfl) 72 5986310706507378352962293074805895248510699696029695 rfl) (P.sqrt (P.natCast 4) ⟨⟨2535301200456458802993406410752,1267650600228229401496703205376⟩,⟨2535301200456458802993406410752,1267650600228229401496703205376⟩⟩ rfl)) (P.sqrt (P.mul (P.sub P.one (P.div (P.natCast 2) (P.natCast 7) rfl)) (P.sub (P.mul (P.natCast 2) P.one) (P.sub P.one (P.div (P.natCast 2) (P.natCast 7) rfl)))) ⟨⟨1214808391640884870601840339387,1267650600228229401496703205376⟩,⟨1214808391640884870601840339388,1267650600228229401496703205376⟩⟩ rfl)) P.one)) (P.sub (P.natCast 4) P.one) rfl) rfl)⟩
  · exact ⟨(P.le (P.natCast 4) (P.natCast 11) rfl),
      (P.le (P.mul (P.natCast 2) (P.sci 14718 true 5)) (P.sub P.one (P.div (P.natCast 2) (P.natCast 11) rfl)) rfl),
      (P.le (P.mul (P.natCast 2) (P.sci 14718 true 5)) (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.natCast 12) 72 1532495540865888858358347027150309183618739122183602175 ⟨⟨2933659969004688061325,1180591620717411303424⟩,⟨2933659969004688061327,1180591620717411303424⟩⟩ rfl) (P.natCast 4) rfl)) (P.natCast 2) rfl) 72 5986310706507378352962293074805895248510699696029695 rfl) (P.sqrt (P.natCast 4) ⟨⟨2535301200456458802993406410752,1267650600228229401496703205376⟩,⟨2535301200456458802993406410752,1267650600228229401496703205376⟩⟩ rfl)) (P.sqrt (P.mul (P.sub P.one (P.div (P.natCast 2) (P.natCast 11) rfl)) (P.sub (P.mul (P.natCast 2) P.one) (P.sub P.one (P.div (P.natCast 2) (P.natCast 11) rfl)))) ⟨⟨1246521610498795667858448507368,1267650600228229401496703205376⟩,⟨1246521610498795667858448507369,1267650600228229401496703205376⟩⟩ rfl)) P.one)) (P.sub (P.natCast 4) P.one) rfl) rfl)⟩

def At (p : Nat.Primes) (r t : PadicAlgCl p.val) (g : ℝ) : Prop :=
  hex.Local p 4 (r/t) (g - hex.vd p.val - hex.padMin r t) ∧ hex.padMin r t ≤ cap p

variable {s : Bool} {m M : ℝ}

lemma active {r t : PadicAlgCl p.val} (hM : Rate s M i) (hm : M ≤ m)
    (h : JBound (r/t - ε s) (m/2) (m/2 - 1))
    (hr : VExact p.val r 0) (ht : VExact p.val t 0) :
    At p r t (i*m) := by
  rw [At, padMin, hr.padVal, ht.padVal, min_self, mul_zero, sub_zero]
  refine ⟨?_, mul_nonneg (by norm_num) (w_bounds p).1⟩
  let d := 1 - 2/M
  have ⟨M4, hi, score⟩ := hM
  change 2*i ≤ d at hi
  have M0 : 0 < M := by linarith
  have m0 : 0 ≤ m := by linarith
  have d0 : 0 < d := sub_pos.mpr ((div_lt_one M0).mpr (by linarith))
  have d1 : d ≤ 1 := sub_le_self _ (by positivity)
  have dt : m/2 * d ≤ m/2 - 1 := by
    dsimp [d]
    linear_combination (one_le_div M0).mpr hm
  have ha : hex.vd p.val < m/2 - hex.wild p.val := by
    rw [vd, wild]
    split <;> linarith
  let δ := hex.vd p.val + 2 * hex.vf p.val s
  have hδ : 0 ≤ δ := by
    cases s <;> simp [δ, vf, vd, wild] <;> split <;> norm_num
  have hd : hex.depth p.val s (m/2) = m/2 - δ := by
    rw [depth, wild_hex]; dsimp [δ]; ring
  rcases le_total (m/2 * d) δ with lt | ge
  · refine .light s h ha ?_
    rw [hd, add_min]
    apply le_min <;> dsimp [δ] at * <;> linarith [mul_le_mul_of_nonneg_right hi m0]
  · refine Local.scaled s (m/2 - δ/d) d (2*i) h ha (sub_nonneg.mpr ((div_le_iff₀ d0).mpr ge))
      d0.le d1 ?_ ?_ score ?_
    · rw [hd]
      gcongr
      exact (le_div_iff₀ d0).mpr (mul_le_of_le_one_right hδ d1)
    · rw [hd, sub_mul, div_mul_cancel₀ _ d0.ne']
      linarith
    · have hpay : δ/d * (2*i) ≤ δ :=
        (mul_le_mul_of_nonneg_left hi (by positivity)).trans (div_mul_cancel₀ _ d0.ne').le
      dsimp [δ] at *
      linear_combination hpay

lemma inactive {x y : PadicAlgCl p.val} {α β D : ℝ}
    (h : JExact (x/y) (α-β) (α-β-D))
    (hx : VExact p.val x α) (hy : VExact p.val y β) (hD : 0 ≤ D)
    (hcost : 3 * D ≤ α + β)
    (h₀ : 0 ≤ min α β) (h₁ : min α β ≤ w p) :
    At p x y 0 := by
  rw [At, padMin, hx.padVal, hy.padVal, cap, show (hex.n : ℝ) = 3 by norm_num [n]]
  refine ⟨.inactive h hD ?_, by gcongr⟩
  rw [wild_hex, show (hex.n : ℝ) = 3 by norm_num [n]]
  refine le_min (by linarith) ?_
  have : (α + β - |α - β|) / 2 ≤ min α β := by
    apply le_min <;> linarith [le_abs_self (α - β), neg_le_abs (α - β)]
  linarith

lemma at_C {x y : PadicAlgCl p.val} (hm : 3 ≤ m) (hc : JExact (y^2 - x^2) m (m-1))
    (hx : JExact x 0 (0-1)) :
    At p (y+x) (y-x) 0 := by
  have := w_bounds p
  rcases hc.peel_sq hx (show VExact p.val 2 (w p) from VExact.two) (by linarith)
      (by linarith) with ⟨hb, ha⟩ | ⟨ha, hb⟩ <;>
    apply inactive (ha.div_loss hb) ha.val hb.val (by norm_num) (by linarith)
        (le_min (by linarith) (by linarith))
  · exact min_le_left ..
  · exact min_le_right ..

variable {x y : PadicAlgCl p.val} {X Y : ℤ}

structure Input (p : Nat.Primes) (x : PadicAlgCl p.val) (m : ℝ) : Prop where
  nonneg : 0 ≤ m
  jet : JExact x (m/2) (max 0 (m/2 - 1) - w p)

lemma Input.bound (h : Input p x m) : JBound x 0 (-w p) :=
  h.jet.bound.mono (by linarith [h.nonneg]) (by linarith [le_max_left (0:ℝ) (m/2-1)])

lemma Input.two_div (h : Input p x m) (hy : JExact y 0 (-w p)) :
    JBound (2*x/y) (m/2) (max 0 (m/2 - 1)) := by
  have h₂ := ((JBound.natCast (p:=p.val) 2).exact (two p))
  rw [Nat.cast_ofNat] at h₂
  have hm : max (0:ℝ) (m/2 - 1) ≤ m/2 := max_le (by linarith [h.nonneg]) (by linarith)
  apply ((h₂.mul h.jet).div hy).bound.mono (by linarith [w_bounds p])
  simp only [neg_zero, zero_add]
  exact le_min (by linarith) (le_min (by linarith) (by linarith))

lemma int_exact (p : Nat.Primes) (hx : X.natAbs = A) (ha : 0 < A) :
    JExact (X : PadicAlgCl p.val) (A.factorization p.val) ((A.factorization p.val : ℝ) - 1) := by
  rw [Nat.factorization_def _ p.property, ← hx]
  exact JExact.intCast (by omega)

lemma input (hx : X.natAbs = A) (ha : 0 < A) (ha' : Full a A) (ha4 : (4:ℝ) ≤ a)
    (h : x^2 = X) :
    Input p x (A.factorization p.val) := by
  refine ⟨by positivity, ?_⟩
  have hh := int_exact p hx ha
  rw [← h] at hh
  by_cases hp : p.val ∣ A
  · have : (a:ℝ) ≤ A.factorization p.val := by exact_mod_cast ha' _ p.property hp
    rw [max_eq_right (by linarith)]
    simpa only [Nat.cast_ofNat] using hh.of_pow (two p)
  · rw [Nat.factorization_eq_zero_of_not_dvd hp, Nat.cast_zero] at hh ⊢
    have hu : JExact (x^2) 0 (0-0) := by
      rw [h] at hh ⊢
      rw [sub_zero]
      exact (JBound.intCast X).exact hh.val
    simpa using hu.of_pow (two p)

lemma unit_factors (h : VExact p.val (x*y) 0)
    (hx : VBound p.val x 0) (hy : VBound p.val y 0) :
    VExact p.val x 0 ∧ VExact p.val y 0 := by
  simp [VExact, VBound] at *
  exact ⟨hx.antisymm (h ▸ mul_le_of_le_one_right (norm_nonneg _) hy),
    hy.antisymm (h ▸ mul_le_of_le_one_left (norm_nonneg _) hx)⟩

lemma local_estimate (h : PrimitiveSum A J C) (hi : ShortWeight a i) (hj : LongWeight b j)
    (fa : Full a A) (fj : Full b J) (fc : Full 3 C)
    (hX : X.natAbs = A) (hY : Y.natAbs = J) (hd : Y-X = C)
    (hx : x^2 = X) (hy : y^2 = Y) :
    At p (y+x) (y-x) (i * A.factorization p.val + j * J.factorization p.val) := by
  have hs := short hi
  have hl := long hj
  have ha := input hX h.a_pos fa hs.1 hx
  have hb := input hY h.b_pos fj hl.1 hy
  have hc := int_exact p (X := Y-X) (by omega) h.c_pos
  rw [Int.cast_sub, ← hy, ← hx] at hc
  have zero {N K : ℕ} (hK : p.val ∣ K) (hp : K.Coprime N) : N.factorization p.val = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hn
    exact p.property.not_dvd_one (hp.gcd_eq_one ▸ Nat.dvd_gcd hK hn)
  by_cases pc : p.val ∣ C
  · rw [zero pc h.ac.symm, Nat.cast_zero] at ha ⊢
    rw [zero pc h.bc.symm, Nat.cast_zero, mul_zero, mul_zero, add_zero]
    apply at_C (by exact_mod_cast fc _ p.property pc) hc
    have hx' : VExact p.val x 0 := by simpa using ha.jet.val
    exact (ha.bound.exact hx').mono (by linarith [w_bounds p])

  rw [Nat.factorization_eq_zero_of_not_dvd pc, Nat.cast_zero, sq_sub_sq] at hc
  have ht' := hb.bound.sub ha.bound
  obtain ⟨hr, ht⟩ := unit_factors hc.val (hb.bound.add ha.bound).val ht'.val
  have ht'' := ht'.exact ht

  have near := ha.two_div ht''
  rw [show 2*x/(y-x) = (y+x)/(y-x) - 1 by field_simp [ht.ne]; ring] at near
  by_cases pa : p.val ∣ A
  · rw [zero pa h.ab, Nat.cast_zero, mul_zero, add_zero]
    exact active hs (by exact_mod_cast fa _ p.property pa)
      (near.mono le_rfl (le_max_right ..)) hr ht
  by_cases pj : p.val ∣ J
  · rw [zero pj h.ab.symm, Nat.cast_zero, mul_zero, zero_add]
    apply active hl (by exact_mod_cast fj _ p.property pj) _ hr ht
    change JBound ((y+x)/(y-x) - -1) _ _
    rw [show (y+x)/(y-x) - -1 = 2*y/(y-x) by field_simp [ht.ne]; ring]
    exact (hb.two_div ht'').mono le_rfl (le_max_right ..)
  rw [Nat.factorization_eq_zero_of_not_dvd pa, Nat.cast_zero] at near ⊢
  rw [Nat.factorization_eq_zero_of_not_dvd pj, Nat.cast_zero, mul_zero, mul_zero, zero_add]
  apply inactive _ hr ht (le_refl (0:ℝ)) (by simp) (by simp) (by simpa using (w_bounds p).1)
  norm_num at near
  have jet := near.add JExact.one.bound
  rw [sub_add_cancel] at jet
  rw [sub_zero, sub_zero]
  exact jet.exact (by simpa using hr.div ht)

lemma arch (h : PrimitiveSum A J C) (hX : X.natAbs = A) (hY : Y.natAbs = J) (hd : Y-X = C)
    {x y : ℂ} (hx : x^2 = X) (hy : y^2 = Y) :
    log (‖y+x‖ ^ ((2:ℝ)/hex.n) + ‖y-x‖ ^ ((2:ℝ)/hex.n)) ≤ log 2 + logHt A J C / 3 := by
  have hpx : ‖x‖^2 = A := by rw [← norm_pow, hx, ← hX]; simp
  have hpy : ‖y‖^2 = J := by rw [← norm_pow, hy, ← hY]; simp
  have hprod : ‖y+x‖ * ‖y-x‖ = C := by
    rw [← norm_mul, ← sq_sub_sq, hy, hx, ← Int.cast_sub, hd]
    simp
  have hpos : 0 < ‖y+x‖ :=
    pos_of_mul_pos_left (hprod ▸ (by exact_mod_cast h.c_pos : (0:ℝ) < C)) (norm_nonneg _)
  have hs : (1/2 * ‖y+x‖ + 1/2 * ‖y-x‖) ^ 2 = (max A (max J C) : ℕ) := by
    have he : (A:ℝ) + J + C = 2 * (max A (max J C) : ℕ) := by
      exact_mod_cast (by have := h.eqn; omega : A + J + C = 2 * max A (max J C))
    have hp := parallelogram_law_with_norm ℂ y x
    rw [hpx, hpy] at hp
    linear_combination hp / 4 + hprod / 2 + he / 2
  have hh := (concaveOn_rpow (p := (2:ℝ)/3) (by norm_num) (by norm_num)).2
    (Set.mem_Ici.mpr (norm_nonneg (y+x))) (Set.mem_Ici.mpr (norm_nonneg (y-x)))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul] at hh
  rw [show (hex.n : ℝ) = 3 by norm_num [n]]
  calc
    _ ≤ log (2 * ((1/2 * ‖y+x‖ + 1/2 * ‖y-x‖) ^ ((2:ℝ)/3))) :=
      log_le_log (by positivity) (by linear_combination 2 * hh)
    _ = _ := by
      rw [log_mul (by norm_num) (by positivity), log_rpow (by positivity), logHt,
        ← hs, log_pow, Nat.cast_ofNat]
      ring

lemma envelope {x y : Qbar} (ω : Qbar) (hx : x^2 = X) (hy : y^2 = Y)
    (hX : X ≠ 0) (hY : Y ≠ 0) (hd : Y ≠ X) :
    ∃ R : Finset Qbar, R.card = 2 ∧ (y+x)/(y-x) ∈ R ∧ inverseStable ω R ∧
      (∀ t ∈ R, t ≠ 0 ∧ t ≠ 1 ∧ t ≠ -1) := by
  classical
  let t := (y+x)/(y-x)
  have hne : t ≠ t⁻¹ := by
    have hx0 : x ≠ 0 := by rintro rfl; exact hX (by simpa using hx.symm)
    have hy0 : y ≠ 0 := by rintro rfl; exact hY (by simpa using hy.symm)
    have hr : (y+x)*(y-x) ≠ 0 := by
      rw [← sq_sub_sq, hy, hx, sub_ne_zero]
      exact_mod_cast hd
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hr
    unfold t
    rw [Ne, inv_div, div_eq_div_iff hb ha]
    intro he
    exact mul_ne_zero hx0 hy0 (by linear_combination he / 4)
  refine ⟨{t, t⁻¹}, Finset.card_pair hne, Finset.mem_insert_self .., ?_, ?_⟩
  · intro z hz σ
    have fixed {u : Qbar} {U : ℤ} (h : u^2 = U) : σ u = u ∨ σ u = -u := by
      rw [← sq_eq_sq_iff_eq_or_eq_neg, ← map_pow, h, map_intCast]
    have ht : σ t = t ∨ σ t = t⁻¹ := by
      unfold t
      rw [map_div₀, map_add, map_sub, inv_div]
      rcases fixed hx with ex | ex <;> rcases fixed hy with ey | ey <;> rw [ex, ey]
      · exact Or.inl rfl
      · right; rw [show -y+x = -(y-x) by ring, show -y-x = -(y+x) by ring, neg_div_neg_eq]
      · right; rw [sub_neg_eq_add, ← sub_eq_add_neg]
      · left; rw [← neg_add, neg_sub_neg, ← neg_sub y x, neg_div_neg_eq]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl <;> rcases ht with ht | ht <;> simp [ht]
  · intro z hz
    have : z⁻¹ ≠ z := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz <;> rw [hz]
      · exact hne.symm
      · rwa [inv_inv]
    simpa [Ne, inv_eq_self₀, and_comm, and_left_comm, and_assoc] using this

lemma signed (h : PrimitiveSum A J C) :
    ∃ X Y : ℤ, X.natAbs = A ∧ Y.natAbs = J ∧ Y-X = C := by
  rcases h.eqn with h | h | h
  · exact ⟨-A, -J, by omega⟩
  · exact ⟨A, J, by omega⟩
  · exact ⟨-A, J, by omega⟩

lemma overhead :
    log 2 + hex.delta + max 0 (log 3 + budget 4) + log 3 / 2 ≤ 2.333 := by
  simp only [delta, e, budget]
  exact (P.le (P.add (P.add (P.add (P.log (P.natCast 2) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨818323753292969962226,1180591620717411303424⟩,⟨818323753292969962227,1180591620717411303424⟩⟩ rfl) (P.log (P.sqrt (P.sub (P.natCast 4) (P.pow (P.natCast 1) 2)) ⟨⟨2195635245840476761639769790215,1267650600228229401496703205376⟩,⟨2195635245840476761639769790216,1267650600228229401496703205376⟩⟩ rfl) 72 23945242826029513411849172299223580994042798784118783 ⟨⟨648506231209374068436,1180591620717411303424⟩,⟨648506231209374068437,1180591620717411303424⟩⟩ rfl)) (P.max P.zero (P.add (P.log (P.natCast 3) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨1297012462418748136872,1180591620717411303424⟩,⟨1297012462418748136874,1180591620717411303424⟩⟩ rfl) (P.sub (P.add (P.mul (P.natCast 2) (P.log (P.natCast 4) 72 383123885216472214589586756787577295904684780545900543 ⟨⟨1636647506585939924452,1180591620717411303424⟩,⟨1636647506585939924454,1180591620717411303424⟩⟩ rfl)) (P.mul (P.natCast 2) (P.sub (P.mul (P.div (P.natCast 4) (P.sub (P.natCast 4) P.one) rfl) (P.log (P.natCast 4) 72 383123885216472214589586756787577295904684780545900543 ⟨⟨1636647506585939924452,1180591620717411303424⟩,⟨1636647506585939924454,1180591620717411303424⟩⟩ rfl)) (P.log (P.sub (P.natCast 4) P.one) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨1297012462418748136872,1180591620717411303424⟩,⟨1297012462418748136874,1180591620717411303424⟩⟩ rfl)))) (P.sci 483 true 2))))) (P.div (P.log (P.natCast 3) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨1297012462418748136872,1180591620717411303424⟩,⟨1297012462418748136874,1180591620717411303424⟩⟩ rfl) (P.natCast 2) rfl)) (P.sci 2333 true 3) rfl)

end DegreeSix

open DegreeSix

theorem degreeSix_of_global (hg : Global Shape.Local) : DegreeSix where
  bound {A J C a b i j} h hi hj fa fj fc := by
    obtain ⟨X, Y, hX, hY, hd⟩ := signed h
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (X:Qbar) (show 0 < 2 by decide)
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (Y:Qbar) (show 0 < 2 by decide)
    obtain ⟨ω, hω⟩ := hex.exists_root Qbar
    obtain ⟨R, card, mem, stable, avoid⟩ :=
      envelope ω hx hy (by have := h.a_pos; omega) (by have := h.b_pos; omega)
        (by have := h.c_pos; omega)
    let g (p : Nat.Primes) := i * A.factorization p.val + j * J.factorization p.val - hex.vd p.val
    have hs : HasPrimeSum g (i * log A + j * log J - log 3 / 2) :=
      (((HasPrimeSum.factorization A).const_mul i).add
        ((HasPrimeSum.factorization J).const_mul j)).sub (HasPrimeSum.three.div_const 2)
    have hc : HasPrimeSum cap (2/3 * log 2) := HasPrimeSum.two.const_mul _
    let L := max (logHt A J C / 3) 10
    have hb : primeSum g ≤
        log 2 + L + hex.delta + max 0 (log ((hex.n : ℝ)*R.card/2) + budget 4) := by
      apply hg hex ω R (fun _ : Unit ↦ y+x) (fun _ ↦ y-x) 4 _ g cap hω stable avoid
        (fun _ ↦ mem) (by norm_num) hs.fin hc.fin
      · intro _ σ
        rw [map_add, map_sub]
        exact (arch h hX hY hd (by rw [← map_pow, hx, map_intCast])
          (by rw [← map_pow, hy, map_intCast])).trans (add_le_add le_rfl (le_max_left ..))
      · intro p σ
        simp only [map_add, map_sub]
        refine ⟨fun _ ↦ g p - hex.padMin (σ y+σ x) (σ y-σ x), fun _ ↦ ?_, by simp⟩
        exact local_estimate h hi hj fa fj fc hX hY hd
          (by rw [← map_pow, hx, map_intCast]) (by rw [← map_pow, hy, map_intCast])
      · have : 10 ≤ L := le_max_right ..
        rw [hc.eq]
        linarith [log_pos (show (1:ℝ) < 2 by norm_num)]
    rw [hs.eq, card, show (hex.n : ℝ)*((2:ℕ):ℝ)/2 = 3 by norm_num [n]] at hb
    change _ ≤ L + _
    linear_combination hb + overhead

end OAI.NumberTheory.Beal.Cyclic

end
end

/- OAI/NumberTheory/Beal/Cyclic/FiberLocal.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic

open Real Shape

inductive Fiber
  | three | four | six
deriving DecidableEq

namespace Fiber

def s (F : Fiber) : Shape := if F = four then .square else .hex

def k (F : Fiber) : ℕ := if F = three then 1 else 2

def d (F : Fiber) : ℝ := (F.k : ℝ) * (F.s.n : ℝ)

def q : Fiber → ℝ
  | .three => 15/8
  | .four => 21/8
  | .six => 31/8

lemma k_pos (F : Fiber) : 0 < F.k := by unfold k; split <;> decide

lemma d_pos (F : Fiber) : 0 < F.d := by cases F <;> simp [d, s, k, n]

lemma one_lt_q (F : Fiber) : 1 < F.q := by cases F <;> norm_num [q]

def loss (F : Fiber) (p : ℕ) : ℝ :=
  F.s.vd p + if F = six ∧ p = 2 then 1 else 0

def same (F : Fiber) : Bool := decide (F = three)

def minM (F : Fiber) : ℝ := if F = four then 4 else 3

def cap : Fiber → ℝ
  | .three => 1
  | .four => 5/6
  | .six => 2/3

def unitGain (F : Fiber) (M : ℝ) (short : Bool) : ℝ :=
  score F.q (F.s.weightLog short) 1 ((M-1)/M)

structure Valid (F : Fiber) (M j : ℝ) : Prop where
  lower : F.minM ≤ M
  capped : j ≤ F.cap * ((M-1)/M)
  tame : 2 * j ≤ F.unitGain M true + F.unitGain M F.same

def mate {K : Type*} [Neg K] (F : Fiber) (a : K) : K :=
  if F = three then a else -a

lemma mate_pow {K : Type*} [Ring K] (F : Fiber) (a : K) :
    (F.mate a) ^ F.k = a ^ F.k := by
  unfold mate k
  split <;> simp

section
variable {p : ℕ} [Fact p.Prime]

structure Pays (F : Fiber) (X : PadicAlgCl p) (x tax : ℝ) : Prop where
  nonneg : 0 ≤ x
  one : JExact X x (x - 1)
  rebate : JExact X x (x - (tax + x / F.d))

variable {F : Fiber} {M j : ℝ} {X Y : PadicAlgCl p} {x g : ℝ}

lemma Pays.neg {c : ℝ} (h : F.Pays X x c) : F.Pays (-X) x c :=
  ⟨h.nonneg, h.one.neg, h.rebate.neg⟩

lemma Pays.mono {c₁ c₂ : ℝ} (h : F.Pays X x c₁) (le : c₁ ≤ c₂) : F.Pays X x c₂ :=
  ⟨h.nonneg, h.one, h.rebate.mono (by gcongr)⟩

inductive Input (F : Fiber) (M j : ℝ) (X Y : PadicAlgCl p) (g : ℝ) : Prop where
  | mk {t x y tax : ℝ}
      (hx : F.Pays X x tax) (hy : F.Pays Y y tax) (cop : min x y = 0)
      (ht : JExact (X - Y) t (t - 1)) (hm : t = 0 ∨ M ≤ t)
      (nonneg : 0 ≤ tax) (le : g ≤ j * t - tax)

lemma Input.padMin (h : F.Input M j X Y g) {a b : PadicAlgCl p}
    (ha : a ^ F.k = X) (hb : b ^ F.k = Y) :
    F.s.padMin a b = 0 := by
  subst X Y
  obtain ⟨hx,hy,cop,-,-,-,-⟩ := h
  have vx := hx.one.val.of_pow F.k_pos.ne'
  have vy := hy.one.val.of_pow F.k_pos.ne'
  rw [Shape.padMin, vx.padVal, vy.padVal, min_div_div_right (Nat.cast_nonneg _)]
  rw [cop, zero_div, mul_zero]

end

private def u (F : Fiber) (p : ℕ) : ℝ :=
  if F = three then 0 else if p = 2 then 1 else 0

private def offset (F : Fiber) (p : ℕ) : ℝ :=
  F.u p + F.s.wild p + F.s.vd p

private structure Safe (F : Fiber) (p : ℕ) : Prop where
  u_nonneg : 0 ≤ F.u p
  base : F.s.vd p ≤ F.loss p
  cost : F.s.wild p + F.u p ≤ F.s.vd p + F.loss p
  vf : ∀ b, F.s.vf p b ≤ F.s.vd p
  off0 : 0 ≤ F.offset p
  off1 : F.offset p ≤ F.minM - 1
  compensate : F.cap * F.offset p ≤ F.loss p + F.s.vf p true + F.s.vf p F.same

private lemma safe (F : Fiber) (p : ℕ) : Safe F p := by
  cases F <;> constructor <;>
    simp [u, offset, loss, s, same, minM, cap, vf, vd, wild, n]
  all_goals split_ifs <;> first | omega | norm_num

variable {F : Fiber} {p : Nat.Primes} {M j : ℝ}
  {X Y r : PadicAlgCl p.val} {x y tax t : ℝ}

private lemma inactive (hx : F.Pays X x tax) (hy : F.Pays Y y tax) (cop : min x y = 0)
    (nn : 0 ≤ tax) (hr : r ^ F.k = X / Y) :
    F.s.Local p F.q r (-tax - F.loss p.val) := by
  have S := F.safe p.val
  have hk : VExact p.val (F.k : PadicAlgCl p.val) (F.u p.val) := by
    unfold k u
    split
    · rw [Nat.cast_one]; exact .one
    · rw [Nat.cast_ofNat]; exact .two
  have vx := hx.nonneg
  have vy := hy.nonneg
  have vd := F.d_pos
  have hp : JExact (r ^ F.k) (x-y) (x-y - (tax + (x+y)/F.d)) := by
    rw [hr]
    exact JExact.div_loss (hx.rebate.mono (by gcongr; linarith))
      (hy.rebate.mono (by gcongr; linarith))
  have h := hp.of_pow hk
  rw [sub_sub _ (tax + _) _] at h
  have vu := S.u_nonneg
  refine .inactive h (by positivity) (le_min ?_ ?_)
  · linarith only [nn, S.base]
  · have abs_eq : |x - y| = x + y := by
      rcases le_total x y with h | h
      · rw [abs_of_nonpos (by linarith)]
        linarith only [cop, min_eq_left h]
      · rw [abs_of_nonneg (by linarith)]
        linarith only [cop, min_eq_right h]
    rw [abs_div, abs_eq, abs_of_nonneg (Nat.cast_nonneg _), div_div, d]
    linarith only [S.cost]

lemma Valid.min_three (h : F.Valid M j) : 3 ≤ M :=
  le_trans (by unfold minM; split <;> norm_num) h.lower

private lemma active_scale (h : F.Valid M j) (ht : M ≤ t) (p : Nat.Primes) :
    ∃ g : Bool → ℝ,
      (∀ (b : Bool) (r : PadicAlgCl p.val),
        JExact (r - ε b) (t - F.u p.val) (t - F.u p.val - 1) →
        F.s.Local p F.q r (g b)) ∧
      2 * (j*t - F.loss p.val) ≤ g true + g F.same := by
  have S := F.safe p.val
  let D := (M-1)/M
  let O := F.offset p.val
  let z := t - O/D
  have hm := h.min_three
  have pm : 0 < M := by linarith only [hm]
  have pd : 0 < D := div_pos (by linarith only [hm]) pm
  have leD : D ≤ 1 := (div_le_one pm).mpr (by linarith)
  have md : M * D = M - 1 := mul_div_cancel₀ _ pm.ne'
  have off : O ≤ M-1 := S.off1.trans (by gcongr; exact h.lower)
  have pz : 0 ≤ z := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ pd]
    exact off.trans (by rw [← md]; gcongr)
  have od : O / D * D = O := div_mul_cancel₀ _ pd.ne'
  refine ⟨fun b => 2*F.s.vf p.val b + z*F.unitGain M b, ?_, ?_⟩
  · intro b r hr
    have dep : t - O ≤ F.s.depth p.val b (t - F.u p.val) := by
      unfold O offset depth
      linarith only [S.vf b]
    refine Local.scaled b z D (F.unitGain M b) hr.bound ?_ pz pd.le leD ?_ ?_ le_rfl le_rfl
    · unfold O offset at off
      linarith only [off,ht]
    · exact le_trans (sub_le_sub_left (le_div_self S.off0 pd leD) t) dep
    · unfold z
      linarith only [dep, od, md,
        mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr leD)]
  · have e : O/D*j ≤ F.cap * O := calc
      _ ≤ O/D * (F.cap * D) :=
        mul_le_mul_of_nonneg_left h.capped (div_nonneg S.off0 pd.le)
      _ = _ := by rw [mul_left_comm, od]
    have e' := e.trans S.compensate
    have tame := mul_le_mul_of_nonneg_left h.tame pz
    unfold z at *
    linarith only [tame,e']

lemma Input.gain (h : F.Valid M j) {g : ℝ} (inp : F.Input M j X Y g)
    (hr : r ^ F.k = X / Y) :
    ∃ a b, F.s.Local p F.q r a ∧ F.s.Local p F.q (F.mate r) b ∧
      2 * (g - F.loss p.val) ≤ a + b := by
  obtain @⟨t,x,y,tax,hx,hy,cop,ht,hm,nn,le⟩ := inp
  rcases hm with h0 | hm
  · refine ⟨_, _, inactive hx hy cop nn hr,
      inactive hx hy cop nn ((F.mate_pow r).trans hr), ?_⟩
    rw [h0] at le
    linarith only [le]
  have ht3 := h.min_three.trans hm

  have vy : y = 0 := by
    by_cases eq : x = y
    · rwa [eq, min_self] at cop
    · have e := hx.one.val.sub_of_ne hy.one.val eq
      rw [cop] at e
      linarith only [ht3, ht.val.unique e]
  have close : JExact (r ^ F.k - 1) t (t - 1) := by
    have c := ht.div_loss hy.one
    rw [sub_div, div_self hy.one.val.ne, vy, sub_zero] at c
    rwa [hr]
  obtain ⟨G, good, total⟩ := active_scale h hm p
  have enough : 2 * (g - F.loss p.val) ≤ G true + G F.same :=
    (show _ ≤ 2 * (j*t - F.loss p.val) from by linarith only [le, nn]).trans total
  unfold k at close
  unfold u at good
  unfold same at enough
  unfold mate
  by_cases eq : F = three
  · simp only [ite_eq_left eq, pow_one] at close
    simp only [ite_eq_left eq, sub_zero] at good
    rw [decide_eq_true eq] at enough
    rw [ite_eq_left eq]
    exact ⟨_, _, good true r close, good true r close, enough⟩
  · rw [ite_eq_right eq] at close good ⊢
    rw [decide_eq_false eq] at enough
    let v := VExact.two (p := p.val)
    rcases close.peel_sq_one v (by linarith only [ht3,v.two_le])
        (by linarith only [ht3,v.two_le]) with ⟨e,_⟩|⟨e,_⟩
    · exact ⟨_, _, good true r e,
        good false (-r) (by simpa [ε, sub_eq_add_neg, add_comm] using e.neg), enough⟩
    · rw [add_comm (G true)] at enough
      exact ⟨_, _, good false r (by simpa [ε] using e),
        good true (-r) (by simpa [ε, sub_eq_add_neg, add_comm] using e.neg), enough⟩

end Fiber

end OAI.NumberTheory.Beal.Cyclic

end
end
end

/- OAI/NumberTheory/Beal/Cyclic/LocalRoot.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal

theorem Jet.proxy_nat {p : ℕ} [Fact p.Prime] (j : Jet p) (n : ℕ) : j.Proxy (n : PadicAlgCl p) 0 0 :=
  ⟨(JBound.natCast n).val, by rw [sub_zero]; exact (JBound.natCast n).der j⟩

namespace Cyclic.Shape

variable (s : Shape) (p : ℕ)

theorem wild_nonneg : 0 ≤ s.wild p := by unfold wild; split <;> norm_num

theorem wild_le : s.wild p ≤ 1 := by unfold wild; split <;> norm_num

theorem vd_nonneg : 0 ≤ s.vd p := by
  have := s.wild_nonneg p
  cases s <;> simp [vd] <;> linarith

theorem vd_le : s.vd p ≤ 1 := by
  have := s.wild_le p
  cases s <;> simp [vd] <;> linarith

theorem vf_nonneg (b : Bool) : 0 ≤ s.vf p b := by
  unfold vf
  split_ifs <;> linarith [s.vd_nonneg p]

theorem vf_le (b : Bool) : s.vf p b ≤ s.vd p := by
  unfold vf
  split_ifs <;> linarith [s.vd_nonneg p]

theorem depth_pos (b : Bool) {m : ℝ} (h : s.vd p < m - s.wild p) :
    0 < s.depth p b m := by unfold depth; linarith [s.vf_le p b]

variable [Fact p.Prime]

theorem val_n : VExact p (s.n : PadicAlgCl p) (s.wild p) :=
  VExact.prime s.n_prime

theorem exact_eps (b : Bool) : JExact (ε b : PadicAlgCl p) 0 0 := by
  cases b
  · exact JExact.one.neg
  · exact JExact.one

def vel {K : Type*} [Field K] (w : K) : K := w + s.e

def det {K : Type*} [Field K] (w : K) : K := w + s.vel w

theorem row_zero {K : Type*} [Field K] (w z : K) : s.row w z 0 = 1 - z := rfl

theorem row_one {K : Type*} [Field K] (w z : K) :
    s.row w z 1 = w + s.vel w * z := by simp [row, vel]; ring

variable {s p} {w : PadicAlgCl p}

theorem Root.padicUnit (hw : s.Root w) : VExact p w 0 := by
  have h : VExact p (w ^ s.n) 0 := by
    cases s <;> simp [n] <;> simp [Root, e] at hw
    · rw [show w^2 = -1 by linear_combination hw]
      exact VExact.one.neg
    · rw [show w^3 = 1 by linear_combination (w-1)*hw]
      exact VExact.one
  simpa using h.of_pow s.n_pos.ne'

theorem Root.val_det (hw : s.Root w) : VExact p (s.det w) (s.vd p) := by
  cases s with
  | square =>
    rw [show square.det w = 2*w by simp [det, vel, e, two_mul]]
    have h := VExact.two.mul hw.padicUnit
    rw [add_zero] at h
    exact h
  | hex =>
    have h : VExact p ((hex.det w)^2) (hex.wild p) := by
      have hs : (hex.det w)^2 = -(hex.n : PadicAlgCl p) := by
        simp [Root, det, vel, e, n] at *
        linear_combination 4*hw
      rw [hs]
      exact (hex.val_n p).neg
    simpa [vd] using h.of_pow (by decide)

theorem Root.jet (hw : s.Root w) : JExact w 0 (-s.vd p) := by
  refine ⟨hw.padicUnit, fun j ↦ ?_⟩
  apply hw.val_det.coe.cancel_left
  rw [add_neg_cancel]
  have h₁ := j.proxy hw.padicUnit.bound
  have h₂ := h₁.pow 2
  have h₃ := (j.proxy_nat s.e).mul h₁
  rw [mul_zero] at h₂
  rw [add_zero] at h₃
  have h := (h₂.add h₃).add Jet.Proxy.one
  unfold Root at hw
  rw [hw] at h
  apply ((h.der_iff le_rfl).mp (by rw [j.D_zero]; exact VBound.zero)).congr
  simp [PadicComplex.coe_eq, det, vel]
  ring

theorem Root.jet_vel (hw : s.Root w) : JBound (s.vel w) 0 (-s.vd p) :=
  hw.jet.bound.add ((JBound.natCast s.e).mono le_rfl (neg_nonpos.mpr (s.vd_nonneg p)))

theorem Root.loss (hw : s.Root w) : JExact w 0 (0-1) :=
  hw.jet.mono (by linarith [s.vd_le p])

theorem Root.jet_det (hw : s.Root w) : JExact (s.det w) (s.vd p) (s.vd p - 1) := by
  cases s with
  | square =>
    rw [show square.det w = 2*w by simp [det, vel, e, two_mul]]
    have h := (JExact.two_of VExact.two).mul_loss hw.loss
    rw [add_zero] at h
    exact h
  | hex =>
    apply ((hw.jet.bound.add hw.jet_vel).exact hw.val_det).mono
    simp only [vd]
    linarith [hex.wild_le p]

end Cyclic.Shape
end OAI.NumberTheory.Beal

end
end
end

/- OAI/NumberTheory/Beal/Cyclic/FiberGlobal.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic.Fiber

open Real

variable {F : Fiber} {M j : ℝ}

def totalLoss : Fiber → ℝ
  | .three => log 3 / 2
  | .four => log 2
  | .six => log 3 / 2 + log 2

def expense (F : Fiber) (count : ℕ) : ℝ :=
  F.s.delta + max 0 (log (F.d * count) + budget F.q) + F.totalLoss

private lemma sum_loss (F : Fiber) :
    HasPrimeSum (fun p => F.loss p.val) F.totalLoss := by
  cases F
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using HasPrimeSum.three.div_const 2
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using HasPrimeSum.two
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using
      (HasPrimeSum.three.div_const 2).add HasPrimeSum.two

variable {ι : Type}

structure Family (F : Fiber) (X Y : ι → Qbar) : Prop where
  x : ∀ i, X i ≠ 0
  y : ∀ i, Y i ≠ 0
  xy : ∀ i, X i ≠ Y i
  opp : F = three → ∀ i, X i ≠ -Y i
  map : ∀ (σ : Qbar →+* Qbar) i, ∃ j, σ (X i / Y i) = X j / Y j

variable {X Y : ι → Qbar}

private def OK (r : Qbar) := r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1

private lemma OK.inv {r : Qbar} (h : OK r) : OK r⁻¹ := by
  simp [OK, inv_eq_iff_eq_inv] at *
  exact h

private lemma Family.avoids (fam : F.Family X Y) (i : ι)
    {r : Qbar} (h : r ^ F.k = X i / Y i) : OK r := by
  have eq := (div_eq_iff (fam.y i)).mp h.symm
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · exact fam.x i (by rwa [zero_pow F.k_pos.ne', zero_mul] at eq)
  · exact fam.xy i (by simpa using eq)
  · unfold k at eq
    split at eq
    · exact fam.opp ‹_› i (by simpa using eq)
    · exact fam.xy i (by simpa using eq)

private lemma envelope [Fintype ι] (fam : F.Family X Y) (w : Qbar) :
    ∃ R : Finset Qbar,
      (∀ i r, r ^ F.k = X i / Y i → r ∈ R) ∧
      R.card ≤ 2 * (Fintype.card ι * F.k) ∧
      (∀ r ∈ R, OK r) ∧ inverseStable w R := by
  classical
  let S := Finset.univ.biUnion fun i => Polynomial.nthRootsFinset F.k (X i / Y i)
  have card : S.card ≤ Fintype.card ι * F.k :=
    Finset.card_biUnion_le_card_mul _ _ _ fun _ _ =>
      (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have mem (r : Qbar) : r ∈ S ↔ ∃ i, r ^ F.k = X i / Y i := by
    simp [S, Polynomial.mem_nthRootsFinset F.k_pos]
  have ok (r : Qbar) (hr : r ∈ S) : OK r := by
    obtain ⟨i,eq⟩ := (mem r).mp hr
    exact fam.avoids i eq
  refine ⟨S ∪ S.image Inv.inv, ?_, ?_, ?_, ?_⟩
  · exact fun i r h => Finset.mem_union_left _ ((mem r).mpr ⟨i,h⟩)
  · rw [two_mul]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add card (Finset.card_image_le.trans card))
  · intro r hr
    simp only [Finset.mem_union, Finset.mem_image] at hr
    rcases hr with h|⟨r,h,rfl⟩
    · exact ok r h
    · exact (ok r h).inv
  · intro r hr σ
    have map (z : Qbar) (hz : z ∈ S) : σ z ∈ S := by
      obtain ⟨i,eq⟩ := (mem z).mp hz
      rw [mem, ← map_pow, eq]
      exact fam.map σ i
    simp only [Finset.mem_union, Finset.mem_image] at hr ⊢
    rcases hr with h|⟨r,h,rfl⟩
    · exact ⟨fun _ => .inl (map _ h), fun _ => .inr ⟨_, map _ h, rfl⟩⟩
    · rw [map_inv₀, inv_inv]
      exact ⟨fun _ => .inr ⟨_, map _ h, rfl⟩, fun _ => .inl (map _ h)⟩

def arch (F : Fiber) (x y : ℂ) : ℝ :=
  log (‖x‖ ^ (2 / F.d) + ‖y‖ ^ (2 / F.d))

private lemma arch_pow (F : Fiber) (z : ℂ) :
    ‖z‖ ^ ((2:ℝ)/F.s.n) = ‖z ^ F.k‖ ^ (2 / F.d) := by
  have kn : (F.k : ℝ) ≠ 0 := by exact_mod_cast F.k_pos.ne'
  rw [norm_pow, ← rpow_natCast_mul (norm_nonneg _), d, ← div_div,
    ← mul_div_assoc, mul_div_cancel₀ _ kn]

private structure Roots (F : Fiber) (X Y : Qbar) where
  a : Bool → Qbar
  b : Bool → Qbar
  ha : ∀ i, (a i)^F.k = X
  hb : ∀ i, (b i)^F.k = Y
  mate : a false / b false = F.mate (a true / b true)

private lemma roots (F : Fiber) (X Y : Qbar) : Nonempty (Roots F X Y) := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq X F.k_pos
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq Y F.k_pos
  refine ⟨⟨fun i => bif i then a else F.mate a, fun _ => b, ?_, fun _ => hb, ?_⟩⟩
  · rintro (_|_) <;> simp [mate_pow, ha]
  · unfold mate; split <;> simp [neg_div]

private lemma localPair (h : F.Valid M j) (p : Nat.Primes)
    (σ : Qbar →+* PadicAlgCl p.val) {X Y : Qbar} (rt : Roots F X Y) {g : ℝ}
    (inp : F.Input M j (σ X) (σ Y) g) :
    ∃ f : Bool → ℝ,
      (∀ i, F.s.Local p F.q (σ (rt.a i) / σ (rt.b i)) (f i) ∧
        F.s.padMin (σ (rt.a i)) (σ (rt.b i)) = 0) ∧
      2 * (g - F.loss p.val) ≤ ∑ i, f i := by
  have xa i : (σ (rt.a i))^F.k = σ X := by rw [← map_pow, rt.ha]
  have xb i : (σ (rt.b i))^F.k = σ Y := by rw [← map_pow, rt.hb]
  obtain ⟨a,b,ha,hb,ge⟩ :=
    inp.gain h (show (σ (rt.a true) / σ (rt.b true))^F.k = σ X / σ Y
      from by rw [div_pow, xa, xb])
  refine ⟨fun i => bif i then a else b, fun i => ⟨?_, inp.padMin (xa i) (xb i)⟩, ?_⟩
  · cases i
    · have mapMate (z : Qbar) : σ (F.mate z) = F.mate (σ z) := by
        unfold mate
        split <;> simp
      rw [← map_div₀, rt.mate, mapMate, map_div₀]
      exact hb
    · exact ha
  · rw [Fintype.sum_bool]
    exact ge

theorem bound [Fintype ι] [Nonempty ι]
    (global : Global Shape.Local) (h : F.Valid M j) (fam : F.Family X Y)
    {A G : ℝ} {g : Nat.Primes → ℝ} (sum : HasPrimeSum g G)
    (big : 9 ≤ A)
    (atInfinity : ∀ (σ : Qbar →+* ℂ) i, F.arch (σ (X i)) (σ (Y i)) ≤ A)
    (atFinite : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ u : ι → ℝ, (∀ i, F.Input M j (σ (X i)) (σ (Y i)) (u i)) ∧
        Fintype.card ι * g p ≤ ∑ i, u i) :
    G ≤ A + F.expense (Fintype.card ι) := by
  let t (i : ι) := (roots F (X i) (Y i)).some
  let a (i : ι × Bool) := (t i.1).a i.2
  let b (i : ι × Bool) := (t i.1).b i.2
  obtain ⟨w,hw⟩ := F.s.exists_root Qbar
  obtain ⟨R,mem,card,avoid,stable⟩ := envelope fam w
  have ab (i : ι × Bool) : a i / b i ∈ R := by
    apply mem i.1
    unfold a b
    rw [div_pow, Roots.ha, Roots.hb]
  have net := sum.sub F.sum_loss
  rw [expense, ← add_assoc, ← add_assoc, ← sub_le_iff_le_add, ← net.eq]
  refine (global F.s w R a b F.q A _ _ hw stable avoid ab F.one_lt_q
    net.fin HasPrimeSum.zero.fin ?_ ?_ (by rwa [HasPrimeSum.zero.eq, add_zero])).trans ?_
  · intro i σ
    unfold a b
    rw [arch_pow, arch_pow, ← map_pow, ← map_pow, Roots.ha, Roots.hb]
    exact atInfinity σ i.1
  · intro p σ
    obtain ⟨u,inp,ge⟩ := atFinite p σ
    choose f loc total using fun i => localPair h p σ (t i) (inp i)
    refine ⟨fun i => f i.1 i.2,
      fun i => ⟨(loc _ _).1, (loc _ _).2.le⟩, ?_⟩
    have e (i : ι × Bool) : F.s.padMin (σ (a i)) (σ (b i)) = 0 := (loc _ _).2
    simp only [e, add_zero, Fintype.card_prod, Fintype.card_bool]
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ (Finset.sum_le_sum (fun i _ => total i))
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    linarith only [ge]
  · have n_pos := F.s.n_pos
    have c_pos : 0 < R.card := Finset.card_pos.mpr ⟨_,ab (Classical.ofNonempty)⟩
    gcongr
    rw [d, div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    have le : (R.card : ℝ) ≤ 2 * (Fintype.card ι * F.k : ℝ) := by exact_mod_cast card
    linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg F.s.n)]

end OAI.NumberTheory.Beal.Cyclic.Fiber

end
end
end

/- OAI/NumberTheory/Beal/Cyclic/LocalNearest.lean -/
section
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic.Shape

open Finset

variable {p : ℕ} [Fact p.Prime] {s : Shape} {w z x : PadicAlgCl p} {b : Bool}

theorem Root.rotate_pow (hw : s.Root w) : (w^2) ^ s.n = 1 := by
  cases s <;> simp [n, Root, e] at * <;> grind

private def geom (s : Shape) (z y : PadicAlgCl p) :=
  ∑ j ∈ range s.n, z ^ j * y ^ (s.n - 1 - j)

private theorem sum_geom (hw : s.Root w) (z x : PadicAlgCl p) :
    ∑ i ∈ range s.n, geom s z (x * (w^2)^i) = s.n * z ^ (s.n - 1) := by
  cases s <;> norm_num [geom, n, sum_range_succ, Root, e] at * <;> grind

theorem exact_target (hx : x ^ s.n = ε b) : JExact x 0 (0 - 1) := by
  have h : JExact (x ^ s.n) 0 (0 - 0) := by
    rw [hx, sub_self]
    exact exact_eps p b
  have h' := h.of_pow (s.val_n p)
  rw [zero_div, sub_zero] at h'
  exact h'.mono (by linarith [s.wild_le p])

theorem nearest (hw : s.Root w) (hx : x ^ s.n = ε b)
    {m : ℝ} (hz : JBound (z ^ s.n - ε b) m (m - 1)) (hm : s.wild p < m) :
    ∃ i : ℕ, JBound (z - x * (w^2)^i) (m - s.wild p) (m - s.wild p - 1) := by
  have ht := (exact_eps p b).val.add_of_lt hz.val ((s.wild_nonneg p).trans_lt hm)
  rw [add_sub_cancel] at ht
  have hunit := ht.of_pow s.n_pos.ne'
  rw [zero_div] at hunit
  have hn : (range s.n).Nonempty := ⟨0, mem_range.mpr s.n_pos⟩
  obtain ⟨i, _, hi⟩ := (le_sup'_iff hn).mp
    (hn.norm_sum_le_sup'_norm (fun j ↦ geom s z (x * (w^2)^j)))
  rw [sum_geom hw] at hi
  have hx' : (x * (w^2)^i) ^ s.n = ε b := by
    rw [mul_pow, hx, pow_right_comm, hw.rotate_pow, one_pow, mul_one]
  rw [← hx'] at hz
  refine ⟨i, hz.peel (exact_target hx') (s.val_n p) (s.wild_le p) ?_ hm⟩
  have hv := (s.val_n p).mul (hunit.pow (s.n - 1))
  rw [mul_zero, add_zero] at hv
  apply hv.cancel_left
  rw [add_sub_cancel]
  apply hz.val.of_norm_le
  rw [norm_mul, ← geom_sum₂_mul, norm_mul (∑ _ ∈ _, _)]
  exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)

end OAI.NumberTheory.Beal.Cyclic.Shape

end
end
end

/- OAI/NumberTheory/Beal/Cyclic/FiberNumbers.lean -/
section
section

namespace OAI.NumberTheory.Beal.Cyclic.Fiber

open Shape

lemma expense_six : six.expense 1 ≤ 3.002 := by
  simp [expense, s, delta, e, d, k, n, budget, q, totalLoss]
  exact (P.le (P.add (P.add (P.log (P.sqrt (P.sub (P.natCast 4) P.one) ⟨⟨2195635245840476761639769790215,1267650600228229401496703205376⟩,⟨2195635245840476761639769790216,1267650600228229401496703205376⟩⟩ rfl) 72 23945242826029513411849172299223580994042798784118783 ⟨⟨648506231209374068436,1180591620717411303424⟩,⟨648506231209374068437,1180591620717411303424⟩⟩ rfl) (P.max P.zero (P.add (P.log (P.mul (P.natCast 2) (P.natCast 3)) 72 383123885216472214589586756787577295904684780545900543 ⟨⟨2115336215711718099099,1180591620717411303424⟩,⟨2115336215711718099100,1180591620717411303424⟩⟩ rfl) (P.sub (P.add (P.mul (P.natCast 2) (P.log (P.div (P.natCast 31) (P.natCast 8) rfl) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨1599165259387061422049,1180591620717411303424⟩,⟨1599165259387061422051,1180591620717411303424⟩⟩ rfl)) (P.mul (P.natCast 2) (P.sub (P.mul (P.div (P.div (P.natCast 31) (P.natCast 8) rfl) (P.sub (P.div (P.natCast 31) (P.natCast 8) rfl) P.one) rfl) (P.log (P.div (P.natCast 31) (P.natCast 8) rfl) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨1599165259387061422049,1180591620717411303424⟩,⟨1599165259387061422051,1180591620717411303424⟩⟩ rfl)) (P.log (P.sub (P.div (P.natCast 31) (P.natCast 8) rfl) P.one) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨1246766938254953744340,1180591620717411303424⟩,⟨1246766938254953744341,1180591620717411303424⟩⟩ rfl)))) (P.sci 483 true 2))))) (P.add (P.div (P.log (P.natCast 3) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨1297012462418748136872,1180591620717411303424⟩,⟨1297012462418748136874,1180591620717411303424⟩⟩ rfl) (P.natCast 2) rfl) (P.log (P.natCast 2) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨818323753292969962226,1180591620717411303424⟩,⟨818323753292969962227,1180591620717411303424⟩⟩ rfl))) (P.sci 3002 true 3) rfl)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma valid_six : six.Valid 3 0.40026 := by
  constructor <;> simp [unitGain, q, minM, s, score, weightLog, same, cap]
  · exact (P.le (P.sci 40026 true 5) (P.mul (P.div (P.natCast 2) (P.natCast 3) rfl) (P.div (P.sub (P.natCast 3) P.one) (P.natCast 3) rfl)) rfl)
  · exact (P.le (P.mul (P.natCast 2) (P.sci 40026 true 5)) (P.add (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.div (P.natCast 4) (P.natCast 3) rfl) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨339635044167191787579,1180591620717411303424⟩,⟨339635044167191787580,1180591620717411303424⟩⟩ rfl) (P.natCast 4) rfl)) (P.natCast 2) rfl) 72 5986310706507378352962293074805895248510699696029695 rfl) (P.div (P.sqrt (P.natCast 31) ⟨⟨7057979836470822515791270037655,1267650600228229401496703205376⟩,⟨7057979836470822515791270037656,1267650600228229401496703205376⟩⟩ rfl) (P.sqrt (P.natCast 8) ⟨⟨3585457342386312954798844046557,1267650600228229401496703205376⟩,⟨3585457342386312954798844046558,1267650600228229401496703205376⟩⟩ rfl) rfl)) (P.sqrt (P.mul (P.div (P.sub (P.natCast 3) P.one) (P.natCast 3) rfl) (P.sub (P.natCast 2) (P.div (P.sub (P.natCast 3) P.one) (P.natCast 3) rfl))) ⟨⟨1195152447462104318266281348852,1267650600228229401496703205376⟩,⟨1195152447462104318266281348853,1267650600228229401496703205376⟩⟩ rfl)) P.one)) (P.sub (P.div (P.natCast 31) (P.natCast 8) rfl) P.one) rfl) (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.natCast 12) 72 1532495540865888858358347027150309183618739122183602175 ⟨⟨2933659969004688061325,1180591620717411303424⟩,⟨2933659969004688061327,1180591620717411303424⟩⟩ rfl) (P.natCast 4) rfl)) (P.natCast 2) rfl) 72 5986310706507378352962293074805895248510699696029695 rfl) (P.div (P.sqrt (P.natCast 31) ⟨⟨7057979836470822515791270037655,1267650600228229401496703205376⟩,⟨7057979836470822515791270037656,1267650600228229401496703205376⟩⟩ rfl) (P.sqrt (P.natCast 8) ⟨⟨3585457342386312954798844046557,1267650600228229401496703205376⟩,⟨3585457342386312954798844046558,1267650600228229401496703205376⟩⟩ rfl) rfl)) (P.sqrt (P.mul (P.div (P.sub (P.natCast 3) P.one) (P.natCast 3) rfl) (P.sub (P.natCast 2) (P.div (P.sub (P.natCast 3) P.one) (P.natCast 3) rfl))) ⟨⟨1195152447462104318266281348852,1267650600228229401496703205376⟩,⟨1195152447462104318266281348853,1267650600228229401496703205376⟩⟩ rfl)) P.one)) (P.sub (P.div (P.natCast 31) (P.natCast 8) rfl) P.one) rfl)) rfl)

lemma expense_four : four.expense 1 ≤ 2.020 := by
  simp [expense, s, delta, e, d, k, n, budget, q, totalLoss]
  exact (P.le (P.add (P.add (P.log (P.sqrt (P.natCast 4) ⟨⟨2535301200456458802993406410752,1267650600228229401496703205376⟩,⟨2535301200456458802993406410752,1267650600228229401496703205376⟩⟩ rfl) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨818323753292969962226,1180591620717411303424⟩,⟨818323753292969962227,1180591620717411303424⟩⟩ rfl) (P.max P.zero (P.add (P.log (P.mul (P.natCast 2) (P.natCast 2)) 72 383123885216472214589586756787577295904684780545900543 ⟨⟨1636647506585939924452,1180591620717411303424⟩,⟨1636647506585939924454,1180591620717411303424⟩⟩ rfl) (P.sub (P.add (P.mul (P.natCast 2) (P.log (P.div (P.natCast 21) (P.natCast 8) rfl) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨1139366419183509991055,1180591620717411303424⟩,⟨1139366419183509991056,1180591620717411303424⟩⟩ rfl)) (P.mul (P.natCast 2) (P.sub (P.mul (P.div (P.div (P.natCast 21) (P.natCast 8) rfl) (P.sub (P.div (P.natCast 21) (P.natCast 8) rfl) P.one) rfl) (P.log (P.div (P.natCast 21) (P.natCast 8) rfl) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨1139366419183509991055,1180591620717411303424⟩,⟨1139366419183509991056,1180591620717411303424⟩⟩ rfl)) (P.log (P.sub (P.div (P.natCast 21) (P.natCast 8) rfl) P.one) 72 23945242826029513411849172299223580994042798784118783 ⟨⟨573186459104688517980,1180591620717411303424⟩,⟨573186459104688517981,1180591620717411303424⟩⟩ rfl)))) (P.sci 483 true 2))))) (P.log (P.natCast 2) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨818323753292969962226,1180591620717411303424⟩,⟨818323753292969962227,1180591620717411303424⟩⟩ rfl)) (P.sci 2020 true 3) rfl)

lemma expense_three : three.expense 1 ≤ 1.586 := by
  simp [expense, s, delta, e, d, k, n, budget, q, totalLoss]
  exact (P.le (P.add (P.add (P.log (P.sqrt (P.sub (P.natCast 4) P.one) ⟨⟨2195635245840476761639769790215,1267650600228229401496703205376⟩,⟨2195635245840476761639769790216,1267650600228229401496703205376⟩⟩ rfl) 72 23945242826029513411849172299223580994042798784118783 ⟨⟨648506231209374068436,1180591620717411303424⟩,⟨648506231209374068437,1180591620717411303424⟩⟩ rfl) (P.max P.zero (P.add (P.log (P.natCast 3) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨1297012462418748136872,1180591620717411303424⟩,⟨1297012462418748136874,1180591620717411303424⟩⟩ rfl) (P.sub (P.add (P.mul (P.natCast 2) (P.log (P.div (P.natCast 15) (P.natCast 8) rfl) 72 23945242826029513411849172299223580994042798784118783 ⟨⟨742130116024459905225,1180591620717411303424⟩,⟨742130116024459905226,1180591620717411303424⟩⟩ rfl)) (P.mul (P.natCast 2) (P.sub (P.mul (P.div (P.div (P.natCast 15) (P.natCast 8) rfl) (P.sub (P.div (P.natCast 15) (P.natCast 8) rfl) P.one) rfl) (P.log (P.div (P.natCast 15) (P.natCast 8) rfl) 72 23945242826029513411849172299223580994042798784118783 ⟨⟨742130116024459905225,1180591620717411303424⟩,⟨742130116024459905226,1180591620717411303424⟩⟩ rfl)) (P.log (P.sub (P.div (P.natCast 15) (P.natCast 8) rfl) P.one) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨(-157646043235238145818),1180591620717411303424⟩,⟨(-157646043235238145817),1180591620717411303424⟩⟩ rfl)))) (P.sci 483 true 2))))) (P.div (P.log (P.natCast 3) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨1297012462418748136872,1180591620717411303424⟩,⟨1297012462418748136874,1180591620717411303424⟩⟩ rfl) (P.natCast 2) rfl)) (P.sci 1586 true 3) rfl)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma valid_four : four.Valid 4 0.54638 := by
  constructor <;> simp [unitGain, q, minM, s, score, weightLog, same, cap]
  · exact (P.le (P.sci 54638 true 5) (P.mul (P.div (P.natCast 5) (P.natCast 6) rfl) (P.div (P.sub (P.natCast 4) P.one) (P.natCast 4) rfl)) rfl)
  · exact (P.le (P.mul (P.natCast 2) (P.sci 54638 true 5)) (P.add (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.div (P.sqrt (P.natCast 21) ⟨⟨5809104830302066066028452100675,1267650600228229401496703205376⟩,⟨5809104830302066066028452100676,1267650600228229401496703205376⟩⟩ rfl) (P.sqrt (P.natCast 8) ⟨⟨3585457342386312954798844046557,1267650600228229401496703205376⟩,⟨3585457342386312954798844046558,1267650600228229401496703205376⟩⟩ rfl) rfl) (P.sqrt (P.mul (P.div (P.sub (P.natCast 4) P.one) (P.natCast 4) rfl) (P.sub (P.natCast 2) (P.div (P.sub (P.natCast 4) P.one) (P.natCast 4) rfl))) ⟨⟨1227397415873442102514811127871,1267650600228229401496703205376⟩,⟨1227397415873442102514811127872,1267650600228229401496703205376⟩⟩ rfl)) P.one)) (P.sub (P.div (P.natCast 21) (P.natCast 8) rfl) P.one) rfl) (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.natCast 2) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨818323753292969962226,1180591620717411303424⟩,⟨818323753292969962227,1180591620717411303424⟩⟩ rfl) (P.natCast 2) rfl)) (P.natCast 2) rfl) 72 5986310706507378352962293074805895248510699696029695 rfl) (P.div (P.sqrt (P.natCast 21) ⟨⟨5809104830302066066028452100675,1267650600228229401496703205376⟩,⟨5809104830302066066028452100676,1267650600228229401496703205376⟩⟩ rfl) (P.sqrt (P.natCast 8) ⟨⟨3585457342386312954798844046557,1267650600228229401496703205376⟩,⟨3585457342386312954798844046558,1267650600228229401496703205376⟩⟩ rfl) rfl)) (P.sqrt (P.mul (P.div (P.sub (P.natCast 4) P.one) (P.natCast 4) rfl) (P.sub (P.natCast 2) (P.div (P.sub (P.natCast 4) P.one) (P.natCast 4) rfl))) ⟨⟨1227397415873442102514811127871,1267650600228229401496703205376⟩,⟨1227397415873442102514811127872,1267650600228229401496703205376⟩⟩ rfl)) P.one)) (P.sub (P.div (P.natCast 21) (P.natCast 8) rfl) P.one) rfl)) rfl)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
lemma valid_three : three.Valid 7 0.70260 := by
  constructor <;> simp [unitGain, q, minM, s, score, weightLog, same, cap]
  · exact (P.le (P.natCast 3) (P.natCast 7) rfl)
  · exact (P.le (P.sci 70260 true 5) (P.div (P.sub (P.natCast 7) P.one) (P.natCast 7) rfl) rfl)
  · exact (P.le (P.mul (P.natCast 2) (P.sci 70260 true 5)) (P.add (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.div (P.natCast 4) (P.natCast 3) rfl) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨339635044167191787579,1180591620717411303424⟩,⟨339635044167191787580,1180591620717411303424⟩⟩ rfl) (P.natCast 4) rfl)) (P.natCast 2) rfl) 72 5986310706507378352962293074805895248510699696029695 rfl) (P.div (P.sqrt (P.natCast 15) ⟨⟨4909589663493768410059244511484,1267650600228229401496703205376⟩,⟨4909589663493768410059244511485,1267650600228229401496703205376⟩⟩ rfl) (P.sqrt (P.natCast 8) ⟨⟨3585457342386312954798844046557,1267650600228229401496703205376⟩,⟨3585457342386312954798844046558,1267650600228229401496703205376⟩⟩ rfl) rfl)) (P.sqrt (P.mul (P.div (P.sub (P.natCast 7) P.one) (P.natCast 7) rfl) (P.sub (P.natCast 2) (P.div (P.sub (P.natCast 7) P.one) (P.natCast 7) rfl))) ⟨⟨1254648711908843863794154165837,1267650600228229401496703205376⟩,⟨1254648711908843863794154165838,1267650600228229401496703205376⟩⟩ rfl)) P.one)) (P.sub (P.div (P.natCast 15) (P.natCast 8) rfl) P.one) rfl) (P.div (P.mul (P.natCast 2) (P.sub (P.mul (P.mul (P.exp (P.div (P.neg (P.div (P.log (P.div (P.natCast 4) (P.natCast 3) rfl) 72 95780971304118053647396689196894323976171195136475135 ⟨⟨339635044167191787579,1180591620717411303424⟩,⟨339635044167191787580,1180591620717411303424⟩⟩ rfl) (P.natCast 4) rfl)) (P.natCast 2) rfl) 72 5986310706507378352962293074805895248510699696029695 rfl) (P.div (P.sqrt (P.natCast 15) ⟨⟨4909589663493768410059244511484,1267650600228229401496703205376⟩,⟨4909589663493768410059244511485,1267650600228229401496703205376⟩⟩ rfl) (P.sqrt (P.natCast 8) ⟨⟨3585457342386312954798844046557,1267650600228229401496703205376⟩,⟨3585457342386312954798844046558,1267650600228229401496703205376⟩⟩ rfl) rfl)) (P.sqrt (P.mul (P.div (P.sub (P.natCast 7) P.one) (P.natCast 7) rfl) (P.sub (P.natCast 2) (P.div (P.sub (P.natCast 7) P.one) (P.natCast 7) rfl))) ⟨⟨1254648711908843863794154165837,1267650600228229401496703205376⟩,⟨1254648711908843863794154165838,1267650600228229401496703205376⟩⟩ rfl)) P.one)) (P.sub (P.div (P.natCast 15) (P.natCast 8) rfl) P.one) rfl)) rfl)

lemma d_three : three.d = 3 := by simp [d, k, s, n]
lemma d_four : four.d = 4 := by simp [d, k, s, n]; norm_num
lemma d_six : six.d = 6 := by simp [d, k, s, n]; norm_num

end OAI.NumberTheory.Beal.Cyclic.Fiber

end
end

/- OAI/NumberTheory/Beal/Cyclic/Rational.lean -/
section
noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic

open Real

namespace Fiber

variable {F : Fiber} {T U V m u v : ℕ} {r j : ℝ}

private def ν (p : Nat.Primes) (U : ℕ) : ℝ := U.factorization p.val

private lemma ν_nonneg (p : Nat.Primes) (U : ℕ) : 0 ≤ ν p U :=
  Nat.cast_nonneg _

private lemma ν_order (p : Nat.Primes) (full : Full u U) :
    ν p U = 0 ∨ (u : ℝ) ≤ ν p U := by
  by_cases hd : p.val ∣ U
  · exact .inr (Nat.cast_le.mpr (full _ p.property hd))
  · left; simp [ν, Nat.factorization_eq_zero_of_not_dvd hd]

private lemma ν_min (p : Nat.Primes) (h : PrimitiveSum T U V) :
    min (ν p U) (ν p V) = 0 := by
  unfold ν
  rw [← Nat.cast_min]
  change ((((U.factorization ⊓ V.factorization) : ℕ →₀ ℕ) p.val : ℕ) : ℝ) = 0
  rw [← Nat.factorization_gcd h.b_pos.ne' h.c_pos.ne', h.bc.gcd_eq_one]
  simp

private lemma pays_int (p : Nat.Primes) (pos : 0 < U) {X : ℤ} (absEq : X.natAbs = U)
    (full : Full u U) (nn : 0 ≤ r) (rate : 1 ≤ r*u + u / F.d) :
    F.Pays (X : PadicAlgCl p.val) (ν p U) (r * ν p U) := by
  have ne : X ≠ 0 := by omega
  have one : JExact (X : PadicAlgCl p.val) (ν p U) (ν p U - 1) := by
    rw [ν, Nat.factorization_def U p.property, ← absEq]
    exact .intCast ne
  refine ⟨ν_nonneg p U, one, ?_⟩
  rcases ν_order p full with e | large
  · simpa [e] using (JBound.intCast X).exact one.val
  · have := F.d_pos
    exact one.mono (sub_le_sub_left (rate.trans (by gcongr)) _)

private lemma signed (h : PrimitiveSum T U V) (full : Full m T) (hm : 2 ≤ m) :
    ∃ X Y : ℤ, X.natAbs = U ∧ Y.natAbs = V ∧ X - Y = T ∧ X ≠ -Y := by
  have ne : U ≠ V := by
    rintro rfl
    have u : U = 1 := by simpa using h.bc
    have t : T = 2 := by have := h.eqn; have := h.a_pos; omega
    rw [t] at full
    have lo := hm.trans (full 2 Nat.prime_two (dvd_refl _))
    simp [Nat.prime_two.factorization] at lo
  rcases h.eqn with e | e | e
  · exact ⟨U, -(V:ℤ), by omega⟩
  · exact ⟨U, V, by omega⟩
  · exact ⟨-(U:ℤ), -(V:ℤ), by omega⟩

private lemma on_PrimSum (global : Global Shape.Local)
    (h : PrimitiveSum T U V) (fT : Full m T) (fU : Full u U) (fV : Full v V)
    (good : F.Valid m j) (nn : 0 ≤ r)
    (rateU : 1 ≤ r*u + u / F.d) (rateV : F.d ≤ v)
    {A : ℝ} (big : 9 ≤ A)
    (top : log ((U : ℝ) ^ (2 / F.d) + (V : ℝ) ^ (2 / F.d)) ≤ A) :
    j * log T - r * log U ≤ A + F.expense 1 := by
  have m3 : 3 ≤ m := by exact_mod_cast good.min_three
  obtain ⟨X,Y,absX,absY,diff,opp⟩ := signed h fT (by omega)
  have fam : F.Family (fun _ : Unit => (X : Qbar)) (fun _ => (Y : Qbar)) := by
    have x : (X : Qbar) ≠ 0 := by exact_mod_cast show X ≠ 0 from by have := h.b_pos; omega
    have y : (Y : Qbar) ≠ 0 := by exact_mod_cast show Y ≠ 0 from by have := h.c_pos; omega
    have xy : (X : Qbar) ≠ Y := by exact_mod_cast show X ≠ Y from by have := h.a_pos; omega
    exact ⟨fun _ => x, fun _ => y, fun _ => xy, fun _ _ => by exact_mod_cast opp, by simp⟩
  rw [← Fintype.card_unit]
  refine bound global good fam
    (((HasPrimeSum.factorization T).const_mul j).sub
      ((HasPrimeSum.factorization U).const_mul r)) big ?_ ?_
  · intro σ i
    have norm (z : ℤ) : ‖σ z‖ = z.natAbs := by simp
    rw [arch, norm, norm, absX, absY]
    exact top
  · intro p σ
    rw [map_intCast, map_intCast]
    have inp : F.Input m j (X : PadicAlgCl p.val) Y (j * ν p T - r * ν p U) := by
      have tax := mul_nonneg nn (ν_nonneg p U)
      refine .mk (pays_int p h.b_pos absX fU nn rateU) ?_ (ν_min p h) ?_
        (ν_order p fT) tax le_rfl
      · exact (pays_int p h.c_pos absY fV (le_refl 0)
          (by simpa using (one_le_div F.d_pos).mpr rateV)).mono (by simpa using tax)
      · rw [← Int.cast_sub, diff, Int.cast_natCast, ν, Nat.factorization_def _ p.property]
        exact .natCast h.a_pos.ne'
    exact ⟨fun _ => _, fun _ => inp, by simp [ν]⟩

private lemma c6 (global : Global Shape.Local)
    (h : PrimitiveSum T U V) (fT : Full 3 T) (fU : Full 5 U) (fV : Full 6 V) :
    0.40026 * log T ≤
      log ((U : ℝ) ^ ((1:ℝ)/3) + (V : ℝ) ^ ((1:ℝ)/3)) + 3.002 + log U / 30 := by
  let A := log ((U : ℝ) ^ ((1:ℝ)/3) + (V : ℝ) ^ ((1:ℝ)/3))
  change _ ≤ A + _ + _
  rcases le_total 9 A with big | small
  · have g : six.Valid (3 : ℕ) 0.40026 := by exact_mod_cast valid_six
    have b := on_PrimSum global h fT fU fV g
      (show (0:ℝ) ≤ 1/30 from by norm_num)
      (by norm_num [d_six]) (by norm_num [d_six]) big
      (by rw [show 2 / six.d = 1/3 by norm_num [d_six]])
    linarith only [b, expense_six]
  · have tp := h.a_pos
    have a : (1/3)*log T ≤ A := by
      rw [← log_rpow (by positivity : 0 < (T : ℝ))]
      refine log_le_log (by positivity) (le_trans ?_
        (rpow_add_le_add_rpow (by positivity) (by positivity) (by norm_num) (by norm_num)))
      gcongr
      exact_mod_cast h.a_le
    linarith only [a,small, log_natCast_nonneg U]

private lemma bitlog {n : ℕ} (h : 2^n ≤ T) : n * log 2 ≤ log T := by
  rw [← log_pow]
  exact log_le_log (by positivity) (by exact_mod_cast h)

private lemma c4 (global : Global Shape.Local)
    (h : PrimitiveSum T U V) (fT : Full 4 T) (fU : Full 4 U) (fV : Full 4 V)
    (eq : T = U + V) :
    T < 2^74 := by
  by_contra! ge
  have low : 74 * log 2 ≤ log T := by exact_mod_cast bitlog ge
  have g : four.Valid (4 : ℕ) 0.54638 := by exact_mod_cast valid_four
  have tp := h.a_pos
  have up := h.b_pos
  have big : 9 ≤ (log 2 + log T)/2 := by linarith only [low,log_two_gt_d9]
  have top : log ((U : ℝ) ^ (2/four.d) + (V : ℝ) ^ (2/four.d))
      ≤ (log 2 + log T)/2 := by
    rw [show 2/four.d = 1/2 by norm_num [d_four], ← sqrt_eq_rpow,
      ← sqrt_eq_rpow, ← log_mul (by norm_num) (by positivity),
      ← log_sqrt (by positivity), eq, Nat.cast_add]
    refine log_le_log (by positivity) (le_sqrt_of_sq_le ?_)
    linarith only [sq_nonneg (√(U:ℝ) - √(V:ℝ)),
      sq_sqrt (Nat.cast_nonneg U), sq_sqrt (Nat.cast_nonneg V)]
  have b := on_PrimSum global h fT fU fV g le_rfl
    (by norm_num [d_four]) (by norm_num [d_four]) big top
  linarith only [b, expense_four, low, log_two_gt_d9]

private lemma c3 (global : Global Shape.Local)
    (h : PrimitiveSum T U V) (fT : Full 7 T) (fU : Full 3 U) (fV : Full 3 V)
    (le : max U V ≤ 2*T) :
    max T (max U V) < 2^112 := by
  by_contra! ge
  have tp := h.a_pos
  have up := h.b_pos
  have low : 112 * log 2 ≤ log 2 + log T := by
    have l := bitlog (show 2^112 ≤ 2*T from ge.trans (max_le (by omega) le))
    push_cast at l
    rwa [log_mul (by norm_num) (by positivity)] at l
  have big : 9 ≤ log 2 + (2/3)*(log 2 + log T) := by
    linarith only [low,log_two_gt_d9]
  have top : log ((U : ℝ) ^ (2/three.d) + (V : ℝ) ^ (2/three.d))
      ≤ log 2 + (2/3)*(log 2 + log T) := by
    rw [d_three, ← log_mul (by norm_num : (2:ℝ)≠0) (by positivity : (T:ℝ)≠0),
      ← log_rpow (by positivity), ← log_mul (by norm_num) (by positivity)]
    apply log_le_log (by positivity)
    rw [two_mul]
    obtain ⟨u,v⟩ := max_le_iff.mp le
    gcongr
    · exact_mod_cast u
    · exact_mod_cast v
  have g : three.Valid (7 : ℕ) 0.70260 := by exact_mod_cast valid_three
  have b := on_PrimSum global h fT fU fV g le_rfl
    (by norm_num [d_three]) (by norm_num [d_three]) big top
  linarith only [b, expense_three, low, log_two_gt_d9]

end Fiber

theorem rationalBounds (global : Global Shape.Local) : RationalBounds where
  c4_lt h fT fU fV := by
    rcases h.eqn with e|e|e
    · have := Fiber.c4 global h fT fU fV e
      omega
    · have := Fiber.c4 global h.bac fU fT fV e
      omega
    · have := Fiber.c4 global h.cab fV fT fU e
      omega
  c6 := Fiber.c6 global
  c3_lt := Fiber.c3 global

end OAI.NumberTheory.Beal.Cyclic

end
end
