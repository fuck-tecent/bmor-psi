import Mathlib.Tactic.Ring
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ArithmeticLifts
import Mathlib.Algebra.Order.Ring.Int
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.DiagonalTransfer
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.SDiff
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Order.Filter.AtTopBot.Finite
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.Order.Floor.Ring
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.HermitianEigenvector
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/GiantReversalRows.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

 structure GiantRows (R : Type*) where
  a : R
  b : R
  c : R
  d : R

theorem GiantRows.ext {R : Type*} {lhs rhs : GiantRows R}
    (ha : lhs.a = rhs.a) (hb : lhs.b = rhs.b)
    (hc : lhs.c = rhs.c) (hd : lhs.d = rhs.d) : lhs = rhs := by
  cases lhs
  cases rhs
  cases ha
  cases hb
  cases hc
  cases hd
  rfl

namespace GiantRows

variable {R : Type*} [CommRing R]

def identity : GiantRows R := ⟨1, 0, 0, 1⟩

def det (T : GiantRows R) : R := T.a * T.d - T.b * T.c

def eval (T : GiantRows R) (x y : R) : R × R :=
  (T.a * x + T.b * y, T.c * x + T.d * y)

def reverse (T : GiantRows R) (left : Bool) (v w u : Rˣ) : GiantRows R :=
  if left then
    ⟨T.a, T.b, (u⁻¹ : Rˣ) * ((v : R) * T.c - (w : R) * T.a),
      (u⁻¹ : Rˣ) * ((v : R) * T.d - (w : R) * T.b)⟩
  else
    ⟨(u⁻¹ : Rˣ) * ((v : R) * T.c - (w : R) * T.a),
      (u⁻¹ : Rˣ) * ((v : R) * T.d - (w : R) * T.b), T.c, T.d⟩

theorem eval_reverse (T : GiantRows R) (left : Bool) (v w u : Rˣ) (x y : R) :
    (T.reverse left v w u).eval x y =
      if left then ((T.eval x y).1,
        (u⁻¹ : Rˣ) * ((v : R) * (T.eval x y).2 - (w : R) * (T.eval x y).1))
      else ((u⁻¹ : Rˣ) * ((v : R) * (T.eval x y).2 - (w : R) * (T.eval x y).1),
        (T.eval x y).2) := by
  cases left <;> simp only [reverse, Bool.false_eq_true, ite_false, ite_true, eval]
  · congr 1
    ring
  · congr 1
    ring

theorem det_reverse (T : GiantRows R) (left : Bool) (v w u : Rˣ) :
    (T.reverse left v w u).det =
      (if left then (u⁻¹ : Rˣ) * (v : R) else -(u⁻¹ : Rˣ) * (w : R)) * T.det := by
  cases left <;> simp only [reverse, Bool.false_eq_true, ite_false, ite_true, det] <;> ring

theorem isUnit_det_reverse (T : GiantRows R) (hT : IsUnit T.det)
    (left : Bool) (v w u : Rˣ) : IsUnit (T.reverse left v w u).det := by
  rw [det_reverse]
  apply IsUnit.mul _ hT
  cases left
  · exact (u⁻¹).isUnit.neg.mul w.isUnit
  · exact (u⁻¹).isUnit.mul v.isUnit

theorem numerator_nonzero {K : Type*} [Field K] (T : GiantRows K)
    (hT : T.det ≠ 0) (v w : Kˣ) :
    (v : K) * T.c - (w : K) * T.a ≠ 0 ∨
      (v : K) * T.d - (w : K) * T.b ≠ 0 := by
  by_contra h
  simp only [not_or, not_not] at h
  obtain ⟨ha, hb⟩ := h
  have he : (v : K) * T.det = 0 := by
    dsimp [det]
    linear_combination T.a * hb - T.b * ha
  exact mul_ne_zero (Units.ne_zero v) hT he

end GiantRows

structure GiantReversal (R : Type*) [CommRing R] where
  left : Bool
  v : Rˣ
  w : Rˣ
  u : Rˣ

def giantAncestorRows {R : Type*} [CommRing R] : List (GiantReversal R) → GiantRows R
  | [] => GiantRows.identity
  | s :: steps => (giantAncestorRows steps).reverse s.left s.v s.w s.u

theorem giantAncestorRows_isUnit_det {R : Type*} [CommRing R]
    (steps : List (GiantReversal R)) : IsUnit (giantAncestorRows steps).det := by
  induction steps with
  | nil => simp [giantAncestorRows, GiantRows.identity, GiantRows.det]
  | cons s steps ih => exact GiantRows.isUnit_det_reverse _ ih s.left s.v s.w s.u

theorem giantAncestorRows_numerator_nonzero {p : ℕ} [Fact p.Prime]
    (steps : List (GiantReversal (ZMod p))) (v w : (ZMod p)ˣ) :
    (v : ZMod p) * (giantAncestorRows steps).c -
      (w : ZMod p) * (giantAncestorRows steps).a ≠ 0 ∨
    (v : ZMod p) * (giantAncestorRows steps).d -
      (w : ZMod p) * (giantAncestorRows steps).b ≠ 0 :=
  GiantRows.numerator_nonzero _ (giantAncestorRows_isUnit_det steps).ne_zero v w

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TransferGraph.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

def transferCopySign (t : Bool) : ℤ := if t then 1 else -1


def transferredGraph {H Y : Type*}
    (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ) :
    ((Bool × H) ⊕ Y) → ((Bool × H) ⊕ Y) → ℤ
  | .inl (t, h), .inl (u, k) =>
      if t = u then transferCopySign t * b (some (.inl h)) (some (.inl k))
      else transferCopySign t * b (some (.inl h)) none
  | .inl (t, h), .inr y => transferCopySign t * b (some (.inl h)) (some (.inr y))
  | .inr y, .inl (t, h) => transferCopySign t * b (some (.inr y)) (some (.inl h))
  | .inr _, .inr _ => 0

def RegularGraphRow {I : Type*} (b : I → I → ℤ) (i : I) (ε : ℤ) : Prop :=
  ∀ j, j ≠ i → b i j = ε

theorem transferredGraph_regular {H Y : Type*}
    (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ) (h : H) (ε : ℤ)
    (hr : RegularGraphRow b (some (.inl h)) ε) (t : Bool) :
    RegularGraphRow (transferredGraph b) (.inl (t, h)) (transferCopySign t * ε) := by
  intro j hj
  cases j with
  | inl q =>
    rcases q with ⟨u, k⟩
    by_cases htu : t = u
    · subst u
      have hkh : k ≠ h := by
        intro he
        subst k
        exact hj rfl
      simp only [transferredGraph, ite_true]
      rw [hr _ (by simpa only [ne_eq, Option.some.injEq, Sum.inl.injEq] using hkh)]
    · simp only [transferredGraph, htu, ite_false]
      rw [hr _ (by simp)]
  | inr y =>
    simp only [transferredGraph]
    rw [hr _ (by simp)]

theorem transferredGraph_diagonal {H Y : Type*}
    (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ) (hb : ∀ i, b i i = 0) :
    ∀ i, transferredGraph b i i = 0 := by
  intro i
  cases i with
  | inl q => simp [transferredGraph, hb]
  | inr y => rfl


theorem transferredGraph_common_column {H Y : Type*}
    (b : Option (H ⊕ Y) → Option (H ⊕ Y) → ℤ) (K : Set H)
    (hc : ∀ i : Option (H ⊕ Y), (∀ h ∈ K, i ≠ some (.inl h)) →
      ∀ h ∈ K, ∀ k ∈ K, b i (some (.inl h)) = b i (some (.inl k)))
    (t : Bool) (i : (Bool × H) ⊕ Y)
    (hi : ∀ h ∈ K, i ≠ .inl (t, h)) :
    ∀ h ∈ K, ∀ k ∈ K,
      transferredGraph b i (.inl (t, h)) = transferredGraph b i (.inl (t, k)) := by
  intro h hh k hk
  cases i with
  | inl q =>
    rcases q with ⟨u, j⟩
    by_cases hut : u = t
    · subst u
      have hj : ∀ a ∈ K, some (Sum.inl j : H ⊕ Y) ≠ some (.inl a) := by
        intro a ha he
        have he' : j = a := by simpa only [Option.some.injEq, Sum.inl.injEq] using he
        subst a
        exact hi j ha rfl
      simp only [transferredGraph, ite_true]
      rw [hc _ hj h hh k hk]
    · simp only [transferredGraph, hut, ite_false]
  | inr y =>
    simp only [transferredGraph]
    rw [hc _ (by intro a _; simp) h hh k hk]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TransferOutputSupport.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann


theorem transfer_output_support (M L R Y V : ℕ) (v w s : ℤ)
    (hs : s ≠ 0) (hsV : s.natAbs ≤ V)
    (hrel : v * R - w * L = s * M)
    (hLY : L.Coprime Y) (hRY : R.Coprime Y)
    (hlargeL : ∀ q, q.Prime → q ∣ L → V < q)
    (hlargeR : ∀ q, q.Prime → q ∣ R → V < q)
    (hlargeY : ∀ q, q.Prime → q ∣ Y → V < q)
    (hunit : ∀ q, q.Prime → q ∣ L → q ∣ R → IsCoprime (q : ℤ) (M : ℤ)) :
    L.Coprime R ∧ L.Coprime Y ∧ R.Coprime Y ∧
      (L * R * Y).Coprime s.natAbs := by
  have hLR := transferred_products_coprime L R v w s M hs hrel
    (fun q hq hqL _ => hsV.trans_lt (hlargeL q hq hqL)) hunit
  have hL := large_prime_factors_coprime_frequency L s hs
    (fun q hq hqL => hsV.trans_lt (hlargeL q hq hqL))
  have hR := large_prime_factors_coprime_frequency R s hs
    (fun q hq hqR => hsV.trans_lt (hlargeR q hq hqR))
  have hY := large_prime_factors_coprime_frequency Y s hs
    (fun q hq hqY => hsV.trans_lt (hlargeY q hq hqY))
  exact ⟨hLR, hLY, hRY, (hL.mul_left hR).mul_left hY⟩


theorem common_prime_pivot_unit (M L R : ℕ) (hLM : L.Coprime M)
    (q : ℕ) (_hq : q.Prime) (hqL : q ∣ L) (_hqR : q ∣ R) :
    IsCoprime (q : ℤ) (M : ℤ) := by
  have hqM : q.Coprime M := hLM.coprime_dvd_left hqL
  exact Int.isCoprime_iff_gcd_eq_one.mpr (by
    simpa only [Int.gcd_natCast_natCast] using hqM)

theorem transfer_output_support_of_ranges (M L R Y B H V : ℕ)
    (hM : 0 < M) (v w s : ℤ) (hs : s ≠ 0)
    (hv : v.natAbs ≤ B) (hw : w.natAbs ≤ B) (hL : L ≤ H) (hR : R ≤ H)
    (hscale : 2 * B * H ≤ V * M) (hrel : v * R - w * L = s * M)
    (hLM : L.Coprime M) (hLY : L.Coprime Y) (hRY : R.Coprime Y)
    (hlargeL : ∀ q, q.Prime → q ∣ L → V < q)
    (hlargeR : ∀ q, q.Prime → q ∣ R → V < q)
    (hlargeY : ∀ q, q.Prime → q ∣ Y → V < q) :
    s.natAbs ≤ V ∧ L.Coprime R ∧ L.Coprime Y ∧ R.Coprime Y ∧
      (L * R * Y).Coprime s.natAbs := by
  have hsV := transferred_frequency_bound M L R B H V s v w hM hv hw hL hR hscale hrel
  exact ⟨hsV, transfer_output_support M L R Y V v w s hs hsV hrel hLY hRY
    hlargeL hlargeR hlargeY (common_prime_pivot_unit M L R hLM)⟩

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FiniteEnumeration.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem finite_univ_canonical {A : Type*} [Finite A] (F : Fintype A) :
    @Finset.univ A F = @Finset.univ A (Fintype.ofFinite A) := by
  cases Subsingleton.elim F (Fintype.ofFinite A)
  rfl

theorem finset_sdiff_canonical {A : Type*} (d : DecidableEq A) (s t : Finset A) :
    @SDiff.sdiff (Finset A) (@Finset.instSDiff A d) s t =
      @SDiff.sdiff (Finset A) (@Finset.instSDiff A (Classical.decEq A)) s t := by
  cases Subsingleton.elim d (Classical.decEq A)
  rfl

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/RepeatedPrior.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators

theorem repeated_prior_weight_le {I : Type*} [DecidableEq I]
    (S : Finset I) (i : I) (hi : i ∈ S) (μ : I → ℝ) (b E : ℝ)
    (hb : 2 ≤ b) (hμ : ∀ j ∈ S, 0 ≤ μ j)
    (hbound : ∀ j ∈ S.erase i, b * μ j ≤ E) :
    (∏ j ∈ S, b * μ j) / (b - 1) ≤ 2 * μ i * E ^ (S.card - 1) := by
  have hb0 : 0 ≤ b := by linarith
  have hb1 : 0 < b - 1 := by linarith
  have hprod : (∏ j ∈ S.erase i, b * μ j) ≤ E ^ (S.card - 1) := by
    have h := Finset.prod_le_prod₀
      (fun j hj => mul_nonneg hb0 (hμ j (Finset.mem_of_mem_erase hj))) hbound
    simpa only [Finset.prod_const, Finset.card_erase_of_mem hi] using h
  have hquot : b / (b - 1) ≤ 2 := by
    apply (div_le_iff₀ hb1).mpr
    linarith
  calc
    _ = (b / (b - 1)) * μ i * ∏ j ∈ S.erase i, b * μ j := by
      rw [← Finset.prod_erase_mul S (fun j => b * μ j) hi]
      ring
    _ ≤ 2 * μ i * ∏ j ∈ S.erase i, b * μ j :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hquot (hμ i hi))
        (Finset.prod_nonneg fun j hj => mul_nonneg hb0 (hμ j (Finset.mem_of_mem_erase hj)))
    _ ≤ _ := mul_le_mul_of_nonneg_left hprod (mul_nonneg (by norm_num) (hμ i hi))

theorem repeated_prior_sum_le {I B : Type*} [DecidableEq I]
    (S : Finset I) (i : I) (hi : i ∈ S) (P : Finset B)
    (μ : I → B → ℝ) (value : B → ℝ) (E : ℝ) (hE : 0 ≤ E)
    (hb : ∀ b ∈ P, 2 ≤ value b) (hμ : ∀ j ∈ S, ∀ b ∈ P, 0 ≤ μ j b)
    (hbound : ∀ j ∈ S.erase i, ∀ b ∈ P, value b * μ j b ≤ E)
    (hmass : (∑ b ∈ P, μ i b) ≤ 1) :
    (∑ b ∈ P, (∏ j ∈ S, value b * μ j b) / (value b - 1)) ≤
      2 * E ^ (S.card - 1) := by
  calc
    _ ≤ ∑ b ∈ P, 2 * μ i b * E ^ (S.card - 1) := by
      apply Finset.sum_le_sum
      intro b hbP
      exact repeated_prior_weight_le S i hi (fun j => μ j b) (value b) E (hb b hbP)
        (fun j hj => hμ j hj b hbP) (fun j hj => hbound j hj b hbP)
    _ = 2 * (∑ b ∈ P, μ i b) * E ^ (S.card - 1) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ _ := by
      have hp : 0 ≤ E ^ (S.card - 1) := pow_nonneg hE _
      nlinarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/FactorialExponential.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

theorem factorial_exp_lower {n : ℕ} (hn : 1 ≤ n) :
    Real.exp ((n : ℝ) * Real.log n - n) ≤ (n.factorial : ℝ) := by
  have h := Stirling.le_log_factorial_stirling (show n ≠ 0 by omega)
  have hlog : 0 ≤ Real.log (n : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hn)
  have hpi : 0 ≤ Real.log (2 * Real.pi) :=
    Real.log_nonneg (by linarith [Real.two_le_pi])
  calc
    _ ≤ Real.exp (Real.log (n.factorial : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    _ = _ := Real.exp_log (by exact_mod_cast Nat.factorial_pos n)

theorem factorial_exp_upper {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp ((n : ℝ) * Real.log n) := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hn
  rw [Real.exp_nat_mul, Real.exp_log hn0]
  exact_mod_cast Nat.factorial_le_pow n


theorem block_factorial_ratio {r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    (m.factorial : ℝ) ^ r / ((r * m).factorial : ℝ) ≤
      Real.exp ((r : ℝ) * m * (1 - Real.log r)) := by
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hr
  have hm0 : 0 < (m : ℝ) := by exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one hm
  have hu : (m.factorial : ℝ) ^ r ≤ Real.exp ((r : ℝ) * m * Real.log m) := by
    have h := pow_le_pow_left₀ (show (0 : ℝ) ≤ m.factorial by positivity)
      (factorial_exp_upper hm) r
    rw [← Real.exp_nat_mul] at h
    convert h using 1
    congr 1
    ring
  have hl := factorial_exp_lower (Nat.mul_pos (by omega : 0 < r) (by omega : 0 < m))
  simp only [Nat.cast_mul, Real.log_mul (ne_of_gt hr0) (ne_of_gt hm0)] at hl
  apply (div_le_iff₀ (show (0 : ℝ) < (r * m).factorial by positivity)).mpr
  calc
    _ ≤ Real.exp ((r : ℝ) * m * Real.log m) := hu
    _ = Real.exp ((r : ℝ) * m * (1 - Real.log r)) *
        Real.exp ((r : ℝ) * m * (Real.log r + Real.log m) - (r : ℝ) * m) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hl (Real.exp_nonneg _)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/BackwardTargets.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

def backwardTargets : List ℝ → List ℝ
  | [] => []
  | c :: cs => let ts := backwardTargets cs; (c + ts.sum) :: ts

theorem backwardTargets_length (cs : List ℝ) : (backwardTargets cs).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [backwardTargets, List.length_cons, ih]

theorem backwardTargets_sum_cons (c : ℝ) (cs : List ℝ) :
    (backwardTargets (c :: cs)).sum = c + 2 * (backwardTargets cs).sum := by
  simp only [backwardTargets, List.sum_cons]
  ring

theorem backwardTargets_drop (cs : List ℝ) (n : ℕ) :
    (backwardTargets cs).drop n = backwardTargets (cs.drop n) := by
  induction n generalizing cs with
  | zero => simp
  | succ n ih =>
    cases cs with
    | nil => simp [backwardTargets]
    | cons c cs => simpa only [backwardTargets, List.drop_succ_cons] using ih cs

theorem backwardTargets_get (cs : List ℝ) (i : ℕ) (hi : i < cs.length) :
    (backwardTargets cs)[i]'(by rw [backwardTargets_length]; exact hi) =
      cs[i] + ((backwardTargets cs).drop (i + 1)).sum := by
  induction cs generalizing i with
  | nil => simp at hi
  | cons c cs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simpa only [backwardTargets, List.getElem_cons_succ, List.drop_succ_cons] using
        ih i (by simpa using hi)

theorem backwardTargets_nonneg (cs : List ℝ) (hcs : ∀ c ∈ cs, 0 ≤ c) :
    ∀ t ∈ backwardTargets cs, 0 ≤ t := by
  induction cs with
  | nil => simp [backwardTargets]
  | cons c cs ih =>
    have hc : 0 ≤ c := hcs c (by simp)
    have htail : ∀ x ∈ cs, 0 ≤ x := fun x hx => hcs x (by simp [hx])
    intro t ht
    simp only [backwardTargets, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact add_nonneg hc (List.sum_nonneg (ih htail))
    · exact ih htail t ht

theorem backwardTargets_sum_upper (cs : List ℝ) (C : ℝ)
    (hcs : ∀ c ∈ cs, c ≤ C) :
    (backwardTargets cs).sum ≤ C * ((2 : ℝ) ^ cs.length - 1) := by
  induction cs with
  | nil => simp [backwardTargets]
  | cons c cs ih =>
    have hc := hcs c (by simp)
    have ht := ih (fun x hx => hcs x (by simp [hx]))
    rw [backwardTargets_sum_cons, List.length_cons, pow_succ]
    linarith


theorem backwardTargets_lower_last (cs : List ℝ) (hne : cs ≠ [])
    (hcs : ∀ c ∈ cs, 0 ≤ c) :
    ∀ t ∈ backwardTargets cs, cs.getLast hne ≤ t := by
  induction cs with
  | nil => exact False.elim (hne rfl)
  | cons c cs ih =>
    cases cs with
    | nil => simp [backwardTargets]
    | cons d ds =>
      have htail : ∀ x ∈ d :: ds, 0 ≤ x := fun x hx => hcs x (by simp [hx])
      have hlast := ih (by simp) htail
      have hnonneg := backwardTargets_nonneg (d :: ds) htail
      have hhead : d + (backwardTargets ds).sum ∈ backwardTargets (d :: ds) := by
        simp [backwardTargets]
      have hsum := List.single_le_sum hnonneg _ hhead
      have hlow := hlast _ hhead
      intro t ht
      change t ∈ (c + (backwardTargets (d :: ds)).sum) :: backwardTargets (d :: ds) at ht
      rcases List.mem_cons.mp ht with rfl | ht
      · have hc := hcs c (by simp)
        simpa only [List.getLast_cons_cons] using hlow.trans (by linarith :
          d + (backwardTargets ds).sum ≤ c + (backwardTargets (d :: ds)).sum)
      · simpa only [List.getLast_cons_cons] using hlast t ht

theorem backwardTargets_each_upper (cs : List ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hcs : ∀ c ∈ cs, 0 ≤ c ∧ c ≤ C) :
    ∀ t ∈ backwardTargets cs, t ≤ C * (2 : ℝ) ^ cs.length := by
  intro t ht
  have hsum := backwardTargets_sum_upper cs C (fun c hc => (hcs c hc).2)
  have hsingle := List.single_le_sum (backwardTargets_nonneg cs (fun c hc => (hcs c hc).1)) t ht
  linarith

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TransferGapRanges.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped Topology

noncomputable def transferErrorScale (Δ m : ℝ) (j : ℕ) : ℝ :=
  (2 : ℝ) ^ j * Δ + 2 * (4 : ℝ) ^ j * Real.sqrt m

noncomputable def transferNextGap (Δ m : ℝ) (j : ℕ) : ℝ :=
  (2 : ℝ) ^ j * Δ + (4 : ℝ) ^ (j + 1) * Real.sqrt m

theorem transfer_gap_minus_error (Δ m : ℝ) (j : ℕ) :
    transferNextGap Δ m j - transferErrorScale Δ m j =
      2 * (4 : ℝ) ^ j * Real.sqrt m := by
  simp only [transferNextGap, transferErrorScale, pow_succ]
  ring

theorem transfer_error_reserve (Δ m : ℝ) (j : ℕ) :
    transferErrorScale Δ m (j + 1) -
        (transferErrorScale Δ m j + transferNextGap Δ m j) =
      2 * (4 : ℝ) ^ j * Real.sqrt m := by
  simp only [transferNextGap, transferErrorScale, pow_succ]
  ring


theorem eventually_transfer_reserve (C : ℝ) :
    ∀ᶠ m : ℝ in atTop, ∀ Δ : ℝ, ∀ j : ℕ,
      Real.log 4 + 2 * C < transferNextGap Δ m j - transferErrorScale Δ m j ∧
      Real.log 4 + 2 * C < transferErrorScale Δ m (j + 1) -
        (transferErrorScale Δ m j + transferNextGap Δ m j) := by
  filter_upwards [Real.tendsto_sqrt_atTop.eventually (eventually_gt_atTop
    ((Real.log 4 + 2 * C) / 2))] with m hm
  intro Δ j
  have hp : 1 ≤ (4 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  have hr := Real.sqrt_nonneg m
  have hh : Real.log 4 + 2 * C < 2 * (4 : ℝ) ^ j * Real.sqrt m := by nlinarith
  rw [transfer_gap_minus_error, transfer_error_reserve]
  exact ⟨hh, hh⟩

theorem transfer_integer_rigidity_gap (K B R : ℕ) (T Δ E C : ℝ)
    (hK : (K : ℝ) ≤ Real.exp (T + C)) (hB : (B : ℝ) ≤ Real.exp E)
    (hR : Real.exp (T + Δ - C) ≤ R) (hgap : Real.log 2 + 2 * C < Δ - E) :
    2 * K * B < R := by
  have h : (2 : ℝ) * K * B < R := by
    calc
      _ ≤ 2 * Real.exp (T + C) * Real.exp E := by gcongr
      _ = Real.exp (Real.log 2 + (T + C) + E) := by
        simp only [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ < Real.exp (T + Δ - C) := Real.exp_lt_exp.mpr (by linarith)
      _ ≤ R := hR
  exact_mod_cast h


theorem transfer_integer_frequency_cutoff (M H B V : ℕ) (T Δ E E' C : ℝ)
    (hM : Real.exp (T - C) ≤ M) (hH : (H : ℝ) ≤ Real.exp (T + Δ + C))
    (hB : (B : ℝ) ≤ Real.exp E) (hV : Real.exp E' ≤ 2 * V)
    (hgap : Real.log 4 + 2 * C + E + Δ ≤ E') :
    2 * B * H ≤ V * M := by
  have hhalf : Real.exp E' / 2 ≤ (V : ℝ) := by linarith
  have h : (2 : ℝ) * B * H ≤ V * M := by
    calc
      _ ≤ 2 * Real.exp E * Real.exp (T + Δ + C) := by gcongr
      _ = Real.exp (Real.log 2 + E + (T + Δ + C)) := by
        simp only [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ ≤ Real.exp (E' - Real.log 2 + (T - C)) := Real.exp_le_exp.mpr (by
        have hlog : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          norm_num
        rw [hlog] at hgap
        linarith)
      _ = (Real.exp E' / 2) * Real.exp (T - C) := by
        rw [Real.exp_add, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ ≤ V * M := mul_le_mul hhalf hM (Real.exp_pos _).le (Nat.cast_nonneg _)
  exact_mod_cast h

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TransferRoundedCutoffs.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter
open scoped Topology

noncomputable def naturalTransferCutoff (Δ m : ℝ) (j : ℕ) : ℕ :=
  ⌊Real.exp (transferErrorScale Δ m j)⌋₊

noncomputable def naturalProductCap (T : ℝ) : ℕ := ⌊Real.exp T⌋₊

theorem natural_exp_cutoff_bounds (E : ℝ) (hE : Real.log 2 ≤ E) :
    0 < ⌊Real.exp E⌋₊ ∧ (⌊Real.exp E⌋₊ : ℝ) ≤ Real.exp E ∧
      Real.exp E ≤ 2 * (⌊Real.exp E⌋₊ : ℝ) := by
  have hexp : (2 : ℝ) ≤ Real.exp E := by
    calc
      _ = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp E := Real.exp_le_exp.mpr hE
  have hn : 1 ≤ ⌊Real.exp E⌋₊ := (Nat.one_le_floor_iff _).mpr (by linarith)
  have hnR : (1 : ℝ) ≤ ⌊Real.exp E⌋₊ := by exact_mod_cast hn
  exact ⟨hn, Nat.floor_le (Real.exp_pos _).le, by linarith [Nat.lt_floor_add_one (Real.exp E)]⟩


theorem eventually_transfer_integer_ranges (C : ℝ) :
    ∀ᶠ m : ℝ in atTop, ∀ Δ : ℝ, 0 ≤ Δ → ∀ j : ℕ, ∀ T : ℝ,
      ∀ M R : ℕ,
      Real.exp (T - C) ≤ M → Real.exp (T + transferNextGap Δ m j - C) ≤ R →
      2 * naturalProductCap (T + C) * naturalTransferCutoff Δ m j < R ∧
      2 * naturalTransferCutoff Δ m j * naturalProductCap (T + transferNextGap Δ m j + C) ≤
        naturalTransferCutoff Δ m (j + 1) * M := by
  filter_upwards [eventually_transfer_reserve C,
    Real.tendsto_sqrt_atTop.eventually (eventually_ge_atTop (Real.log 2 / 2))] with m hm hsqrt
  intro Δ hΔ j T M R hM hR
  obtain ⟨hgap, hnext⟩ := hm Δ j
  have hlog : Real.log (2 : ℝ) ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
  have hfloor (x : ℝ) : (naturalProductCap x : ℝ) ≤ Real.exp x :=
    Nat.floor_le (Real.exp_pos _).le
  have hB : (naturalTransferCutoff Δ m j : ℝ) ≤ Real.exp (transferErrorScale Δ m j) :=
    Nat.floor_le (Real.exp_pos _).le
  have hE : Real.log 2 ≤ transferErrorScale Δ m (j + 1) := by
    have hp : 1 ≤ (4 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num)
    have hD : 0 ≤ (2 : ℝ) ^ (j + 1) * Δ := mul_nonneg (by positivity) hΔ
    have hs0 := Real.sqrt_nonneg m
    unfold transferErrorScale
    nlinarith
  have hV := (natural_exp_cutoff_bounds (transferErrorScale Δ m (j + 1)) hE).2.2
  constructor
  · exact transfer_integer_rigidity_gap _ _ R T (transferNextGap Δ m j)
      (transferErrorScale Δ m j) C (hfloor _) hB hR (by linarith)
  · exact transfer_integer_frequency_cutoff M _ _ _ T (transferNextGap Δ m j)
      (transferErrorScale Δ m j) (transferErrorScale Δ m (j + 1)) C hM (hfloor _) hB hV
      (by linarith)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeProductMatching.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem prime_dvd_prime_product {I : Type*} [Fintype I]
    (p : I → ℕ) (hp : ∀ i, (p i).Prime) (q : ℕ) (hq : q.Prime)
    (hd : q ∣ ∏ i, p i) : ∃ i, q = p i := by
  obtain ⟨i, _, hi⟩ := (hq.prime.dvd_finsetProd_iff p).mp hd
  exact ⟨i, ((Nat.dvd_prime (hp i)).mp hi).resolve_left hq.ne_one⟩

theorem prime_product_matching_exists_unique {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℕ) (q : J → ℕ) (hp : ∀ i, (p i).Prime) (hq : ∀ j, (q j).Prime)
    (hinjp : Function.Injective p) (hinjq : Function.Injective q)
    (hprod : (∏ i, p i) = ∏ j, q j) : ∃! e : I ≃ J, ∀ i, p i = q (e i) := by
  have hex : ∀ i, ∃ j, p i = q j := by
    intro i
    apply prime_dvd_prime_product q hq (p i) (hp i)
    rw [← hprod]
    exact Finset.dvd_prod_of_mem p (Finset.mem_univ i)
  let f : I → J := fun i => Classical.choose (hex i)
  have hf : ∀ i, p i = q (f i) := fun i => Classical.choose_spec (hex i)
  have hfi : Function.Injective f := by
    intro i i' he
    apply hinjp
    rw [hf i, hf i', he]
  have hfs : Function.Surjective f := by
    intro j
    obtain ⟨i, hi⟩ := prime_dvd_prime_product p hp (q j) (hq j) (by
      rw [hprod]
      exact Finset.dvd_prod_of_mem q (Finset.mem_univ j))
    refine ⟨i, hinjq ?_⟩
    exact (hf i).symm.trans hi.symm
  refine ⟨Equiv.ofBijective f ⟨hfi, hfs⟩, hf, ?_⟩
  intro e he
  apply Equiv.ext
  intro i
  exact hinjq ((he i).symm.trans (hf i))

theorem prime_product_eq_iff_matching {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℕ) (q : J → ℕ) (hp : ∀ i, (p i).Prime) (hq : ∀ j, (q j).Prime)
    (hinjp : Function.Injective p) (hinjq : Function.Injective q) :
    (∏ i, p i) = (∏ j, q j) ↔ ∃! e : I ≃ J, ∀ i, p i = q (e i) := by
  constructor
  · exact prime_product_matching_exists_unique p q hp hq hinjp hinjq
  · rintro ⟨e, he, _⟩
    calc
      _ = ∏ i, q (e i) := Finset.prod_congr rfl (fun i _ => he i)
      _ = _ := e.prod_comp q


theorem diagonal_prime_matching {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℕ) (q : J → ℕ) (hp : ∀ i, (p i).Prime) (hq : ∀ j, (q j).Prime)
    (hinjp : Function.Injective p) (hinjq : Function.Injective q)
    (v w : ℤ) (hv : v ≠ 0) (hw : w ≠ 0)
    (hvp : ∀ i, v.natAbs < p i) (hwq : ∀ j, w.natAbs < q j) :
    v * (∏ j, q j : ℕ) = w * (∏ i, p i : ℕ) ↔
      v = w ∧ ∃! e : I ≃ J, ∀ i, p i = q (e i) := by
  constructor
  · intro h
    have hl : 0 < ∏ i, p i := Finset.prod_pos (fun i _ => (hp i).pos)
    have hd := diagonal_products_equal (∏ i, p i) (∏ j, q j) hl v w hv hw h
      (fun r hr hd => by obtain ⟨i, rfl⟩ := prime_dvd_prime_product p hp r hr hd; exact hvp i)
      (fun r hr hd => by obtain ⟨j, rfl⟩ := prime_dvd_prime_product q hq r hr hd; exact hwq j)
    exact ⟨hd.2, prime_product_matching_exists_unique p q hp hq hinjp hinjq hd.1⟩
  · rintro ⟨rfl, hmatch⟩
    rw [(prime_product_eq_iff_matching p q hp hq hinjp hinjq).mpr hmatch]


theorem prime_product_matching_sum {I J : Type*} [Fintype I] [Fintype J]
    (p : I → ℕ) (q : J → ℕ) (hp : ∀ i, (p i).Prime) (hq : ∀ j, (q j).Prime)
    (hinjp : Function.Injective p) (hinjq : Function.Injective q) (z : ℂ) :
    (if (∏ i, p i) = ∏ j, q j then z else 0) =
      ∑ e : I ≃ J, if ∀ i, p i = q (e i) then z else 0 := by
  by_cases h : (∏ i, p i) = ∏ j, q j
  · obtain ⟨e, he, hu⟩ := prime_product_matching_exists_unique p q hp hq hinjp hinjq h
    rw [ite_eq_left h, Finset.sum_eq_single e]
    · exact (ite_eq_left he).symm
    · intro e' _ hne
      rw [ite_eq_right (fun he' => hne (hu e' he'))]
    · simp
  · rw [ite_eq_right h]
    symm
    apply Finset.sum_eq_zero
    intro e _
    rw [ite_eq_right]
    intro he
    apply h
    calc
      _ = ∏ i, q (e i) := Finset.prod_congr rfl (fun i _ => he i)
      _ = _ := e.prod_comp q

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/DiagonalGapBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

noncomputable def spectatorBaseGap (Bs z m : ℝ) : ℝ := (Bs + 8 * Real.log z) * m

noncomputable def spectatorStepGap (BD Bz z r m : ℝ) : ℝ :=
  r * (BD + Bz * Real.log z + (2 / 5 : ℝ) * Real.log r) * m

theorem spectator_diagonal_exponent (Bs BD Bz z r m C : ℝ) :
    -spectatorStepGap BD Bz z r m +
      r * (spectatorBaseGap Bs z m + (Real.log z + Real.log r / 4 + C) * m) =
    (Bs - BD + (9 - Bz) * Real.log z - (3 / 20 : ℝ) * Real.log r + C) * r * m := by
  unfold spectatorBaseGap spectatorStepGap
  ring

theorem spectator_diagonal_exponent_bound (Bs BD Bz z r m C B : ℝ)
    (hz : 1 ≤ z) (hr : 1 ≤ r) (hm : 0 ≤ m)
    (hBz : 9 ≤ Bz) (hBD : Bs + 2 * B + C + 6 ≤ BD) :
    -spectatorStepGap BD Bz z r m +
      r * (spectatorBaseGap Bs z m + (Real.log z + Real.log r / 4 + C) * m) ≤
        -(2 * B + 6) * r * m := by
  rw [spectator_diagonal_exponent]
  have hzlog : 0 ≤ Real.log z := Real.log_nonneg hz
  have hrlog : 0 ≤ Real.log r := Real.log_nonneg hr
  have hzterm : (9 - Bz) * Real.log z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hzlog
  have hcoeff : Bs - BD + (9 - Bz) * Real.log z - (3 / 20 : ℝ) * Real.log r + C ≤
      -(2 * B + 6) := by linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (by linarith)) hm

theorem bad_diagonal_reserve (bad prefactor Bs BD Bz z r m C E B : ℝ)
    (hz : 1 ≤ z) (hr : 1 ≤ r) (hm : 0 ≤ m)
    (hBz : 9 ≤ Bz) (hBD : Bs + 2 * B + C + 9 ≤ BD)
    (hprefactor : prefactor ≤ Real.exp (r * m))
    (henergy : E ≤ r * (spectatorBaseGap Bs z m + C * m))
    (hbad : bad ≤ Real.exp (-spectatorStepGap BD Bz z r m) * prefactor *
      Real.exp ((Real.log z + Real.log r / 4 + 2) * r * m + E)) :
    bad ≤ Real.exp (-(2 * B + 6) * r * m) := by
  have hgap := spectator_diagonal_exponent_bound Bs BD Bz z r m (C + 3) B
    hz hr hm hBz (by linarith)
  calc
    bad ≤ Real.exp (-spectatorStepGap BD Bz z r m) * Real.exp (r * m) *
        Real.exp ((Real.log z + Real.log r / 4 + 2) * r * m + E) := by
      apply hbad.trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hprefactor (Real.exp_pos _).le) (Real.exp_pos _).le
    _ = Real.exp (-spectatorStepGap BD Bz z r m + r * m +
        ((Real.log z + Real.log r / 4 + 2) * r * m + E)) := by
      rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (-spectatorStepGap BD Bz z r m +
        r * (spectatorBaseGap Bs z m + (Real.log z + Real.log r / 4 + (C + 3)) * m)) := by
      apply Real.exp_le_exp.mpr
      nlinarith only [henergy]
    _ ≤ _ := Real.exp_le_exp.mpr hgap

theorem two_diagonal_terms_le (bad good B t : ℝ) (ht : Real.log 2 ≤ t)
    (hbad : bad ≤ Real.exp (-(2 * B + 4) * t))
    (hgood : good ≤ Real.exp (-(2 * B + 4) * t)) :
    bad + good ≤ Real.exp (-(2 * B + 3) * t) := by
  calc
    bad + good ≤ 2 * Real.exp (-(2 * B + 4) * t) := by linarith
    _ = Real.exp (Real.log 2 - (2 * B + 4) * t) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      rw [show -(2 * B + 4) * t = -((2 * B + 4) * t) by ring, Real.exp_neg]
      ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/SpectatorBulkScale.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open Filter
open scoped BigOperators

noncomputable def spectatorBulkCount (k : ℕ) (L : ℝ) : ℕ :=
  2 * ⌊(k : ℝ) ^ 4 * L / 2⌋₊

theorem spectatorBulkCount_even (k : ℕ) (L : ℝ) : Even (spectatorBulkCount k L) := by
  exact ⟨⌊(k : ℝ) ^ 4 * L / 2⌋₊, by unfold spectatorBulkCount; omega⟩

theorem spectatorBulkCount_lower (k : ℕ) (L : ℝ) :
    (k : ℝ) ^ 4 * L - 2 < (spectatorBulkCount k L : ℝ) := by
  have h := Nat.sub_one_lt_floor ((k : ℝ) ^ 4 * L / 2)
  unfold spectatorBulkCount
  push_cast
  linarith

theorem spectatorBulkCount_upper (k : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    (spectatorBulkCount k L : ℝ) ≤ (k : ℝ) ^ 4 * L := by
  have h := Nat.floor_le (show 0 ≤ (k : ℝ) ^ 4 * L / 2 by positivity)
  unfold spectatorBulkCount
  push_cast
  linarith

theorem spectatorBulkCount_half (k : ℕ) (L : ℝ)
    (hL : 4 ≤ (k : ℝ) ^ 4 * L) :
    (k : ℝ) ^ 4 * L / 2 ≤ (spectatorBulkCount k L : ℝ) := by
  linarith [spectatorBulkCount_lower k L]

theorem spectatorBulkCount_tendsto (k : ℕ) (hk : 0 < k) :
    Tendsto (fun L : ℝ => (spectatorBulkCount k L : ℝ)) atTop atTop := by
  have hk0 : 0 < (k : ℝ) ^ 4 := by positivity
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop ((b + 2) / (k : ℝ) ^ 4)] with L hL
  have h := (div_le_iff₀ hk0).mp hL
  linarith [spectatorBulkCount_lower k L]

theorem spectatorBulkCount_iteration_budget (k : ℕ) (hk : 2 ≤ k)
    (L : ℝ) (hL : 1 ≤ L) (hscale : 4 ≤ (k : ℝ) ^ 4 * L)
    (loss : ℕ → ℝ) (hloss : ∀ j < k, loss j ≤ L) :
    ∑ j ∈ Finset.range k, (loss j + Real.log 2) ≤ (spectatorBulkCount k L : ℝ) := by
  have hk0 : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk3 : (4 : ℝ) ≤ (k : ℝ) ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hk2 3
    norm_num at h
    linarith
  have hk4 : 4 * (k : ℝ) ≤ (k : ℝ) ^ 4 := by
    nlinarith [mul_le_mul_of_nonneg_left hk3 hk0]
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  calc
    _ ≤ ∑ _j ∈ Finset.range k, (L + 1) := by
      apply Finset.sum_le_sum
      intro j hj
      exact add_le_add (hloss j (Finset.mem_range.mp hj)) hlog
    _ = (k : ℝ) * (L + 1) := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ 2 * (k : ℝ) * L := by nlinarith
    _ ≤ (k : ℝ) ^ 4 * L / 2 := by nlinarith [mul_le_mul_of_nonneg_right hk4 (by linarith : 0 ≤ L)]
    _ ≤ _ := spectatorBulkCount_half k L hscale

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/CollisionTestTransfer.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

noncomputable def residueTestError (S : Finset ℕ) (μ f : ℕ → ℝ) : ℝ :=
  (∑ r ∈ S, μ r * f r) - residueTestMean S f

theorem residueTestError_eq (S : Finset ℕ) (μ f : ℕ → ℝ) :
    residueTestError S μ f = ∑ r ∈ S, (μ r - 1 / (S.card : ℝ)) * f r := by
  simp only [residueTestError, residueTestMean, sub_mul, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

theorem residueTestError_sq_le (S : Finset ℕ) (μ f : ℕ → ℝ) (p : ℕ)
    (hcard : S.card ≤ p) (hf : ∀ r ∈ S, |f r| ≤ 1) :
    residueTestError S μ f ^ 2 ≤ (p : ℝ) * ∑ r ∈ S, (μ r - 1 / (S.card : ℝ)) ^ 2 := by
  rw [residueTestError_eq]
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq S (fun r => μ r - 1 / (S.card : ℝ)) f
  have henergy : (∑ r ∈ S, f r ^ 2) ≤ (p : ℝ) := by
    calc
      _ ≤ ∑ _r ∈ S, (1 : ℝ) := Finset.sum_le_sum (fun r hr => by
        have hh := hf r hr
        have ha := abs_nonneg (f r)
        nlinarith [sq_abs (f r)])
      _ = (S.card : ℝ) := by simp
      _ ≤ p := by exact_mod_cast hcard
  have hm := mul_le_mul_of_nonneg_left henergy
    (Finset.sum_nonneg (s := S) (fun r _ => sq_nonneg (μ r - 1 / (S.card : ℝ))))
  exact hCS.trans (by simpa only [mul_comm] using hm)

theorem collisionDefect_controls_tests (p : ℕ) (S T : Finset ℕ) (μ ν f g : ℕ → ℝ)
    (hS : S.Nonempty) (hT : T.Nonempty) (hcard : S.card + T.card ≤ p)
    (hf : ∀ r ∈ S, |f r| ≤ 1) (hg : ∀ r ∈ T, |g r| ≤ 1) :
    residueTestError S μ f ^ 2 + residueTestError T ν g ^ 2 ≤
      (p : ℝ) * collisionDefect p S T μ ν := by
  have hs := residueTestError_sq_le S μ f p (by omega) hf
  have ht := residueTestError_sq_le T ν g p (by omega) hg
  have hgap := four_div_le_inverse_add_inverse
    (by exact_mod_cast hS.card_pos : (0 : ℝ) < S.card)
    (by exact_mod_cast hT.card_pos : (0 : ℝ) < T.card)
    (by exact_mod_cast hcard : (S.card : ℝ) + T.card ≤ p)
  have hpgap := mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (sub_nonneg.mpr hgap)
  unfold collisionDefect
  nlinarith only [hs, ht, hpgap]


theorem weighted_collision_test_errors (P : Finset ℕ) (S T : ℕ → Finset ℕ)
    (μ ν f g : ℕ → ℕ → ℝ) (hP : ∀ p ∈ P, p.Prime)
    (hS : ∀ p ∈ P, (S p).Nonempty) (hT : ∀ p ∈ P, (T p).Nonempty)
    (hcard : ∀ p ∈ P, (S p).card + (T p).card ≤ p)
    (hf : ∀ p ∈ P, ∀ r ∈ S p, |f p r| ≤ 1)
    (hg : ∀ p ∈ P, ∀ r ∈ T p, |g p r| ≤ 1) :
    (∑ p ∈ P, (Real.log (p : ℝ) / p) *
      (residueTestError (S p) (μ p) (f p) ^ 2 + residueTestError (T p) (ν p) (g p) ^ 2)) ≤
    ∑ p ∈ P, Real.log (p : ℝ) * collisionDefect p (S p) (T p) (μ p) (ν p) := by
  apply Finset.sum_le_sum
  intro p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p hp).pos
  have hlog : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (hP p hp).one_le)
  have hb := collisionDefect_controls_tests p (S p) (T p) (μ p) (ν p) (f p) (g p)
    (hS p hp) (hT p hp) (hcard p hp) (hf p hp) (hg p hp)
  have hd : (residueTestError (S p) (μ p) (f p) ^ 2 +
      residueTestError (T p) (ν p) (g p) ^ 2) / p ≤
      collisionDefect p (S p) (T p) (μ p) (ν p) := by
    apply (div_le_iff₀ hp0).mpr
    simpa only [mul_comm] using hb
  have hh := mul_le_mul_of_nonneg_left hd hlog
  simpa only [div_mul_eq_mul_div, mul_div_assoc] using hh

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/TypicalEndpoints.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem weighted_real_sum_sq {ι : Type*} (S : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ S, 0 ≤ w i) :
    (∑ i ∈ S, w i * f i) ^ 2 ≤ (∑ i ∈ S, w i) * ∑ i ∈ S, w i * f i ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun i => Real.sqrt (w i))
    (fun i => Real.sqrt (w i) * f i)
  have h1 : (∑ i ∈ S, Real.sqrt (w i) * (Real.sqrt (w i) * f i)) =
      ∑ i ∈ S, w i * f i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt (hw i hi)]
  have h2 : (∑ i ∈ S, Real.sqrt (w i) ^ 2) = ∑ i ∈ S, w i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact Real.sq_sqrt (hw i hi)
  have h3 : (∑ i ∈ S, (Real.sqrt (w i) * f i) ^ 2) = ∑ i ∈ S, w i * f i ^ 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [mul_pow, Real.sq_sqrt (hw i hi)]
  rwa [h1, h2, h3] at h

theorem weighted_mean_commute (E P : Finset ℕ) (w : ℕ → ℝ) (f : ℕ → ℕ → ℝ) :
    (∑ p ∈ P, w p * residueTestMean E (fun a => f a p)) =
      residueTestMean E (fun a => ∑ p ∈ P, w p * f a p) := by
  unfold residueTestMean
  simp_rw [← mul_div_assoc, Finset.mul_sum]
  rw [← Finset.sum_div, Finset.sum_comm]

noncomputable def badEndpoints (A P : Finset ℕ) (w : ℕ → ℝ)
    (f : ℕ → ℕ → ℝ) (δ : ℝ) : Finset ℕ :=
  A.filter (fun a => (∑ p ∈ P, w p * f a p) < (δ / 2) * ∑ p ∈ P, w p)


theorem badEndpoints_card_lt (A P : Finset ℕ) (w g : ℕ → ℝ)
    (f : ℕ → ℕ → ℝ) (δ E : ℝ) (K : ℕ) (hK : 0 < K) (hδ : 0 < δ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (hmass : 0 < ∑ p ∈ P, w p)
    (href : δ * (∑ p ∈ P, w p) ≤ ∑ p ∈ P, w p * g p)
    (hsmall : 4 * E < δ ^ 2 * ∑ p ∈ P, w p)
    (htest : ∀ B ⊆ A, K ≤ B.card →
      (∑ p ∈ P, w p * (residueTestMean B (fun a => f a p) - g p) ^ 2) ≤ E) :
    (badEndpoints A P w f δ).card < K := by
  by_contra! hbad
  let B := badEndpoints A P w f δ
  have hB : B.Nonempty := Finset.card_pos.mp (hK.trans_le hbad)
  have hBc : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hsum : (∑ a ∈ B, ∑ p ∈ P, w p * f a p) <
      (B.card : ℝ) * ((δ / 2) * ∑ p ∈ P, w p) := by
    calc
      _ < ∑ _a ∈ B, ((δ / 2) * ∑ p ∈ P, w p) :=
        Finset.sum_lt_sum_of_nonempty hB (fun a ha => (Finset.mem_filter.mp ha).2)
      _ = _ := by simp
  have hmean : (∑ p ∈ P, w p * residueTestMean B (fun a => f a p)) <
      (δ / 2) * ∑ p ∈ P, w p := by
    rw [weighted_mean_commute, residueTestMean]
    exact (div_lt_iff₀ hBc).mpr (by nlinarith only [hsum])
  let e := fun p => residueTestMean B (fun a => f a p) - g p
  have he : (∑ p ∈ P, w p * e p) < -(δ / 2) * ∑ p ∈ P, w p := by
    simp only [e, mul_sub, Finset.sum_sub_distrib]
    linarith
  have hsquare := weighted_real_sum_sq P w e hw
  have htestB := htest B (Finset.filter_subset _ _) hbad
  have hupper := mul_le_mul_of_nonneg_left htestB hmass.le
  change (∑ p ∈ P, w p) * (∑ p ∈ P, w p * e p ^ 2) ≤ _ at hupper
  have hlo : (δ * (∑ p ∈ P, w p)) ^ 2 / 4 < (∑ p ∈ P, w p * e p) ^ 2 := by
    nlinarith [mul_pos hδ hmass]
  have hsmall' := mul_lt_mul_of_pos_left hsmall hmass
  nlinarith


theorem simultaneous_good_endpoints {ι : Type*} [DecidableEq ι]
    (E : Finset ℕ) (J : Finset ι) (bad : ι → Finset ℕ) (K : ℕ)
    (hbad : ∀ j ∈ J, (bad j).card ≤ K) :
    ∃ G ⊆ E, E.card ≤ G.card + J.card * K ∧
      ∀ a ∈ G, ∀ j ∈ J, a ∉ bad j := by
  let U := J.biUnion bad
  let G := E \ U
  have hU : U.card ≤ J.card * K := by
    calc
      _ ≤ ∑ j ∈ J, (bad j).card := Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ J, K := Finset.sum_le_sum hbad
      _ = _ := by simp
  refine ⟨G, Finset.sdiff_subset, ?_, ?_⟩
  · have hsplit := Finset.card_sdiff_add_card_inter E U
    have hinter : (E ∩ U).card ≤ U.card := Finset.card_le_card Finset.inter_subset_right
    dsimp [G]
    omega
  · intro a ha j hj hab
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_biUnion.mpr ⟨j, hj, hab⟩)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/AllMultipleTupleWeight.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem tuple_range_fiber_card_le {A : Type*} [Fintype A] (n : ℕ) (S : Finset A) :
    ((Finset.univ : Finset (Fin n → A)).filter (fun x => Finset.univ.image x = S)).card ≤ n ^ n := by
  let T := (Finset.univ : Finset (Fin n → A)).filter (fun x => Finset.univ.image x = S)
  by_cases ht : T.Nonempty
  · obtain ⟨x, hx⟩ := ht
    have hxS : Finset.univ.image x = S := (Finset.mem_filter.mp hx).2
    have hS : S.card ≤ n := by
      rw [← hxS]
      simpa only [Finset.card_univ, Fintype.card_fin] using
        Finset.card_image_le (s := (Finset.univ : Finset (Fin n))) (f := x)
    let f : T → (Fin n → S) := fun y i => ⟨y.val i, by
      rw [← (Finset.mem_filter.mp y.property).2]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
    have hf : Function.Injective f := by
      intro y z h
      apply Subtype.ext
      funext i
      exact congrArg Subtype.val (congrFun h i)
    have hc : T.card ≤ S.card ^ n := by
      simpa only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] using
        Fintype.card_le_of_injective f hf
    exact hc.trans (Nat.pow_le_pow_left hS n)
  · have he : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
    change T.card ≤ n ^ n
    rw [he, Finset.card_empty]
    exact Nat.zero_le _

theorem all_multiple_sqrt_weight {A : Type*} [Fintype A] (n : ℕ) (w : A → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∀ a, w a ≤ 1) (x : Fin n → A)
    (hm : ∀ a ∈ Finset.univ.image x,
      2 ≤ ((Finset.univ : Finset (Fin n)).filter (fun i => x i = a)).card) :
    (∏ i, Real.sqrt (w (x i))) ≤ ∏ a ∈ Finset.univ.image x, w a := by
  have he := Finset.prod_fiberwise_of_maps_to' (s := (Finset.univ : Finset (Fin n)))
    (t := Finset.univ.image x) (g := x) (fun i hi => Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    (fun a => Real.sqrt (w a))
  rw [← he]
  apply Finset.prod_le_prod₀ (fun a _ => by positivity)
  intro a ha
  simp only [Finset.prod_const]
  calc
    Real.sqrt (w a) ^ ((Finset.univ : Finset (Fin n)).filter (fun i => x i = a)).card ≤
        Real.sqrt (w a) ^ 2 :=
      pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr (hw1 a)) (hm a ha)
    _ = w a := Real.sq_sqrt (hw0 a)

noncomputable def allMultipleTuples (A : Type*) [Fintype A] (n : ℕ) : Finset (Fin n → A) :=
  Finset.univ.filter (fun x => ∀ a ∈ Finset.univ.image x,
    2 ≤ ((Finset.univ : Finset (Fin n)).filter (fun i => x i = a)).card)

theorem exists_singleton_of_not_allMultiple {A : Type*} [Fintype A] {n : ℕ}
    (x : Fin n → A) (hx : x ∉ allMultipleTuples A n) :
    ∃ i, ∀ j, x j = x i → j = i := by
  simp only [allMultipleTuples, Finset.mem_filter, Finset.mem_univ, true_and, not_forall,
    not_le] at hx
  obtain ⟨a, ha⟩ := hx
  have ha' : a ∈ Finset.univ.image x ∧
      ((Finset.univ : Finset (Fin n)).filter (fun i => x i = a)).card < 2 := by
    obtain ⟨ha, hlt⟩ := ha
    exact ⟨ha, hlt⟩
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ha'.1
  have hpos : 0 < ((Finset.univ : Finset (Fin n)).filter (fun i => x i = a)).card :=
    Finset.card_pos.mpr ⟨j, by simp [hj]⟩
  have hcard : ((Finset.univ : Finset (Fin n)).filter (fun i => x i = a)).card = 1 := by omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  have hxi : x i = a := by
    have hm : i ∈ (Finset.univ : Finset (Fin n)).filter (fun i => x i = a) := by rw [hi]; simp
    exact (Finset.mem_filter.mp hm).2
  refine ⟨i, fun l hl => ?_⟩
  have hm : l ∈ (Finset.univ : Finset (Fin n)).filter (fun i => x i = a) := by simp [hl, hxi]
  rw [hi] at hm
  exact Finset.mem_singleton.mp hm


theorem all_multiple_tuple_weight_le {A : Type*} [Fintype A] (n : ℕ) (w : A → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∀ a, w a ≤ 1) :
    (∑ x ∈ allMultipleTuples A n, ∏ i, Real.sqrt (w (x i))) ≤
      (n : ℝ) ^ n * ∏ a, (1 + w a) := by
  have hmaps (x : Fin n → A) (_hx : x ∈ allMultipleTuples A n) :
      Finset.univ.image x ∈ (Finset.univ : Finset A).powerset := by simp
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber (S : Finset A) :
      (∑ x ∈ (allMultipleTuples A n).filter (fun x => Finset.univ.image x = S),
        ∏ i, Real.sqrt (w (x i))) ≤ (n : ℝ) ^ n * ∏ a ∈ S, w a := by
    let T := (allMultipleTuples A n).filter (fun x => Finset.univ.image x = S)
    have hT : T.card ≤ n ^ n := by
      apply (Finset.card_le_card (show T ⊆ (Finset.univ : Finset (Fin n → A)).filter
        (fun x => Finset.univ.image x = S) from ?_)).trans (tuple_range_fiber_card_le n S)
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩
    calc
      _ ≤ ∑ _x ∈ T, ∏ a ∈ S, w a := by
        apply Finset.sum_le_sum
        intro x hx
        obtain ⟨hxA, hxS⟩ := Finset.mem_filter.mp hx
        have hm := (Finset.mem_filter.mp hxA).2
        simpa only [hxS] using all_multiple_sqrt_weight n w hw0 hw1 x hm
      _ = (T.card : ℝ) * ∏ a ∈ S, w a := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hT)
        (Finset.prod_nonneg (fun a _ => hw0 a))
  calc
    _ ≤ ∑ S ∈ (Finset.univ : Finset A).powerset, (n : ℝ) ^ n * ∏ a ∈ S, w a :=
      Finset.sum_le_sum (fun S _ => hfiber S)
    _ = (n : ℝ) ^ n * ∏ a, (1 + w a) := by
      rw [← Finset.mul_sum, ← Finset.prod_one_add]

theorem all_multiple_tuple_weight_exp {A : Type*} [Fintype A] (n : ℕ) (w : A → ℝ)
    (hw0 : ∀ a, 0 ≤ w a) (hw1 : ∀ a, w a ≤ 1) :
    (∑ x ∈ allMultipleTuples A n, ∏ i, Real.sqrt (w (x i))) ≤
      (n : ℝ) ^ n * Real.exp (∑ a, w a) := by
  exact (all_multiple_tuple_weight_le n w hw0 hw1).trans
    (mul_le_mul_of_nonneg_left (Real.prod_one_add_le_exp_sum Finset.univ hw0) (by positivity))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Construction/PrimeProductParameterBudget.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open Filter Asymptotics


theorem eventual_prime_product_parameter_budget (C ε : ℝ)
    (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, ∀ k l : ℝ,
      0 ≤ k → k ≤ 2 * T ^ (3 / 5 : ℝ) →
      T ^ (1 / 1000000 : ℝ) / 2 ≤ l → l ≤ T ^ (1 / 1000000 : ℝ) →
      C * T + k * (C + 3 * Real.log T) + C * l ≤
        ε * l * T ^ (9999999 / 10000000 : ℝ) := by
  let μ : ℝ := 1 / 1000000
  let κ : ℝ := 9999999 / 10000000
  let A := 4 * C + 6
  have hA : 0 < A := by dsimp [A]; positivity
  have hlog := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 2 / 5 by norm_num)).bound zero_lt_one
  have hpower := (tendsto_rpow_atTop (show 0 < κ + μ - 1 by norm_num [κ, μ])).eventually_ge_atTop
    (2 * A / ε)
  filter_upwards [hlog, hpower, eventually_ge_atTop (1 : ℝ)] with T hl hp hT k l hk hkU hlL hlU
  have hT0 : 0 < T := by linarith
  have hlogT : 0 ≤ Real.log T := Real.log_nonneg hT
  have hl' : Real.log T ≤ T ^ (2 / 5 : ℝ) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hlogT,
      abs_of_nonneg (Real.rpow_nonneg hT0.le _), one_mul] using hl
  have hρ : T ^ (3 / 5 : ℝ) ≤ T := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hT (show (3 / 5 : ℝ) ≤ 1 by norm_num)
  have hμ : T ^ μ ≤ T := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hT (show μ ≤ 1 by norm_num [μ])
  have hklog : k * Real.log T ≤ 2 * T := by
    calc
      _ ≤ (2 * T ^ (3 / 5 : ℝ)) * T ^ (2 / 5 : ℝ) :=
        mul_le_mul hkU hl' hlogT (by positivity)
      _ = 2 * T := by
        rw [mul_assoc, ← Real.rpow_add hT0]
        norm_num
  have hrough : C * T + k * (C + 3 * Real.log T) + C * l ≤ A * T := by
    have hkT : k ≤ 2 * T := hkU.trans (mul_le_mul_of_nonneg_left hρ (by norm_num))
    have hlT : l ≤ T := hlU.trans hμ
    have hkC := mul_le_mul_of_nonneg_left hkT hC
    have hlC := mul_le_mul_of_nonneg_left hlT hC
    dsimp [A]
    nlinarith
  apply hrough.trans
  have hp' : A ≤ ε / 2 * T ^ (κ + μ - 1) := by
    have hh := (div_le_iff₀ hε).mp hp
    calc
      A = (2 * A) / 2 := by ring
      _ ≤ (T ^ (κ + μ - 1) * ε) / 2 := div_le_div_of_nonneg_right hh (by norm_num)
      _ = _ := by ring
  have hcombined : T ^ (κ + μ - 1) * T = T ^ μ * T ^ κ := by
    calc
      _ = T ^ (κ + μ - 1) * T ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = T ^ ((κ + μ - 1) + 1) := (Real.rpow_add hT0 _ _).symm
      _ = T ^ (μ + κ) := by congr 1; ring
      _ = _ := Real.rpow_add hT0 _ _
  calc
    A * T ≤ (ε / 2 * T ^ (κ + μ - 1)) * T :=
      mul_le_mul_of_nonneg_right hp' hT0.le
    _ = ε * (T ^ μ / 2) * T ^ κ := by
      calc
        _ = ε / 2 * (T ^ (κ + μ - 1) * T) := by ring
        _ = _ := by rw [hcombined]; ring
    _ ≤ ε * l * T ^ κ := by gcongr


theorem eventual_prime_product_error_budget (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ k l : ℝ,
      T ^ (3 / 5 : ℝ) / 2 ≤ k →
      1 ≤ l → l ≤ T ^ (1 / 1000000 : ℝ) →
      C * T + C * l + 2 * C * l * T + k * (C + 3 * Real.log T - T) ≤
        -20 * l * T := by
  let μ : ℝ := 1 / 1000000
  let D := 4 * C + 20
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hlog := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 by norm_num)).bound
    (show (0 : ℝ) < 1 / 12 by norm_num)
  have hpower := (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 5 - μ by norm_num [μ])).eventually_ge_atTop
    (4 * D)
  filter_upwards [hlog, hpower, eventually_ge_atTop (4 * C),
    eventually_ge_atTop (1 : ℝ)] with T hl hp hCT hT k l hk hl1 hlU
  have hT0 : 0 < T := by linarith
  have hk0 : 0 ≤ k := le_trans (by positivity) hk
  have hl0 : 0 ≤ l := by linarith
  have hlog' : Real.log T ≤ T / 12 := by
    simpa only [Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg hT), abs_of_nonneg hT0.le, one_div_mul_eq_div] using hl
  have hnegative : C + 3 * Real.log T - T ≤ -T / 2 := by linarith
  have hkl : D * l ≤ k / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hT0.le μ)
    have hpowers : T ^ (3 / 5 - μ) * T ^ μ = T ^ (3 / 5 : ℝ) := by
      rw [← Real.rpow_add hT0]
      congr 1
      ring
    rw [hpowers] at hmul
    have hDl := mul_le_mul_of_nonneg_left hlU hD
    nlinarith only [hmul, hDl, hk]
  have hCT' : C * T ≤ C * l * T :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hC hl1) hT0.le
  have hCl : C * l ≤ C * l * T := by
    exact le_mul_of_one_le_right (mul_nonneg hC hl0) hT
  have hkn := mul_le_mul_of_nonneg_left hnegative hk0
  have hklT := mul_le_mul_of_nonneg_right hkl hT0.le
  dsimp [D] at hklT
  nlinarith only [hCT', hCl, hkn, hklT]

end Ostmann

end OAI

end
