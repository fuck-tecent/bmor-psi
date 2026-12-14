import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part008UniformBound
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part063HomogeneousEvaluation
import Mathlib.Computability.Partrec
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FieldSimp

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.HigherAbc.HeightInequality
section

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded

/-- Field generated over F by the ratios of coordinates. -/
def ratioField (F : Type) [Field F] {ι E : Type} [Field E] [Algebra F E] (a : ι → E) :
    IntermediateField F E :=
  IntermediateField.adjoin F {x | ∃ i j, a i / a j = x}

/-- Sharp higher abc (Theorem B). -/
def SharpHigherAbc : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (ε : ℝ), 0 < ε → ∀ (b : ℕ), 1 ≤ b →
    ∃ P : MvPolynomial (Fin n) ℚ,
      P ≠ 0 ∧
      P.IsHomogeneous P.totalDegree ∧
      (n = 2 → P = 1) ∧
      ∀ u : ℝ, 0 < u →
        ∃ C : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
          (a : Fin (n+1) → E),
          ∑ i, a i = 0 →
          (∀ i, a i ≠ 0) →
          MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
          Module.finrank F (ratioField F a) ≤ b →
            tupleHeight a ≤ (1 + ε) * (radical a + charge F E) + C * cost u F

end OAI.NumberTheory.Vojta.Unbounded

end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.HigherAbc.ExceptionalDegree
section

section
namespace OAI.NumberTheory.Vojta.Unbounded

/-- Absolute (F=E) higher abc with a computable degree bound for some
admissible exception. Does *not* assert effectivity of its coefficients or
of the constants in the height inequality. -/
def ComputableExceptionalDegree (n : ℕ) (D : ℕ → ℕ) : Prop :=
  Computable D ∧
    ∀ N : ℕ, 1 ≤ N →
      ∃ P : MvPolynomial (Fin n) ℚ, P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧
        P.totalDegree ≤ D N ∧
        ∀ u : ℝ, 0 < u →
          ∃ C : ℝ, ∀ (E : Type) [Field E] [NumberField E]
            (a : Fin (n + 1) → E),
            ∑ i, a i = 0 →
            (∀ i, a i ≠ 0) →
            MvPolynomial.aeval (a ∘ Fin.castSucc) P ≠ 0 →
              tupleHeight a ≤ (1 + 1 / (N : ℝ)) * radical a + C * cost u E

/-- Especially, for four terms. Cf. lines 5798–5812. -/
def ComputableFourTermDegree : Prop := ∃ D, ComputableExceptionalDegree 3 D

/-- Absolute abc for triples without exception. This is included in
Theorem B; we also want it (for Theorem C) without using Part II. -/
def AbsoluteTriple : Prop :=
  ∀ c : ℝ, 1 < c → ∀ u : ℝ, 0 < u →
    ∃ C : ℝ, ∀ (E : Type) [Field E] [NumberField E] (a : Fin 3 → E),
      ∑ i, a i = 0 →
      (∀ i, a i ≠ 0) →
        tupleHeight a ≤ c * radical a + C * cost u E

end OAI.NumberTheory.Vojta.Unbounded

end
end

-- OAI.NumberTheory.Vojta.Unbounded.HigherAbc.CoordinateIndices
section

/-!
The bases (charts) on the vector space of sum-zero tuples are obtained
by omitting one entry. This file records:

* summation/product formulas bookkeeping an omitted coordinate;
* integral transition matrices giving the reference coordinates (all
  but last) from any such tuple;
* an alternating-map identity to compare wedges.
-/

section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.HigherAbc

variable {n : ℕ}

/-- Indexing the subtuple with `k` omitted: the last entry is used to
fill the hole. -/
def skip (k : Fin (n + 1)) (i : Fin n) : Fin (n + 1) :=
  Equiv.swap k (Fin.last n) i.castSucc

lemma skip_last : skip (Fin.last n) = Fin.castSucc := by
  funext
  simp [skip]

lemma skip_castSucc (k : Fin n) : skip k.castSucc k = Fin.last n :=
  Equiv.swap_apply_left _ _

lemma skip_castSucc_ne {i k : Fin n} (h : i ≠ k) : skip k.castSucc i = i.castSucc :=
  Equiv.swap_apply_of_ne_of_ne (by simpa using h) i.castSucc_ne_last

lemma prod_skip {R : Type} [CommMonoid R] (a : Fin (n + 1) → R) (k : Fin (n + 1)) :
    (∏ i, a (skip k i)) * a k = ∏ i, a i := by
  have h := Equiv.prod_comp (Equiv.swap k (Fin.last n)) a
  rw [Fin.prod_univ_castSucc, Equiv.swap_apply_right] at h
  exact h

lemma sum_skip {R : Type} [AddCommMonoid R] (a : Fin (n + 1) → R) (k : Fin (n + 1)) :
    (∑ i, a (skip k i)) + a k = ∑ i, a i := by
  have h := Equiv.sum_comp (Equiv.swap k (Fin.last n)) a
  rw [Fin.sum_univ_castSucc, Equiv.swap_apply_right] at h
  exact h

open Matrix

lemma transition (k : Fin (n + 1)) :
    ∃ M : (Matrix (Fin n) (Fin n) ℤ)ˣ,
      ∀ (R : Type) [CommRing R] (a : Fin (n + 1) → R),
        ∑ j, a j = 0 →
          M.val.map (Int.castRingHom R) *ᵥ (a ∘ skip k) = a ∘ Fin.castSucc := by
  induction k using Fin.lastCases with
  | last =>
      refine ⟨1, fun R _ a _ => ?_⟩
      simp [skip_last]
  | cast i =>
      let I : Matrix (Fin n) (Fin n) ℤ := 1
      let M := I.updateRow i (fun _ => -1)
      have hm : IsUnit M := by
        rw [isUnit_iff_isUnit_det]
        have row : (fun _ : Fin n => (-1 : ℤ)) = ∑ k, (-1 : ℤ) • I k := by
          funext j
          simp [I, Matrix.one_apply]
        dsimp only [M]
        rw [row, det_updateRow_sum I i (fun _ => -1)]
        simp [I]
      refine ⟨hm.unit, fun R _ a h => ?_⟩
      let J : Matrix (Fin n) (Fin n) R := 1
      have m : hm.unit.val.map (Int.castRingHom R) = J.updateRow i (fun _ => -1) := by
        ext r s
        rw [hm.unit_spec]
        simp only [M, I, J, Matrix.map_apply, updateRow_apply, Matrix.one_apply]
        split_ifs <;> simp
      rw [m, updateRow_mulVec, show J = 1 from rfl, one_mulVec]
      funext j
      by_cases e : j = i
      · subst j
        rw [Function.update_self]
        simp only [dotProduct, Function.comp_apply, neg_mul, one_mul, Finset.sum_neg_distrib]
        exact neg_eq_of_add_eq_zero_right ((sum_skip a i.castSucc).trans h)
      · rw [Function.update_of_ne e]
        simp only [Function.comp_apply, skip_castSucc_ne e]

lemma alt_skip {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (A : M [⋀^Fin n]→ₗ[R] R) (v : Fin (n + 1) → M) (hsum : ∑ i, v i = 0)
    (k : Fin (n + 1)) :
    A (v ∘ skip k) =
      if k = Fin.last n then A (v ∘ Fin.castSucc) else -A (v ∘ Fin.castSucc) := by
  induction k using Fin.lastCases with
  | last => simp only [skip_last, ite_true]
  | cast i =>
      rw [ite_eq_right i.castSucc_ne_last]
      let b : Fin n → M := v ∘ Fin.castSucc
      have eq : v ∘ skip i.castSucc = Function.update b i (-(∑ j, b j)) := by
        funext j
        by_cases h : j = i
        · rw [h, Function.comp_apply, skip_castSucc, Function.update_self]
          rw [Fin.sum_univ_castSucc] at hsum
          exact (neg_eq_of_add_eq_zero_right hsum).symm
        · rw [Function.update_of_ne h, Function.comp_apply, skip_castSucc_ne h]
          rfl
      rw [eq, A.map_update_neg, A.map_update_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
      · rw [Function.update_eq_self]
      · exact fun _ _ ne => A.map_update_self _ ne.symm

end OAI.NumberTheory.Vojta.Unbounded.HigherAbc

end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.HigherAbc.DegreeEstimate
section

/-!
## Effective-degree version in the absolute case

Proof at lines 686–697. The coefficient error is requested
here on a sequence `1/N`; we invoke the forms theorem at a computable
precision along that sequence, so we inherit computable bounds for
degrees. This implication is used in Theorem C.
-/

namespace OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Transcendence.Arith Gauge LinearForms HigherAbc

/-- By omitting a largest entry locally, we omit a zero λ at each
place; for these choices, the total is the sum of heights over all
indices. -/
private lemma exists_best {K : Type} [Field K] [NumberField K]
    {m : ℕ} (a : Fin (m + 1) → K) :
    ∃ sel : Place K → Fin (m + 1),
      mean (fun v => ∑ i, lam a v (skip (sel v) i)) =
        Fintype.card (Fin (m + 1)) * projectiveHeight a := by
  choose sel hs using fun v : Place K => v.exists_eq_abvMax (Set.finite_range a)
  refine ⟨sel, (congrArg mean (funext ?_)).trans (hasMean_sum_lam a).eq⟩
  intro v
  have van : lam a v (sel v) = 0 := sub_eq_zero.mpr (congrArg Real.log (hs v).symm)
  rw [← sum_skip (lam a v) (sel v), van, add_zero]

def HigherAbc.prec (n N : ℕ) : ℕ :=
  100 * n ^ 2 * (n + 1) * (N + 1)

variable {n : ℕ}

private lemma prec_ok (hn : 2 ≤ n) (N : ℕ) : 10 * n ≤ HigherAbc.prec n N := by
  unfold HigherAbc.prec
  have h : 1 ≤ n := by omega
  calc
    10 * n ≤ 100 * (n * n) := Nat.mul_le_mul (by decide) (Nat.le_mul_of_pos_right n h)
    _ ≤ _ := by
      rw [sq]
      exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos n)).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos N))

private lemma absorb (hn : 2 ≤ n) {N : ℕ} (hN : 1 ≤ N) {h r C b : ℝ}
    (ineq : Fintype.card (Fin (n + 1)) * h ≤
      factor (Fin n) (Fin (n + 1)) (HigherAbc.prec n N) * h + r + C * b) :
    h ≤ (1 + 1 / (N : ℝ)) * r + ((1 + 1 / (N : ℝ)) * C) * b := by
  have npos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have Npos : 0 < (N : ℝ) := by exact_mod_cast hN
  let w := 1 + 1 / (N : ℝ)
  let f := factor (Fin n) (Fin (n + 1)) (HigherAbc.prec n N)
  have eq : w * ((Fintype.card (Fin (n + 1)) : ℝ) - f) = 1 := by
    simp only [w, f, factor, HigherAbc.prec, Fintype.card_fin]
    push_cast
    field_simp
    ring
  calc
    h = w * (((Fintype.card (Fin (n + 1)) : ℝ) - f) * h) := by rw [← mul_assoc, eq, one_mul]
    _ ≤ w * (r + C * b) := by
      apply mul_le_mul_of_nonneg_left _ (by unfold w; positivity)
      rw [sub_mul, sub_le_iff_le_add']
      simpa only [f, ← add_assoc] using ineq
    _ = _ := by unfold w; ring

variable {d : ℕ → ℕ → ℕ → ℕ}

theorem computableExceptionalDegree_of_forms (forms : LinearForms.UniformFormsBound d) (hn : 2 ≤ n) :
    ComputableExceptionalDegree n (fun N => d n (n + 1) (HigherAbc.prec n N)) := by
  have : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa)
  have : Nontrivial (Fin (n + 1)) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [Fintype.card_fin]; omega)
  choose M hM using HigherAbc.transition (n := n)
  have hf := forms (Fin n) (Fin (n + 1))
  rw [Fintype.card_fin, Fintype.card_fin] at hf
  obtain ⟨dc, de⟩ := hf
  constructor
  · exact dc.comp (Primrec.nat_mul.comp (Primrec.const _) Primrec.succ).to_comp
  intro N hN
  obtain ⟨P, hP, hom, bound⟩ :=
    de (Fin (n + 1)) skip (Fin.last n) M (HigherAbc.prec n N) (by simpa using prec_ok hn N)
  refine ⟨P, hP, by rw [hom.totalDegree hP]; exact hom, hom.totalDegree_le, ?_⟩
  intro u hu
  obtain ⟨C, hyp⟩ := bound u hu
  refine ⟨(1 + 1 / (N : ℝ)) * C, ?_⟩
  intro E _ _ a sum0 nz ok
  rw [skip_last] at hyp
  obtain ⟨sel, best⟩ := exists_best a
  have ineq := hyp E a ok nz (fun k => hM k E a sum0) sel
  rw [best] at ineq
  rw [tupleHeight_eq]
  exact absorb hn hN ineq

theorem computableFourTermDegree_of_forms (forms : LinearForms.UniformFormsBound d) : ComputableFourTermDegree :=
  ⟨_, computableExceptionalDegree_of_forms forms (by decide)⟩

end OAI.NumberTheory.Vojta.Unbounded

end
