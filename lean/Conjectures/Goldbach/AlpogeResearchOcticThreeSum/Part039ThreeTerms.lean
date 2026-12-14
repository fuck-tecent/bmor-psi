import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part004Basic
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part047RamificationMean
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part063HomogeneousEvaluation
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part002Coords
import Mathlib.Algebra.MvPolynomial.Funext
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part032DegreeEstimate
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part036ProjectiveInvariance

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.HigherAbc.Normalization
section

/-!
# Reduction in Theorem B

For proving B it suffices:

* to suppose `[E:F] ≤ b`;
* to take representatives in the chart with first coordinate 1;
* to allow a proper exception even for triples.

Here is the interface (`NormalizedBound`) used with the asymptotic
Jacobian argument.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.HigherAbc
open MvPolynomial

/-- The bound in an affine chart. Here `m` is the projective dimension
(so `n = m+1`); `Q` is evaluated in variables `1,…,m` (zero-based), i.e.,
the second through penultimate coordinates. -/
def NormalizedBound : Prop :=
  ∀ (m : ℕ) (ε : ℝ) (_ : 0 < ε) (b : ℕ),
    ∃ Q : MvPolynomial (Fin m) ℚ, Q ≠ 0 ∧
    ∀ u : ℝ, 0 < u →
      ∃ C : ℝ, ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
        Module.finrank F E ≤ b →
        ∀ a : Fin (m + 2) → E,
          ∑ i, a i = 0 →
          (∀ i, a i ≠ 0) →
          a 0 = 1 →
          aeval (a ∘ Fin.succ ∘ Fin.castSucc) Q ≠ 0 →
            tupleHeight a ≤ (1 + ε) * (radical a + charge F E) + C * cost u F

variable {m : ℕ}

private lemma homogenize (Q : MvPolynomial (Fin m) ℚ) :
    ∃ d, ∃ P : MvPolynomial (Fin (m + 1)) ℚ, P.IsHomogeneous d ∧
      ∀ (E : Type) [Field E] [CharZero E] (x : Fin (m + 1) → E),
        x 0 = 1 → aeval x P = aeval (x ∘ Fin.succ) Q := by
  induction Q using MvPolynomial.induction_on with
  | C q =>
    exact ⟨0, C q, isHomogeneous_C _ _, by simp⟩
  | mul_X _ i ih =>
    obtain ⟨d, P, h, hp⟩ := ih
    refine ⟨d + 1, P * X i.succ, h.mul (isHomogeneous_X _ _), fun E _ _ x hx => ?_⟩
    simp [hp E x hx]
  | add _ _ ih jh =>
    obtain ⟨d, P, h, hp⟩ := ih
    obtain ⟨e, P', h', hp'⟩ := jh
    have hx (k : ℕ) : (X 0 ^ k : MvPolynomial (Fin (m + 1)) ℚ).IsHomogeneous k := by
      simpa using (isHomogeneous_X ℚ (0 : Fin (m + 1))).pow k
    refine ⟨d + e, P * X 0 ^ e + X 0 ^ d * P', (h.mul (hx e)).add ((hx d).mul h'),
      fun E _ _ x he => ?_⟩
    simp [hp E x he, hp' E x he, he]

open OAI.NumberTheory.Transcendence.Arith

-- A univariate exceptional polynomial contributes only bounded height.
lemma tripleBound {Q : MvPolynomial (Fin 1) ℚ} (hQ : Q ≠ 0) :
    ∃ D : ℝ, ∀ (E : Type) [Field E] [NumberField E] (a : Fin 3 → E),
      a 0 = 1 → ∑ i, a i = 0 →
      aeval (a ∘ Fin.succ ∘ Fin.castSucc) Q = 0 → tupleHeight a ≤ D := by
  let S := {x : AlgebraicClosure ℚ | aeval (fun _ => x) Q = 0}
  have fin : S.Finite := by
    by_contra inf
    let f := algebraMap ℚ (AlgebraicClosure ℚ)
    apply hQ
    apply map_injective f f.injective
    apply funext_set (fun _ => S) (fun _ => inf)
    intro x hx
    rw [map_zero, map_zero, eval_map]
    have eq : x = fun _ => x 0 := funext fun i => congrArg x (Subsingleton.elim ..)
    rw [eq]
    exact hx 0 (Set.mem_univ 0)
  obtain ⟨D, hD⟩ := (fin.image (fun x => projectiveHeight ![1, x, -(1 + x)])).bddAbove
  refine ⟨D, fun E _ _ a h0 hsum haz => ?_⟩
  let j : E →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  have mem : j (a 1) ∈ S := by
    have h := comp_aeval_apply (a ∘ Fin.succ ∘ Fin.castSucc) j Q
    have eq : (fun i : Fin 1 => j ((a ∘ Fin.succ ∘ Fin.castSucc) i)) = fun _ => j (a 1) := by
      funext i
      fin_cases i
      rfl
    rw [eq, haz, map_zero] at h
    exact h.symm
  have h2 : a 2 = -(1 + a 1) := by
    rw [Fin.sum_univ_three, h0] at hsum
    exact (neg_eq_of_add_eq_zero_right hsum).symm
  have eq : (fun i => j (a i)) = ![1, j (a 1), -(1 + j (a 1))] := by
    funext i
    fin_cases i <;> simp [h0, h2]
  rw [tupleHeight_eq, ← projectiveHeight_map j a, eq]
  exact hD (Set.mem_image_of_mem _ mem)

-- Package both cases in a single exception-change lemma.
private lemma change_exception {Q : MvPolynomial (Fin m) ℚ} (hQ : Q ≠ 0) :
    ∃ (P : MvPolynomial (Fin (m + 1)) ℚ) (D : ℝ),
      P ≠ 0 ∧ P.IsHomogeneous P.totalDegree ∧ (m + 1 = 2 → P = 1) ∧
      ∀ (E : Type) [Field E] [NumberField E] (a : Fin (m + 2) → E),
        a 0 = 1 → ∑ i, a i = 0 → aeval (a ∘ Fin.castSucc) P ≠ 0 →
        aeval (a ∘ Fin.succ ∘ Fin.castSucc) Q ≠ 0 ∨ tupleHeight a ≤ D := by
  by_cases hm : m = 1
  · subst m
    obtain ⟨D, h⟩ := tripleBound hQ
    exact ⟨1, D, one_ne_zero, by rw [totalDegree_one]; exact isHomogeneous_one ..,
      fun _ => rfl, fun E _ _ a h0 hs _ => or_iff_not_imp_left.mpr fun ha =>
        h E a h0 hs (not_ne_iff.mp ha)⟩
  · obtain ⟨d, P, hom, hp⟩ := homogenize Q
    have pnz : P ≠ 0 := by
      intro pz
      apply hQ
      refine MvPolynomial.funext fun x => ?_
      let y : Fin (m + 1) → ℚ := Fin.cons 1 x
      have hy := hp ℚ y (by simp [y])
      have eq : y ∘ Fin.succ = x := by funext; simp [y]
      rw [pz, map_zero, eq] at hy
      rw [map_zero, ← aeval_eq_eval]
      exact hy.symm
    refine ⟨P, 0, pnz, by rw [hom.totalDegree pnz]; exact hom, by omega,
      fun E _ _ a h0 _ nz => .inl ?_⟩
    rw [hp E (a ∘ Fin.castSucc) h0] at nz
    exact nz

theorem reduction (core : NormalizedBound) : OAI.NumberTheory.Vojta.Unbounded.SharpHigherAbc := by
  rintro (_ | m) hn
  · omega
  intro ε hε b _
  obtain ⟨Q, hQ, hv⟩ := core m ε hε b
  obtain ⟨P, D, hp, hom, triple, transfer⟩ := change_exception hQ
  refine ⟨P, hp, hom, triple, fun u hu => ?_⟩
  obtain ⟨c, bound⟩ := hv u hu
  let c' := max c (max D 0)
  refine ⟨c', fun F E _ _ _ _ _ a hsum hnz ok degree => ?_⟩

  -- Descend to M=F(a).
  let M := ratioField F a
  have : NumberField M := NumberField.of_tower F E M
  let a' : Fin (m + 2) → M := fun i =>
    ⟨a i / a 0, IntermediateField.subset_adjoin F _ ⟨i, 0, rfl⟩⟩
  let j := (algebraMap M E).toRatAlgHom
  let t := (a 0)⁻¹
  have ht : t ≠ 0 := inv_ne_zero (hnz _)
  have eq (i) : j (a' i) = t * a i := div_eq_inv_mul ..
  have eq' : (fun i => algebraMap M E (a' i)) = t • a := funext eq
  have h0 : a' 0 = 1 := Subtype.ext (div_self (hnz _))
  have hs : ∑ i, a' i = 0 := by
    rw [← map_eq_zero j]
    simp only [map_sum, eq, ← Finset.mul_sum, hsum, mul_zero]
  have nz (i) : a' i ≠ 0 := by
    rw [← (map_ne_zero j), eq]
    exact mul_ne_zero ht (hnz _)
  have ok' : aeval (a' ∘ Fin.castSucc) P ≠ 0 := by
    rw [← map_ne_zero j, comp_aeval_apply]
    change aeval ((fun i => algebraMap M E (a' i)) ∘ Fin.castSucc) P ≠ 0
    rw [eq', avoid_smul_iff hom _ ht]
    exact ok

  -- Height unchanged; radical plus charge goes down.
  have rad := radical_add_charge_le F E nz
  rw [eq', radical_smul a ht] at rad
  rw [← tupleHeight_smul a ht, ← eq', tupleHeight_map]
  rcases transfer M a' h0 hs ok' with good | small
  · exact (bound F M degree a' hs nz h0 good).trans <| add_le_add (mul_le_mul_of_nonneg_left rad (by positivity))
        (mul_le_mul_of_nonneg_right (le_max_left ..) (cost_pos F u).le)
  · have Dc : D ≤ c' := (le_max_left _ _).trans (le_max_right _ _)
    have cpos : 0 ≤ c' := (le_max_right _ _).trans (le_max_right _ _)
    calc
      tupleHeight a' ≤ c' := small.trans Dc
      _ ≤ c' * cost u F := le_mul_of_one_le_right cpos (one_le_cost F hu.le)
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (by positivity)
          (add_nonneg (radical_nonneg a) (charge_nonneg F E)))

end OAI.NumberTheory.Vojta.Unbounded.HigherAbc

end

-- OAI.NumberTheory.Vojta.Unbounded.HigherAbc.Dehomogenization
section

namespace OAI.NumberTheory.Vojta.Unbounded.HigherAbc
open MvPolynomial

lemma slice {m : ℕ} (hm : 1 ≤ m) {P : MvPolynomial (Fin (m + 1)) ℚ}
    (hne : P ≠ 0) (hp : P.IsHomogeneous P.totalDegree) :
    ∃ q : MvPolynomial (Fin m) ℚ, q ≠ 0 ∧ q.totalDegree ≤ P.totalDegree ∧
      ∀ (E : Type) [Field E] [CharZero E] (x : Fin (m + 1) → E),
        x 0 = 1 → aeval (x ∘ Fin.succ) q = aeval x P := by
  let rows : Fin (m + 1) → MvPolynomial (Fin m) ℚ := Fin.cons 1 X
  let q := bind₁ rows P
  have he (E : Type) [Field E] [CharZero E] (x : Fin (m + 1) → E) (hx : x 0 = 1) :
      aeval (x ∘ Fin.succ) q = aeval x P := by
    dsimp only [q]
    rw [aeval_bind₁]
    congr 2
    funext i
    induction i using Fin.cases <;> simp [rows, hx]
  refine ⟨q, ?_, ?_, he⟩
  · obtain ⟨a, _, hn, h⟩ := avoiding (by omega) hne
    let t := (a 0)⁻¹
    have ht : t ≠ 0 := inv_ne_zero (hn _)
    have hx : (t • a) (Fin.castSucc 0) = 1 := inv_mul_cancel₀ (hn _)
    intro hz
    apply (avoid_smul_iff hp a ht).mpr h
    rw [← he ℚ _ hx, hz, map_zero]
  · simpa only [mul_one] using totalDegree_bind₁_le (x := rows)
      (n := 1) (by intro i; induction i using Fin.cases <;> simp [rows]) P

end OAI.NumberTheory.Vojta.Unbounded.HigherAbc

end

-- OAI.NumberTheory.Vojta.Unbounded.HigherAbc.ThreeTerms
section

/-! Absolute abc for triples, as needed for C. -/

namespace OAI.NumberTheory.Vojta.Unbounded
open MvPolynomial HigherAbc

theorem absoluteTriple_of_computableExceptionalDegree {D} (abc : ComputableExceptionalDegree 2 D) : AbsoluteTriple := by
  intro c hc u hu
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.mpr hc)
  have hc' : 1 + 1 / ((N + 1 : ℕ) : ℝ) ≤ c := by
    rw [Nat.cast_add_one]
    exact (lt_sub_iff_add_lt'.mp hN).le
  obtain ⟨P, hne, hp, _, bound⟩ := abc.2 (N + 1) (by omega)
  obtain ⟨C, h⟩ := bound u hu
  obtain ⟨q, hq, _, he⟩ := HigherAbc.slice (m := 1) le_rfl hne hp
  obtain ⟨L, hL⟩ := tripleBound hq
  let C' := max C (max L 0)
  refine ⟨C', fun E _ _ a hs nz => ?_⟩
  by_cases ok : aeval (a ∘ Fin.castSucc) P ≠ 0
  · exact (h E a hs nz ok).trans (add_le_add
      (mul_le_mul_of_nonneg_right hc' (radical_nonneg _))
      (mul_le_mul_of_nonneg_right (le_max_left ..) (cost_pos _ _).le))

  -- Bounded-height exception. Scale to first coordinate 1
  -- so that it's detected by q.
  let t := (a 0)⁻¹
  have ht : t ≠ 0 := inv_ne_zero (nz _)
  have h0 : (t • a) 0 = 1 := inv_mul_cancel₀ (nz _)
  have hs' : ∑ i, (t • a) i = 0 := by simp only [Pi.smul_apply, ← Finset.smul_sum, hs, smul_zero]
  have hq0 : aeval ((t • a) ∘ Fin.succ ∘ Fin.castSucc) q = 0 := by
    refine (he E ((t • a) ∘ Fin.castSucc) h0).trans ?_
    rw [← not_ne_iff, avoid_smul_iff hp a ht]; exact ok
  have hC : max L 0 ≤ C' := le_max_right ..
  calc
    tupleHeight a ≤ L := by rw [← tupleHeight_smul a ht]; exact hL E _ h0 hs' hq0
    _ ≤ C' := (le_max_left ..).trans hC
    _ ≤ C' * cost u E :=
      le_mul_of_one_le_right ((le_max_right ..).trans hC) (one_le_cost E hu.le)
    _ ≤ _ := le_add_of_nonneg_left (mul_nonneg (zero_lt_one.trans hc).le (radical_nonneg a))

end OAI.NumberTheory.Vojta.Unbounded

end
