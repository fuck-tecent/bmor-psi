import Conjectures.Erdos.P324.Part052
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.NumberTheory.FunctionField
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Topology.Spectral.ConstructibleTopology

-- Four-term estimates from OpenAI math 0a7d702ba75db81ba09de7600adeefcd637588c1,
-- ported and specialized to 4.36.0 using the CRX sources and changes.
-- Apache License, Version 2.0. See P324 for versions, credits and modifications.

-- OAI.NumberTheory.Vojta.Unbounded.HigherAbc.HeightInequality
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded
def ratioField (F : Type) [Field F] {ι E : Type} [Field E] [Algebra F E] (a : ι → E) :
    IntermediateField F E :=
  IntermediateField.adjoin F {x | ∃ i j, a i / a j = x}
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
noncomputable section
section
namespace OAI.NumberTheory.Vojta.Unbounded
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
def ComputableFourTermDegree : Prop := ∃ D, ComputableExceptionalDegree 3 D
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
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.HigherAbc
variable {n : ℕ}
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
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Transcendence.Arith Gauge LinearForms HigherAbc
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

-- OAI.NumberTheory.Vojta.Unbounded.RadicalExtension
noncomputable section
section
namespace OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian OAI.NumberTheory.Transcendence.Arith Gauge
variable {ι M E : Type} [Field M] [NumberField M] [Field E] [NumberField E]
lemma hasMean_localRad [Finite ι] {a : ι → M} (ha : ∀ i, a i ≠ 0) :
    HasMean (localRad a) (radical a) :=
  ⟨localRad_fin ha, (radical_eq_mean a).symm⟩
lemma localRad_map_le (j : M →+* E) (a : ι → M) (w : Place E) :
    localRad (fun i => j (a i)) w ≤ localRad a (w.comap j) := by
  classical
  simp only [localRad, Place.abv_comap]
  split
  · exact le_rfl
  · exact step_comap_ge M j w
lemma radical_map_le [Finite ι] (j : M →+* E) {a : ι → M} (ha : ∀ i, a i ≠ 0) :
    radical (fun i => j (a i)) ≤ radical a :=
  (hasMean_localRad (fun i => (map_ne_zero j).mpr (ha i))).le
    (OAI.NumberTheory.ABC.hasMean_comap j (hasMean_localRad ha)) (localRad_map_le j a)
variable [Algebra M E]
lemma localRad_comap_le (a : ι → M) (w : Place E) :
    localRad a (w.comap (algebraMap M E)) ≤
      localRad (fun i => algebraMap M E (a i)) w + localCharge M w := by
  classical
  simp only [localRad, Place.abv_comap]
  split
  · exact le_add_of_nonneg_right (localCharge_nonneg M w)
  · rw [localCharge, add_sub_cancel]
lemma radical_add_charge_le [Finite ι] (F E : Type) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F M] [Algebra M E] [Algebra F E] [IsScalarTower F M E]
    {a : ι → M} (ha : ∀ i, a i ≠ 0) :
    radical a + charge F M ≤ radical (fun i => algebraMap M E (a i)) + charge F E :=
  (add_charge_le) F M E (hasMean_localRad ha)
    (hasMean_localRad (fun i => (map_ne_zero _).mpr (ha i))) (localRad_comap_le a)
end OAI.NumberTheory.Vojta.Unbounded
end
end

-- OAI.NumberTheory.Vojta.Unbounded.HigherAbc.ProjectiveInvariance
noncomputable section
section
namespace OAI.NumberTheory.Vojta.Unbounded
open MvPolynomial
lemma ratioField_smul (F : Type) [Field F] {ι E : Type} [Field E] [Algebra F E]
    (a : ι → E) {t : E} (ht : t ≠ 0) :
    ratioField F (t • a) = ratioField F a := by
  simp only [ratioField, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht]
namespace HigherAbc
variable {n : ℕ}
lemma avoiding (hn : 2 ≤ n) {P : MvPolynomial (Fin n) ℚ} (hP : P ≠ 0) :
    ∃ a : Fin (n + 1) → ℚ, ∑ i, a i = 0 ∧ (∀ i, a i ≠ 0) ∧ aeval (a ∘ Fin.castSucc) P ≠ 0 := by
  rw [Ne, funext_set_iff (fun _ => Set.Ioi 0) (fun _ => Set.Ioi_infinite _)] at hP
  push Not at hP
  obtain ⟨x, hx, hP⟩ := hP
  rw [map_zero] at hP
  have xpos (i) : 0 < x i := hx _ trivial
  have : NeZero n := ⟨by omega⟩
  refine ⟨Fin.snoc x (-(∑ i, x i)), ?_, ?_, ?_⟩
  · simp [Fin.sum_univ_castSucc]
  · refine Fin.lastCases ?_ fun i => ?_
    · rw [Fin.snoc_last, neg_ne_zero]
      exact (Finset.sum_pos (fun i _ => xpos i) Finset.univ_nonempty).ne'
    · rw [Fin.snoc_castSucc]
      exact (xpos i).ne'
  · rw [aeval_eq_eval]
    simpa [Function.comp_def] using hP
lemma aeval_scale {ι R : Type} [Field R] [Algebra ℚ R] {P : MvPolynomial ι ℚ} {d : ℕ}
    (hp : P.IsHomogeneous d) (x : ι → R) (t : R) :
    aeval (t • x) P = t ^ d * aeval x P :=
  OAI.NumberTheory.ABC.Curve.aeval_smul hp t x
lemma avoid_smul_iff {E : Type} [Field E] [CharZero E] {P : MvPolynomial (Fin n) ℚ} {d : ℕ}
    (hp : P.IsHomogeneous d) (a : Fin (n + 1) → E) {t : E} (ht : t ≠ 0) :
    aeval ((t • a) ∘ Fin.castSucc) P ≠ 0 ↔ aeval (a ∘ Fin.castSucc) P ≠ 0 := by
  change aeval (t • (a ∘ Fin.castSucc)) P ≠ 0 ↔ _
  rw [aeval_scale hp, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ ht)]
end HigherAbc
end OAI.NumberTheory.Vojta.Unbounded
end
end

-- OAI.NumberTheory.Vojta.Unbounded.HigherAbc.Normalization
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.HigherAbc
open MvPolynomial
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
  have rad := radical_add_charge_le F E nz
  rw [eq', radical_smul a ht] at rad
  rw [← tupleHeight_smul a ht, ← eq', tupleHeight_map]
  rcases transfer M a' h0 hs ok' with good | small
  · exact (bound F M degree a' hs nz h0 good).trans <|
      (add_le_add) (mul_le_mul_of_nonneg_left rad (by positivity))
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
noncomputable section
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
noncomputable section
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

-- OAI.NumberTheory.Vojta.Unbounded.Four.AlgebraicClosure
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
open OAI.NumberTheory.Transcendence
abbrev AlgebraicNumbers : Type := qbar
def K : Type := AlgebraicNumbers
def dataK : Field K := (inferInstance : Field qbar)
instance : Field K := dataK
instance : CharZero K := (inferInstance : CharZero qbar)
instance : IsAlgClosure ℚ K := (inferInstance : IsAlgClosure ℚ qbar)
instance : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
def toQbar : K ≃ₐ[ℚ] qbar := AlgEquiv.refl
end OAI.NumberTheory.Vojta.Unbounded.Four
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.Plane.PlaneCurve
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
abbrev Poly := MvPolynomial (Fin 2) K
def coords {R : Type} [CommRing R] (x : Fin 2 → R) : Fin 4 → R :=
  ![1, x 0, x 1, -1 - x 0 - x 1]
def U (x : Fin 2 → K) : Prop :=
  ∀ i, coords x i ≠ 0
def locus (p : Poly) : Set (Fin 2 → K) :=
  {x | U x ∧ MvPolynomial.eval x p = 0}
structure PlaneCurve (p : Poly) : Prop where
  irr : Irreducible p
  monic : MonomialOrder.lex.leadingCoeff p = 1
  meets : (locus p).Nonempty
structure Curve where
  poly : Poly
  valid : PlaneCurve poly
def Curve.m (s : Curve) : ℕ := s.poly.totalDegree
end OAI.NumberTheory.Vojta.Unbounded.Four
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.Plane.FunctionField
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four.Curve
variable (s : Curve)
def ideal : Ideal Poly := Ideal.span {s.poly}
instance : s.ideal.IsPrime := by
  let _ : IsPrincipalIdealRing K := DivisionSemiring.isPrincipalIdealRing K
  exact (Ideal.span_singleton_prime s.valid.irr.ne_zero).mpr s.valid.irr.prime
abbrev CoordRing := Poly ⧸ s.ideal
def Fn := FractionRing s.CoordRing
abbrev coordinateFractionField : Field (FractionRing s.CoordRing) :=
  inferInstance
instance : Field s.Fn := s.coordinateFractionField
instance : Algebra K s.Fn := by
  change Algebra K (FractionRing s.CoordRing)
  infer_instance
instance : Algebra s.CoordRing s.Fn := by
  change Algebra s.CoordRing (FractionRing s.CoordRing)
  infer_instance
instance : IsScalarTower K s.CoordRing s.Fn := by
  change IsScalarTower K s.CoordRing (FractionRing s.CoordRing)
  infer_instance
instance : IsFractionRing s.CoordRing s.Fn := by
  change IsFractionRing s.CoordRing (FractionRing s.CoordRing)
  infer_instance
def χ (i : Fin 2) : s.Fn :=
  algebraMap s.CoordRing s.Fn (Ideal.Quotient.mk _ (MvPolynomial.X i))
def f : Fin 4 → s.Fn := coords s.χ
end OAI.NumberTheory.Vojta.Unbounded.Four.Curve
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Places
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
open scoped IntermediateField
variable {F : Type} [Field F] [Algebra K F]
def Nonconstant (x : F) : Prop :=
  ¬∃ a : K, algebraMap K F a = x
variable (F)
class IsCurve : Prop where
  exists_nonconstant_finite : ∃ x : F, Nonconstant x ∧ Module.Finite K⟮x⟯ F
structure Place where
  ord : F → ℤ
  ord_zero : ord 0 = 0
  ord_mul {x y} : x ≠ 0 → y ≠ 0 → ord (x * y) = ord x + ord y
  min_ord_le {x y} : x + y ≠ 0 → min (ord x) (ord y) ≤ ord (x + y)
  ord_algebraMap (a : K) : ord (algebraMap K F a) = 0
  exists_ord_one : ∃ z, ord z = 1
abbrev Divisor := Place F →₀ ℤ
variable {F}
namespace Place
variable (P : Place F)
abbrev Reg (x : F) : Prop := 0 ≤ P.ord x
def Van (x : F) : Prop := x = 0 ∨ 0 < P.ord x
def res (x : F) : K :=
  if 0 ≤ P.ord x then Classical.epsilon fun a => P.Van (x - algebraMap K F a)
  else 0
def value (x : F) : Option K :=
  if 0 ≤ P.ord x then some (P.res x) else none
end Place
def deg : Divisor F →+ ℤ :=
  Finsupp.liftAddHom fun _ => AddMonoidHom.id _
def divs (x : F) : Divisor F :=
  Classical.epsilon fun D => ∀ P, D P = P.ord x
def poles (x : F) : Divisor F := (-divs x) ⊔ 0
def fdeg (x : F) : ℕ := (deg (poles x)).toNat
def space (D : Divisor F) : Submodule K F := {
  carrier := {x | x = 0 ∨ ∀ P, -D P ≤ P.ord x}
  zero_mem' := .inl rfl, add_mem' := by
    intro x y hx hy
    rcases hx with rfl | hx
    · rwa [zero_add]
    rcases hy with rfl | hy
    · rw [add_zero]; exact .inr hx
    by_cases h : x + y = 0
    · exact .inl h
    exact .inr fun P => (le_min (hx _) (hy _)).trans (P.min_ord_le h)
  smul_mem' := by
    intro a x hx
    rw [Algebra.smul_def]
    by_cases h : algebraMap K F a * x = 0
    · exact .inl h
    obtain ⟨ha, hx'⟩ := mul_ne_zero_iff.mp h
    refine Or.inr fun P => ?_
    rw [P.ord_mul ha hx', P.ord_algebraMap, zero_add]
    exact (Or.resolve_left hx hx') P
}
def ell (D : Divisor F) : ℕ :=
  Module.finrank K (space D)
def genus (F : Type) [Field F] [Algebra K F] : ℕ :=
  ⨆ D : Divisor F, (deg D + 1 - (ell D : ℤ)).toNat
end OAI.NumberTheory.Vojta.Unbounded.Four
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.MarkedDivisor
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
variable {F ι : Type} [Field F] [Algebra K F]
def lineDiv [Finite ι] [Nonempty ι] (x : ι → F) : Place F →₀ ℤ :=
  letI := Fintype.ofFinite ι
  Finset.univ.sup' Finset.univ_nonempty fun i => - divs (x i)
def marks (x : ι → F) : Set (Place F) :=
  {P | ∃ i j, P.ord (x i) ≠ P.ord (x j)}
end OAI.NumberTheory.Vojta.Unbounded.Four
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.Arithmetic
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
abbrev Num := IntermediateField ℚ K
abbrev hgt {ι : Type} (x : ι → K) : ℝ := OAI.NumberTheory.Transcendence.Arith.projectiveHeight x
open Classical in
def rad (E : Num) [NumberField E] {ι : Type} (x : ι → K) : ℝ :=
  if h : ∀ i, x i ∈ E then radical (fun i => (⟨x i, h i⟩ : E)) else 0
lemma rad_eq {E : Num} [NumberField E] {ι : Type} {x : ι → K} (h : ∀ i, x i ∈ E) :
    rad E x = radical (fun i => (⟨x i, h i⟩ : E)) := dite_eq_left h
def Triple : Prop :=
  ∀ c : ℝ, 1 < c → ∀ u : ℝ, 0 < u → ∃ C : ℝ,
    ∀ (E : Num) [NumberField E] (x : Fin 3 → K),
      (∀ i, x i ∈ E) → (∀ i, x i ≠ 0) → ∑ i, x i = 0 →
        hgt x ≤ c * rad E x + C * cost u E
end OAI.NumberTheory.Vojta.Unbounded.Four
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.ExceptionalLocus
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
def Curve.g (s : Curve) : ℕ := genus s.Fn
def Curve.r (s : Curve) : ℕ := (marks s.f).ncard
def Box (c : ℝ) (s : Curve) : Prop :=
  s.g = 0 ∧ (s.m : ℝ) ≥ c * ((s.r : ℝ) - 2) ∨
  s.g = 1 ∧ (s.m : ℝ) ≥ c * (s.r : ℝ)
def bad (c : ℝ) : Set Poly :=
  {p | ∃ s : Curve, Box c s ∧ s.poly = p}
def exceptional (c : ℝ) : Set (Fin 2 → K) :=
  ⋃ p ∈ bad c, locus p
def equation (c : ℝ) : Poly := ∏ᶠ p ∈ bad c, p
def Closed (Z : Set (Fin 2 → K)) : Prop :=
  ∃ ps : Set Poly, Z = {x | U x ∧ ∀ p ∈ ps, MvPolynomial.eval x p = 0}
def Estimate (c : ℝ) (S : Set (Fin 2 → K)) : Prop :=
  ∀ u : ℝ, 0 < u → ∃ C : ℝ, ∀ (E : Num) [NumberField E] (x : Fin 2 → K),
    U x → x ∈ S → (∀ i, coords x i ∈ E) →
      hgt (coords x) ≤ c * rad E (coords x) + C * cost u E
def Forced (c : ℝ) (s : Curve) : Prop :=
  ∃ (E : Num) (_hE : NumberField E),
    ∀ (M : ℝ) (p : Poly), (locus s.poly \ locus p).Nonempty →
      ∃ x ∈ locus s.poly \ locus p, (∀ i, coords x i ∈ E) ∧
        c * rad E (coords x) + M < hgt (coords x)
structure Smallest (c : ℝ) : Prop where
  finite : (bad c).Finite
  nonzero : equation c ≠ 0
  union_eq : exceptional c = locus (equation c)
  rational : ∃ q : MvPolynomial (Fin 2) ℚ,
    MvPolynomial.map (algebraMap ℚ K) q = equation c
  closed : Closed (exceptional c)
  proper : ∃ x, U x ∧ x ∉ exceptional c
  no_isolated : ∀ p : Poly, (exceptional c \ locus p).Nonempty →
    (exceptional c \ locus p).Infinite
  upper : Estimate c (exceptional c)ᶜ
  minimal : ∀ Z, Closed Z → Estimate c Zᶜ → exceptional c ⊆ Z
  good : ∀ s : Curve, ¬ Box c s → Estimate c (locus s.poly)
  forced : ∀ s : Curve, Box c s → Forced c s
end OAI.NumberTheory.Vojta.Unbounded.Four
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.EvaluationField
noncomputable section
section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
variable {ι : Type}
lemma hgt_eq {E : Num} [NumberField E] [Finite ι] {x : ι → K} (h : ∀ i, x i ∈ E) :
    hgt x = tupleHeight (fun i => (⟨x i, h i⟩ : E)) := by
  rw [tupleHeight_eq]
  exact OAI.NumberTheory.Transcendence.Arith.projectiveHeight_map E.val (fun i => ⟨x i, h i⟩)
lemma rad_nonneg (E : Num) [NumberField E] (x : ι → K) : 0 ≤ rad E x := by
  unfold rad
  split
  · exact radical_nonneg _
  · exact le_refl _
end OAI.NumberTheory.Vojta.Unbounded.Four
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.TripleBound
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
open MvPolynomial
theorem triple (hb : AbsoluteTriple) : Triple := by
  intro c hc u hu
  obtain ⟨C, h⟩ := hb c hc u hu
  refine ⟨C, fun E _ x hx hn hsum => ?_⟩
  rw [hgt_eq hx, rad_eq hx]
  let y : Fin 3 → E := fun i => ⟨x i, hx i⟩
  apply h E y
  · exact E.val.injective (by rw [map_sum, map_zero]; exact hsum)
  · intro i hi
    exact hn i (by simpa [y] using congrArg Subtype.val hi)
private lemma slice {P : MvPolynomial (Fin 3) ℚ} (hn : P ≠ 0)
    (hp : P.IsHomogeneous P.totalDegree) :
    ∃ q : MvPolynomial (Fin 2) K, q ≠ 0 ∧ q.totalDegree ≤ P.totalDegree ∧
      ∀ x, eval x q = aeval ![1, x 0, x 1] P := by
  obtain ⟨p, pn, pd, pe⟩ := HigherAbc.slice (m := 2) (by decide) hn hp
  let f := algebraMap ℚ K
  refine ⟨map f p, ?_, ?_, ?_⟩
  · intro h
    exact pn (map_injective _ f.injective (h.trans (map_zero _).symm))
  · rw [totalDegree, support_map_of_injective _ f.injective]
    exact pd
  · intro x
    rw [eval_map, ← pe K _ (by simp)]
    have h : ![1, x 0, x 1] ∘ Fin.succ = x := by
      funext i
      fin_cases i <;> rfl
    rw [h]
    rfl
def Initial (D : ℕ → ℕ) : Prop :=
  Computable D ∧
    ∀ n : ℕ, 1 ≤ n → ∀ c : ℝ, 1 + 1 / (n : ℝ) ≤ c →
      ∃ p : Poly, p ≠ 0 ∧ p.totalDegree ≤ D n ∧ Estimate c (locus p)ᶜ
theorem initial {D} (he : ComputableExceptionalDegree 3 D) : Initial D := by
  obtain ⟨hc, h⟩ := he
  refine ⟨hc, fun n hn c hc => ?_⟩
  obtain ⟨P, hPn, hPh, hPd, hP⟩ := h n hn
  obtain ⟨p, pn, pdeg, pe⟩ := slice hPn hPh
  refine ⟨p, pn, pdeg.trans hPd, fun u hu => ?_⟩
  obtain ⟨C, hU⟩ := hP u hu
  refine ⟨C, fun E _ x hx hg hmem => ?_⟩
  refine le_trans ?_ (add_le_add
    (mul_le_mul_of_nonneg_right hc (rad_nonneg E _)) le_rfl)
  rw [hgt_eq hmem, rad_eq hmem]
  let y : Fin 4 → E := fun i => ⟨coords x i, hmem i⟩
  apply hU E y
  · apply E.val.injective
    rw [map_sum, map_zero]
    change ∑ i, coords x i = 0
    simp [Fin.sum_univ_succ, coords]
  · intro i hi
    exact hx i (congrArg Subtype.val hi)
  · intro hz
    apply hg
    refine ⟨hx, ?_⟩
    have hh : ![1, x 0, x 1] = (fun i => E.val ((y ∘ Fin.castSucc) i)) := by
      funext i
      fin_cases i <;> rfl
    rw [pe, hh, ← comp_aeval_apply]
    exact (congrArg E.val hz).trans (map_zero _)
end OAI.NumberTheory.Vojta.Unbounded.Four
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.CurveBounds
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
open MvPolynomial
section
structure Criterion (c : ℝ) : Prop where
  good (s : Curve) : ¬ Box c s → Estimate c (locus s.poly)
  forced (s : Curve) : Box c s → Forced c s
variable {c : ℝ}
namespace Estimate
lemma subset {S T} (e : Estimate c T) (h : S ⊆ T) : Estimate c S := by
  intro u hu
  obtain ⟨C, e⟩ := e u hu
  exact ⟨C, fun E _ x hx hx' => e E x hx (h hx')⟩
lemma empty : Estimate c ∅ := by
  intro _ _
  exact ⟨0, fun _ _ _ _ hx => hx.elim⟩
lemma union {S T} (e : Estimate c S) (e' : Estimate c T) : Estimate c (S ∪ T) := by
  intro u hu
  obtain ⟨C, h⟩ := e u hu
  obtain ⟨C', h'⟩ := e' u hu
  refine ⟨max C C', fun E _ x hx hx' hE => ?_⟩
  have h0 := (cost_pos E u).le
  rcases hx' with hx' | hx'
  · exact (h E x hx hx' hE).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_max_left ..) h0))
  · exact (h' E x hx hx' hE).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (le_max_right ..) h0))
end Estimate
end
end OAI.NumberTheory.Vojta.Unbounded.Four
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.DivisorBounds
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
open Filter
open scoped IntermediateField
class PlaceTheory : Prop where
  residue {F : Type} [Field F] [Algebra K F] [IsCurve F] (P : Place F)
    {x : F} (hx : P.Reg x) : ∃ a : K, P.Van (x - algebraMap K F a)
  place_of_not_top {F : Type} [Field F] [Algebra K F] [IsCurve F]
    (V : ValuationSubring F) (hne : V ≠ ⊤) (h : ∀ a : K, algebraMap K F a ∈ V) :
    ∃ P : Place F, ∀ x, P.Reg x ↔ x ∈ V
class FinitenessOfSupport : Prop extends PlaceTheory where
  finite {F : Type} [Field F] [Algebra K F] [IsCurve F] (x : F) :
    Set.Finite {P : Place F | P.ord x ≠ 0}
class DivisorTheory : Prop extends FinitenessOfSupport where
  fdeg_eq {F : Type} [Field F] [Algebra K F] [IsCurve F]
    {x : F} (hx : Nonconstant x) : fdeg x = Module.finrank K⟮x⟯ F
  separate {F : Type} [Field F] [Algebra K F] [IsCurve F] (P Q : Place F)
    (hne : P ≠ Q) {t : F} (ht : Nonconstant t) (hp : P.Reg t) (hq : Q.Reg t) :
    ∃ x : F, IsIntegral (Algebra.adjoin K {t}) x ∧ P.res x ≠ Q.res x
class RiemannRochBounds : Prop extends DivisorTheory where
  rr_lower {F : Type} [Field F] [Algebra K F] [IsCurve F] (D : Divisor F) :
    deg D + 1 - (genus F : ℤ) ≤ (ell D : ℤ)
  rr_high (F : Type) [Field F] [Algebra K F] [IsCurve F] :
    ∃ n : ℤ, ∀ D : Divisor F, n ≤ deg D →
      (ell D : ℤ) = deg D + 1 - (genus F : ℤ)
variable {F : Type} [Field F] [Algebra K F]
def fiber (x : F) (a : Option K) : Set (Place F) := {P | P.value x = a}
class FunctionFieldTheory : Prop extends RiemannRochBounds where
  generic_fiber {F : Type} [Field F] [Algebra K F] [IsCurve F]
    {x : F} (hx : Nonconstant x) :
    ∀ᶠ a : K in cofinite, (fiber x (some a)).ncard = fdeg x
  hurwitz {F : Type} [Field F] [Algebra K F] [IsCurve F]
    {x : F} (hx : Nonconstant x) :
    ∃ s : Finset (Option K),
      2 * (fdeg x : ℤ) + 2 * (genus F : ℤ) - 2 ≤
        ∑ a ∈ s, ((fdeg x : ℤ) - ((fiber x a).ncard : ℤ))
export PlaceTheory (place_of_not_top)
export RiemannRochBounds (rr_lower rr_high)
export FunctionFieldTheory (generic_fiber hurwitz)
variable [IsCurve F]
theorem Nonconstant.fdeg_eq [DivisorTheory] {x : F} (hx : Nonconstant x) :
    fdeg x = Module.finrank K⟮x⟯ F := DivisorTheory.fdeg_eq hx
theorem Place.separate [DivisorTheory] (P Q : Place F) (hne : P ≠ Q)
    {t : F} (ht : Nonconstant t) (hp : P.Reg t) (hq : Q.Reg t) :
    ∃ x : F, IsIntegral (Algebra.adjoin K {t}) x ∧ P.res x ≠ Q.res x :=
  DivisorTheory.separate P Q hne ht hp hq
end OAI.NumberTheory.Vojta.Unbounded.Four
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Orders
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
namespace Place
variable {F : Type} [Field F] [Algebra K F] (P : Place F) {x y : F}
@[simp] lemma ord_at_zero : P.ord 0 = 0 := P.ord_zero
@[simp] lemma ord_at_constant (a : K) : P.ord (algebraMap K F a) = 0 := P.ord_algebraMap a
theorem ext {P Q : Place F} (h : ∀ z, P.ord z = Q.ord z) :
    P = Q := by
  cases P; cases Q
  congr
  exact funext h
@[simp] theorem ord_one : P.ord 1 = 0 := by simpa using P.ord_algebraMap 1
theorem ord_C_mul {a : K} (ha : a ≠ 0) (x : F) :
    P.ord (algebraMap K F a * x) = P.ord x := by
  by_cases h : x = 0
  · simp [h]
  rw [P.ord_mul ((map_ne_zero _).mpr ha) h, P.ord_algebraMap, zero_add]
theorem ord_smul {a : K} (ha : a ≠ 0) (x : F) : P.ord (a • x) = P.ord x := by
  simpa only [Algebra.smul_def] using P.ord_C_mul ha x
@[simp] theorem ord_neg (x : F) : P.ord (-x) = P.ord x := by
  simpa using P.ord_C_mul (a := -1) (by simp) x
@[simp] theorem ord_inv (x : F) : P.ord x⁻¹ = -P.ord x := by
  by_cases h : x = 0
  · simp [h]
  have := P.ord_mul h (inv_ne_zero h)
  rw [mul_inv_cancel₀ h, ord_one] at this
  omega
theorem ord_div (hx : x ≠ 0) (hy : y ≠ 0) :
    P.ord (x / y) = P.ord x - P.ord y := by
  rw [div_eq_mul_inv, P.ord_mul hx (inv_ne_zero hy), ord_inv, sub_eq_add_neg]
theorem ord_pow (x : F) (n : ℕ) : P.ord (x ^ n) = n * P.ord x := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases h : x = 0
    · simp [h]
    rw [pow_succ, P.ord_mul (pow_ne_zero _ h) h, ih, Nat.cast_succ, add_mul, one_mul]
theorem ord_zpow (x : F) (n : ℤ) : P.ord (x ^ n) = n * P.ord x := by
  cases n with
  | ofNat n => simpa using P.ord_pow x n
  | negSucc n => rw [zpow_negSucc, ord_inv, ord_pow, ← neg_mul]; rfl
theorem ne_zero_of_ord_ne (h : P.ord x ≠ 0) : x ≠ 0 := by
  rintro rfl
  exact h P.ord_zero
theorem exists_ord_eq (n : ℤ) : ∃ x : F, x ≠ 0 ∧ P.ord x = n := by
  obtain ⟨t, ht⟩ := P.exists_ord_one
  have ht' : t ≠ 0 := P.ne_zero_of_ord_ne (by omega)
  exact ⟨t ^ n, zpow_ne_zero _ ht', by rw [ord_zpow, ht, mul_one]⟩
theorem min_ord_sub_le (h : x - y ≠ 0) :
    min (P.ord x) (P.ord y) ≤ P.ord (x - y) := by
  rw [sub_eq_add_neg] at h ⊢
  simpa only [ord_neg] using P.min_ord_le h
theorem add_ne_zero_of_ord_ne (h : P.ord x ≠ P.ord y) : x + y ≠ 0 := by
  intro h0
  exact h (by rw [eq_neg_of_add_eq_zero_left h0, ord_neg])
theorem ord_add_of_lt (hx : x ≠ 0) (hlt : P.ord x < P.ord y) :
    P.ord (x + y) = P.ord x := by
  have := P.min_ord_le (P.add_ne_zero_of_ord_ne hlt.ne)
  have hx' : x + y - y ≠ 0 := by simpa using hx
  have h := P.min_ord_sub_le hx'
  rw [add_sub_cancel_right] at h
  omega
theorem ord_sub_of_lt (hx : x ≠ 0) (hlt : P.ord x < P.ord y) :
    P.ord (x - y) = P.ord x := by
  rw [sub_eq_add_neg]
  exact P.ord_add_of_lt hx (by rwa [ord_neg])
theorem ord_add_eq_min (hx : x ≠ 0) (hy : y ≠ 0) (h : P.ord x ≠ P.ord y) :
    P.ord (x + y) = min (P.ord x) (P.ord y) := by
  rcases h.lt_or_gt with h | h
  · rw [P.ord_add_of_lt hx h, min_eq_left h.le]
  · rw [add_comm, P.ord_add_of_lt hy h, min_eq_right h.le]
@[simp] theorem reg_zero : P.Reg 0 := P.ord_zero.ge
@[simp] theorem reg_algebraMap (a : K) : P.Reg (algebraMap K F a) :=
  (P.ord_algebraMap a).ge
@[simp] theorem reg_one : P.Reg 1 := P.ord_one.ge
theorem reg_add (hx : P.Reg x) (hy : P.Reg y) : P.Reg (x + y) := by
  by_cases h : x + y = 0
  · simp [h]
  exact le_trans (le_min hx hy) (P.min_ord_le h)
theorem reg_mul (hx : P.Reg x) (hy : P.Reg y) : P.Reg (x * y) := by
  by_cases h : x * y = 0
  · simp [h]
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h
  rw [Reg, P.ord_mul h1 h2]
  exact add_nonneg hx hy
@[simp] theorem reg_neg : P.Reg (-x) ↔ P.Reg x := by simp [Reg]
theorem reg_sub (hx : P.Reg x) (hy : P.Reg y) : P.Reg (x - y) := by
  rw [sub_eq_add_neg]
  exact P.reg_add hx (P.reg_neg.mpr hy)
theorem reg_inv_iff : P.Reg x⁻¹ ↔ P.ord x ≤ 0 := by simp [Reg]
theorem reg_div_iff (hx : x ≠ 0) (hy : y ≠ 0) :
    P.Reg (x / y) ↔ P.ord y ≤ P.ord x := by
  rw [Reg, P.ord_div hx hy, sub_nonneg]
def O : Subalgebra K F := {
  carrier := {x | P.Reg x}
  zero_mem' := P.reg_zero
  one_mem' := P.reg_one
  mul_mem' := P.reg_mul, add_mem' := P.reg_add
  algebraMap_mem' := P.reg_algebraMap
}
def valSub : ValuationSubring F where
  toSubring := P.O.toSubring
  mem_or_inv_mem' x := (le_total 0 (P.ord x)).imp id P.reg_inv_iff.mpr
theorem mem_O : x ∈ P.O ↔ P.Reg x := .rfl
theorem mem_valSub : x ∈ P.valSub ↔ P.Reg x := .rfl
theorem valSub_ne_top : P.valSub ≠ ⊤ := by
  obtain ⟨z, -, hz⟩ := P.exists_ord_eq (-1)
  intro h
  have : z ∈ P.valSub := by rw [h]; trivial
  rw [mem_valSub, Reg, hz] at this
  omega
theorem reg_pow (hx : P.Reg x) (n : ℕ) : P.Reg (x ^ n) :=
  P.O.pow_mem hx n
theorem reg_aeval (hx : P.Reg x) (p : Polynomial K) : P.Reg (Polynomial.aeval x p) :=
  (Algebra.adjoin_le <| Set.singleton_subset_iff.mpr (P.mem_O.mpr hx))
    (Polynomial.aeval_mem_adjoin_singleton K x)
variable {ι : Type*}
theorem reg_sum {s : Finset ι} {f : ι → F} (hf : ∀ i ∈ s, P.Reg (f i)) :
    P.Reg (∑ i ∈ s, f i) := P.O.sum_mem hf
theorem reg_of_isIntegral {S : Subalgebra K F} (h : S ≤ P.O) (hx : IsIntegral S x) :
    P.Reg x := by
  have hint : IsIntegral P.O x :=
    RingHom.IsIntegralElem.of_comp (f := (Subalgebra.inclusion h).toRingHom)
      (g := algebraMap P.O F) hx
  change IsIntegral P.valSub x at hint
  obtain ⟨u, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact u.property
@[simp] theorem van_zero : P.Van 0 := .inl rfl
theorem van_iff (hx : x ≠ 0) : P.Van x ↔ 0 < P.ord x :=
  or_iff_right hx
theorem reg_of_van (hx : P.Van x) : P.Reg x := by
  rcases hx with rfl | hx
  · exact P.reg_zero
  exact hx.le
theorem van_add (hx : P.Van x) (hy : P.Van y) : P.Van (x + y) := by
  by_cases hx0 : x = 0
  · simpa [hx0] using hy
  by_cases hy0 : y = 0
  · simpa [hy0] using hx
  by_cases h : x + y = 0
  · exact .inl h
  exact .inr (lt_of_lt_of_le (lt_min ((P.van_iff hx0).mp hx) ((P.van_iff hy0).mp hy))
    (P.min_ord_le h))
theorem van_mul (hx : P.Reg x) (hy : P.Van y) : P.Van (x * y) := by
  by_cases h : x * y = 0
  · exact .inl h
  obtain ⟨hx', hy'⟩ := mul_ne_zero_iff.mp h
  refine .inr ?_
  rw [P.ord_mul hx' hy']
  exact add_pos_of_nonneg_of_pos hx ((P.van_iff hy').mp hy)
@[simp] theorem van_neg : P.Van (-x) ↔ P.Van x := by simp [Van]
theorem van_sub (hx : P.Van x) (hy : P.Van y) : P.Van (x - y) := by
  rw [sub_eq_add_neg]
  exact P.van_add hx (P.van_neg.mpr hy)
variable {a : K}
@[simp] theorem van_algebraMap : P.Van (algebraMap K F a) ↔ a = 0 := by simp [Van]
theorem reg_of_van_sub (h : P.Van (x - algebraMap K F a)) : P.Reg x := by
  simpa using P.reg_add (P.reg_of_van h) (P.reg_algebraMap a)
theorem res_eq_of_van_sub (h : P.Van (x - algebraMap K F a)) : P.res x = a := by
  have h' : P.Van (x - algebraMap K F (P.res x)) := by
    rw [res, ite_eq_left (P.reg_of_van_sub h)]
    exact Classical.epsilon_spec (p := fun b => P.Van (x - algebraMap K F b)) ⟨a, h⟩
  rw [← sub_eq_zero, ← P.van_algebraMap, map_sub]
  simpa using P.van_sub h h'
@[simp] theorem res_algebraMap (a : K) : P.res (algebraMap K F a) = a :=
  P.res_eq_of_van_sub (by simp)
@[simp] theorem res_zero : P.res 0 = 0 := by simpa using P.res_algebraMap 0
@[simp] theorem res_one : P.res 1 = 1 := by simpa using P.res_algebraMap 1
theorem value_eq_some (hx : P.Reg x) : P.value x = some (P.res x) :=
  ite_eq_left hx
@[simp] theorem value_eq_none_iff : P.value x = none ↔ P.ord x < 0 := by
  simp [value]
theorem value_eq_some_iff : P.value x = some a ↔ P.Reg x ∧ P.res x = a := by
  by_cases h : 0 ≤ P.ord x <;> simp [value, Reg, h]
@[simp] theorem value_algebraMap (a : K) : P.value (algebraMap K F a) = some a := by
  simp [value_eq_some_iff]
theorem res_eq_zero_of_not_reg (hx : ¬ P.Reg x) : P.res x = 0 := ite_eq_right hx
theorem reg_of_res_ne (hx : P.res x ≠ 0) : P.Reg x :=
  of_not_not fun h => hx (P.res_eq_zero_of_not_reg h)
variable [PlaceTheory] [IsCurve F]
theorem van_sub_res (hx : P.Reg x) : P.Van (x - algebraMap K F (P.res x)) := by
  rw [res, ite_eq_left hx]
  exact Classical.epsilon_spec (PlaceTheory.residue P hx)
theorem res_eq_iff (hx : P.Reg x) :
    P.res x = a ↔ P.Van (x - algebraMap K F a) :=
  ⟨by rintro rfl; exact P.van_sub_res hx, P.res_eq_of_van_sub⟩
theorem value_eq_iff_van :
    P.value x = some a ↔ P.Van (x - algebraMap K F a) := by
  rw [value_eq_some_iff]
  exact ⟨fun ⟨hx,h⟩ => (P.res_eq_iff hx).mp h,
    fun h => ⟨P.reg_of_van_sub h, P.res_eq_of_van_sub h⟩⟩
theorem res_eq_zero_iff (hx : P.Reg x) : P.res x = 0 ↔ P.Van x := by
  rw [P.res_eq_iff hx, map_zero, sub_zero]
theorem res_add (hx : P.Reg x) (hy : P.Reg y) :
    P.res (x + y) = P.res x + P.res y := by
  apply P.res_eq_of_van_sub
  rw [map_add, add_sub_add_comm]
  exact P.van_add (P.van_sub_res hx) (P.van_sub_res hy)
theorem res_mul (hx : P.Reg x) (hy : P.Reg y) :
    P.res (x * y) = P.res x * P.res y := by
  apply P.res_eq_of_van_sub
  let a := algebraMap K F (P.res x)
  let b := algebraMap K F (P.res y)
  rw [map_mul]
  change P.Van (x * y - a * b)
  rw [show x * y - a * b = x * (y - b) + b * (x - a) by ring]
  exact P.van_add (P.van_mul hx (P.van_sub_res hy))
    (P.van_mul (P.reg_algebraMap _) (P.van_sub_res hx))
def resHom : P.O →ₐ[K] K where
  toFun z := P.res z
  map_zero' := P.res_zero
  map_one' := P.res_one
  map_add' z w := P.res_add z.property w.property
  map_mul' z w := P.res_mul z.property w.property
  commutes' := P.res_algebraMap
@[simp] theorem resHom_apply (z : P.O) : P.resHom z = P.res z := rfl
theorem res_ne_zero_iff : P.res x ≠ 0 ↔ x ≠ 0 ∧ P.ord x = 0 := by
  constructor
  · intro h
    have hx := P.reg_of_res_ne h
    rw [Ne, P.res_eq_zero_iff hx, Van, not_or] at h
    exact ⟨h.1, le_antisymm (not_lt.mp h.2) hx⟩
  · rintro ⟨hx, he⟩
    rw [Ne, P.res_eq_zero_iff he.ge, P.van_iff hx, he]
    exact lt_irrefl _
@[simp] theorem res_neg (x : F) : P.res (-x) = -P.res x := by
  by_cases hx : P.Reg x
  · exact map_neg P.resHom ⟨x, hx⟩
  rw [P.res_eq_zero_of_not_reg (mt P.reg_neg.mp hx),
    P.res_eq_zero_of_not_reg hx, neg_zero]
theorem res_sub (hx : P.Reg x) (hy : P.Reg y) :
    P.res (x - y) = P.res x - P.res y :=
  map_sub P.resHom ⟨x, hx⟩ ⟨y, hy⟩
@[simp] theorem res_inv (x : F) : P.res x⁻¹ = (P.res x)⁻¹ := by
  by_cases hx : P.res x = 0
  · rw [hx, inv_zero]
    by_contra h
    exact ((P.res_ne_zero_iff).mpr (by simpa using P.res_ne_zero_iff.mp h)) hx
  obtain ⟨hx', he⟩ := P.res_ne_zero_iff.mp hx
  apply eq_inv_of_mul_eq_one_left
  rw [← P.res_mul (P.reg_inv_iff.mpr he.le) he.ge, inv_mul_cancel₀ hx', res_one]
theorem res_div (hx : P.Reg x) (hy : P.ord y ≤ 0) :
    P.res (x / y) = P.res x / P.res y := by
  rw [div_eq_mul_inv, P.res_mul hx (P.reg_inv_iff.mpr hy), res_inv, div_eq_mul_inv]
theorem res_pow (x : F) (n : ℕ) : P.res (x ^ n) = P.res x ^ n := by
  by_cases hx : P.Reg x
  · exact map_pow P.resHom ⟨x, hx⟩ n
  rcases n with _ | n
  · simp
  rw [P.res_eq_zero_of_not_reg hx, zero_pow (Nat.succ_ne_zero _)]
  apply P.res_eq_zero_of_not_reg
  rw [Reg, ord_pow, not_le]
  exact mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (Nat.succ_pos _)) (not_le.mp hx)
theorem res_aeval (hx : P.Reg x) (p : Polynomial K) :
    P.res (Polynomial.aeval x p) = p.eval (P.res x) := by
  let z : P.O := ⟨x, hx⟩
  change P.res (Polynomial.aeval (P.O.val z) p) = _
  rw [Polynomial.aeval_algHom_apply]
  exact (Polynomial.aeval_algHom_apply P.resHom z p).symm
omit [PlaceTheory] [IsCurve F] in
theorem reg_mv {f : ι → F} (hf : ∀ i, P.Reg (f i)) (p : MvPolynomial ι K) :
    P.Reg (MvPolynomial.aeval f p) := by
  let g : ι → P.O := fun i => ⟨f i, hf i⟩
  change P.Reg (MvPolynomial.aeval (fun i => P.O.val (g i)) p)
  rw [← MvPolynomial.comp_aeval_apply]
  exact (MvPolynomial.aeval g p).property
theorem res_mv {f : ι → F} (hf : ∀ i, P.Reg (f i)) (p : MvPolynomial ι K) :
    P.res (MvPolynomial.aeval f p) = MvPolynomial.eval (P.res ∘ f) p := by
  let g : ι → P.O := fun i => ⟨f i, hf i⟩
  change P.res (MvPolynomial.aeval (fun i => P.O.val (g i)) p) = _
  rw [← MvPolynomial.comp_aeval_apply, ← MvPolynomial.aeval_eq_eval]
  exact MvPolynomial.comp_aeval_apply g P.resHom p
theorem res_sum {s : Finset ι} {f : ι → F} (hf : ∀ i ∈ s, P.Reg (f i)) :
    P.res (∑ i ∈ s, f i) = ∑ i ∈ s, P.res (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    have hi := hf i (Finset.mem_insert_self ..)
    have hs := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert h, Finset.sum_insert h, P.res_add hi (P.reg_sum hs), ih hs]
end Place
namespace Place
variable {F : Type} [Field F] [Algebra K F]
theorem ext_of_reg_imp {P Q : Place F} (h : ∀ z, P.Reg z → Q.Reg z) : P = Q := by
  obtain ⟨t, ht0, ht⟩ := P.exists_ord_eq 1
  have scale (z : F) : Q.ord z = P.ord z * Q.ord t := by
    by_cases hz : z = 0
    · simp [hz]
    let y := z / (t ^ P.ord z)
    have htz := zpow_ne_zero (P.ord z) ht0
    have py : P.ord y = 0 := by
      rw [show y = _ / _ from rfl, P.ord_div hz htz, ord_zpow, ht, mul_one, sub_self]
    have qy := le_antisymm (Q.reg_inv_iff.mp (h _ (P.reg_inv_iff.mpr py.le))) (h _ py.ge)
    unfold y at qy
    rw [Q.ord_div hz htz, ord_zpow, sub_eq_zero] at qy
    exact qy
  obtain ⟨u, hu⟩ := Q.exists_ord_one
  have htq : Q.ord t = 1 := by
    have hd : Q.ord t ∣ 1 := ⟨P.ord u, by rw [mul_comm, ← scale, hu]⟩
    have hq : 0 ≤ Q.ord t := h _ (by rw [Reg, ht]; decide)
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hd) with hh | hh <;> omega
  exact ext fun z => by rw [scale z, htq, mul_one]
end Place
end OAI.NumberTheory.Vojta.Unbounded.Four
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Divisor
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
open Filter
variable {F : Type} [Field F] [Algebra K F]
variable {D E : Divisor F} {P : Place F} {x y : F}
theorem deg_apply (D : Divisor F) : deg D = ∑ P ∈ D.support, D P := rfl
theorem deg_eq_sum (D : Divisor F) {s : Finset (Place F)} (h : D.support ⊆ s) :
    deg D = ∑ P ∈ s, D P :=
  Finset.sum_subset h fun _ _ hP => Finsupp.notMem_support_iff.mp hP
@[simp] theorem deg_single (P : Place F) (n : ℤ) :
    deg (Finsupp.single P n) = n := Finsupp.degree_single P n
theorem single_le_divisor (h : 0 ≤ D) {n : ℤ} :
    Finsupp.single P n ≤ D ↔ n ≤ D P := by
  refine ⟨fun le => by simpa using le P, ?_⟩
  intro le Q
  by_cases e : Q = P
  · simpa [e]
  · rw [Finsupp.single_eq_of_ne e]
    exact h Q
theorem deg_nonneg (h : 0 ≤ D) : 0 ≤ deg D := Finset.sum_nonneg fun P _ => h P
theorem deg_mono (h : D ≤ E) : deg D ≤ deg E := by
  rw [← sub_nonneg, ← map_sub]
  exact deg_nonneg (sub_nonneg.mpr h)
theorem coeff_le_deg (h : 0 ≤ D) (P : Place F) : D P ≤ deg D := by
  rw [← deg_single P (D P)]
  exact deg_mono ((single_le_divisor h).mpr le_rfl)
theorem deg_eq_zero_iff (h : 0 ≤ D) : deg D = 0 ↔ D = 0 := by
  refine ⟨fun e => le_antisymm (fun P => (coeff_le_deg h P).trans e.le) h, ?_⟩
  rintro rfl
  exact map_zero _
theorem eq_of_le_of_deg_eq (h : D ≤ E) (e : deg D = deg E) : D = E := by
  rw [← sub_eq_zero, ← map_sub] at e
  have := (deg_eq_zero_iff (sub_nonneg.mpr h)).mp (by rwa [← neg_sub, map_neg, neg_eq_zero])
  exact (sub_eq_zero.mp this).symm
theorem deg_strictMono : StrictMono (deg (F := F)) :=
  fun _ _ h => lt_of_le_of_ne (deg_mono h.le) fun e => h.ne (eq_of_le_of_deg_eq h.le e)
theorem support_card_le_deg (h : 0 ≤ D) : (D.support.card : ℤ) ≤ deg D := by
  calc
    _ = ∑ _P ∈ D.support, (1 : ℤ) := by simp
    _ ≤ _ := Finset.sum_le_sum fun P hp =>
      Int.add_one_le_iff.mpr (lt_of_le_of_ne' (h P) (Finsupp.mem_support_iff.mp hp))
theorem exists_coeff_pos (h : 0 < deg D) : ∃ P, 0 < D P := by
  by_contra! hn
  have hle : D ≤ 0 := hn
  exact (not_lt.mpr (by simpa using deg_mono hle)) h
theorem divisor_nonneg_induction {M : Divisor F → Prop} (zero : M 0)
    (add : ∀ D, 0 ≤ D → M D → ∀ P, M (D + Finsupp.single P 1)) :
    ∀ D, 0 ≤ D → M D := by
  intro D
  induction D using (measure (fun D : Divisor F => (deg D).toNat)).wf.induction with
  | h D ih =>
    intro hD
    rcases (deg_nonneg hD).eq_or_lt with he | hp
    · rwa [(deg_eq_zero_iff hD).mp he.symm]
    obtain ⟨P, hP⟩ := exists_coeff_pos hp
    let E := D - Finsupp.single P 1
    have hE : 0 ≤ E := sub_nonneg.mpr ((single_le_divisor hD).mpr (by omega))
    have lt : (deg E).toNat < (deg D).toNat := by
      rw [show deg E = _ from map_sub .., deg_single]
      omega
    simpa only [E, sub_add_cancel] using add E hE (ih E lt hE) P
theorem poles_nonneg (x : F) : 0 ≤ poles x := le_sup_right
theorem deg_poles (x : F) : deg (poles x) = fdeg x :=
  (Int.toNat_of_nonneg (deg_nonneg (poles_nonneg _))).symm
variable [FinitenessOfSupport] [IsCurve F]
theorem eventually_ord_eq_zero (x : F) : ∀ᶠ P : Place F in cofinite, P.ord x = 0 :=
  FinitenessOfSupport.finite x
theorem eventually_reg (x : F) : ∀ᶠ P : Place F in cofinite, P.Reg x :=
  (eventually_ord_eq_zero x).mono fun _ h => h.ge
theorem eventually_res_ne_zero (hx : x ≠ 0) :
    ∀ᶠ P : Place F in cofinite, P.res x ≠ 0 :=
  (eventually_ord_eq_zero x).mono fun P h => P.res_ne_zero_iff.mpr ⟨hx,h⟩
@[simp] theorem divs_apply (x : F) (P : Place F) : divs x P = P.ord x :=
  Classical.epsilon_spec (p := fun D : Divisor F => ∀ P, D P = P.ord x)
    ⟨Finsupp.ofSupportFinite _ (FinitenessOfSupport.finite x), fun _ => rfl⟩ P
@[simp] theorem divs_algebraMap (a : K) :
    divs (algebraMap K F a) = 0 := Finsupp.ext fun _ => by simp
@[simp] theorem divs_zero : divs (0 : F) = 0 := by simpa using divs_algebraMap (F := F) 0
@[simp] theorem divs_one : divs (1 : F) = 0 := by simpa using divs_algebraMap (F := F) 1
theorem divs_mul (hx : x ≠ 0) (hy : y ≠ 0) : divs (x * y) = divs x + divs y :=
  Finsupp.ext fun _ => by simp [Place.ord_mul _ hx hy]
@[simp] theorem divs_neg (x : F) : divs (-x) = divs x :=
  Finsupp.ext fun _ => by simp
@[simp] theorem divs_inv (x : F) : divs x⁻¹ = -divs x :=
  Finsupp.ext fun _ => by simp
theorem divs_div (hx : x ≠ 0) (hy : y ≠ 0) : divs (x / y) = divs x - divs y := by
  rw [div_eq_mul_inv, divs_mul hx (inv_ne_zero hy), divs_inv, sub_eq_add_neg]
theorem divs_pow (x : F) (n : ℕ) : divs (x ^ n) = n • divs x :=
  Finsupp.ext fun _ => by simp [Place.ord_pow]
theorem divs_zpow (x : F) (n : ℤ) : divs (x ^ n) = n • divs x :=
  Finsupp.ext fun _ => by simp [Place.ord_zpow]
theorem poles_apply (x : F) (P : Place F) : poles x P = max (-P.ord x) 0 := by
  simp [poles]
theorem poles_apply_of_neg (h : P.ord x < 0) : poles x P = -P.ord x := by
  rw [poles_apply, max_eq_left (neg_nonneg.mpr h.le)]
@[simp] theorem poles_apply_eq_zero : poles x P = 0 ↔ P.Reg x := by
  rw [poles_apply, max_eq_right_iff, neg_nonpos]
@[simp] theorem poles_apply_pos : 0 < poles x P ↔ P.ord x < 0 := by
  simp [poles_apply]
@[simp] theorem poles_algebraMap (a : K) : poles (algebraMap K F a) = 0 := by simp [poles]
@[simp] theorem poles_zero : poles (0 : F) = 0 := by simp [poles]
@[simp] theorem poles_one : poles (1 : F) = 0 := by simp [poles]
@[simp] theorem poles_neg (x : F) : poles (-x) = poles x := by simp [poles]
theorem poles_inv (x : F) : poles x⁻¹ = poles x + divs x := by
  simp [poles, sup_add, sup_comm]
omit [FinitenessOfSupport] [IsCurve F] in
theorem poles_le_iff (hD : 0 ≤ D) : poles x ≤ D ↔ - divs x ≤ D := by
  simp [poles, hD]
theorem poles_add_le (x y : F) : poles (x + y) ≤ poles x ⊔ poles y := by
  have h : 0 ≤ poles x ⊔ poles y := (poles_nonneg x).trans le_sup_left
  by_cases hxy : x + y = 0
  · simpa [hxy]
  rw [poles_le_iff h]
  intro P
  rw [Finsupp.neg_apply, divs_apply, Finsupp.sup_apply, poles_apply, poles_apply]
  have := P.min_ord_le hxy
  omega
theorem poles_mul_le (x y : F) : poles (x * y) ≤ poles x + poles y := by
  have h := add_nonneg (poles_nonneg x) (poles_nonneg y)
  by_cases hxy : x * y = 0
  · simpa [hxy]
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp hxy
  rw [poles_le_iff h, divs_mul hx hy, neg_add]
  exact add_le_add le_sup_left le_sup_left
@[simp] theorem poles_add_C (x : F) (a : K) :
    poles (x + algebraMap K F a) = poles x := by
  have le (y : F) (b : K) : poles (y + algebraMap K F b) ≤ poles y :=
    (poles_add_le y (algebraMap K F b)).trans (sup_le le_rfl (by rw [poles_algebraMap]; exact poles_nonneg _))
  refine le_antisymm (le x a) ?_
  simpa using le (x + algebraMap K F a) (-a)
@[simp] theorem poles_sub_C (x : F) (a : K) :
    poles (x - algebraMap K F a) = poles x := by
  rw [sub_eq_add_neg, ← map_neg, poles_add_C]
theorem poles_C_mul {a : K} (ha : a ≠ 0) (x : F) :
    poles (algebraMap K F a * x) = poles x :=
  Finsupp.ext fun P => by simp [poles_apply, P.ord_C_mul ha]
theorem poles_pow (x : F) (n : ℕ) : poles (x ^ n) = n • poles x :=
  Finsupp.ext fun P => by
    rw [poles_apply, P.ord_pow, Finsupp.smul_apply, poles_apply, nsmul_eq_mul,
      mul_max_of_nonneg _ _ (Int.natCast_nonneg n), mul_zero, mul_neg]
end OAI.NumberTheory.Vojta.Unbounded.Four
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Degree
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
open IntermediateField Module
variable {F L : Type} [Field F] [Field L] [Algebra K F] [Algebra K L]
  {x y : F}
@[simp] theorem not_nonconstant_iff :
    ¬Nonconstant x ↔ ∃ a, algebraMap K F a = x := not_not
theorem nonconstant_iff_transcendental : Nonconstant x ↔ Transcendental K x := by
  rw [Transcendental, ← mem_algebraicClosure_iff,
    (algebraicClosure K F).eq_bot_of_isAlgClosed_of_isAlgebraic]
  rfl
theorem Nonconstant.transcendental (hx : Nonconstant x) : Transcendental K x :=
  nonconstant_iff_transcendental.mp hx
theorem Nonconstant.ne (hx : Nonconstant x) (a : K) : x ≠ algebraMap K F a :=
  fun h => hx ⟨a, h.symm⟩
theorem Nonconstant.ne_zero (hx : Nonconstant x) : x ≠ 0 := by simpa using hx.ne 0
theorem Nonconstant.sub_algebraMap (hx : Nonconstant x) (a : K) :
    Nonconstant (x - algebraMap K F a) := by
  rintro ⟨b, hb⟩
  exact hx ⟨b + a, by rw [map_add, hb, sub_add_cancel]⟩
theorem Nonconstant.inv (hx : Nonconstant x) : Nonconstant x⁻¹ := by
  rintro ⟨a, ha⟩
  exact hx ⟨a⁻¹, by rw [map_inv₀, ha, inv_inv]⟩
theorem nonconstant_map_iff (φ : F →ₐ[K] L) :
    Nonconstant (φ x) ↔ Nonconstant x := by
  refine not_congr (exists_congr fun a => ?_)
  rw [← φ.commutes]
  exact φ.injective.eq_iff
theorem Nonconstant.map (hx : Nonconstant x) (φ : F →ₐ[K] L) : Nonconstant (φ x) :=
  (nonconstant_map_iff φ).mpr hx
theorem Place.nonconstant_of_ord_ne (P : Place F) (h : P.ord x ≠ 0) :
    Nonconstant x := by
  rintro ⟨a, rfl⟩
  exact h (P.ord_algebraMap a)
variable [IsCurve F]
theorem exists_nonconstant (F : Type) [Field F] [Algebra K F] [IsCurve F] :
    ∃ x : F, Nonconstant x := by
  obtain ⟨x, hx, -⟩ := IsCurve.exists_nonconstant_finite (F := F)
  exact ⟨x, hx⟩
theorem Nonconstant.finite (hx : Nonconstant x) : Module.Finite K⟮x⟯ F := by
  obtain ⟨y, hy, fin⟩ := IsCurve.exists_nonconstant_finite (F := F)
  let e := RatFunc.algEquivOfTranscendental y hy.transcendental
  let f := K⟮y⟯.val.comp e.toAlgHom
  let := f.toRingHom.toAlgebra
  have : IsScalarTower K (RatFunc K) F := .of_algebraMap_eq fun a => (f.commutes a).symm
  have : FunctionField K F := RingHom.Finite.comp
    (RingHom.finite_algebraMap.mpr fin)
    (RingHom.Finite.of_surjective e.toAlgHom.toRingHom e.surjective)
  exact FunctionField.finiteDimensional_of_adjoin_transcendental hx.transcendental
variable [DivisorTheory]
theorem Nonconstant.fdeg_pos (hx : Nonconstant x) : 0 < fdeg x := by
  have := hx.finite
  rw [hx.fdeg_eq]
  exact finrank_pos
@[simp] theorem fdeg_algebraMap (a : K) : fdeg (algebraMap K F a) = 0 := by simp [fdeg]
@[simp] theorem fdeg_zero : fdeg (0 : F) = 0 := by simp [fdeg]
@[simp] theorem fdeg_one : fdeg (1 : F) = 0 := by simp [fdeg]
@[simp] theorem fdeg_neg (x : F) : fdeg (-x) = fdeg x := by simp [fdeg]
theorem fdeg_pos_iff : 0 < fdeg x ↔ Nonconstant x :=
  ⟨fun h => by rintro ⟨a, rfl⟩; simp at h, Nonconstant.fdeg_pos⟩
@[simp] theorem fdeg_inv (x : F) : fdeg x⁻¹ = fdeg x := by
  by_cases hx : Nonconstant x
  · have le (z : F) : K⟮z⁻¹⟯ ≤ K⟮z⟯ :=
      adjoin_simple_le_iff.mpr (K⟮z⟯.inv_mem (mem_adjoin_simple_self K z))
    have he : K⟮x⁻¹⟯ = K⟮x⟯ := le_antisymm (le x) (by simpa using le x⁻¹)
    rw [hx.inv.fdeg_eq, hx.fdeg_eq, he]
  · obtain ⟨a, rfl⟩ := not_nonconstant_iff.mp hx
    rw [← map_inv₀, fdeg_algebraMap, fdeg_algebraMap]
@[simp] theorem deg_divs (x : F) : deg (divs x) = 0 := by
  have h := deg_poles x⁻¹
  rw [poles_inv, map_add, deg_poles, fdeg_inv] at h
  exact add_eq_left.mp h
theorem Nonconstant.exists_pole (hx : Nonconstant x) : ∃ P : Place F, P.ord x < 0 := by
  have : 0 < deg (poles x) := by rw [deg_poles]; exact_mod_cast hx.fdeg_pos
  simpa only [poles_apply_pos] using exists_coeff_pos this
theorem Nonconstant.exists_zero (hx : Nonconstant x) : ∃ P : Place F, 0 < P.ord x := by
  simpa using hx.inv.exists_pole
theorem constant_of_reg (h : ∀ P : Place F, P.Reg x) :
    ∃ a, algebraMap K F a = x := by
  by_contra hn
  obtain ⟨P, hp⟩ := Nonconstant.exists_pole hn
  exact hp.not_ge (h P)
theorem nonempty_place (F : Type) [Field F] [Algebra K F] [IsCurve F] :
    Nonempty (Place F) := by
  obtain ⟨x, hx⟩ := exists_nonconstant F
  obtain ⟨P, -⟩ := hx.exists_pole
  exact ⟨P⟩
theorem fdeg_eq_one_iff (hx : Nonconstant x) :
    fdeg x = 1 ↔ K⟮x⟯ = ⊤ := by rw [hx.fdeg_eq, finrank_eq_one_iff_eq_top]
variable [IsCurve L]
theorem fdeg_algebraMap_curve [Algebra F L] [IsScalarTower K F L] (x : F) :
    fdeg (algebraMap F L x) = fdeg x * finrank F L := by
  let φ : F →ₐ[K] L := IsScalarTower.toAlgHom K F L
  change fdeg (φ x) = _
  by_cases hx : Nonconstant x
  · rw [(hx.map φ).fdeg_eq, hx.fdeg_eq, finrank_mul_finrank]
    have h : K⟮φ x⟯ = K⟮x⟯.map φ := by rw [adjoin_map, Set.image_singleton]
    rw [h]
    exact (Algebra.finrank_eq_of_equiv_equiv (K⟮x⟯.equivMap φ).toRingEquiv
      (RingEquiv.refl L) rfl).symm
  · obtain ⟨a, rfl⟩ := not_nonconstant_iff.mp hx
    simp
theorem surjective_of_fdeg_le (φ : F →ₐ[K] L) (hx : Nonconstant x)
    (h : fdeg (φ x) ≤ fdeg x) : Function.Surjective φ := by
  let : Algebra F L := φ.toRingHom.toAlgebra
  have : IsScalarTower K F L := .of_algebraMap_eq fun _ => (φ.commutes _).symm
  have hp := (hx.map φ).fdeg_pos
  have he : fdeg (φ x) = fdeg x * finrank F L := fdeg_algebraMap_curve x
  have hr : finrank F L = 1 := by
    rw [he] at h hp
    exact le_antisymm ((Nat.mul_le_mul_left_iff hx.fdeg_pos).mp (by simpa))
      (Nat.pos_of_mul_pos_left hp)
  exact (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hr).2
end OAI.NumberTheory.Vojta.Unbounded.Four
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.AffineChart
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
namespace FunctionField
open Polynomial Module
open scoped IntermediateField
variable {F : Type} [Field F] [Algebra K F]
structure Chart (x : F) (A : Subalgebra K F) : Prop where
  mem : x ∈ A
  not_field : ¬ IsField A
  integral {S : Subalgebra K F} : x ∈ S → ∀ {y}, y ∈ A → IsIntegral S y
variable {x : F} {A : Subalgebra K F}
theorem Chart.le_O (ha : Chart x A) {P : Place F} (hx : P.Reg x) : A ≤ P.O :=
  fun _ h => P.reg_of_isIntegral le_rfl (ha.integral hx h)
theorem Chart.le_val (ha : Chart x A) {V : ValuationSubring F}
    (h : ∀ a : K, algebraMap K F a ∈ V) (hx : x ∈ V) : A.toSubring ≤ V.toSubring := by
  let S : Subalgebra K F := { V.toSubring with algebraMap_mem' := h }
  intro y hy
  have hy' : IsIntegral V y := ha.integral (S := S) hx hy
  obtain ⟨z, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hy'
  exact z.property
private theorem int_transfer {S : Subalgebra K F} (hx : x ∈ S) {y}
    (hy : (aeval (R := K) x).toRingHom.IsIntegralElem y) :
    IsIntegral S y := by
  let f := (aeval (R := K) x).codRestrict S fun _ =>
    (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx)) (aeval_mem_adjoin_singleton K x)
  exact RingHom.IsIntegralElem.of_comp (f := f.toRingHom) hy
private theorem rat_alg [IsCurve F] (hx : Nonconstant x)
    [Algebra K[X] F]
    (h : ∀ p : K[X], algebraMap K[X] F p = aeval x p) :
    ∃ _ : Algebra (RatFunc K) F,
      IsScalarTower K[X] (RatFunc K) F ∧ FunctionField K F ∧
      finrank (RatFunc K) F = finrank K⟮x⟯ F := by
  let e := RatFunc.algEquivOfTranscendental x hx.transcendental
  let f := K⟮x⟯.val.comp e.toAlgHom
  let := f.toRingHom.toAlgebra
  have he : finrank (RatFunc K) F = finrank K⟮x⟯ F :=
    Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv (RingEquiv.refl F) rfl
  have hfin : FunctionField K F := RingHom.Finite.comp
    (RingHom.finite_algebraMap.mpr hx.finite)
    (RingHom.Finite.of_surjective e.toAlgHom.toRingHom e.surjective)
  refine ⟨_, .of_algebraMap_eq ?_, hfin, he⟩
  intro p
  rw [h]
  change _ = K⟮x⟯.val (e (algebraMap _ _ p))
  unfold e
  rw [RatFunc.algEquivOfTranscendental_algebraMap, ← aeval_algHom_apply]
  rfl
theorem chart_full [IsCurve F] (hx : Nonconstant x) :
    ∃ (_ : Algebra K[X] F) (_ : Algebra (RatFunc K) F),
      IsScalarTower K[X] (RatFunc K) F ∧
      finrank (RatFunc K) F = finrank K⟮x⟯ F ∧
      ∃ (A : Subalgebra K F) (_ : Algebra K[X] A),
        IsDedekindDomain A ∧ IsFractionRing A F ∧ Algebra.FiniteType K A ∧ Chart x A ∧
        IsScalarTower K[X] A F ∧ IsScalarTower K K[X] A ∧ Module.Finite K[X] A ∧
        (algebraMap K[X] A X : F) = x := by
  let := (aeval (R := K) x).toRingHom.toAlgebra
  have : IsScalarTower K K[X] F :=
    .of_algebraMap_eq fun _ => ((aeval x).commutes _).symm
  obtain ⟨_, tw, hfin, he⟩ := rat_alg hx (fun _ => rfl)
  refine ⟨_, _, tw, he, ?_⟩
  let B := FunctionField.ringOfIntegers K F
  let A := B.restrictScalars K
  let alg := (inferInstance : Algebra K[X] B)
  let : Algebra K[X] A := alg
  have hb : Module.Finite K[X] B := IsIntegralClosure.finite K[X] (RatFunc K) F B
  have ht : Algebra.FiniteType K B := .trans (S := K[X]) inferInstance inferInstance
  have ex : (algebraMap K[X] A X : F) = x := aeval_X x
  have ha : Chart x A := by
    refine ⟨?_, FunctionField.ringOfIntegers.not_isField K F, fun hs _ hy => int_transfer hs hy⟩
    exact ex ▸ (algebraMap K[X] A X).property
  exact ⟨A, _, (inferInstance : IsDedekindDomain B), (inferInstance : IsFractionRing B F),
    ht, ha, (inferInstance : IsScalarTower K[X] B F), (inferInstance : IsScalarTower K K[X] B),
    hb, ex⟩
theorem chart [IsCurve F] (hx : Nonconstant x) :
    ∃ A : Subalgebra K F,
      IsDedekindDomain A ∧ IsFractionRing A F ∧ Algebra.FiniteType K A ∧ Chart x A := by
  obtain ⟨_, _, _, _, A, _, hd, hf, ht, ha, _⟩ := chart_full hx
  exact ⟨A, hd, hf, ht, ha⟩
end FunctionField
end OAI.NumberTheory.Vojta.Unbounded.Four
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.PrimeIdeals
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
namespace FunctionField
open IsDedekindDomain WithZero
variable {F : Type} [Field F] [Algebra K F]
section
variable {A : Subalgebra K F} [IsDedekindDomain A] [IsFractionRing A F]
def atPrime (m : HeightOneSpectrum A) : Place F where
  ord x := -log (m.valuation F x)
  ord_zero := by simp
  ord_mul hx hy := by
    rw [map_mul, log_mul ((map_ne_zero _).mpr hx) ((map_ne_zero _).mpr hy), neg_add]
  min_ord_le {x y} h := by
    have le {a b : ℤᵐ⁰} (hne : a ≠ 0) (hab : a ≤ b) : - log b ≤ - log a :=
      neg_le_neg ((log_le_log hne (ne_zero_of_lt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hne) hab))).mpr hab)
    have hne := (map_ne_zero (m.valuation F)).mpr h
    rcases le_max_iff.mp ((m.valuation F).map_add x y) with h' | h'
    · exact min_le_of_left_le (le hne h')
    · exact min_le_of_right_le (le hne h')
  ord_algebraMap a := by
    by_cases ha : a = 0
    · simp [ha]
    have h : algebraMap K A a ∉ m.asIdeal :=
      m.asIdeal.notMem_of_isUnit ((isUnit_iff_ne_zero.mpr ha).map _)
    rw [IsScalarTower.algebraMap_apply K A F,
      m.valuation_eq_one_iff_notMem.mpr h, log_one, neg_zero]
  exists_ord_one := by
    obtain ⟨π, hπ⟩ := m.valuation_exists_uniformizer F
    exact ⟨π, by rw [hπ, log_exp, neg_neg]⟩
variable (m : HeightOneSpectrum A)
theorem ord_at (x : F) :
    (atPrime m).ord x = -log (m.valuation F x) := by rfl
theorem reg_at {x : F} : (atPrime m).Reg x ↔ m.valuation F x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [Place.Reg, ord_at, neg_nonneg, ← log_one,
    log_le_log ((map_ne_zero _).mpr hx) one_ne_zero]
theorem van_at {x : F} : (atPrime m).Van x ↔ m.valuation F x < 1 := by
  by_cases hx : x = 0
  · simp [hx]
  rw [(atPrime m).van_iff hx, ord_at, Left.neg_pos_iff, ← log_one,
    log_lt_log ((map_ne_zero _).mpr hx) one_ne_zero]
theorem reg_in (x : A) : (atPrime m).Reg (x : F) :=
  (reg_at m).mpr (m.valuation_le_one _)
theorem van_in (x : A) : (atPrime m).Van (x : F) ↔ x ∈ m.asIdeal :=
  (van_at m).trans (m.valuation_lt_one_iff_mem x)
theorem atPrime_inj {m n : HeightOneSpectrum A} (h : atPrime m = atPrime n) : m = n := by
  refine HeightOneSpectrum.ext (Ideal.ext fun x => ?_)
  rw [← van_in, ← van_in, h]
theorem surj_val (nf : ¬ IsField A) (V : ValuationSubring F) (hne : V ≠ ⊤)
    (h : A.toSubring ≤ V.toSubring) :
    ∃ m : HeightOneSpectrum A, ∀ x, (atPrime m).Reg x ↔ x ∈ V := by
  let i : A →+* V := Subring.inclusion h
  let p := (IsLocalRing.maximalIdeal V).comap i
  obtain ⟨q, hq, hle⟩ := p.exists_le_maximal (Ideal.IsPrime.ne_top inferInstance)
  let n : HeightOneSpectrum A :=
    ⟨q, hq.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hq nf⟩
  suffices he : n.valuationSubringAtPrime F = V by
    rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring] at he
    exact ⟨n, fun x => by rw [reg_at, ← he]; rfl⟩
  refine ValuationSubring.eq_of_le_of_ne_top _ ?_ hne
  rw [HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  intro x hx
  obtain ⟨z, d, hd⟩ := n.exists_primeCompl_mul_eq_of_integer x hx
  have hu : IsUnit (i d.val) := by
    by_contra hu
    exact d.property (hle (show d.val ∈ p from hu))
  have h1 : V.valuation (algebraMap A F d.val) = 1 := (V.valuation_eq_one_iff _).mp hu
  rw [← V.valuation_le_one_iff, ← mul_one (V.valuation x), ← h1, ← map_mul, hd, h1]
  exact (V.valuation_le_one_iff _).mpr (h z.property)
theorem Chart.surj {x : F} (ha : Chart x A) {P : Place F} (hx : P.Reg x) :
    ∃ m : HeightOneSpectrum A, atPrime m = P := by
  obtain ⟨m, hm⟩ := surj_val ha.not_field P.valSub P.valSub_ne_top (ha.le_O hx)
  exact ⟨m, Place.ext_of_reg_imp fun z => (hm z).mp⟩
theorem Chart.mem_of_reg {x : F} (ha : Chart x A) {y : F}
    (hy : ∀ P : Place F, P.Reg x → P.Reg y) : y ∈ A := by
  obtain ⟨z, rfl⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F y
    (fun n : HeightOneSpectrum A => (reg_at n).mp (hy _ (reg_in n ⟨x, ha.mem⟩)))
  exact z.property
end
open scoped RingTheory
theorem constants_surj {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (m : Ideal A) [m.IsMaximal] :
    Function.Surjective (algebraMap K (A ⧸ m)) := by
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (A ⧸ m)
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral.2
private theorem sub_mem {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (m : Ideal A) [m.IsMaximal] (x : A) : ∃ a : K, x - algebraMap K A a ∈ m := by
  obtain ⟨a, ha⟩ := constants_surj m (Ideal.Quotient.mk m x)
  exact ⟨a, by rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero]; exact ha.symm⟩
theorem placeTheory : PlaceTheory where
  residue {F} _ _ _ P x hx := by
    by_cases hn : Nonconstant x
    · obtain ⟨A, _, _, _, ha⟩ := chart hn
      obtain ⟨m, rfl⟩ := ha.surj hx
      obtain ⟨a, h⟩ := sub_mem m.asIdeal ⟨x, ha.mem⟩
      exact ⟨a, (van_in m _).mpr h⟩
    · obtain ⟨a, rfl⟩ := not_nonconstant_iff.mp hn
      exact ⟨a, by simp⟩
  place_of_not_top {F} _ _ _ V hne h := by
    obtain ⟨x, hn, hx⟩ : ∃ x : F, Nonconstant x ∧ x ∈ V := by
      obtain ⟨y, hy⟩ := exists_nonconstant F
      rcases V.mem_or_inv_mem y with h | h
      · exact ⟨_, hy, h⟩
      · exact ⟨_, hy.inv, h⟩
    obtain ⟨A, _, _, _, ha⟩ := chart hn
    obtain ⟨m, hm⟩ := surj_val ha.not_field V hne (ha.le_val h hx)
    exact ⟨_, hm⟩
section
variable [IsCurve F]
  {A : Subalgebra K F} [IsDedekindDomain A] [IsFractionRing A F]
  {x : F}
local instance localPlaceTheory : PlaceTheory := placeTheory
theorem res_zero (m : HeightOneSpectrum A) (y : A) :
    (atPrime m).res y = 0 ↔ y ∈ m.asIdeal := by
  rw [(atPrime m).res_eq_zero_iff (reg_in m y), van_in]
theorem Chart.inj (ha : Chart x A) {P Q : Place F} (hp : P.Reg x) (hq : Q.Reg x)
    (h : ∀ y : A, P.res y = Q.res y) : P = Q := by
  obtain ⟨m, rfl⟩ := ha.surj hp
  obtain ⟨n, rfl⟩ := ha.surj hq
  refine congrArg _ (HeightOneSpectrum.ext (Ideal.ext fun y => ?_))
  rw [← res_zero, ← res_zero, h]
omit [IsCurve F] in
theorem Chart.of_hom (ha : Chart x A) (f : A →ₐ[K] K) :
    ∃ P : Place F, P.Reg x ∧ ∀ y : A, P.res y = f y := by
  have hm : (RingHom.ker f).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective f (fun a => ⟨algebraMap K A a, by simp⟩)
  let m : HeightOneSpectrum A :=
    ⟨_, hm.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hm ha.not_field⟩
  refine ⟨atPrime m, reg_in m ⟨x, ha.mem⟩, fun y => ?_⟩
  apply (atPrime m).res_eq_of_van_sub
  apply (van_in m (y - algebraMap K A (f y))).mpr
  change f _ = 0
  simp
theorem separate (P Q : Place F) (hne : P ≠ Q) {t : F} (ht : Nonconstant t)
    (hp : P.Reg t) (hq : Q.Reg t) :
    ∃ x : F, IsIntegral (Algebra.adjoin K {t}) x ∧ P.res x ≠ Q.res x := by
  by_contra! h
  obtain ⟨B, _, _, _, hb⟩ := chart ht
  have hmem : t ∈ Algebra.adjoin K {t} := Algebra.subset_adjoin (Set.mem_singleton _)
  exact hne (hb.inj hp hq (fun y => h y (hb.integral hmem y.property)))
theorem local_num (P : Place F) {S : Subalgebra K F} {t : F}
    (ht : t ∈ S) (hn : Nonconstant t) (hp : S ≤ P.O) (hx : P.Reg x) :
    ∃ y : F, IsIntegral S y ∧ P.res y ≠ 0 ∧ IsIntegral S (x * y) := by
  obtain ⟨B, _, _, _, hb⟩ := chart hn
  obtain ⟨m, rfl⟩ := hb.surj (hp ht)
  obtain ⟨z, d, e⟩ := m.exists_primeCompl_mul_eq_of_integer x ((reg_at m).mp hx)
  refine ⟨algebraMap B F d.val, hb.integral ht d.val.property,
    fun h => d.property ((res_zero m d.val).mp h), ?_⟩
  rw [e]
  exact hb.integral ht z.property
end
end FunctionField
end OAI.NumberTheory.Vojta.Unbounded.Four
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Zeros
noncomputable section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
namespace FunctionField
open Polynomial IsDedekindDomain Module
open scoped RingTheory IntermediateField
private theorem inertia_one {R S : Type} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    [Algebra.FiniteType K S] (p : Ideal R) (m : Ideal S)
    [p.IsMaximal] [m.IsMaximal] [m.LiesOver p] :
    m.inertiaDeg R = 1 := by
  let := Ideal.Quotient.field p
  rw [Ideal.inertiaDeg_eq_of_isMaximal p m, Algebra.finrank_eq_one_iff_bijective_algebraMap]
  refine ⟨(algebraMap (R ⧸ p) (S ⧸ m)).injective, fun y => ?_⟩
  obtain ⟨a, rfl⟩ := constants_surj m y
  exact ⟨algebraMap K _ a, (IsScalarTower.algebraMap_apply K (R ⧸ p) (S ⧸ m) a).symm⟩
variable {F : Type} [Field F] [Algebra K F]
private theorem ord_eq_e {A : Subalgebra K F} [IsDedekindDomain A] [IsFractionRing A F]
    {R : Type} [CommRing R] [Algebra R A] (m : HeightOneSpectrum A)
    (r : R) (hr : algebraMap R A r ≠ 0) :
    (atPrime m).ord (algebraMap A F (algebraMap R A r)) =
    (Ideal.span {r}).ramificationIdx' m.asIdeal := by
  have h : (Ideal.span {r}).map (algebraMap R A) ≠ ⊥ := by
    rw [Ideal.map_span, Set.image_singleton, Ne, Ideal.span_singleton_eq_bot]
    exact hr
  rw [ord_at, m.valuation_of_algebraMap, m.intValuation_eq_exp_neg_multiplicity hr,
    WithZero.log_exp, neg_neg,
    Ideal.IsDedekindDomain.ramificationIdx'_eq_multiplicity h m.isPrime,
    Ideal.map_span, Set.image_singleton]
private theorem zeros [IsCurve F] {x : F} (hx : Nonconstant x) :
    ∃ s : Finset (Place F), (∀ P, P ∈ s ↔ 0 < P.ord x) ∧
      ∑ P ∈ s, P.ord x = finrank K⟮x⟯ F := by
  obtain ⟨_, _, _, hr, A, _, _, _, _, ha, _, _, _, hxA⟩ := chart_full hx
  have := FaithfulSMul.of_field_isFractionRing K[X] A (RatFunc K) F
  let p : Ideal K[X] := Ideal.span {X}
  have hp : p ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp X_ne_zero
  have : p.IsMaximal :=
    ((Ideal.span_singleton_prime X_ne_zero).mpr prime_X).isMaximal hp
  have lies (m : HeightOneSpectrum A) : m.asIdeal.LiesOver p ↔ 0 < (atPrime m).ord x := by
    rw [← (atPrime m).van_iff hx.ne_zero, ← hxA, van_in]
    exact Ideal.liesOver_span_iff m.isPrime.ne_top prime_X
  let t := p.primesOver A
  let : Fintype t := (Algebra.QuasiFinite.finite_primesOver (S := A) p).fintype
  have iff_mem (q : Ideal A) : q ∈ t ↔ q.IsPrime ∧ q.LiesOver p := Iff.rfl
  let prime (q : t) : HeightOneSpectrum A :=
    have := ((iff_mem _).mp q.property).2
    ⟨q.val, ((iff_mem _).mp q.property).1, Ideal.ne_bot_of_liesOver_of_ne_bot hp _⟩
  let f : t ↪ Place F :=
    ⟨fun q => atPrime (prime q), fun _ _ e =>
      Subtype.ext (congrArg HeightOneSpectrum.asIdeal (atPrime_inj e))⟩
  refine ⟨Finset.univ.map f, fun P => ?_, ?_⟩
  · rw [Finset.mem_map]
    constructor
    · rintro ⟨q, -, rfl⟩
      exact (lies (prime q)).mp (((iff_mem _).mp q.property).2)
    · intro hP
      obtain ⟨m, rfl⟩ := ha.surj hP.le
      exact ⟨⟨_, (iff_mem _).mpr ⟨m.isPrime, (lies m).mpr hP⟩⟩, Finset.mem_univ _, rfl⟩
  · rw [Finset.sum_map, ← hr, IsFractionRing.finrank_eq K[X] (RatFunc K) A F,
      ← Ideal.sum_ramification_inertia_eq_finrank p A, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    let m := prime q
    change (atPrime m).ord x = (↑(m.asIdeal.ramificationIdx K[X] * m.asIdeal.inertiaDeg K[X]) : ℤ)
    have : m.asIdeal.LiesOver p := ((iff_mem _).mp q.property).2
    have := HeightOneSpectrum.isMaximal m
    rw [inertia_one p m.asIdeal, mul_one, ← Ideal.ramificationIdx'_eq_ramificationIdx p m.asIdeal hp,
      ← hxA]
    exact ord_eq_e m X (fun e => hx.ne_zero (by rw [← hxA, e]; rfl))
private theorem support : FinitenessOfSupport where
  toPlaceTheory := placeTheory
  finite {F} _ _ _ x := by
    by_cases hx : Nonconstant x
    · obtain ⟨s, hs, -⟩ := zeros hx
      obtain ⟨t, ht, -⟩ := zeros hx.inv
      refine (s.finite_toSet.union t.finite_toSet).subset (fun P (h : P.ord x ≠ 0) => ?_)
      change P ∈ s ∨ P ∈ t
      rw [hs, ht, P.ord_inv]
      omega
    obtain ⟨a, rfl⟩ := not_nonconstant_iff.mp hx
    simp
local instance localSupport : FinitenessOfSupport := support
open IntermediateField
theorem divisorTheory : DivisorTheory where
  toFinitenessOfSupport := support
  fdeg_eq {F} _ _ _ x hx := by
    have le (z : F) : K⟮z⁻¹⟯ ≤ K⟮z⟯ :=
      adjoin_simple_le_iff.mpr (K⟮z⟯.inv_mem (mem_adjoin_simple_self K z))
    have he : K⟮x⁻¹⟯ = K⟮x⟯ := le_antisymm (le x) (by simpa using le x⁻¹)
    obtain ⟨s, hs, h⟩ := zeros hx.inv
    have heq : (poles x).support = s := by
      ext P
      rw [hs, Finsupp.mem_support_iff, Ne, poles_apply_eq_zero, Place.Reg, P.ord_inv]
      omega
    rw [← Int.ofNat_inj, ← deg_poles, deg_apply, heq, ← he, ← h]
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [hs, P.ord_inv, neg_pos] at hP
    rw [poles_apply_of_neg hP, P.ord_inv]
  separate := separate
end FunctionField
end OAI.NumberTheory.Vojta.Unbounded.Four
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.RiemannSpace
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
open Module Filter
variable {F : Type} [Field F] [Algebra K F]
variable {D E : Divisor F} {x y : F} {P : Place F}
theorem mem_space_iff : x ∈ space D ↔ x = 0 ∨ ∀ P, -D P ≤ P.ord x := .rfl
theorem mem_space (hx : x ≠ 0) : x ∈ space D ↔ ∀ P, -D P ≤ P.ord x :=
  or_iff_right hx
theorem space_mono (h : D ≤ E) : space D ≤ space E := by
  intro x hx
  rw [mem_space_iff] at *
  exact hx.imp_right fun hx P => (neg_le_neg (h P)).trans (hx P)
@[simp] theorem one_mem_space : (1 : F) ∈ space D ↔ 0 ≤ D := by
  rw [mem_space one_ne_zero]
  simp only [Place.ord_one, neg_nonpos]
  rfl
theorem algebraMap_mem_space (h : 0 ≤ D) (a : K) : algebraMap K F a ∈ space D :=
  mem_space_iff.mpr (.inr fun P => by rw [Place.ord_algebraMap, neg_nonpos]; exact h P)
theorem mem_space_sub_single (hx : x ≠ 0) (hxD : x ∈ space D) :
    x ∈ space (D - Finsupp.single P 1) ↔ -D P < P.ord x := by
  rw [mem_space hx]
  refine ⟨fun h => ?_, fun h Q => ?_⟩
  · specialize h P
    rw [Finsupp.sub_apply, Finsupp.single_eq_same] at h
    omega
  · rw [Finsupp.sub_apply]
    by_cases e : Q = P
    · subst Q
      rw [Finsupp.single_eq_same]
      omega
    rw [Finsupp.single_eq_of_ne e, sub_zero]
    exact (mem_space hx).mp hxD Q
section
variable [DivisorTheory] [IsCurve F]
theorem mem_space_divs (hx : x ≠ 0) : x ∈ space D ↔ 0 ≤ divs x + D := by
  rw [mem_space hx, ← neg_le_iff_add_nonneg, Finsupp.le_def]
  simp only [Finsupp.neg_apply, divs_apply]
theorem mem_space_poles (h : 0 ≤ D) : x ∈ space D ↔ poles x ≤ D := by
  by_cases hx : x = 0
  · simp [hx, h]
  rw [mem_space_divs hx, poles_le_iff h, neg_le_iff_add_nonneg']
theorem mul_mem_space (hx : x ∈ space D) (hy : y ∈ space E) :
    x * y ∈ space (D + E) := by
  by_cases h : x * y = 0
  · simp [h]
  obtain ⟨hx',hy'⟩ := mul_ne_zero_iff.mp h
  rw [mem_space_divs h, divs_mul hx' hy', add_add_add_comm]
  exact add_nonneg ((mem_space_divs hx').mp hx) ((mem_space_divs hy').mp hy)
theorem space_bot_of_neg (h : deg D < 0) : space D = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  rw [Submodule.mem_bot]
  by_contra hn
  have := deg_nonneg ((mem_space_divs hn).mp hx)
  rw [map_add, deg_divs, zero_add] at this
  exact h.not_ge this
private theorem step (D : Divisor F) (P : Place F) :
    ∃ y : F, y ≠ 0 ∧ space D ≤ space (D - Finsupp.single P 1) ⊔ Submodule.span K {y} := by
  by_cases hh : ∀ y ∈ space D, y ≠ 0 → -D P < P.ord y
  · refine ⟨1, one_ne_zero, le_trans ?_ le_sup_left⟩
    intro x hxD
    by_cases hx : x = 0
    · simp [hx]
    exact (mem_space_sub_single hx hxD).mpr (hh x hxD hx)
  push Not at hh
  obtain ⟨y, hyD, hy, hyP⟩ := hh
  have ey : P.ord y = -D P := le_antisymm hyP ((mem_space hy).mp hyD P)
  refine ⟨y, hy, fun x hxD => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have hr : P.Reg (x / y) := by
    rw [P.reg_div_iff hx hy, ey]
    exact (mem_space hx).mp hxD P
  let a := P.res (x / y)
  let z := x - a • y
  refine Submodule.mem_sup.mpr
    ⟨z, ?_, a • y, Submodule.mem_span_singleton.mpr ⟨a,rfl⟩, sub_add_cancel ..⟩
  by_cases hz : z = 0
  · simp [hz]
  have hzD : z ∈ space D := (space D).sub_mem hxD ((space D).smul_mem a hyD)
  rw [mem_space_sub_single hz hzD]
  have hzdiv : P.Van (z / y) := by
    unfold z
    rw [sub_div, Algebra.smul_def, mul_div_cancel_right₀ _ hy]
    exact P.van_sub_res hr
  rwa [P.van_iff (div_ne_zero hz hy), P.ord_div hz hy, ey, sub_pos] at hzdiv
instance space_finite (D : Divisor F) : Module.Finite K (space D) := by
  induction D using (measure (fun D : Divisor F => (deg D + 1).toNat)).wf.induction with
  | h D ih =>
    by_cases h : deg D < 0
    · rw [space_bot_of_neg h]
      infer_instance
    obtain ⟨P⟩ := nonempty_place F
    have := ih (D - Finsupp.single P 1) (by
      change (deg _ + 1).toNat < (deg _ + 1).toNat
      rw [map_sub, deg_single]; omega)
    obtain ⟨y, -, le⟩ := step D P
    exact Submodule.finiteDimensional_of_le le
theorem ell_sub_single (D : Divisor F) (P : Place F) :
    ell D ≤ ell (D - Finsupp.single P 1) + 1 := by
  obtain ⟨y, hy, le⟩ := step D P
  refine (Submodule.finrank_mono le).trans ?_
  exact (Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by
    rw [finrank_span_singleton hy]; exact le_rfl)
theorem ell_mono (h : D ≤ E) : ell D ≤ ell E :=
  Submodule.finrank_mono (space_mono h)
theorem ell_zero_iff : ell D = 0 ↔ space D = ⊥ :=
  Submodule.finrank_eq_zero
theorem ell_of_neg (h : deg D < 0) : ell D = 0 :=
  ell_zero_iff.mpr (space_bot_of_neg h)
theorem ell_pos_iff :
    0 < ell D ↔ ∃ x ∈ space D, x ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, Ne, ell_zero_iff,
    Submodule.eq_bot_iff]
  simp
theorem ell_pos_iff_effective :
    0 < ell D ↔ ∃ x, x ≠ 0 ∧ 0 ≤ divs x + D := by
  rw [ell_pos_iff]
  refine exists_congr fun x => ?_
  rw [and_comm]
  exact and_congr_right fun hx => mem_space_divs hx
theorem ell_jump_iff :
    ell (D - Finsupp.single P 1) < ell D ↔
      ∃ x ∈ space D, x ≠ 0 ∧ P.ord x = -D P := by
  have le := space_mono (D := D - Finsupp.single P 1)
    (E := D) (sub_le_self D (Finsupp.single_nonneg.mpr zero_le_one))
  constructor
  · intro lt
    have ne : space (D - Finsupp.single P 1) ≠ space D := fun eq =>
      lt.ne (congrArg (fun s : Submodule K F => finrank K s) eq)
    obtain ⟨x, hxD, hx⟩ := SetLike.exists_of_lt (lt_of_le_of_ne le ne)
    have hne : x ≠ 0 := by rintro rfl; exact hx (zero_mem _)
    rw [mem_space_sub_single hne hxD, not_lt] at hx
    exact ⟨x, hxD, hne, hx.antisymm ((mem_space hne).mp hxD P)⟩
  · rintro ⟨x, hxD, hne, hord⟩
    exact Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge le fun ge =>
        ((mem_space_sub_single hne hxD).mp (ge hxD)).ne hord.symm)
theorem deficiency_mono (h : D ≤ E) : deg D - ell D ≤ deg E - ell E := by
  obtain ⟨G,hG,rfl⟩ : ∃ G, 0 ≤ G ∧ E = D + G :=
    ⟨E-D, sub_nonneg.mpr h, (add_sub_cancel D E).symm⟩
  clear h
  refine divisor_nonneg_induction
    (M := fun C => deg D - ell D ≤ deg (D + C) - ell (D+C)) (by simp) ?_ G hG
  intro C _ ih P
  refine ih.trans ?_
  rw [← add_assoc, map_add deg (D+C), deg_single]
  have := ell_sub_single (D+C+Finsupp.single P 1) P
  rw [add_sub_cancel_right] at this
  omega
theorem ell_le_deg (h : 0 ≤ deg D) : (ell D : ℤ) ≤ deg D + 1 := by
  obtain ⟨P⟩ := nonempty_place F
  let E := D - Finsupp.single P (deg D + 1)
  have he : deg E = -1 := by
    unfold E; rw [map_sub, deg_single]; omega
  have le : E ≤ D := sub_le_self D (Finsupp.single_nonneg.mpr (by omega))
  have := deficiency_mono le
  rw [ell_of_neg (by omega), he] at this
  omega
@[simp] theorem ell_zero : ell (0 : Divisor F) = 1 := by
  have pos : 0 < ell (0 : Divisor F) := ell_pos_iff.mpr ⟨1, by simp, one_ne_zero⟩
  have := ell_le_deg (D := (0 : Divisor F)) (by simp)
  rw [map_zero] at this
  omega
theorem exists_nonconstant_mem (h : 1 < ell D) : ∃ x ∈ space D, Nonconstant x := by
  by_contra! hn
  have le : space D ≤ space 0 := by
    intro x hx
    obtain ⟨a,rfl⟩ := not_nonconstant_iff.mp (hn x hx)
    exact algebraMap_mem_space le_rfl a
  have : ell D ≤ ell (0 : Divisor F) := Submodule.finrank_mono le
  rw [ell_zero] at this
  omega
theorem mem_space_divs_add (hx : x ≠ 0) :
    y ∈ space (divs x + D) ↔ y * x ∈ space D := by
  by_cases hy : y = 0
  · simp [hy]
  rw [mem_space_divs hy, mem_space_divs (mul_ne_zero hy hx), divs_mul hy hx, add_assoc]
theorem ell_divs_add (x : F) (D : Divisor F) : ell (divs x + D) = ell D := by
  by_cases hx : x = 0
  · simp [hx]
  have le (z : F) (hz : z ≠ 0) (E : Divisor F) : ell (divs z + E) ≤ ell E := by
    let f : space (divs z + E) →ₗ[K] space E :=
      (LinearMap.mulRight K z).restrict fun _ hy => (mem_space_divs_add hz).mp hy
    exact LinearMap.finrank_le_finrank_of_injective (f := f)
      fun _ _ h => Subtype.ext (mul_right_cancel₀ hz (congrArg Subtype.val h))
  exact le_antisymm (le x hx D) (by simpa using le x⁻¹ (inv_ne_zero hx) (divs x + D))
theorem poles_single_of_ord
    {n : ℤ} (hn : 0 ≤ n)
    (hm : x ∈ space (Finsupp.single P n)) (hord : P.ord x = -n) :
    poles x = Finsupp.single P n := by
  refine le_antisymm ((mem_space_poles (Finsupp.single_nonneg.mpr hn)).mp hm)
    ((single_le_divisor (poles_nonneg x)).mpr ?_)
  rw [poles_apply, hord, neg_neg]
  exact le_max_left ..
theorem Place.exists_poles_single_of_jump (P : Place F) {n : ℤ} (hn : 0 ≤ n)
    (hj : ell (Finsupp.single P (n-1)) < ell (Finsupp.single P n)) :
    ∃ x, poles x = Finsupp.single P n := by
  rw [Finsupp.single_sub, ell_jump_iff] at hj
  obtain ⟨x, hm, -, ho⟩ := hj
  exact ⟨x, poles_single_of_ord hn hm (by simpa using ho)⟩
end
variable [IsCurve F] [RiemannRochBounds]
theorem exists_effective (h : (genus F : ℤ) ≤ deg D) : ∃ x, x ≠ 0 ∧ 0 ≤ divs x + D :=
  ell_pos_iff_effective.mp (by have := rr_lower D; omega)
theorem ell_genus_zero (hg : genus F = 0) (hD : 0 ≤ deg D) :
    (ell D : ℤ) = deg D + 1 := by
  have := ell_le_deg hD
  have := rr_lower D
  omega
theorem section_high (F : Type) [Field F] [Algebra K F] [IsCurve F] :
    ∃ m : ℤ, ∀ D : Divisor F, m ≤ deg D → ∀ P,
      ∃ x ∈ space D, x ≠ 0 ∧ P.ord x = -D P := by
  obtain ⟨m,hm⟩ := rr_high F
  refine ⟨m+1, fun D hD P => ell_jump_iff.mp ?_⟩
  have hd := hm D (by omega)
  have he := hm (D - Finsupp.single P 1) (by rw [map_sub, deg_single]; omega)
  rw [map_sub, deg_single] at he
  omega
theorem Place.exists_poles_single (P : Place F) :
    ∀ᶠ n : ℤ in atTop, ∃ x, poles x = Finsupp.single P n := by
  obtain ⟨m,hm⟩ := section_high F
  filter_upwards [eventually_ge_atTop m, eventually_ge_atTop (0 : ℤ)] with n hn h0
  obtain ⟨x, hx, -, ho⟩ := hm (Finsupp.single P n) (by rwa [deg_single]) P
  exact ⟨x, poles_single_of_ord h0 hx (by simpa using ho)⟩
end OAI.NumberTheory.Vojta.Unbounded.Four
end
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.WeakRiemannRoch
noncomputable section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
namespace FunctionField
open IntermediateField Module
variable {F : Type} [Field F] [Algebra K F]
private theorem lin_pow {x : F} (hx : Nonconstant x) :
    LinearIndependent K (fun n : ℕ => x ^ n) := by
  have := (Polynomial.basisMonomials K).linearIndependent.map'
    (Polynomial.aeval x).toLinearMap
    (LinearMap.ker_eq_bot.mpr (transcendental_iff_injective.mp hx.transcendental))
  simpa [Function.comp_def, Polynomial.coe_basisMonomials] using this
variable [DivisorTheory] [IsCurve F]
private theorem sequence {x : F} (hx : Nonconstant x) :
    ∃ D : Divisor F, ∀ n : ℕ, n * fdeg x ≤ ell (n • poles x + D) := by
  have := hx.finite
  let d := finrank K⟮x⟯ F
  let b : Basis (Fin d) K⟮x⟯ F := finBasis K⟮x⟯ F
  let D := ∑ j, poles (b j)
  refine ⟨D, fun n => ?_⟩
  let y : K⟮x⟯ := ⟨x, mem_adjoin_simple_self K x⟩
  have hy : Nonconstant y := (nonconstant_map_iff K⟮x⟯.val).mp hx
  let v (i : Fin n) := y ^ (i : ℕ)
  have hv : LinearIndependent K v := (lin_pow hy).comp _ Fin.val_injective
  let S := space (n • poles x + D)
  have mem (i : Fin n) (j : Fin d) : v i • b j ∈ S := by
    unfold S
    rw [Algebra.smul_def]
    unfold v
    rw [map_pow]
    apply mul_mem_space
    · change x ^ (i : ℕ) ∈ space (n • poles x)
      rw [mem_space_poles (nsmul_nonneg (poles_nonneg _) _), poles_pow]
      exact nsmul_le_nsmul_left (poles_nonneg _) i.isLt.le
    · have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => poles_nonneg _
      rw [mem_space_poles hD]
      exact Finset.single_le_sum (fun k _ => poles_nonneg (b k)) (Finset.mem_univ j)
  let w (ij : Fin n × Fin d) : S := ⟨_, mem ij.1 ij.2⟩
  have hw : LinearIndependent K w :=
    .of_comp S.subtype (linearIndependent_smul hv b.linearIndependent)
  rw [hx.fdeg_eq]
  simpa only [Fintype.card_prod, d, S, ell, Fintype.card_fin] using hw.fintype_card_le_finrank
private def defect (D : Divisor F) : ℤ := deg D + 1 - ell D
private theorem mono : Monotone (defect (F := F)) := by
  intro D E h
  have := deficiency_mono h
  unfold defect
  omega
private theorem defect_le {D E : Divisor F} (h : 0 < ell (E - D)) :
    defect D ≤ defect E := by
  obtain ⟨x, -, hx⟩ := ell_pos_iff_effective.mp h
  rw [← add_sub_assoc, sub_nonneg] at hx
  simpa [defect, ell_divs_add] using mono hx
variable (F)
private theorem bounded : ∃ c : ℤ, ∀ D : Divisor F, defect D ≤ c := by
  obtain ⟨x, hx⟩ := exists_nonconstant F
  obtain ⟨G, hG⟩ := sequence hx
  refine ⟨deg G + 1, fun D => (mono (show D ≤ D ⊔ 0 from le_sup_left)).trans ?_⟩
  let H := D ⊔ 0
  obtain ⟨n, hn⟩ := exists_nat_gt (deg H)
  let E := n • poles x + G
  have hE : (n : ℤ) * fdeg x ≤ (ell E : ℤ) := by exact_mod_cast hG n
  have hEH : 0 < ell (E - H) := by
    have := deficiency_mono (sub_le_self E (show 0 ≤ H from le_sup_right))
    rw [map_sub] at this
    have : (n : ℤ) ≤ n * (fdeg x : ℤ) := by
      exact_mod_cast Nat.le_mul_of_pos_right _ hx.fdeg_pos
    omega
  refine (defect_le hEH).trans ?_
  have : deg E = (n : ℤ) * fdeg x + deg G := by
    rw [show E = _ + _ from rfl, map_add, map_nsmul, deg_poles, nsmul_eq_mul]
  unfold defect
  omega
private theorem attained : (∃ D : Divisor F, defect D = genus F) ∧
    (∀ D : Divisor F, defect D ≤ genus F) := by
  obtain ⟨c, hc⟩ := bounded F
  obtain ⟨_, ⟨D, rfl⟩, hm⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ E : Divisor F, defect E = z)
    ⟨c, by rintro _ ⟨E, rfl⟩; exact hc E⟩ ⟨_, 0, rfl⟩
  have max (E : Divisor F) := hm _ ⟨E, rfl⟩
  have h (E : Divisor F) := Int.toNat_le_toNat (max E)
  have hg : genus F = (defect D).toNat := by
    change (⨆ E : Divisor F, (defect E).toNat) = _
    exact le_antisymm (ciSup_le h)
      (le_ciSup ⟨_, by rintro _ ⟨E, rfl⟩; exact h E⟩ D)
  have h0 : 0 ≤ defect D := by simpa [defect] using max 0
  rw [hg, Int.toNat_of_nonneg h0]
  exact ⟨⟨D, rfl⟩, max⟩
private theorem high :
    ∃ n : ℤ, ∀ E : Divisor F, n ≤ deg E →
      (ell E : ℤ) = deg E + 1 - genus F := by
  obtain ⟨⟨D, hD⟩, max⟩ := attained F
  refine ⟨genus F + deg D, fun E hE => ?_⟩
  have h : 0 < ell (E - D) := by
    have := max (E - D)
    rw [defect, map_sub] at this
    omega
  have he := le_antisymm (max E) (hD.ge.trans (defect_le h))
  unfold defect at he
  omega
theorem weakRR : RiemannRochBounds where
  toDivisorTheory := inferInstance
  rr_lower {L} _ _ _ D := by
    have := (attained L).2 D
    unfold defect at this
    omega
  rr_high L _ _ _ := high L
end FunctionField
end OAI.NumberTheory.Vojta.Unbounded.Four
end
end

-- OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Fiber
noncomputable section
section
noncomputable section
namespace OAI.NumberTheory.Vojta.Unbounded.Four
open Polynomial hiding map_ne_zero
variable {F : Type} [Field F] [Algebra K F]
variable {x : F} {P : Place F}
namespace Place
variable (P)
private theorem val_le_iff {y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.valSub.valuation x ≤ P.valSub.valuation y ↔ P.ord y ≤ P.ord x := by
  rw [← P.reg_div_iff hx hy, ← P.mem_valSub, ← P.valSub.valuation_le_one_iff, map_div₀,
    div_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero _).mpr hy))]
private theorem val_eq_iff {y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.valSub.valuation x = P.valSub.valuation y ↔ P.ord x = P.ord y := by
  rw [le_antisymm_iff, val_le_iff P hx hy, val_le_iff P hy hx, and_comm, ← le_antisymm_iff]
private theorem ord_eq_of_val_eq {y : F}
    (h : P.valSub.valuation x = P.valSub.valuation y) :
    P.ord x = P.ord y := by
  have hz : x = 0 ↔ y = 0 := by
    rw [← map_eq_zero P.valSub.valuation, h, map_eq_zero]
  by_cases hx : x = 0
  · rw [hx, hz.mp hx]
  exact (val_eq_iff P hx (mt hz.mpr hx)).mp h
theorem ord_aeval_of_neg (h : P.ord x < 0) (p : K[X]) :
    P.ord (aeval x p) = p.natDegree * P.ord x := by
  by_cases hp : p = 0
  · simp [hp]
  have : P.valSub.valuation.IsTrivialOn K := by
    refine ⟨fun a ha => ?_⟩
    rw [← P.valSub.valuation.map_one,
      val_eq_iff P ((map_ne_zero _).mpr ha) one_ne_zero]
    simp
  have hv : 1 < P.valSub.valuation x := by
    rwa [← not_le, P.valSub.valuation_le_one_iff, P.mem_valSub, Reg, not_le]
  rw [← P.ord_pow]
  exact ord_eq_of_val_eq P (by
    rw [map_pow]
    exact valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X x hv hp)
theorem value_aeval [PlaceTheory] [IsCurve F] (x : F) {p : K[X]} (hp : 0 < p.natDegree) :
    P.value (aeval x p) = (P.value x).map (fun a => p.eval a) := by
  rcases lt_or_ge (P.ord x) 0 with h | h
  · have hn : P.ord (aeval x p) < 0 := by
      rw [P.ord_aeval_of_neg h]
      exact mul_neg_of_pos_of_neg (by exact_mod_cast hp) h
    rw [P.value_eq_none_iff.mpr hn, P.value_eq_none_iff.mpr h]
    rfl
  rw [P.value_eq_some h, P.value_eq_some (P.reg_aeval h p), P.res_aeval h]
  rfl
end Place
section
variable [FinitenessOfSupport] [IsCurve F]
theorem poles_aeval (x : F) (p : K[X]) :
    poles (aeval x p) = p.natDegree • poles x := by
  ext P
  rw [Finsupp.smul_apply]
  rcases lt_or_ge (P.ord x) 0 with h | h
  · rw [poles_apply, P.ord_aeval_of_neg h, poles_apply_of_neg h, nsmul_eq_mul, ← mul_neg]
    exact max_eq_left (mul_nonneg (Int.natCast_nonneg _) (neg_nonneg.mpr h.le))
  rw [poles_apply_eq_zero.mpr h, smul_zero, poles_apply_eq_zero]
  exact P.reg_aeval h p
theorem fdeg_aeval (x : F) (p : K[X]) :
    fdeg (aeval x p) = p.natDegree * fdeg x := by
  refine Int.ofNat_inj.mp ?_
  rw [← deg_poles, poles_aeval, map_nsmul, deg_poles, nsmul_eq_mul, Nat.cast_mul]
end
def fiberDiv (x : F) : Option K → Divisor F
  | none => poles x
  | some a => poles (x - algebraMap K F a)⁻¹
variable [DivisorTheory] [IsCurve F]
theorem Nonconstant.aeval (hx : Nonconstant x) {p : K[X]} (hp : 0 < p.natDegree) :
    Nonconstant (Polynomial.aeval x p) := by
  rw [← fdeg_pos_iff, fdeg_aeval]
  exact mul_pos hp hx.fdeg_pos
omit [DivisorTheory] [IsCurve F] in
theorem fiberDiv_nonneg (x : F) (a) : 0 ≤ fiberDiv x a := by
  cases a <;> exact poles_nonneg _
theorem fiberDiv_some (x : F) (a : K) :
    fiberDiv x (some a) = poles x + divs (x - algebraMap K F a) := by
  rw [fiberDiv, poles_inv, poles_sub_C]
theorem deg_fiberDiv (x : F) (a) : deg (fiberDiv x a) = fdeg x := by
  cases a with
  | none => exact deg_poles _
  | some => rw [fiberDiv_some, map_add, deg_divs, add_zero, deg_poles]
namespace Nonconstant
theorem fiberDiv_pos (hx : Nonconstant x) {a} :
    0 < fiberDiv x a P ↔ P.value x = a := by
  cases a with
  | none => rw [fiberDiv, poles_apply_pos, P.value_eq_none_iff]
  | some a =>
      rw [fiberDiv, poles_apply_pos, P.ord_inv, neg_neg_iff_pos,
        P.value_eq_iff_van, P.van_iff ((hx.sub_algebraMap a).ne_zero)]
theorem fiberDiv_support (hx : Nonconstant x) (a) :
    ((fiberDiv x a).support : Set (Place F)) = fiber x a := by
  ext P
  rw [Finset.mem_coe, Finsupp.mem_support_iff]
  exact (fiberDiv_nonneg x a P).lt_iff_ne'.symm.trans hx.fiberDiv_pos
theorem finite_fiber (hx : Nonconstant x) (a) : (fiber x a).Finite := by
  rw [← hx.fiberDiv_support]
  exact Finset.finite_toSet _
theorem ncard_fiber_le (hx : Nonconstant x) (a) : (fiber x a).ncard ≤ fdeg x := by
  rw [← hx.fiberDiv_support, Set.ncard_coe_finset]
  have := support_card_le_deg (fiberDiv_nonneg x a)
  rw [deg_fiberDiv] at this
  exact_mod_cast this
theorem ncard_fiber_eq_iff (hx : Nonconstant x) (a) :
    (fiber x a).ncard = fdeg x ↔ ∀ P, fiberDiv x a P ≤ 1 := by
  let D := fiberDiv x a
  have h (P) (hp : P ∈ D.support) : 1 ≤ D P :=
    Int.add_one_le_iff.mpr ((fiberDiv_nonneg x a P).lt_of_ne' (Finsupp.mem_support_iff.mp hp))
  have hone : (D.support.card : ℤ) = ∑ _P ∈ D.support, (1 : ℤ) := by simp
  rw [← hx.fiberDiv_support, Set.ncard_coe_finset, ← Int.ofNat_inj, hone,
    ← deg_fiberDiv x a, deg_apply, Finset.sum_eq_sum_iff_of_le h]
  refine ⟨fun eq P => ?_, fun le P hp => (h P hp).antisymm (le P)⟩
  by_cases hp : P ∈ D.support
  · exact (eq P hp).ge
  exact le_trans (Finsupp.notMem_support_iff.mp hp).le zero_le_one
theorem value_surjective (hx : Nonconstant x) :
    Function.Surjective (fun P : Place F => P.value x) := by
  intro a
  obtain ⟨P, h⟩ := exists_coeff_pos (D := fiberDiv x a)
    (by rw [deg_fiberDiv]; exact_mod_cast hx.fdeg_pos)
  exact ⟨P, hx.fiberDiv_pos.mp h⟩
theorem exists_value (hx : Nonconstant x) (a) : ∃ P : Place F, P.value x = a :=
  hx.value_surjective a
end Nonconstant
instance : Infinite (Place F) := by
  obtain ⟨x, hx⟩ := exists_nonconstant F
  exact Infinite.of_surjective _ hx.value_surjective
end OAI.NumberTheory.Vojta.Unbounded.Four
end
end
end

