import Conjectures.Erdos.Ms19VojtaProductCount.ChartBounds
import Conjectures.EmberEdisonNumberTheory.OaiEffectiveVojtaJacobianDetDegree.Geometry_Jacobian_IntegerCriterion
import Conjectures.EmberEdisonNumberTheory.OaiHigherAbcRelativeJacobianTransfer.Fields_Kaehler
import Conjectures.EmberEdisonNumberTheory.OaiVojtaRelativeJacobianFromRationalCase.Transcendence_Arith_AlgHeight_Int
import Mathlib.Algebra.AlgebraicCard

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Integral Bound

section

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Boundary

open OAI.NumberTheory.Transcendence.Arith Filter
open OAI.NumberTheory.Transcendence.Arith.Gauge hiding height
open MvPolynomial

variable {I : Type} [Fintype I] [DecidableEq I]

section

variable {K : Type} [Field K] [CharZero K]

def diffMatrix (D : I → Derivation ℚ K K) (y : I → K) : Matrix I I K :=
  Matrix.of fun i j => D i (y j)

variable {D : I → Derivation ℚ K K} {x y : I → K}

lemma det_diffMatrix (h : jac D y ≠ 0) :
    (diffMatrix D y).det = (∏ i, y i) * jac D y := by
  rw [jac, ← Matrix.det_mul_row]
  congr 1
  ext i j
  exact (mul_div_cancel₀ _ (ne_zero_of_jac h j)).symm

lemma det_diffMatrix_ne (h : jac D y ≠ 0) : (diffMatrix D y).det ≠ 0 := by
  rw [det_diffMatrix h]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => ne_zero_of_jac h i) h

lemma independent (h : jac D y ≠ 0) : AlgebraicIndependent ℤ y := by
  suffices hy : AlgebraicIndependent ℚ y from hy.restrictScalars (Int.cast_injective)
  rw [OAI.NumberTheory.Transcendence.Fields.ai_iff_li_differential]
  let L := LinearMap.pi fun i => (D i).liftKaehlerDifferential
  apply LinearIndependent.of_comp L
  have he : L ∘ ((KaehlerDifferential.D ℚ K) ∘ y) = (diffMatrix D y).col :=
    funext fun _ => funext fun i => (D i).liftKaehlerDifferential_comp_D _
  rw [he]
  exact Matrix.linearIndependent_cols_of_det_ne_zero (det_diffMatrix_ne h)

end

namespace Menu

omit [DecidableEq I] in
lemma local_identity (v : Place ℚ) {z j r : ℚ} {y : I → ℚ} {t : I → ℤ}
    (ht : ∀ i, (t i : ℚ) = y i)
    (hz : z ≠ 0) (he : z = r * j * ∏ i, y i) :
    Real.log (v.abv z) - arch v (∑ i, Real.log |(t i : ℝ)|) =
    logv v r + (logv v j - full v y) := by
  rw [he, mul_ne_zero_iff] at hz
  obtain ⟨hr, hj⟩ := mul_ne_zero_iff.mp hz.1
  have hy i : y i ≠ 0 := Finset.prod_ne_zero_iff.mp hz.2 i (Finset.mem_univ i)
  rw [← logv, he, logv_mul _ hz.1 hz.2, logv_mul _ hr hj, logv_prod _ _ hy]
  cases v with
  | inf v =>
    simp_rw [← ht, logv_intCast]
    rw [full, arch_eq rfl, add_sub_cancel_right, sub_zero]
  | fin v =>
    have hn i : logv (.fin v) (y i) ≤ 0 := (isIntegral_iff _).mp
      (IsIntegrallyClosed.isIntegral_iff.mpr ⟨_, ht i⟩) v
    rw [arch_eq_zero (Place.not_isInf_fin v), sub_zero, full]
    simp only [abs_of_nonpos (hn _), Finset.sum_neg_distrib, sub_neg_eq_add, add_assoc]

end Menu

end OAI.NumberTheory.Vojta.Geometry.Boundary

end
end

-- Auxiliary Coordinates

section

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Boundary
open OAI.NumberTheory.Transcendence.Arith Filter Asymptotics

section

open Cardinal IntermediateField

variable {E : Type} [Field E]

theorem countable_field_adjoin (F : Type) [Field F] [Countable F] [Algebra F E]
    {s : Set E} (hs : s.Countable) :
    Countable (adjoin F s) :=
  mk_le_aleph0_iff.mp ((cardinalMk_adjoin_le F s).trans
    (sup_le (sup_le mk_le_aleph0 hs.le_aleph0) le_rfl))

theorem exists_indep_in (F : Type) [Field F] [Countable F] [Algebra F E]
    (I : Type) [Countable I] {s : Set E} (hs : ¬ s.Countable) :
    ∃ a : I → E, (∀ i, a i ∈ s) ∧ AlgebraicIndependent F a := by
  obtain ⟨t, sub, ind, span⟩ := exists_basis_subset F s
  have ht : ¬ t.Countable := by
    intro ht
    have := countable_field_adjoin F ht
    exact hs ((Algebraic.countable (adjoin F t) E).mono fun z hz => mem_acl.mp (span hz))
  have lt : ℵ₀ < #t := by
    rwa [← not_le, mk_le_aleph0_iff, Set.countable_coe_iff]
  obtain ⟨e⟩ : Nonempty (I ↪ t) := show #I ≤ #t from mk_le_aleph0.trans lt.le
  exact ⟨_, fun i => sub (e i).prop, ind.comp e e.injective⟩

end

variable {I A J : Type} [Fintype I] [DecidableEq I]

section

variable {K : Type} [Field K] [Algebra ℚ K]

lemma ld_mul (D : Derivation ℚ K K) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ld D (x * y) = ld D x + ld D y := by
  unfold ld
  rw [D.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

lemma ld_zpow (D : Derivation ℚ K K) {x : K} (hx : x ≠ 0) (n : ℤ) :
    ld D (x ^ n) = ld D x * n := by
  unfold ld
  rw [D.leibniz_zpow, zsmul_eq_mul, smul_eq_mul, zpow_sub₀ hx, zpow_one]
  field_simp

lemma jac_expand [Fintype J] [DecidableEq J]
    (D : I → Derivation ℚ K K) {E : J → Derivation ℚ K K}
    {y : I → K} {z : J → K} (hy : ∀ i, y i ≠ 0) (hz : ∀ j, z j ≠ 0)
    (hzero : ∀ j i, ld (E j) (y i) = 0)
    (hid : ∀ j k, ld (E j) (z k) = if j = k then 1 else 0)
    (key : I → J) (n : I → ℤ) :
    jac (Sum.elim D E)
        (Sum.elim (fun i => y i * z (key i) ^ n i) z) = jac D y := by
  let A := Matrix.of fun i k => ld (D i) (y k)
  let B := Matrix.of fun i j => ld (D i) (z j)
  let C := Matrix.of fun j i => if j = key i then (n i : K) else 0
  let z' (i) := y i * z (key i) ^ n i
  have hld (δ : Derivation ℚ K K) i :
      ld δ (z' i) = ld δ (y i) + ld δ (z (key i)) * n i := by
    rw [ld_mul _ (hy _) (zpow_ne_zero _ (hz _)), ld_zpow _ (hz _)]
  have he :
      (Matrix.of fun a b => ld (Sum.elim D E a) (Sum.elim z' z b)) =
        Matrix.fromBlocks (A + B * C) B C 1 := by
    ext (i|j) (k|k)
    · simp [hld, Matrix.mul_apply, A, B, C, mul_ite]
    · rfl
    · simp [hld, hzero, hid, C, ite_mul]
    · simp [hid, Matrix.one_apply]
  rw [jac, he, Matrix.det_fromBlocks_one₂₂, add_sub_cancel_right]
  rfl

end

end OAI.NumberTheory.Vojta.Geometry.Boundary

end
end

-- Truncated Costs

section

noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.Boundary.Menu

namespace Truncate

variable {N : ℤ}

lemma shift (hN : 0 < N) {d m : ℤ} (hd : |d| ≤ m) :
    ∃ n : Set.Icc (-N) N, (|d + n.val * ⌈(m : ℝ) / N⌉| : ℤ) ≤ (m : ℝ) / N := by
  rcases ((abs_nonneg d).trans hd).eq_or_lt with h | hm
  · subst m
    have hd' : d = 0 := abs_nonpos_iff.mp hd
    exact ⟨⟨0, neg_nonpos.mpr hN.le, hN.le⟩, by simp [hd']⟩
  let k := ⌈(m : ℝ) / N⌉
  have hk : 0 < k := Int.ceil_pos.mpr (by positivity)
  have hmk : m ≤ N * k := by
    have h : (m : ℝ) ≤ N * (k : ℝ) :=
      (div_le_iff₀' (by positivity : 0 < (N : ℝ))).mp (Int.le_ceil _)
    exact_mod_cast h
  refine ⟨⟨-(d / k), neg_le_neg ?_, neg_le.mp ?_⟩, ?_⟩
  · exact Int.ediv_le_of_le_mul hk ((abs_le.mp hd).2.trans hmk)
  · exact Int.le_ediv_of_mul_le hk (by rw [neg_mul]; exact (neg_le_neg hmk).trans (abs_le.mp hd).1)
  · apply le_of_lt
    rw [← Int.lt_ceil]
    change |d + -(d / k) * k| < k
    rw [neg_mul, ← sub_eq_add_neg, ← eq_sub_of_add_eq (Int.emod_add_ediv_mul _ _),
      abs_of_nonneg (Int.emod_nonneg _ hk.ne')]
    exact Int.emod_lt_of_pos _ hk

end Truncate

end OAI.NumberTheory.Vojta.Geometry.Boundary.Menu

end
end
