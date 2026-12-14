import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part059Main
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.Trace.Basic
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part068TraceBounds
import Conjectures.Goldbach.AlpogeResearchOcticThreeSum.Part070AdaptedBasis

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.LinearAlgebra.Determinant.NewtonIdentities
section

/-! # Newton identities from Jacobi's determinant formula -/

section

namespace OAI.LinearAlgebra.Determinant

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]

open PowerSeries

lemma derivative_charpolyRev (A : Matrix I I R) :
    derivative (R := R) (A.charpolyRev : PowerSeries R) =
      - (A.charpolyRev : PowerSeries R) * mk (fun n => (A ^ (n + 1)).trace) := by
  let B := A.map (C : R →+* PowerSeries R)
  let M := 1 - (X : PowerSeries R) • B
  let L := Matrix.of (fun i j : I => mk (fun n => (A ^ (n + 1)) i j))
  have h : M * L = B := by
    rw [show M = _ from rfl, sub_mul, one_mul, smul_mul_assoc]
    ext i j n
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, map_sub]
    cases n with
    | zero => simp [L, B]
    | succ n =>
      rw [coeff_succ_X_mul, Matrix.mul_apply, map_sum]
      simp [L, B, coeff_C_mul, pow_succ', Matrix.mul_apply]
  have lc : L.trace = mk (fun n => (A ^ (n + 1)).trace) := by
    ext; simp [L, Matrix.trace]
  have d : M.map (derivative (R := R)) = -B := by
    ext i j : 2
    simp [M, B, Matrix.one_apply, apply_ite (derivative (R := R))]
  have det : (A.charpolyRev : PowerSeries R) = M.det := by
    change Polynomial.coeToPowerSeries.ringHom A.charpolyRev = _
    unfold M
    rw [Matrix.charpolyRev, RingHom.map_det, map_sub, map_one]
    congr 2
    ext i j : 2
    simp [B]
    exact mul_comm ..
  rw [det, jacobi, d, ← h, mul_neg, ← mul_assoc, Matrix.adjugate_mul,
    smul_mul_assoc, one_mul, Matrix.trace_neg, Matrix.trace_smul, lc, neg_mul, smul_eq_mul]

lemma newton (A : Matrix I I R) (n : ℕ) :
    A.charpolyRev.coeff (n + 1) * ((n + 1 : ℕ) : R) =
      - ∑ ij ∈ Finset.antidiagonal n,
        A.charpolyRev.coeff ij.1 * (A ^ (ij.2 + 1)).trace := by
  simpa [coeff_derivative, neg_mul, coeff_mul] using
    congrArg (coeff n) (derivative_charpolyRev A)

end OAI.LinearAlgebra.Determinant

end
end

-- OAI.NumberTheory.ABC.Curve.Hurwitz.PowerSums
section

section
namespace OAI.NumberTheory.ABC.Curve.Hurwitz

open Polynomial Module Filter

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] [Algebra k[X] A]
variable {V : ℕ → Submodule k A} {N g : ℕ}
variable [CharZero k] [IsScalarTower k k[X] A] {I : Type*} [Fintype I]

-- Transfer the degree bound to coefficients of the characteristic polynomial.
private lemma transfer [DecidableEq I] {e : ℕ} (M : Matrix I I k[X])
    (ht : ∀ n : ℕ, (M ^ (n + 1)).trace.natDegree ≤ e * (n + 1) - 1)
    {i : ℕ} (hi : i ≤ Fintype.card I) :
    (M.charpoly.coeff i).natDegree ≤ e * (Fintype.card I - i) - 1 := by
  suffices H : ∀ m, (M.charpolyRev.coeff m).natDegree ≤ e * m - 1 by
    simpa [← M.reverse_charpoly, coeff_reverse, M.charpoly_natDegree_eq_dim,
      Nat.sub_sub_self hi] using H (Fintype.card I - i)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    cases m with
    | zero => simp [← M.reverse_charpoly, M.charpoly_monic]
    | succ n =>
      have hn : ((n + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr n.succ_ne_zero
      rw [← natDegree_mul_C hn, map_natCast, OAI.LinearAlgebra.Determinant.newton, natDegree_neg]
      apply natDegree_sum_le_of_forall_le
      rintro ⟨j, l⟩ hjl
      obtain rfl : j + l = n := Finset.mem_antidiagonal.mp hjl
      refine (natDegree_mul_le_of_le (ih j (by omega)) (ht l)).trans ?_
      rw [Nat.add_assoc, Nat.mul_add e j]
      omega

private lemma DegreeFiltration.power_drop (h : DegreeFiltration V N g)
    (b : Basis I k[X] A) (hb : Fintype.card I = N)
    {d e : ℕ} (hd : d < e) {x : A} (hx : x ∈ V e)
    (hf : Growth V (Algebra.traceForm k[X] A x) d) :
    x ^ N ∈ V (e * N - 1) := by
  classical
  subst N
  let M := Algebra.leftMulMatrix b x
  have ht (n : ℕ) : (M ^ (n + 1)).trace.natDegree ≤ e * (n + 1) - 1 := by
    unfold M
    rw [← map_pow, ← Algebra.trace_eq_matrix_trace, pow_succ', ← Algebra.traceForm_apply]
    exact (hf _ _ (h.pow_mem hx n)).trans (by rw [Nat.mul_succ]; omega)
  have ch : aeval x M.charpoly = 0 := by
    apply Algebra.leftMulMatrix_injective b
    rw [map_zero, ← AlgHom.comp_apply, ← aeval_algHom]
    exact M.aeval_self_charpoly
  rw [aeval_eq_sum_range, Finset.sum_range_succ, M.charpoly_monic.coeff_natDegree,
    one_smul, M.charpoly_natDegree_eq_dim] at ch
  rw [eq_neg_of_add_eq_zero_right ch]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi ↦ ?_)
  rw [Finset.mem_range] at hi
  refine h.mono ?_ (h.of_smul (transfer M ht hi.le) (h.pow_mem hx i))
  rw [Nat.mul_sub]
  have := Nat.mul_lt_mul_of_pos_left hi (show 0 < e by omega)
  omega

lemma DegreeFiltration.detect (h : DegreeFiltration V N g) (hr : ReducedTop V N)
    (b : Basis I k[X] A) (hb : Fintype.card I = N) :
    ∀ᶠ d in atTop, ∀ x : A, Growth V (Algebra.traceForm k[X] A x) d → x ∈ V d := by
  obtain ⟨d₀, hr'⟩ := eventually_atTop.mp hr
  filter_upwards [eventually_ge_atTop d₀] with d hd
  intro x hf
  obtain ⟨e, he, hx⟩ := ((eventually_ge_atTop d).and (h.eventually_mem x)).exists
  induction e, he using Nat.le_induction with
  | base => exact hx
  | succ e he ih =>
    exact ih (hr' _ (hd.trans he) x hx (h.power_drop b hb (by omega) hx hf))

end OAI.NumberTheory.ABC.Curve.Hurwitz

end
end

-- OAI.NumberTheory.ABC.Curve.Hurwitz.DiscriminantDegree
section

/-!
# Finish the global bound

Combine the coefficient test and trace detection to recognize the kernel
in a rank-nullity inequality.
-/

namespace OAI.NumberTheory.ABC.Curve.Hurwitz

open Polynomial Module Filter

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A] [Algebra k[X] A]
variable {V : ℕ → Submodule k A} {N g : ℕ}

private lemma count {D T S : Type*}
    [AddCommGroup D] [Module k D] [AddCommGroup T] [Module k T] [AddCommGroup S] [Module k S]
    (F : Submodule k D) [Module.Finite k F] [Module.Finite k T] [Module.Finite k S]
    (p : D →ₗ[k] T) (i : S →ₗ[k] D) (h : ∀ f ∈ F, p f = 0 → f ∈ i.range) :
    finrank k F ≤ finrank k T + finrank k S := by
  let q := p.comp F.subtype
  have incl : q.ker.map F.subtype ≤ i.range := by
    rintro _ ⟨x, hx, rfl⟩
    exact h _ x.property hx
  rw [← q.finrank_range_add_finrank_ker, ← F.finrank_map_subtype_eq]
  exact Nat.add_le_add q.range.finrank_le
    ((Submodule.finrank_mono incl).trans i.finrank_range_le)

variable [IsScalarTower k k[X] A] [CharZero k] [Module.Finite k (Coker k A)]

private lemma DegreeFiltration.lower_bound (h : DegreeFiltration V N g) (hr : ReducedTop V N)
    {I : Type*} [Fintype I] (b : Basis I k[X] A) :
    2 * N + 2 * g - 2 ≤ finrank k (Coker k A) := by
  obtain ⟨d, hilb, detect, F, hF, dim, test⟩ :=
    (h.hilbert.and ((h.detect hr b (h.card_basis b)).and (h.exists_block b))).exists
  have := h.finite d
  let tr := Algebra.traceForm k[X] A
  let cl : Dual k[X] A →ₗ[k] Coker k A :=
    (LinearMap.range tr).mkQ.restrictScalars k
  let coef : Dual k[X] A →ₗ[k] Dual k (V d) :=
    (V d).subtype.lcomp k k ∘ₗ (lcoeff k (2 * d + 1)).compRight k ∘ₗ
      LinearMap.restrictScalarsₗ k k[X] A k[X] k
  let i := (LinearMap.restrictScalars k tr).comp (V d).subtype
  have incl : ∀ f ∈ F, (cl.prod coef) f = 0 → f ∈ i.range := by
    intro f hf hz
    have hz₁ : f ∈ LinearMap.range tr :=
      (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst hz)
    obtain ⟨x, rfl⟩ := hz₁
    have hz₂ : coef (tr x) = 0 := congrArg Prod.snd hz
    have hx : x ∈ V d :=
      detect _ (test _ hf fun y hy ↦ LinearMap.congr_fun hz₂ ⟨y, hy⟩)
    exact ⟨⟨x, hx⟩, rfl⟩
  have H := count F (cl.prod coef) i incl
  rw [finrank_prod, Subspace.dual_finrank_eq, dim, Nat.mul_add, Nat.mul_left_comm N 2] at H
  omega

theorem hurwitz_of_fiberDefects : HurwitzFromFiberDefects := by
  intro local_result k A _ _ _ _ _ _ _ _ V N g slim h
  have := h.moduleFinite
  have := h.moduleFree
  let b := Module.finBasis k[X] A
  have rk : finrank k[X] A = N := (finrank_eq_card_basis b).trans (h.card_basis b)
  obtain ⟨sizes, fin, s, hs⟩ := local_result slim rk
  exact ⟨sizes, fun hr ↦ ⟨s, (h.lower_bound hr b).trans hs⟩⟩

end OAI.NumberTheory.ABC.Curve.Hurwitz

end
