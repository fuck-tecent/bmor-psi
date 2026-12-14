import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Polynomial.Basic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part104TateJet
import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part050Spec

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Pascal
section

/-!
# One clock

Basic calculations for the single-variable translation and differential
operators used at B. No truncation ambiguity: operators on polynomials,
read out in a finite range of coefficients.

A key calculation (`packet`) is a communication trick. To recover an
output jet at a center, it suffices to apply the *same* operator on a
shorter input polynomial determined locally at another center.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Seed

open Polynomial

variable {R : Type}

section
variable [CommSemiring R] {n : ℕ}

theorem map_pascal {S : Type} [CommSemiring S] (f : R →+* S)
    (x : R) (k i : ℕ) : f (pascal x k i) = pascal (f x) k i := by
  simp [pascal]

theorem pascal_high (x : R) {k i : ℕ} (h : i < k) :
    pascal x k i = 0 := by
  simp [pascal, Nat.choose_eq_zero_of_lt h]

theorem translateMat_eq_pascal (x : R) {m n : ℕ} (k : Fin m) (i : Fin n) :
    translateMat m n x k i = pascal x k.val i.val :=
  translateMat_apply ..

theorem coeff_taylor_pow (x : R) (k i : ℕ) :
    (taylor x (X ^ i)).coeff k = pascal x k i :=
  translateMat_eq_pascal x (Fin.last k) (Fin.last i)

theorem pascal_zero (k i : ℕ) :
    pascal (0 : R) k i = if k = i then 1 else 0 := by
  rw [← coeff_taylor_pow, taylor_zero, coeff_X_pow]

theorem pascal_apply (x : R) (k : ℕ) (f : R[X]) (hf : f.natDegree < n) :
    (taylor x f).coeff k =
      ∑ i : Fin n, pascal x k i.val * f.coeff i.val := by
  simpa only [translateMat_eq_pascal, Fin.val_last] using
    coeff_taylor_eq_sum_translateMat (k+1) n x f hf (Fin.last k)

theorem pascal_add (x y : R) (k : ℕ) (i : Fin n) :
    pascal (x+y) k i.val = ∑ j : Fin n, pascal x k j.val * pascal y j.val i.val := by
  have h := congrArg (fun A : Matrix (Fin (k+1)) (Fin n) R => A (Fin.last k) i)
    (translateMat_mul le_rfl x y)
  simp only [Matrix.mul_apply, translateMat_eq_pascal] at h
  exact h.symm

theorem pascal_scale (c x : R) (k i : ℕ) :
    pascal x k i * c ^ i = c ^ k * pascal (c*x) k i := by
  rcases lt_or_ge i k with h | h
  · simp [pascal_high _ h]
  have hc : c ^ i = c ^ k * c ^ (i-k) := by rw [← pow_add, Nat.add_sub_cancel' h]
  simp only [pascal, mul_pow, hc]
  ring

theorem taylor_hasse (x : R) (a : ℕ) (f : R[X]) :
    taylor x (hasseDeriv a f) = hasseDeriv a (taylor x f) := by
  ext k
  rw [taylor_coeff, ← LinearMap.comp_apply, hasseDeriv_comp, LinearMap.smul_apply,
    hasseDeriv_coeff, taylor_coeff]
  rw [Nat.choose_symm_add]
  simp [nsmul_eq_mul]

def applyOp (x : R) (a b : ℕ) : R[X] →ₗ[R] R[X] where
  toFun f := X^b * hasseDeriv a (taylor x f)
  map_add' := by intros; simp [mul_add]
  map_smul' := by intros; simp

theorem applyOp_eq (x : R) (a b : ℕ) (f : R[X]) :
    applyOp x a b f = X^b * hasseDeriv a (taylor x f) :=
  rfl

theorem coeff_applyOp_pow (x : R) (a b k i : ℕ) :
    (applyOp x a b (X^i)).coeff k = op x a b k i := by
  rw [applyOp_eq, coeff_X_pow_mul', hasseDeriv_coeff, coeff_taylor_pow]
  rfl

theorem op_high (x : R) {a b k i : ℕ} (h : i + b < k + a) :
    op x a b k i = 0 := by
  rw [op]; split
  · rw [pascal_high _ (by omega), mul_zero]
  · rfl

theorem op_zero (a b k i : ℕ) :
    op (0 : R) a b k i = if i+b = k+a then (i.choose a : R) else 0 := by
  rw [op, pascal_zero]
  by_cases h : b ≤ k
  · rw [ite_eq_left h]
    by_cases e : k - b + a = i
    · rw [ite_eq_left e, ite_eq_left (by omega), mul_one, e]
    · rw [ite_eq_right e, ite_eq_right (by omega), mul_zero]
  · rw [ite_eq_right h]
    split
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    · rfl

theorem coeff_applyOp (x : R) (a b k : ℕ) (f : R[X]) (hf : f.natDegree < n) :
    (applyOp x a b f).coeff k =
      ∑ i : Fin n, op x a b k i.val * f.coeff i.val := by
  rw [applyOp_eq, coeff_X_pow_mul', hasseDeriv_coeff, pascal_apply x _ f hf]
  by_cases h : b ≤ k
  · simp [op, h, Finset.mul_sum, mul_assoc]
  · simp [op, h]

theorem natDegree_applyOp (x : R) {a b extra : ℕ}
    (hb : b ≤ a + extra) (f : R[X]) :
    (applyOp x a b f).natDegree ≤ f.natDegree + extra := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [coeff_applyOp _ _ _ _ _ (Nat.lt_succ_self _)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [op_high _ (by omega), zero_mul]

/-- The constant-coefficient differential operator preceding the multiplication
by `X^b` is determined by its projection to output constant term. -/
theorem op_flat (x : R) (a b k i : ℕ) :
    op x a b k i =
      (if b ≤ k then (i.choose (k-b) : R) else 0) * pascal x a (i-(k-b)) := by
  rw [op]
  split
  · let d := k-b
    change ((d+a).choose a : R) * pascal x (d+a) i =
      (i.choose d : R) * pascal x a (i-d)
    rw [pascal, pascal, Nat.sub_sub, ← mul_assoc, ← mul_assoc,
      mul_comm ((d+a).choose a : R), ← Nat.cast_mul, ← Nat.cast_mul]
    rw [← Nat.choose_symm_add, Nat.choose_mul (Nat.le_add_right d a), Nat.add_sub_cancel_left]
  · rw [zero_mul]

theorem pascal_add_high (x y : R) (a i : ℕ) (hi : i < n) :
    pascal (x+y) a i = ∑ e ∈ Finset.range n,
      ((a+e).choose a : R) * y^e * pascal x (a+e) i := by
  let g j := pascal y a j * pascal x j i
  calc
    pascal (x+y) a i = ∑ j ∈ Finset.range (a+n), g j := by
      rw [add_comm x y, ← Fin.sum_univ_eq_sum_range]
      exact pascal_add _ _ _ ⟨i, by omega⟩
    _ = ∑ e ∈ Finset.range n, g (a+e) := by
      have h : ∑ j ∈ Finset.range a, g j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        dsimp [g]
        rw [pascal_high _ (Finset.mem_range.mp hj), zero_mul]
      rw [Finset.sum_range_add, h, zero_add]
    _ = _ := by simp [g, pascal]

theorem op_add (x y : R) (a b k i : ℕ) (hi : i < n) :
    op (x+y) a b k i = ∑ e ∈ Finset.range n,
      ((a+e).choose a : R) * y^e * op x (a+e) b k i := by
  rw [op_flat, pascal_add_high _ _ _ _ (lt_of_le_of_lt (Nat.sub_le ..) hi),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [op_flat, mul_left_comm]

def polyOfCoeffs (f : Fin n → R) : R[X] :=
  (degreeLTEquiv R n).symm f

theorem polyOfCoeffs_degree (f : Fin n → R) : (polyOfCoeffs f).degree < n :=
  mem_degreeLT.mp ((degreeLTEquiv R n).symm f).property

theorem polyOfCoeffs_coeff (f : Fin n → R) (i : Fin n) :
    (polyOfCoeffs f).coeff i = f i :=
  congrFun ((degreeLTEquiv R n).apply_symm_apply f) i

theorem polyOfCoeffs_natDegree (f : Fin n → R) (hn : 0 < n) :
    (polyOfCoeffs f).natDegree < n := by
  by_cases h : polyOfCoeffs f = 0
  · rwa [h, natDegree_zero]
  · exact (natDegree_lt_iff_degree_lt h).mpr (polyOfCoeffs_degree f)

end

/-! ## Short packets -/

section

variable [CommRing R]

/-- Encoding of a monomial into a polynomial of length K with the
same Taylor coefficients at w through order K−1. -/
def shorten (K : ℕ) (w : R) (i : ℕ) : R[X] :=
  taylor (-w) (polyOfCoeffs (fun j : Fin K => pascal w j.val i))

variable {K : ℕ}

theorem natDegree_shorten (hK : 0 < K) (w : R) (i : ℕ) :
    (shorten K w i).natDegree < K := by
  rw [shorten, natDegree_taylor]
  exact polyOfCoeffs_natDegree _ hK

theorem taylor_shorten (w : R) (i : ℕ) {k : ℕ} (hk : k < K) :
    (taylor w (X^i)).coeff k = (taylor w (shorten K w i)).coeff k := by
  rw [coeff_taylor_pow, shorten, taylor_taylor, add_neg_cancel, taylor_zero]
  exact (polyOfCoeffs_coeff (fun j => pascal w j.val i) ⟨k, hk⟩).symm

theorem output_shorten (v y : R) {a j : ℕ} (b i : ℕ) (hj : j + a < K) :
    (taylor v (applyOp y a b (X^i))).coeff j =
    (taylor v (applyOp y a b (shorten K (v+y) i))).coeff j := by
  simp only [applyOp_eq, taylor_mul, taylor_hasse, taylor_taylor, coeff_mul,
    hasseDeriv_coeff]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [taylor_shorten (v+y) i (K := K)]
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hd
  omega

def packetCode (K : ℕ) (w : R) (i : ℕ) (u : ℕ) : R :=
  (shorten K w i).coeff u

/-- Read jet of output computed on a long input, by shortening the input
at v+y, applying the same operator on short registers (without needing v
for this middle step), and reading at v. D/K are input lengths; output
may grow by extra. -/
theorem packet (v y : R) {D extra a b j : ℕ} (hb : b ≤ a + extra)
    (hj : j+a < K) (i : Fin D) :
    ∑ k : Fin (D+extra), pascal v j k.val * op y a b k.val i.val =
      ∑ k : Fin (K+extra), pascal v j k.val *
        ∑ u : Fin K, op y a b k.val u.val * packetCode K (v+y) i.val u.val := by
  have hs := natDegree_shorten (K := K) (by omega) (v+y) i.val
  have long : (applyOp y a b (X^i.val)).natDegree < D+extra :=
    lt_of_le_of_lt (natDegree_applyOp _ hb _)
      (Nat.add_lt_add_right ((natDegree_X_pow_le _).trans_lt i.isLt) _)
  have short : (applyOp y a b (shorten K (v+y) i.val)).natDegree < K+extra :=
    lt_of_le_of_lt (natDegree_applyOp _ hb _) (Nat.add_lt_add_right hs _)
  simp_rw [packetCode, ← coeff_applyOp _ _ _ _ _ hs, ← coeff_applyOp_pow]
  rw [← pascal_apply _ _ _ long, ← pascal_apply _ _ _ short]
  exact output_shorten v y b _ hj

end

/-! ## Rectangular jets -/

abbrev Monos {I : Type} (D : I → ℕ) :=
  ∀ i, Fin (D i)

def inds {I : Type} {D : I → ℕ} (b : Monos D) (i : I) : ℕ :=
  (b i).val

section
variable {I : Type} [Fintype I] {D : I → ℕ} [CommSemiring R]

def jetRow (x : I → R) (j : I → ℕ) (b : Monos D) : R :=
  ∏ i, pascal (x i) (j i) (b i).val

theorem map_jetRow {S : Type} [CommSemiring S] (f : R →+* S)
    (x : I → R) (j : I → ℕ) (b : Monos D) :
    f (jetRow x j b) = jetRow (f ∘ x) j b := by
  simp [jetRow, map_pascal]

theorem jetRow_zero (a b : Monos D) :
    jetRow (R := R) 0 (inds a) b = if a = b then 1 else 0 := by
  simp [jetRow, inds, pascal_zero, Finset.prod_ite_zero, Fin.ext_iff, funext_iff]

variable [DecidableEq I]

theorem jetRow_add (x y : I → R) (j : I → ℕ) (b : Monos D) :
    jetRow (x+y) j b = ∑ a : Monos D, jetRow x j a * jetRow y (inds a) b := by
  simp only [jetRow, Pi.add_apply, pascal_add, ← Finset.prod_mul_distrib]
  exact Fintype.prod_sum ..

def boxJet (x : I → R) (j : I → ℕ) (f : Monos D → R) : R :=
  ∑ b, jetRow x j b * f b

theorem boxJet_zero (a : Monos D) (f : Monos D → R) : boxJet 0 (inds a) f = f a := by
  simp [boxJet, jetRow_zero]

theorem boxJet_add (x y : I → R) (j : I → ℕ) (f : Monos D → R) :
    boxJet (x+y) j f = boxJet x j (fun a : Monos D => boxJet y (inds a) f) := by
  simp only [boxJet, jetRow_add, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem boxJet_scale (c : R) (x : I → R) (j : I → ℕ) (f : Monos D → R) :
    boxJet x j (fun b => c ^ (∑ i, inds b i) * f b) =
      c ^ (∑ i, j i) * boxJet (fun i => c * x i) j f := by
  rw [boxJet, boxJet, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← mul_assoc, ← mul_assoc]
  simp only [jetRow, inds, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, pascal_scale]

end

end OAI.NumberTheory.Transcendence.CurvePeriods.Seed

end
end
end

-- OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Interpolation
section

/-!
# Interpolation at the diagonal

Integers on the diagonal of an m-box, with rectangular jets.
With well-separated side lengths D_i, p^m such points will see every
polynomial in the box already at depths only slightly above D_i/p.

This supplies the separation/spanning step in P6 §i9 without an
intersection estimate. We work at an auxiliary small prime p. Reading
one base-p digit at a time, we can distinguish the polynomial in the
first variable mod p from jets at the p residues. The slop in depth
there gives enough p-adic precision to run recursively in the other
variables.

The application is to characteristic zero: `Diagonal.interpolate`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Seed

namespace Diagonal

/-! ## Univariate via all residues -/

section
open Polynomial

private theorem finite_jets {F : Type} [Field F] [Fintype F] (f : F[X])
    (b : ℕ) (small : f.natDegree < Fintype.card F * b)
    (h : ∀ x : F, ∀ j < b, (taylor x f).coeff j = 0) :
    f = 0 := by
  have dvd (x : F) : (X - C x)^b ∣ f := by
    have := map_dvd (taylorAlgHom (-x)) (X_pow_dvd_iff.mpr (h x))
    simpa [taylor_taylor, sub_eq_add_neg] using this
  have prod : (∏ x : F, (X-C x)^b) ∣ f := by
    refine Finset.prod_dvd_of_coprime (fun x _ y _ hxy => ?_) (fun x _ => dvd x)
    exact (pairwise_coprime_X_sub_C Function.injective_id hxy).pow
  by_contra hne
  have large := natDegree_le_of_dvd prod hne
  rw [natDegree_prod_of_monic _ _ (fun x _ => (monic_X_sub_C x).pow b)] at large
  apply small.not_ge
  simpa [natDegree_pow] using large

private theorem digits {p d b : ℕ} (hp : p.Prime) (hd : d ≤ p*b)
    (f : Fin d → ℤ)
    (h : ∀ r : ℕ, r < p → ∀ j < b,
      (p : ℤ) ∣ ∑ i, pascal (r : ℤ) j i.val * f i)
    (i : Fin d) : (p : ℤ) ∣ f i := by
  have : Fact p.Prime := ⟨hp⟩
  let c := Int.castRingHom (ZMod p)
  let g := polyOfCoeffs (c ∘ f)
  have hg : g.natDegree < d := polyOfCoeffs_natDegree _ (by have := i.isLt; omega)
  have eq : g = 0 := by
    apply finite_jets g b
    · rw [ZMod.card]
      exact hg.trans_le hd
    intro x j hj
    have hw : c (∑ i, pascal (x.val : ℤ) j i.val * f i) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (h x.val x.val_lt j hj)
    simp only [map_sum, map_mul, map_pascal, map_natCast, ZMod.natCast_zmod_val] at hw
    rw [pascal_apply _ _ _ hg]
    simpa only [g, polyOfCoeffs_coeff, Function.comp_apply] using hw
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  have hc : g.coeff i = c (f i) := polyOfCoeffs_coeff (c ∘ f) i
  rw [eq, coeff_zero] at hc
  exact hc.symm
end

/-!
## Recursive argument

We prove a quantitative form of injectivity over ℤ (`Bound`). From high
divisibility of the data for a box polynomial f, we must recover at
least one digit (mod p); repeating gives the estimate.

By univariate interpolation mod p on the first variable, it suffices
to detect mod p a slice (a jet in that variable alone at an integer
residue r). For t ≡ r mod p, shift first-coordinate jets from t back
to r; although we do not have the whole derivative list, we have
enough slack to approximate p-adically, and now the slice's
remaining-coordinate jets at these centers t are highly divisible.

On the renormalized box with first variable omitted and translated
and scaled remaining variables, t is a good full set of centers
again, so induction supplies the claim for the slice.
-/
variable {p m : ℕ}

section
variable {D : Fin (m+1) → ℕ}

/-- Jet in the first variable only. -/
private def sliceAt (r : ℤ) (d : ℕ) (f : Monos D → ℤ)
    (a : Monos (fun i => D (Fin.succ i))) : ℤ :=
  ∑ i : Fin (D 0), pascal r d i.val * f (Fin.cons i a)

private theorem jet_sliceAt (r t : ℤ) (d : ℕ) (j : Fin m → ℕ)
    (f : Monos D → ℤ) :
    boxJet (fun _ => t) j (sliceAt r d f) =
      ∑ e : Fin (D 0), pascal (r-t) d e.val *
        boxJet (fun _ => t) (Fin.cons e.val j) f := by
  simp only [boxJet, sliceAt, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs =>
    rw [Finset.sum_comm,
      ← (Fin.consEquiv (fun i => Fin (D i))).sum_comp,
      Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
  rw [show pascal r d i.val = _ from
      (congrArg (fun x => pascal x d i.val) (sub_add_cancel r t).symm).trans
        (pascal_add _ _ d i),
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [jetRow, Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
  ring!
end

variable {D J : Fin m → ℕ}

private def vanish (p : ℕ) (J : Fin m → ℕ) {D : Fin m → ℕ}
    (f : Monos D → ℤ) (n : ℕ) : Prop :=
  ∀ t : ℕ, t < p^m → ∀ j, (∀ i, j i < J i) →
    (p : ℤ)^n ∣ boxJet (fun _ => t) j f

/-- Crude precision loss budget. -/
private def Bound (p : ℕ) (D J : Fin m → ℕ) : Prop :=
  ∀ n (f : Monos D → ℤ), vanish p J f ((∑ i, D i) + n) →
    ∀ a, (p : ℤ)^n ∣ f a

/-- It suffices to detect the input modulo p. -/
private theorem bound_of_one (hp : p.Prime)
    (h : ∀ f : Monos D → ℤ, vanish p J f ((∑ i, D i) + 1) → ∀ a, (p : ℤ) ∣ f a) :
    Bound p D J := by
  have p0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro f hf a
    have hf1 : vanish p J f ((∑ i, D i)+1) :=
      fun t ht j hj => dvd_trans (pow_dvd_pow _ (by omega)) (hf t ht j hj)
    choose g hg using h f hf1
    rw [pow_succ', hg a, mul_dvd_mul_iff_left p0]
    refine ih g ?_ a
    intro t ht j hj
    specialize hf t ht j hj
    have lin : boxJet (fun _ => (t : ℤ)) j f = p * boxJet (fun _ => (t : ℤ)) j g := by
      unfold boxJet
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by rw [hg, mul_left_comm]
    rwa [lin, ← Nat.add_assoc, pow_succ', mul_dvd_mul_iff_left p0] at hf

/-- From the bound, work on a residue class of centers by rescaling. -/
private theorem Bound.on_residue (hp : p.Prime) (h : Bound p D J)
    (r : ℤ) (f : Monos D → ℤ)
    (hf : ∀ u : ℕ, u < p^m → ∀ j, (∀ i, j i < J i) →
      (p : ℤ)^(2*(∑ i, D i)+1) ∣ boxJet (fun _ => (p : ℤ)*u + r) j f)
    (a : Monos D) : (p : ℤ) ∣ f a := by
  let g (b : Monos D) :=
    (p : ℤ)^(∑ i, inds b i) * boxJet (fun _ => r) (inds b) f
  have vg : vanish p J g ((∑ i, D i) + ((∑ i, D i)+1)) := by
    intro u hu j hj
    unfold g
    rw [boxJet_scale, ← boxJet_add, ← Nat.add_assoc, ← two_mul]
    exact dvd_mul_of_dvd_right (hf u hu j hj) _
  have v (b : Monos D) : (p : ℤ) ∣ boxJet (fun _ => r) (inds b) f := by
    have le : (∑ i, inds b i) ≤ ∑ i, D i :=
      Finset.sum_le_sum fun i _ => (b i).isLt.le
    have p0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    apply (mul_dvd_mul_iff_left (pow_ne_zero (∑ i, inds b i) p0)).mp
    rw [← pow_succ]
    exact dvd_trans (pow_dvd_pow _ (Nat.succ_le_succ le)) (h _ _ vg b)
  rw [← boxJet_zero a f, ← neg_add_cancel (fun _ => r), boxJet_add]
  exact Finset.dvd_sum fun b _ => dvd_mul_of_dvd_right (v b) _

/-- Separate lengths: after depth b in this coordinate,
we have room for the precision loss when scaling the others. -/
def Room (p : ℕ) (D J : Fin m → ℕ) : Prop :=
  ∀ i, ∃ b : ℕ, D i ≤ p*b ∧
    b + 2 * (∑ j, if i < j then D j else 0) ≤ min (J i) (D i)

private theorem Room.tail {D J : Fin (m+1) → ℕ}
    (h : Room p D J) :
    Room p (fun i => D i.succ) (fun i => J i.succ) := by
  intro i
  simpa [Fin.sum_univ_succ] using h i.succ

private theorem bound (hp : p.Prime) (room : Room p D J) : Bound p D J := by
  induction m with
  | zero =>
    intro n f hf a
    have h := hf 0 (by simp) (inds a) (by intro i; exact Fin.elim0 i)
    simpa only [Nat.cast_zero, ← Pi.zero_def, boxJet_zero, Finset.univ_eq_empty,
      Finset.sum_empty, zero_add] using h
  | succ m ih =>
    obtain ⟨b, cover, loss⟩ := room 0
    simp [Fin.sum_univ_succ] at loss
    apply bound_of_one hp
    intro f hf a
    obtain ⟨⟨i,a'⟩, rfl⟩ := (Fin.consEquiv (fun k => Fin (D k))).surjective a
    refine digits hp cover (fun x => f (Fin.cons x a')) ?_ i
    intro r hr d hd
    change (p : ℤ) ∣ sliceAt r d f a'
    apply (ih room.tail).on_residue hp r
    intro u hu j hj
    rw [jet_sliceAt]
    apply Finset.dvd_sum
    intro e _
    by_cases low : e.val < J 0
    · -- Low jets known at the nearby center.
      have ht : p*u+r < p^(m+1) := calc
        _ < p*u+p := Nat.add_lt_add_left hr _
        _ ≤ _ := by rw [← Nat.mul_succ, pow_succ']; exact Nat.mul_le_mul_left _ hu
      have ok : ∀ k : Fin (m+1), Fin.cons (α := fun _ => ℕ) e.val j k < J k := by
        intro k
        cases k using Fin.cases with
        | zero => simpa using low
        | succ k => simpa using hj k
      have near := hf _ ht _ ok
      rw [Nat.cast_add, Nat.cast_mul, Fin.sum_univ_succ] at near
      exact dvd_mul_of_dvd_right (dvd_trans (pow_dvd_pow _ (by omega)) near) _
    · -- For high ones we can afford the shift error.
      refine dvd_mul_of_dvd_left ?_ _
      rw [pascal, show (r:ℤ)-(p*u+r) = p*(-(u:ℤ)) by ring, mul_pow]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _

end Diagonal

/-! ## Interpolation over ℂ -/
section
variable {I S R : Type} [Fintype I] (D J : I → ℕ)

def jetMatrix [CommSemiring R] (center : S → I → R) :
    Matrix (S × Monos J) (Monos D) R :=
  Matrix.of fun w => jetRow (center w.1) (inds w.2)

variable [DecidableEq I]

def Reads (center : S → I → ℂ) : Prop :=
  Function.Injective (jetMatrix D J center).mulVec

theorem Reads.decoder [Fintype S] {D J : I → ℕ} {center : S → I → ℂ}
    (h : Reads D J center) :
    ∃ dec : Monos D → S × Monos J → ℂ, ∀ a b : Monos D,
      ∑ w, dec a w * jetRow (center w.1) (inds w.2) b = if a = b then 1 else 0 := by
  classical
  let A := jetMatrix D J center
  have hinj : Function.Injective (Matrix.toLin' A) := h
  obtain ⟨g,hg⟩ := (Matrix.toLin' A).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hinj)
  let B := LinearMap.toMatrix' g
  have he : B * A = 1 := by
    apply Matrix.toLin'.injective
    simpa [Matrix.toLin'_mul, B]
  exact ⟨fun a w => B a w, fun a b => by
    simpa [Matrix.mul_apply, A, jetMatrix, Matrix.one_apply]
      using congrArg (fun M => M a b) he⟩

end

namespace Diagonal

variable {p m : ℕ} {D J : Fin m → ℕ}

private theorem diagonal (hp : p.Prime) (room : Room p D J) :
    Reads D J (fun (t : Fin (p^m)) _ => (t.val : ℂ)) := by
  let A := jetMatrix D J (fun (t : Fin (p^m)) _ => (t.val : ℤ))
  have int : Function.Injective A.mulVec := by
    apply (injective_iff_map_eq_zero A.mulVecLin).mpr
    intro f hf
    funext a
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (f a).natAbs hp.one_lt
    have dvd : (p : ℤ)^n ∣ f a := by
      refine bound hp room n f ?_ a
      intro t ht j hj
      rw [show boxJet (fun _ => (t : ℤ)) j f = 0 from
        congrFun hf (⟨t, ht⟩, fun i => ⟨j i, hj i⟩)]
      exact dvd_zero _
    change f a = 0
    by_contra he
    exact hn.not_ge (by simpa using Int.natAbs_le_of_dvd_ne_zero dvd he)
  rw [Reads, Matrix.mulVec_injective_iff]
  rw [Matrix.mulVec_injective_iff] at int
  convert linearIndependent_algebraMap_comp_iff (S := ℂ) |>.mpr int using 1
  ext a ⟨t,j⟩
  simp only [A, jetMatrix, Matrix.col_apply, Matrix.of_apply, Function.comp_apply, map_jetRow]
  simp [Function.comp_def]

/-- If the centers include the first p^m naturals on the diagonal, then
jets determine every polynomial in the box, given separation and depth. -/
theorem interpolate (hp : p.Prime) (room : Room p D J)
    {S : Type} (center : S → Fin m → ℂ)
    (hc : ∀ t : ℕ, t < p^m → ∃ s, center s = fun _ => (t : ℂ)) :
    Reads D J center := by
  intro f g he
  apply diagonal hp room
  funext w
  obtain ⟨s, hs⟩ := hc w.1.val w.1.isLt
  have hs' : boxJet (center s) (inds w.2) f = boxJet (center s) (inds w.2) g :=
    congrFun he (s, w.2)
  rw [hs] at hs'
  exact hs'

end Diagonal

theorem isOpen_reads {I S : Type} [Fintype I] [DecidableEq I] [Fintype S]
    (D J : I → ℕ) :
    IsOpen {center : S → I → ℂ | Reads D J center} := by
  simp only [Reads, Matrix.mulVec_injective_iff]
  have cont : Continuous (fun center : S → I → ℂ => (jetMatrix D J center).col) := by
    refine continuous_pi fun a => continuous_pi fun w => ?_
    simp only [Matrix.col_apply, jetMatrix, Matrix.of_apply, jetRow, pascal]
    fun_prop
  have h : IsOpen {f : Monos D → (S × Monos J → ℂ) | LinearIndependent ℂ f} :=
    isOpen_setOfPred_linearIndependent
  exact h.preimage cont

section

variable {I S : Type} [Fintype I] [DecidableEq I] [Fintype S] {D J : I → ℕ}
  {center : S → I → ℂ}

theorem Reads.row (h : Reads D J center) (f : Monos D → ℂ) :
    ∃ c : S × Monos J → ℂ, ∀ b : Monos D,
      ∑ w, c w * jetRow (center w.1) (inds w.2) b = f b := by
  obtain ⟨dec, hd⟩ := h.decoder
  refine ⟨fun w => ∑ a, f a * dec a w, fun b => ?_⟩
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hd]
  simp

/-- Express any translated differential operator of specified orders
using the list of centers & jets that interpolates. -/
theorem Reads.expand_op (h : Reads D J center) (x : I → ℂ) (a : I → ℕ) :
    ∃ c : S × Monos J → ℂ, ∀ (b k : I → ℕ) (u : Monos D),
      ∏ i, op (x i) (a i) (b i) (k i) (u i).val =
      ∑ w, c w * ∏ i, op (center w.1 i) (w.2 i).val (b i) (k i) (u i).val := by
  obtain ⟨c,hc⟩ := h.row (jetRow x a)
  refine ⟨c, fun b k u => ?_⟩
  let v : Monos D := fun i =>
    ⟨(u i).val - (k i - b i), lt_of_le_of_lt (Nat.sub_le ..) (u i).isLt⟩
  simp only [op_flat, Finset.prod_mul_distrib]
  change _ * jetRow x a v = _
  rw [← hc, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

end

end OAI.NumberTheory.Transcendence.CurvePeriods.Seed

end
end
end
