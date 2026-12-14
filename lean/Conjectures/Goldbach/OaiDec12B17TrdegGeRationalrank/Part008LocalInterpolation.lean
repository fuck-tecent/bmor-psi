import Conjectures.Goldbach.OaiDec12B06PolynomialApproximation.Part005RootGrid
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part063Samples
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Projections
import Conjectures.Goldbach.OaiDec12B19Schanuel.Part048SumTransfer
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Laurent.MatrixHeight
section

/-!
# Heights of Laurent polynomial matrices

We evaluate Laurent polynomial matrices on the unit torus at each place
and bound their operator norms. These bounds are stable under tensor
products and shifts by Laurent monomials. The averaged height uses the
same majorant construction as for univariate polynomial matrices.

This file adapts `OAI.NumberTheory.Transcendence.Schanuel.MatrixHeight.Basic`
to Laurent polynomials in finitely many variables.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel
open OAI.NumberTheory.Transcendence.Schanuel
open AddMonoidAlgebra Places
open scoped Matrix Matrix.Norms.L2Operator Kronecker

/-- Laurent polynomials with complex coefficients in variables indexed by `I`. -/
abbrev Laurent (I : Type) := AddMonoidAlgebra ℂ (I → ℤ)

namespace Laurent

variable {I : Type} [Fintype I]

/-- The Laurent monomial with exponent vector `a` evaluated at `z`. -/
def powz (z : I → ℂˣ) (a : I → ℤ) : ℂˣ := ∏ i, z i ^ a i

lemma powz_zero (z : I → ℂˣ) : powz z 0 = 1 := by simp [powz]

lemma powz_add (z : I → ℂˣ) (a b : I → ℤ) : powz z (a + b) = powz z a * powz z b := by
  simp [powz, zpow_add, Finset.prod_mul_distrib]

lemma powz_mul (z y : I → ℂˣ) (a : I → ℤ) : powz (z * y) a = powz z a * powz y a := by
  simp [powz, mul_zpow, Finset.prod_mul_distrib]

lemma powz_single [DecidableEq I] (z : I → ℂˣ) (i : I) (m : ℤ) :
    powz z (Pi.single i m) = z i ^ m := by
  simp [powz, Pi.single_apply, apply_ite]

lemma map_powz (σ : ℂ →+* ℂ) (z : I → ℂˣ) (a : I → ℤ) :
    σ (powz z a) = powz (fun i => Units.map σ.toMonoidHom (z i)) a :=
  congrArg Units.val (show Units.map σ.toMonoidHom (powz z a) =
      powz (fun i => Units.map σ.toMonoidHom (z i)) a from by simp [powz])

lemma abv_powz (v : AbsoluteValue ℂ ℝ) (z : I → ℂˣ) (a : I → ℤ) :
    v (powz z a) = ∏ i, v (z i) ^ a i := by
  simp [powz]

lemma abv_powz_one (v : AbsoluteValue ℂ ℝ) {z : I → ℂˣ} (h : ∀ i, v (z i) = 1)
    (a : I → ℤ) : v (powz z a) = 1 := by simp [abv_powz, h]

lemma log_abv_powz (v : AbsoluteValue ℂ ℝ) (z : I → ℂˣ) (a : I → ℤ) :
    Real.log (v (powz z a)) = ∑ i, (a i : ℝ) * Real.log (v (z i)) := by
  rw [abv_powz, Real.log_prod (by intro i _; exact zpow_ne_zero _ (v.pos (z i).ne_zero).ne')]
  simp [Real.log_zpow]

/-- Evaluate a Laurent polynomial after applying the coefficient embedding. -/
def eval (σ : ℂ →+* ℂ) (z : I → ℂˣ) : Laurent I →+* ℂ :=
  liftNCRingHom σ
    { toFun := fun a => (powz z a.toAdd : ℂ)
      map_one' := by simp [powz_zero]
      map_mul' := by simp [powz_add] }
    (fun _ _ => Commute.all _ _)

lemma eval_single (σ : ℂ →+* ℂ) (z : I → ℂˣ) (a : I → ℤ) (c : ℂ) :
    eval σ z (single a c) = σ c * powz z a := by
  simp [eval]

lemma eval_eq_sum (σ : ℂ →+* ℂ) (z : I → ℂˣ) (f : Laurent I) {s : Finset (I → ℤ)}
    (hs : f.coeff.support ⊆ s) :
    eval σ z f = ∑ a ∈ s, (powz z a : ℂ) * σ (f.coeff a) := by
  have : eval σ z f = ∑ a ∈ f.coeff.support, σ (f.coeff a) * (powz z a : ℂ) := rfl
  rw [this]
  simp_rw [mul_comm _ ((powz z _ : ℂ))]
  exact Finset.sum_subset hs fun a _ ha => by simp [Finsupp.notMem_support_iff.mp ha]

lemma map_eval (σ τ : ℂ →+* ℂ) (z : I → ℂˣ) (f : Laurent I) :
    σ (eval τ z f) = eval (σ.comp τ) (fun i => Units.map σ.toMonoidHom (z i)) f := by
  rw [eval_eq_sum _ _ _ (Finset.Subset.refl _), eval_eq_sum _ _ _ (Finset.Subset.refl _)]
  simp [map_powz]

abbrev C : ℂ →+* Laurent I := singleZeroRingHom

lemma eval_C (σ : ℂ →+* ℂ) (z : I → ℂˣ) (c : ℂ) :
    eval σ z (C c) = σ c := by
  simp [C, eval_single, powz_zero]

section

variable {X Y U V : Type}

/-- Coefficient matrix. -/
def coeffMat (A : Matrix X Y (Laurent I)) (a : I → ℤ) : Matrix X Y ℂ :=
  A.map (fun f => f.coeff a)

variable (σ : ℂ →+* ℂ) (z : I → ℂˣ)

/-- Evaluate each entry of a Laurent matrix after applying the coefficient embedding. -/
def run (A : Matrix X Y (Laurent I)) : Matrix X Y ℂ :=
  A.map (eval σ z)

lemma run_zero : run σ z (0 : Matrix X Y (Laurent I)) = 0 :=
  Matrix.map_zero _ (map_zero _)
lemma run_one [DecidableEq X] : run σ z (1 : Matrix X X (Laurent I)) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

variable (A B : Matrix X Y (Laurent I))

lemma run_apply (i j) : run σ z A i j = eval σ z (A i j) := rfl

lemma run_add : run σ z (A+B) = run σ z A + run σ z B :=
  Matrix.map_add _ (map_add _) _ _
lemma run_sub : run σ z (A-B) = run σ z A - run σ z B :=
  Matrix.map_sub _ (map_sub _) _ _
lemma run_neg : run σ z (-A) = -run σ z A :=
  Matrix.map_neg _ (map_neg _) _
lemma run_sum {j : Type*} (s : Finset j) (f : j → Matrix X Y (Laurent I)) :
    run σ z (∑ i ∈ s, f i) = ∑ i ∈ s, run σ z (f i) := by
  ext; simp only [run, Matrix.sum_apply, Matrix.map_apply, map_sum]

lemma run_mul [Fintype Y] (D : Matrix Y V (Laurent I)) :
    run σ z (A * D) = run σ z A * run σ z D :=
  Matrix.map_mul
lemma run_smul (r : Laurent I) : run σ z (r • A) = eval σ z r • run σ z A := by
  ext i j; exact map_mul (eval σ z) _ _
lemma run_kronecker (D : Matrix U V (Laurent I)) :
    run σ z (A ⊗ₖ D) = run σ z A ⊗ₖ run σ z D := by
  ext i j; exact map_mul (eval σ z) _ _
lemma run_submatrix (f : U → X) (g : V → Y) :
    run σ z (A.submatrix f g) = (run σ z A).submatrix f g := rfl

lemma run_eq_sum {s : Finset (I → ℤ)}
    (hs : ∀ i j, (A i j).coeff.support ⊆ s) :
    run σ z A = ∑ a ∈ s, (powz z a : ℂ) • (coeffMat A a).map σ := by
  ext i j
  simp only [run_apply, Matrix.sum_apply, Matrix.smul_apply]
  exact eval_eq_sum _ _ _ (hs i j)

lemma run_at_apply :
    run σ (fun i => Units.map σ.toMonoidHom (z i)) A =
      (run (.id ℂ) z A).map σ := by
  ext; exact (map_eval σ (.id ℂ) z _).symm

lemma run_map_C (T : Matrix X Y ℂ) :
    run σ z (T.map C) = T.map σ := by
  ext; exact eval_C _ _ _

end

variable {X Y U V : Type}
variable [Fintype X] [Fintype Y] [DecidableEq Y]
variable [Fintype U] [Fintype V] [DecidableEq V]

/-- A uniform local operator height bound over the unit torus. -/
def Pays (v : Place) (b : ℝ) (A : Matrix X Y (Laurent I)) : Prop :=
  ∀ z : I → ℂˣ, (∀ i, v.abv (z i) = 1) → MatrixHeight.LocalBound v b (run (.id ℂ) z A)

/-- An averaged majorant for the local operator heights. -/
def Paid (μ : Law) (b : ℝ) (A : Matrix X Y (Laurent I)) : Prop :=
  MatrixHeight.MeanMajorant μ b (fun v c => Pays v c A)

variable {μ : Law} {v : Place} {b c : ℝ} {A B : Matrix X Y (Laurent I)}

namespace Pays

lemma mono (h : Pays v b A) (bc : b ≤ c) : Pays v c A :=
  fun z hz => (h z hz).mono bc

lemma zero : Pays v b (0 : Matrix X Y (Laurent I)) := by
  intro z _
  rw [run_zero]
  exact .zero

lemma one : Pays v 0 (1 : Matrix Y Y (Laurent I)) := by
  intro z _
  rw [run_one]
  exact .one

lemma neg (h : Pays v b A) : Pays v b (-A) := by
  intro z hz
  rw [run_neg]
  exact (h z hz).neg

lemma submatrix {f : U → X} {g : V → Y}
    (h : Pays v b A) (hf : Function.Injective f) (hg : Function.Injective g) :
    Pays v b (A.submatrix f g) :=
  fun z hz => (h z hz).submatrix hf hg

lemma add (h : Pays v b A) (k : Pays v b B) : Pays v (v.a + b) (A+B) := by
  intro z hz
  rw [run_add]
  exact (h z hz).add (k z hz)

lemma sub (h : Pays v b A) (k : Pays v b B) : Pays v (v.a + b) (A-B) :=
  sub_eq_add_neg A B ▸ h.add k.neg

lemma mul {D : Matrix Y V (Laurent I)} (h : Pays v b A) (k : Pays v c D) :
    Pays v (b+c) (A * D) := by
  intro z hz
  rw [run_mul]
  exact (h z hz).mul (k z hz)

lemma kronecker {D : Matrix U V (Laurent I)} (h : Pays v b A) (k : Pays v c D) :
    Pays v (b+c) (A ⊗ₖ D) := by
  intro z hz
  rw [run_kronecker]
  exact (h z hz).kronecker (k z hz)

lemma shift (h : Pays v b A) (a : I → ℤ) : Pays v b ((single a 1 : Laurent I) • A) := by
  intro z hz
  rw [run_smul, eval_single, map_one, one_mul]
  rw [← zero_add b]
  exact (h z hz).smul (by simp [abv_powz_one v.abv hz])

lemma map_C {T : Matrix X Y ℂ} (h : MatrixHeight.LocalBound v b T) :
    Pays v b (T.map (C (I := I))) := by
  intro z _
  rw [run_map_C]
  exact h

end Pays

namespace Paid

lemma nonneg (h : Paid μ b A) : 0 ≤ b := MatrixHeight.MeanMajorant.nonneg h

lemma mono (h : Paid μ b A) (bc : b ≤ c) : Paid μ c A :=
  MatrixHeight.MeanMajorant.mono h bc

lemma zero : Paid μ 0 (0 : Matrix X Y (Laurent I)) :=
  MatrixHeight.MeanMajorant.zero fun _ => Pays.zero

lemma one : Paid μ 0 (1 : Matrix Y Y (Laurent I)) :=
  MatrixHeight.MeanMajorant.zero fun _ => Pays.one

lemma neg (h : Paid μ b A) : Paid μ b (-A) :=
  MatrixHeight.MeanMajorant.imp h fun _ _ p => p.neg

lemma submatrix {f : U → X} {g : V → Y}
    (h : Paid μ b A) (hf : Function.Injective f) (hg : Function.Injective g) :
    Paid μ b (A.submatrix f g) :=
  MatrixHeight.MeanMajorant.imp h fun _ _ p => p.submatrix hf hg

lemma add (h : Paid μ b A) (k : Paid μ c B) :
    Paid μ (1+(b+c)) (A+B) :=
  MatrixHeight.MeanMajorant.plus h k fun _ _ _ p q hp hq => (p.mono hp).add (q.mono hq)

lemma sub (h : Paid μ b A) (k : Paid μ c B) :
    Paid μ (1+(b+c)) (A-B) :=
  sub_eq_add_neg A B ▸ h.add k.neg

lemma mul {D : Matrix Y V (Laurent I)} (h : Paid μ b A) (k : Paid μ c D) :
    Paid μ (b+c) (A * D) :=
  MatrixHeight.MeanMajorant.add h k fun _ _ _ p q => p.mul q

lemma kronecker {D : Matrix U V (Laurent I)} (h : Paid μ b A) (k : Paid μ c D) :
    Paid μ (b+c) (A ⊗ₖ D) :=
  MatrixHeight.MeanMajorant.add h k fun _ _ _ p q => p.kronecker q

lemma shift (h : Paid μ b A) (a : I → ℤ) : Paid μ b ((single a 1 : Laurent I) • A) :=
  MatrixHeight.MeanMajorant.imp h fun _ _ p => p.shift a

lemma map_C {T : Matrix X Y ℂ} (h : MatrixHeight.MeanBound μ b T) :
    Paid μ b (T.map (C (I := I))) :=
  MatrixHeight.MeanMajorant.imp h fun _ _ p => Pays.map_C p

end Paid

section Polynomial

variable [DecidableEq I]

/-- Insert ordinary polynomial as a single-variable Laurent polynomial. -/
def poly (i : I) : Polynomial ℂ →+* Laurent I :=
  Polynomial.eval₂RingHom C (single (Pi.single i 1) 1)

lemma eval_poly (σ : ℂ →+* ℂ) (z : I → ℂˣ) (i : I) (f : Polynomial ℂ) :
    eval σ z (poly i f) = f.eval₂ σ (z i) := by
  have e : (eval σ z).comp C = σ := by ext; exact eval_C _ _ _
  simp [poly, Polynomial.hom_eval₂, e, eval_single, powz_single]

lemma Pays.poly {T : Matrix X Y (Polynomial ℂ)} {d : ℕ}
    (h : MatrixHeight.LocalPolyBound v d b T) (i : I) : Pays v b (T.map (poly i)) := by
  intro z hz
  convert h.eval _ (hz i).le using 1
  ext
  exact (eval_poly _ _ _ _).trans Polynomial.eval₂_id

lemma Paid.poly {T : Matrix X Y (Polynomial ℂ)} {d : ℕ}
    (h : MatrixHeight.MeanPolyBound μ d b T) (i : I) : Paid μ b (T.map (poly i)) :=
  MatrixHeight.MeanMajorant.imp h fun _ _ p => Pays.poly p i

end Polynomial

open scoped Classical in
/-- Symmetric exponent box. -/
def box (I : Type) [Fintype I] (d : ℕ) : Finset (I → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(d:ℤ)) (d:ℤ)

lemma mem_box {a : I → ℤ} {d : ℕ} : a ∈ box I d ↔ ∀ i, (a i).natAbs ≤ d := by
  simp [box]
  exact forall_congr' fun i => by omega

lemma card_box (I : Type) [Fintype I] (d : ℕ) :
    (box I d).card = (2*d + 1) ^ Fintype.card I := by
  simp [box, Fintype.card_piFinset]
  congr 1
  omega

lemma prod_support_in_box {ι : Type*} {f : ι → Laurent I} {s : Finset ι} {d : ℕ}
    (h : ∀ i ∈ s, (f i).coeff.support ⊆ box I d) :
    (∏ i ∈ s, f i).coeff.support ⊆ box I (s.card * d) := by
  intro a ha
  rw [mem_box]
  intro j
  have cp := sup_support_coeff_finsetProd_le (degb := fun a => (a j).natAbs)
    (by simp) (fun _ _ => Int.natAbs_add_le ..) s f
  apply (Finset.le_sup (f := fun a => (a j).natAbs) ha).trans (cp.trans ?_)
  calc
    _ ≤ ∑ _i ∈ s, d := Finset.sum_le_sum fun i hi =>
      Finset.sup_le fun _ ha => mem_box.mp (h i hi ha) j
    _ = _ := by simp

lemma exists_box_family {ι : Type*} [Finite ι] (f : ι → Laurent I) :
    ∃ d : ℕ, ∀ i, (f i).coeff.support ⊆ box I d := by
  let _ := Fintype.ofFinite ι
  refine ⟨Finset.univ.sup fun i => (f i).coeff.support.sup fun a =>
    Finset.univ.sup fun j => (a j).natAbs, fun i a ha => mem_box.mpr fun j => ?_⟩
  exact Finset.le_sup_of_le (Finset.mem_univ i) (Finset.le_sup_of_le ha
    (Finset.le_sup (f := fun j => (a j).natAbs) (Finset.mem_univ j)))

lemma box_mono {d e : ℕ} (h : d ≤ e) : box I d ⊆ box I e :=
  fun _ hx => mem_box.mpr fun i => (mem_box.mp hx i).trans h

end Laurent
end OAI.NumberTheory.Transcendence.PadicSchanuel

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Laurent.Fourier
section

/-!
# Fourier interpolation of Laurent coefficients

For Laurent exponents in the box of radius `d`, sample a torus grid of
roots of unity of order `2 * d + 1` or `2 * d + 2`. At a finite place, at
least one of these orders is a local unit. Fourier inversion bounds each
coefficient matrix by the same operator norm bound as the evaluations.

This file adapts the interpolation in
`OAI.NumberTheory.Transcendence.Schanuel.MatrixHeight.Coefficients`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Laurent
open OAI.NumberTheory.Transcendence.Schanuel
open AddMonoidAlgebra Places
open scoped Matrix Matrix.Norms.L2Operator Kronecker

variable {I : Type} [Fintype I]

variable {d m : ℕ} {ζ : ℂˣ}

/-- Orthogonality in one coordinate. -/
private lemma orth₁ {α : ℤ} (hm : α.natAbs < m) (ha : α ≠ 0)
    (hz : IsPrimitiveRoot (ζ : ℂ) m) :
    ∑ j : Fin m, ((ζ : ℂ) ^ (j : ℕ)) ^ α = 0 := by
  have e (j : ℕ) : ((ζ : ℂ) ^ j) ^ α = ((ζ : ℂ) ^ α) ^ j := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  have he : (ζ : ℂ) ^ α ≠ 1 := by
    intro h
    have : m ∣ α.natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr ((hz.zpow_eq_one_iff_dvd α).mp h)
    exact (Nat.not_lt.mpr (Nat.le_of_dvd (by omega) this)) hm
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range, geom_sum_eq he, ← e, hz.pow_eq_one, one_zpow,
    sub_self, zero_div]

private def phase (ζ : ℂˣ) (j : I → Fin m) (i : I) : ℂˣ := ζ ^ (j i : ℕ)

private lemma orth [DecidableEq I] (hm : 2*d < m) (hz : IsPrimitiveRoot (ζ : ℂ) m)
    {a b : I → ℤ} (ha : a ∈ box I d) (hb : b ∈ box I d) (hne : b ≠ a) :
    ∑ j : I → Fin m, (powz (phase ζ j) (-a + b) : ℂ) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  simp only [powz, phase, Units.coe_prod, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val]
  rw [← Fintype.prod_sum (fun i (j : Fin m) => ((ζ : ℂ) ^ (j : ℕ)) ^ ((-a+b) i))]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  refine orth₁ (α := (-a+b) i) ?_ ?_ hz
  · have := mem_box.mp ha i
    have := mem_box.mp hb i
    simp only [Pi.add_apply, Pi.neg_apply]
    omega
  · simp only [Pi.add_apply, Pi.neg_apply]
    omega

private lemma inversion [DecidableEq I] (hm : 2*d < m) (hz : IsPrimitiveRoot (ζ : ℂ) m)
    {a : I → ℤ} (ha : a ∈ box I d) (σ : ℂ →+* ℂ) (z : I → ℂˣ)
    {f : Laurent I} (hf : f.coeff.support ⊆ box I d) :
    ∑ j : I → Fin m, (powz (phase ζ j) (-a) : ℂ) * eval σ (z * phase ζ j) f =
      Fintype.card (I → Fin m) * (powz z a * σ (f.coeff a)) := by
  calc
    _ = ∑ j : I → Fin m, ∑ b ∈ box I d,
        (powz (phase ζ j) (-a + b) : ℂ) * (powz z b * σ (f.coeff b)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eval_eq_sum _ _ _ hf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [powz_mul, powz_add]
      simp only [Units.val_mul]
      ring
    _ = _ := by
      rw [Finset.sum_comm, Finset.sum_eq_single_of_mem a ha]
      · simp [powz_zero]
      · intro b hb hne
        rw [← Finset.sum_mul, orth hm hz ha hb hne, zero_mul]

/-- One of the two successive grid orders has absolute value at least one. -/
private lemma grid (v : Place) (d : ℕ) :
    ∃ m : ℕ, 2*d < m ∧ m ≤ 2*d+2 ∧ 1 ≤ v.abv m := by
  cases v with
  | arch σ =>
    refine ⟨2*d+1, by omega, by omega, ?_⟩
    rw [Place.abv_arch, map_natCast, Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos (2*d)
  | fin w =>
    have h := w.nonarch (((2*d+1+1 : ℕ) : ℂ)) (-((2*d+1 : ℕ) : ℂ))
    rw [AbsoluteValue.map_neg, ← sub_eq_add_neg, Nat.cast_succ, add_sub_cancel_left, map_one, ← Nat.cast_succ, le_max_iff] at h

    simp only [Place.abv_fin]
    rcases h with h | h <;> exact ⟨_, by omega, by omega, h⟩

private lemma abv_card (v : Place) (N : ℕ) (hN : 0 < N) (hm : 1 ≤ v.abv N) :
    Real.exp (Real.log N * v.a) ≤ v.abv N := by
  cases v with
  | arch σ =>
    rw [Place.a_arch, mul_one, Real.exp_log (by positivity),
      Place.abv_arch, map_natCast, Complex.norm_natCast]
  | fin w =>
    simpa only [Place.a_fin, mul_zero, Real.exp_zero] using hm

/-- A grid of unit multipliers with bounded interpolation weights.
Sampling at the multiples of `z` recovers each coefficient times the
corresponding Laurent monomial at `z`. -/
structure InterpolationGrid (v : Place) (I : Type) [Fintype I] (d : ℕ) where
  J : Type
  [fin : Fintype J]
  [ne : Nonempty J]
  card : Fintype.card J ≤ (2*d+2) ^ Fintype.card I
  u : J → I → ℂˣ
  unit : ∀ j i, v.abv (u j i) = 1
  w : (I → ℤ) → J → ℂ
  bound : ∀ a j, v.abv (w a j) ≤ Real.exp (-(Real.log (Fintype.card J) * v.a))
  extract {a : I → ℤ} (ha : a ∈ box I d) (σ : ℂ →+* ℂ) (z : I → ℂˣ)
      {f : Laurent I} (hf : f.coeff.support ⊆ box I d) :
    (powz z a : ℂ) * σ (f.coeff a) = ∑ j, w a j * eval σ (z * u j) f

instance fieldbpd65p0 : OAI.projectionType (@InterpolationGrid.fin) := @InterpolationGrid.fin
instance fieldbpd65p1 : OAI.projectionType (@InterpolationGrid.ne) := @InterpolationGrid.ne

lemma exists_interpolationGrid (v : Place) (I : Type) [Fintype I] (d : ℕ) :
    Nonempty (InterpolationGrid v I d) := by
  classical
  obtain ⟨m, hm, hi, hv⟩ := grid v d
  have : NeZero m := ⟨by omega⟩
  obtain ⟨q,hq⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ m
  let ζ : ℂˣ := (hq.isUnit (NeZero.ne _)).unit
  have hz : IsPrimitiveRoot (ζ : ℂ) m := hq
  have hz1 : v.abv (ζ : ℂ) = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (v.abv.nonneg _) (NeZero.ne m),
      ← map_pow, hz.pow_eq_one, map_one]
  have unit (j : I → Fin m) (i : I) : v.abv (phase ζ j i) = 1 := by
    simp [phase, hz1]
  let N := Fintype.card (I → Fin m)
  have hN : 0 < N := Fintype.card_pos
  refine ⟨{
    J := I → Fin m
    card := by simpa using Nat.pow_le_pow_left hi (Fintype.card I)
    u := phase ζ
    unit := unit
    w := fun a j => (N : ℂ)⁻¹ * powz (phase ζ j) (-a)
    bound := ?_
    extract := ?_
  }⟩
  · intro a j
    rw [map_mul, abv_powz_one v.abv (unit j), mul_one, map_inv₀, Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) ?_
    refine abv_card _ _ hN ?_
    simp
    exact one_le_pow₀ hv
  · intro a ha σ z f hf
    simp_rw [mul_assoc ((N : ℂ)⁻¹), ← Finset.mul_sum, inversion hm hz ha _ _ hf]
    exact (inv_mul_cancel_left₀ (show (N : ℂ) ≠ 0 from by exact_mod_cast hN.ne') _).symm

variable {v : Place} {X Y : Type} {A : Matrix X Y (Laurent I)}

lemma InterpolationGrid.w_le_one (n : InterpolationGrid v I d) (a : I → ℤ) (j : n.J) :
    v.abv (n.w a j) ≤ 1 := by
  refine (n.bound a j).trans (Real.exp_le_one_iff.mpr ?_)
  exact neg_nonpos.mpr (mul_nonneg
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := n.J))) v.a_nonneg)

lemma InterpolationGrid.extract_matrix (n : InterpolationGrid v I d) {a : I → ℤ} (ha : a ∈ box I d)
    (σ : ℂ →+* ℂ) (z : I → ℂˣ) (hA : ∀ i j, (A i j).coeff.support ⊆ box I d) :
    (powz z a : ℂ) • (coeffMat A a).map σ =
      ∑ j, n.w a j • run σ (z * n.u j) A := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply]
  exact n.extract ha σ z (hA i j)

variable [Fintype X] [Fintype Y] [DecidableEq Y] {b : ℝ}

/-- A unit-torus operator height bound applies to every coefficient matrix. -/
lemma Pays.coeff (h : Pays v b A) (a : I → ℤ) :
    MatrixHeight.LocalBound v b (coeffMat A a) := by
  obtain ⟨d,hd⟩ := exists_box_family (fun e : X × Y => A e.1 e.2)
  by_cases ha : a ∈ box I d
  swap
  · have he : coeffMat A a = 0 := by
      ext i j
      exact Finsupp.notMem_support_iff.mp (fun h => ha (hd (i,j) h))
    rw [he]
    exact .zero
  obtain ⟨n⟩ := exists_interpolationGrid v I d
  have e := n.extract_matrix ha (.id _) 1 (A := A) (fun i j => hd (i,j))
  have e' : coeffMat A a = ∑ j, n.w a j • run (.id _) (n.u j) A := by
    simpa [powz] using e
  rw [e']
  simpa using MatrixHeight.LocalBound.sum (s := Finset.univ) fun j _ =>
    (h (n.u j) (n.unit j)).smul (n.bound a j)

lemma Paid.coeff {μ : Law} (h : Paid μ b A) (a : I → ℤ) :
    MatrixHeight.MeanBound μ b (coeffMat A a) :=
  MatrixHeight.MeanMajorant.imp h fun _ _ p => p.coeff a

lemma exists_paid (μ : Law) (A : Matrix X Y (Laurent I)) : ∃ b, Paid μ b A := by
  classical
  induction A using Matrix.induction_on' with
  | h_zero => exact ⟨_, .zero⟩
  | h_add _ _ h k => exact ⟨_, h.choose_spec.add k.choose_spec⟩
  | h_std_basis i j f =>
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => rw [Matrix.single_zero]; exact ⟨_, .zero⟩
    | add _ _ h k =>
      rw [Matrix.single_add]
      exact ⟨_, h.choose_spec.add k.choose_spec⟩
    | single a c =>
      have t : MatrixHeight.MeanBound μ 0 (Matrix.single i j 1) := by
        refine MatrixHeight.MeanMajorant.zero fun v => ?_
        cases v
        · rw [MatrixHeight.LocalBound, Matrix.map_single, Matrix.l2_opNorm_single]
          simp
        · intro i' j'
          simp only [Matrix.single, Matrix.of_apply]
          split <;> simp
      have h := (Paid.map_C (t.smul c)).shift a
      rw [Matrix.smul_single, smul_eq_mul, mul_one, Matrix.map_single,
        Matrix.smul_single, smul_eq_mul, show C (I := I) c = single 0 c from rfl,
        single_mul_single, add_zero a, one_mul] at h
      exact ⟨_, h⟩

variable {s : Finset (I → ℤ)} {r : ℝ} {z : I → ℂˣ}

/-- An evaluation bound from coefficient height bounds. The support size
contributes at archimedean places. -/
lemma pays_run (hs : ∀ i j, (A i j).coeff.support ⊆ s)
    (σ : ℂ →+* ℂ)
    (h : ∀ a ∈ s, MatrixHeight.LocalBound v b ((coeffMat A a).map σ))
    (hz : ∀ a ∈ s, v.abv (powz z a) ≤ Real.exp r) :
    MatrixHeight.LocalBound v (Real.log s.card * v.a + (r+b)) (run σ z A) := by
  rw [run_eq_sum _ _ _ hs]
  exact MatrixHeight.LocalBound.sum fun a ha => (h a ha).smul (hz a ha)

lemma Pays.of_coeff (hs : ∀ i j, (A i j).coeff.support ⊆ s)
    (h : ∀ a ∈ s, MatrixHeight.LocalBound v b (coeffMat A a)) :
    Pays v (Real.log s.card * v.a + b) A := by
  intro z hz
  have h' : ∀ a ∈ s, v.abv (powz z a) ≤ Real.exp 0 := fun _ _ => by
    rw [abv_powz_one v.abv hz, Real.exp_zero]
  simpa only [zero_add] using pays_run hs (.id _) h h'

lemma Pays.run_arch {σ : Arch}
    (h : Pays (.arch σ) b A) (hs : ∀ i j, (A i j).coeff.support ⊆ s)
    (hz : ∀ a ∈ s, ‖(powz z a : ℂ)‖ ≤ Real.exp r) :
    ‖run σ.toAlgHom.toRingHom z A‖ ≤ Real.exp (Real.log s.card + (r+b)) := by
  have heval := pays_run (v := .arch 1) hs σ.toAlgHom.toRingHom
    (fun a _ => (show MatrixHeight.LocalBound (.arch σ) b (coeffMat A a) from h.coeff a)) hz
  rw [Place.a_arch, mul_one] at heval
  exact heval

lemma Pays.run_fin {v w : FinitePlace}
    (h : Pays (.fin v) b A) (hs : ∀ i j, (A i j).coeff.support ⊆ s)
    (σ : ℂ →+* ℂ) (hσ : ∀ x, w.abv (σ x) = v.abv x)
    (hz : ∀ a ∈ s, w.abv (powz z a) ≤ Real.exp r) :
    ∀ i j, w.abv (run σ z A i j) ≤ Real.exp (r+b) := by
  have hp (a : I → ℤ) (_ : a ∈ s) :
      MatrixHeight.LocalBound (.fin w) b ((coeffMat A a).map σ) := by
    intro i j
    rw [Matrix.map_apply, hσ]
    exact h.coeff a i j
  have heval := pays_run hs σ hp hz
  rw [Place.a_fin, mul_zero, zero_add] at heval
  exact heval

end OAI.NumberTheory.Transcendence.PadicSchanuel.Laurent

end
end
end

-- OAI.NumberTheory.Transcendence.PadicSchanuel.Laurent.LocalInterpolation
section

/-!
# Finite-place interpolation of Laurent coefficients

Choose an infinite sequence of roots of unity with distinct reductions at
the given finite place. A product of free ultrafilters along the coordinate
axes ensures that each member set contains a grid of nodes of any prescribed
size. Tensor-product Lagrange interpolation on these grids recovers Laurent
coefficients with weights of absolute value at most one.

The interpolation uses the Vandermonde bounds and the roots-of-unity
coefficient formula from the shared polynomial development.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Laurent
open OAI.NumberTheory.Transcendence.Schanuel Places Filter

variable (v : FinitePlace)

noncomputable section

section Sequence
open Polynomial

private lemma abv_tor {x : ℂˣ} (hx : IsOfFinOrder x) : v.abv x = 1 := by
  obtain ⟨n,hn,hx⟩ := isOfFinOrder_iff_pow_eq_one.mp hx
  rw [← pow_eq_one_iff_of_nonneg (v.abv.nonneg _) hn.ne', ← map_pow,
    ← Units.val_pow_eq_pow_val, hx]
  exact map_one _

/-- Every monic polynomial has absolute value at least one at some root of unity. -/
private lemma monic_torsion {p : Polynomial ℂ} (hp : p.Monic) :
    ∃ x : ℂˣ, IsOfFinOrder x ∧ 1 ≤ v.abv (p.eval x) := by
  obtain ⟨n,hn,hv⟩ : ∃ n, p.natDegree < n ∧ 1 ≤ v.abv n := by
    by_cases h : 1 ≤ v.abv (p.natDegree + 1)
    · exact ⟨_, Nat.lt_succ_self _, by simp [h]⟩
    refine ⟨p.natDegree + 1 + 1, by omega, ?_⟩
    have hlt : v.abv ((p.natDegree : ℂ) + 1) < v.abv 1 := by
      rw [map_one]
      exact lt_of_not_ge h
    rw [Nat.cast_succ, Nat.cast_succ, v.nonarch.add_eq_right_of_lt v.abv.map_neg hlt, map_one]
  have : NeZero n := ⟨by omega⟩
  let _ := Fintype.ofFinite (rootsOfUnity n ℂ)
  have e := Polynomial.sum_roots_extract hn hn
  rw [coeff_natDegree, hp.leadingCoeff, smul_eq_mul, mul_one,
    ← Nat.card_eq_fintype_card, Complex.card_rootsOfUnity] at e
  rw [← e] at hv
  obtain ⟨x, _, hx⟩ := (Finset.le_sup'_iff _).mp
    (hv.trans (v.nonarch.apply_sum_le_sup Finset.univ_nonempty))
  have ht : IsOfFinOrder x.val :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n, NeZero.pos _, x.property⟩
  exact ⟨x.val, ht, by simpa [abv_tor v ht] using hx⟩

private lemma sequence :
    ∃ x : ℕ → ℂˣ, (∀ n, IsOfFinOrder (x n)) ∧
      Pairwise (fun i j => 1 ≤ v.abv ((x i : ℂ) - x j)) := by
  classical
  let r (x y : ℂˣ) := 1 ≤ v.abv ((x : ℂ) - y)
  have : Std.Symm r := ⟨fun x y h => by
    dsimp [r]
    rwa [← neg_sub, AbsoluteValue.map_neg]⟩
  refine exists_seq_of_forall_finset_exists' _ r fun s hs => ?_
  obtain ⟨y,ht,hy⟩ := monic_torsion v (monic_prod_X_sub_C Units.val s)
  rw [eval_prod, map_prod] at hy
  simp only [eval_sub, eval_X, Polynomial.eval_C] at hy
  refine ⟨y, ht, fun x hx => ?_⟩
  rw [← Finset.mul_prod_erase _ _ hx] at hy
  dsimp [r]
  rw [← neg_sub, AbsoluteValue.map_neg]
  refine hy.trans (mul_le_of_le_one_right (v.abv.nonneg _) ?_)
  refine Finset.prod_le_one₀ (fun _ _ => v.abv.nonneg _) fun z hz => ?_
  rw [sub_eq_add_neg]
  refine (v.nonarch ..).trans ?_
  simp [abv_tor v ht, abv_tor v (hs z (Finset.mem_of_mem_erase hz))]

end Sequence

variable {I : Type}

/-- Iterate one free ultrafilter per coordinate so that each member set
contains a grid of any prescribed size on the selected axes. -/
private lemma gridUF (s : Finset I) :
    ∃ F : Ultrafilter (I → ℕ), ∀ m : ℕ,
      ∀ P : (I → ℕ) → Prop, (∀ᶠ v in F, P v) →
      ∃ z : I → Fin m → ℕ,
        (∀ i ∈ s, Function.Injective (z i)) ∧
        ∀ j : I → Fin m, P (fun i => z i (j i)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    refine ⟨pure (fun _ => 0), fun _ _ h => ⟨fun _ _ => 0, by simp, fun _ => h⟩⟩
  | insert i s _ ih =>
    obtain ⟨F,hF⟩ := ih
    let put (b : ℕ) (x : I → ℕ) (i' : I) := if i' = i then b else x i'
    refine ⟨(hyperfilter ℕ).bind (fun b => F.map (put b)), fun m P h => ?_⟩
    let a := {b | ∀ᶠ x in F, P (put b x)}
    have ai : a.Infinite := fun hf => hf.notMem_hyperfilter h
    let z (k : Fin m) := (ai.natEmbedding a k).val
    have zi : Function.Injective z :=
      Subtype.val_injective.comp ((ai.natEmbedding a).injective.comp Fin.val_injective)
    have zg : ∀ᶠ x in F, ∀ k, P (put (z k) x) := eventually_all.mpr fun k =>
      (ai.natEmbedding a k).property
    obtain ⟨y,yi,yg⟩ := hF m _ zg
    refine ⟨fun i' => if i' = i then z else y i', ?_, ?_⟩
    · intro i' hi'
      dsimp only
      split
      · exact zi
      · rename_i hne
        exact yi i' ((Finset.mem_insert.mp hi').resolve_left hne)
    · intro j
      convert yg j (j i) using 1
      funext i'
      by_cases e : i' = i <;> simp [put,e]

section Axis
variable {d : ℕ}

private abbrev Degree (d : ℕ) := Fin (2*d+1)

private def index (d : ℕ) (a : ℤ) : Degree d :=
  ⟨min (d+a).toNat (2*d), by omega⟩

private lemma index_val {a : ℤ} (ha : a.natAbs ≤ d) :
    ((index d a).val : ℤ) = d+a := by
  unfold index
  simp only
  omega

private def Distinct (x : Degree d → ℂˣ) : Prop :=
  Pairwise (fun j k => 1 ≤ v.abv ((x j : ℂ) - x k))

private def lag (x : Degree d → ℂˣ) (a : ℤ) (j : Degree d) : ℂ :=
  Grid.lagrange (2*d+1) (fun j => (x j : ℂ)) (index d a) j * (x j : ℂ) ^ d

private lemma lag_bound {x : Degree d → ℂˣ} (hx : Distinct v x)
    (hu : ∀ j, v.abv (x j) = 1) (a : ℤ) (j : Degree d) :
    v.abv (lag x a j) ≤ 1 := by
  have h (x y : ℂ) : v.abv (x - y) ≤ 1 * max (v.abv x) (v.abv y) := by
    simpa [sub_eq_add_neg] using v.nonarch x (-y)
  unfold lag
  rw [map_mul, map_pow, hu, one_pow, mul_one]
  simpa using Grid.abv_lagrange_le_exp h (C := 0) (h := 0) (b := 0)
    (z := fun j => (x j : ℂ)) (by simp) le_rfl (by simp [hu])
    (fun _ _ h => by simpa using hx h) (index d a) j

private lemma lag_dot {x : Degree d → ℂˣ} (hx : Distinct v x)
    {a b : ℤ} (ha : a.natAbs ≤ d) (hb : b.natAbs ≤ d) :
    ∑ j, lag x a j * (x j : ℂ) ^ b = if a = b then 1 else 0 := by
  have hi : Function.Injective (fun j => (x j : ℂ)) := by
    intro j k e
    dsimp only at e
    by_contra h
    exact (not_le.mpr zero_lt_one) (by simpa [e] using hx h : (1 : ℝ) ≤ 0)
  have e : index d a = index d b ↔ a = b := by
    rw [Fin.ext_iff, ← Int.natCast_inj, index_val ha, index_val hb, add_right_inj]
  calc
    _ = (Grid.lagrange (2*d+1) (fun j => (x j : ℂ)) *
          Grid.vander (2*d+1) (fun j => (x j : ℂ))) (index d a) (index d b) := by
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [lag, mul_assoc, Grid.vander_apply, ← zpow_natCast, ← zpow_natCast, index_val hb,
        zpow_add₀ (x j).ne_zero]
    _ = _ := by
      rw [Grid.lagrange_mul_vander_of_le ((Fintype.card_fin _).ge) hi,
        Matrix.one_apply, if_congr e rfl rfl]

end Axis

section Tensor
variable {d : ℕ}

private def tuple (x : I → Degree d → ℂˣ) (j : I → Degree d) (i : I) : ℂˣ := x i (j i)

variable [Fintype I]

private def weight (x : I → Degree d → ℂˣ) (a : I → ℤ) (j : I → Degree d) : ℂ :=
  ∏ i, lag (x i) (a i) (j i)

variable [DecidableEq I] {x : I → Degree d → ℂˣ}

private lemma weight_dot (hx : ∀ i, Distinct v (x i))
    {a b : I → ℤ} (ha : a ∈ box I d) (hb : b ∈ box I d) :
    ∑ j, weight x a j * powz (tuple x j) b = if a = b then 1 else 0 := by
  simp only [weight, tuple, powz, Units.coe_prod, Units.val_zpow_eq_zpow_val,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i j => lag (x i) (a i) j * (x i j : ℂ) ^ b i)]
  simp_rw [lag_dot v (hx _) (mem_box.mp ha _) (mem_box.mp hb _)]
  by_cases e : a = b
  · simp [e]
  · rw [ite_eq_right e]
    obtain ⟨i,h⟩ := Function.ne_iff.mp e
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right h)

private def tensorInterpolationGrid (hx : ∀ i, Distinct v (x i)) (hu : ∀ i j, v.abv (x i j) = 1) :
    InterpolationGrid (.fin v) I d where
  J := I → Degree d
  card := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_left (by omega) _
  u := tuple x
  unit := fun _ i => hu i _
  w := weight x
  bound _ _ := by
    rw [Place.abv_fin, Place.a_fin, mul_zero, neg_zero, Real.exp_zero, weight, map_prod]
    exact Finset.prod_le_one₀ (fun _ _ => v.abv.nonneg _) fun i _ =>
      lag_bound v (hx i) (hu i) _ _
  extract {a} ha σ z {f} hf := by
    symm
    calc
      _ = ∑ j, ∑ b ∈ box I d, (weight x a j * powz (tuple x j) b) *
            ((powz z b : ℂ) * σ (f.coeff b)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [eval_eq_sum _ _ _ hf, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [powz_mul, Units.val_mul]
        ring
      _ = _ := by
        rw [Finset.sum_comm, Finset.sum_eq_single_of_mem a ha]
        · rw [← Finset.sum_mul, weight_dot v hx ha ha, ite_eq_left rfl, one_mul]
        · intro b hb hne
          rw [← Finset.sum_mul, weight_dot v hx ha hb, ite_eq_right (Ne.symm hne), zero_mul]

end Tensor

/-- Every member of the ultrafilter contains interpolation nodes of any box degree. -/
theorem exists_interpolationUltrafilter (v : FinitePlace) (I : Type) [Fintype I] :
    ∃ F : Ultrafilter (I → ℂˣ),
      (∀ᶠ z in F.toFilter, ∀ i, IsOfFinOrder (z i)) ∧
      (∀ᶠ z in F.toFilter, ∀ i, v.abv (z i) = 1) ∧
      ∀ (d : ℕ) {s : Set (I → ℂˣ)}, s ∈ F → ∃ n : InterpolationGrid (.fin v) I d, ∀ j, n.u j ∈ s := by
  classical
  obtain ⟨x,xt,xs⟩ := sequence v
  obtain ⟨F,hF⟩ := gridUF (I := I) Finset.univ
  refine ⟨F.map (fun z i => x (z i)), ?_, ?_, ?_⟩
  · change ∀ᶠ z in F.toFilter, ∀ i, IsOfFinOrder (x (z i))
    exact Eventually.of_forall fun _ _ => xt _
  · change ∀ᶠ z in F.toFilter, ∀ i, v.abv (x (z i)) = 1
    exact Eventually.of_forall fun _ _ => abv_tor v (xt _)
  · intro d s hs
    obtain ⟨y,yi,yg⟩ := hF (2*d+1) (fun z => (fun i => x (z i)) ∈ s) hs
    have h (i) : Distinct v (d := d) (x ∘ y i) :=
      fun _ _ h => xs ((yi i (Finset.mem_univ _)).ne h)
    exact ⟨tensorInterpolationGrid v h (fun _ _ => abv_tor v (xt _)), yg⟩

end
end OAI.NumberTheory.Transcendence.PadicSchanuel.Laurent

end
