import Mathlib
import Conjectures.Erdos.ProgressionsPort.G0042
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C059Direct

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.StepDrop.Affine
/-! # Affine pullback for univariate filtered groups

The indexing variable is rational. This lets us undo the restriction of
a polynomial factorization to a progression as an exact group identity. -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped BigOperators TensorProduct

namespace Chowla.StepDrop

abbrev wt : Unit → ℕ := fun _ => 1

def lin (a b : ℚ) (_ : Unit) : MvPolynomial Unit ℚ :=
  MvPolynomial.C a + MvPolynomial.C b * MvPolynomial.X ()

theorem lin_weight (a b : ℚ) (i : Unit) : lin a b i ∈ weightedSupportLE wt (wt i) :=
  Submodule.add_mem _ (weightedSupportLE_C _ _ _)
    (weightedSupportLE_mul (weightedSupportLE_C _ 0 _) (weightedSupportLE_X _ ()))

theorem lin_comp (a b c d : ℚ) (i : Unit) :
    MvPolynomial.aeval (R := ℚ) (lin c d) (lin a b i) = lin (a+b*c) (b*d) i := by
  simp only [lin, map_add, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
  change MvPolynomial.C a + MvPolynomial.C b *
    (MvPolynomial.C c + MvPolynomial.C d * MvPolynomial.X ()) = _
  ring

variable {M : Type*} [LieRing M] [LieAlgebra ℚ M] {s : ℕ}

abbrev PolyGroup (F : NilpotentLieFiltration M s) :=
  (F.adaptedPolynomialFiltration wt).Group

variable (F : NilpotentLieFiltration M s)

def pull (a b : ℚ) : PolyGroup F →* PolyGroup F :=
  (F.polynomialOrbitCoordinates wt).toMonoidHom.comp
    ((F.polynomialOrbitSubstitute (w := wt) (v := wt) (lin a b) (lin_weight a b)).comp
      (F.polynomialOrbitCoordinates wt).symm.toMonoidHom)

@[simp] theorem pull_log (a b : ℚ) (p : PolyGroup F) :
    ((pull F a b p).coord : VectorPolynomial Unit ℚ M) =
      substitute (lin a b) (p.coord : VectorPolynomial Unit ℚ M) := rfl

theorem pull_eval (a : ℤ) (q : ℕ) (p : PolyGroup F) (t : ℤ) :
    F.polynomialOrbitEval wt (fun _ => t)
      ((F.polynomialOrbitCoordinates wt).symm (pull F a q p)) =
    F.polynomialOrbitEval wt (fun _ => a + q * t)
      ((F.polynomialOrbitCoordinates wt).symm p) := by
  apply F.polynomialOrbitSubstitute_eval (w := wt) (v := wt) (lin a q) (lin_weight a q)
  intro i
  simp [lin]

theorem pull_comp (a b c d : ℚ) (p : PolyGroup F) :
    pull F c d (pull F a b p) = pull F (a+b*c) (b*d) p := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  change substitute (lin c d) (substitute (lin a b) p.coord.val) = _
  rw [substitute_comp]
  simp only [lin_comp]
  rfl

@[simp] theorem pull_zero_one (p : PolyGroup F) : pull F 0 1 p = p := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  have hlin : lin 0 1 = (fun i => MvPolynomial.X i) := by
    ext i : 1
    cases i
    simp [lin]
  change substitute (lin 0 1) p.coord.val = _
  rw [hlin, substitute_X]

theorem pull_inverse (a b : ℚ) (hb : b ≠ 0) (p : PolyGroup F) :
    pull F (-a / b) b⁻¹ (pull F a b p) = p := by
  have ha : a + b * (-a / b) = 0 := by field_simp; ring
  rw [pull_comp, ha, mul_inv_cancel₀ hb, pull_zero_one]

theorem pull_factorization (a b : ℚ) (hb : b ≠ 0)
    (x y z p : PolyGroup F) (h : x*y*z = pull F a b p) :
    pull F (-a / b) b⁻¹ x * pull F (-a / b) b⁻¹ y * pull F (-a / b) b⁻¹ z = p := by
  rw [← map_mul, ← map_mul, h, pull_inverse F a b hb]

theorem pull_mem (a b : ℚ) (p : PolyGroup F) (S : Submodule ℚ M)
    (hp : ∀ α, coefficients (p.coord : VectorPolynomial Unit ℚ M) α ∈ S) :
    ∀ α, coefficients ((pull F a b p).coord : VectorPolynomial Unit ℚ M) α ∈ S := by
  intro α
  rw [pull_log, coefficients_substitute]
  exact S.sum_mem (fun β _ => S.smul_mem _ (hp β))

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.LinCoeff
/-! # Exact coefficients of the inverse progression pullback -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped BigOperators

namespace Chowla.StepDrop

theorem unit_single (α : Unit →₀ ℕ) : Finsupp.single () (α ()) = α := by
  apply Finsupp.ext
  intro i
  cases i
  simp

theorem unit_scale (H : ℝ) (α : Unit →₀ ℕ) : monomialScale (fun _ => H) α = H ^ α () := by
  conv_lhs => rw [← unit_single α]
  rw [monomialScale, Finsupp.prod_single_index (by simp)]

open MvPolynomial in
theorem lin_coeff (a b : ℚ) (n : ℕ) (α : Unit →₀ ℕ) :
    ((lin a b ()) ^ n).coeff α = b ^ α () * a ^ (n-α ()) * (n.choose (α ()) : ℚ) := by
  have h (k : ℕ) :
      (((C b * X () : MvPolynomial Unit ℚ)^k * C a ^ (n-k) * (n.choose k : MvPolynomial Unit ℚ))).coeff α =
        (b^k * a^(n-k) * (n.choose k : ℚ)) * (if Finsupp.single () k = α then 1 else 0) := by
    rw [show ((C b * X () : MvPolynomial Unit ℚ)^k * C a ^ (n-k) * (n.choose k : MvPolynomial Unit ℚ)) =
       C (b^k * a^(n-k) * (n.choose k : ℚ)) * X () ^ k by
         rw [mul_pow, map_mul, map_mul, map_pow, map_pow, map_natCast]; ring,
      coeff_C_mul, coeff_X_pow]
  rw [lin, add_comm, add_pow, coeff_sum, Finset.sum_eq_single (α ())]
  · rw [h, ite_eq_left (unit_single α), mul_one]
  · intro k _ hk
    have hn : Finsupp.single () k ≠ α := by
      intro e
      exact hk (by simpa using DFunLike.congr_fun e ())
    rw [h, ite_eq_right hn, mul_zero]
  · intro hn
    have hlt : n < α () := Nat.lt_of_succ_le (le_of_not_gt (mt Finset.mem_range.mpr hn))
    rw [h, Nat.choose_eq_zero_of_lt hlt]
    simp

def backCoeff (a : ℤ) (q n k : ℕ) : ℚ :=
  ((-a : ℚ)^(n-k) * (n.choose k : ℚ)) / (q:ℚ)^n

theorem inv_lin_coeff (a : ℤ) (q n : ℕ) (α : Unit →₀ ℕ) :
    ((lin (-(a:ℚ)/q) (q:ℚ)⁻¹ ()) ^ n).coeff α = backCoeff a q n (α ()) := by
  rw [lin_coeff,backCoeff]
  by_cases hk : α () ≤ n
  · rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, ← inv_pow]
    conv_rhs => rhs; rw [← Nat.add_sub_of_le hk, pow_add]
    ring
  · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]
    simp

variable {M : Type*} [LieRing M] [LieAlgebra ℚ M] {s : ℕ}
  (F : NilpotentLieFiltration M s)

theorem back_coefficients (a : ℤ) (q : ℕ) (p : PolyGroup F) (α : Unit →₀ ℕ) :
    coefficients ((pull F (-(a:ℚ)/q) (q:ℚ)⁻¹ p).coord : VectorPolynomial Unit ℚ M) α =
    ∑ j : Fin (s+1), backCoeff a q j.val (α ()) •
      coefficients (p.coord : VectorPolynomial Unit ℚ M) (Finsupp.single () j.val) := by
  rw [pull_log]
  have hp : DegreeLE wt s (p.coord : VectorPolynomial Unit ℚ M) :=
    ((F.polynomialOrbitCoordinates wt).symm p).degreeLE
  conv_lhs => rw [Chowla.OrbitNet.univariate_sum _ hp]
  simp only [map_sum, Finsupp.finsetSum_apply, coefficients_substitute_monomial,
    ← MvPolynomial.X_pow_eq_monomial, map_pow, MvPolynomial.aeval_X, inv_lin_coeff]

theorem back_integer (a : ℤ) (q n k s : ℕ) (hq : 0 < q) (hn : n ≤ s) :
    (q:ℝ)^s * (backCoeff a q n k : ℝ) =
      (((q:ℤ)^(s-n) * (-a)^(n-k) * (n.choose k : ℤ) : ℤ) : ℝ) := by
  unfold backCoeff
  push_cast
  conv_lhs => lhs; rw [← Nat.sub_add_cancel hn, pow_add]
  have hq' : (q:ℝ) ≠ 0 := by positivity
  field_simp

theorem back_estimate (a : ℤ) (q n k s : ℕ) (hq : 0 < q) (hn : n ≤ s)
    (H B M v : ℝ) (hH : 0 < H) (hB : 1 ≤ B) (hM : 0 ≤ M)
    (ha : |(a:ℝ)| ≤ B*H) (hv : |v| ≤ M / H^n) :
    |(backCoeff a q n k : ℝ) * v| ≤ ((B * 2)^s * M) / H^k := by
  have hB0 : 0 < B := by linarith
  by_cases hk : k ≤ n
  · have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
    have hb : |(backCoeff a q n k : ℝ)| ≤ H^(n-k) * (B*2)^s := by
      unfold backCoeff
      push_cast
      rw [abs_div, abs_mul, abs_pow, abs_neg, Nat.abs_cast, abs_pow, Nat.abs_cast]
      refine le_trans (div_le_self (by positivity) (one_le_pow₀ hq')) ?_
      calc
        _ ≤ (B*H)^(n-k) * (2:ℝ)^n := by
          apply mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ha _) _ (by positivity) (by positivity)
          exact_mod_cast Nat.choose_le_two_pow n k
        _ = H^(n-k) * (B^(n-k) * (2:ℝ)^n) := by rw [mul_pow]; ring
        _ ≤ H^(n-k) * (B*2)^s := by
          rw [mul_pow]
          gcongr <;> first | omega | norm_num
    rw [abs_mul]
    refine (mul_le_mul hb hv (abs_nonneg _) (by positivity)).trans ?_
    have hpow : H^n = H^(n-k)*H^k := by rw [← pow_add, Nat.sub_add_cancel hk]
    rw [hpow]
    exact le_of_eq (by field_simp)
  · have hzero : backCoeff a q n k = 0 := by
      unfold backCoeff
      rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hk)]
      simp
    rw [hzero, Rat.cast_zero, zero_mul, abs_zero]
    positivity

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Statement
/-! # The univariate central-direction subgroup criterion -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

/-- A spanning list in the original rational basis. Repetitions and
zero entries permit a fixed length even when the rank drops. -/
def Small (K : LieSubalgebra ℚ L) (p : ℝ) : Prop :=
  ∃ v : Fin d → L, Submodule.span ℚ (Set.range v) = K.toSubmodule ∧
    ∀ i j, rationalLogHeight (D.basis.repr (v i) j) ≤ p

/-- The middle polynomial is valued in the realification of K. -/
def Inside (K : LieSubalgebra ℚ L) (b : PolyGroup D.filtration.realification) : Prop :=
  ∀ α, coefficients (b.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L)) α ∈
    realificationLieSubalgebra K

/-- Uniform slow and rational costs with an exact identity before evaluating. -/
def Split (g : PolyGroup D.filtration.realification) (K : LieSubalgebra ℚ L) (H p : ℝ) :
    Prop :=
  ∃ (E b R : PolyGroup D.filtration.realification) (m : ℕ),
    E*b*R = g ∧
    D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) E ∧
    0 < m ∧ (m:ℝ) ≤ Real.exp p ∧ D.filtration.PolynomialRationalGrid D.basis wt m R ∧
    Inside D K b

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

/-- The subgroup cannot contain any central translation for which the
observable is an eigenfunction with nontrivial eigenvalue. -/
def Avoids (T : D.Niltest wt) (K : LieSubalgebra ℚ L) : Prop :=
  ∀ z : D.RealGroup, z.coord ∈ realificationLieSubalgebra K → (∀ x, Commute z x) →
    ∀ u : ℂ, (∀ x, T.observable (z • x) = u * T.observable x) → u = 1

abbrev traj (T : D.Niltest wt) : PolyGroup D.filtration.realification :=
  D.filtration.realification.polynomialOrbitCoordinates wt T.orbit

def Conclusion (T : D.Niltest wt) (H p : ℝ) : Prop :=
  ∃ K : LieSubalgebra ℚ L, Small D K p ∧ Avoids D T K ∧ Split D (traj D T) K H p

def Bias (T : D.Niltest wt) (a : ℤ) (q n : ℕ) (p : ℝ) : Prop :=
  Real.exp (-p) ≤ ‖𝔼 i ∈ Finset.range n, T.eval (fun _ => a + (q:ℤ) * i)‖

universe u

/-- Existence statement in degree s with a uniform exponent C. The
dimension, basis heights, stride, translation and density may all vary. -/
def Criterion (s C : ℕ) : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ),
    (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) →
    ∀ (T : D.Niltest wt) (a : ℤ) (q n : ℕ) (p H : ℝ),
    1 ≤ p → T.ComplexityLE p → Real.exp ((p+C)^C) ≤ H →
    |(a:ℝ)| ≤ Real.exp p*H → 0 < q → (q:ℝ) ≤ Real.exp p →
    Real.exp (-p)*H ≤ n → (n:ℝ) ≤ Real.exp p*H → Bias D T a q n p →
    Conclusion D T H ((p+C)^C)

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.PullBound
/-! # Grid denominators and slow factors on a progression -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

variable {L ι : Type*} [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
  (F : NilpotentLieFiltration L s) (e : Module.Basis ι ℚ L)

theorem back_grid (a : ℤ) (q : ℕ) (hq : 0 < q) (m : ℕ)
    (p : PolyGroup F.realification) (hp : F.PolynomialRationalGrid e wt m p) :
    F.PolynomialRationalGrid e wt (q^s*m)
      (pull F.realification (-(a:ℚ)/q) (q:ℚ)⁻¹ p) := by
  obtain ⟨z,hz⟩ := hp
  refine ⟨fun t => ∑ j : Fin (s+1), (q:ℤ)^(s-j.val)*(-a)^(j.val-t.1 ())*
    (j.val.choose (t.1 ()) : ℤ) * z (Finsupp.single () j.val,t.2), ?_⟩
  funext t
  simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, back_coefficients,
    map_sum, Finsupp.finsetSum_apply, map_rat_smul, Finsupp.smul_apply, Rat.smul_def,
    Int.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h := congrFun hz (Finsupp.single () j.val,t.2)
  simp only [Pi.smul_apply,smul_eq_mul] at h
  rw [Int.cast_mul, h, ← back_integer a q j.val (t.1 ()) s hq (Nat.le_of_lt_succ j.isLt)]
  ring

theorem back_slow (a : ℤ) (q : ℕ) (hq : 0 < q)
    (H B M : ℝ) (hH : 0 < H) (hB : 1 ≤ B) (hM : 0 ≤ M)
    (ha : |(a:ℝ)| ≤ B*H) (p : PolyGroup F.realification)
    (hp : F.PolynomialSlowBound e wt (fun _ => H) M p) :
    F.PolynomialSlowBound e wt (fun _ => H) ((s+1:ℝ) * ((B*2)^s * M))
      (pull F.realification (-(a:ℚ)/q) (q:ℚ)⁻¹ p) := by
  intro α i
  simp only [unit_scale, back_coefficients, map_sum, Finsupp.finsetSum_apply,
    map_rat_smul, Finsupp.smul_apply, Rat.smul_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin (s+1), ((B*2)^s*M) / H^(α ()) := by
      apply Finset.sum_le_sum
      intro j _
      apply back_estimate a q j.val (α ()) s hq (Nat.le_of_lt_succ j.isLt) H B M _ hH hB hM ha
      simpa only [unit_scale, Finsupp.single_eq_same] using hp (Finsupp.single () j.val) i
    _ = _ := by simp [mul_div_assoc]

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Transport
/-! # Polynomial transport across a rational filtered diagram

The linear coefficient transport agrees with the group homomorphism
whenever the rational map preserves brackets. The section of a quotient
only needs to be linear. -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup OAI.Erdos3.VectorPolynomial
open scoped TensorProduct

namespace Chowla.StepDrop

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t : ℕ} (F : NilpotentLieFiltration L s) (G : NilpotentLieFiltration M t)

def Filtered (A : L →ₗ[ℚ] M) : Prop := ∀ j, ∀ x ∈ F.layer j, A x ∈ G.layer j

theorem Filtered.baseChange {A : L →ₗ[ℚ] M} (h : Filtered F G A) :
    ∀ j, ∀ x ∈ F.realification.layer j, A.baseChange ℝ x ∈ G.realification.layer j := by
  intro j
  change (F.layer j).baseChange ℝ ≤ ((G.layer j).baseChange ℝ).comap (A.baseChange ℝ)
  rw [← realification_comap]
  exact Submodule.baseChange_mono ℝ (show F.layer j ≤ (G.layer j).comap A from fun _ hx => h j _ hx)

def transport (A : L →ₗ[ℚ] M) (hA : Filtered F G A) (g : PolyGroup F.realification) :
    PolyGroup G.realification :=
  ⟨⟨VectorPolynomial.map ((A.baseChange ℝ).restrictScalars ℚ)
    (g.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L)), by
      intro α
      rw [coefficients_map]
      exact hA.baseChange F G _ _ (g.coord.property α)⟩⟩

theorem transport_coeff (A : L →ₗ[ℚ] M) (hA : Filtered F G A) (g : PolyGroup F.realification)
    (α : Unit →₀ ℕ) :
    coefficients ((transport F G A hA g).coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] M)) α =
      A.baseChange ℝ (coefficients (g.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L)) α) := by
  change coefficients (VectorPolynomial.map ((A.baseChange ℝ).restrictScalars ℚ)
    (g.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L))) α = _
  rw [coefficients_map]
  rfl

def push (φ : L →ₗ⁅ℚ⁆ M) (hφ : Filtered F G φ.toLinearMap) :
    PolyGroup F.realification →* PolyGroup G.realification :=
  mapOfSteps
    (hL := (F.realification.adaptedPolynomialFiltration wt).lowerCentralSeries_eq_bot)
    (hM := (G.realification.adaptedPolynomialFiltration wt).lowerCentralSeries_eq_bot)
    (F.realification.filteredPolynomialMap G.realification
      (realLieHomToRat (realificationLieHom φ)) (hφ.baseChange F G) wt)

theorem push_eq (φ : L →ₗ⁅ℚ⁆ M) (hφ : Filtered F G φ.toLinearMap) (g : PolyGroup F.realification) :
    push F G φ hφ g = transport F G φ.toLinearMap hφ g := rfl

theorem push_coeff (φ : L →ₗ⁅ℚ⁆ M) (hφ : Filtered F G φ.toLinearMap)
    (g : PolyGroup F.realification) (α : Unit →₀ ℕ) :
    coefficients ((push F G φ hφ g).coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] M)) α =
      realificationLieHom φ (coefficients (g.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L)) α) :=
  transport_coeff F G φ.toLinearMap hφ g α

theorem push_section (φ : L →ₗ⁅ℚ⁆ M) (hφ : Filtered F G φ.toLinearMap)
    (B : M →ₗ[ℚ] L) (hB : Filtered G F B) (hr : Function.RightInverse B φ)
    (g : PolyGroup G.realification) :
    push F G φ hφ (transport G F B hB g) = g := by
  apply NilpotentLieBCHGroup.ext
  apply Subtype.ext
  apply coefficients.injective
  apply Finsupp.ext
  intro α
  rw [push_coeff, transport_coeff]
  exact linearMap_baseChange_rightInverse φ.toLinearMap B hr _

theorem push_eval (φ : L →ₗ⁅ℚ⁆ M) (hφ : Filtered F G φ.toLinearMap)
    (g : PolyGroup F.realification) (x : Unit → ℤ) :
    G.realification.polynomialOrbitEval wt x
      ((G.realification.polynomialOrbitCoordinates wt).symm (push F G φ hφ g)) =
    realificationMap (hnil := F.lowerCentralSeries_eq_bot) (hM := G.lowerCentralSeries_eq_bot) φ
      (F.realification.polynomialOrbitEval wt x
        ((F.realification.polynomialOrbitCoordinates wt).symm g)) := by
  apply NilpotentLieBCHGroup.ext
  exact VectorPolynomial.eval_map (fun i => (x i : ℚ))
    ((φ.toLinearMap.baseChange ℝ).restrictScalars ℚ) (g.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L))

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Through
/-! # Transport of the central-character obstruction through a rational subgroup and quotient -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct

namespace Chowla.StepDrop

variable {L M N : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [LieRing N] [LieAlgebra ℚ N]

/-- Pull back the quotient subgroup and then embed it in the original space. -/
def through (φ : M →ₗ⁅ℚ⁆ L) (ψ : M →ₗ⁅ℚ⁆ N) (K : LieSubalgebra ℚ N) : LieSubalgebra ℚ L :=
  (K.comap ψ).map φ

theorem real_comap (ψ : M →ₗ⁅ℚ⁆ N) (K : LieSubalgebra ℚ N) :
    realificationLieSubalgebra (K.comap ψ) =
      (realificationLieSubalgebra K).comap (realificationLieHom ψ) := by
  apply LieSubalgebra.toSubmodule_injective
  exact realification_comap K.toSubmodule ψ.toLinearMap

theorem mem_through (φ : M →ₗ⁅ℚ⁆ L) (ψ : M →ₗ⁅ℚ⁆ N) (K : LieSubalgebra ℚ N) (x : ℝ ⊗[ℚ] L) :
    x ∈ realificationLieSubalgebra (through φ ψ K) ↔
      ∃ y : ℝ ⊗[ℚ] M, realificationLieHom ψ y ∈ realificationLieSubalgebra K ∧
        realificationLieHom φ y = x := by
  rw [through, realificationLieSubalgebra_map, real_comap]
  rfl

variable {s t r d f : ℕ} (D : RationalFilteredNilmanifold L s d)
  (E : NilpotentLieFiltration M t) (Q : RationalFilteredNilmanifold N r f)

abbrev groupMap (φ : M →ₗ⁅ℚ⁆ L) : E.realification.Group →* D.RealGroup :=
  realificationMap (hnil := E.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot) φ

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] N)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] N)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] N)] [T2Space (ℝ ⊗[ℚ] N)]

theorem avoids_through (φ : M →ₗ⁅ℚ⁆ L) (ψ : M →ₗ⁅ℚ⁆ N)
    (hφ : Function.Injective (realificationLieHom φ))
    (hψ : Function.Surjective (realificationLieHom ψ))
    (T : D.Niltest wt) (S : Q.Niltest wt) (a b : D.RealGroup)
    (hobs : ∀ x : E.realification.Group,
      S.observable (QuotientGroup.mk (groupMap Q E ψ x)) =
      T.observable (QuotientGroup.mk (a * groupMap D E φ x * b)))
    (K : LieSubalgebra ℚ N) (hK : Avoids Q S K) :
    Avoids D T (through φ ψ K) := by
  have hinj : Function.Injective (groupMap D E φ) := fun _ _ h =>
    NilpotentLieBCHGroup.ext (hφ (congrArg (fun y : D.RealGroup => y.coord) h))
  have hsurj : Function.Surjective (groupMap Q E ψ) := by
    intro x
    obtain ⟨y,hy⟩ := hψ x.coord
    exact ⟨⟨y⟩, NilpotentLieBCHGroup.ext hy⟩
  intro z hz hcent c hc
  obtain ⟨y,hy,hyz⟩ := (mem_through φ ψ K z.coord).mp hz
  let w : E.realification.Group := ⟨y⟩
  have hw : groupMap D E φ w = z := NilpotentLieBCHGroup.ext hyz
  have hcomm (x : E.realification.Group) : Commute w x := by
    show w*x = x*w
    apply hinj
    rw [map_mul, map_mul, hw, (hcent _).eq]
  refine hK (groupMap Q E ψ w) hy ?_ c ?_
  · intro x
    obtain ⟨v,rfl⟩ := hsurj x
    exact (hcomm v).map _
  · intro x
    obtain ⟨v,rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨v,rfl⟩ := hsurj v
    change S.observable (QuotientGroup.mk (groupMap Q E ψ w * groupMap Q E ψ v)) = _
    rw [← map_mul, hobs, hobs, map_mul, hw, ← mul_assoc, (hcent a).eq.symm,
      mul_assoc z a, mul_assoc z]
    exact hc (QuotientGroup.mk (a * groupMap D E φ v * b))

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Progression
/-! # Transport the subgroup criterion from intervals to progressions -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

theorem growth {a : ℕ} (ha : 2 ≤ a) {p : ℝ} (hp : 0 ≤ p) : p ≤ (p+a)^a := by
  have ha' : 2 ≤ (a:ℝ) := by exact_mod_cast ha
  exact (le_add_of_nonneg_right (Nat.cast_nonneg a)).trans
    (le_self_pow₀ (by linarith) (by omega))

theorem compose (a b : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p → ((p+a)^a+b)^b ≤ (p+C)^C := by
  obtain ⟨C,hC,h⟩ := exists_natPolynomial_eval_budget
    (((Polynomial.X + Polynomial.C a)^a + Polynomial.C b)^b)
  refine ⟨C,hC,fun p hp => ?_⟩
  simpa [Polynomial.eval₂_pow] using h p hp

theorem affine_budget (s c : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 0 ≤ p →
      (s+1:ℝ) * ((p+c)^c+2) ≤ (p+C)^C := by
  obtain ⟨C,hC,h⟩ := exists_natPolynomial_eval_budget
    ((Polynomial.C s + 1) * ((Polynomial.X + Polynomial.C c)^c + 2))
  refine ⟨C,hC,fun p hp => ?_⟩
  simpa [Polynomial.eval₂_pow] using h p hp

theorem affine_slow_cost (s : ℕ) (p : ℝ) :
    (s+1:ℝ) * ((Real.exp p * 2)^s * Real.exp p) ≤
      Real.exp ((s+1:ℝ)*(p+2)) := by
  calc
    _ ≤ Real.exp s * ((Real.exp p * Real.exp 1)^s * Real.exp p) := by
      have h₁ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      have hs := Real.add_one_le_exp s
      gcongr
    _ = Real.exp (s + (s*(p+1) + p)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_add]
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

theorem Small.mono {K : LieSubalgebra ℚ L} {p r : ℝ}
    (h : Small D K p) (hpr : p ≤ r) : Small D K r := by
  obtain ⟨v,hv,hh⟩ := h
  exact ⟨v,hv,fun i j => (hh i j).trans hpr⟩

theorem Split.mono {g : PolyGroup D.filtration.realification} {K : LieSubalgebra ℚ L}
    {p r H : ℝ} (h : Split D g K H p) (hH : 0 < H) (hpr : p ≤ r) : Split D g K H r := by
  obtain ⟨E,b,R,m,he,hE,hm,hm',hR,hb⟩ := h
  have hr := Real.exp_le_exp.mpr hpr
  exact ⟨E,b,R,m,he,D.filtration.polynomialSlowBound_mono D.basis wt (fun _ => H)
    (fun _ => hH) hr E hE, hm, hm'.trans hr, hR, hb⟩

theorem Split.back {g : PolyGroup D.filtration.realification} {K : LieSubalgebra ℚ L}
    {p H : ℝ} (hp : 0 ≤ p) (hH : 0 < H)
    {a : ℤ} {q : ℕ} (ha : |(a:ℝ)| ≤ Real.exp p * H) (hq : 0 < q)
    (hq' : (q:ℝ) ≤ Real.exp p) (h : Split D (pull D.filtration.realification a q g) K H p) :
    Split D g K H ((s+1:ℝ)*(p+2)) := by
  obtain ⟨E,b,R,m,he,hE,hm,hm',hR,hb⟩ := h
  let f := pull D.filtration.realification (-(a:ℚ)/q) (q:ℚ)⁻¹
  refine ⟨f E, f b, f R, q^s*m, pull_factorization _ _ _ (by positivity) _ _ _ _ he, ?_,
    by positivity, ?_, back_grid _ _ a q hq _ _ hR, ?_⟩
  · exact D.filtration.polynomialSlowBound_mono D.basis wt (fun _ => H) (fun _ => hH)
      (affine_slow_cost s p) _ (back_slow _ _ a q hq H (Real.exp p) (Real.exp p)
        hH (Real.one_le_exp hp) (Real.exp_pos p).le ha E hE)
  · rw [Nat.cast_mul, Nat.cast_pow]
    calc
      _ ≤ Real.exp p ^ s * Real.exp p := by gcongr
      _ = Real.exp (s*p+p) := by rw [Real.exp_add, Real.exp_nat_mul]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) s])
  · exact pull_mem _ _ _ _ ((realificationLieSubalgebra K).toSubmodule.restrictScalars ℚ) hb

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem Conclusion.mono {T : D.Niltest wt} {p r H : ℝ} (h : Conclusion D T H p)
    (hH : 0 < H) (hpr : p ≤ r) : Conclusion D T H r := by
  obtain ⟨K,hK,hz,hg⟩ := h
  exact ⟨K,hK.mono D hpr,hz,hg.mono D hH hpr⟩

def restrict (T : D.Niltest wt) (a : ℤ) (q : ℕ) : D.Niltest wt :=
  { T with
    orbit := (D.filtration.realification.polynomialOrbitCoordinates wt).symm
      (pull D.filtration.realification a q (traj D T)) }

theorem restrict_eval (T : D.Niltest wt) (a : ℤ) (q : ℕ) (t : ℤ) :
    (restrict D T a q).eval (fun _ => t) = T.eval (fun _ => a + q*t) := by
  exact congrArg (fun z => T.observable (QuotientGroup.mk z))
    (pull_eval D.filtration.realification a q (traj D T) t)

universe u

def Centered (s C : ℕ) : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ),
    (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) →
    ∀ (T : D.Niltest wt) (n : ℕ) (p H : ℝ),
    1 ≤ p → T.ComplexityLE p → Real.exp ((p+C)^C) ≤ H →
    Real.exp (-p)*H ≤ n → (n:ℝ) ≤ Real.exp p*H →
    Real.exp (-p) ≤ ‖𝔼 i ∈ Finset.range n, T.eval (fun _ => i)‖ →
    Conclusion D T H ((p+C)^C)

theorem of_centered {c : ℕ} (hc : 2 ≤ c) (h : Centered.{u} s c) :
    ∃ C : ℕ, 2 ≤ C ∧ Criterion.{u} s C := by
  obtain ⟨C,hC,hcost⟩ := affine_budget s c
  refine ⟨C,hC,?_⟩
  intro L _ _ d _ _ _ _ D w hw T a q n p H hp hT hH ha hq hq' hn hn' hB
  have hp' : 0 ≤ p := by linarith
  let r := (p+c)^c
  have hpr : p ≤ r := growth hc hp'
  have hr : 0 ≤ r := hp'.trans hpr
  have hrC : r ≤ (s+1:ℝ)*(r+2) := by nlinarith [Nat.cast_nonneg (α := ℝ) s]
  have hrr := hrC.trans (hcost p hp')
  have hH' : 0 < H := (Real.exp_pos _).trans_le hH
  have hB' : Real.exp (-p) ≤ ‖𝔼 i ∈ Finset.range n, (restrict D T a q).eval (fun _ => i)‖ := by
    simp only [restrict_eval]
    exact hB
  obtain ⟨K,hK,hz,hg⟩ := h D w hw (restrict D T a q) n p H hp hT
    ((Real.exp_le_exp.mpr hrr).trans hH) hn hn' hB'
  have hae := ha.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hpr) hH'.le)
  have hqe := hq'.trans (Real.exp_le_exp.mpr hpr)
  have he : Split D (pull D.filtration.realification a q (traj D T)) K H r := hg
  exact ⟨K,hK.mono D hrr,hz,(he.back D hr hH' hae hq hqe).mono D hH' (hcost p hp')⟩

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Section
/-! # Rational sections of top-layer quotients

Every linear splitting of a quotient by the last filtered layer is
automatically filtered. Consequently a single controlled rational
splitting lifts all the coefficients, in every degree. -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.StepDrop

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t d e : ℕ} (D : RationalFilteredNilmanifold L s d)
  (E : RationalFilteredNilmanifold M t e)

/-- Height of a rectangular matrix between the two chosen rational bases. -/
def MatrixBound (A : L →ₗ[ℚ] M) (p : ℝ) : Prop :=
  ∀ i j, rationalLogHeight (E.basis.repr (A (D.basis i)) j) ≤ p

theorem MatrixBound.mono {A : L →ₗ[ℚ] M} {p r : ℝ}
    (h : MatrixBound D E A p) (hpr : p ≤ r) : MatrixBound D E A r :=
  fun i j => (h i j).trans hpr

theorem exists_section (A : L →ₗ[ℚ] M) (hA : Function.Surjective A)
    {p : ℝ} (hp : 0 ≤ p) (he : (e:ℝ) ≤ p) (h : MatrixBound D E A p) :
    ∃ B : M →ₗ[ℚ] L, Function.RightInverse B A ∧ MatrixBound E D B ((p+3)^5) := by
  obtain ⟨B,hB,hb⟩ := exists_bounded_linear_section D.basis E.basis A hA
    (one_le_ceil_exp p) (fun i j => rationalHeightLE_ceil_exp (h j i))
  refine ⟨B,hB,?_⟩
  intro i j
  apply rationalLogHeight_le_of_height (hb j i)
  have he' : (Fintype.card (Fin e):ℝ) ≤ p+1 := by simp only [Fintype.card_fin]; linarith
  have hcost := rationalSolveHeight_le_budget _ _ (show 0 ≤ p+1 by linarith) he'
    (ceil_exp_le_exp_add_one hp)
  rwa [show p+1+2 = p+3 by ring] at hcost

theorem MatrixBound.apply {A : L →ₗ[ℚ] M} {p : ℝ} (hp : 0 ≤ p) (hd : (d:ℝ) ≤ p)
    (h : MatrixBound D E A p) (x : L)
    (hx : ∀ i, rationalLogHeight (D.basis.repr x i) ≤ p) :
    ∀ j, rationalLogHeight (E.basis.repr (A x) j) ≤ (p+2)^4 :=
  linearMap_coordinate_logHeight D.basis E.basis A hp (by simpa using hd) h x hx

variable (F : NilpotentLieFiltration L (s+1))

abbrev topProjection : L →ₗ⁅ℚ⁆ (L ⧸ F.layerIdeal (s+1)) :=
  lieQuotientMap (F.layerIdeal (s+1))

theorem topProjection_filtered : ∀ j, ∀ x ∈ F.layer j,
    topProjection F x ∈ F.quotientTop.layer j := fun _ x hx => ⟨x,hx,rfl⟩

theorem topSection_filtered (B : (L ⧸ F.layerIdeal (s+1)) →ₗ[ℚ] L)
    (hB : Function.RightInverse B (topProjection F)) :
    ∀ j, ∀ y ∈ F.quotientTop.layer j, B y ∈ F.layer j := by
  intro j y hy
  by_cases hj : j ≤ s+1
  · obtain ⟨x,hx,hxy⟩ := hy
    have hk : B y - x ∈ F.layer (s+1) := by
      apply (lieQuotientMap_eq_zero (F.layerIdeal (s+1)) _).mp
      change topProjection F (B y - x) = 0
      rw [map_sub,hB y]
      exact sub_eq_zero.mpr hxy.symm
    simpa only [sub_add_cancel] using (F.layer j).add_mem (F.antitone hj hk) hx
  · have hy' := F.quotientTop.antitone (le_of_not_ge hj) hy
    rw [F.quotientTop.terminal, Submodule.mem_bot] at hy'
    rw [hy',map_zero]
    exact Submodule.zero_mem _

theorem real_surjective (φ : L →ₗ⁅ℚ⁆ M) (B : M →ₗ[ℚ] L)
    (hB : Function.RightInverse B φ) : Function.Surjective (realificationLieHom φ) :=
  (linearMap_baseChange_rightInverse φ.toLinearMap B hB).surjective

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Outer
/-! # Uniform product bounds for the two outer factors -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct

namespace Chowla.StepDrop

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

/-- The left factor varies slowly on the prescribed scale and the
right factor has a common denominator for every coordinate. -/
def Outer (H p : ℝ) (E R : PolyGroup D.filtration.realification) : Prop :=
  D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) E ∧
  ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ Real.exp p ∧ D.filtration.PolynomialRationalGrid D.basis wt m R

theorem Outer.mono {E R : PolyGroup D.filtration.realification} {p r H : ℝ}
    (h : Outer D H p E R) (hH : 0 < H) (hpr : p ≤ r) : Outer D H r E R := by
  obtain ⟨he,m,hm,hm',hr⟩ := h
  have hb := Real.exp_le_exp.mpr hpr
  exact ⟨D.filtration.polynomialSlowBound_mono D.basis wt _ (fun _ => hH) hb _ he,
     m,hm,hm'.trans hb,hr⟩

theorem outer_lattice {p H : ℝ} (hD : D.GeometryComplexityLE p) (hH : 0 < H)
    (z : D.RealGroup) (hz : z ∈ D.realLattice) :
    Outer D H p 1 (D.filtration.realification.adaptedConstantGroupHom wt z) := by
  refine ⟨?_,D.grid,D.grid_pos,hD.2.1,?_⟩
  · intro α i
    change |(D.basis.baseChange ℝ).repr
      (coefficients (0 : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L)) α) i| ≤ _
    simp only [map_zero,Finsupp.zero_apply,abs_zero]
    exact div_nonneg (Real.exp_pos _).le (monomialScale_pos _ (fun _ => hH) _).le
  · exact D.filtration.polynomialRationalGrid_constant D.basis wt _ z
      (realification_subgroup_grid D.basis D.lattice D.grid D.outer_grid _ hz)

theorem split_iff {p H : ℝ} {K : LieSubalgebra ℚ L} {g : PolyGroup D.filtration.realification} :
    Split D g K H p ↔ ∃ E b R : PolyGroup D.filtration.realification,
      E * b * R = g ∧ Outer D H p E R ∧ Inside D K b := by
  constructor
  · rintro ⟨E,b,R,m,he,hE,hm,hm',hR,hb⟩
    exact ⟨E,b,R,he,⟨hE,m,hm,hm',hR⟩,hb⟩
  · rintro ⟨E,b,R,he,⟨hE,m,hm,hm',hR⟩,hb⟩
    exact ⟨E,b,R,m,he,hE,hm,hm',hR,hb⟩

universe u

def ProductLaw (s C : ℕ) : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ),
    (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) →
    ∀ {p H : ℝ}, 0 ≤ p → 0 < H → D.GeometryComplexityLE p →
    ∀ {E E' R R' : PolyGroup D.filtration.realification},
    Outer D H p E R → Outer D H p E' R' →
    Outer D H ((p+C)^C) (E*E') (R'*R)

theorem product_law (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧ ProductLaw.{u} s C := by
  obtain ⟨a,_,hslow⟩ := NilpotentLieFiltration.exists_polynomial_slow_product_bound s 1 2
  obtain ⟨b,_,hrat⟩ := NilpotentLieFiltration.exists_polynomial_rational_product_bound s 2
  let P : Polynomial ℕ := 2*Polynomial.X + 1
  obtain ⟨C,hC,hcost⟩ := exists_natPolynomial_eval_budget
    ((P+Polynomial.C a)^a + (P+Polynomial.C b)^b)
  refine ⟨C,hC,?_⟩
  intro L _ _ d D w hw p H hp hH hD E E' R R' h h'
  obtain ⟨hE,m,hm,hmp,hR⟩ := h
  obtain ⟨hE',n,hn,hnp,hR'⟩ := h'
  let r := 2*p+1
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hpr : p ≤ r := by dsimp [r];linarith
  have hd : (Fintype.card (Fin d):ℝ) ≤ r := by simpa only [Fintype.card_fin] using hD.1.trans hpr
  have hu : (Fintype.card Unit:ℝ) ≤ r := by simp only [Fintype.card_unit,Nat.cast_one]; dsimp [r];linarith
  have hsize : (⌈Real.exp p⌉₊:ℝ) ≤ Real.exp r := (ceil_exp_le_exp_add_one hp).trans
    (Real.exp_le_exp.mpr (by dsimp [r];linarith))
  have hbr (i j k) : RationalHeightLE (D.basis.repr ⁅D.basis i,D.basis j⁆ k) ⌈Real.exp p⌉₊ :=
    rationalHeightLE_ceil_exp (hD.2.2.1 i j k)
  have hsum : (r+a)^a + (r+b)^b ≤ (p+C)^C := by
    simpa [P,r,Polynomial.eval₂_pow] using hcost p hp
  have ha : (r+a)^a ≤ (p+C)^C := (le_add_of_nonneg_right (by positivity)).trans hsum
  have hb : (r+b)^b ≤ (p+C)^C := (le_add_of_nonneg_left (by positivity)).trans hsum
  have hmn : ((m*n:ℕ):ℝ) ≤ Real.exp r := by
    rw [Nat.cast_mul]
    apply (mul_le_mul hmp hnp (Nat.cast_nonneg _) (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by dsimp [r];linarith)
  obtain ⟨q,hq,hqp,_,hgrid⟩ := hrat D.filtration D.basis w hw wt (fun _ => Nat.zero_lt_one)
    _ r (one_le_ceil_exp p) hr hd hu hsize hbr (m*n) (Nat.mul_pos hm hn) hmn
  refine ⟨?_,q,hq,hqp.trans (Real.exp_le_exp.mpr hb),?_⟩
  · have he := hslow D.filtration D.basis w hw wt (fun _ => Nat.zero_lt_one)
      _ r (one_le_ceil_exp p) hr hd hu hsize hbr (fun _ => H) (fun _ => hH) [E,E']
      (by simp) (by
        intro x hx
        refine D.filtration.polynomialSlowBound_mono D.basis wt _ (fun _ => hH)
          (Real.exp_le_exp.mpr (show p ≤ (r+2)^1 by rw [pow_one];linarith)) _ ?_
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl
        · exact hE
        · exact hE')
    simp only [List.prod_cons,List.prod_nil,mul_one] at he
    exact D.filtration.polynomialSlowBound_mono D.basis wt _ (fun _ => hH)
      (Real.exp_le_exp.mpr ha) _ he
  · have he := hgrid [R',R] (by simp) (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl
      · exact D.filtration.polynomialRationalGrid_of_dvd D.basis wt hn (dvd_mul_left _ _) _ hR'
      · exact D.filtration.polynomialRationalGrid_of_dvd D.basis wt hm (dvd_mul_right _ _) _ hR)
    simpa only [List.prod_cons,List.prod_nil,mul_one] using he

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Zero
/-! # Degree zero in the central-direction criterion -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

universe u

theorem zero : Criterion.{u} 0 2 := by
  intro L _ _ d _ _ _ _ D _ _ T a q n p H _ _ hH _ _ _ _ _ hB
  have h0 (x : ℝ ⊗[ℚ] L) : x = 0 := by
    have hx : x ∈ D.filtration.realification.layer (0+1) := by
      rw [D.filtration.realification.one_eq_top]
      exact Submodule.mem_top
    rwa [D.filtration.realification.terminal, Submodule.mem_bot] at hx
  have hH' := (Real.exp_pos _).trans_le hH
  have hnonzero : ∃ x, T.observable x ≠ 0 := by
    by_contra! h
    unfold Bias at hB
    simp only [RationalFilteredNilmanifold.Niltest.eval, h, Finset.expect, Finset.sum_const_zero,
      smul_zero, norm_zero] at hB
    exact (Real.exp_pos _).not_ge hB
  refine ⟨⊥, ?_, ?_, ?_⟩
  · refine ⟨fun _ => 0, ?_, ?_⟩
    · apply le_antisymm _ bot_le
      rw [Submodule.span_le]
      rintro _ ⟨_,rfl⟩
      exact Submodule.zero_mem _
    · intro i j
      simp [rationalLogHeight]
      positivity
  · intro z _ _ u hu
    have hz : z = 1 := NilpotentLieBCHGroup.ext (h0 z.coord)
    obtain ⟨x,hx⟩ := hnonzero
    have h := hu x
    rw [hz, one_smul] at h
    exact mul_right_cancel₀ hx (h.symm.trans (one_mul _).symm)
  · refine ⟨1,traj D T,1,1, by simp, ?_, by decide, ?_, ?_, ?_⟩
    · intro α i
      rw [h0 (coefficients _ α), map_zero, Finsupp.zero_apply, abs_zero]
      exact div_nonneg (Real.exp_pos _).le (monomialScale_pos _ (fun _ => hH') _).le
    · rw [Nat.cast_one]
      exact Real.one_le_exp (sq_nonneg _)
    · refine ⟨fun _ => 0, ?_⟩
      funext z
      simp only [Pi.smul_apply, smul_eq_mul, Int.cast_zero]
      rw [h0 (coefficients _ z.1), map_zero, Finsupp.zero_apply, mul_zero]
    · intro α
      rw [h0 (coefficients _ α)]
      exact LieSubalgebra.zero_mem _

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.TransportCost
/-! # Uniform bounds for linear transport of group polynomials -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct BigOperators Matrix

namespace Chowla.StepDrop

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t d e : ℕ} (D : RationalFilteredNilmanifold L s d)
  (E : RationalFilteredNilmanifold M t e) (A : L →ₗ[ℚ] M)

theorem real_matrix (x : ℝ ⊗[ℚ] L) :
    (E.basis.baseChange ℝ).equivFun (A.baseChange ℝ x) =
      (fun i j => ((LinearMap.toMatrix D.basis E.basis A i j : ℚ):ℝ)) *ᵥ
        ((D.basis.baseChange ℝ).equivFun x) := by
  have h : LinearMap.toMatrix (D.basis.baseChange ℝ) (E.basis.baseChange ℝ) (A.baseChange ℝ) =
      (fun i j => ((LinearMap.toMatrix D.basis E.basis A i j : ℚ):ℝ)) := by
    ext i j
    simp only [LinearMap.toMatrix_apply,linearMap_baseChange_basis]
  have he := LinearMap.toMatrix_mulVec_repr (D.basis.baseChange ℝ) (E.basis.baseChange ℝ)
    (A.baseChange ℝ) x
  rw [h] at he
  exact he.symm

theorem real_slow {p W : ℝ} (hd : (d:ℝ) ≤ p)
    (hA : MatrixBound D E A p) (hW : 0 < W) (x : ℝ ⊗[ℚ] L)
    (hx : ∀ i, |(D.basis.baseChange ℝ).repr x i| ≤ Real.exp p / W) (i : Fin e) :
    |(E.basis.baseChange ℝ).repr (A.baseChange ℝ x) i| ≤ Real.exp (3*p) / W := by
  change |(E.basis.baseChange ℝ).equivFun (A.baseChange ℝ x) i| ≤ _
  rw [real_matrix D E A]
  change |∑ j : Fin d, ((LinearMap.toMatrix D.basis E.basis A i j : ℚ) : ℝ) *
    (D.basis.baseChange ℝ).repr x j| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin d, Real.exp p * (Real.exp p / W) := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      apply mul_le_mul _ (hx j) (abs_nonneg _) (Real.exp_pos _).le
      let q : ℚ := LinearMap.toMatrix D.basis E.basis A i j
      have hq : q = E.basis.repr (A (D.basis j)) i := LinearMap.toMatrix_apply _ _ _ _ _
      have hheight : rationalLogHeight q ≤ p := by rw [hq]; exact hA j i
      exact (rational_abs_real_le_numerator q).trans ((rationalLogHeight_le_iff _ _).mp hheight).1
    _ = d * (Real.exp p * (Real.exp p / W)) := by simp
    _ ≤ Real.exp p * (Real.exp p * (Real.exp p / W)) := by
      have h := hd.trans (by linarith [Real.add_one_le_exp p] : p ≤ Real.exp p)
      gcongr
    _ = _ := by rw [show 3*p = p+(p+p) by ring, Real.exp_add,Real.exp_add]; ring

variable (hA : Filtered D.filtration E.filtration A)
  (g : PolyGroup D.filtration.realification)

theorem transport_slow {p H : ℝ} (_hp : 0 ≤ p) (hd : (d:ℝ) ≤ p)
    (h : MatrixBound D E A p) (hH : 0 < H)
    (hg : D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) g) :
    E.filtration.PolynomialSlowBound E.basis wt (fun _ => H) (Real.exp (3*p))
      (transport D.filtration E.filtration A hA g) := by
  intro α i
  rw [transport_coeff]
  exact real_slow D E A hd h (monomialScale_pos _ (fun _ => hH) _) _ (hg α) i

theorem transport_grid {p : ℝ} (hp : 0 ≤ p) (hd : (d:ℝ) ≤ p) (he : (e:ℝ) ≤ p)
    (h : MatrixBound D E A p) {m : ℕ} (hm : 0 < m) (hm' : (m:ℝ) ≤ Real.exp p)
    (hg : D.filtration.PolynomialRationalGrid D.basis wt m g) :
    ∃ m' : ℕ, 0 < m' ∧ (m':ℝ) ≤ Real.exp ((p+3)^4) ∧
      E.filtration.PolynomialRationalGrid E.basis wt m'
        (transport D.filtration E.filtration A hA g) := by
  let B := LinearMap.toMatrix D.basis E.basis A
  refine ⟨matrixDenominator B * m,Nat.mul_pos (matrixDenominator_pos B) hm,?_,?_⟩
  · have hB (i j) : RationalHeightLE (B i j) ⌈Real.exp p⌉₊ := by
      rw [show B i j = E.basis.repr (A (D.basis j)) i from LinearMap.toMatrix_apply _ _ _ _ _]
      exact rationalHeightLE_ceil_exp (h j i)
    rw [Nat.mul_comm]
    have hmb := matrixDenominator_allowance_le_exp B m _ hB (show 0 ≤ p+1 by linarith)
      (by simp; linarith) (by simp;linarith)
      (ceil_exp_le_exp_add_one hp) (hm'.trans (Real.exp_le_exp.mpr (by linarith)))
    rwa [show p+1+2=p+3 by ring] at hmb
  · obtain ⟨z,hz⟩ := hg
    have hgrid (α : Unit →₀ ℕ) :
        (E.basis.baseChange ℝ).equivFun
          (coefficients ((transport D.filtration E.filtration A hA g).coord :
            VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] M)) α) ∈ realDenominatorGrid (matrixDenominator B*m) := by
      rw [transport_coeff,real_matrix D E A]
      exact real_matrix_denominator_grid B m _ ⟨fun i => z (α,i), funext fun i => congrFun hz (α,i)⟩
    choose v hv using hgrid
    exact ⟨fun t => v t.1 t.2,funext fun t => congrFun (hv t.1) t.2⟩

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Refilter
/-! # A rational subgroup model for the middle of a biased nilsequence -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.StepDrop

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s+1) d)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

/-- The output of graded refiltration, before freezing the outer
factors and taking a quotient. The final constant is kept separate
so lattice normalization is allowed in the factorization. -/
structure Refilter (T : D.Niltest wt) (H p : ℝ) where
  M : Type u
  [ring : LieRing M]
  [alg : LieAlgebra ℚ M]
  e : ℕ
  E : RationalFilteredNilmanifold M (s+1) e
  cost : E.GeometryComplexityLE p
  φ : M →ₗ⁅ℚ⁆ L
  filtered : Filtered E.filtration D.filtration φ.toLinearMap
  inj : Function.Injective (realificationLieHom φ)
  embedding : MatrixBound E D φ.toLinearMap p
  invariant : ∀ z ∈ E.filtration.realification.subgroup (s+1), ∀ x : D.Space,
    T.observable (groupMap D E.filtration φ z • x) = T.observable x
  Y : PolyGroup E.filtration.realification
  X : PolyGroup D.filtration.realification
  Z : PolyGroup D.filtration.realification
  κ : D.RealGroup
  lattice : κ ∈ D.realLattice
  outer : Outer D H p X Z
  exactness : X * push E.filtration D.filtration φ filtered Y * Z *
    D.filtration.realification.adaptedConstantGroupHom wt κ = traj D T

instance instRefilterRing {T : D.Niltest wt} {H p : ℝ} (B : Refilter D T H p) :
    LieRing B.M := B.ring

instance instRefilterAlg {T : D.Niltest wt} {H p : ℝ} (B : Refilter D T H p) :
    LieAlgebra ℚ B.M := B.alg

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Small
/-! # Height of the lifted rational subgroup

A section lifts a spanning set of the subgroup in the quotient.
The original top layer supplies the remaining generators. Independent
generators are then selected and padded to the ambient dimension. -/

noncomputable section

noncomputable section
open OAI.Erdos3
open Module
open scoped TensorProduct

namespace Chowla.StepDrop

variable {L M N ι : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [LieRing N] [LieAlgebra ℚ N] {s t r d e f : ℕ} (D : RationalFilteredNilmanifold L s d)
  (E : RationalFilteredNilmanifold M t e) (Q : RationalFilteredNilmanifold N r f)

theorem Small.of_spanning [Fintype ι] {p : ℝ} (hp : 0 ≤ p) (K : LieSubalgebra ℚ L)
    (v : ι → L) (hv : Submodule.span ℚ (Set.range v) = K.toSubmodule)
    (hh : ∀ i j, rationalLogHeight (D.basis.repr (v i) j) ≤ p) : Small D K p := by
  classical
  let : Module.Finite ℚ L := Module.Finite.of_basis D.basis
  obtain ⟨κ,a,ha,hspan,hlin⟩ := exists_linearIndependent' ℚ v
  let := Fintype.ofInjective a ha
  have hd : Fintype.card κ ≤ Fintype.card (Fin d) :=
    (hlin.fintype_card_le_finrank).trans_eq (finrank_eq_card_basis D.basis)
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hd
  let u := Function.extend j (v ∘ a) (fun _ => 0)
  have hu (i : κ) : u (j i) = v (a i) := j.injective.extend_apply _ _ _
  have hor (i : Fin d) : u i = 0 ∨ ∃ k, u i = v (a k) := by
    by_cases h : ∃ k, j k = i
    · obtain ⟨k,rfl⟩ := h
      exact Or.inr ⟨k,hu k⟩
    · exact Or.inl (Function.extend_apply' (f := j) _ _ _ h)
  refine ⟨u,le_antisymm ?_ ?_,?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    rcases hor i with h | ⟨k,h⟩
    · rw [h]; exact Submodule.zero_mem _
    · rw [h,← hv]
      exact Submodule.subset_span ⟨_,rfl⟩
  · rw [← hv,← hspan]
    apply Submodule.span_mono
    rintro _ ⟨k,rfl⟩
    exact ⟨j k,hu k⟩
  · intro i l
    rcases hor i with h | ⟨k,h⟩
    · simpa [h,rationalLogHeight] using hp
    · rw [h]; exact hh _ _

theorem span_preimage (ψ : M →ₗ⁅ℚ⁆ N) (B : N →ₗ[ℚ] M) (hB : Function.RightInverse B ψ)
    (K : LieSubalgebra ℚ N) (k : ι → M) (v : Fin f → N)
    (hk : ∀ x, ψ x = 0 ↔ x ∈ Submodule.span ℚ (Set.range k))
    (hv : Submodule.span ℚ (Set.range v) = K.toSubmodule) :
    Submodule.span ℚ (Set.range (Sum.elim k (B ∘ v))) = (K.comap ψ).toSubmodule := by
  let V := Submodule.span ℚ (Set.range (Sum.elim k (B ∘ v)))
  have hk' : Submodule.span ℚ (Set.range k) ≤ V := by
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨Sum.inl i,rfl⟩
  have hB' : K.toSubmodule.map B ≤ V := by
    rw [← hv,Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    exact ⟨Sum.inr j,rfl⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨i,rfl⟩
    cases i with
    | inl j =>
      change ψ (k j) ∈ K
      rw [(hk _).mpr (Submodule.subset_span ⟨j,rfl⟩)]
      exact LieSubalgebra.zero_mem _
    | inr j =>
      change ψ (B (v j)) ∈ K.toSubmodule
      rw [hB,← hv]
      exact Submodule.subset_span ⟨j,rfl⟩
  · intro y hy
    have h₁ : y - B (ψ y) ∈ V := hk' ((hk _).mp (by rw [map_sub,hB,sub_self]))
    have h₂ : B (ψ y) ∈ V := hB' ⟨ψ y,hy,rfl⟩
    simpa only [sub_add_cancel] using V.add_mem h₁ h₂

theorem Small.through [Fintype ι] {p : ℝ} (hp : 0 ≤ p)
    (he : (e:ℝ) ≤ p) (hf : (f:ℝ) ≤ p)
    (φ : M →ₗ⁅ℚ⁆ L) (ψ : M →ₗ⁅ℚ⁆ N) (B : N →ₗ[ℚ] M)
    (hφ : MatrixBound E D φ.toLinearMap p) (hB : MatrixBound Q E B p)
    (hsec : Function.RightInverse B ψ)
    (k : ι → M) (hk : ∀ x, ψ x = 0 ↔ x ∈ Submodule.span ℚ (Set.range k))
    (hk' : ∀ i j, rationalLogHeight (E.basis.repr (k i) j) ≤ p)
    (K : LieSubalgebra ℚ N) (hK : Small Q K p) :
    Small D (Chowla.StepDrop.through φ ψ K) (((p+2)^4+2)^4) := by
  obtain ⟨v,hv,hv'⟩ := hK
  let u := Sum.elim k (B ∘ v)
  have hspan : Submodule.span ℚ (Set.range (φ.toLinearMap ∘ u)) =
      (Chowla.StepDrop.through φ ψ K).toSubmodule := by
    rw [Set.range_comp,← Submodule.map_span, span_preimage ψ B hsec K k v hk hv]
    rfl
  have hpr : p ≤ (p+2)^4 := (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2)).trans
    (le_self_pow₀ (by linarith) (by decide))
  apply Small.of_spanning D (by positivity) _ _ hspan
  intro i
  apply MatrixBound.apply E D (hp.trans hpr) (he.trans hpr) (hφ.mono E D hpr)
  cases i with
  | inl j => exact fun i => (hk' j i).trans hpr
  | inr j => exact MatrixBound.apply Q E hp hf hB _ (hv' j)

theorem top_span (A : RationalFilteredNilmanifold M (t+1) e) (x : M) :
    topProjection A.filtration x = 0 ↔
      x ∈ Submodule.span ℚ (Set.range (fun j => (A.layerBasis (Fin.last t).castSucc j : M))) := by
  let P := A.filtration.layer (t+1)
  let b := A.layerBasis (Fin.last t).castSucc
  have h : Submodule.span ℚ (Set.range (P.subtype ∘ b)) = P := by
    rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,P.range_subtype]
  change topProjection A.filtration x = 0 ↔ x ∈ Submodule.span ℚ (Set.range (P.subtype ∘ b))
  rw [h]
  exact lieQuotientMap_eq_zero _ _

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Descent
/-! # Descent preserving the entire observable

We use rational reconstruction on the central quotient. For the induction
it is essential to know the pullback identity on every point of the
intermediate group, including the translates of polynomial samples. -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct

namespace Chowla.StepDrop

universe u v

theorem descent (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧
    ∀ {L : Type u} {M : Type v} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {d e t : ℕ} [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    [TopologicalSpace (ℝ ⊗[ℚ] M)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] M)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] M)] [T2Space (ℝ ⊗[ℚ] M)]
    (D : RationalFilteredNilmanifold L t d) (Q : RationalFilteredNilmanifold M s e)
    (φ : L →ₗ⁅ℚ⁆ M) (hφ : Filtered D.filtration Q.filtration φ.toLinearMap),
    Function.Surjective φ → Q.lattice ≤ D.lattice.map (mapOfSteps φ) →
    ∀ (T : D.Niltest wt) (p : ℝ), 0 ≤ p → T.ComplexityLE p → Q.GeometryComplexityLE p →
    MatrixBound D Q φ.toLinearMap p →
    (∀ k ∈ (groupMap Q D.filtration φ).ker, ∀ x,
      T.observable (QuotientGroup.mk (k*x)) = T.observable (QuotientGroup.mk x)) →
    ∃ S : Q.Niltest wt,
      S.ComplexityLE ((p+C)^C) ∧
      traj Q S = push D.filtration Q.filtration φ hφ (traj D T) ∧
      ∀ x, S.observable (QuotientGroup.mk (groupMap Q D.filtration φ x)) =
        T.observable (QuotientGroup.mk x) := by
  obtain ⟨a,_,hcost⟩ := exists_rationalReconstructionLipschitzBound_exp s
  let X : Polynomial ℕ := Polynomial.X
  obtain ⟨C,hC,hbudget⟩ := exists_natPolynomial_eval_budget
    (((X+1+Polynomial.C a)^a + X)+4)
  refine ⟨C,hC,?_⟩
  intro L M _ _ _ _ d e t _ _ _ _ _ _ _ _ D Q φ hφ hsurj hcover T p hp hT hQ hm hk
  let H := ⌈Real.exp p⌉₊
  obtain ⟨f,hf,hLip,hn⟩ := exists_lipschitz_realification_reconstruction D.basis Q.basis φ
    hsurj D.lattice Q.lattice hcover D.grid Q.grid H D.grid_pos Q.grid_pos (one_le_ceil_exp p)
    D.outer_grid Q.outer_grid (fun i j => rationalHeightLE_ceil_exp (hm j i))
    (fun i j k => rationalHeightLE_ceil_exp (hQ.2.2.1 i j k)) T.observable hk
    T.lipBound T.normBound T.lipschitz T.norm_le
  let S : Q.Niltest wt := {
    orbit := (Q.filtration.realification.polynomialOrbitCoordinates wt).symm
      (push D.filtration Q.filtration φ hφ (traj D T))
    observable := f
    normBound := T.normBound
    lipBound := rationalReconstructionLipschitzBound s d e H T.lipBound T.normBound
    norm_le := hn
    lipschitz := by
      let : MetricSpace (Q.RealGroup ⧸ Q.lattice.map realificationHom) :=
        realificationQuotientMetricSpace Q.basis Q.lattice Q.grid Q.grid_pos Q.outer_grid
      exact hLip.weaken (by simp only [Fintype.card_fin]; exact le_rfl)
  }
  refine ⟨S,?_,rfl,hf⟩
  let r := (p+1+a)^a
  have hr : 0 ≤ r := by dsimp [r];positivity
  have hbudget' : r+p+4 ≤ (p+C)^C := by
    simpa [r,X,Polynomial.eval₂_pow] using hbudget p hp
  have hL : (T.lipBound:ℝ) ≤ Real.exp p := by
    linarith [T.observable_budget hT,T.normBound.coe_nonneg]
  have hB : (T.normBound:ℝ) ≤ Real.exp p := by
    linarith [T.observable_budget hT,T.lipBound.coe_nonneg]
  have hp1 : Real.exp p ≤ Real.exp (p+1) := Real.exp_le_exp.mpr (by linarith)
  have hs : (S.lipBound:ℝ) ≤ Real.exp r := hcost d e H T.lipBound T.normBound (p+1)
    (by linarith) (hT.1.1.trans (by linarith)) (hQ.1.trans (by linarith))
    (ceil_exp_le_exp_add_one hp) (hL.trans hp1) (hB.trans hp1)
  have hsr : (S.lipBound:ℝ) ≤ Real.exp (r+p) := hs.trans (Real.exp_le_exp.mpr (by linarith))
  have hbr : (S.normBound:ℝ) ≤ Real.exp (r+p) := hB.trans (Real.exp_le_exp.mpr (by linarith))
  refine ⟨hQ.mono Q (by linarith), (Real.log_le_iff_le_exp (by positivity)).mpr ?_⟩
  calc
    _ ≤ Real.exp (r+p)*4 := by linarith [Real.one_le_exp (add_nonneg hr hp)]
    _ ≤ Real.exp (r+p) * Real.exp 4 := mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp 4]) (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr hbudget'

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Lift
/-! # Pullback of the middle group across one quotient

Only the slow and rational factors are lifted linearly. The middle
factor is defined by solving the group identity and therefore has
exactly the required image in the quotient. -/

noncomputable section

noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct

namespace Chowla.StepDrop

universe u

variable {L : Type u} {M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s t d e : ℕ} (D : RationalFilteredNilmanifold L s d)
  (E : RationalFilteredNilmanifold M t e)

theorem transport_outer (A : L →ₗ[ℚ] M) (hA : Filtered D.filtration E.filtration A)
    {p H : ℝ} (hp : 0 ≤ p) (hH : 0 < H) (hd : (d:ℝ) ≤ p) (he : (e:ℝ) ≤ p)
    (h : MatrixBound D E A p) {x z : PolyGroup D.filtration.realification}
    (ho : Outer D H p x z) :
    Outer E H ((p+3)^4) (transport D.filtration E.filtration A hA x)
      (transport D.filtration E.filtration A hA z) := by
  obtain ⟨hx,m,hm,hm',hz⟩ := ho
  refine ⟨?_, transport_grid D E A hA z hp hd he h hm hm' hz⟩
  have hcost : 3*p ≤ (p+3)^4 := by
    have h1 : 3*p ≤ (p+3)^2 := by nlinarith
    exact h1.trans (pow_le_pow_right₀ (by linarith) (by decide))
  exact E.filtration.polynomialSlowBound_mono E.basis wt _ (fun _ => hH)
    (Real.exp_le_exp.mpr hcost) _ (transport_slow D E A hA x hp hd h hH hx)

theorem split_preimage (ψ : L →ₗ⁅ℚ⁆ M) (hψ : Filtered D.filtration E.filtration ψ.toLinearMap)
    (B : M →ₗ[ℚ] L) (hB : Filtered E.filtration D.filtration B)
    (hr : Function.RightInverse B ψ) {p H : ℝ} (hp : 0 ≤ p) (hH : 0 < H)
    (hd : (d:ℝ) ≤ p) (he : (e:ℝ) ≤ p) (h : MatrixBound E D B p)
    (y : PolyGroup D.filtration.realification) (K : LieSubalgebra ℚ M)
    (hs : Split E (push D.filtration E.filtration ψ hψ y) K H p) :
    Split D y (K.comap ψ) H ((p+3)^4) := by
  obtain ⟨X,b,Z,hx,ho,hb⟩ := (split_iff E).mp hs
  let ρ := transport E.filtration D.filtration B hB
  let m := (ρ X)⁻¹ * y * (ρ Z)⁻¹
  have hm : push D.filtration E.filtration ψ hψ m = b := by
    dsimp only [m,ρ]
    rw [map_mul,map_mul,map_inv,map_inv,push_section _ _ ψ hψ B hB hr,
      push_section _ _ ψ hψ B hB hr,← hx]
    group
  refine (split_iff D).mpr ⟨ρ X,m,ρ Z,?_,transport_outer E D B hB hp hH he hd h ho,?_⟩
  · dsimp only [m]
    group
  · intro α
    rw [real_comap]
    change realificationLieHom ψ (coefficients (m.coord : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L)) α) ∈
      realificationLieSubalgebra K
    rw [← push_coeff D.filtration E.filtration ψ hψ m α,hm]
    exact hb α

theorem split_image (φ : L →ₗ⁅ℚ⁆ M) (hφ : Filtered D.filtration E.filtration φ.toLinearMap)
    {p H : ℝ} (hp : 0 ≤ p) (hH : 0 < H) (hd : (d:ℝ) ≤ p) (he : (e:ℝ) ≤ p)
    (h : MatrixBound D E φ.toLinearMap p)
    (y : PolyGroup D.filtration.realification) (K : LieSubalgebra ℚ L)
    (hs : Split D y K H p) :
    Split E (push D.filtration E.filtration φ hφ y) (K.map φ) H ((p+3)^4) := by
  obtain ⟨X,b,Z,hx,ho,hb⟩ := (split_iff D).mp hs
  let f := push D.filtration E.filtration φ hφ
  refine (split_iff E).mpr ⟨f X,f b,f Z,?_,transport_outer D E _ hφ hp hH hd he h ho,?_⟩
  · dsimp only [f]
    rw [← map_mul,← map_mul,hx]
  · intro α
    dsimp only [f]
    rw [realificationLieSubalgebra_map,push_coeff]
    exact ⟨_,hb α,rfl⟩

private theorem sandwich_eq {G : Type*} [Monoid G] (x z : G)
    {X b Z y : G} (he : X*b*Z = y) : x*X*b*(Z*z) = x*y*z := by
  rw [← he]
  simp only [mul_assoc]

set_option maxHeartbeats 500000 in
theorem split_outer {C : ℕ} (hc : ProductLaw.{u} s C) (w : Fin d → ℕ)
    (hw : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    {p H : ℝ} (hp : 0 ≤ p) (hH : 0 < H) (hD : D.GeometryComplexityLE p)
    {x y z : PolyGroup D.filtration.realification} {K : LieSubalgebra ℚ L}
    (ho : Outer D H p x z) (hs : Split D y K H p) : Split D (x*y*z) K H ((p+C)^C) := by
  obtain ⟨X,b,Z,hx,ho',hb⟩ := (split_iff D).mp hs
  have hprod := hc D w hw hp hH hD ho ho'
  exact (split_iff D).mpr ⟨x*X,b,Z*z,sandwich_eq x z hx,hprod,hb⟩

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Branch
/-! # Data of one drop in filtration length

A vertical component of the input observable is passed to a quotient
of a refiltered subgroup. The identities retain the full observable
on that subgroup and the exact group polynomial. -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s+1) d)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

def Preserves (T U : D.Niltest wt) : Prop :=
  U.orbit = T.orbit ∧ ∀ (z : D.RealGroup) (c : ℂ),
    (∀ x, T.observable (z • x) = c * T.observable x) →
     ∀ x, U.observable (z • x) = c * U.observable x

theorem Preserves.transfer {T U : D.Niltest wt} (h : Preserves D T U)
    {H p : ℝ} (hU : Conclusion D U H p) : Conclusion D T H p := by
  obtain ⟨K,hK,hz,hg⟩ := hU
  refine ⟨K,hK,fun z hzm hc c hu => hz z hzm hc c (h.2 z c hu),?_⟩
  have he : traj D U = traj D T :=
    congrArg (D.filtration.realification.polynomialOrbitCoordinates wt) h.1
  rwa [he] at hg

structure Branch (T : D.Niltest wt) (H p : ℝ) where
  M : Type u
  [ring : LieRing M]
  [alg : LieAlgebra ℚ M]
  e : ℕ
  E : RationalFilteredNilmanifold M (s+1) e
  cost : E.GeometryComplexityLE p
  f : ℕ
  [topology : TopologicalSpace (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s+1)))]
  [add : IsTopologicalAddGroup (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s+1)))]
  [smul : ContinuousSMul ℝ (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s+1)))]
  [hausdorff : T2Space (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s+1)))]
  Q : RationalFilteredNilmanifold (M ⧸ E.filtration.layerIdeal (s+1)) s f
  top : Q.filtration = E.filtration.quotientTop
  w : Fin f → ℕ
  adapted : ∀ j, Q.filtration.layer j = Submodule.span ℚ (Q.basis '' {i | j ≤ w i})
  φ : M →ₗ⁅ℚ⁆ L
  filtered : Filtered E.filtration D.filtration φ.toLinearMap
  inj : Function.Injective (realificationLieHom φ)
  embedding : MatrixBound E D φ.toLinearMap p
  projection : MatrixBound E Q (topProjection E.filtration).toLinearMap p
  S : Q.Niltest wt
  complexity : S.ComplexityLE p
  a : ℤ
  q : ℕ
  n : ℕ
  shift : |(a:ℝ)| ≤ Real.exp p*H
  pos : 0 < q
  stride : (q:ℝ) ≤ Real.exp p
  lower : Real.exp (-p)*H ≤ n
  upper : (n:ℝ) ≤ Real.exp p*H
  bias : Bias Q S a q n p
  left : D.RealGroup
  right : D.RealGroup
  obs : ∀ x : E.RealGroup,
    S.observable (QuotientGroup.mk (groupMap Q E.filtration (topProjection E.filtration) x)) =
    T.observable (QuotientGroup.mk (left * groupMap D E.filtration φ x * right))
  Y : PolyGroup E.filtration.realification
  curve : traj Q S = push E.filtration Q.filtration (topProjection E.filtration)
    (by rw [top]; exact topProjection_filtered E.filtration) Y
  X : PolyGroup D.filtration.realification
  Z : PolyGroup D.filtration.realification
  outer : Outer D H p X Z
  exactness : X * push E.filtration D.filtration φ filtered Y * Z = traj D T

def Single (s C : ℕ) : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L (s+1) d) (w : Fin d → ℕ),
    (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) →
    ∀ (T : D.Niltest wt) (n : ℕ) (p H : ℝ),
    1 ≤ p → T.ComplexityLE p → Real.exp ((p+C)^C) ≤ H →
    Real.exp (-p)*H ≤ n → (n:ℝ) ≤ Real.exp p*H →
    Real.exp (-p) ≤ ‖𝔼 i ∈ Finset.range n, T.eval (fun _ => i)‖ →
    ∃ U : D.Niltest wt, Preserves D T U ∧ Nonempty (Branch D U H ((p+C)^C))

instance instBranchRing {T : D.Niltest wt} {H p : ℝ} (B : Branch D T H p) :
    LieRing B.M := B.ring

instance instBranchAlg {T : D.Niltest wt} {H p : ℝ} (B : Branch D T H p) :
    LieAlgebra ℚ B.M := B.alg

instance instBranchTopology {T : D.Niltest wt} {H p : ℝ} (B : Branch D T H p) :
    TopologicalSpace (ℝ ⊗[ℚ] (B.M ⧸ B.E.filtration.layerIdeal (s+1))) := B.topology

instance instBranchAdd {T : D.Niltest wt} {H p : ℝ} (B : Branch D T H p) :
    IsTopologicalAddGroup (ℝ ⊗[ℚ] (B.M ⧸ B.E.filtration.layerIdeal (s+1))) := B.add

instance instBranchSmul {T : D.Niltest wt} {H p : ℝ} (B : Branch D T H p) :
    ContinuousSMul ℝ (ℝ ⊗[ℚ] (B.M ⧸ B.E.filtration.layerIdeal (s+1))) := B.smul

instance instBranchHausdorff {T : D.Niltest wt} {H p : ℝ} (B : Branch D T H p) :
    T2Space (ℝ ⊗[ℚ] (B.M ⧸ B.E.filtration.layerIdeal (s+1))) := B.hausdorff

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Close
/-! # Closing the subgroup criterion across one diagram -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct

namespace Chowla.StepDrop

def closeCost (C : ℕ) (p : ℝ) : ℝ :=
  let q := (p+3)^5
  ((q+2)^4+2)^4 + (((q+3)^4+3)^4+C)^C

theorem close_budget (C : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ p : ℝ, 0 ≤ p → closeCost C p ≤ (p+A)^A := by
  let q : Polynomial ℕ := (Polynomial.X+3)^5
  obtain ⟨A,hA,h⟩ := exists_natPolynomial_eval_budget
    (((q+2)^4+2)^4 + (((q+3)^4+3)^4+Polynomial.C C)^C)
  exact ⟨A,hA,fun p hp => by simpa [closeCost,q,Polynomial.eval₂_pow] using h p hp⟩

universe u

variable {L : Type u} {M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e f : ℕ} (D : RationalFilteredNilmanifold L (s+1) d)
  (E : RationalFilteredNilmanifold M (s+1) e)
  (Q : RationalFilteredNilmanifold (M ⧸ E.filtration.layerIdeal (s+1)) s f)

theorem proj_filtered (hQ : Q.filtration = E.filtration.quotientTop) :
    Filtered E.filtration Q.filtration (topProjection E.filtration).toLinearMap := by
  rw [hQ]
  exact topProjection_filtered E.filtration

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s+1)))]
  [IsTopologicalAddGroup (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s+1)))]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s+1)))]
  [T2Space (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s+1)))]

set_option maxHeartbeats 600000 in
theorem close_diagram {C : ℕ} (hc : ProductLaw.{u} (s+1) C)
    (w : Fin d → ℕ) (hw : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    {p H : ℝ} (hp : 0 ≤ p) (hH : 0 < H)
    (hD : D.GeometryComplexityLE p) (hE : E.GeometryComplexityLE p)
    (hQ : Q.GeometryComplexityLE p) (hQF : Q.filtration = E.filtration.quotientTop)
    (φ : M →ₗ⁅ℚ⁆ L) (hφ : Filtered E.filtration D.filtration φ.toLinearMap)
    (hi : Function.Injective (realificationLieHom φ)) (hhi : MatrixBound E D φ.toLinearMap p)
    (hπ : MatrixBound E Q (topProjection E.filtration).toLinearMap p)
    (T : D.Niltest wt) (S : Q.Niltest wt)
    (a b : D.RealGroup) (hobs : ∀ x : E.RealGroup,
       S.observable (QuotientGroup.mk (groupMap Q E.filtration (topProjection E.filtration) x)) =
       T.observable (QuotientGroup.mk (a * groupMap D E.filtration φ x * b)))
    (y : PolyGroup E.filtration.realification)
    (hy : traj Q S = push E.filtration Q.filtration (topProjection E.filtration)
        (proj_filtered E Q hQF) y)
    (X Z : PolyGroup D.filtration.realification) (ho : Outer D H p X Z)
    (htraj : X * push E.filtration D.filtration φ hφ y * Z = traj D T)
    (hrec : Conclusion Q S H p) :
    Conclusion D T H (closeCost C p) := by
  let π := topProjection E.filtration
  obtain ⟨B,hB,hb⟩ := exists_section E Q π.toLinearMap (lieQuotientMap_surjective _) hp hQ.1 hπ
  have hbf : Filtered Q.filtration E.filtration B := by
    rw [hQF]
    exact topSection_filtered E.filtration B hB
  let r := (p+3)^5
  let u := (r+3)^4
  let v := (u+3)^4
  have hpr : p ≤ r := (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 3)).trans
    (le_self_pow₀ (by linarith) (by decide))
  have hr := hp.trans hpr
  have hru : r ≤ u := (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 3)).trans
    (le_self_pow₀ (by linarith) (by decide))
  have hpu := hpr.trans hru
  have hu := hp.trans hpu
  have huv : u ≤ v := (le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 3)).trans
    (le_self_pow₀ (by linarith) (by decide))
  have hpv := hpu.trans huv
  have hv := hp.trans hpv
  obtain ⟨K,hK,hz,hg⟩ := hrec
  refine ⟨through φ π K,?_,?_,?_⟩
  · have hsmall := Small.through D E Q hr (hE.1.trans hpr) (hQ.1.trans hpr)
      φ π B (hhi.mono E D hpr) hb hB (fun j => (E.layerBasis (Fin.last s).castSucc j : M))
      (top_span E) (fun i j => (hE.2.2.2 (Fin.last s).castSucc i j).trans hpr) K (hK.mono Q hpr)
    exact hsmall.mono D (le_add_of_nonneg_right (show 0 ≤ (v+C)^C by positivity))
  · exact avoids_through D E.filtration Q φ π hi (real_surjective π B hB) T S a b hobs K hz
  · rw [hy] at hg
    have hpre := split_preimage E Q π (proj_filtered E Q hQF) B hbf hB hr hH
      (hE.1.trans hpr) (hQ.1.trans hpr) hb y K (hg.mono Q hH hpr)
    have him := split_image E D φ hφ hu hH (hE.1.trans hpu) (hD.1.trans hpu)
      (hhi.mono E D hpu) _ _ hpre
    have hclose := split_outer D hc w hw hv hH (hD.mono D hpv) (ho.mono D hH hpv) him
    rw [htraj] at hclose
    exact hclose.mono D hH (le_add_of_nonneg_left (show 0 ≤ ((r+2)^4+2)^4 by positivity))

end Chowla.StepDrop
end
end

-- Chowla.StepDrop.Induction
/-! # Fixed-degree induction

All cost bounds are uniform in the dimension. Each invocation consumes
one filtration level. It never iterates according to the dimension of
a subgroup. -/

noncomputable section

noncomputable section
open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s+1) d)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem Branch.close {b C : ℕ} (hb : 2 ≤ b) (ih : Criterion.{u} s b)
    (hm : ProductLaw.{u} (s+1) C) (w : Fin d → ℕ)
    (hw : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    {T : D.Niltest wt} {H p : ℝ}
    (hp : 1 ≤ p) (hD : D.GeometryComplexityLE p) (hH : Real.exp ((p+b)^b) ≤ H)
    (B : Branch D T H p) : Conclusion D T H (closeCost C ((p+b)^b)) := by
  have hp' : 0 ≤ p := by linarith
  have hH' := (Real.exp_pos _).trans_le hH
  have hg := growth hb hp'
  have hrec := ih B.Q B.w B.adapted B.S B.a B.q B.n p H hp B.complexity hH
    B.shift B.pos B.stride B.lower B.upper B.bias
  exact close_diagram D B.E B.Q hm w hw (hp'.trans hg) hH'
    (hD.mono D hg) (B.cost.mono B.E hg) (B.complexity.1.mono B.Q hg) B.top B.φ B.filtered
    B.inj (B.embedding.mono B.E D hg) (B.projection.mono B.E B.Q hg) T B.S
    B.left B.right B.obs B.Y B.curve B.X B.Z (B.outer.mono D hH' hg) B.exactness hrec

theorem step_budget (a b C : ℕ) :
    ∃ A : ℕ, 2 ≤ A ∧ ∀ p : ℝ, 0 ≤ p →
      ((p+a)^a+b)^b ≤ (p+A)^A ∧ closeCost C (((p+a)^a+b)^b) ≤ (p+A)^A := by
  obtain ⟨D,hD,hclose⟩ := close_budget C
  let P : Polynomial ℕ := ((Polynomial.X + Polynomial.C a)^a + Polynomial.C b)^b
  obtain ⟨A,hA,h⟩ := exists_natPolynomial_eval_budget ((P+Polynomial.C D)^D)
  refine ⟨A,hA,?_⟩
  intro p hp
  let r := ((p+a)^a+b)^b
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hcost : (r+D)^D ≤ (p+A)^A := by
    simpa [r,P,Polynomial.eval₂_pow] using h p hp
  exact ⟨(growth hD hr).trans hcost,(hclose r hr).trans hcost⟩

theorem step {a b : ℕ} (ha : 2 ≤ a) (hstep : Single.{u} s a)
    (hb : 2 ≤ b) (ih : Criterion.{u} s b) :
    ∃ C : ℕ, 2 ≤ C ∧ Criterion.{u} (s+1) C := by
  obtain ⟨C,_,hm⟩ := product_law.{u} (s+1)
  obtain ⟨A,hA,hcost⟩ := step_budget a b C
  apply of_centered hA
  intro L _ _ d _ _ _ _ D w hw T n p H hp hT hH hn hn' hB
  have hp' : 0 ≤ p := by linarith
  have hg := growth ha hp'
  obtain ⟨h₂,h₃⟩ := hcost p hp'
  have hH₂ := (Real.exp_le_exp.mpr h₂).trans hH
  have hH₁ := (Real.exp_le_exp.mpr (growth hb (hp'.trans hg))).trans hH₂
  obtain ⟨U,hU,⟨B⟩⟩ := hstep D w hw T n p H hp hT hH₁ hn hn' hB
  have hU' := B.close D hb ih hm w hw (hp.trans hg) (hT.1.mono D hg) hH₂
  exact (hU.transfer D hU').mono D ((Real.exp_pos _).trans_le hH) h₃

theorem criterion_of_single
    (h : ∀ n, ∃ C : ℕ, 2 ≤ C ∧ Single.{u} n C) (s : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ Criterion.{u} s C := by
  induction s with
  | zero => exact ⟨2,le_rfl,zero⟩
  | succ n ih =>
    obtain ⟨a,ha,hs⟩ := h n
    obtain ⟨b,hb,hi⟩ := ih
    exact step ha hs hb hi

end Chowla.StepDrop
end
end
