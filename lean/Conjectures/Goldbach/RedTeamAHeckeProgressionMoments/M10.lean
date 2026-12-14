import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Module.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Ring.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.Group.Hom.End
import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Data.Int.GCD
import Mathlib.Algebra.CharP.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.FractionalIdeal.Operations
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments.M01

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- RamanujanPetersson.Modular.Deuring.Exists.CM.GoodModel
section
noncomputable section
namespace RamanujanPetersson.CM
section Aux
variable {K : Type*} [Field K] (B : ValuationSubring K)
theorem natCast_ne_zero_of_residue {n : ℕ} (h : (n : IsLocalRing.ResidueField B) ≠ 0) :
    (n : K) ≠ 0 := by
  intro hn
  apply h
  have : (n : B) = 0 := Subtype.ext (by simpa using hn)
  rw [← map_natCast (IsLocalRing.residue B), this]; simp
theorem isUnit_natCast_of_residue {n : ℕ} (h : (n : IsLocalRing.ResidueField B) ≠ 0) :
    IsUnit (n : B) := by
  by_contra hu
  exact h (by
    rw [← map_natCast (IsLocalRing.residue B)]; exact (IsLocalRing.residue_eq_zero_iff _).2 hu)
theorem mem_of_pow_mem {x : K} {n : ℕ} (hn : n ≠ 0) (h : x ^ n ∈ B) : x ∈ B := by
  rw [← B.valuation_le_one_iff] at h ⊢
  rw [map_pow] at h
  exact le_of_pow_le_pow_left₀ hn zero_le (by simpa using h)
theorem inv_natCast_mem {n : ℕ} (h : (n : IsLocalRing.ResidueField B) ≠ 0) :
    ((n : ℕ) : K)⁻¹ ∈ B := by
  obtain ⟨v, hv⟩ := isUnit_natCast_of_residue B h
  have hv' : ((v : B) : K) = (n : K) := by
    have := congrArg Subtype.val hv; simpa using this
  have hmul : (((v⁻¹ : Bˣ) : B) : K) * (n : K) = 1 := by
    have := congrArg (fun x : B => (x : K)) (Units.inv_mul v)
    change ((((v⁻¹ : Bˣ) : B) * (v : B) : B) : K) = ((1 : B) : K) at this
    rw [show ((1 : B) : K) = 1 from rfl, show ((((v⁻¹ : Bˣ) : B) * (v : B) : B) : K) =
      (((v⁻¹ : Bˣ) : B) : K) * ((v : B) : K) from rfl, hv'] at this
    exact this
  have h1 : (((v⁻¹ : Bˣ) : B) : K) = ((n : ℕ) : K)⁻¹ := eq_inv_of_mul_eq_one_left hmul
  rw [← h1]; exact ((v⁻¹ : Bˣ) : B).2
end Aux
theorem exists_goodModel {K : Type*} [Field K] [IsAlgClosed K] (B : ValuationSubring K)
    (h2 : (2 : IsLocalRing.ResidueField B) ≠ 0) (h3 : (3 : IsLocalRing.ResidueField B) ≠ 0)
    (E : WeierstrassCurve K) [E.IsElliptic] (hj : E.j ∈ B) :
    ∃ (E₁ : WeierstrassCurve B) (C : WeierstrassCurve.VariableChange K),
      C • E = E₁.map B.subtype ∧ (E₁.map (IsLocalRing.residue B)).Δ ≠ 0 := by
  have hK2 : (2 : K) ≠ 0 := by
    simpa using natCast_ne_zero_of_residue B (n := 2) (by simpa using h2)
  have hK3 : (3 : K) ≠ 0 := by
    simpa using natCast_ne_zero_of_residue B (n := 3) (by simpa using h3)
  let : Invertible (2 : K) := invertibleOfNonzero hK2
  let : Invertible (3 : K) := invertibleOfNonzero hK3
  open WeierstrassCurve in
  obtain ⟨u0, hu0⟩ := IsAlgClosed.exists_pow_nat_eq (E.toShortNF • E).Δ (n := 12) (by norm_num)
  have hΔ0 : (E.toShortNF • E).Δ ≠ 0 := (E.toShortNF • E).Δ'.ne_zero
  have hu0ne : u0 ≠ 0 := by rintro rfl; exact hΔ0 (by rw [← hu0]; norm_num)
  set Es := E.toShortNF • E with hEs
  have : Es.IsShortNF := E.toShortNF_spec
  let C₁ : WeierstrassCurve.VariableChange K := ⟨Units.mk0 u0 hu0ne, 0, 0, 0⟩
  set E' := C₁ • Es with hE'
  have hΔ : E'.Δ = 1 := by
    rw [hE', WeierstrassCurve.variableChange_Δ]
    rw [← hu0]
    simp [C₁, hu0ne]
  have ha1 : E'.a₁ = 0 := by simp [hE', C₁, WeierstrassCurve.variableChange_a₁]
  have ha2 : E'.a₂ = 0 := by simp [hE', C₁, WeierstrassCurve.variableChange_a₂]
  have ha3 : E'.a₃ = 0 := by simp [hE', C₁, WeierstrassCurve.variableChange_a₃]
  have hjE : E'.j = E.j := by
    exact (WeierstrassCurve.variableChange_j Es C₁).trans
      (WeierstrassCurve.variableChange_j E E.toShortNF)
  have hc4 : E'.c₄ = -48 * E'.a₄ := by
    simp [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, ha1, ha2, ha3]; ring
  have hΔeq : E'.Δ = -(64 * E'.a₄ ^ 3) - 432 * E'.a₆ ^ 2 := by
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈, ha1, ha2, ha3]; ring
  have hj3 : (-48 * E'.a₄) ^ 3 ∈ B := by
    have : E'.j = E'.c₄ ^ 3 := by
      simp [WeierstrassCurve.j, WeierstrassCurve.Δ', hΔ]
    rw [← hc4, ← this, hjE]; exact hj
  have n48 : ((48 : ℕ) : IsLocalRing.ResidueField B) ≠ 0 := by
    have : ((48 : ℕ) : IsLocalRing.ResidueField B) = 2 ^ 4 * 3 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero _ h2) h3
  have n432 : ((432 : ℕ) : IsLocalRing.ResidueField B) ≠ 0 := by
    have : ((432 : ℕ) : IsLocalRing.ResidueField B) = 2 ^ 4 * 3 ^ 3 := by norm_num
    rw [this]; exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
  have k48 : (48 : K) ≠ 0 := by simpa using natCast_ne_zero_of_residue B n48
  have k432 : (432 : K) ≠ 0 := by simpa using natCast_ne_zero_of_residue B n432
  have i48 := inv_natCast_mem B n48
  have i432 := inv_natCast_mem B n432
  have h4 : E'.a₄ ∈ B := by
    have := mem_of_pow_mem B (by norm_num) hj3
    have h := mul_mem this (neg_mem i48)
    convert h using 1
    push_cast
    field_simp
  have h6 : E'.a₆ ∈ B := by
    refine mem_of_pow_mem B (n := 2) (by norm_num) ?_
    have h :=
      mul_mem (sub_mem (neg_mem (one_mem B)) (mul_mem (natCast_mem B 64) (pow_mem h4 3))) i432
    convert h using 1
    push_cast
    have := hΔeq
    rw [hΔ] at this
    field_simp
    linear_combination this
  let E₁ : WeierstrassCurve B := ⟨0, 0, 0, ⟨E'.a₄, h4⟩, ⟨E'.a₆, h6⟩⟩
  have hmap : E₁.map B.subtype = E' := by
    ext <;> simp [E₁, ha1, ha2, ha3]
  refine ⟨E₁, C₁ * E.toShortNF, ?_, ?_⟩
  · rw [mul_smul, hmap]
  · have h1 : E₁.Δ = 1 := by
      apply (Subtype.val_injective : Function.Injective B.subtype)
      have := WeierstrassCurve.map_Δ E₁ B.subtype
      rw [hmap, hΔ] at this
      exact this.symm.trans rfl
    rw [WeierstrassCurve.map_Δ, h1]; simp
end RamanujanPetersson.CM
end
end

-- RamanujanPetersson.EllipticCurve.Reduction.Normalize
section
noncomputable section
open Polynomial
open scoped Polynomial.Bivariate
namespace WeierstrassCurve.Affine
variable {k : Type*} [Field k] (W : WeierstrassCurve.Affine k)
theorem evalEval_modByMonic_polynomial (F : k[X][Y]) {x y : k} (h : W.Equation x y) :
    (F %ₘ W.polynomial).evalEval x y = F.evalEval x y := by
  have h1 := Polynomial.modByMonic_add_div F W.polynomial
  have h2 : W.polynomial.evalEval x y = 0 := h
  conv_rhs => rw [← h1]
  simp [Polynomial.evalEval, Polynomial.eval_add, Polynomial.eval_mul] at h2 ⊢
  simp [h2]
theorem natDegree_modByMonic_polynomial_le (F : k[X][Y]) :
    (F %ₘ W.polynomial).natDegree ≤ 1 := by
  have h := Polynomial.natDegree_modByMonic_lt F W.monic_polynomial
    (by intro h; have := W.natDegree_polynomial; rw [h] at this; simp at this)
  rw [W.natDegree_polynomial] at h
  omega
theorem norm_ne_zero (a b : k[X]) (h : a ≠ 0 ∨ b ≠ 0) :
    a ^ 2 - a * b * (C W.a₁ * X + C W.a₃) -
      b ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) ≠ 0 := by
  intro hN
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := by simpa using h
    simp only [mul_zero, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, pow_eq_zero_iff] at hN
    exact ha hN
  have hf : (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆ : k[X]).natDegree = 3 := by
    compute_degree!
  have hf0 : (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆ : k[X]) ≠ 0 := by
    intro h0; rw [h0] at hf; simp at hf
  have hL : (C W.a₁ * X + C W.a₃ : k[X]).natDegree ≤ 1 := by compute_degree
  have hbf : (b ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)).natDegree
      = 2 * b.natDegree + 3 := by
    rw [natDegree_mul (pow_ne_zero _ hb) hf0, natDegree_pow, hf]
  by_cases ha : a = 0
  · subst ha
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, sub_self,
      zero_sub, neg_eq_zero, mul_eq_zero, pow_eq_zero_iff] at hN
    rcases hN with h | h
    · exact hb h
    · exact hf0 h
  have hab : (a * b * (C W.a₁ * X + C W.a₃)).natDegree ≤ a.natDegree + b.natDegree + 1 := by
    refine (natDegree_mul_le).trans ?_
    have := natDegree_mul_le (p := a) (q := b)
    omega
  have ha2 : (a ^ 2).natDegree = 2 * a.natDegree := by rw [natDegree_pow]
  have key : a ^ 2 = a * b * (C W.a₁ * X + C W.a₃) +
      b ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) := by
    linear_combination hN
  rcases le_or_gt a.natDegree (b.natDegree + 1) with hd | hd
  · have e : b ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆) =
        a ^ 2 - a * b * (C W.a₁ * X + C W.a₃) := by linear_combination -hN
    have := natDegree_sub_le (a ^ 2) (a * b * (C W.a₁ * X + C W.a₃))
    rw [← e, hbf, ha2] at this
    have := max_le_iff.2 (⟨by omega, by omega⟩ : 2 * a.natDegree ≤ 2 * b.natDegree + 2 ∧
      (a * b * (C W.a₁ * X + C W.a₃)).natDegree ≤ 2 * b.natDegree + 2)
    omega
  · have := natDegree_add_le (a * b * (C W.a₁ * X + C W.a₃))
      (b ^ 2 * (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆))
    rw [← key, ha2, hbf] at this
    have h3 : max (a * b * (C W.a₁ * X + C W.a₃)).natDegree (2 * b.natDegree + 3) <
        2 * a.natDegree := max_lt (by omega) (by omega)
    omega
theorem finite_setOf_evalEval_eq_zero {p : k[X][Y]} (hp : p ≠ 0) (hdeg : p.natDegree ≤ 1) :
    {x : k | ∃ y, W.Equation x y ∧ p.evalEval x y = 0}.Finite := by
  set a := p.coeff 0
  set b := p.coeff 1
  have hpe : p = C b * X + C a := Polynomial.eq_X_add_C_of_natDegree_le_one hdeg
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hp; rw [hpe, hc.1, hc.2]; simp
  refine (Polynomial.finite_setOfPred_isRoot (W.norm_ne_zero a b hab)).subset ?_
  rintro x ⟨y, hxy, h0⟩
  rw [hpe] at h0
  simp only [evalEval, eval_add, eval_mul, eval_C, eval_X] at h0
  have hE := (W.equation_iff' x y).1 hxy
  have hay : a.eval x = - (b.eval x * y) := by linear_combination h0
  simp only [Set.mem_ofPred_eq, IsRoot, eval_sub, eval_mul, eval_pow, eval_add, eval_X, eval_C]
  rw [hay]
  linear_combination (b.eval x)^2 * hE
end WeierstrassCurve.Affine
namespace ValuationSubring
variable {K : Type*} [Field K] (O : ValuationSubring K)
theorem exists_integral_scaling {ι : Type*} [Finite ι] (F : ι → K[X][Y]) (hF : ∃ i, F i ≠ 0) :
    ∃ (c : K) (G : ι → O[X][Y]), c ≠ 0 ∧
      (∀ i, (G i).map (mapRingHom O.subtype) = C (C c) * F i) ∧
      ∃ i, (G i).map (mapRingHom (IsLocalRing.residue O)) ≠ 0 := by
  classical
  have := Fintype.ofFinite ι
  set T : Finset K := Finset.univ.biUnion fun i => (F i).support.biUnion fun j =>
    ((F i).coeff j).support.image fun l => ((F i).coeff j).coeff l with hT
  have hmemT : ∀ i j l, ((F i).coeff j).coeff l ≠ 0 → ((F i).coeff j).coeff l ∈ T := by
    intro i j l h
    simp only [hT, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Polynomial.mem_support_iff]
    exact ⟨i, j, by
      intro h0; apply h; rw [h0]; simp, l, h, rfl⟩
  obtain ⟨i₀, hi₀⟩ := hF
  have hne : ∃ j, (F i₀).coeff j ≠ 0 := by
    by_contra hc; push Not at hc; exact hi₀ (by ext j; simp [hc])
  obtain ⟨j₀, hj₀⟩ := hne
  have hne2 : ∃ l, ((F i₀).coeff j₀).coeff l ≠ 0 := by
    by_contra hc; push Not at hc; exact hj₀ (by ext j; simp [hc])
  obtain ⟨l₀, hl₀⟩ := hne2
  have hTne : T.Nonempty := ⟨_, hmemT _ _ _ hl₀⟩
  obtain ⟨m, hmT, hmax⟩ := Finset.exists_max_image T O.valuation hTne
  have hm0 : m ≠ 0 := by
    simp only [hT, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Polynomial.mem_support_iff] at hmT
    obtain ⟨i, j, -, l, hl, rfl⟩ := hmT
    exact hl
  have hcoef : ∀ i j l, m⁻¹ * ((F i).coeff j).coeff l ∈ O := by
    intro i j l
    by_cases h : ((F i).coeff j).coeff l = 0
    · rw [h]; simp
    · apply O.mem_of_valuation_le_one
      rw [map_mul, map_inv₀]
      have := hmax _ (hmemT i j l h)
      have hv : O.valuation m ≠ 0 := by simpa using hm0
      rw [inv_mul_le_iff₀ (zero_lt_iff.2 hv)]
      simpa using this
  have hlift : ∀ i, (C (C m⁻¹) * F i : K[X][Y]) ∈
      Polynomial.lifts (Polynomial.mapRingHom O.subtype) := by
    intro i
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro j
    rw [Polynomial.coeff_C_mul]
    have : (C m⁻¹ * (F i).coeff j : K[X]) ∈ Polynomial.lifts O.subtype := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro l
      rw [Polynomial.coeff_C_mul]
      exact ⟨⟨_, hcoef i j l⟩, rfl⟩
    exact (Polynomial.mem_lifts _).1 this |>.imp fun q hq => hq
  choose G hG using fun i => (Polynomial.mem_lifts _).1 (hlift i)
  obtain ⟨i₁, j₁, l₁, hm⟩ : ∃ i j l, ((F i).coeff j).coeff l = m := by
    simp only [hT, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Polynomial.mem_support_iff] at hmT
    obtain ⟨i, j, -, l, -, h⟩ := hmT
    exact ⟨i, j, l, h⟩
  refine ⟨m⁻¹, G, inv_ne_zero hm0, hG, i₁, ?_⟩
  intro h0
  have h1 : (((G i₁).coeff j₁).coeff l₁ : O) = 1 := by
    apply Subtype.ext
    have := congrArg (fun q : K[X][Y] => (q.coeff j₁).coeff l₁) (hG i₁)
    simp only [Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_C_mul] at this
    rw [hm, inv_mul_cancel₀ hm0] at this
    simpa using this
  have h2 := congrArg (fun q : (IsLocalRing.ResidueField O)[X][Y] => (q.coeff j₁).coeff l₁) h0
  simp only [Polynomial.coeff_map, Polynomial.coe_mapRingHom, h1, map_one] at h2
  simp at h2
end ValuationSubring
end
end

-- RamanujanPetersson.EllipticCurve.Reduction.AlgClosed
section
noncomputable section
namespace ValuationSubring
variable {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K)
open Polynomial in
theorem exists_eq_prod_X_sub_C {f : A[X]} (hf : f.Monic) :
    ∃ m : Multiset A, f = (m.map fun a => X - C a).prod := by
  classical
  set g : K[X] := f.map (algebraMap A K) with hg
  have gm : g.Monic := hf.map _
  obtain ⟨m, hm⟩ := splits_iff_exists_multiset.mp (IsAlgClosed.splits g)
  rw [gm.leadingCoeff, C_1, one_mul] at hm
  have hmem : ∀ r ∈ m, ∃ a : A, (a : K) = r := by
    intro r hr
    have hroot : g.IsRoot r := by
      rw [hm]
      simp only [IsRoot.def, eval_multiset_prod, Multiset.map_map, Function.comp_apply, eval_sub,
        eval_X, eval_C, Multiset.prod_eq_zero_iff, Multiset.mem_map]
      exact ⟨r, hr, by simp⟩
    have hint : IsIntegral A r := ⟨f, hf, by
      rw [← aeval_def, aeval_def, eval₂_eq_eval_map]; exact hroot⟩
    exact IsIntegrallyClosed.isIntegral_iff.mp hint
  choose! φ hφ using hmem
  refine ⟨m.map φ, Polynomial.map_injective (algebraMap A K)
    (FaithfulSMul.algebraMap_injective A K) ?_⟩
  rw [← hg, hm, Polynomial.map_multiset_prod, Multiset.map_map, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun r hr => ?_
  simp [hφ r hr]
open Polynomial IsLocalRing in
theorem isAlgClosed_residueField' : IsAlgClosed (IsLocalRing.ResidueField A) := by
  refine IsAlgClosed.of_exists_root _ fun p hpm hirr => ?_
  obtain ⟨f, hfp, -, hfm⟩ := lifts_and_degree_eq_and_monic
    (f := residue A) (p := p) ((Polynomial.lifts_iff_coeff_lifts _).2
      fun n => residue_surjective _) hpm
  obtain ⟨m, rfl⟩ := exists_eq_prod_X_sub_C A hfm
  have hs : p.Splits := by
    rw [← hfp, Polynomial.map_multiset_prod, Multiset.map_map]
    refine Splits.multisetProd fun q hq => ?_
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.mp hq
    simp
  obtain ⟨x, hx⟩ := hs.exists_eval_eq_zero (by
    have := hirr.natDegree_pos
    intro h; rw [degree_eq_natDegree hirr.ne_zero] at h; simp_all)
  exact ⟨x, hx⟩
instance : Infinite (IsLocalRing.ResidueField A) := by
  have := isAlgClosed_residueField' A
  infer_instance
open Polynomial IsLocalRing in
instance henselianLocalRing_of_isAlgClosed : HenselianLocalRing A where
  is_henselian f hf a₀ h₀ _ := by
    obtain ⟨m, rfl⟩ := exists_eq_prod_X_sub_C A hf
    have h : residue A (eval a₀ (m.map fun a => X - C a).prod) = 0 :=
      (residue_eq_zero_iff _).2 h₀
    rw [eval_multiset_prod, Multiset.map_map, map_multiset_prod, Multiset.map_map,
      Multiset.prod_eq_zero_iff, Multiset.mem_map] at h
    obtain ⟨a, ha, h⟩ := h
    refine ⟨a, ?_, ?_⟩
    · rw [IsRoot, eval_multiset_prod, Multiset.prod_eq_zero_iff]
      exact Multiset.mem_map.2 ⟨_, Multiset.mem_map.2 ⟨a, ha, rfl⟩, by simp⟩
    · have : a₀ - a ∈ maximalIdeal A := by
        rw [← residue_eq_zero_iff]; simpa using h
      simpa using (maximalIdeal A).neg_mem this
end ValuationSubring
end
end

-- RamanujanPetersson.Modular.Deuring.PrimForms
section
noncomputable section
namespace RamanujanPetersson
open Finset
def hurwitzPrim (N : ℤ) : ℚ :=
  ∑ x ∈ Finset.Icc (1 : ℤ) N ×ˢ Finset.Icc (-N) N ×ˢ Finset.Icc (1 : ℤ) N with
    IsReducedForm x.1 x.2.1 x.2.2 ∧ 4 * x.1 * x.2.2 - x.2.1 ^ 2 = N ∧
      Int.gcd (Int.gcd x.1 x.2.1) x.2.2 = 1,
    hurwitzWeight x.1 x.2.1 x.2.2
def formGcd (a b c : ℤ) : ℤ := (Int.gcd (Int.gcd a b) c : ℤ)
lemma formGcd_mul (f a b c : ℤ) (hf : 0 < f) :
    formGcd (f * a) (f * b) (f * c) = f * formGcd a b c := by
  unfold formGcd
  have e1 : (Int.gcd (f * a) (f * b) : ℤ) = f * (Int.gcd a b : ℤ) := by
    rw [Int.gcd_mul_left]; push_cast; rw [abs_of_pos hf]
  rw [e1, Int.gcd_mul_left]
  push_cast; rw [abs_of_pos hf]
lemma formGcd_dvd (a b c : ℤ) :
    formGcd a b c ∣ a ∧ formGcd a b c ∣ b ∧ formGcd a b c ∣ c := by
  unfold formGcd
  refine ⟨(Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_left _ _),
    (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right _ _), Int.gcd_dvd_right _ _⟩
lemma formGcd_pos (a b c : ℤ) (ha : 0 < a) : 0 < formGcd a b c := by
  unfold formGcd
  have : Int.gcd (Int.gcd a b) c ≠ 0 := by
    intro h
    have h1 := (Int.gcd_eq_zero_iff.1 h).1
    have h2 := (Int.gcd_eq_zero_iff.1 (Nat.cast_eq_zero.1 h1)).1
    omega
  exact Int.natCast_pos.2 (Nat.pos_of_ne_zero this)
lemma formGcd_eq_one_iff (a b c : ℤ) :
    Int.gcd (Int.gcd a b) c = 1 ↔ formGcd a b c = 1 := by
  unfold formGcd; exact_mod_cast Iff.rfl
lemma weight_mul (f a b c : ℤ) (hf : 0 < f) :
    hurwitzWeight (f * a) (f * b) (f * c) = hurwitzWeight a b c := by
  have hf' : f ≠ 0 := hf.ne'
  simp [hurwitzWeight, hf']
lemma reduced_mul (f a b c : ℤ) (hf : 0 < f) :
    IsReducedForm (f * a) (f * b) (f * c) ↔ IsReducedForm a b c := by
  unfold IsReducedForm
  rw [abs_mul, abs_of_pos hf]
  have h1 : 0 < f * a ↔ 0 < a := mul_pos_iff_of_pos_left hf
  have h2 : f * |b| ≤ f * a ↔ |b| ≤ a := mul_le_mul_iff_of_pos_left hf
  have h3 : f * a ≤ f * c ↔ a ≤ c := mul_le_mul_iff_of_pos_left hf
  have h4 : f * |b| = f * a ↔ |b| = a := mul_right_inj' hf.ne'
  have h5 : f * a = f * c ↔ a = c := mul_right_inj' hf.ne'
  have h6 : 0 ≤ f * b ↔ 0 ≤ b := mul_nonneg_iff_of_pos_left hf
  rw [h1, h2, h3, h4, h5, h6]
lemma reduced_box (a b c D : ℤ) (h : IsReducedForm a b c) (hD : 4 * a * c - b ^ 2 = D) :
    a ∈ Finset.Icc (1 : ℤ) D ∧ b ∈ Finset.Icc (-D) D ∧ c ∈ Finset.Icc (1 : ℤ) D := by
  obtain ⟨ha, hb, hac, -⟩ := h
  have hc : 0 < c := by omega
  have hb2 : b ^ 2 ≤ a ^ 2 := by
    have := abs_le.1 hb
    nlinarith [sq_abs b]
  have haD : a ≤ D := by nlinarith
  have hb' := abs_le.1 hb
  simp only [Finset.mem_Icc]
  refine ⟨⟨by omega, haD⟩, ⟨by linarith, by linarith⟩, ⟨by omega, by nlinarith⟩⟩
theorem hurwitz_eq_sum_prim (N : ℤ) (hN : 0 < N) :
    hurwitz N = ∑ f ∈ Finset.Icc (1 : ℤ) N with f ^ 2 ∣ N, hurwitzPrim (N / f ^ 2) := by
  unfold hurwitz hurwitzPrim
  rw [ite_eq_right hN.ne', Finset.sum_sigma']
  symm
  refine Finset.sum_bij' (fun p _ => (p.1 * p.2.1, p.1 * p.2.2.1, p.1 * p.2.2.2))
    (fun x _ => ⟨formGcd x.1 x.2.1 x.2.2, (x.1 / formGcd x.1 x.2.1 x.2.2,
      x.2.1 / formGcd x.1 x.2.1 x.2.2, x.2.2 / formGcd x.1 x.2.1 x.2.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨f, a, b, c⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product] at hp
    obtain ⟨⟨⟨hf1, hfN⟩, hfd⟩, -, hred, hdisc, -⟩ := hp
    have hf : 0 < f := hf1
    obtain ⟨k, hk⟩ := hfd
    have hkd : N / f ^ 2 = k := by
      rw [hk]; exact Int.mul_ediv_cancel_left _ (by positivity)
    rw [hkd] at hdisc
    have hred' := (reduced_mul f a b c hf).2 hred
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    refine ⟨?_, hred', ?_⟩
    · exact reduced_box _ _ _ N hred' (by rw [hk, ← hdisc]; ring) |>.elim fun h1 h2 => by
        simp only [Finset.mem_Icc] at h1 h2 ⊢
        exact ⟨h1, h2.1, h2.2⟩
    · rw [hk, ← hdisc]; ring
  · rintro ⟨a, b, c⟩ hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
    obtain ⟨-, hred, hdisc⟩ := hx
    have hpos := formGcd_pos a b c hred.1
    obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩⟩ := formGcd_dvd a b c
    generalize hg : formGcd a b c = g at *
    subst ha' hb' hc'
    rw [formGcd_mul g a' b' c' hpos] at hg
    have hprim : formGcd a' b' c' = 1 := by
      have : g * formGcd a' b' c' = g * 1 := by rw [hg, mul_one]
      exact mul_left_cancel₀ hpos.ne' this
    have hred' := (reduced_mul g a' b' c' hpos).1 hred
    have hD : 4 * a' * c' - b' ^ 2 = N / g ^ 2 := by
      have h2 : g ^ 2 * (4 * a' * c' - b' ^ 2) = N := by rw [← hdisc]; ring
      rw [← h2, Int.mul_ediv_cancel_left _ (by positivity)]
    have hdvd : g ^ 2 ∣ N := ⟨4 * a' * c' - b' ^ 2, by rw [← hdisc]; ring⟩
    have hNpos : 0 < N / g ^ 2 := by
      have := Int.ediv_pos_of_pos_of_dvd hN (by positivity) hdvd
      exact this
    have hgN : g ≤ N := by
      have : g ^ 2 ≤ N := Int.le_of_dvd hN hdvd
      nlinarith
    have hbox := reduced_box a' b' c' _ hred' hD
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product]
    simp only [Finset.mem_Icc] at hbox
    rw [Int.mul_ediv_cancel_left _ hpos.ne', Int.mul_ediv_cancel_left _ hpos.ne',
      Int.mul_ediv_cancel_left _ hpos.ne']
    refine ⟨⟨⟨hpos, hgN⟩, hdvd⟩, hbox, hred', hD, (formGcd_eq_one_iff _ _ _).2 hprim⟩
  · rintro ⟨f, a, b, c⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_product] at hp
    obtain ⟨⟨⟨hf1, hfN⟩, hfd⟩, -, hred, hdisc, hprim⟩ := hp
    have hf : 0 < f := hf1
    have hp1 := (formGcd_eq_one_iff _ _ _).1 hprim
    have hG : formGcd (f * a) (f * b) (f * c) = f := by rw [formGcd_mul _ _ _ _ hf, hp1, mul_one]
    simp only [hG, Int.mul_ediv_cancel_left _ hf.ne']
  · rintro ⟨a, b, c⟩ hx
    obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩⟩ := formGcd_dvd a b c
    have hpos : 0 < formGcd a b c := by
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hx
      exact formGcd_pos a b c hx.2.1.1
    generalize formGcd a b c = g at *
    subst ha' hb' hc'
    simp only [Int.mul_ediv_cancel_left _ hpos.ne']
  · rintro ⟨f, a, b, c⟩ hp
    exact (weight_mul f a b c (by
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc] at hp; exact hp.1.1.1)).symm
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Bridge.QuadOrder
section
noncomputable section
namespace RamanujanPetersson
def quadNorm (s m : ℤ) (p : ℤ × ℤ) : ℤ := p.1 ^ 2 + s * p.1 * p.2 + m * p.2 ^ 2
def unitCount (N : ℤ) : ℕ := if N = 3 then 6 else if N = 4 then 4 else 2
variable {R : Type*} [CommRing R]
lemma quadNorm_mul (s m : ℤ) (x y x' y' : ℤ) :
    quadNorm s m (x * x' - m * y * y', x * y' + x' * y + s * y * y') =
      quadNorm s m (x, y) * quadNorm s m (x', y') := by
  simp only [quadNorm]; ring
lemma four_quadNorm (s m : ℤ) (p : ℤ × ℤ) :
    4 * quadNorm s m p = (2 * p.1 + s * p.2) ^ 2 + (4 * m - s ^ 2) * p.2 ^ 2 := by
  simp only [quadNorm]; ring
lemma quadNorm_nonneg (s m : ℤ) (hN : 0 < 4 * m - s ^ 2) (p : ℤ × ℤ) : 0 ≤ quadNorm s m p := by
  have := four_quadNorm s m p
  nlinarith [sq_nonneg (2 * p.1 + s * p.2), sq_nonneg p.2]
def coordMap (ω : R) (p : ℤ × ℤ) : R := (p.1 : R) + (p.2 : R) * ω
lemma coordMap_mul (ω : R) (s m : ℤ) (hω : ω ^ 2 = s * ω - m) (x y x' y' : ℤ) :
    coordMap ω (x, y) * coordMap ω (x', y') =
      coordMap ω (x * x' - m * y * y', x * y' + x' * y + s * y * y') := by
  simp only [coordMap]
  push_cast
  linear_combination (y * y' : R) * hω
lemma isUnit_coordMap_iff (ω : R) (s m : ℤ) (hω : ω ^ 2 = s * ω - m)
    (hN : 0 < 4 * m - s ^ 2) (hb : Function.Bijective (coordMap ω)) (p : ℤ × ℤ) :
    IsUnit (coordMap ω p) ↔ quadNorm s m p = 1 := by
  obtain ⟨x, y⟩ := p
  constructor
  · rintro ⟨u, hu⟩
    have huv := u.mul_inv
    obtain ⟨⟨x', y'⟩, hq⟩ := hb.2 (↑u⁻¹ : R)
    have h1 : coordMap ω (x * x' - m * y * y', x * y' + x' * y + s * y * y') =
        coordMap ω (1, 0) := by
      rw [← coordMap_mul ω s m hω, hq, ← hu, huv]
      simp [coordMap]
    have h2 := hb.1 h1
    have h3 := congrArg (quadNorm s m) h2
    rw [quadNorm_mul] at h3
    have h4 : quadNorm s m (1, 0) = 1 := by simp [quadNorm]
    rw [h4] at h3
    have a1 := quadNorm_nonneg s m hN (x, y)
    have a2 := quadNorm_nonneg s m hN (x', y')
    have := Int.eq_one_of_mul_eq_one_right a1 h3
    exact this
  · intro h
    refine ⟨⟨coordMap ω (x, y), coordMap ω (x + s * y, -y), ?_, ?_⟩, rfl⟩
    · rw [coordMap_mul ω s m hω]
      have : (x * (x + s * y) - m * y * (-y), x * (-y) + (x + s * y) * y + s * y * (-y)) =
          (1, 0) := by
        simp only [quadNorm] at h
        ext <;> simp <;> linarith
      rw [this]; simp [coordMap]
    · rw [mul_comm, coordMap_mul ω s m hω]
      have : (x * (x + s * y) - m * y * (-y), x * (-y) + (x + s * y) * y + s * y * (-y)) =
          (1, 0) := by
        simp only [quadNorm] at h
        ext <;> simp <;> linarith
      rw [this]; simp [coordMap]
lemma sq_eq_one_cases {z : ℤ} (h : z ^ 2 = 1) : z = 1 ∨ z = -1 := by
  have : (z - 1) * (z + 1) = 0 := by linarith [h, show (z - 1) * (z + 1) = z ^ 2 - 1 by ring]
  rcases mul_eq_zero.1 this with h | h
  · left; linarith
  · right; linarith
lemma sq_eq_zero_cases' {z : ℤ} (h : z ^ 2 = 0) : z = 0 := by simpa using h
lemma norm_y_cases (s m : ℤ) (hN : 4 ≤ 4 * m - s ^ 2 + 1) (x y : ℤ) (h : quadNorm s m (x, y) = 1) :
    y = 0 ∨ y = 1 ∨ y = -1 := by
  have h4 := four_quadNorm s m (x, y)
  rw [h] at h4
  simp only at h4
  have : y ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * x + s * y), sq_nonneg y]
  have : |y| ≤ 1 := by nlinarith [sq_abs y, abs_nonneg y]
  rcases abs_le.1 this with ⟨h1, h2⟩
  omega
lemma three_le_of_pos (s m : ℤ) (hN : 0 < 4 * m - s ^ 2) : 3 ≤ 4 * m - s ^ 2 := by
  obtain ⟨j, hj | hj⟩ : ∃ j, s = 2 * j ∨ s = 2 * j + 1 := ⟨s / 2, by omega⟩
  · subst hj
    have : 4 * m - (2 * j) ^ 2 = 4 * (m - j ^ 2) := by ring
    omega
  · subst hj
    have : 4 * m - (2 * j + 1) ^ 2 = 4 * (m - j ^ 2 - j) - 1 := by ring
    omega
lemma card_norm_one (s m : ℤ) (hN : 0 < 4 * m - s ^ 2) :
    Nat.card {p : ℤ × ℤ // quadNorm s m p = 1} = unitCount (4 * m - s ^ 2) := by
  have key : ∀ x y : ℤ, quadNorm s m (x, y) = 1 ↔
      (2 * x + s * y) ^ 2 + (4 * m - s ^ 2) * y ^ 2 = 4 := by
    intro x y
    have := four_quadNorm s m (x, y)
    simp only at this
    constructor <;> intro h <;> linarith
  have hset : ∀ T : Finset (ℤ × ℤ), (∀ p, p ∈ T ↔ quadNorm s m p = 1) →
      Nat.card {p : ℤ × ℤ // quadNorm s m p = 1} = T.card := by
    intro T hT
    rw [Nat.card_congr (Equiv.subtypeEquivRight fun p => (hT p).symm),
      Nat.card_eq_fintype_card, Fintype.card_coe]
  by_cases h3 : 4 * m - s ^ 2 = 3
  · have hs : ∃ k, s = 2 * k + 1 := by
      refine ⟨(s - 1) / 2, ?_⟩
      have : s % 2 = 1 := by
        by_contra hc
        obtain ⟨j, hj⟩ : ∃ j, s = 2 * j := ⟨s / 2, by omega⟩
        subst hj
        have : 4 * (m - j ^ 2) = 3 := by nlinarith
        omega
      omega
    obtain ⟨k, rfl⟩ := hs
    have hm : m = k ^ 2 + k + 1 := by nlinarith
    subst hm
    rw [unitCount, ite_eq_left h3]
    rw [hset {(1, 0), (-1, 0), (-k, 1), (-k - 1, 1), (k + 1, -1), (k, -1)}]
    · repeat rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega)]
      simp
    · rintro ⟨x, y⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, key]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          ring_nf
      · intro h
        have hy := norm_y_cases (2 * k + 1) (k ^ 2 + k + 1) (by omega) x y ((key x y).2 h)
        rcases hy with rfl | rfl | rfl
        · have : (2 * x) ^ 2 = 4 := by nlinarith
          have : x ^ 2 = 1 := by nlinarith
          rcases sq_eq_one_cases this with rfl | rfl <;> simp
        · have : (2 * x + (2 * k + 1)) ^ 2 = 1 := by nlinarith
          rcases sq_eq_one_cases this with h | h
          · have : x = -k := by omega
            simp [this]
          · have : x = -k - 1 := by omega
            simp [this]
        · have : (2 * x - (2 * k + 1)) ^ 2 = 1 := by nlinarith
          rcases sq_eq_one_cases this with h | h
          · have : x = k + 1 := by omega
            simp [this]
          · have : x = k := by omega
            simp [this]
  by_cases h4 : 4 * m - s ^ 2 = 4
  · have hs : ∃ k, s = 2 * k := by
      refine ⟨s / 2, ?_⟩
      have : s % 2 = 0 := by
        by_contra hc
        obtain ⟨j, hj⟩ : ∃ j, s = 2 * j + 1 := ⟨s / 2, by omega⟩
        subst hj
        have : 4 * (m - j ^ 2 - j) = 5 := by nlinarith
        omega
      omega
    obtain ⟨k, rfl⟩ := hs
    have hm : m = k ^ 2 + 1 := by nlinarith
    subst hm
    rw [unitCount, ite_eq_right h3, ite_eq_left h4]
    rw [hset {(1, 0), (-1, 0), (-k, 1), (k, -1)}]
    · repeat rw [Finset.card_insert_of_notMem (by simp [Prod.ext_iff])]
      simp
    · rintro ⟨x, y⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, key]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          ring_nf
      · intro h
        have hy := norm_y_cases (2 * k) (k ^ 2 + 1) (by omega) x y ((key x y).2 h)
        rcases hy with rfl | rfl | rfl
        · have : x ^ 2 = 1 := by nlinarith
          rcases sq_eq_one_cases this with rfl | rfl <;> simp
        · have : (2 * x + 2 * k * 1) ^ 2 = 0 := by nlinarith
          have := sq_eq_zero_cases' this
          have : x = -k := by omega
          simp [this]
        · have : (2 * x + 2 * k * (-1)) ^ 2 = 0 := by nlinarith
          have := sq_eq_zero_cases' this
          have : x = k := by omega
          simp [this]
  · rw [unitCount, ite_eq_right h3, ite_eq_right h4]
    rw [hset {(1, 0), (-1, 0)}]
    · simp
    · rintro ⟨x, y⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, key]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring_nf
      · intro h
        have hy := norm_y_cases s m (by have := three_le_of_pos s m hN; omega) x y ((key x y).2 h)
        rcases hy with rfl | rfl | rfl
        · have : x ^ 2 = 1 := by nlinarith
          rcases sq_eq_one_cases this with rfl | rfl <;> simp
        · exfalso
          have h5 : 5 ≤ 4 * m - s ^ 2 := by have := three_le_of_pos s m hN; omega
          have h' := h
          nlinarith [sq_nonneg (2 * x + s * 1)]
        · exfalso
          have h5 : 5 ≤ 4 * m - s ^ 2 := by have := three_le_of_pos s m hN; omega
          have h' := h
          nlinarith [sq_nonneg (2 * x + s * (-1))]
theorem card_units_quadOrder (ω : R) (s m : ℤ) (hω : ω ^ 2 = s * ω - m)
    (hN : 0 < 4 * m - s ^ 2) (hb : Function.Bijective (coordMap ω)) :
    Nat.card Rˣ = unitCount (4 * m - s ^ 2) := by
  rw [← card_norm_one s m hN]
  let e1 : Rˣ ≃ {r : R // IsUnit r} :=
    Equiv.ofBijective (fun u : Rˣ => (⟨u, u.isUnit⟩ : {r : R // IsUnit r}))
      ⟨fun a b h => Units.ext (congrArg Subtype.val h), fun r => ⟨r.2.unit, rfl⟩⟩
  let e2 : {p : ℤ × ℤ // IsUnit (coordMap ω p)} ≃ {r : R // IsUnit r} :=
    Equiv.subtypeEquiv (Equiv.ofBijective _ hb) fun _ => Iff.rfl
  let e3 : {p : ℤ × ℤ // IsUnit (coordMap ω p)} ≃ {p : ℤ × ℤ // quadNorm s m p = 1} :=
    Equiv.subtypeEquivRight fun p => isUnit_coordMap_iff ω s m hω hN hb p
  exact Nat.card_congr (e1.trans (e2.symm.trans e3))
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Bridge.QuadBasis
section
noncomputable section
namespace RamanujanPetersson
variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [Module.Finite ℤ R]
lemma dvd_of_mul_eq (k n : ℤ) (hk : k ≠ 0) (r : R) (h : (k : R) * r = n) : k ∣ n := by
  let : Algebra ℤ (FractionRing R) := Ring.toIntAlgebra _
  have hr : IsIntegral ℤ r := (Algebra.IsIntegral.of_finite ℤ R).isIntegral r
  have hK : IsIntegral ℤ (algebraMap R (FractionRing R) r) :=
    hr.map (algebraMap R (FractionRing R)).toIntAlgHom
  have hkK : (k : FractionRing R) ≠ 0 := by exact_mod_cast hk
  have e : algebraMap R (FractionRing R) r = ((n / k : ℚ) : FractionRing R) := by
    have : (k : FractionRing R) * algebraMap R (FractionRing R) r = n := by
      have := congrArg (algebraMap R (FractionRing R)) h
      simpa using this
    push_cast
    rw [eq_div_iff hkK, mul_comm]; exact this
  rw [e] at hK
  have hQ : IsIntegral ℤ (n / k : ℚ) :=
    (isIntegral_algHom_iff (algebraMap ℚ (FractionRing R)).toIntAlgHom
      (algebraMap ℚ (FractionRing R)).injective).1 hK
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := ℤ) (K := ℚ) hQ
  refine ⟨z, ?_⟩
  have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  have : (n : ℚ) = k * z := by
    simp only [eq_intCast] at hz
    rw [hz]; field_simp
  exact_mod_cast this
omit [IsDomain R] [CharZero R] [Module.Finite ℤ R] in
lemma coordMap_sub (ω : R) (p p' : ℤ × ℤ) :
    coordMap ω p - coordMap ω p' = coordMap ω (p.1 - p'.1, p.2 - p'.2) := by
  simp only [coordMap]; push_cast; ring
lemma exists_omega (hrank : Module.finrank ℤ R = 2) :
    ∃ ω : R, Function.Bijective (coordMap ω) := by
  have : Module.Free ℤ R := Module.free_of_finite_type_torsion_free'
  obtain ⟨L, hL⟩ : ∃ L : Submodule ℤ R, L = Submodule.span ℤ {(1 : R)} := ⟨_, rfl⟩
  have hmemL : ∀ r : R, r ∈ L ↔ ∃ n : ℤ, (n : R) = r := by
    intro r
    rw [hL, Submodule.mem_span_singleton]
    simp
  have : NoZeroSMulDivisors ℤ (R ⧸ L) := by
    refine ⟨fun {k x} h => ?_⟩
    by_cases hk : k = 0
    · exact Or.inl hk
    right
    induction x using Submodule.Quotient.induction_on with
    | H r =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hmemL] at h
      obtain ⟨n, hn⟩ := h
      have hkn : (k : R) * r = n := by rw [← zsmul_eq_mul] at *; simpa [zsmul_eq_mul] using hn.symm
      obtain ⟨z, rfl⟩ := dvd_of_mul_eq k n hk r hkn
      have : r = z := by
        have : (k : R) * (r - z) = 0 := by rw [mul_sub, hkn]; push_cast; ring
        rcases mul_eq_zero.1 this with h | h
        · exact absurd (by exact_mod_cast h) hk
        · exact sub_eq_zero.1 h
      rw [Submodule.Quotient.mk_eq_zero, hmemL]
      exact ⟨z, this.symm⟩
  have : Module.Finite ℤ (R ⧸ L) := inferInstance
  have : Module.Free ℤ (R ⧸ L) := Module.free_of_finite_type_torsion_free'
  have hL1 : Module.finrank ℤ L = 1 := by
    rw [hL]
    exact (LinearEquiv.toSpanNonzeroSingleton ℤ R (1 : R) one_ne_zero).finrank_eq.symm.trans
      (Module.finrank_self ℤ)
  have hQ1 : Module.finrank ℤ (R ⧸ L) = 1 := by
    have := Submodule.finrank_quotient_add_finrank L
    omega
  let b := Module.finBasisOfFinrankEq ℤ (R ⧸ L) hQ1
  obtain ⟨ω, hω⟩ := Submodule.mkQ_surjective L (b 0)
  refine ⟨ω, ?_, ?_⟩
  · intro p p' h
    have h0 : coordMap ω (p.1 - p'.1, p.2 - p'.2) = 0 := by
      rw [← coordMap_sub, h, sub_self]
    have h1 := congrArg (Submodule.mkQ L) h0
    have h2 : (p.2 - p'.2) • b 0 = 0 := by
      rw [← hω]
      have : Submodule.mkQ L (coordMap ω (p.1 - p'.1, p.2 - p'.2)) =
          (p.2 - p'.2) • Submodule.mkQ L ω := by
        simp only [coordMap]
        rw [map_add, show (((p.1 - p'.1 : ℤ)) : R) = ((p.1 - p'.1 : ℤ) • (1 : R)) by simp,
          show (((p.2 - p'.2 : ℤ) : R) * ω) = (p.2 - p'.2 : ℤ) • ω by simp [zsmul_eq_mul],
          map_zsmul, map_zsmul]
        have : Submodule.mkQ L (1 : R) = 0 := by
          rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
          rw [hmemL]; exact ⟨1, by simp⟩
        simp [this]
      rw [← this]; simpa using h1
    have hy : p.2 - p'.2 = 0 := by
      rcases smul_eq_zero.1 h2 with h | h
      · exact h
      · exact absurd h (b.ne_zero 0)
    have hx : ((p.1 - p'.1 : ℤ) : R) = 0 := by
      have := h0
      simp only [coordMap, hy] at this
      simpa using this
    have hx' : p.1 - p'.1 = 0 := by exact_mod_cast hx
    exact Prod.ext (by omega) (by omega)
  · intro r
    have hr : Submodule.mkQ L r = ((b.repr (Submodule.mkQ L r)) 0) • b 0 := by
      conv_lhs => rw [← b.sum_repr (Submodule.mkQ L r)]
      simp []
    set c := (b.repr (Submodule.mkQ L r)) 0
    have : r - c • ω ∈ L := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
      have : Submodule.Quotient.mk (p := L) ω = b 0 := hω
      rw [this]
      have := hr
      rw [Submodule.mkQ_apply] at this
      rw [this, sub_self]
    obtain ⟨n, hn⟩ := (hmemL _).1 this
    refine ⟨(n, c), ?_⟩
    simp only [coordMap]
    rw [hn, zsmul_eq_mul]; ring
def coordAdd (ω : R) : ℤ × ℤ →+ R where
  toFun := coordMap ω
  map_zero' := by simp [coordMap]
  map_add' p p' := by simp only [coordMap, Prod.fst_add, Prod.snd_add]; push_cast; ring
theorem quad_data (hrank : Module.finrank ℤ R = 2) (π : R) (t q : ℤ)
    (hπ : π ^ 2 = t * π - q) (hdisc : t ^ 2 < 4 * q) :
    ∃ (a c s m : ℤ) (ω : R), Function.Bijective (coordMap ω) ∧ ω ^ 2 = s * ω - m ∧
      π = a + c * ω ∧ c ≠ 0 ∧ 4 * q - t ^ 2 = c ^ 2 * (4 * m - s ^ 2) ∧ 0 < 4 * m - s ^ 2 ∧
      (Subalgebra.toSubmodule (Algebra.adjoin ℤ {π})).toAddSubgroup.index = c.natAbs := by
  obtain ⟨ω, hb⟩ := exists_omega (R := R) hrank
  obtain ⟨⟨x, y⟩, hxy⟩ := hb.2 (ω ^ 2)
  have hω : ω ^ 2 = y * ω - (-x : ℤ) := by
    rw [← hxy]; simp only [coordMap]; push_cast; ring
  obtain ⟨⟨a, c⟩, hac⟩ := hb.2 π
  have hπ' : π = a + c * ω := by rw [← hac]; rfl
  set s : ℤ := y
  set m : ℤ := -x
  have hc : c ≠ 0 := by
    rintro rfl
    have h1 : π = a := by simpa using hπ'
    rw [h1] at hπ
    have : ((a : ℤ) ^ 2 : R) = (t * a - q : ℤ) := by push_cast; exact_mod_cast hπ
    have h2 : (a : ℤ) ^ 2 = t * a - q := by exact_mod_cast this
    nlinarith [sq_nonneg (2 * a - t)]
  have hcoord : coordMap ω (a ^ 2 - c ^ 2 * m, 2 * a * c + c ^ 2 * s) =
      coordMap ω (t * a - q, t * c) := by
    simp only [coordMap]
    push_cast
    have : π ^ 2 = t * π - q := hπ
    rw [hπ'] at this
    linear_combination this - (c : R) ^ 2 * hω
  have hpair := hb.1 hcoord
  simp only [Prod.mk.injEq] at hpair
  obtain ⟨e1, e2⟩ := hpair
  have ht : t = 2 * a + c * s := by
    have : c * (2 * a + c * s) = c * t := by linarith
    exact (mul_left_cancel₀ hc this).symm
  have hq : q = a ^ 2 + c * s * a + c ^ 2 * m := by
    rw [ht] at e1; nlinarith
  have hdiscq : 4 * q - t ^ 2 = c ^ 2 * (4 * m - s ^ 2) := by
    rw [ht, hq]; ring
  have hNpos : 0 < 4 * m - s ^ 2 := by
    have h0 : 0 < c ^ 2 * (4 * m - s ^ 2) := by rw [← hdiscq]; linarith
    by_contra hneg
    push Not at hneg
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hneg
    linarith
  refine ⟨a, c, s, m, ω, hb, hω, hπ', hc, hdiscq, hNpos, ?_⟩
  let e : ℤ × ℤ ≃+ R := AddEquiv.ofBijective (coordAdd ω) hb
  have he : ∀ p, (e : ℤ × ℤ →+ R) p = coordMap ω p := fun p => rfl
  have hsub : (Subalgebra.toSubmodule (Algebra.adjoin ℤ {π})).toAddSubgroup =
      AddSubgroup.map (e : ℤ × ℤ →+ R) ((⊤ : AddSubgroup ℤ).prod (AddSubgroup.zmultiples c)) := by
    ext r
    simp only [Submodule.mem_toAddSubgroup, Subalgebra.mem_toSubmodule, AddSubgroup.mem_map,
      AddSubgroup.mem_prod, AddSubgroup.mem_top, true_and, AddSubgroup.mem_zmultiples_iff]
    constructor
    · intro hr
      induction hr using Algebra.adjoin_induction with
      | mem x hx =>
        rw [Set.mem_singleton_iff] at hx
        subst hx
        exact ⟨(a, c), ⟨1, by simp⟩, by rw [he]; simpa [coordMap] using hπ'.symm⟩
      | algebraMap z =>
        exact ⟨(z, 0), ⟨0, by simp⟩, by rw [he]; simp [coordMap]⟩
      | add x y _ _ hx hy =>
        obtain ⟨⟨x1, x2⟩, ⟨k, hk⟩, rfl⟩ := hx
        obtain ⟨⟨y1, y2⟩, ⟨l, hl⟩, rfl⟩ := hy
        refine ⟨(x1 + y1, x2 + y2), ⟨k + l, ?_⟩, by rw [← map_add]; rfl⟩
        simp only at hk hl ⊢; rw [add_smul, hk, hl]
      | mul x y _ _ hx hy =>
        obtain ⟨⟨x1, x2⟩, ⟨k, hk⟩, rfl⟩ := hx
        obtain ⟨⟨y1, y2⟩, ⟨l, hl⟩, rfl⟩ := hy
        simp only [smul_eq_mul] at hk hl
        subst hk hl
        refine ⟨(x1 * y1 - k * l * c ^ 2 * m, c * (x1 * l + y1 * k + k * l * c * s)),
          ⟨x1 * l + y1 * k + k * l * c * s, by simp [mul_comm]⟩, ?_⟩
        simp only [he, coordMap]
        push_cast
        linear_combination (-(k : R) * l * c ^ 2) * hω
    · rintro ⟨⟨u, w⟩, ⟨k, hk⟩, rfl⟩
      simp only [smul_eq_mul] at hk
      subst hk
      have : (e : ℤ × ℤ →+ R) (u, k * c) = algebraMap ℤ R (u - k * a) + (k : ℤ) • π := by
        rw [he]
        simp only [coordMap, hπ']
        simp only [algebraMap_int_eq, eq_intCast, zsmul_eq_mul]
        push_cast; ring
      rw [this]
      have h1 : algebraMap ℤ R (u - k * a) ∈ Algebra.adjoin ℤ {π} := Subalgebra.algebraMap_mem _ _
      have h2 : π ∈ Algebra.adjoin ℤ {π} := Algebra.self_mem_adjoin_singleton ℤ π
      exact add_mem h1 (zsmul_mem h2 k)
  rw [hsub, AddSubgroup.index_map_equiv, AddSubgroup.index_prod, AddSubgroup.index_top, one_mul,
    Int.index_zmultiples]
lemma index_adjoin_ringEquiv {A B : Type*} [Ring A] [Ring B] (ε : A ≃+* B) (π : A) :
    (Subalgebra.toSubmodule (Algebra.adjoin ℤ {ε π})).toAddSubgroup.index =
      (Subalgebra.toSubmodule (Algebra.adjoin ℤ {π})).toAddSubgroup.index := by
  let e : A ≃ₐ[ℤ] B := ε.toIntAlgEquiv
  have hmap : (Algebra.adjoin ℤ {π}).map (e : A →ₐ[ℤ] B) = Algebra.adjoin ℤ {ε π} := by
    rw [AlgHom.map_adjoin]; simp [e]
  have : (Subalgebra.toSubmodule (Algebra.adjoin ℤ {ε π})).toAddSubgroup =
      AddSubgroup.map (ε.toAddEquiv : A →+ B)
        (Subalgebra.toSubmodule (Algebra.adjoin ℤ {π})).toAddSubgroup := by
    ext r
    rw [← hmap]
    simp only [Submodule.mem_toAddSubgroup, Subalgebra.mem_toSubmodule, Subalgebra.mem_map,
      AddSubgroup.mem_map]
    rfl
  rw [this, AddSubgroup.index_map_equiv]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Tate.LinAlg
section
section
namespace RamanujanPetersson
theorem cyclic_of_linearIndependent_pair {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] (hV : Module.finrank k V = 2) (A : Subalgebra k (Module.End k V))
    {x : Module.End k V} (hx : x ∈ A) {v : V} (hv : LinearIndependent k ![v, x v]) :
    ∀ w : V, ∃ a ∈ A, a v = w := by
  have : FiniteDimensional k V := Module.finite_of_finrank_pos (by omega)
  let ev : (Fin 2 → k) →ₗ[k] V := Fintype.linearCombination k ![v, x v]
  have hinj : Function.Injective ev := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    funext i
    exact Fintype.linearIndependent_iff.1 hv c
      (by simpa [ev, Fintype.linearCombination_apply] using hc) i
  have hsurj : Function.Surjective ev := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [LinearMap.finrank_range_of_inj hinj]
    simp [hV]
  intro w
  obtain ⟨c, hc⟩ := hsurj w
  refine ⟨c 0 • 1 + c 1 • x, A.add_mem (A.smul_mem A.one_mem _) (A.smul_mem hx _), ?_⟩
  rw [← hc]
  simp [ev, Fintype.linearCombination_apply, Fin.sum_univ_two]
theorem exists_cyclic_vector_of_finrank_subalgebra {k V : Type*} [Field k] [AddCommGroup V]
    [Module k V] (hV : Module.finrank k V = 2) (A : Subalgebra k (Module.End k V))
    (hA : Module.finrank k A = 2) : ∃ v : V, ∀ w : V, ∃ a ∈ A, a v = w := by
  have : FiniteDimensional k V := Module.finite_of_finrank_pos (by omega)
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := k) (by omega)
  obtain ⟨x, hxA, hx⟩ : ∃ x ∈ A, x ∉ (⊥ : Subalgebra k (Module.End k V)) := by
    by_contra h
    push Not at h
    have hle : A ≤ ⊥ := fun y hy => h y hy
    have h1 : Module.finrank k A ≤ Module.finrank k (⊥ : Subalgebra k (Module.End k V)) := by
      rw [← Subalgebra.finrank_toSubmodule, ← Subalgebra.finrank_toSubmodule]
      exact Submodule.finrank_mono (fun y hy => hle hy)
    rw [Subalgebra.finrank_bot] at h1
    omega
  by_contra hcon
  have hno : ∀ v : V, ¬ LinearIndependent k ![v, x v] := fun v hv =>
    hcon ⟨v, cyclic_of_linearIndependent_pair hV A hxA hv⟩
  have heig : ∀ v : V, v ≠ 0 → ∃ c : k, x v = c • v := by
    intro v hv
    by_contra hc
    apply hno v
    rw [LinearIndependent.pair_iff]
    intro s t hst
    by_cases ht : t = 0
    · subst ht
      simp only [zero_smul, add_zero, smul_eq_zero] at hst
      exact ⟨hst.resolve_right hv, rfl⟩
    · exfalso
      apply hc
      refine ⟨-s / t, ?_⟩
      have : t • x v = -(s • v) := eq_neg_of_add_eq_zero_right hst
      calc x v = t⁻¹ • (t • x v) := by rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
        _ = (-s / t) • v := by rw [this, smul_neg, smul_smul, ← neg_smul]; congr 1; ring
  let b := Module.finBasisOfFinrankEq k V hV
  have hb : LinearIndependent k b := b.linearIndependent
  have hne : ∀ i, b i ≠ 0 := fun i => hb.ne_zero i
  have hsum : b 0 + b 1 ≠ 0 := by
    intro h
    have := Fintype.linearIndependent_iff.1 hb ![1, 1] (by simpa [Fin.sum_univ_two] using h) 0
    simp at this
  obtain ⟨c1, h1⟩ := heig _ (hne 0)
  obtain ⟨c2, h2⟩ := heig _ (hne 1)
  obtain ⟨c, h3⟩ := heig _ hsum
  rw [map_add, h1, h2] at h3
  have h4 : (c - c1) • b 0 + (c - c2) • b 1 = 0 := by
    rw [sub_smul, sub_smul, smul_add] at *
    have : c • b 0 + c • b 1 = c1 • b 0 + c2 • b 1 := h3.symm
    rw [← sub_eq_zero] at this
    rw [← this]; abel
  have h5 := Fintype.linearIndependent_iff.1 hb ![c - c1, c - c2]
    (by simpa [Fin.sum_univ_two] using h4)
  have hc1 : c - c1 = 0 := by simpa using h5 0
  have hc2 : c - c2 = 0 := by simpa using h5 1
  apply hx
  rw [Algebra.mem_bot]
  refine ⟨c1, ?_⟩
  rw [Module.algebraMap_end_eq_smul_id]
  refine (b.ext fun i => ?_).symm
  fin_cases i
  · simpa using h1
  · have : c2 = c1 := by rw [← sub_eq_zero.mp hc1, ← sub_eq_zero.mp hc2]
    simp [h2, this]
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Tate.AbstractCyclic
section
noncomputable section
namespace RamanujanPetersson
namespace Cyc
variable (G : Type*) [AddCommGroup G] (ℓ : ℕ)
def tors : AddSubgroup G :=
  { carrier := {x | ℓ • x = 0}, add_mem' := fun {a b} ha hb => by
      simp only [Set.mem_ofPred_eq] at *
      rw [smul_add, ha, hb, add_zero]
    zero_mem' := by simp
    neg_mem' := fun {a} ha => by
      simp only [Set.mem_ofPred_eq] at *
      rw [smul_neg, ha, neg_zero]
  }
variable {G ℓ}
theorem mem_tors {x : G} : x ∈ tors G ℓ ↔ ℓ • x = 0 := Iff.rfl
instance torsModule : Module (ZMod ℓ) (tors G ℓ) :=
  AddCommGroup.zmodModule (fun x => Subtype.ext (by
    simp only [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero]; exact x.2))
theorem zmod_smul_tors (c : ZMod ℓ) [NeZero ℓ] (x : tors G ℓ) : c • x = c.val • x := by
  conv_lhs => rw [← ZMod.natCast_zmod_val c]
  exact Nat.cast_smul_eq_nsmul (ZMod ℓ) _ x
section Action
variable {R : Type*} [Ring R] (ρ : R →+* AddMonoid.End G)
theorem act_mem (r : R) {x : G} (hx : x ∈ tors G ℓ) : ρ r x ∈ tors G ℓ := by
  rw [mem_tors] at *
  rw [← map_nsmul (ρ r) ℓ x, hx, map_zero]
def actAdd (r : R) : tors G ℓ →+ tors G ℓ where
  toFun x := ⟨ρ r x, act_mem ρ r x.2⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)
def phi : R →+* Module.End (ZMod ℓ) (tors G ℓ) where
  toFun r := (actAdd ρ r).toZModLinearMap ℓ
  map_one' := LinearMap.ext fun x => Subtype.ext (by simp [actAdd])
  map_mul' r s := LinearMap.ext fun x => Subtype.ext (by simp [actAdd])
  map_zero' := LinearMap.ext fun x => Subtype.ext (by simp [actAdd])
  map_add' r s := LinearMap.ext fun x => Subtype.ext (by simp [actAdd]; rfl)
theorem phi_apply (r : R) (x : tors G ℓ) : ((phi ρ r x : tors G ℓ) : G) = ρ r x := rfl
theorem smul_phi [NeZero ℓ] (c : ZMod ℓ) (r : R) :
    c • (phi ρ r : Module.End (ZMod ℓ) (tors G ℓ)) = phi ρ (c.val • r) := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [LinearMap.smul_apply, zmod_smul_tors]
  simp only [AddSubgroup.coe_nsmul, phi_apply, map_nsmul]
  rfl
theorem phi_val [NeZero ℓ] (c : ZMod ℓ) :
    phi ρ ((c.val : ℕ) : R) = c • (1 : Module.End (ZMod ℓ) (tors G ℓ)) := by
  refine LinearMap.ext fun x => Subtype.ext ?_
  rw [LinearMap.smul_apply, zmod_smul_tors, map_natCast (phi ρ), natCast_apply_eq_smul]
  rfl
end Action
section Main
variable {R : Type*} [Ring R] (ρ : R →+* AddMonoid.End G)
theorem exists_cyclic_of_saturated [Fact ℓ.Prime] (hcard : Nat.card (tors G ℓ) = ℓ ^ 2)
    (e₁ e₂ : R) (hb : ∀ r : R, ∃! c : ℤ × ℤ, r = c.1 • e₁ + c.2 • e₂)
    (hsat : ∀ r : R, (∀ x : G, ℓ • x = 0 → ρ r x = 0) → ∃ s : R, r = ℓ • s) :
    ∃ v : G, ℓ • v = 0 ∧ ∀ w : G, ℓ • w = 0 → ∃ r : R, ρ r v = w := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  have hℓ2 : 2 ≤ ℓ := (Fact.out : ℓ.Prime).two_le
  have : Finite (tors G ℓ) := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  have : Module.Finite (ZMod ℓ) (tors G ℓ) := Module.Finite.of_finite
  have hV : Module.finrank (ZMod ℓ) (tors G ℓ) = 2 := by
    have := Module.natCard_eq_pow_finrank (K := ZMod ℓ) (V := tors G ℓ)
    rw [hcard, Nat.card_zmod] at this
    exact (Nat.pow_right_injective hℓ2 this).symm
  let A : Subalgebra (ZMod ℓ) (Module.End (ZMod ℓ) (tors G ℓ)) :=
    { toSubsemiring := (phi ρ : R →+* Module.End (ZMod ℓ) (tors G ℓ)).range.toSubsemiring
      algebraMap_mem' := fun c => ⟨((c.val : ℕ) : R), by
        rw [phi_val, Algebra.algebraMap_eq_smul_one]⟩ }
  have hmemA : ∀ r : R, phi ρ r ∈ A := fun r => ⟨r, rfl⟩
  let a₁ : A := ⟨phi ρ e₁, hmemA e₁⟩
  let a₂ : A := ⟨phi ρ e₂, hmemA e₂⟩
  have hli : LinearIndependent (ZMod ℓ) ![a₁, a₂] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h0 : s • (phi ρ e₁ : Module.End (ZMod ℓ) (tors G ℓ)) +
        t • (phi ρ e₂ : Module.End (ZMod ℓ) (tors G ℓ)) = 0 := by
      have := congrArg Subtype.val hst
      simpa [a₁, a₂] using this
    rw [smul_phi, smul_phi, ← map_add] at h0
    have hker : ∀ x : G, ℓ • x = 0 → ρ (s.val • e₁ + t.val • e₂) x = 0 := by
      intro x hx
      have := congrArg (fun f => ((f ⟨x, hx⟩ : tors G ℓ) : G)) h0
      exact this
    obtain ⟨s', hs'⟩ := hsat _ hker
    obtain ⟨⟨c₁, c₂⟩, hc, -⟩ := hb s'
    have e1 : (s.val • e₁ + t.val • e₂ : R) = ((s.val : ℤ)) • e₁ + ((t.val : ℤ)) • e₂ := by
      simp []
    have e2 : (ℓ • s' : R) = ((ℓ : ℤ) * c₁) • e₁ + ((ℓ : ℤ) * c₂) • e₂ := by
      rw [hc]
      simp only [smul_add, mul_smul, natCast_zsmul]
    have := (hb (s.val • e₁ + t.val • e₂)).unique (y₁ := ((s.val : ℤ), (t.val : ℤ)))
      (y₂ := ((ℓ : ℤ) * c₁, (ℓ : ℤ) * c₂)) (by rw [e1.symm]) (by rw [← e2, hs'])
    simp only [Prod.mk.injEq] at this
    have hs : (ℓ : ℤ) ∣ (s.val : ℤ) := ⟨c₁, this.1⟩
    have ht : (ℓ : ℤ) ∣ (t.val : ℤ) := ⟨c₂, this.2⟩
    refine ⟨?_, ?_⟩
    · rw [← ZMod.natCast_zmod_val s]
      exact (ZMod.natCast_eq_zero_iff _ _).2 (by exact_mod_cast hs)
    · rw [← ZMod.natCast_zmod_val t]
      exact (ZMod.natCast_eq_zero_iff _ _).2 (by exact_mod_cast ht)
  have hspan : ⊤ ≤ Submodule.span (ZMod ℓ) (Set.range ![a₁, a₂]) := by
    rintro ⟨a, r, rfl⟩ -
    obtain ⟨⟨c₁, c₂⟩, hc, -⟩ := hb r
    have : (⟨phi ρ r, ⟨r, rfl⟩⟩ : A) = (c₁ : ZMod ℓ) • a₁ + (c₂ : ZMod ℓ) • a₂ := by
      apply Subtype.ext
      simp only [Subalgebra.coe_add, Subalgebra.coe_smul, a₁, a₂]
      rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, ← map_zsmul, ← map_zsmul, ← map_add, ← hc]
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  have hA2 : Module.finrank (ZMod ℓ) A = 2 := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hspan)]
    simp
  obtain ⟨v, hv⟩ := exists_cyclic_vector_of_finrank_subalgebra hV A hA2
  refine ⟨v, v.2, fun w hw => ?_⟩
  obtain ⟨a, ha, hav⟩ := hv ⟨w, hw⟩
  obtain ⟨r, rfl⟩ := ha
  exact ⟨r, congrArg Subtype.val hav⟩
end Main
end Cyc
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Tate.AbstractLift
section
section
namespace RamanujanPetersson
namespace Cyc
variable {G : Type*} [AddCommGroup G] {R : Type*} [Ring R] (ρ : R →+* AddMonoid.End G) (ℓ : ℕ)
theorem exists_pow_smul_eq (hdiv : ∀ x : G, ∃ y, ℓ • y = x) (n : ℕ) (x : G) :
    ∃ y, ℓ ^ n • y = x := by
  induction n generalizing x with
  | zero => exact ⟨x, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := hdiv x
    obtain ⟨y, hy⟩ := ih z
    exact ⟨y, by rw [pow_succ', mul_smul, hy, hz]⟩
theorem exists_cyclic_pow (hdiv : ∀ x : G, ∃ y, ℓ • y = x) {v : G} (hv0 : ℓ • v = 0)
    (hv : ∀ w : G, ℓ • w = 0 → ∃ r : R, ρ r v = w) (k : ℕ) :
    ∃ m : G, ℓ ^ k • m = 0 ∧ ∀ w : G, ℓ ^ k • w = 0 → ∃ r : R, ρ r m = w := by
  rcases k with _ | k'
  · exact ⟨0, by simp, fun w hw => ⟨0, by simpa using hw.symm⟩⟩
  obtain ⟨m, hm⟩ := exists_pow_smul_eq ℓ hdiv k' v
  refine ⟨m, ?_, ?_⟩
  · rw [pow_succ', mul_smul, hm, hv0]
  have key : ∀ j d : ℕ, k' + 1 = j + d → ∀ w : G, ℓ ^ j • w = 0 → ∃ r : R, ρ r (ℓ ^ d • m) = w := by
    intro j
    induction j with
    | zero =>
      intro d hd w hw
      exact ⟨0, by simpa using hw.symm⟩
    | succ j ih =>
      intro d hd w hw
      have hd' : k' + 1 = j + (d + 1) := by omega
      have hw' : ℓ ^ j • (ℓ • w) = 0 := by rw [← mul_smul, ← pow_succ]; exact hw
      obtain ⟨r, hr⟩ := ih (d + 1) hd' (ℓ • w) hw'
      have h1 : ℓ • (w - ρ r (ℓ ^ d • m)) = 0 := by
        have : ℓ ^ (d + 1) • m = ℓ • (ℓ ^ d • m) := by rw [pow_succ', mul_smul]
        rw [smul_sub, ← map_nsmul (ρ r), ← this, hr, sub_self]
      obtain ⟨r', hr'⟩ := hv _ h1
      have hvj : v = ℓ ^ j • (ℓ ^ d • m) := by rw [← mul_smul, ← pow_add, ← hm]; congr 2; omega
      refine ⟨r + ℓ ^ j • r', ?_⟩
      have e : (ρ (ℓ ^ j • r')) (ℓ ^ d • m) = ρ r' v := by
        rw [hvj, map_nsmul ρ, map_nsmul (ρ r')]
        rfl
      rw [map_add]
      change ρ r (ℓ ^ d • m) + ρ (ℓ ^ j • r') (ℓ ^ d • m) = w
      rw [e, hr']
      abel
  exact fun w hw => by simpa using key (k' + 1) 0 (by omega) w hw
end Cyc
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Tate.CRT
section
section
namespace RamanujanPetersson
def IsTorsionGen {R G : Type*} [Ring R] [AddCommGroup G] (act : R →+* AddMonoid.End G) (N : ℕ) :
    Prop :=
  ∃ P : G, N • P = 0 ∧ ∀ Q : G, N • Q = 0 → ∃ r : R, act r P = Q
theorem isTorsionGen_mul {R G : Type*} [Ring R] [AddCommGroup G] (act : R →+* AddMonoid.End G)
    {a b : ℕ} (hab : a.Coprime b) (ha : IsTorsionGen act a) (hb : IsTorsionGen act b) :
    IsTorsionGen act (a * b) := by
  obtain ⟨Pa, hPa, hgena⟩ := ha
  obtain ⟨Pb, hPb, hgenb⟩ := hb
  have zact : ∀ (z : ℤ) (g : G), act (z : R) g = z • g := fun z g => by
    rw [map_intCast]; rfl
  have mulapp : ∀ (f g : AddMonoid.End G) (x : G), (f * g) x = f (g x) := fun _ _ _ => rfl
  have hz : ∀ (n : ℕ) (g : G), n • g = (n : ℤ) • g := fun n g => (natCast_zsmul g n).symm
  obtain ⟨u, v, huv⟩ : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.2 hab
  have hnb : (b : ℤ) • Pb = 0 := by rw [← hz]; exact hPb
  have hna : (a : ℤ) • Pa = 0 := by rw [← hz]; exact hPa
  refine ⟨Pa + Pb, ?_, fun Q hQ => ?_⟩
  · rw [hz, Nat.cast_mul, smul_add, mul_comm, mul_smul, hna, smul_zero, mul_comm, mul_smul, hnb,
      smul_zero, add_zero]
  · have hQz : ((a : ℤ) * b) • Q = 0 := by rw [hz, Nat.cast_mul] at hQ; exact hQ
    have hbQ : a • ((b : ℤ) • Q) = 0 := by rw [hz, ← mul_smul]; exact hQz
    have haQ : b • ((a : ℤ) • Q) = 0 := by rw [hz, ← mul_smul, mul_comm]; exact hQz
    obtain ⟨r, hr⟩ := hgena _ hbQ
    obtain ⟨r', hr'⟩ := hgenb _ haQ
    have e1 : act ((v * b : ℤ) : R) (Pa + Pb) = Pa := by
      have h1 : ((v * b : ℤ)) • Pb = 0 := by rw [mul_smul, hnb, smul_zero]
      have h2 : ((v * b : ℤ)) • Pa = Pa := by
        have : (v * b : ℤ) = 1 - u * a := by linarith
        rw [this, sub_smul, one_smul, mul_smul, hna, smul_zero, sub_zero]
      rw [zact, smul_add, h1, h2, add_zero]
    have e2 : act ((u * a : ℤ) : R) (Pa + Pb) = Pb := by
      have h1 : ((u * a : ℤ)) • Pa = 0 := by rw [mul_smul, hna, smul_zero]
      have h2 : ((u * a : ℤ)) • Pb = Pb := by
        have : (u * a : ℤ) = 1 - v * b := by linarith
        rw [this, sub_smul, one_smul, mul_smul, hnb, smul_zero, sub_zero]
      rw [zact, smul_add, h1, h2, zero_add]
    refine ⟨(v : R) * (r * ((v * b : ℤ) : R)) + (u : R) * (r' * ((u * a : ℤ) : R)), ?_⟩
    have addapp : ∀ (f g : AddMonoid.End G) (x : G), (f + g) x = f x + g x := fun _ _ _ => rfl
    rw [map_add act ((v : R) * (r * ((v * b : ℤ) : R))) _, addapp]
    simp only [map_mul, mulapp, e1, e2, hr, hr', zact]
    rw [← mul_smul, ← mul_smul, ← add_smul]
    have : v * (b : ℤ) + u * (a : ℤ) = 1 := by linarith
    rw [this, one_smul]
theorem exists_generator_of_prime_pow {R G : Type*} [Ring R] [AddCommGroup G]
    (act : R →+* AddMonoid.End G) (N : ℕ) (hN0 : 0 < N)
    (h : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ N → ∃ P : G, (ℓ ^ N.factorization ℓ) • P = 0 ∧
      ∀ Q : G, (ℓ ^ N.factorization ℓ) • Q = 0 → ∃ r : R, act r P = Q) :
    ∃ P : G, N • P = 0 ∧ ∀ Q : G, N • Q = 0 → ∃ r : R, act r P = Q := by
  have key : ∀ n : ℕ, 0 < n →
      (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → IsTorsionGen act (ℓ ^ n.factorization ℓ)) →
      IsTorsionGen act n := by
    refine Nat.recOnPosPrimePosCoprime ?_ ?_ ?_ ?_
    · intro p n hp hn _ hgen
      have := hgen p hp (dvd_pow_self p hn.ne')
      rwa [hp.factorization_pow, Finsupp.single_eq_same] at this
    · intro h0; exact absurd h0 (lt_irrefl 0)
    · intro _ _
      refine ⟨0, by simp, fun Q hQ => ⟨0, ?_⟩⟩
      simpa using hQ.symm
    · intro a b ha hb hab iha ihb _ hgen
      have hapos : 0 < a := by omega
      have hbpos : 0 < b := by omega
      refine isTorsionGen_mul act hab (iha hapos fun ℓ hℓ hℓa => ?_) (ihb hbpos fun ℓ hℓ hℓb => ?_)
      · have hnb : ¬ ℓ ∣ b := fun hb' =>
          hℓ.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hab hℓa hb')
        have := hgen ℓ hℓ (dvd_mul_of_dvd_left hℓa b)
        rwa [Nat.factorization_mul hapos.ne' hbpos.ne', Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hnb, add_zero] at this
      · have hna : ¬ ℓ ∣ a := fun ha' =>
          hℓ.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hab ha' hℓb)
        have := hgen ℓ hℓ (dvd_mul_of_dvd_right hℓb a)
        rwa [Nat.factorization_mul hapos.ne' hbpos.ne', Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hna, zero_add] at this
  exact key N hN0 h
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.Volcano.OrderAlg
section
section
namespace RamanujanPetersson
variable {K : Type*} [Field K] [CharZero K]
theorem dvd_of_mul_eq_of_isIntegral {z : K} (hz : IsIntegral ℤ z) {ℓ u : ℤ} (hℓ : ℓ ≠ 0)
    (h : (ℓ : K) * z = u) : ℓ ∣ u := by
  have hq : z = (((u : ℚ) / ℓ : ℚ) : K) := by
    have hℓK : (ℓ : K) ≠ 0 := by exact_mod_cast hℓ
    push_cast
    field_simp
    rw [← h]; ring
  have hint : IsIntegral ℤ ((u : ℚ) / ℓ) := by
    let : Algebra ℚ K := (Rat.castHom K).toAlgebra
    have hinj : Function.Injective ((algebraMap ℚ K).toIntAlgHom) := (algebraMap ℚ K).injective
    rw [hq] at hz
    exact (isIntegral_algHom_iff _ hinj).1 hz
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have hℓq : (ℓ : ℚ) ≠ 0 := by exact_mod_cast hℓ
  refine ⟨y, ?_⟩
  have : (u : ℚ) = ℓ * y := by
    have hy' : (y : ℚ) = (u : ℚ) / ℓ := by simpa using hy
    rw [eq_div_iff hℓq] at hy'
    linarith
  exact_mod_cast this
section Rel
variable {ω ω' : K} {a c a' c' u1 v1 u2 v2 : ℤ} {ℓ : ℕ}
omit [CharZero K] in
theorem order_rel (hind : ∀ A B : ℤ, (A : K) + B * ω = 0 → A = 0 ∧ B = 0)
    (hind' : ∀ A B : ℤ, (A : K) + B * ω' = 0 → A = 0 ∧ B = 0)
    (hπ : (a : K) + c * ω = a' + c' * ω')
    (h1 : (ℓ : K) * ω' = u1 + v1 * ω) (h2 : (ℓ : K) * ω = u2 + v2 * ω') :
    v1 * v2 = (ℓ : ℤ) ^ 2 ∧ (ℓ : ℤ) * c = c' * v1 ∧ c * v2 = (ℓ : ℤ) * c' := by
  have E1 : (((-(ℓ * u1 + v1 * u2) : ℤ)) : K) + ((((ℓ : ℤ) ^ 2 - v1 * v2 : ℤ)) : K) * ω' = 0 := by
    push_cast
    linear_combination (ℓ : K) * h1 + (v1 : K) * h2
  have E2 : ((ℓ * a - ℓ * a' - c' * u1 : ℤ) : K) + (((ℓ : ℤ) * c - c' * v1 : ℤ) : K) * ω = 0 := by
    push_cast
    linear_combination (ℓ : K) * hπ + (c' : K) * h1
  have E3 : ((ℓ * a + c * u2 - ℓ * a' : ℤ) : K) + ((c * v2 - (ℓ : ℤ) * c' : ℤ) : K) * ω' = 0 := by
    push_cast
    linear_combination (ℓ : K) * hπ - (c : K) * h2
  refine ⟨?_, ?_, ?_⟩
  · have := (hind' _ _ E1).2; linarith
  · have := (hind _ _ E2).2; linarith
  · have := (hind' _ _ E3).2; linarith
theorem natAbs_cases_of_mul_eq (hℓ : ℓ.Prime) {v1 v2 : ℤ} (h : v1 * v2 = (ℓ : ℤ) ^ 2) :
    v1.natAbs = 1 ∨ v1.natAbs = ℓ ∨ v1.natAbs = ℓ ^ 2 := by
  have hd : v1.natAbs ∣ ℓ ^ 2 := by
    have : v1 ∣ (ℓ : ℤ) ^ 2 := ⟨v2, h.symm⟩
    have := Int.natAbs_dvd_natAbs.2 this
    simpa [Int.natAbs_pow] using this
  obtain ⟨i, hi, hv⟩ := (Nat.dvd_prime_pow hℓ).1 hd
  interval_cases i <;> simp_all
omit [CharZero K] in
theorem order_conductors_of_mem (hℓ : ℓ.Prime)
    (hind : ∀ A B : ℤ, (A : K) + B * ω = 0 → A = 0 ∧ B = 0)
    (hind' : ∀ A B : ℤ, (A : K) + B * ω' = 0 → A = 0 ∧ B = 0)
    (hπ : (a : K) + c * ω = a' + c' * ω')
    (h1 : (ℓ : K) * ω' = u1 + v1 * ω) (h2 : (ℓ : K) * ω = u2 + v2 * ω')
    (hmem : ∃ u3 v3 : ℤ, ω = u3 + v3 * ω') :
    c.natAbs ∣ c'.natAbs ∧ c'.natAbs ∣ ℓ * c.natAbs := by
  obtain ⟨hv, e2, e3⟩ := order_rel hind hind' hπ h1 h2
  obtain ⟨u3, v3, h3⟩ := hmem
  have hv2 : v2 = ℓ * v3 := by
    have E : ((ℓ * u3 - u2 : ℤ) : K) + ((ℓ * v3 - v2 : ℤ) : K) * ω' = 0 := by
      push_cast
      linear_combination h2 - (ℓ : K) * h3
    have := (hind' _ _ E).2; linarith
  have hℓ2 := hℓ.two_le
  rcases natAbs_cases_of_mul_eq hℓ hv with h | h | h
  · have : c'.natAbs = ℓ * c.natAbs := by
      have := congrArg Int.natAbs e2
      simp only [Int.natAbs_mul, Int.natAbs_natCast, h, mul_one] at this
      exact this.symm
    exact ⟨⟨ℓ, by rw [this]; ring⟩, by rw [this]⟩
  · have : c'.natAbs = c.natAbs := by
      have := congrArg Int.natAbs e2
      simp only [Int.natAbs_mul, Int.natAbs_natCast, h] at this
      have hpos : 0 < ℓ := hℓ.pos
      exact (Nat.eq_of_mul_eq_mul_left hpos (by linarith : ℓ * c'.natAbs = ℓ * c.natAbs)).symm ▸ rfl
    rw [this]; exact ⟨dvd_rfl, Dvd.intro_left _ rfl⟩
  · exfalso
    have : v1 * (ℓ * v3) = (ℓ : ℤ) ^ 2 := by rw [← hv2]; exact hv
    have h4 : v1 * v3 = ℓ := by
      have hℓz : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
      apply mul_left_cancel₀ hℓz
      linarith [this, show (ℓ : ℤ) ^ 2 = ℓ * ℓ by ring]
    have : v1.natAbs ∣ ℓ := by
      have : v1 ∣ (ℓ : ℤ) := ⟨v3, h4.symm⟩
      simpa using Int.natAbs_dvd_natAbs.2 this
    have := Nat.le_of_dvd hℓ.pos this
    rw [h] at this
    nlinarith
theorem order_conductors_of_not_mem (hℓ : ℓ.Prime)
    (hω : IsIntegral ℤ ω) (hω' : IsIntegral ℤ ω')
    (hind : ∀ A B : ℤ, (A : K) + B * ω = 0 → A = 0 ∧ B = 0)
    (hind' : ∀ A B : ℤ, (A : K) + B * ω' = 0 → A = 0 ∧ B = 0)
    (hπ : (a : K) + c * ω = a' + c' * ω')
    (h1 : (ℓ : K) * ω' = u1 + v1 * ω) (h2 : (ℓ : K) * ω = u2 + v2 * ω')
    (hnot : ¬ ∃ u3 v3 : ℤ, ω = u3 + v3 * ω') :
    ℓ * c'.natAbs = c.natAbs := by
  obtain ⟨hv, e2, e3⟩ := order_rel hind hind' hπ h1 h2
  have hℓz : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have hℓK : (ℓ : K) ≠ 0 := by exact_mod_cast hℓ.ne_zero
  have key : (ℓ : ℤ) ∣ v2 → False := by
    rintro ⟨w, hw⟩
    apply hnot
    have hz : IsIntegral ℤ (ω - w * ω') := by
      refine hω.sub ?_
      have : IsIntegral ℤ ((w : K)) := by
        have := (isIntegral_algebraMap (R := ℤ) (A := K) (x := w))
        simpa using this
      exact this.mul hω'
    have hu : (ℓ : K) * (ω - w * ω') = (u2 : ℤ) := by
      rw [hw] at h2; push_cast at h2
      linear_combination h2
    obtain ⟨u3, hu3⟩ := dvd_of_mul_eq_of_isIntegral hz hℓz (by exact_mod_cast hu)
    refine ⟨u3, w, ?_⟩
    have : (ℓ : K) * (ω - w * ω' - u3) = 0 := by
      push_cast [hu3] at hu
      linear_combination hu
    rcases mul_eq_zero.1 this with h0 | h0
    · exact absurd h0 hℓK
    · linear_combination h0
  rcases natAbs_cases_of_mul_eq hℓ hv with h | h | h
  · exfalso
    apply key
    have : v2.natAbs = ℓ ^ 2 := by
      have := congrArg Int.natAbs hv
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, h, one_mul] at this
      exact this
    have : (ℓ : ℤ) ∣ (v2.natAbs : ℤ) := by
      rw [this]; push_cast; exact Dvd.intro_left _ (by ring)
    exact (Int.dvd_natAbs).1 this
  · exfalso
    apply key
    have : v2.natAbs = ℓ := by
      have := congrArg Int.natAbs hv
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, h] at this
      have hpos : 0 < ℓ := hℓ.pos
      nlinarith
    have : (ℓ : ℤ) ∣ (v2.natAbs : ℤ) := by rw [this]
    exact (Int.dvd_natAbs).1 this
  · have := congrArg Int.natAbs e2
    simp only [Int.natAbs_mul, Int.natAbs_natCast, h] at this
    have hpos : 0 < ℓ := hℓ.pos
    have h3 : ℓ * c.natAbs = ℓ * (ℓ * c'.natAbs) := by rw [this]; ring
    exact (Nat.eq_of_mul_eq_mul_left hpos h3).symm
end Rel
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeAction.OrderAlg
section
noncomputable section
namespace RamanujanPetersson
theorem dvd_of_span_mul_le {R : Type*} [CommRing R] [IsDomain R] (𝔞 : Ideal R)
    (h : IsUnit (𝔞 : FractionalIdeal (nonZeroDivisors R) (FractionRing R))) (a N : R)
    (hle : Ideal.span {a} * 𝔞 ≤ Ideal.span {N} * 𝔞) : N ∣ a := by
  obtain ⟨u, hu⟩ := h
  have h1 : ((Ideal.span {a} * 𝔞 : Ideal R) : FractionalIdeal (nonZeroDivisors R) (FractionRing R))
      ≤ ((Ideal.span {N} * 𝔞 : Ideal R) : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) :=
    (FractionalIdeal.coeIdeal_le_coeIdeal (FractionRing R)).mpr hle
  rw [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul, ← hu] at h1
  have h2 : ((Ideal.span {a} : Ideal R) : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) *
      ↑u * ↑(u⁻¹) ≤ ((Ideal.span {N} : Ideal R) : FractionalIdeal (nonZeroDivisors R)
        (FractionRing R)) * ↑u * ↑(u⁻¹) := by gcongr
  simp only [mul_assoc, Units.mul_inv, mul_one] at h2
  have h3 : Ideal.span {a} ≤ Ideal.span {N} :=
    (FractionalIdeal.coeIdeal_le_coeIdeal (FractionRing R)).mp h2
  exact Ideal.span_singleton_le_span_singleton.mp h3
end RamanujanPetersson
end
end

-- RamanujanPetersson.Modular.Deuring.Lower.FreeAction.PerfectPairing
section
section
namespace RamanujanPetersson
variable {G : Type*} [CommGroup G] [Finite G]
def perp (Φ : G →* (G →* ℂˣ)) (H : Subgroup G) : Subgroup G where
  carrier := {g | ∀ h ∈ H, Φ g h = 1}
  one_mem' := fun h _ => by simp
  mul_mem' := fun {a b} ha hb h hh => by simp [ha h hh, hb h hh]
  inv_mem' := fun {a} ha h hh => by simp [ha h hh]
theorem Φ_surjective (Φ : G →* (G →* ℂˣ)) (hinj : Function.Injective Φ) :
    Function.Surjective Φ := by
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have hc : Nat.card (G →* ℂˣ) = Nat.card G :=
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ
  have : Finite (G →* ℂˣ) := Nat.finite_of_card_ne_zero (by rw [hc]; exact Nat.card_pos.ne')
  exact (hinj.bijective_of_nat_card_le hc.le).2
theorem card_perp (Φ : G →* (G →* ℂˣ)) (hinj : Function.Injective Φ) (H : Subgroup G) :
    Nat.card (perp Φ H) = Nat.card (G ⧸ H) := by
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  rw [← CommGroup.card_domRestrictHom_ker ℂ H]
  have hsurj := Φ_surjective Φ hinj
  refine Nat.card_congr (Equiv.ofBijective (fun g => ⟨Φ g.1, ?_⟩) ⟨?_, ?_⟩)
  · rw [MonoidHom.mem_ker]
    ext ⟨h, hh⟩
    simpa using g.2 h hh
  · intro g g' hgg
    exact Subtype.ext (hinj (congrArg Subtype.val hgg))
  · rintro ⟨φ, hφ⟩
    obtain ⟨g, rfl⟩ := hsurj φ
    refine ⟨⟨g, fun h hh => ?_⟩, rfl⟩
    have := congrArg (fun f => f ⟨h, hh⟩) (MonoidHom.mem_ker.1 hφ)
    simpa using this
theorem mem_iff_forall_perp (Φ : G →* (G →* ℂˣ)) (hinj : Function.Injective Φ)
    (hsymm : ∀ g h, Φ g h = Φ h g) (H : Subgroup G) (x : G) :
    x ∈ H ↔ ∀ g ∈ perp Φ H, Φ x g = 1 := by
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have hsurj := Φ_surjective Φ hinj
  constructor
  · intro hx g hg
    rw [hsymm]; exact hg x hx
  · intro hx
    rw [← CommGroup.forall_monoidHom_apply_eq_one_iff ℂ H x]
    intro φ hφ
    obtain ⟨g, rfl⟩ := hsurj φ
    rw [hsymm]
    exact hx g hφ
end RamanujanPetersson
end
end
