import Mathlib
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part043
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part046
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part048
import Conjectures.Erdos.ProgressionsPort.G0049
import Conjectures.Erdos.ProgressionsPort.G0053
import Conjectures.Erdos.ProgressionsPort.G0057
import Conjectures.Erdos.ProgressionsPort.G0090

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace PrimeUniformity

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration
open Module VectorPolynomial

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}

private def typeIHorizontalQuotientMap (G : DegreeRankLieFiltration L s r) (j : ℕ)
    (V : Submodule ℚ L) : G.HigherHorizontal j →ₗ[ℚ] L ⧸ (V ⊔ G.layer j 2) :=
  (G.higherHorizontalKernel j).liftQ
    ((V ⊔ G.layer j 2).mkQ.comp (G.layer j 1).subtype) (by
      intro x hx
      have hle : G.layer j 2 ≤ V ⊔ G.layer j 2 := le_sup_right
      exact (Submodule.Quotient.mk_eq_zero _).mpr (hle hx))

private theorem typeIHorizontalQuotientMap_layerHorizontalMap
    (G : DegreeRankLieFiltration L s r) (A : ℕ → Submodule ℚ L)
    (hA : ∀ j x, x ∈ A j → ∀ i, typeISingleSlot x i ∈ G.layer j 1)
    (j : ℕ) (V : Submodule ℚ L) (x : A j) :
    typeIHorizontalQuotientMap G j V ((G.layerHorizontalMap A typeISingleSlot hA j x) 0) =
      (V ⊔ G.layer j 2).mkQ x.val := by
  change (V ⊔ G.layer j 2).mkQ (typeISingleSlot x.val 0) = _
  simp [typeISingleSlot]

theorem exists_typeI_bounded_horizontal_rows_with_coordinates {ι κ : Type*}
    [Fintype ι] [Fintype κ]
    (G : DegreeRankLieFiltration L s r) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, G.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (U : LieSubalgebra ℚ G.associatedDegree.AssociatedGraded) (d : ℕ) (v : κ → L) :
    let w : Unit → ℕ := fun _ => 1
    let α := typeIMonomial d
    let j := Finsupp.weight w α
    let F := G.associatedDegree
    let V := F.gradedRefiltrationLayer U j
    Submodule.span ℚ (Set.range v) = V ⊔ G.layer j 2 →
    ∀ {H : ℕ}, 1 ≤ H → (∀ a i, RationalHeightLE (b.repr (v a) i) H) →
    ∀ {p : ℝ}, 0 ≤ p → (Fintype.card κ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
    ∃ B : ℕ, 1 ≤ B ∧ (B : ℝ) ≤ Real.exp ((p + 2) ^ 7) ∧
    ∃ m : ℕ, m ≤ Fintype.card ι ∧
    ∃ row : Fin m → (Fin 4 → G.HigherHorizontal j) →ₗ[ℚ] ℚ,
    ∃ η : L →ₗ[ℚ] (Fin m → ℚ),
      (∀ i, G.layerHorizontalImage (F.gradedRefiltrationLayer U) typeISingleSlot
        (fun k x hx => typeISingleSlot_mem_rankOne G k x (F.gradedRefiltrationLayer_le U k hx)) j ≤
          LinearMap.ker (row i)) ∧
      (∀ i (z : SymbolBasisIndex w ω), RationalHeightLE
        (row i (G.projectedHorizontalSymbolCoefficient F typeISingleSlot
          (typeISingleSlot_mem_rankOne G) w α (F.polynomialSymbolBasis b ω hF w z))) B) ∧
      LinearMap.ker η = V ⊔ G.layer j 2 ∧
      (∀ k i, RationalHeightLE (η (b k) i) B) ∧
      ∀ (x : F.layer j) i,
        row i (G.layerHorizontalMap F.layer typeISingleSlot (typeISingleSlot_mem_rankOne G) j x) =
          η x.val i := by
  classical
  intro w α j F V hspan H hH hheight p hp hκ hHexp
  obtain ⟨B, hB, hBexp, m, hm, f, hf⟩ := exists_submodule_quotient_basis_exp
    b (V ⊔ G.layer j 2) v hspan hH hheight hp hκ hHexp
  let qMap := typeIHorizontalQuotientMap G j V
  let row (i : Fin m) : (Fin 4 → G.HigherHorizontal j) →ₗ[ℚ] ℚ :=
    (f.coord i).comp (qMap.comp (LinearMap.proj 0))
  let η := f.equivFun.toLinearMap.comp (V ⊔ G.layer j 2).mkQ
  have hrow (A : ℕ → Submodule ℚ L)
      (hA : ∀ k x, x ∈ A k → ∀ i, typeISingleSlot x i ∈ G.layer k 1)
      (x : A j) (i : Fin m) :
      row i (G.layerHorizontalMap A typeISingleSlot hA j x) =
        f.repr ((V ⊔ G.layer j 2).mkQ x.val) i := by
    change f.repr (qMap ((G.layerHorizontalMap A typeISingleSlot hA j x) 0)) i = _
    exact congrArg (fun z => f.repr z i)
      (typeIHorizontalQuotientMap_layerHorizontalMap G A hA j V x)
  refine ⟨B, hB, hBexp, m, hm, row, η, ?_, ?_, ?_, fun k i => hf i k, ?_⟩
  · intro i x hx
    obtain ⟨y, rfl⟩ := hx
    have hle : V ≤ V ⊔ G.layer j 2 := le_sup_left
    have hq : (V ⊔ G.layer j 2).mkQ y.val = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr (hle y.property)
    rw [LinearMap.mem_ker, hrow, hq]
    simp
  · intro i z
    by_cases hz : z.val.1 = α
    · rw [F.polynomialSymbolBasis_apply, G.projectedHorizontalSymbolCoefficient_symbol, hrow]
      change RationalHeightLE (f.repr ((V ⊔ G.layer j 2).mkQ (coefficients
        ((F.adaptedMonomialBasis b ω hF w ⟨z.val, z.property.le⟩ : F.adaptedLieSubalgebra w) :
          VectorPolynomial Unit ℚ L) α)) i) B
      rw [F.adaptedMonomialBasis_coe, coefficients_monomial]
      simpa only [hz, Finsupp.single_eq_same] using hf i z.val.2
    · rw [projectedHorizontalCoefficient_basis_eq_zero G F typeISingleSlot
        (typeISingleSlot_mem_rankOne G) b ω hF w α z hz, map_zero]
      exact rationalHeightLE_zero hB
  · ext x
    rw [LinearMap.mem_ker]
    constructor
    · intro h
      have hq : (V ⊔ G.layer j 2).mkQ x = 0 := by
        apply f.equivFun.injective
        simpa only [η, LinearMap.comp_apply, LinearEquiv.coe_coe, map_zero] using h
      exact (Submodule.Quotient.mk_eq_zero _).mp hq
    · intro h
      have hq : (V ⊔ G.layer j 2).mkQ x = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr h
      simp [η, hq]
  · intro x i
    exact hrow F.layer (typeISingleSlot_mem_rankOne G) x i

set_option maxRecDepth 4096 in
theorem exists_typeI_bounded_horizontal_rows {ι κ : Type*} [Fintype ι] [Fintype κ]
    (G : DegreeRankLieFiltration L s r) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, G.associatedDegree.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (U : LieSubalgebra ℚ G.associatedDegree.AssociatedGraded) (d : ℕ) (v : κ → L) :
    let w : Unit → ℕ := fun _ => 1
    let α := typeIMonomial d
    let j := Finsupp.weight w α
    let F := G.associatedDegree
    let V := F.gradedRefiltrationLayer U j
    Submodule.span ℚ (Set.range v) = V ⊔ G.layer j 2 →
    ∀ {H : ℕ}, 1 ≤ H → (∀ a i, RationalHeightLE (b.repr (v a) i) H) →
    ∀ {p : ℝ}, 0 ≤ p → (Fintype.card κ : ℝ) ≤ p → (H : ℝ) ≤ Real.exp p →
    ∃ B : ℕ, 1 ≤ B ∧ (B : ℝ) ≤ Real.exp ((p + 2) ^ 7) ∧
    ∃ m : ℕ, m ≤ Fintype.card ι ∧
    ∃ row : Fin m → (Fin 4 → G.HigherHorizontal j) →ₗ[ℚ] ℚ,
      (∀ i, G.layerHorizontalImage (F.gradedRefiltrationLayer U) typeISingleSlot
        (fun k x hx => typeISingleSlot_mem_rankOne G k x (F.gradedRefiltrationLayer_le U k hx)) j ≤
          LinearMap.ker (row i)) ∧
      (∀ i (z : SymbolBasisIndex w ω), RationalHeightLE
        (row i (G.projectedHorizontalSymbolCoefficient F typeISingleSlot
          (typeISingleSlot_mem_rankOne G) w α (F.polynomialSymbolBasis b ω hF w z))) B) ∧
      ∀ x : F.layer j,
        (∀ i, row i (G.layerHorizontalMap F.layer typeISingleSlot (typeISingleSlot_mem_rankOne G) j x) = 0) ↔
          x.val ∈ V ⊔ G.layer j 2 := by
  intro w α j F V hspan H hH hheight p hp hκ hHexp
  obtain ⟨B, hB, hBexp, m, hm, row, η, hann, hcolumns, hker, _, hrow⟩ :=
    exists_typeI_bounded_horizontal_rows_with_coordinates G b ω hF U d v
      hspan hH hheight hp hκ hHexp
  refine ⟨B, hB, hBexp, m, hm, row, hann, hcolumns, ?_⟩
  intro x
  constructor
  · intro hx
    have hz : η x.val = 0 := funext fun i => (hrow x i).symm.trans (hx i)
    have hk : x.val ∈ LinearMap.ker η := LinearMap.mem_ker.mpr hz
    rw [hker] at hk
    exact hk
  · intro hx i
    have hk : x.val ∈ LinearMap.ker η := by rw [hker]; exact hx
    exact (hrow x i).trans (congrFun (LinearMap.mem_ker.mp hk) i)

end PrimeUniformity

end

section
namespace PrimeUniformity

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration
open Module VectorPolynomial
open scoped BigOperators TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r n : ℕ}

private theorem typeI_real_submodule_sup (V W : Submodule ℚ L) :
    (V ⊔ W).baseChange ℝ = V.baseChange ℝ ⊔ W.baseChange ℝ := by
  have hspan : Submodule.span ℚ ((V : Set L) ∪ (W : Set L)) = V ⊔ W := by
    rw [Submodule.span_union, Submodule.span_eq, Submodule.span_eq]
  rw [← hspan, Submodule.baseChange_span, Set.image_union, Submodule.span_union,
    ← Submodule.baseChange_span, ← Submodule.baseChange_span,
    Submodule.span_eq, Submodule.span_eq]

private theorem exists_typeI_orbit_of_coefficients (D : RationalFilteredNilmanifold L s n)
    (v : Fin s → ℝ ⊗[ℚ] L)
    (hv : ∀ d, v d ∈ D.filtration.realification.layer (d.val + 1)) :
    ∃ g : D.filtration.realification.PolynomialOrbit (fun _ : Unit => 1),
      g.log = positiveUnivariate v ∧
      D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 g = 1 := by
  have hadapt : D.filtration.realification.Adapted (fun _ : Unit => 1) (positiveUnivariate v) := by
    apply (D.filtration.realification.adapted_iff_coefficients _ _).mpr
    apply positiveUnivariate_coefficients_mem
    intro d
    simpa only [Finsupp.weight_single, smul_eq_mul, mul_one] using hv d
  refine ⟨polynomialOrbitOfLog (positiveUnivariate v) hadapt, rfl, ?_⟩
  apply NilpotentLieBCHGroup.ext
  change eval (fun _ : Unit => (0 : ℚ)) (positiveUnivariate v) = 0
  rw [eval_zero_eq_coefficient, positiveUnivariate_zero]

theorem exists_rank_two_reassembly_of_layers (D : RationalFilteredNilmanifold L s n)
    (R : D.DegreeRankStructure r) (hs : 1 ≤ s)
    (g : D.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hg : D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 g = 1)
    (A : Fin s → Submodule ℚ L)
    (hA : ∀ d, A d ≤ D.filtration.layer (d.val + 1))
    (e q : Fin s → ℝ ⊗[ℚ] L)
    (he : ∀ d, e d ∈ D.filtration.realification.layer (d.val + 1))
    (hq : ∀ d, q d ∈ D.filtration.realification.layer (d.val + 1))
    {H M : ℝ} (hH : 0 < H) (hM : 0 ≤ M)
    (hsmooth : ∀ d, ‖(D.basis.baseChange ℝ).equivFun (e d)‖ ≤ M / H ^ (d.val + 1))
    (l : Fin s → ℕ) (hl : ∀ d, 0 < l d)
    (hgrid : ∀ d, (D.basis.baseChange ℝ).equivFun (q d) ∈ realDenominatorGrid (l d))
    (hres : ∀ d, coefficients g.log (Finsupp.single () (d.val + 1)) - (e d + q d) ∈
      (A d ⊔ R.filtration.layer (d.val + 1) 2).baseChange ℝ) :
    let w : Unit → ℕ := fun _ => 1
    let m := ∏ d, l d
    0 < m ∧ (∀ d, l d ∣ m) ∧
    ∃ ε K U ρ : D.filtration.realification.PolynomialOrbit w,
      ε.log = positiveUnivariate e ∧ ρ.log = positiveUnivariate q ∧
      D.filtration.realification.polynomialOrbitEval w 0 ε = 1 ∧
      D.filtration.realification.polynomialOrbitEval w 0 K = 1 ∧
      D.filtration.realification.polynomialOrbitEval w 0 U = 1 ∧
      D.filtration.realification.polynomialOrbitEval w 0 ρ = 1 ∧
      CoefficientBound (D.basis.baseChange ℝ) (fun _ : Unit => H) M ε.log ∧
      CoefficientGrid (D.basis.baseChange ℝ) m ρ.log ∧ ε * K * U * ρ = g ∧
      ∀ d : Fin s,
        coefficients K.log (Finsupp.single () (d.val + 1)) ∈
          (R.filtration.layer (d.val + 1) 2).baseChange ℝ ∧
        coefficients U.log (Finsupp.single () (d.val + 1)) ∈
          (A d).baseChange ℝ := by
  classical
  intro w m
  have hsplit (d : Fin s) : coefficients g.log (Finsupp.single () (d.val + 1)) - (e d + q d) ∈
      (A d).baseChange ℝ ⊔
        (R.filtration.layer (d.val + 1) 2).baseChange ℝ := by
    rw [← typeI_real_submodule_sup]
    exact hres d
  choose v hv k hk hsum using fun d => Submodule.mem_sup.mp (hsplit d)
  have hvLayer (d : Fin s) : v d ∈ D.filtration.realification.layer (d.val + 1) :=
    Submodule.baseChange_mono ℝ (hA d) (hv d)
  obtain ⟨ε, hε, hε0⟩ := exists_typeI_orbit_of_coefficients D e he
  obtain ⟨U, hU, hU0⟩ := exists_typeI_orbit_of_coefficients D v hvLayer
  obtain ⟨ρ, hρ, hρ0⟩ := exists_typeI_orbit_of_coefficients D q hq
  let α (d : Fin s) : Unit →₀ ℕ := Finsupp.single () (d.val + 1)
  have hweight (d : Fin s) : Finsupp.weight w (α d) = d.val + 1 := by
    simp [α, w, Finsupp.weight_single]
  have hcoeff (d : Fin s) : coefficients g.log (α d) -
      (coefficients ε.log (α d) +
        coefficients (1 : D.filtration.realification.PolynomialOrbit w).log (α d) +
        coefficients U.log (α d) + coefficients ρ.log (α d)) ∈
      (R.filtration.layer (Finsupp.weight w (α d)) 2).baseChange ℝ := by
    rw [hweight, hε, hU, hρ, show (1 : D.filtration.realification.PolynomialOrbit w).log = 0 from rfl]
    simp only [α, positiveUnivariate_coefficient, map_zero, Finsupp.zero_apply, add_zero]
    have heq : coefficients g.log (Finsupp.single () (d.val + 1)) - (e d + v d + q d) = k d := by
      calc
        _ = (coefficients g.log (Finsupp.single () (d.val + 1)) - (e d + q d)) - v d := by abel
        _ = k d := by rw [← hsum d]; abel
    rw [heq]
    exact hk d
  obtain ⟨K, hK0, hprod, hK⟩ := R.exists_polynomialOrbit_factorization_rank_two hs w α
    g ε 1 U ρ hg hε0 (map_one _) hU0 hρ0 hcoeff
  have hm : 0 < m := Finset.prod_pos (fun d _ => hl d)
  have hdiv (d : Fin s) : l d ∣ m := Finset.dvd_prod_of_mem l (Finset.mem_univ d)
  refine ⟨hm, hdiv, ε, K, U, ρ, hε, hρ, hε0, hK0, hU0, hρ0, ?_, ?_, ?_, ?_⟩
  · rw [hε]
    apply positiveUnivariate_coefficientBound (D.basis.baseChange ℝ) e _ (fun _ => hH) hM
    intro d
    rw [monomialScale, Finsupp.prod_single_index
      (a := ()) (b := d.val + 1) (h := fun _ j => H ^ j) (pow_zero H)]
    exact hsmooth d
  · rw [hρ]
    apply positiveUnivariate_coefficientGrid
    intro d
    exact realDenominatorGrid_subset_of_dvd (hl d) (hdiv d) (hgrid d)
  · simpa only [mul_one] using hprod
  · intro d
    refine ⟨?_, ?_⟩
    · have h := hK d
      rw [hweight d] at h
      exact h
    · rw [hU, positiveUnivariate_coefficient]
      exact hv d

theorem exists_typeI_rank_two_reassembly (D : RationalFilteredNilmanifold L s n)
    (R : D.DegreeRankStructure r) (hs : 1 ≤ s)
    (g : D.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hg : D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 g = 1)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (e q : Fin s → ℝ ⊗[ℚ] L)
    (he : ∀ d, e d ∈ D.filtration.realification.layer (d.val + 1))
    (hq : ∀ d, q d ∈ D.filtration.realification.layer (d.val + 1))
    {H M : ℝ} (hH : 0 < H) (hM : 0 ≤ M)
    (hsmooth : ∀ d, ‖(D.basis.baseChange ℝ).equivFun (e d)‖ ≤ M / H ^ (d.val + 1))
    (l : Fin s → ℕ) (hl : ∀ d, 0 < l d)
    (hgrid : ∀ d, (D.basis.baseChange ℝ).equivFun (q d) ∈ realDenominatorGrid (l d))
    (hres : ∀ d, coefficients g.log (Finsupp.single () (d.val + 1)) - (e d + q d) ∈
      (D.filtration.gradedRefiltrationLayer W (d.val + 1) ⊔
        R.filtration.layer (d.val + 1) 2).baseChange ℝ) :
    let w : Unit → ℕ := fun _ => 1
    let m := ∏ d, l d
    0 < m ∧ (∀ d, l d ∣ m) ∧
    ∃ ε K U ρ : D.filtration.realification.PolynomialOrbit w,
      ε.log = positiveUnivariate e ∧ ρ.log = positiveUnivariate q ∧
      D.filtration.realification.polynomialOrbitEval w 0 ε = 1 ∧
      D.filtration.realification.polynomialOrbitEval w 0 K = 1 ∧
      D.filtration.realification.polynomialOrbitEval w 0 U = 1 ∧
      D.filtration.realification.polynomialOrbitEval w 0 ρ = 1 ∧
      CoefficientBound (D.basis.baseChange ℝ) (fun _ : Unit => H) M ε.log ∧
      CoefficientGrid (D.basis.baseChange ℝ) m ρ.log ∧ ε * K * U * ρ = g ∧
      ∀ d : Fin s,
        coefficients K.log (Finsupp.single () (d.val + 1)) ∈
          (R.filtration.layer (d.val + 1) 2).baseChange ℝ ∧
        coefficients U.log (Finsupp.single () (d.val + 1)) ∈
          (D.filtration.gradedRefiltrationLayer W (d.val + 1)).baseChange ℝ :=
  exists_rank_two_reassembly_of_layers D R hs g hg (fun d => D.filtration.gradedRefiltrationLayer W (d.val + 1))
    (fun d => D.filtration.gradedRefiltrationLayer_le W (d.val + 1)) e q he hq hH hM hsmooth l hl hgrid hres

end PrimeUniformity

end

section
namespace PrimeUniformity

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration
open Module VectorPolynomial
open scoped BigOperators TensorProduct

theorem exists_uniform_intrinsic_typeI_orbits_of_dense_rows (s : ℕ) (hs : 1 ≤ s) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ {V : Type} [LieRing V] [LieAlgebra ℚ V] {r n : ℕ}
        (D : RationalFilteredNilmanifold V s n) (R : D.DegreeRankStructure r)
        (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) (ω : Fin n → ℕ)
        (hF : ∀ d, D.filtration.layer d = Submodule.span ℚ (D.basis '' {i | d ≤ ω i}))
        (g : D.filtration.realification.PolynomialOrbit (fun _ : Unit => 1)),
      D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 g = 1 →
      ∀ {J : Fin s → Type} [∀ j, Fintype (J j)] (η : ∀ j, V →ₗ[ℚ] (J j → ℚ)),
      (∀ j, LinearMap.ker (η j) = D.filtration.gradedRefiltrationLayer W (j.val + 1) ⊔
        R.filtration.layer (j.val + 1) 2) →
      ∀ (B : ℕ), 1 ≤ B → (∀ j i k, RationalHeightLE (η j (D.basis i) k) B) →
      ∀ (m : ∀ j, J j → ℕ), (∀ j i, 0 < m j i) → ∀ (L : ℕ) {t H X₀ X : ℝ},
      1 ≤ t → 0 ≤ H → H ≤ Real.exp t → (∀ j i, (m j i : ℝ) ≤ Real.exp t) →
      (n : ℝ) ≤ t → (B : ℝ) ≤ Real.exp t → (Fintype.card ((Σ j : Fin s, J j) × Bool) : ℝ) ≤ t →
      0 < L → Real.exp ((C : ℝ) * t) ≤ X₀ / L → 0 < X → X * Real.exp (-t) ≤ X₀ →
      Real.exp (separationBudget ((C : ℝ) * t ^ 2)) ≤ X →
      ∀ (S : Finset ℕ), S ⊆ dyadicDilationInterval L →
      Real.exp (-t) * ((dyadicDilationInterval L).card : ℝ) ≤ S.card →
      (∀ d ∈ S, ∀ j i, ∃ a : ℤ,
        |((m j i : ℝ) * realifyCoordinateMap (η j)
          (coefficients g.log (Finsupp.single () (j.val + 1))) i) * (d : ℝ) ^ (j.val + 1) - a| ≤
            H / (X₀ / L) ^ (j.val + 1)) →
      let w : Unit → ℕ := fun _ => 1
      let p := (C : ℝ) * t ^ 2
      ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤ Real.exp ((s : ℝ) * (p + 2) ^ 36) ∧
        ∃ ε K U γ : D.filtration.realification.PolynomialOrbit w,
          D.filtration.realification.polynomialOrbitEval w 0 ε = 1 ∧
          D.filtration.realification.polynomialOrbitEval w 0 K = 1 ∧
          D.filtration.realification.polynomialOrbitEval w 0 U = 1 ∧
          D.filtration.realification.polynomialOrbitEval w 0 γ = 1 ∧
          CoefficientBound (D.basis.baseChange ℝ) (fun _ : Unit => X)
            (Real.exp ((p + 2) ^ 18 + p)) ε.log ∧
          CoefficientGrid (D.basis.baseChange ℝ) M γ.log ∧ ε * K * U * γ = g ∧
          ∀ j : Fin s,
            coefficients K.log (Finsupp.single () (j.val + 1)) ∈
              (R.filtration.layer (j.val + 1) 2).baseChange ℝ ∧
            coefficients U.log (Finsupp.single () (j.val + 1)) ∈
              (D.filtration.gradedRefiltrationLayer W (j.val + 1)).baseChange ℝ := by
  obtain ⟨C, hC, hScalar⟩ := exists_uniform_typeI_coefficient_recovery s
  refine ⟨C, hC, ?_⟩
  intro V _ _ r n D R W ω hF g hg J _ η hker B hB hheight m hm L t H X₀ X ht hH hHt hmt hn hBt hcard
    hL hside hX hX₀ hXlift S hS hdense hnear w p
  let θ (j : Fin s) (i : J j) := realifyCoordinateMap (η j)
    (coefficients g.log (Finsupp.single () (j.val + 1))) i
  obtain ⟨l, hl, hlp, hrows⟩ := hScalar θ m hm L ht hH hHt hmt hcard hL hside hX hX₀ S hS hdense hnear
  choose a ha using hrows
  have ht₀ : 0 ≤ t := zero_le_one.trans ht
  have ht2 : t ≤ t ^ 2 := by nlinarith only [mul_nonneg ht₀ (sub_nonneg.mpr ht)]
  have htp : t ≤ p := ht2.trans (by
    change t ^ 2 ≤ (C : ℝ) * t ^ 2
    exact le_mul_of_one_le_left (sq_nonneg t) (by exact_mod_cast hC))
  have hJ (j : Fin s) : (Fintype.card (J j) : ℝ) ≤ p := by
    have hc : Fintype.card (J j) ≤ Fintype.card ((Σ d : Fin s, J d) × Bool) := by
      rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma]
      exact (Finset.single_le_sum (f := fun i : Fin s => Fintype.card (J i))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (Nat.le_mul_of_pos_right _ (by decide : 0 < (2 : ℕ)))
    exact ((Nat.cast_le.mpr hc).trans hcard).trans htp
  have hBp : (B : ℝ) ≤ Real.exp p := hBt.trans (Real.exp_le_exp.mpr htp)
  obtain ⟨q, hq, e, b, he, hb, heBound, hbGrid, hres⟩ :=
    exists_typeI_rank_two_coefficient_lifts D R W ω hF η hker hB hl hheight
      (ht₀.trans htp) (hn.trans htp) hJ hBp hlp hXlift g a ha
  obtain ⟨hMpos, _, ε, K, U, γ, _, _, hε0, hK0, hU0, hγ0, hε, hγ, hprod, hKU⟩ :=
    exists_typeI_rank_two_reassembly D R hs g hg W e b he hb hX (Real.exp_pos _).le
      heBound q (fun j => (hq j).1) hbGrid hres
  have hM : ((∏ j, q j : ℕ) : ℝ) ≤ Real.exp ((s : ℝ) * (p + 2) ^ 36) := by
    rw [Nat.cast_prod]
    calc
      _ ≤ ∏ _j : Fin s, Real.exp ((p + 2) ^ 36) :=
        Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg (q j)) (fun j _ => (hq j).2)
      _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.exp_nat_mul]
  exact ⟨∏ j, q j, hMpos, hM, ε, K, U, γ, hε0, hK0, hU0, hγ0, hε, hγ, hprod, hKU⟩

end PrimeUniformity

end
