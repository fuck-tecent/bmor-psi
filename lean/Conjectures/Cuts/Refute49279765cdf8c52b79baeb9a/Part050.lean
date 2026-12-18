import Mathlib
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part049
import Conjectures.Erdos.ProgressionsPort.G0004
import Conjectures.Erdos.ProgressionsPort.G0023
import Conjectures.Erdos.ProgressionsPort.G0053
import Conjectures.Erdos.ProgressionsPort.G0074
import Conjectures.Erdos.ProgressionsPort.G0086
import Conjectures.Erdos.ProgressionsPort.G0090

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace PrimeUniformity

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration
open Module VectorPolynomial
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}

theorem typeI_projected_row_eq_ambient_coordinate {σ ι J : Type*}
    (G : DegreeRankLieFiltration L s r) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ k, G.associatedDegree.layer k = Submodule.span ℚ (b '' {i | k ≤ ω i}))
    (w : σ → ℕ) (α : σ →₀ ℕ) (η : L →ₗ[ℚ] (J → ℚ)) (i : J)
    (row : (Fin 4 → G.HigherHorizontal (Finsupp.weight w α)) →ₗ[ℚ] ℚ)
    (hrow : ∀ x : G.associatedDegree.layer (Finsupp.weight w α),
      row (G.layerHorizontalMap G.associatedDegree.layer typeISingleSlot
        (typeISingleSlot_mem_rankOne G) (Finsupp.weight w α) x) = η x.val i)
    (p : G.associatedDegree.realification.adaptedLieSubalgebra w) :
    projectedHorizontalRow G G.associatedDegree typeISingleSlot (typeISingleSlot_mem_rankOne G)
      w α row (G.associatedDegree.realPolynomialSymbolMap b ω hF w p) =
        realifyCoordinateMap η (coefficients p.val α) i := by
  let F := G.associatedDegree
  obtain ⟨x, rfl⟩ := F.realAdaptedPolynomialTensor_surjective w b ω hF p
  rw [F.realPolynomialSymbolMap_apply, F.realAdaptedPolynomialTensor_coe,
    F.realSymbolOfPolynomial_realAdaptedPolynomialMap]
  induction x using TensorProduct.inductionOn with
  | tmul a p =>
    rw [F.realAdaptedPolynomialMap_coefficient_tmul, realifyCoordinateMap_tmul]
    let P := G.projectedHorizontalSymbolCoefficient F typeISingleSlot
      (typeISingleSlot_mem_rankOne G) w α
    change (TensorProduct.AlgebraTensorModule.rid ℚ ℝ ℝ)
      (row.baseChange ℝ (P.baseChange ℝ (a ⊗ₜ[ℚ] F.polynomialSymbolMap w p))) = _
    simp only [LinearMap.baseChange_tmul, P, G.projectedHorizontalSymbolCoefficient_symbol,
      TensorProduct.AlgebraTensorModule.rid_tmul, Rat.smul_def, mul_comm]
    exact congrArg (fun z : ℚ => a * (z : ℝ)) (hrow ⟨coefficients p.val α, p.property α⟩)
  | add x y hx hy => simp only [map_add, Finsupp.add_apply, Pi.add_apply, hx, hy]

theorem exists_typeI_bounded_rows_with_log_coordinates {ι κ : Type*} [Fintype ι] [Fintype κ]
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
      ∀ (g : F.realification.PolynomialOrbit w) i,
        projectedHorizontalRow G F typeISingleSlot (typeISingleSlot_mem_rankOne G) w α (row i)
          (F.realSymbolOfPolynomial b ω hF w g.log) =
            realifyCoordinateMap η (coefficients g.log α) i := by
  intro w α j F V hspan H hH hheight p hp hκ hHexp
  obtain ⟨B, hB, hBexp, m, hm, row, η, hann, hcolumns, hker, hcoordHeight, hrational⟩ :=
    exists_typeI_bounded_horizontal_rows_with_coordinates G b ω hF U d v
      hspan hH hheight hp hκ hHexp
  refine ⟨B, hB, hBexp, m, hm, row, η, hann, hcolumns, hker, hcoordHeight, ?_⟩
  intro g i
  let P : F.realification.adaptedLieSubalgebra w :=
    ⟨g.log, (F.realification.mem_adaptedSubmodule w g.log).mpr g.adapted⟩
  exact typeI_projected_row_eq_ambient_coordinate G b ω hF w α η i (row i)
    (fun x => hrational x i) P

end PrimeUniformity

end

section
namespace PrimeUniformity

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration
open Module VectorPolynomial
open scoped BigOperators TensorProduct

theorem exists_intrinsic_typeI_fast_layer_generators
    {V : Type*} [LieRing V] [LieAlgebra ℚ V] {s r n : ℕ}
    (D : RationalFilteredNilmanifold V s n) (R : D.DegreeRankStructure r)
    (ω : Fin n → ℕ)
    (hF : ∀ d, D.filtration.layer d = Submodule.span ℚ (D.basis '' {i | d ≤ ω i}))
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (u : Fin n → D.filtration.AssociatedGraded)
    (hu : Submodule.span ℚ (Set.range u) = W.toSubmodule)
    {p P : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P) (hn : (n : ℝ) ≤ P) (hRank : R.ComplexityLE p)
    (hHeight : ∀ i k, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis ω hF).repr (u i) k) ≤ P) :
    let Z := p + ((P + 1) + ((P + 1) + 2) ^ 7 + 2) ^ 9
    ∀ j : Fin s,
      (∃ e : Basis (Fin (finrank ℚ (D.filtration.gradedRefiltrationLayer W (j.val + 1)))) ℚ
          (D.filtration.gradedRefiltrationLayer W (j.val + 1)),
        ∀ i k, rationalLogHeight (D.basis.repr (e i : V) k) ≤ Z) ∧
      ∃ m ≤ 2 * n, ∃ v : Fin m → V,
        Submodule.span ℚ (Set.range v) =
          D.filtration.gradedRefiltrationLayer W (j.val + 1) ⊔ R.filtration.layer (j.val + 1) 2 ∧
        ∀ i k, rationalLogHeight (D.basis.repr (v i) k) ≤ Z := by
  classical
  intro Z j
  have hdim : (Fintype.card (Fin n) : ℝ) ≤ P + 1 := by
    simpa only [Fintype.card_fin] using hn.trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨B, _, hB, hFast⟩ := D.filtration.exists_uniform_refiltration_layer_bases
    D.basis ω hF W u hu (one_le_ceil_exp P) (fun i k => rationalHeightLE_ceil_exp (hHeight i k))
    (by linarith only [hP] : 0 ≤ P + 1) hdim hdim (ceil_exp_le_exp_add_one hP)
  obtain ⟨e, he⟩ := hFast (j.val + 1)
  obtain ⟨a, ha⟩ := R.exists_rank_two_basis ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
    (Nat.succ_pos j.val) hRank
  have heZ (i) (k : Fin n) : rationalLogHeight (D.basis.repr (e i : V) k) ≤ Z := by
    apply rationalLogHeight_le_of_height (he i k)
    exact hB.trans (Real.exp_le_exp.mpr (le_add_of_nonneg_left hp))
  have hpZ : p ≤ Z := le_add_of_nonneg_right (by positivity)
  let I := Fin (finrank ℚ (D.filtration.gradedRefiltrationLayer W (j.val + 1))) ⊕
    Fin (finrank ℚ (R.filtration.layer (j.val + 1) 2))
  let v₀ : I → V := Sum.elim (fun i => (e i : V)) (fun i => (a i : V))
  let f := Fintype.equivFin I
  let v : Fin (Fintype.card I) → V := v₀ ∘ f.symm
  have hRange : Set.range v = Set.range v₀ := by
    change Set.range (v₀ ∘ f.symm) = Set.range v₀
    rw [Set.range_comp, f.symm.surjective.range_eq, Set.image_univ]
  let : FiniteDimensional ℚ V := D.basis.finiteDimensional_of_finite
  have hdimV : finrank ℚ V = n := by
    simpa only [Fintype.card_fin] using finrank_eq_card_basis D.basis
  have hsubdim (B' : Submodule ℚ V) : finrank ℚ B' ≤ n := (Submodule.finrank_le B').trans_eq hdimV
  have hcard : Fintype.card I ≤ 2 * n := by
    change Fintype.card (Fin (finrank ℚ (D.filtration.gradedRefiltrationLayer W (j.val + 1))) ⊕
      Fin (finrank ℚ (R.filtration.layer (j.val + 1) 2))) ≤ 2 * n
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, two_mul]
    exact Nat.add_le_add (hsubdim _) (hsubdim _)
  refine ⟨⟨e, heZ⟩, Fintype.card I, hcard, v, ?_, ?_⟩
  · rw [hRange]
    change Submodule.span ℚ (Set.range (Sum.elim (fun i => (e i : V)) (fun i => (a i : V)))) = _
    rw [span_range_sumElim, span_submodule_basis _ e, span_submodule_basis _ a]
  · intro i k
    change rationalLogHeight (D.basis.repr (v₀ (f.symm i)) k) ≤ Z
    cases f.symm i with
    | inl i => exact heZ i k
    | inr i => exact (ha i k).trans hpZ

private theorem typeI_refiltered_layer_cast {V : Type*} [LieRing V] [LieAlgebra ℚ V]
    {s : ℕ} {F G : NilpotentLieFiltration V s} (h : F = G)
    (W : LieSubalgebra ℚ F.AssociatedGraded) (j : ℕ) :
    G.gradedRefiltrationLayer
      (cast (congrArg (fun M : NilpotentLieFiltration V s => LieSubalgebra ℚ M.AssociatedGraded) h) W) j =
      F.gradedRefiltrationLayer W j := by
  subst G
  rfl

theorem exists_intrinsic_typeI_rows_of_fast_layer_generators
    {V : Type*} [LieRing V] [LieAlgebra ℚ V] {s r n k : ℕ}
    (D : RationalFilteredNilmanifold V s n) (R : D.DegreeRankStructure r)
    (ω : Fin n → ℕ)
    (hF : ∀ d, D.filtration.layer d = Submodule.span ℚ (D.basis '' {i | d ≤ ω i}))
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) (j : Fin s) (v : Fin k → V)
    (hspan : Submodule.span ℚ (Set.range v) =
      D.filtration.gradedRefiltrationLayer W (j.val + 1) ⊔ R.filtration.layer (j.val + 1) 2)
    {P : ℝ} (hP : 0 ≤ P) (hk : (k : ℝ) ≤ P)
    (hHeight : ∀ i a, rationalLogHeight (D.basis.repr (v i) a) ≤ P) :
    let w : Unit → ℕ := fun _ => 1
    let G := R.filtration
    let F := G.associatedDegree
    let α := typeIMonomial (j.val + 1)
    let d := Finsupp.weight w α
    let hF' : ∀ a, F.layer a = Submodule.span ℚ (D.basis '' {i | a ≤ ω i}) := fun a =>
      (congrArg (fun M : NilpotentLieFiltration V s => M.layer a) R.associated).trans (hF a)
    let W' : LieSubalgebra ℚ F.AssociatedGraded :=
      cast (congrArg (fun M : NilpotentLieFiltration V s => LieSubalgebra ℚ M.AssociatedGraded) R.associated.symm) W
    ∃ B : ℕ, 1 ≤ B ∧ (B : ℝ) ≤ Real.exp (((P + 1) + 2) ^ 7) ∧
    ∃ m : ℕ, m ≤ n ∧
    ∃ row : Fin m → (Fin 4 → G.HigherHorizontal d) →ₗ[ℚ] ℚ,
    ∃ η : V →ₗ[ℚ] (Fin m → ℚ),
      (∀ i, G.layerHorizontalImage (F.gradedRefiltrationLayer W') typeISingleSlot
        (fun a x hx => typeISingleSlot_mem_rankOne G a x (F.gradedRefiltrationLayer_le W' a hx)) d ≤
          LinearMap.ker (row i)) ∧
      (∀ i (z : SymbolBasisIndex w ω), RationalHeightLE
        (row i (G.projectedHorizontalSymbolCoefficient F typeISingleSlot
          (typeISingleSlot_mem_rankOne G) w α (F.polynomialSymbolBasis D.basis ω hF' w z))) B) ∧
      LinearMap.ker η = D.filtration.gradedRefiltrationLayer W (j.val + 1) ⊔ R.filtration.layer (j.val + 1) 2 ∧
      (∀ a i, RationalHeightLE (η (D.basis a) i) B) ∧
      ∀ (g : D.filtration.realification.PolynomialOrbit w) i,
        let gRank : F.realification.PolynomialOrbit w := R.orbitEquiv w g
        projectedHorizontalRow G F typeISingleSlot (typeISingleSlot_mem_rankOne G) w α (row i)
          (F.realSymbolOfPolynomial D.basis ω hF' w gRank.log) =
            realifyCoordinateMap η (coefficients g.log α) i := by
  intro w G F α d hF' W'
  have hd : d = j.val + 1 := typeIMonomial_weight _
  have hW (a : ℕ) : F.gradedRefiltrationLayer W' a = D.filtration.gradedRefiltrationLayer W a :=
    typeI_refiltered_layer_cast R.associated.symm W a
  have hspan' : Submodule.span ℚ (Set.range v) = F.gradedRefiltrationLayer W' d ⊔ G.layer d 2 := by
    rw [hW, hd]
    exact hspan
  have hk' : (Fintype.card (Fin k) : ℝ) ≤ P + 1 := by
    simpa only [Fintype.card_fin] using hk.trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨B, hB, hBexp, m, hm, row, η, hann, hcolumn, hker, hcoord, hread⟩ :=
    exists_typeI_bounded_rows_with_log_coordinates G D.basis ω hF' W' (j.val + 1) v
      hspan' (one_le_ceil_exp P) (fun i a => rationalHeightLE_ceil_exp (hHeight i a))
      (by linarith only [hP] : 0 ≤ P + 1) hk' (ceil_exp_le_exp_add_one hP)
  refine ⟨B, hB, hBexp, m, (by simpa only [Fintype.card_fin] using hm), row, η,
    hann, hcolumn, ?_, hcoord, ?_⟩
  · have hker' : LinearMap.ker η = F.gradedRefiltrationLayer W' d ⊔ G.layer d 2 := hker
    rw [hW, hd] at hker'
    exact hker'
  · intro g i gRank
    have hh := hread gRank i
    have hglog : gRank.log = g.log := R.orbitEquiv_log w g
    exact hh.trans (congrArg (fun p => realifyCoordinateMap η (coefficients p α) i) hglog)

end PrimeUniformity

end

section
namespace PrimeUniformity

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration
open Module VectorPolynomial
open scoped TensorProduct

set_option maxRecDepth 4096 in
theorem exists_intrinsic_typeI_common_rows
    {V : Type*} [LieRing V] [LieAlgebra ℚ V] {s r n : ℕ}
    (D : RationalFilteredNilmanifold V s n) (R : D.DegreeRankStructure r) (ω : Fin n → ℕ)
    (hF : ∀ d, D.filtration.layer d = Submodule.span ℚ (D.basis '' {i | d ≤ ω i}))
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) (u : Fin n → D.filtration.AssociatedGraded)
    (hu : Submodule.span ℚ (Set.range u) = W.toSubmodule)
    {p P : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P) (hn : (n : ℝ) ≤ P) (hRank : R.ComplexityLE p)
    (hHeight : ∀ i k, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis ω hF).repr (u i) k) ≤ P) :
    let Z := p + ((P + 1) + ((P + 1) + 2) ^ 7 + 2) ^ 9
    let Q := 2 * P + Z
    let B := ⌈Real.exp (((Q + 1) + 2) ^ 7)⌉₊
    let w : Unit → ℕ := fun _ => 1
    let G := R.filtration
    let F := G.associatedDegree
    let hF' : ∀ d, F.layer d = Submodule.span ℚ (D.basis '' {i | d ≤ ω i}) := fun d =>
      (congrArg (fun M : NilpotentLieFiltration V s => M.layer d) R.associated).trans (hF d)
    let W' : LieSubalgebra ℚ F.AssociatedGraded :=
      cast (congrArg (fun M : NilpotentLieFiltration V s => LieSubalgebra ℚ M.AssociatedGraded) R.associated.symm) W
    let α (j : Fin s) := typeIMonomial (j.val + 1)
    let d (j : Fin s) := Finsupp.weight w (α j)
    (∀ j : Fin s, ∃ e : Basis (Fin (finrank ℚ (D.filtration.gradedRefiltrationLayer W (j.val + 1)))) ℚ
      (D.filtration.gradedRefiltrationLayer W (j.val + 1)),
        ∀ i k, rationalLogHeight (D.basis.repr (e i : V) k) ≤ Z) ∧
    1 ≤ B ∧
    ∃ m : Fin s → ℕ, (∀ j, m j ≤ n) ∧
    ∃ row : ∀ j, Fin (m j) → (Fin 4 → G.HigherHorizontal (d j)) →ₗ[ℚ] ℚ,
    ∃ η : ∀ j, V →ₗ[ℚ] (Fin (m j) → ℚ),
      (∀ j i, G.layerHorizontalImage (F.gradedRefiltrationLayer W') typeISingleSlot
        (fun k x hx => typeISingleSlot_mem_rankOne G k x (F.gradedRefiltrationLayer_le W' k hx)) (d j) ≤
          LinearMap.ker (row j i)) ∧
      (∀ j i (z : SymbolBasisIndex w ω), RationalHeightLE
        (row j i (G.projectedHorizontalSymbolCoefficient F typeISingleSlot
          (typeISingleSlot_mem_rankOne G) w (α j) (F.polynomialSymbolBasis D.basis ω hF' w z))) B) ∧
      (∀ j, LinearMap.ker (η j) = D.filtration.gradedRefiltrationLayer W (j.val + 1) ⊔
        R.filtration.layer (j.val + 1) 2) ∧
      (∀ j a i, RationalHeightLE (η j (D.basis a) i) B) ∧
      ∀ (g : D.filtration.realification.PolynomialOrbit w) j i,
        let gRank : F.realification.PolynomialOrbit w := R.orbitEquiv w g
        projectedHorizontalRow G F typeISingleSlot (typeISingleSlot_mem_rankOne G) w (α j) (row j i)
          (F.realSymbolOfPolynomial D.basis ω hF' w gRank.log) =
            realifyCoordinateMap (η j) (coefficients g.log (α j)) i := by
  classical
  intro Z Q B w G F hF' W' α d
  have hgen := exists_intrinsic_typeI_fast_layer_generators D R ω hF W u hu hp hP hn hRank hHeight
  have hZ : 0 ≤ Z := by
    change 0 ≤ p + ((P + 1) + ((P + 1) + 2) ^ 7 + 2) ^ 9
    positivity
  have hZQ : Z ≤ Q := le_add_of_nonneg_left (by positivity : 0 ≤ 2 * P)
  have hQ : 0 ≤ Q := hZ.trans hZQ
  choose k hk v hspan hv using fun j : Fin s => (hgen j).2
  have hkQ (j : Fin s) : (k j : ℝ) ≤ Q := by
    have hkR : (k j : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hk j
    exact hkR.trans ((mul_le_mul_of_nonneg_left hn (by norm_num)).trans
      (le_add_of_nonneg_right hZ))
  have hrow (j : Fin s) := exists_intrinsic_typeI_rows_of_fast_layer_generators D R ω hF W
    j (v j) (hspan j) hQ (hkQ j) (fun i a => (hv j i a).trans hZQ)
  choose B₀ hB₀ hBexp m hm row η hann hcolumn hker hcoord hread using hrow
  have hB (j : Fin s) : B₀ j ≤ B := Nat.cast_le.mp ((hBexp j).trans (Nat.le_ceil _))
  refine ⟨fun j => (hgen j).1, one_le_ceil_exp (((Q + 1) + 2) ^ 7), m, hm, row, η,
    hann, ?_, hker, ?_, ?_⟩
  · intro j i z
    exact (hcolumn j i z).mono (hB j)
  · intro j a i
    exact (hcoord j a i).mono (hB j)
  · intro g j i gRank
    have h := hread j g i
    change projectedHorizontalRow G F typeISingleSlot (typeISingleSlot_mem_rankOne G) w (α j) (row j i)
      (F.realSymbolOfPolynomial D.basis ω hF' w (R.orbitEquiv w g).log) =
        realifyCoordinateMap (η j) (coefficients g.log (α j)) i at h ⊢
    exact h

end PrimeUniformity

end
