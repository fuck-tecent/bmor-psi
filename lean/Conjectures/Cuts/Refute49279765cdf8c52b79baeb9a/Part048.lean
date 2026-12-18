import Mathlib
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part047
import Conjectures.Erdos.ProgressionsPort.G0046
import Conjectures.Erdos.ProgressionsPort.G0053
import Conjectures.Erdos.ProgressionsPort.G0086
import Conjectures.Erdos.ProgressionsPort.G0122

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace PrimeUniformity

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration
open Module RationalFilteredNilmanifold VectorPolynomial
open scoped BigOperators TensorProduct

universe u

section PairAxes

variable {L M : Type u} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
    {s d e : ℕ} (D : RationalFilteredNilmanifold L s d) (E : RationalFilteredNilmanifold M s e)
    {σ ι : Type*} {w : σ → ℕ}

theorem intrinsic_pairOrbit_log_add_axes
    (p : D.filtration.realification.PolynomialOrbit w)
    (q : E.filtration.realification.PolynomialOrbit w) :
    (pairOrbit D E p q).log = (pairOrbit D E p 1).log + (pairOrbit D E 1 q).log := by
  have h₁ : (1 : D.filtration.realification.PolynomialOrbit w).log = 0 := rfl
  have h₂ : (1 : E.filtration.realification.PolynomialOrbit w).log = 0 := rfl
  let A := VectorPolynomial.map (σ := σ)
    ((realProductSingle (L := BoolLieFamily L M) true).restrictScalars ℚ)
  let B := VectorPolynomial.map (σ := σ)
    ((realProductSingle (L := BoolLieFamily L M) false).restrictScalars ℚ)
  have hsum (a : D.filtration.realification.PolynomialOrbit w)
      (b : E.filtration.realification.PolynomialOrbit w) :
      (pairOrbit D E a b).log = A a.log + B b.log := by
    let inputs (i : Bool) : (pairModels D E i).filtration.realification.PolynomialOrbit w := by
      cases i
      · exact b
      · exact a
    change (∑ i : Bool, VectorPolynomial.map
      ((realProductSingle (L := BoolLieFamily L M) i).restrictScalars ℚ) (inputs i).log) = _
    rw [Fintype.sum_bool]
    rfl
  have hA : A (1 : D.filtration.realification.PolynomialOrbit w).log = 0 :=
    (congrArg A h₁).trans A.map_zero
  have hB : B (1 : E.filtration.realification.PolynomialOrbit w).log = 0 :=
    (congrArg B h₂).trans B.map_zero
  have hleft : (pairOrbit D E p 1).log = A p.log :=
    (hsum p 1).trans ((congrArg (A p.log + ·) hB).trans (add_zero _))
  have hright : (pairOrbit D E 1 q).log = B q.log :=
    (hsum 1 q).trans ((congrArg (· + B q.log) hA).trans (zero_add _))
  exact (hsum p q).trans (congrArg₂ (· + ·) hleft.symm hright.symm)

theorem intrinsic_pairOrbitSymbol_coord_add_axes
    (p : D.filtration.realification.PolynomialOrbit w)
    (q : E.filtration.realification.PolynomialOrbit w)
    (b : Basis ι ℚ (PairAlgebra L M)) (ω : ι → ℕ)
    (hF : ∀ j, ((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D E)))).layer j = Submodule.span ℚ (b '' {i | j ≤ ω i})) :
    (pairOrbitSymbol D E p q b ω hF).coord =
      (pairOrbitSymbol D E p 1 b ω hF).coord + (pairOrbitSymbol D E 1 q b ω hF).coord := by
  change ((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D E)))).realSymbolOfPolynomial b ω hF w (pairOrbit D E p q).log =
    ((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D E)))).realSymbolOfPolynomial b ω hF w (pairOrbit D E p 1).log +
      ((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D E)))).realSymbolOfPolynomial b ω hF w (pairOrbit D E 1 q).log
  rw [intrinsic_pairOrbit_log_add_axes, map_add]

end PairAxes

section NativeRows

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s n r : ℕ}
    (D : RationalFilteredNilmanifold L s n) (R : D.DegreeRankStructure r)

def intrinsicTypeIIFourSlotMap : PairAlgebra L L →ₗ⁅ℚ⁆ (Fin 4 → L) :=
  liePiMap (M := fun _ : Fin 4 => L) (fun j =>
    if j = 0 then liePiEval (R := ℚ) true else if j = 2 then liePiEval (R := ℚ) false else 0)

theorem intrinsicTypeIIFourSlotMap_frequency (η : L →ₗ[ℚ] ℚ) (x : PairAlgebra L L) :
    pairFrequency η (-η) x = η ((intrinsicTypeIIFourSlotMap (L := L)) x 0) + η ((intrinsicTypeIIFourSlotMap (L := L)) x 1) - η ((intrinsicTypeIIFourSlotMap (L := L)) x 2) - η ((intrinsicTypeIIFourSlotMap (L := L)) x 3) := by
  have h0 : (intrinsicTypeIIFourSlotMap (L := L)) x 0 = x true := rfl
  have h1 : (intrinsicTypeIIFourSlotMap (L := L)) x 1 = 0 := rfl
  have h2 : (intrinsicTypeIIFourSlotMap (L := L)) x 2 = x false := rfl
  have h3 : (intrinsicTypeIIFourSlotMap (L := L)) x 3 = 0 := rfl
  simp only [pairFrequency_apply, h0, h1, h2, h3, map_zero, sub_eq_add_neg, neg_zero, add_zero]
  rfl

theorem intrinsicTypeIIFourSlotMap_mem_layer (d : ℕ) (x : PairAlgebra L L)
    (hx : x ∈ ((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).layer d) (i : Fin 4) : (intrinsicTypeIIFourSlotMap (L := L)) x i ∈ R.filtration.layer d 1 := by
  change x ∈ (NilpotentLieFiltration.pi (fun j => (pairModels D D j).filtration)).layer d at hx
  rw [NilpotentLieFiltration.mem_pi_layer] at hx
  rw [← R.filtration.rank_zero_eq_one]
  change (intrinsicTypeIIFourSlotMap (L := L)) x i ∈ R.filtration.associatedDegree.layer d
  rw [R.associated]
  by_cases hi : i = 0
  · subst i
    change x true ∈ D.filtration.layer d
    exact hx true
  by_cases hi₂ : i = 2
  · subst i
    change x false ∈ D.filtration.layer d
    exact hx false
  · simp [intrinsicTypeIIFourSlotMap, hi, hi₂]

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    {ι : Type*}

set_option maxHeartbeats 1000000 in
theorem intrinsic_typeII_dilation_projected_row_eq
    (T : D.Niltest (fun _ : Unit => 1)) (d e k : ℕ)
    (b : Basis ι ℚ (PairAlgebra L L)) (ω : ι → ℕ)
    (hF : ∀ j, ((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (row : (Fin 4 → R.filtration.HigherHorizontal
      (Finsupp.weight (fun _ : Unit => 1) (Finsupp.single () k))) →ₗ[ℚ] ℚ) :
    let f := projectedHorizontalRow R.filtration (RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D))) (intrinsicTypeIIFourSlotMap (L := L)) (intrinsicTypeIIFourSlotMap_mem_layer D R) (fun _ => 1) (Finsupp.single () k) row
    let V := T.scalarAffinePullback (d : ℚ) (fun _ => 0)
    let W := (T.scalarAffinePullback (e : ℚ) (fun _ => 0)).conjugate
    f (pairOrbitSymbol D D V.orbit W.orbit b ω hF).coord =
      f (pairOrbitSymbol D D T.orbit 1 b ω hF).coord * (d : ℝ) ^ k +
        f (pairOrbitSymbol D D 1 T.orbit b ω hF).coord * (e : ℝ) ^ k := by
  intro f V W
  let w : Unit → ℕ := fun _ => 1
  let α := Finsupp.single () k
  have hweight : Finsupp.weight w α = k := by
    simp only [α, Finsupp.weight_single, w, nsmul_eq_mul, Nat.cast_id, mul_one]
  have hleft : pairOrbitSymbol D D V.orbit 1 b ω hF =
      ((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).realPolynomialSymbolDilationHom w (d : ℚ) (pairOrbitSymbol D D T.orbit 1 b ω hF) := by
    simpa only [V, w, Niltest.scalarAffinePullback, Niltest.substitute, map_one] using
      pairOrbitSymbol_scalarAffine_substitute D D T.orbit 1 b ω hF
      (d : ℚ) (fun _ : Unit => 0)
  have hright : pairOrbitSymbol D D 1 W.orbit b ω hF =
      ((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).realPolynomialSymbolDilationHom w (e : ℚ) (pairOrbitSymbol D D 1 T.orbit b ω hF) := by
    simpa only [W, w, Niltest.conjugate, Niltest.scalarAffinePullback, Niltest.substitute, map_one] using
      pairOrbitSymbol_scalarAffine_substitute D D 1 T.orbit b ω hF
      (e : ℚ) (fun _ : Unit => 0)
  rw [intrinsic_pairOrbitSymbol_coord_add_axes, map_add, hleft, hright,
    realPolynomialSymbolDilationHom_coord, realPolynomialSymbolDilationHom_coord]
  change projectedHorizontalRow R.filtration (RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D))) (intrinsicTypeIIFourSlotMap (L := L)) (intrinsicTypeIIFourSlotMap_mem_layer D R) w α row
      (((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).realPolynomialSymbolDilation w (d : ℚ) (pairOrbitSymbol D D T.orbit 1 b ω hF).coord) +
    projectedHorizontalRow R.filtration (RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D))) (intrinsicTypeIIFourSlotMap (L := L)) (intrinsicTypeIIFourSlotMap_mem_layer D R) w α row
      (((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).realPolynomialSymbolDilation w (e : ℚ) (pairOrbitSymbol D D 1 T.orbit b ω hF).coord) = _
  rw [projectedHorizontalRow_dilation, projectedHorizontalRow_dilation]
  simp only [hweight, Rat.cast_natCast, f]
  ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
theorem intrinsic_typeII_projected_row_near_integer [Fintype ι]
    (hs : 1 ≤ s) (T : D.Niltest (fun _ : Unit => 1)) (d e k : ℕ)
    (b : Basis ι ℚ (PairAlgebra L L)) (ω : ι → ℕ)
    (hF : ∀ j, ((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    {H : ℝ} (hH : 0 < H) (p : ℝ) (l : ℕ) (U : LieSubalgebra ℚ ((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).AssociatedGraded)
    (row : (Fin 4 → R.filtration.HigherHorizontal
      (Finsupp.weight (fun _ : Unit => 1) (Finsupp.single () k))) →ₗ[ℚ] ℚ)
    (hrow : (R.filtration.layerHorizontalImage (((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).gradedRefiltrationLayer U) (intrinsicTypeIIFourSlotMap (L := L))
      (fun j x hx => (intrinsicTypeIIFourSlotMap_mem_layer D R) j x (((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).gradedRefiltrationLayer_le U j hx))
        (Finsupp.weight (fun _ : Unit => 1) (Finsupp.single () k))) ≤ LinearMap.ker row)
    (q : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hinteger : ∀ z : SymbolBasisIndex (fun _ : Unit => 1) ω, ∃ a : ℤ,
      (q : ℚ) * row (R.filtration.projectedHorizontalSymbolCoefficient (RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D))) (intrinsicTypeIIFourSlotMap (L := L)) (intrinsicTypeIIFourSlotMap_mem_layer D R) (fun _ => 1)
        (Finsupp.single () k) (((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).polynomialSymbolBasis b ω hF (fun _ => 1) z)) =
          (a : ℚ) ∧ |(a : ℝ)| ≤ A) :
    let V := T.scalarAffinePullback (d : ℚ) (fun _ => 0)
    let W := (T.scalarAffinePullback (e : ℚ) (fun _ => 0)).conjugate
    let Z := pairOrbitSymbol D D V.orbit W.orbit b ω hF
    ((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).SymbolFactorizationIn b ω hF (fun _ => H) Z p l U →
      let f := projectedHorizontalRow R.filtration (RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D))) (intrinsicTypeIIFourSlotMap (L := L)) (intrinsicTypeIIFourSlotMap_mem_layer D R) (fun _ => 1) (Finsupp.single () k) row
      ∃ a : ℤ, |((↑(q * l) : ℝ) * f (pairOrbitSymbol D D T.orbit 1 b ω hF).coord) * (d : ℝ) ^ k +
        ((↑(q * l) : ℝ) * f (pairOrbitSymbol D D 1 T.orbit b ω hF).coord) * (e : ℝ) ^ k -
          (a : ℝ)| ≤ (l : ℝ) * (↑(Fintype.card ι * (s + 1) * 2 ^ s) : ℝ) * A * Real.exp p / H ^ k := by
  intro V W Z hfactor f
  have hsep : f Z.coord =
    f (pairOrbitSymbol D D T.orbit 1 b ω hF).coord * (d : ℝ) ^ k +
      f (pairOrbitSymbol D D 1 T.orbit b ω hF).coord * (e : ℝ) ^ k :=
    intrinsic_typeII_dilation_projected_row_eq D R T d e k b ω hF row
  obtain ⟨a, ha⟩ := projected_horizontal_row_near_integer R.filtration (RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D))) (intrinsicTypeIIFourSlotMap (L := L)) (intrinsicTypeIIFourSlotMap_mem_layer D R) hs b ω hF
    (fun _ : Unit => H) (fun _ => hH) Z p l U hfactor (Finsupp.single () k) row hrow q hA hinteger
  have hmul : (↑(q * l) : ℝ) * f Z.coord =
    ((↑(q * l) : ℝ) * f (pairOrbitSymbol D D T.orbit 1 b ω hF).coord) * (d : ℝ) ^ k +
      ((↑(q * l) : ℝ) * f (pairOrbitSymbol D D 1 T.orbit b ω hF).coord) * (e : ℝ) ^ k := by
    rw [hsep]
    ring
  refine ⟨a, ?_⟩
  rw [← hmul]
  have hscale : monomialScale (fun _ : Unit => H) (Finsupp.single () k) = H ^ k := by
    simp [monomialScale, Finsupp.prod_single_index]
  simpa only [f, hscale, Fintype.card_unique, Nat.one_add, Nat.reduceAdd] using ha

end NativeRows

end PrimeUniformity

end

section
namespace PrimeUniformity

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration
open Module VectorPolynomial
open scoped TensorProduct

private theorem typeI_symbol_factorization_cast {V ι : Type*} [LieRing V] [LieAlgebra ℚ V]
    {s : ℕ} {F G : NilpotentLieFiltration V s} (h : F = G)
    (b : Basis ι ℚ V) (ω : ι → ℕ)
    (hF : ∀ d, F.layer d = Submodule.span ℚ (b '' {i | d ≤ ω i}))
    (hG : ∀ d, G.layer d = Submodule.span ℚ (b '' {i | d ≤ ω i}))
    (p₀ p₁ : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] V)) (hlog : p₁ = p₀)
    (W : LieSubalgebra ℚ F.AssociatedGraded) (d l : ℕ) (H P : ℝ) :
    let w : Unit → ℕ := fun _ => 1
    let W' := cast (congrArg (fun M : NilpotentLieFiltration V s => LieSubalgebra ℚ M.AssociatedGraded) h) W
    F.SymbolFactorizationIn b ω hF (fun _ : Unit => H)
      (F.realPolynomialSymbolDilationHom w (d : ℚ) ⟨F.realSymbolOfPolynomial b ω hF w p₀⟩) P l W →
    G.SymbolFactorizationIn b ω hG (fun _ : Unit => H)
      (G.realPolynomialSymbolDilationHom w (d : ℚ) ⟨G.realSymbolOfPolynomial b ω hG w p₁⟩) P l W' := by
  subst G
  subst p₁
  exact fun hfactor => hfactor

theorem intrinsic_typeI_pullback_factorization_for_rank_orbit
    {V : Type*} [LieRing V] [LieAlgebra ℚ V] {s n r : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] [T2Space (ℝ ⊗[ℚ] V)]
    (D : RationalFilteredNilmanifold V s n) (R : D.DegreeRankStructure r) (ω : Fin n → ℕ)
    (hF : ∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}))
    (T : D.Niltest (fun _ : Unit => 1)) (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (d l : ℕ) (H P : ℝ)
    (hintrinsic : D.filtration.SymbolFactorizationIn D.basis ω hF (fun _ : Unit => H)
      ((T.scalarAffinePullback (d : ℚ) (fun _ => 0)).symbol D.basis ω hF) P l W) :
    let w : Unit → ℕ := fun _ => 1
    let F := R.filtration.associatedDegree
    let hF' : ∀ j, F.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ ω i}) := fun j =>
      (congrArg (fun M : NilpotentLieFiltration V s => M.layer j) R.associated).trans (hF j)
    let W' : LieSubalgebra ℚ F.AssociatedGraded :=
      cast (congrArg (fun M : NilpotentLieFiltration V s => LieSubalgebra ℚ M.AssociatedGraded) R.associated.symm) W
    let g : F.realification.PolynomialOrbit w := R.orbitEquiv w T.orbit
    let Xg : F.RealPolynomialSymbolGroup w := ⟨F.realSymbolOfPolynomial D.basis ω hF' w g.log⟩
    F.SymbolFactorizationIn D.basis ω hF' (fun _ : Unit => H)
      (F.realPolynomialSymbolDilationHom w (d : ℚ) Xg) P l W' := by
  intro w F hF' W' g Xg
  rw [T.scalarAffinePullback_symbol] at hintrinsic
  exact typeI_symbol_factorization_cast R.associated.symm D.basis ω hF hF' T.orbit.log g.log
    (R.orbitEquiv_log w T.orbit) W d l H P hintrinsic

end PrimeUniformity

end

section
namespace PrimeUniformity

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s r : ℕ}

def typeISingleSlot : L →ₗ⁅ℚ⁆ (Fin 4 → L) :=
  liePiMap fun i => if i = 0 then LieHom.id else 0

theorem typeISingleSlot_mem_rankOne (G : DegreeRankLieFiltration L s r) :
    ∀ d x, x ∈ G.associatedDegree.layer d → ∀ i, typeISingleSlot x i ∈ G.layer d 1 := by
  intro d x hx i
  rw [G.associatedDegree_layer, G.rank_zero_eq_one] at hx
  by_cases hi : i = 0
  · simpa [typeISingleSlot, hi] using hx
  · simp [typeISingleSlot, hi]

noncomputable def typeIMonomial (j : ℕ) : Unit →₀ ℕ := Finsupp.single () j

@[simp] theorem typeIMonomial_weight (j : ℕ) :
    Finsupp.weight (fun _ : Unit => 1) (typeIMonomial j) = j := by
  simp [typeIMonomial, Finsupp.weight_single]

@[simp] theorem typeIMonomial_scale (T : ℝ) (j : ℕ) :
    monomialScale (fun _ : Unit => T) (typeIMonomial j) = T ^ j := by
  exact Finsupp.prod_single_index (a := ()) (b := j) (h := fun _ n => T ^ n) (pow_zero T)

set_option maxRecDepth 4096 in
theorem typeI_projected_row_near_integer {ι : Type*} [Fintype ι]
    (G : DegreeRankLieFiltration L s r) (hs : 1 ≤ s)
    (b : Module.Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ k, G.associatedDegree.layer k = Submodule.span ℚ (b '' {i | k ≤ ω i}))
    {T : ℝ} (hT : 0 < T)
    (X : G.associatedDegree.RealPolynomialSymbolGroup (fun _ : Unit => 1))
    (d : ℕ) (p : ℝ) (l : ℕ) (U : LieSubalgebra ℚ G.associatedDegree.AssociatedGraded)
    (hfactor : G.associatedDegree.SymbolFactorizationIn b ω hF (fun _ : Unit => T)
      (G.associatedDegree.realPolynomialSymbolDilationHom (fun _ : Unit => 1) (d : ℚ) X) p l U)
    (j : ℕ)
    (row : (Fin 4 → G.HigherHorizontal (Finsupp.weight (fun _ : Unit => 1) (typeIMonomial j))) →ₗ[ℚ] ℚ)
    (hrow : G.layerHorizontalImage (G.associatedDegree.gradedRefiltrationLayer U) typeISingleSlot
      (fun k x hx => typeISingleSlot_mem_rankOne G k x (G.associatedDegree.gradedRefiltrationLayer_le U k hx))
        (Finsupp.weight (fun _ : Unit => 1) (typeIMonomial j)) ≤ LinearMap.ker row)
    (q : ℕ) {A : ℝ} (hA : 0 ≤ A)
    (hinteger : ∀ z : SymbolBasisIndex (fun _ : Unit => 1) ω, ∃ a : ℤ,
      (q : ℚ) * row (G.projectedHorizontalSymbolCoefficient G.associatedDegree typeISingleSlot
        (typeISingleSlot_mem_rankOne G) (fun _ : Unit => 1) (typeIMonomial j)
        (G.associatedDegree.polynomialSymbolBasis b ω hF (fun _ : Unit => 1) z)) = (a : ℚ) ∧ |(a : ℝ)| ≤ A) :
    ∃ a : ℤ, |((↑(q * l) : ℝ) * projectedHorizontalRow G G.associatedDegree typeISingleSlot
      (typeISingleSlot_mem_rankOne G) (fun _ : Unit => 1) (typeIMonomial j) row X.coord) * (d : ℝ) ^ j - a| ≤
      (l : ℝ) * (↑(Fintype.card ι * (s + 1) * 2 ^ s) : ℝ) * A * Real.exp p / T ^ j := by
  obtain ⟨a, ha⟩ := projected_horizontal_row_near_integer G G.associatedDegree typeISingleSlot
    (typeISingleSlot_mem_rankOne G) hs b ω hF (fun _ : Unit => T) (fun _ => hT)
    (G.associatedDegree.realPolynomialSymbolDilationHom (fun _ : Unit => 1) (d : ℚ) X) p l U
    hfactor (typeIMonomial j) row hrow q hA hinteger
  have hdil := projectedHorizontalRow_dilation G G.associatedDegree typeISingleSlot
    (typeISingleSlot_mem_rankOne G) (fun _ : Unit => 1) (d : ℚ) (typeIMonomial j) row X.coord
  simp only [realPolynomialSymbolDilationHom_coord, hdil, Rat.cast_natCast, typeIMonomial_weight,
    typeIMonomial_scale, Fintype.card_unit, Nat.reduceAdd] at ha
  rw [mul_comm ((d : ℝ) ^ j), ← mul_assoc] at ha
  exact ⟨a, ha⟩

theorem exists_typeI_projected_row_integer_columns {ι : Type*} [Fintype ι]
    (G : DegreeRankLieFiltration L s r) (b : Module.Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ k, G.associatedDegree.layer k = Submodule.span ℚ (b '' {i | k ≤ ω i}))
    (j : ℕ)
    (row : (Fin 4 → G.HigherHorizontal (Finsupp.weight (fun _ : Unit => 1) (typeIMonomial j))) →ₗ[ℚ] ℚ) :
    let aCol (z : SymbolBasisIndex (fun _ : Unit => 1) ω) :=
      row (G.projectedHorizontalSymbolCoefficient G.associatedDegree typeISingleSlot
        (typeISingleSlot_mem_rankOne G) (fun _ : Unit => 1) (typeIMonomial j)
        (G.associatedDegree.polynomialSymbolBasis b ω hF (fun _ : Unit => 1) z))
    ∀ {H : ℕ}, 1 ≤ H → (∀ z, RationalHeightLE (aCol z) H) →
    let B := H ^ (Fintype.card ι * (s + 1) * 2 ^ s)
    ∃ q : ℕ, 0 < q ∧ q ≤ B ∧
      ∀ z, ∃ a : ℤ, (q : ℚ) * aCol z = (a : ℚ) ∧ |(a : ℝ)| ≤ (B : ℝ) := by
  classical
  intro aCol H hH hheight B
  let w : Unit → ℕ := fun _ => 1
  let : Fintype (SymbolBasisIndex w ω) := symbolBasisIndexFintype w ω s
    (fun _ => Nat.zero_lt_one) (G.associatedDegree.adaptedBasis_weight_le_step b ω hF)
  have hcard : Fintype.card (SymbolBasisIndex w ω) ≤ Fintype.card ι * (s + 1) * 2 ^ s := by
    simpa only [Fintype.card_unit, Nat.reduceAdd] using
      symbolBasisIndex_card_le w ω s (fun _ => Nat.zero_lt_one)
        (G.associatedDegree.adaptedBasis_weight_le_step b ω hF)
  have hbound : H ^ Fintype.card (SymbolBasisIndex w ω) ≤ B := Nat.pow_le_pow_right hH hcard
  obtain ⟨q, hq, hqB, a, ha, haB⟩ := exists_bounded_integer_array aCol hheight
  refine ⟨q, hq, hqB.trans hbound, fun z => ⟨a z, (ha z).symm, ?_⟩⟩
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast (haB z).trans hbound

end PrimeUniformity

end
