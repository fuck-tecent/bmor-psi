import Mathlib
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part048
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part064

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace PrimeUniformity

open OAI.Erdos3

noncomputable def typeIIProjectionBudget (s : ℕ) (z : ℝ) : ℝ :=
  1 + 21 * z + 2 * (s : ℝ) * z +
    (3 * z * (z + 1) * (z + 2) + (z + 2) ^ 5 + z + 153 * z) +
    (typeIIPairedAxisRowLogBudget z + 1) +
    (2 * z + (z * ((s : ℝ) + 1) * 2 ^ s) * ((typeIIPairedGeneratorBudget z + 3) ^ 7 + 2))

theorem typeIIProjectionBudget_bounds {s d B l : ℕ} {z P p B₀ : ℝ}
    (hz : 0 ≤ z) (hp : 0 ≤ p) (hpz : p ≤ z)
    (hB₀ : 0 ≤ B₀) (hB₀z : B₀ ≤ z) (hP : 0 ≤ P) (hPz : P ≤ z)
    (hd : (d : ℝ) ≤ z)
    (hB : (B : ℝ) ≤ Real.exp ((typeIIPairedGeneratorBudget z + 3) ^ 7 + 1))
    (hl : (l : ℝ) ≤ Real.exp P) :
    let N := d * (s + 1) * 2 ^ s
    let t := typeIIProjectionBudget s z
    1 ≤ t ∧ z ≤ t ∧ 21 * p ≤ t ∧ 2 * (s : ℝ) * d ≤ t ∧
    3 * (d : ℝ) * ((d : ℝ) + 1) * (B₀ + 2) + ((P + 2) ^ 5 + P) + 153 * p ≤ t ∧
    (⌈Real.exp (typeIIPairedAxisRowLogBudget z)⌉₊ : ℝ) ≤ Real.exp t ∧
    (↑(B ^ N * l) : ℝ) ≤ Real.exp t ∧
    (l : ℝ) * (N : ℝ) * (B ^ N : ℕ) * Real.exp P ≤ Real.exp t := by
  intro N t
  let Q := typeIIPairedGeneratorBudget z
  let K := (Q + 3) ^ 7 + 1
  let M := z * ((s : ℝ) + 1) * 2 ^ s
  have hN : (N : ℝ) ≤ M := by
    push_cast [N, M]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd (by positivity)) (by positivity)
  have hQ : 0 ≤ Q := by
    have hcost := refiltrationCoordinateBudget_nonneg hz
    dsimp only [Q, typeIIPairedGeneratorBudget]
    positivity
  have hLog : 0 ≤ typeIIPairedAxisRowLogBudget z := by
    unfold typeIIPairedAxisRowLogBudget adaptedMarkedMapHeightBudget
    change 0 ≤ (z + (z + (z + 4) ^ 5 + (z + 2) ^ 4 + 2) ^ 4 + (Q + 3) ^ 7 + 2) ^ 4
    positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hsz : 0 ≤ 2 * (s : ℝ) * z := by positivity
  let D := 3 * z * (z + 1) * (z + 2) + (z + 2) ^ 5 + z + 153 * z
  let E := 2 * z + M * (K + 1)
  have hD₀ : 0 ≤ D := by dsimp only [D]; positivity
  have hE₀ : 0 ≤ E := by dsimp only [E]; positivity
  have ht : t = 1 + 21 * z + 2 * (s : ℝ) * z + D + (typeIIPairedAxisRowLogBudget z + 1) + E := by
    dsimp only [t, typeIIProjectionBudget, D, E, M, K, Q]
    ring
  have hD : 3 * (d : ℝ) * ((d : ℝ) + 1) * (B₀ + 2) + ((P + 2) ^ 5 + P) + 153 * p ≤ D := by
    calc
      _ ≤ 3 * z * (z + 1) * (z + 2) + ((z + 2) ^ 5 + z) + 153 * z := by gcongr
      _ = _ := by dsimp only [D]; ring
  have hcomp : (N : ℝ) * K + (N : ℝ) + 2 * P ≤ E := by
    have hKN := mul_le_mul_of_nonneg_right hN (show 0 ≤ K + 1 by positivity)
    dsimp only [E]
    linarith only [hKN, hPz]
  have hPow : (↑(B ^ N) : ℝ) ≤ Real.exp ((N : ℝ) * K) := by
    rw [Nat.cast_pow, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hB _
  have hNat : (N : ℝ) ≤ Real.exp (N : ℝ) := by linarith [Real.add_one_le_exp (N : ℝ)]
  have hEt : E ≤ t := by rw [ht]; linarith
  refine ⟨by rw [ht]; linarith, by rw [ht]; linarith, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hpz (by norm_num)).trans (by rw [ht]; linarith)
  · exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans (by rw [ht]; linarith)
  · exact hD.trans (by rw [ht]; linarith)
  · exact (ceil_exp_le_exp_add_one hLog).trans (Real.exp_le_exp.mpr (by rw [ht]; linarith))
  · rw [Nat.cast_mul]
    calc
      _ ≤ Real.exp ((N : ℝ) * K) * Real.exp P :=
        mul_le_mul hPow hl (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = Real.exp ((N : ℝ) * K + P) := (Real.exp_add _ _).symm
      _ ≤ Real.exp t := Real.exp_le_exp.mpr ((by
        linarith [Nat.cast_nonneg (α := ℝ) N] : (N : ℝ) * K + P ≤ (N : ℝ) * K + N + 2 * P).trans
          (hcomp.trans hEt))
  · calc
      _ ≤ Real.exp P * Real.exp (N : ℝ) * Real.exp ((N : ℝ) * K) * Real.exp P := by gcongr
      _ = Real.exp ((N : ℝ) * K + N + 2 * P) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 1
        ring
      _ ≤ Real.exp t := Real.exp_le_exp.mpr (hcomp.trans hEt)

end PrimeUniformity

end

section
namespace PrimeUniformity

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration
open Module RationalFilteredNilmanifold
open scoped TensorProduct

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s n r : ℕ}
    (D : RationalFilteredNilmanifold L s n) (R : D.DegreeRankStructure r)
    {ι : Type*} [Fintype ι]

private theorem exists_typeII_integer_symbol_columns
    (b : Basis ι ℚ (PairAlgebra L L)) (ω : ι → ℕ)
    (hF : ∀ k, ((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).layer k = Submodule.span ℚ (b '' {i | k ≤ ω i}))
    (col : SymbolBasisIndex (fun _ : Unit => 1) ω → ℚ)
    {B : ℕ} (hB : 1 ≤ B) (hheight : ∀ z, RationalHeightLE (col z) B) :
    let N := Fintype.card ι * (s + 1) * 2 ^ s
    ∃ q : ℕ, 0 < q ∧ q ≤ B ^ N ∧
      ∀ z, ∃ a : ℤ, (q : ℚ) * col z = (a : ℚ) ∧ |(a : ℝ)| ≤ (B ^ N : ℕ) := by
  classical
  intro N
  let w : Unit → ℕ := fun _ => 1
  let : Fintype (SymbolBasisIndex w ω) := symbolBasisIndexFintype w ω s
    (fun _ => Nat.zero_lt_one) (((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).adaptedBasis_weight_le_step b ω hF)
  have hcard : Fintype.card (SymbolBasisIndex w ω) ≤ N := by
    simpa only [N, Fintype.card_unit, Nat.reduceAdd] using
      symbolBasisIndex_card_le w ω s (fun _ => Nat.zero_lt_one)
        (((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).adaptedBasis_weight_le_step b ω hF)
  have hbound : B ^ Fintype.card (SymbolBasisIndex w ω) ≤ B ^ N :=
    Nat.pow_le_pow_right hB hcard
  obtain ⟨q, hq, hqB, a, ha, haB⟩ := exists_bounded_integer_array col hheight
  refine ⟨q, hq, hqB.trans hbound, fun z => ⟨a z, (ha z).symm, ?_⟩⟩
  rw [← Int.cast_abs, ← Nat.cast_natAbs]
  exact_mod_cast (haB z).trans hbound

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

set_option maxHeartbeats 1000000 in
theorem exists_typeII_projected_rows_of_common_symbol_factors
    {J : Fin s → Type*}
    (hs : 1 ≤ s) (T : D.Niltest (fun _ : Unit => 1))
    (b : Basis ι ℚ (PairAlgebra L L)) (ω : ι → ℕ)
    (hF : ∀ k, ((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).layer k = Submodule.span ℚ (b '' {i | k ≤ ω i}))
    (row : ∀ (j : Fin s), J j → (Fin 4 → R.filtration.HigherHorizontal
      (Finsupp.weight (fun _ : Unit => 1) (Finsupp.single () (j.val + 1)))) →ₗ[ℚ] ℚ)
    (U : LieSubalgebra ℚ ((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).AssociatedGraded)
    (p : ℝ) (l : ℕ) (hl : 0 < l) (S : Finset (ℕ × ℕ)) (side : ℕ × ℕ → ℝ)
    {Y : ℝ} (hY : 0 < Y) (hside : ∀ v ∈ S, Y ≤ side v) {B : ℕ} (hB : 1 ≤ B) :
    let w : Unit → ℕ := fun _ => 1
    let α (j : Fin s) := Finsupp.single () (j.val + 1)
    (∀ v ∈ S,
      let V := T.scalarAffinePullback (v.1 : ℚ) (fun _ => 0)
      let W := (T.scalarAffinePullback (v.2 : ℚ) (fun _ => 0)).conjugate
      ((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).SymbolFactorizationIn b ω hF (fun _ => side v)
        (pairOrbitSymbol D D V.orbit W.orbit b ω hF) p l U) →
    (∀ j i, R.filtration.layerHorizontalImage (((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).gradedRefiltrationLayer U) (intrinsicTypeIIFourSlotMap (L := L))
      (fun k x hx => (intrinsicTypeIIFourSlotMap_mem_layer D R) k x (((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).gradedRefiltrationLayer_le U k hx))
        (Finsupp.weight w (α j)) ≤ LinearMap.ker (row j i)) →
    (∀ j i (z : SymbolBasisIndex w ω), RationalHeightLE
      (row j i (R.filtration.projectedHorizontalSymbolCoefficient (RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D))) (intrinsicTypeIIFourSlotMap (L := L)) (intrinsicTypeIIFourSlotMap_mem_layer D R) w (α j)
        (((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).polynomialSymbolBasis b ω hF w z))) B) →
    let N := Fintype.card ι * (s + 1) * 2 ^ s
    let A := B ^ N
    let H := (l : ℝ) * (N : ℝ) * (A : ℝ) * Real.exp p
    let θ (j : Fin s) (i : J j) (k : Bool) :=
      let f := projectedHorizontalRow R.filtration (RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D))) (intrinsicTypeIIFourSlotMap (L := L)) (intrinsicTypeIIFourSlotMap_mem_layer D R) w (α j) (row j i)
      f (pairOrbitSymbol D D (if k then T.orbit else 1)
        (if k then 1 else T.orbit) b ω hF).coord
    ∃ m : ∀ j, J j → ℕ, (∀ j i, 0 < m j i ∧ m j i ≤ A * l) ∧
      ∀ v ∈ S, ∀ j i, ∃ a : ℤ,
        |((m j i : ℝ) * θ j i true) * (v.1 : ℝ) ^ (j.val + 1) +
          ((m j i : ℝ) * θ j i false) * (v.2 : ℝ) ^ (j.val + 1) - a| ≤ H / Y ^ (j.val + 1) := by
  intro w α hfactor hann hcolumns N A H θ
  have hclear (j : Fin s) (i : J j) := exists_typeII_integer_symbol_columns D b ω hF
    (fun z => row j i (R.filtration.projectedHorizontalSymbolCoefficient (RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D))) (intrinsicTypeIIFourSlotMap (L := L)) (intrinsicTypeIIFourSlotMap_mem_layer D R) w (α j)
      (((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).polynomialSymbolBasis b ω hF w z))) hB (hcolumns j i)
  choose q hq hqA hcol using hclear
  refine ⟨fun j i => q j i * l, fun j i => ⟨Nat.mul_pos (hq j i) hl,
    Nat.mul_le_mul_right _ (hqA j i)⟩, ?_⟩
  intro v hv j i
  obtain ⟨a, ha⟩ := intrinsic_typeII_projected_row_near_integer D R hs T v.1 v.2 (j.val + 1)
    b ω hF (hY.trans_le (hside v hv)) p l U (row j i) (hann j i) (q j i)
    (Nat.cast_nonneg A) (hcol j i) (hfactor v hv)
  refine ⟨a, ?_⟩
  have hYside : H / (side v) ^ (j.val + 1) ≤ H / Y ^ (j.val + 1) :=
    div_le_div_of_nonneg_left (by dsimp only [H]; positivity) (pow_pos hY _)
      (pow_le_pow_left₀ hY.le (hside v hv) _)
  simpa [θ, w, α, N, A, H] using ha.trans hYside

end PrimeUniformity

end

section
namespace PrimeUniformity

open Module OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration RationalFilteredNilmanifold
open VectorPolynomial
open scoped TensorProduct

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s n r : ℕ}
  (D : RationalFilteredNilmanifold L s n) (R : D.DegreeRankStructure r)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem exists_typeII_common_intrinsic_rows
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (hs : 1 ≤ s) (T : D.Niltest (fun _ : Unit => 1))
    (b : Basis ι ℚ (PairAlgebra L L)) (ω : ι → ℕ)
    (hF : ∀ d, ((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).layer d = Submodule.span ℚ (b '' {i | d ≤ ω i}))
    (W : LieSubalgebra ℚ ((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).AssociatedGraded)
    (u : κ → ((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).AssociatedGraded) (hu : Submodule.span ℚ (Set.range u) = W.toSubmodule)
    {z : ℝ} (hz : 0 ≤ z) (hR : R.ComplexityLE z)
    (hPair : (RationalFilteredNilmanifold.pi (pairModels D D)).GeometryComplexityLE z)
    (hι : (Fintype.card ι : ℝ) ≤ z) (hκ : (Fintype.card κ : ℝ) ≤ z)
    (hb : ∀ i j, rationalLogHeight ((RationalFilteredNilmanifold.pi (pairModels D D)).basis.repr (b i) j) ≤ z)
    (huH : ∀ i j, rationalLogHeight ((((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).associatedGradedBasis b ω hF).repr (u i) j) ≤ z)
    (P : ℝ) (l : ℕ) (hl : 0 < l) (S : Finset (ℕ × ℕ))
    {Y : ℝ} (hY : 0 < Y)
    (hFac : ∀ v ∈ S,
      let V := T.scalarAffinePullback (v.1 : ℚ) (fun _ => 0)
      let V' := (T.scalarAffinePullback (v.2 : ℚ) (fun _ => 0)).conjugate
      ((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).SymbolFactorizationIn b ω hF (fun _ => Y)
        (pairOrbitSymbol D D V.orbit V'.orbit b ω hF) P l W) :
    let N := Fintype.card ι * (s + 1) * 2 ^ s
    let A := ((RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D)))).gradedRefiltrationLayer W
    let Bh := ⌈Real.exp (typeIIPairedAxisRowLogBudget z)⌉₊
    ∃ (B : ℕ) (J : Fin s → ℕ),
      1 ≤ B ∧ (B : ℝ) ≤ Real.exp ((typeIIPairedGeneratorBudget z + 3) ^ 7 + 1) ∧
      (∀ d, J d ≤ Fintype.card ι) ∧
      ∃ (ξ : ∀ d, L →ₗ[ℚ] (Fin (J d) → ℚ)) (θ : ∀ d, Fin (J d) → Bool → ℝ)
        (m : ∀ d, Fin (J d) → ℕ),
        (∀ d, LinearMap.ker (ξ d) = intrinsicTypeIIAxisSaturatedLayer R.filtration A (d.val + 1)) ∧
        (∀ d k i, RationalHeightLE (ξ d (D.basis k) i) Bh) ∧
        (∀ d i, θ d i true = realifyCoordinateMap (ξ d)
          (coefficients T.orbit.log (Finsupp.single () (d.val + 1))) i) ∧
        (∀ d i, 0 < m d i ∧ m d i ≤ B ^ N * l) ∧
        ∀ v ∈ S, ∀ d i, ∃ a : ℤ,
          |((m d i : ℝ) * θ d i true) * (v.1 : ℝ) ^ (d.val + 1) +
            ((m d i : ℝ) * θ d i false) * (v.2 : ℝ) ^ (d.val + 1) - a| ≤
              ((l : ℝ) * (N : ℝ) * (B ^ N : ℕ) * Real.exp P) / Y ^ (d.val + 1) := by
  intro N A Bh
  obtain ⟨B, hB, hBexp, hRows⟩ := exists_typeII_bounded_paired_rows_from_common_fast
    D R (RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D))) b ω hF W (intrinsicTypeIIFourSlotMap_mem_layer D R) u hu hz hR hPair hι hκ hb huH
  choose J hJ row ξ hann hcol _hPairKer hker _hPairHeight hξ hread using hRows
  obtain ⟨m, hm, hnear⟩ := exists_typeII_projected_rows_of_common_symbol_factors
    D R hs T b ω hF row W P l hl S (fun _ => Y) hY (fun _ _ => le_rfl) hB hFac hann hcol
  let w : Unit → ℕ := fun _ => 1
  let α (d : Fin s) := Finsupp.single () (d.val + 1)
  let θ (d : Fin s) (i : Fin (J d)) (k : Bool) :=
    projectedHorizontalRow R.filtration (RationalFilteredNilmanifold.filtration (RationalFilteredNilmanifold.pi (pairModels D D))) (intrinsicTypeIIFourSlotMap (L := L)) (intrinsicTypeIIFourSlotMap_mem_layer D R) w (α d) (row d i)
      (pairOrbitSymbol D D (if k then T.orbit else 1)
        (if k then 1 else T.orbit) b ω hF).coord
  refine ⟨B, J, hB, hBexp, hJ, fun d => (ξ d).comp intrinsicTypeIIAxisLieHom.toLinearMap, θ, m,
    hker, ?_, ?_, hm, hnear⟩
  · intro d k i
    exact rationalHeightLE_ceil_exp (hξ d k i)
  · intro d i
    exact intrinsic_typeII_axis_row_eq_orbit_coordinate D R T.orbit b ω hF (α d) (ξ d) i (row d i)
      (fun x => hread d x i) true

end PrimeUniformity

end
