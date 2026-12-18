import Mathlib
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part042
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part046
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part048
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part049
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part050

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace PrimeUniformity

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration
open Module VectorPolynomial
open scoped Classical BigOperators Polynomial TensorProduct

private noncomputable def typeIRowSeparationThreshold (R k : ℕ) (ρ : ℝ) : ℝ :=
  let B := WeylInverse.leadingInverseBudget k R * 2 ^ k + 1
  8 * (2 * (B : ℝ) + 3) * ((k : ℝ) + 1) / ρ

noncomputable def typeIRowDenominatorBound (R k : ℕ) (ρ : ℝ) : ℕ :=
  max ((R * WeylInverse.leadingInverseBudget k R) ^ 2) (⌈typeIRowSeparationThreshold R k ρ⌉₊ ^ k)

noncomputable def typeIRowErrorBound (R k : ℕ) (ρ H : ℝ) : ℝ :=
  let D := WeylInverse.leadingInverseBudget k R
  let K := typeIRowSeparationThreshold R k ρ
  let C := ((R * D : ℕ) : ℝ) ^ 2 * interpolationCoefficientConstant k * ((k : ℝ) + 1) * K ^ k
  max C (K ^ k) * H

theorem recover_typeI_coefficient_rows {s : ℕ} {J : Fin s → Type*} [∀ j, Fintype (J j)]
    (θ : ∀ j, J j → ℝ) (m : ∀ j, J j → ℕ) (hm : ∀ j i, 0 < m j i)
    (L R : ℕ) {ρ H X : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hH : 0 ≤ H) (hLX : (L : ℝ) ≤ X)
    (hRρ : 16 ≤ ρ * R) (hfreq : 16 * (R : ℝ) * H ≤ X / L)
    (hden : ∀ j : Fin s,
      ((R * WeylInverse.leadingInverseBudget (j.val + 1) R : ℕ) : ℝ) * H ≤ X / L)
    (S : Finset ℕ) (hS : S ⊆ dyadicDilationInterval L)
    (hdense : ρ * ((dyadicDilationInterval L).card : ℝ) ≤ (S.card : ℝ))
    (hnear : ∀ d ∈ S, ∀ j i, ∃ a : ℤ,
      |((m j i : ℝ) * θ j i) * (d : ℝ) ^ (j.val + 1) - a| ≤ H / (X / L) ^ (j.val + 1)) :
    let B (u : Σ j : Fin s, J j) := typeIRowDenominatorBound R (u.1.val + 1) ρ * m u.1 u.2
    ∃ q : ℕ, 0 < q ∧ q ≤ (∏ u, B u) ∧ ∃ a : ∀ j, J j → ℤ,
      ∀ j i, |(q : ℝ) * θ j i - (a j i : ℝ)| ≤
        ((↑(∏ u, B u) : ℝ) * typeIRowErrorBound R (j.val + 1) ρ H) /
          X ^ (j.val + 1) := by
  classical
  intro B
  have hindividual (u : Σ j : Fin s, J j) : ∃ q : ℕ, ∃ a : ℤ,
      0 < q ∧ q ≤ B u ∧ |(q : ℝ) * θ u.1 u.2 - a| ≤
        typeIRowErrorBound R (u.1.val + 1) ρ H / X ^ (u.1.val + 1) := by
    obtain ⟨j, i⟩ := u
    let k := j.val + 1
    let p : ℝ[X] := Polynomial.monomial k ((m j i : ℝ) * θ j i)
    have hcoeff : p.coeff k = (m j i : ℝ) * θ j i := Polynomial.coeff_monomial_same _ _
    have hgood : ρ * ((dyadicDilationInterval L).card : ℝ) ≤
        (((dyadicDilationInterval L).filter (fun d : ℕ => ∃ a : ℤ,
          |p.coeff k * (d : ℝ) ^ k - a| ≤ H / (X / L) ^ k)).card : ℝ) := by
      apply hdense.trans
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro d hd
      exact Finset.mem_filter.mpr ⟨hS hd, by simpa only [hcoeff] using hnear d hd j i⟩
    obtain ⟨q, hq, hqB, a, ha⟩ := recover_single_dilation_dyadic L R hL p
      (Nat.succ_pos j.val) hρ hH hLX hRρ hfreq (hden j) hgood
    refine ⟨q * m j i, a, Nat.mul_pos hq (hm j i), ?_, ?_⟩
    · exact Nat.mul_le_mul_right (m j i) hqB
    · rw [Nat.cast_mul, mul_assoc]
      rw [hcoeff] at ha
      exact ha
  obtain ⟨q, hq, hqB, happrox⟩ := common_denominator_of_bounded_coefficient_estimates
    (fun u : Σ j : Fin s, J j => θ u.1 u.2)
    (fun u => typeIRowErrorBound R (u.1.val + 1) ρ H / X ^ (u.1.val + 1)) B hindividual
  choose a ha using happrox
  exact ⟨q, hq, hqB, fun j i => a ⟨j, i⟩, fun j i => by
    rw [mul_div_assoc]
    exact ha ⟨j, i⟩⟩

theorem recover_typeI_intrinsic_log_rows
    {V : Type*} [LieRing V] [LieAlgebra ℚ V] {s r : ℕ} {ι : Type*}
    {J : Fin s → Type*} [∀ j, Fintype (J j)]
    (G : DegreeRankLieFiltration V s r) (b : Basis ι ℚ V) (ω : ι → ℕ)
    (hF : ∀ k, G.associatedDegree.layer k = Submodule.span ℚ (b '' {i | k ≤ ω i}))
    (g : G.associatedDegree.realification.PolynomialOrbit (fun _ : Unit => 1))
    (η : ∀ j, V →ₗ[ℚ] (J j → ℚ))
    (row : ∀ (j : Fin s), J j → (Fin 4 → G.HigherHorizontal
      (Finsupp.weight (fun _ : Unit => 1) (typeIMonomial (j.val + 1)))) →ₗ[ℚ] ℚ)
    (m : ∀ j, J j → ℕ) (hm : ∀ j i, 0 < m j i)
    (L R : ℕ) {ρ H X : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hH : 0 ≤ H) (hLX : (L : ℝ) ≤ X)
    (hRρ : 16 ≤ ρ * R) (hfreq : 16 * (R : ℝ) * H ≤ X / L)
    (hden : ∀ j : Fin s,
      ((R * WeylInverse.leadingInverseBudget (j.val + 1) R : ℕ) : ℝ) * H ≤ X / L)
    (S : Finset ℕ) (hS : S ⊆ dyadicDilationInterval L)
    (hdense : ρ * ((dyadicDilationInterval L).card : ℝ) ≤ (S.card : ℝ)) :
    let w : Unit → ℕ := fun _ => 1
    let F := G.associatedDegree
    let θ (j : Fin s) (i : J j) := realifyCoordinateMap (η j)
      (coefficients g.log (Finsupp.single () (j.val + 1))) i
    let readRow (j : Fin s) (i : J j) := projectedHorizontalRow G F typeISingleSlot
      (typeISingleSlot_mem_rankOne G) w (typeIMonomial (j.val + 1)) (row j i)
      (F.realSymbolOfPolynomial b ω hF w g.log)
    (∀ j i, readRow j i = θ j i) →
    (∀ d ∈ S, ∀ j i, ∃ a : ℤ,
      |((m j i : ℝ) * readRow j i) * (d : ℝ) ^ (j.val + 1) - a| ≤ H / (X / L) ^ (j.val + 1)) →
    let B (u : Σ j : Fin s, J j) := typeIRowDenominatorBound R (u.1.val + 1) ρ * m u.1 u.2
    ∃ q : ℕ, 0 < q ∧ q ≤ (∏ u, B u) ∧ ∃ a : ∀ j, J j → ℤ,
      ∀ j i, |(q : ℝ) * θ j i - (a j i : ℝ)| ≤
        ((↑(∏ u, B u) : ℝ) * typeIRowErrorBound R (j.val + 1) ρ H) /
          X ^ (j.val + 1) := by
  intro w F θ readRow heq hnear
  apply recover_typeI_coefficient_rows θ m hm L R hL hρ hH hLX hRρ hfreq hden S hS hdense
  intro d hd j i
  simpa only [heq j i] using hnear d hd j i

theorem exists_typeI_projected_rows_of_common_symbol_factors
    {V : Type*} [LieRing V] [LieAlgebra ℚ V] {s r : ℕ} {ι : Type*} [Fintype ι]
    {J : Fin s → Type*} (G : DegreeRankLieFiltration V s r) (hs : 1 ≤ s)
    (b : Basis ι ℚ V) (ω : ι → ℕ)
    (hF : ∀ k, G.associatedDegree.layer k = Submodule.span ℚ (b '' {i | k ≤ ω i}))
    (g : G.associatedDegree.realification.PolynomialOrbit (fun _ : Unit => 1))
    (row : ∀ (j : Fin s), J j → (Fin 4 → G.HigherHorizontal
      (Finsupp.weight (fun _ : Unit => 1) (typeIMonomial (j.val + 1)))) →ₗ[ℚ] ℚ)
    (W : LieSubalgebra ℚ G.associatedDegree.AssociatedGraded)
    (p : ℝ) (l : ℕ) (hl : 0 < l) (S : Finset ℕ)
    {T Y : ℝ} (hY : 0 < Y) (hYT : Y ≤ T) {B : ℕ} (hB : 1 ≤ B) :
    let F := G.associatedDegree
    let w : Unit → ℕ := fun _ => 1
    let Xg : F.RealPolynomialSymbolGroup w := ⟨F.realSymbolOfPolynomial b ω hF w g.log⟩
    (∀ d ∈ S, F.SymbolFactorizationIn b ω hF (fun _ : Unit => T)
      (F.realPolynomialSymbolDilationHom w (d : ℚ) Xg) p l W) →
    (∀ j i,
      G.layerHorizontalImage (F.gradedRefiltrationLayer W) typeISingleSlot
        (fun d x hx => typeISingleSlot_mem_rankOne G d x (F.gradedRefiltrationLayer_le W d hx))
        (Finsupp.weight w (typeIMonomial (j.val + 1))) ≤
          LinearMap.ker (row j i)) →
    (∀ j i (z : SymbolBasisIndex w ω), RationalHeightLE
      (row j i (G.projectedHorizontalSymbolCoefficient F typeISingleSlot
        (typeISingleSlot_mem_rankOne G) w (typeIMonomial (j.val + 1))
        (F.polynomialSymbolBasis b ω hF w z))) B) →
    let N := Fintype.card ι * (s + 1) * 2 ^ s
    let A := B ^ N
    let H := (l : ℝ) * (N : ℝ) * (A : ℝ) * Real.exp p
    ∃ m : ∀ j, J j → ℕ, (∀ j i, 0 < m j i ∧ m j i ≤ A * l) ∧
      ∀ d ∈ S, ∀ j i, ∃ a : ℤ,
        |((m j i : ℝ) * projectedHorizontalRow G F typeISingleSlot (typeISingleSlot_mem_rankOne G)
          w (typeIMonomial (j.val + 1)) (row j i) Xg.coord) * (d : ℝ) ^ (j.val + 1) - a| ≤
            H / Y ^ (j.val + 1) := by
  intro F w Xg hfactor hann hheight N A H
  have hclear (j : Fin s) (i : J j) := exists_typeI_projected_row_integer_columns
    G b ω hF (j.val + 1) (row j i) hB (hheight j i)
  choose c hc hcA hcol using hclear
  refine ⟨fun j i => c j i * l, fun j i => ⟨Nat.mul_pos (hc j i) hl, Nat.mul_le_mul_right _ (hcA j i)⟩, ?_⟩
  intro d hd j i
  obtain ⟨a, ha⟩ := typeI_projected_row_near_integer G hs b ω hF (hY.trans_le hYT) Xg
    d p l W (hfactor d hd) (j.val + 1) (row j i) (hann j i) (c j i) (Nat.cast_nonneg A) (hcol j i)
  refine ⟨a, ha.trans ?_⟩
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos hY _)
    (pow_le_pow_left₀ hY.le hYT _)

end PrimeUniformity

end

section
namespace PrimeUniformity

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration
open Module VectorPolynomial
open scoped TensorProduct

def NativeTypeICommonNear {V : Type*} [LieRing V] [LieAlgebra ℚ V] {s r n : ℕ}
    (D : RationalFilteredNilmanifold V s n) (R : D.DegreeRankStructure r)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (g : D.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (p P X : ℝ) (L l : ℕ) (S : Finset ℕ) : Prop :=
    let Z := p + ((P + 1) + ((P + 1) + 2) ^ 7 + 2) ^ 9
    let B := ⌈Real.exp ((2 * P + Z + 1 + 2) ^ 7)⌉₊
    let N := n * (s + 1) * 2 ^ s
    let A := B ^ N
    let H := (l : ℝ) * N * A * Real.exp P
    (∀ j : Fin s, ∃ e : Basis (Fin (finrank ℚ (D.filtration.gradedRefiltrationLayer W (j.val + 1)))) ℚ
      (D.filtration.gradedRefiltrationLayer W (j.val + 1)),
        ∀ i k, rationalLogHeight (D.basis.repr (e i : V) k) ≤ Z) ∧
    1 ≤ B ∧
    ∃ m : Fin s → ℕ, (∀ j, m j ≤ n) ∧
    ∃ η : ∀ j, V →ₗ[ℚ] (Fin (m j) → ℚ),
      (∀ j, LinearMap.ker (η j) = D.filtration.gradedRefiltrationLayer W (j.val + 1) ⊔
        R.filtration.layer (j.val + 1) 2) ∧
      (∀ j a i, RationalHeightLE (η j (D.basis a) i) B) ∧
    ∃ c : ∀ j, Fin (m j) → ℕ, (∀ j i, 0 < c j i ∧ c j i ≤ A * l) ∧
      ∀ d ∈ S, ∀ j i, ∃ a : ℤ,
        |((c j i : ℝ) * realifyCoordinateMap (η j)
          (coefficients g.log (typeIMonomial (j.val + 1))) i) * (d : ℝ) ^ (j.val + 1) - a| ≤
            H / (X / L) ^ (j.val + 1)

set_option maxRecDepth 2000 in

theorem exists_intrinsic_typeI_near_of_common_factors
    {V : Type*} [LieRing V] [LieAlgebra ℚ V] {s r n : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] [T2Space (ℝ ⊗[ℚ] V)]
    (D : RationalFilteredNilmanifold V s n) (R : D.DegreeRankStructure r) (hs : 1 ≤ s)
    (ω : Fin n → ℕ) (hF : ∀ d, D.filtration.layer d = Submodule.span ℚ (D.basis '' {i | d ≤ ω i}))
    (T : D.Niltest (fun _ : Unit => 1))
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) (u : Fin n → D.filtration.AssociatedGraded)
    (hu : Submodule.span ℚ (Set.range u) = W.toSubmodule)
    {p P : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P) (hn : (n : ℝ) ≤ P) (hRank : R.ComplexityLE p)
    (hHeight : ∀ i k, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis ω hF).repr (u i) k) ≤ P)
    (L l : ℕ) {X H₀ : ℝ} (hl : 0 < l) (hY : 0 < X / L) (hSide : X / L ≤ H₀) (S : Finset ℕ)
    (hfactors : ∀ d ∈ S, D.filtration.SymbolFactorizationIn D.basis ω hF (fun _ : Unit => H₀)
      ((T.scalarAffinePullback (d : ℚ) (fun _ => 0)).symbol D.basis ω hF) P l W) :
    NativeTypeICommonNear D R W T.orbit p P X L l S := by
  unfold NativeTypeICommonNear
  intro Z B N A H
  obtain ⟨hFast, hB, m, hm, row, η, hann, hcol, hker, hη, hread⟩ :=
    exists_intrinsic_typeI_common_rows D R ω hF W u hu hp hP hn hRank hHeight
  let w : Unit → ℕ := fun _ => 1
  let G := R.filtration
  let F := G.associatedDegree
  let hF' : ∀ d, F.layer d = Submodule.span ℚ (D.basis '' {i | d ≤ ω i}) := fun d =>
    (congrArg (fun M : NilpotentLieFiltration V s => M.layer d) R.associated).trans (hF d)
  let W' : LieSubalgebra ℚ F.AssociatedGraded :=
    cast (congrArg (fun M : NilpotentLieFiltration V s => LieSubalgebra ℚ M.AssociatedGraded) R.associated.symm) W
  let gRank : F.realification.PolynomialOrbit w := R.orbitEquiv w T.orbit
  let Xg : F.RealPolynomialSymbolGroup w := ⟨F.realSymbolOfPolynomial D.basis ω hF' w gRank.log⟩
  have hFac (d : ℕ) (hd : d ∈ S) : F.SymbolFactorizationIn D.basis ω hF' (fun _ : Unit => H₀)
      (F.realPolynomialSymbolDilationHom w (d : ℚ) Xg) P l W' :=
    intrinsic_typeI_pullback_factorization_for_rank_orbit D R ω hF T W d l H₀ P (hfactors d hd)
  obtain ⟨c, hc, hNear⟩ := exists_typeI_projected_rows_of_common_symbol_factors
    (J := fun j => Fin (m j)) G hs D.basis ω hF' gRank row W' P l hl S hY hSide hB hFac hann hcol
  refine ⟨hFast, hB, m, hm, η, hker, hη, c, ?_, ?_⟩
  · intro j i
    simpa only [A, N, Fintype.card_fin] using hc j i
  · intro d hd j i
    obtain ⟨a, ha⟩ := hNear d hd j i
    let σ := projectedHorizontalRow G F typeISingleSlot (typeISingleSlot_mem_rankOne G) w
      (typeIMonomial (j.val + 1)) (row j i) Xg.coord
    let θ := realifyCoordinateMap (η j) (coefficients T.orbit.log (typeIMonomial (j.val + 1))) i
    let f (y : ℝ) := |((c j i : ℝ) * y) * (d : ℝ) ^ (j.val + 1) - (a : ℝ)|
    have heq := hread T.orbit j i
    change σ = θ at heq
    let Nsym := Fintype.card (Fin n) * (s + 1) * 2 ^ s
    let Hsym := (l : ℝ) * (Nsym : ℝ) * ((B ^ Nsym : ℕ) : ℝ) * Real.exp P
    change f σ ≤ Hsym / (X / L) ^ (j.val + 1) at ha
    have hH : Hsym = H := by simp only [Hsym, Nsym, H, A, N, Fintype.card_fin]
    have hbound := congrArg (fun y : ℝ => y / (X / L) ^ (j.val + 1)) hH
    refine ⟨a, ?_⟩
    change f θ ≤ H / (X / L) ^ (j.val + 1)
    exact (congrArg f heq).symm.le.trans (ha.trans hbound.le)

end PrimeUniformity

end

section
namespace PrimeUniformity

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration
open Module VectorPolynomial
open scoped BigOperators TensorProduct

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2000 in

theorem exists_typeI_rank_two_orbits_of_projected_rows
    {V : Type*} [LieRing V] [LieAlgebra ℚ V] {s r n : ℕ}
    (D : RationalFilteredNilmanifold V s n) (R : D.DegreeRankStructure r) (hs : 1 ≤ s)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) (ω : Fin n → ℕ)
    (hF : ∀ d, D.filtration.layer d = Submodule.span ℚ (D.basis '' {i | d ≤ ω i}))
    (g : D.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (hg : D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 g = 1)
    {J : Fin s → Type*} [∀ j, Fintype (J j)]
    (η : ∀ j, V →ₗ[ℚ] (J j → ℚ))
    (hker : ∀ j, LinearMap.ker (η j) = D.filtration.gradedRefiltrationLayer W (j.val + 1) ⊔
      R.filtration.layer (j.val + 1) 2)
    (row : ∀ (j : Fin s), J j → (Fin 4 → R.filtration.HigherHorizontal
      (Finsupp.weight (fun _ : Unit => 1) (typeIMonomial (j.val + 1)))) →ₗ[ℚ] ℚ)
    (m : ∀ j, J j → ℕ) (hm : ∀ j i, 0 < m j i)
    (L cutoff : ℕ) {ρ H X p : ℝ} (hL : 0 < L) (hρ : 0 < ρ) (hH : 0 ≤ H) (hLX : (L : ℝ) ≤ X)
    (hRρ : 16 ≤ ρ * cutoff) (hfreq : 16 * (cutoff : ℝ) * H ≤ X / L)
    (hden : ∀ j : Fin s,
      ((cutoff * WeylInverse.leadingInverseBudget (j.val + 1) cutoff : ℕ) : ℝ) * H ≤ X / L)
    (S : Finset ℕ) (hS : S ⊆ dyadicDilationInterval L)
    (hdense : ρ * ((dyadicDilationInterval L).card : ℝ) ≤ (S.card : ℝ))
    {B : ℕ} (hB : 1 ≤ B) (hheight : ∀ j i k, RationalHeightLE (η j (D.basis i) k) B)
    (hp : 0 ≤ p) (hn : (n : ℝ) ≤ p) (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ p)
    (hBp : (B : ℝ) ≤ Real.exp p) (hX : Real.exp (separationBudget p) ≤ X) :
    let w : Unit → ℕ := fun _ => 1
    let G := R.filtration
    let F := G.associatedDegree
    let hF' : ∀ d, F.layer d = Submodule.span ℚ (D.basis '' {i | d ≤ ω i}) := fun d =>
      (congrArg (fun M : NilpotentLieFiltration V s => M.layer d) R.associated).trans (hF d)
    let gRank : F.realification.PolynomialOrbit w := R.orbitEquiv w g
    let readRow (j : Fin s) (i : J j) := projectedHorizontalRow G F typeISingleSlot
      (typeISingleSlot_mem_rankOne G) w (typeIMonomial (j.val + 1)) (row j i)
      (F.realSymbolOfPolynomial D.basis ω hF' w gRank.log)
    let Q (u : Σ j : Fin s, J j) := typeIRowDenominatorBound cutoff (u.1.val + 1) ρ * m u.1 u.2
    ((↑(∏ u, Q u) : ℝ) ≤ Real.exp p) →
    (∀ j : Fin s, (↑(∏ u, Q u) : ℝ) * typeIRowErrorBound cutoff (j.val + 1) ρ H ≤ Real.exp p) →
    (∀ j i, readRow j i = realifyCoordinateMap (η j)
      (coefficients gRank.log (Finsupp.single () (j.val + 1))) i) →
    (∀ d ∈ S, ∀ j i, ∃ a : ℤ,
      |((m j i : ℝ) * readRow j i) * (d : ℝ) ^ (j.val + 1) - a| ≤ H / (X / L) ^ (j.val + 1)) →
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
  classical
  intro w G F hF' gRank readRow Q hQ herror heq hnear
  have hglog : gRank.log = g.log := R.orbitEquiv_log w g
  let θ (j : Fin s) (i : J j) := realifyCoordinateMap (η j)
    (coefficients g.log (Finsupp.single () (j.val + 1))) i
  have hrowEq (j : Fin s) (i : J j) : readRow j i = θ j i := by
    simpa only [θ, hglog] using heq j i
  have hnearθ (d : ℕ) (hd : d ∈ S) (j : Fin s) (i : J j) : ∃ a : ℤ,
      |((m j i : ℝ) * θ j i) * (d : ℝ) ^ (j.val + 1) - a| ≤ H / (X / L) ^ (j.val + 1) := by
    obtain ⟨a, ha⟩ := hnear d hd j i
    rw [hrowEq j i] at ha
    exact ⟨a, ha⟩
  obtain ⟨l, hl, hlQ, a, ha⟩ := recover_typeI_coefficient_rows θ m hm
    L cutoff hL hρ hH hLX hRρ hfreq hden S hS hdense hnearθ
  have hXpos : 0 < X := (Real.exp_pos _).trans_le hX
  have hlp : (l : ℝ) ≤ Real.exp p := (Nat.cast_le.mpr hlQ).trans hQ
  have hnearG (j : Fin s) (i : J j) :
      |(l : ℝ) * realifyCoordinateMap (η j)
        (coefficients g.log (Finsupp.single () (j.val + 1))) i - (a j i : ℝ)| ≤
          Real.exp p / X ^ (j.val + 1) := by
    exact (ha j i).trans (div_le_div_of_nonneg_right (herror j) (pow_nonneg hXpos.le _))
  obtain ⟨q, hq, e, b, he, hb, heBound, hbGrid, hres⟩ :=
    exists_typeI_rank_two_coefficient_lifts D R W ω hF η hker hB hl hheight
      hp hn hJ hBp hlp hX g a hnearG
  obtain ⟨hMpos, _, ε, K, U, γ, _, _, hε0, hK0, hU0, hγ0, hε, hγ, hprod, hKU⟩ :=
    exists_typeI_rank_two_reassembly D R hs g hg W e b he hb hXpos (Real.exp_pos _).le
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
