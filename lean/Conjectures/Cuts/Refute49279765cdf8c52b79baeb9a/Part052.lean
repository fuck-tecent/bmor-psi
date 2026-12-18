import Mathlib
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part048
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part050
import Conjectures.Cuts.Refute49279765cdf8c52b79baeb9a.Part051
import Conjectures.Erdos.ProgressionsPort.G0034
import Conjectures.Erdos.ProgressionsPort.G0049
import Conjectures.Erdos.ProgressionsPort.G0082

-- Adapted from ChanTinPing/Erdos_1061_Lean 97133e1, following Eric Li.

section
namespace PrimeUniformity

open OAI.Erdos3 OAI.Erdos3.NilpotentLieFiltration
open Module VectorPolynomial
open scoped BigOperators TensorProduct

def NativeTypeIOrbitRecovery {V : Type*} [LieRing V] [LieAlgebra ℚ V] {s r n : ℕ}
    (D : RationalFilteredNilmanifold V s n) (R : D.DegreeRankStructure r)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded)
    (g : D.filtration.realification.PolynomialOrbit (fun _ : Unit => 1))
    (p P ρ X : ℝ) (L l : ℕ) : Prop :=
    let Z := p + ((P + 1) + ((P + 1) + 2) ^ 7 + 2) ^ 9
    let B := ⌈Real.exp ((((2 * P + Z) + 1) + 2) ^ 7)⌉₊
    let N := Fintype.card (Fin n) * (s + 1) * 2 ^ s
    let A := B ^ N
    let H := (l : ℝ) * (N : ℝ) * (A : ℝ) * Real.exp P
    let w : Unit → ℕ := fun _ => 1
    (∀ j : Fin s, ∃ e : Basis (Fin (finrank ℚ (D.filtration.gradedRefiltrationLayer W (j.val + 1)))) ℚ
      (D.filtration.gradedRefiltrationLayer W (j.val + 1)),
        ∀ i k, rationalLogHeight (D.basis.repr (e i : V) k) ≤ Z) ∧
    ∃ m : Fin s → ℕ, (∀ j, m j ≤ n) ∧
    ∃ c : ∀ j, Fin (m j) → ℕ, (∀ j i, 0 < c j i ∧ c j i ≤ A * l) ∧
      ∀ (cutoff : ℕ) (p' : ℝ), 16 ≤ ρ * cutoff → 16 * (cutoff : ℝ) * H ≤ X / L →
        (∀ j : Fin s, ((cutoff * WeylInverse.leadingInverseBudget (j.val + 1) cutoff : ℕ) : ℝ) * H ≤ X / L) →
        0 ≤ p' → (n : ℝ) ≤ p' → (B : ℝ) ≤ Real.exp p' → Real.exp (separationBudget p') ≤ X →
        let Q (u : Σ j : Fin s, Fin (m j)) := typeIRowDenominatorBound cutoff (u.1.val + 1) ρ * c u.1 u.2
        ((↑(∏ u, Q u) : ℝ) ≤ Real.exp p') →
        (∀ j : Fin s, (↑(∏ u, Q u) : ℝ) * typeIRowErrorBound cutoff (j.val + 1) ρ H ≤ Real.exp p') →
        ∃ M : ℕ, 0 < M ∧ (M : ℝ) ≤ Real.exp ((s : ℝ) * (p' + 2) ^ 36) ∧
          ∃ ε K U γ : D.filtration.realification.PolynomialOrbit w,
            D.filtration.realification.polynomialOrbitEval w 0 ε = 1 ∧
            D.filtration.realification.polynomialOrbitEval w 0 K = 1 ∧
            D.filtration.realification.polynomialOrbitEval w 0 U = 1 ∧
            D.filtration.realification.polynomialOrbitEval w 0 γ = 1 ∧
            CoefficientBound (D.basis.baseChange ℝ) (fun _ : Unit => X)
              (Real.exp ((p' + 2) ^ 18 + p')) ε.log ∧
            CoefficientGrid (D.basis.baseChange ℝ) M γ.log ∧ ε * K * U * γ = g ∧
            ∀ j : Fin s,
              coefficients K.log (Finsupp.single () (j.val + 1)) ∈
                (R.filtration.layer (j.val + 1) 2).baseChange ℝ ∧
              coefficients U.log (Finsupp.single () (j.val + 1)) ∈
                (D.filtration.gradedRefiltrationLayer W (j.val + 1)).baseChange ℝ

theorem exists_intrinsic_typeI_orbits_of_common_factors
    {V : Type*} [LieRing V] [LieAlgebra ℚ V] {s r n : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] V)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] V)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] V)] [T2Space (ℝ ⊗[ℚ] V)]
    (D : RationalFilteredNilmanifold V s n) (R : D.DegreeRankStructure r) (hs : 1 ≤ s)
    (ω : Fin n → ℕ) (hF : ∀ d, D.filtration.layer d = Submodule.span ℚ (D.basis '' {i | d ≤ ω i}))
    (T : D.Niltest (fun _ : Unit => 1))
    (hNorm : D.filtration.realification.polynomialOrbitEval (fun _ : Unit => 1) 0 T.orbit = 1)
    (W : LieSubalgebra ℚ D.filtration.AssociatedGraded) (u : Fin n → D.filtration.AssociatedGraded)
    (hu : Submodule.span ℚ (Set.range u) = W.toSubmodule)
    {p P : ℝ} (hp : 0 ≤ p) (hP : 0 ≤ P) (hn : (n : ℝ) ≤ P) (hRank : R.ComplexityLE p)
    (hHeight : ∀ i k, rationalLogHeight ((D.filtration.associatedGradedBasis D.basis ω hF).repr (u i) k) ≤ P)
    (L l : ℕ) {ρ X H₀ : ℝ} (hL : 0 < L) (hl : 0 < l) (hρ : 0 < ρ) (hLX : (L : ℝ) ≤ X)
    (hSide : X / L ≤ H₀) (S : Finset ℕ) (hS : S ⊆ dyadicDilationInterval L)
    (hdense : ρ * ((dyadicDilationInterval L).card : ℝ) ≤ (S.card : ℝ))
    (hfactors : ∀ d ∈ S, D.filtration.SymbolFactorizationIn D.basis ω hF (fun _ : Unit => H₀)
      ((T.scalarAffinePullback (d : ℚ) (fun _ => 0)).symbol D.basis ω hF) P l W) :
    NativeTypeIOrbitRecovery D R W T.orbit p P ρ X L l := by
  unfold NativeTypeIOrbitRecovery
  intro Z B N A H w
  obtain ⟨hFast, hB, m, hm, row, η, hann, hcol, hker, hη, hread⟩ :=
    exists_intrinsic_typeI_common_rows D R ω hF W u hu hp hP hn hRank hHeight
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
  have hX : 0 < X := (Nat.cast_pos.mpr hL).trans_le hLX
  have hY : 0 < X / L := div_pos hX (Nat.cast_pos.mpr hL)
  obtain ⟨c, hc, hNear⟩ := exists_typeI_projected_rows_of_common_symbol_factors
    (J := fun j => Fin (m j)) G hs D.basis ω hF' gRank row W' P l hl S hY hSide hB hFac hann hcol
  refine ⟨hFast, m, hm, c, hc, ?_⟩
  intro cutoff p' hRρ hfreq hden hp' hn' hBp' hX' Q hQ hError
  have hH : 0 ≤ H := by
    change 0 ≤ (l : ℝ) * (N : ℝ) * (A : ℝ) * Real.exp P
    positivity
  have hJ' (j : Fin s) : (Fintype.card (Fin (m j)) : ℝ) ≤ p' := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr (hm j)).trans hn'
  apply exists_typeI_rank_two_orbits_of_projected_rows D R hs W ω hF T.orbit hNorm η hker row c
    (fun j k => (hc j k).1) L cutoff hL hρ hH hLX hRρ hfreq hden S hS hdense
    hB hη hp' hn' hJ' hBp' hX' hQ hError
  · intro j i
    have hh := hread T.orbit j i
    have hglog : gRank.log = T.orbit.log := R.orbitEquiv_log w T.orbit
    exact hh.trans (congrArg (fun g => realifyCoordinateMap (η j)
      (coefficients g (typeIMonomial (j.val + 1))) i) hglog.symm)
  · exact hNear

end PrimeUniformity

end

section
namespace PrimeUniformity

open Module OAI.Erdos3

theorem exists_common_bounded_dilation_factors
    {A ι κ L : Type*} [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L]
    (e : Basis ι ℚ L) (S : Finset A) (hS : S.Nonempty)
    (factor : A → LieSubalgebra ℚ L → ℕ → Prop)
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hm : (Fintype.card κ : ℝ) ≤ p)
    (hdata : ∀ a ∈ S, ∃ (W : LieSubalgebra ℚ L) (l : ℕ) (u : κ → L),
      Submodule.span ℚ (Set.range u) = W.toSubmodule ∧
      (∀ i j, rationalLogHeight (e.repr (u i) j) ≤ p) ∧
      0 < l ∧ (l : ℝ) ≤ Real.exp p ∧ factor a W l) :
    ∃ (W : LieSubalgebra ℚ L) (l : ℕ) (u : κ → L) (T : Finset A),
      T ⊆ S ∧ T.Nonempty ∧
      Real.exp (-((p + 2) ^ 5 + p)) * (S.card : ℝ) ≤ T.card ∧
      Submodule.span ℚ (Set.range u) = W.toSubmodule ∧
      (∀ i j, rationalLogHeight (e.repr (u i) j) ≤ p) ∧
      0 < l ∧ (l : ℝ) ≤ Real.exp p ∧ ∀ a ∈ T, factor a W l := by
  classical
  let : Nonempty ↥S := hS.to_subtype
  choose W l u hu hh hl hlp hfactor using fun a : ↥S => hdata a.val a.property
  let outer := FiniteProbabilityWeights.uniform ↥S
  have hcard : 0 < (Fintype.card ↥S : ℝ) := by exact_mod_cast Fintype.card_pos
  have huniv : outer.mass (Finset.univ : Finset ↥S) = 1 := by
    dsimp only [outer]
    rw [FiniteProbabilityWeights.uniform_mass, Finset.card_univ, div_self hcard.ne']
  have hmass : 0 < outer.mass (Finset.univ : Finset ↥S) := by rw [huniv]; exact one_pos
  let f := Fintype.equivFin κ
  have hW (a : ↥S) (_ : a ∈ Finset.univ) :
      ∃ v : Fin (Fintype.card κ) → L, Submodule.span ℚ (Set.range v) = (W a).toSubmodule ∧
        ∀ i j, rationalLogHeight (e.repr (v i) j) ≤ p := by
    have hrange : Set.range (fun i => u a (f.symm i)) = Set.range (u a) := by
      calc
        _ = (u a) '' Set.range f.symm := (Set.range_comp (u a) f.symm)
        _ = _ := by rw [f.symm.surjective.range_eq, Set.image_univ]
    exact ⟨fun i => u a (f.symm i), by rw [hrange, hu a], fun i j => hh a (f.symm i) j⟩
  obtain ⟨a₀, _, R, _, ha₀, hsame, hlarge⟩ :=
    exists_weighted_common_fast_subalgebra_and_denominator e outer Finset.univ hmass W l
      (Fintype.card κ) hp hm hd hW (fun a _ => ⟨hl a, hlp a⟩)
  let inclusion : ↥S ↪ A := ⟨Subtype.val, Subtype.val_injective⟩
  let T := R.map inclusion
  have hsub : T ⊆ S := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ha
    exact x.property
  have hT : T.Nonempty := ⟨a₀.val, Finset.mem_map.mpr ⟨a₀, ha₀, rfl⟩⟩
  have hretained : Real.exp (-((p + 2) ^ 5 + p)) * (S.card : ℝ) ≤ T.card := by
    rw [huniv, mul_one] at hlarge
    change _ ≤ (FiniteProbabilityWeights.uniform ↥S).mass R at hlarge
    rw [FiniteProbabilityWeights.uniform_mass] at hlarge
    simpa only [Fintype.card_coe, T, Finset.card_map] using (le_div_iff₀ hcard).mp hlarge
  refine ⟨W a₀, l a₀, u a₀, T, hsub, hT, hretained, hu a₀, hh a₀, hl a₀, hlp a₀, ?_⟩
  intro a ha
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
  change factor x.val (W a₀) (l a₀)
  simpa only [(hsame x hx).1, (hsame x hx).2] using hfactor x

theorem exists_common_controlled_dilation_factors
    {A σ ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (b : Basis ι ℚ L) (ω : ι → ℕ)
    (hF : ∀ j, F.layer j = Submodule.span ℚ (b '' {i | j ≤ ω i}))
    (S : Finset A) (hS : S.Nonempty)
    (η : A → L →ₗ[ℚ] ℚ) (side : A → σ → ℝ)
    (X : A → F.RealPolynomialSymbolGroup (fun _ : σ => 1))
    {p : ℝ} (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hX : ∀ a ∈ S, F.ControlledSymbolFactorization b ω hF (η a) (side a) (X a) p) :
    ∃ (W : LieSubalgebra ℚ F.AssociatedGraded) (l : ℕ)
        (u : ι → F.AssociatedGraded) (T : Finset A),
      T ⊆ S ∧ T.Nonempty ∧
      Real.exp (-((p + 2) ^ 5 + p)) * (S.card : ℝ) ≤ T.card ∧
      Submodule.span ℚ (Set.range u) = W.toSubmodule ∧
      BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω W.toSubmodule ∧
      (∀ i j, rationalLogHeight ((F.associatedGradedBasis b ω hF).repr (u i) j) ≤ p) ∧
      0 < l ∧ (l : ℝ) ≤ Real.exp p ∧
      ∀ a ∈ T,
        (∀ x ∈ W, basisGradeProjection (F.associatedGradedBasis b ω hF) ω s x = x →
          F.gradedFrequency b ω hF (η a) x = 0) ∧
        F.SymbolFactorizationIn b ω hF (side a) (X a) p l W := by
  let e := F.associatedGradedBasis b ω hF
  let factor (a : A) (W : LieSubalgebra ℚ F.AssociatedGraded) (l : ℕ) :=
    BasisGradedSubmodule e ω W.toSubmodule ∧
      (∀ x ∈ W, basisGradeProjection e ω s x = x → F.gradedFrequency b ω hF (η a) x = 0) ∧
      F.SymbolFactorizationIn b ω hF (side a) (X a) p l W
  have hdata (a : A) (ha : a ∈ S) :
      ∃ (W : LieSubalgebra ℚ F.AssociatedGraded) (l : ℕ) (u : ι → F.AssociatedGraded),
        Submodule.span ℚ (Set.range u) = W.toSubmodule ∧
        (∀ i j, rationalLogHeight (e.repr (u i) j) ≤ p) ∧
        0 < l ∧ (l : ℝ) ≤ Real.exp p ∧ factor a W l := by
    obtain ⟨l, W, u, hl, hlp, hu, hgrade, hh, hη, hfac⟩ :=
      NilpotentLieFiltration.ControlledSymbolFactorization.exists_in F b ω hF (hX a ha)
    exact ⟨W, l, u, hu, hh, hl, hlp, hgrade, hη, hfac⟩
  obtain ⟨W, l, u, T, hsub, hT, hretained, hu, hh, hl, hlp, hfac⟩ :=
    exists_common_bounded_dilation_factors e S hS factor hp hd hd hdata
  obtain ⟨a₀, ha₀⟩ := hT
  exact ⟨W, l, u, T, hsub, ⟨a₀, ha₀⟩, hretained, hu, (hfac a₀ ha₀).1, hh, hl, hlp,
    fun a ha => (hfac a ha).2⟩

end PrimeUniformity

end

section
namespace PrimeUniformity

open Module OAI.Erdos3

theorem exists_common_bounded_adapted_basis
    {A ι κ L : Type*} [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (e : Basis κ ℚ L) (S : Finset A) (hS : S.Nonempty)
    (witness : (b : Basis ι ℚ L) → (ω : ι → ℕ) →
      (∀ k, F.layer k = Submodule.span ℚ (b '' {i | k ≤ ω i})) → A → Prop)
    {B : ℝ} (hB : 0 ≤ B) (hs : (s : ℝ) ≤ Real.exp B)
    (hdata : ∀ a ∈ S, ∃ (b : Basis ι ℚ L) (ω : ι → ℕ)
        (hF : ∀ k, F.layer k = Submodule.span ℚ (b '' {i | k ≤ ω i})),
      (∀ i j, rationalLogHeight (e.repr (b i) j) ≤ B) ∧ witness b ω hF a) :
    ∃ (b : Basis ι ℚ L) (ω : ι → ℕ)
        (hF : ∀ k, F.layer k = Submodule.span ℚ (b '' {i | k ≤ ω i})) (T : Finset A),
      T ⊆ S ∧ T.Nonempty ∧
      Real.exp (-(3 * (Fintype.card ι : ℝ) * (Fintype.card κ + 1) * (B + 2))) * S.card ≤
        (T.card : ℝ) ∧
      (∀ i j, rationalLogHeight (e.repr (b i) j) ≤ B) ∧ ∀ a ∈ T, witness b ω hF a := by
  classical
  have transport {b₁ b₂ : Basis ι ℚ L} {ω₁ ω₂ : ι → ℕ}
      {h₁ : ∀ k, F.layer k = Submodule.span ℚ (b₁ '' {i | k ≤ ω₁ i})}
      {h₂ : ∀ k, F.layer k = Submodule.span ℚ (b₂ '' {i | k ≤ ω₂ i})}
      {a : A} (hb : b₁ = b₂) (hω : ω₁ = ω₂) (ha : witness b₁ ω₁ h₁ a) :
      witness b₂ ω₂ h₂ a := by
    subst b₂
    subst ω₂
    exact ha
  choose b ω hF hh hW using fun a : ↥S => hdata a.val a.property
  let H := ⌈Real.exp B⌉₊
  let label (a : ↥S) (z : ι × Option κ) : ℚ :=
    match z.2 with
    | none => ω a z.1
    | some j => e.repr (b a z.1) j
  let labels : Set (ι × Option κ → ℚ) := {c | ∀ z, RationalHeightLE (c z) H}
  have hH : s ≤ H := by
    exact_mod_cast hs.trans (Nat.le_ceil (Real.exp B))
  have hHone : 1 ≤ H := one_le_ceil_exp B
  have hlabel (a : ↥S) (_ : a ∈ (Finset.univ : Finset ↥S)) : label a ∈ labels := by
    intro z
    obtain ⟨i, j⟩ := z
    cases j with
    | none =>
      change RationalHeightLE (ω a i : ℚ) H
      simpa only [RationalHeightLE, Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast] using
        And.intro ((F.adaptedBasis_weight_le_step (b a) (ω a) (hF a) i).trans hH) hHone
    | some j =>
      exact rationalHeightLE_ceil_exp (hh a i j)
  obtain ⟨hfinite, hcard⟩ := finite_card_bounded_height_arrays labels H (fun _ hc => hc)
  have hcount : (labels.ncard : ℝ) ≤
      Real.exp (3 * (Fintype.card ι : ℝ) * (Fintype.card κ + 1) * (B + 2)) := by
    have h := (Nat.cast_le.mpr hcard).trans
      (rational_log_height_count_exp_bound (Fintype.card (ι × Option κ)) hB)
    simpa only [Fintype.card_prod, Fintype.card_option, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      mul_assoc] using h
  let : Nonempty ↥S := hS.to_subtype
  obtain ⟨r, _, U, _, hU, hlabel_eq, hlarge⟩ :=
    exists_exponential_constant_fiber (Finset.univ : Finset ↥S) Finset.univ_nonempty
      label labels hfinite hlabel hcount
  obtain ⟨a₀, ha₀⟩ := hU
  let inclusion : ↥S ↪ A := ⟨Subtype.val, Subtype.val_injective⟩
  let T := U.map inclusion
  have hsub : T ⊆ S := by
    intro a ha
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ha
    exact x.property
  have hT : T.Nonempty := ⟨a₀.val, Finset.mem_map.mpr ⟨a₀, ha₀, rfl⟩⟩
  have hretained :
      Real.exp (-(3 * (Fintype.card ι : ℝ) * (Fintype.card κ + 1) * (B + 2))) * S.card ≤
        (T.card : ℝ) := by
    simpa only [Finset.card_univ, Fintype.card_coe, T, Finset.card_map] using hlarge
  refine ⟨b a₀, ω a₀, hF a₀, T, hsub, hT, hretained, hh a₀, ?_⟩
  intro a ha
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
  have hsame : label x = label a₀ := (hlabel_eq x hx).trans (hlabel_eq a₀ ha₀).symm
  have hb_eq : b x = b a₀ := by
    apply DFunLike.ext
    intro i
    apply e.ext_elem_iff.mpr
    intro j
    exact congrFun hsame (i, some j)
  have hω_eq : ω x = ω a₀ := by
    funext i
    exact_mod_cast (show (ω x i : ℚ) = (ω a₀ i : ℚ) from congrFun hsame (i, none))
  change witness (b a₀) (ω a₀) (hF a₀) x.val
  exact transport hb_eq hω_eq (hW x)

theorem exists_common_varying_basis_controlled_dilation_factors
    {A σ ι κ L : Type*} [Fintype ι] [Fintype κ] [LieRing L] [LieAlgebra ℚ L] {s : ℕ}
    (F : NilpotentLieFiltration L s) (e : Basis κ ℚ L) (S : Finset A) (hS : S.Nonempty)
    (η : A → L →ₗ[ℚ] ℚ) (side : A → σ → ℝ)
    (X : (b : Basis ι ℚ L) → (ω : ι → ℕ) →
      (∀ k, F.layer k = Submodule.span ℚ (b '' {i | k ≤ ω i})) →
      A → F.RealPolynomialSymbolGroup (fun _ : σ => 1))
    {B p : ℝ} (hB : 0 ≤ B) (hs : (s : ℝ) ≤ Real.exp B)
    (hp : 0 ≤ p) (hd : (Fintype.card ι : ℝ) ≤ p)
    (hdata : ∀ a ∈ S, ∃ (b : Basis ι ℚ L) (ω : ι → ℕ)
        (hF : ∀ k, F.layer k = Submodule.span ℚ (b '' {i | k ≤ ω i})),
      (∀ i j, rationalLogHeight (e.repr (b i) j) ≤ B) ∧
      F.ControlledSymbolFactorization b ω hF (η a) (side a) (X b ω hF a) p) :
    ∃ (b : Basis ι ℚ L) (ω : ι → ℕ)
        (hF : ∀ k, F.layer k = Submodule.span ℚ (b '' {i | k ≤ ω i}))
        (W : LieSubalgebra ℚ F.AssociatedGraded) (l : ℕ)
        (u : ι → F.AssociatedGraded) (T : Finset A),
      T ⊆ S ∧ T.Nonempty ∧
      Real.exp (-(3 * (Fintype.card ι : ℝ) * (Fintype.card κ + 1) * (B + 2) +
        ((p + 2) ^ 5 + p))) * (S.card : ℝ) ≤ T.card ∧
      (∀ i j, rationalLogHeight (e.repr (b i) j) ≤ B) ∧
      Submodule.span ℚ (Set.range u) = W.toSubmodule ∧
      BasisGradedSubmodule (F.associatedGradedBasis b ω hF) ω W.toSubmodule ∧
      (∀ i j, rationalLogHeight ((F.associatedGradedBasis b ω hF).repr (u i) j) ≤ p) ∧
      0 < l ∧ (l : ℝ) ≤ Real.exp p ∧
      ∀ a ∈ T,
        (∀ x ∈ W, basisGradeProjection (F.associatedGradedBasis b ω hF) ω s x = x →
          F.gradedFrequency b ω hF (η a) x = 0) ∧
        F.SymbolFactorizationIn b ω hF (side a) (X b ω hF a) p l W := by
  let witness (b : Basis ι ℚ L) (ω : ι → ℕ)
      (hF : ∀ k, F.layer k = Submodule.span ℚ (b '' {i | k ≤ ω i})) (a : A) :=
    F.ControlledSymbolFactorization b ω hF (η a) (side a) (X b ω hF a) p
  obtain ⟨b, ω, hF, U, hUS, hU, hUlarge, hb, hfactor⟩ :=
    exists_common_bounded_adapted_basis F e S hS witness hB hs hdata
  obtain ⟨W, l, u, T, hTU, hT, hTlarge, hu, hgrade, hh, hl, hlp, hfac⟩ :=
    exists_common_controlled_dilation_factors F b ω hF U hU η side (X b ω hF) hp hd hfactor
  refine ⟨b, ω, hF, W, l, u, T, hTU.trans hUS, hT, ?_, hb, hu, hgrade, hh, hl, hlp, hfac⟩
  let C : ℝ := 3 * (Fintype.card ι : ℝ) * (Fintype.card κ + 1) * (B + 2)
  let D : ℝ := (p + 2) ^ 5 + p
  change Real.exp (-(C + D)) * (S.card : ℝ) ≤ T.card
  calc
    _ = Real.exp (-D) * (Real.exp (-C) * (S.card : ℝ)) := by
      rw [show -(C + D) = -D + -C by ring, Real.exp_add, mul_assoc]
    _ ≤ Real.exp (-D) * (U.card : ℝ) :=
      mul_le_mul_of_nonneg_left hUlarge (Real.exp_pos _).le
    _ ≤ _ := hTlarge

end PrimeUniformity

end
