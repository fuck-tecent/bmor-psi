import Conjectures.Erdos.ProgressionsPort.G0160

/- Portions of OpenAI, Quasipolynomial Bounds for Arithmetic Progressions,
openai/math at 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.
Adapted to v4.36.0, combined modules, revised dependencies and computational scope.
See LICENSE, SOURCES and the source manifest for precise file mappings. -/

-- OAI.Combinatorics.Progressions.Linear.AllocatedModularRankBadProduct
noncomputable section
namespace OAI

section

namespace Erdos3

open _root_.MvPolynomial _root_.OAI.MvPolynomial VectorPolynomial
open scoped BigOperators Classical

section RingMap

variable {K L A R S : Type*} [CommRing R] [CommRing S]

theorem homogeneousComponent_map_ringHom (f : R →+* S) (h : ℕ) (P : MvPolynomial K R) :
    homogeneousComponent h (P.map f) = (homogeneousComponent h P).map f := by
  ext a
  simp only [coeff_homogeneousComponent, coeff_map]
  split_ifs <;> simp only [map_zero]

theorem modularBoundedCoefficientPolynomial_map [Fintype K]
    (f : R →+* S) (h : ℕ) (c : BoundedCoefficientExponent K h → R) :
    modularBoundedCoefficientPolynomial h (fun e => f (c e)) =
      (modularBoundedCoefficientPolynomial h c).map f := by
  simp only [modularBoundedCoefficientPolynomial, map_sum, MvPolynomial.map_monomial]

theorem modularUnselectedCoefficientPolynomial_map [Fintype K] [Fintype A]
    (f : R →+* S) (h : ℕ) (slot : A → BoundedCoefficientExponent K h)
    (fixed : BoundedCoefficientExponent K h → R) :
    modularUnselectedCoefficientPolynomial h slot (fun e => f (fixed e)) =
      (modularUnselectedCoefficientPolynomial h slot fixed).map f := by
  simp only [modularUnselectedCoefficientPolynomial, map_sum, MvPolynomial.map_monomial]

theorem restrictedUnselectedTop_map [Fintype K] [Fintype A]
    (f : R →+* S) (retained : L → K) (hinj : Function.Injective retained)
    (h : ℕ) (slot : A → BoundedCoefficientExponent K h)
    (fixed : BoundedCoefficientExponent K h → R) :
    killCompl hinj (homogeneousComponent h
      (modularUnselectedCoefficientPolynomial h slot (fun e => f (fixed e)))) =
        (killCompl hinj (homogeneousComponent h
          (modularUnselectedCoefficientPolynomial h slot fixed))).map f := by
  rw [modularUnselectedCoefficientPolynomial_map, homogeneousComponent_map_ringHom,
    killCompl_map]

theorem restrictedMonomialSumTop_map {V : Type*}
    (f : R →+* S) (retained : L → K) (hinj : Function.Injective retained)
    (h : ℕ) (slots : Finset V) (exponent : V → K →₀ ℕ) (fixed : V → R) :
    killCompl hinj (homogeneousComponent h
      (∑ e ∈ slots, monomial (exponent e) (f (fixed e)))) =
        (killCompl hinj (homogeneousComponent h
          (∑ e ∈ slots, monomial (exponent e) (fixed e)))).map f := by
  have hs : (∑ e ∈ slots, monomial (exponent e) (f (fixed e))) =
      (∑ e ∈ slots, monomial (exponent e) (fixed e)).map f := by
    simp only [map_sum, MvPolynomial.map_monomial]
  rw [hs, homogeneousComponent_map_ringHom, killCompl_map]

end RingMap

section ActualResidual

variable {D G R S : Type*} {B : D → Type*} [Fintype D] [Fintype G]
    [∀ d, Fintype (B d)] [CommRing R] [CommRing S]

theorem canonicalSelectedTopResidual_map (f : R →+* S) (h : D → ℕ) (d : D)
    {J : ℕ} (block : Fin J ↪ B d)
    (fixed : BoundedCoefficientExponent (SamplerTupleIndex G B h) (h d) → R) :
    canonicalSelectedTopResidual h d block (fun e => f (fixed e)) =
      (canonicalSelectedTopResidual h d block fixed).map f := by
  unfold canonicalSelectedTopResidual
  rw [modularUnselectedCoefficientPolynomial_map, homogeneousComponent_map_ringHom]

theorem canonicalSelectedLongTopResidual_map (f : R →+* S)
    (inactive : D → Prop) (h : D → ℕ) (d : {d // ¬ inactive d})
    {J : ℕ} (block : Fin J ↪ B d.val)
    (fixed : BoundedCoefficientExponent (SamplerTupleIndex G B h) (h d.val) → R) :
    canonicalSelectedLongTopResidual inactive h d block (fun e => f (fixed e)) =
      (canonicalSelectedLongTopResidual inactive h d block fixed).map f := by
  unfold canonicalSelectedLongTopResidual
  rw [canonicalSelectedTopResidual_map, killCompl_map]

theorem canonicalSelectedLongTopResidual_integer_reduce (N : ℕ)
    (inactive : D → Prop) (h : D → ℕ) (d : {d // ¬ inactive d})
    {J : ℕ} (block : Fin J ↪ B d.val)
    (fixed : BoundedCoefficientExponent (SamplerTupleIndex G B h) (h d.val) → ℤ) :
    canonicalSelectedLongTopResidual inactive h d block (fun e => (fixed e : ZMod N)) =
      (canonicalSelectedLongTopResidual inactive h d block fixed).map
        (Int.castRingHom (ZMod N)) :=
  canonicalSelectedLongTopResidual_map (Int.castRingHom (ZMod N)) inactive h d block fixed

end ActualResidual
end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*}
    [Fintype G] [∀ j, Fintype (I j)] [∀ a, Fintype (B a)]
    {L : ℕ}

noncomputable def allocatedTaggedRankIntegerResidual
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (r : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (spatial : Fin L ↪ G) (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩) :
    AllocatedTaggedRankOutput X E inactive j →
      MvPolynomial (LayerSamplerLongVariables inactive G B) ℤ
  | .inl x => killCompl (allocatedLongEmbedding inactive).injective
      (homogeneousComponent 1
        (∑ d ∈ Finset.univ.filter (fun d => d ∉ Set.range
          (spatialKernelRankSlot (P := PrincipalTupleIndex B (layerSamplerDegree I n)) spatial)),
          MvPolynomial.monomial (spatialRankExponent d) (noise (d,x.val))))
  | .inr (.inl i) => killCompl (allocatedLongEmbedding inactive).injective
      (homogeneousComponent (j.val + 1)
        (modularUnselectedCoefficientPolynomial (j.val + 1)
          (kernelRankCoefficientSlot (layerSamplerDegree I n) kernel) (fun q => r j q i)))
  | .inr (.inr a) => canonicalSelectedLongTopResidual inactive (layerSamplerDegree I n)
      (allocatedDegreeLongAxis inactive j a) (block a) (projection a)

theorem allocatedTaggedRankIntegerResidual_reduce
    (N : ℕ) (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (r : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (spatial : Fin L ↪ G) (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩)
    (o : AllocatedTaggedRankOutput X E inactive j) :
    (allocatedTaggedRankIntegerResidual inactive j noise r projection spatial kernel block o).map
        (Int.castRingHom (ZMod N)) =
      allocatedTaggedRankResidual inactive j (fun q => (noise q : ZMod N))
        (fun j q i => (r j q i : ZMod N))
        (fun a q => (projection a q : ZMod N)) spatial kernel block o := by
  cases o with
  | inl x =>
    exact (restrictedMonomialSumTop_map (Int.castRingHom (ZMod N))
      (allocatedLongEmbedding inactive) (allocatedLongEmbedding inactive).injective 1
      (Finset.univ.filter (fun d => d ∉ Set.range
        (spatialKernelRankSlot (P := PrincipalTupleIndex B (layerSamplerDegree I n)) spatial)))
      spatialRankExponent (fun d => noise (d,x.val))).symm
  | inr o =>
    cases o with
    | inl i =>
      exact (restrictedUnselectedTop_map (Int.castRingHom (ZMod N))
        (allocatedLongEmbedding inactive) (allocatedLongEmbedding inactive).injective
        (j.val + 1) (kernelRankCoefficientSlot (layerSamplerDegree I n) kernel)
        (fun q => r j q i)).symm
    | inr a =>
      exact (canonicalSelectedLongTopResidual_integer_reduce N inactive (layerSamplerDegree I n)
        (allocatedDegreeLongAxis inactive j a) (block a) (projection a)).symm

theorem allocatedTaggedRankPolynomial_eq_integer_designated
    (N : ℕ) (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (r : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (spatial : Fin L ↪ G) (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩)
    (c : AllocatedTaggedRankOutput X E inactive j → Fin L → ZMod N)
    (v : LayerSamplerVariables G I n B → ZMod N)
    (o : AllocatedTaggedRankOutput X E inactive j) :
    allocatedTaggedRankPolynomial inactive j (fun q => (noise q : ZMod N))
      (fun j q i => (r j q i : ZMod N)) (fun a q => (projection a q : ZMod N))
      spatial kernel block c v o =
        designatedVectorComponent (allocatedTaggedRankBlock inactive j spatial kernel block)
          (fun o => (allocatedTaggedRankIntegerResidual inactive j noise r projection
            spatial kernel block o).map (Int.castRingHom (ZMod N))) c o := by
  simp only [allocatedTaggedRankIntegerResidual_reduce,
    allocatedTaggedRankPolynomial_eq_designated]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*}
    [Fintype G] [Fintype X] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
    [∀ a, Fintype (B a)]

noncomputable def allocatedTaggedRankFailureProbability {N L : ℕ} [NeZero N]
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (noise : Option (LayerSamplerVariables G I n B) × X → ZMod N)
    (r : CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E N)
    (projection : AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ZMod N)
    (spatial : Fin L ↪ G) (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩)
    (c : AllocatedTaggedRankOutput X E inactive j → Fin L → ZMod N)
    (v : LayerSamplerVariables G I n B → ZMod N)
    (w : AllocatedTaggedRankOutput X E inactive j → ZMod N) : ℝ :=
  𝔼 u : Fin j.val → LayerSamplerLongVariables inactive G B → ZMod N,
    if polynomialLinearRow (polynomialIterDifference j.val
      (∑ o, w o • allocatedTaggedRankPolynomial inactive j noise r projection
        spatial kernel block c v o) u) = 0 then 1 else 0

theorem allocatedTaggedRankFailureProbability_eq_designated {N L : ℕ} [NeZero N]
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (noise : Option (LayerSamplerVariables G I n B) × X → ZMod N)
    (r : CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E N)
    (projection : AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ZMod N)
    (spatial : Fin L ↪ G) (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩)
    (c : AllocatedTaggedRankOutput X E inactive j → Fin L → ZMod N)
    (v : LayerSamplerVariables G I n B → ZMod N)
    (w : AllocatedTaggedRankOutput X E inactive j → ZMod N) :
    allocatedTaggedRankFailureProbability inactive j noise r projection spatial kernel block c v w =
      vectorDesignatedRankFailureProbability N j.val
        (allocatedTaggedRankBlock inactive j spatial kernel block)
        (allocatedTaggedRankResidual inactive j noise r projection spatial kernel block) w c := by
  unfold allocatedTaggedRankFailureProbability vectorDesignatedRankFailureProbability
  simp only [allocatedTaggedRankPolynomial_eq_designated]

theorem allocatedTaggedRank_exceptional_probability {p a L D : ℕ} [NeZero p]
    (hm : 0 < m) (hp : p.Prime) (ha : 0 < a)
    (inactive : LayerSamplerAxis I n → Prop)
    (noise : Option (LayerSamplerVariables G I n B) × X → ZMod (p ^ a))
    (r : CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E (p ^ a))
    (projection : ∀ j, AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ZMod (p ^ a))
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, b.val⟩)
    (v : LayerSamplerVariables G I n B → ZMod (p ^ a))
    (hD : Fintype.card X + ∑ j : Fin m,
      (Fintype.card (E j) + Fintype.card (I j) + n j) ≤ D)
    {C : ℝ} (hC : 0 ≤ C)
    (hq : max 2 ((m : ℝ) ^ (4 / modularRankSmallBallExponent m)) ≤ (p : ℝ) ^ a)
    (hL : ⌈2 * (C + D + 10) / modularRankSmallBallExponent m⌉₊ ≤ L) :
    (FiniteProbabilityWeights.uniform
      (∀ j : Fin m, AllocatedTaggedRankOutput X E inactive j → Fin L → ZMod (p ^ a))).eventProbability
      (fun c => ∃ j : Fin m, ∃ w : AllocatedTaggedRankOutput X E inactive j → ZMod (p ^ a),
        (∃ o, IsUnit (w o)) ∧ ((p : ℝ) ^ a) ^ (-C) <
          allocatedTaggedRankFailureProbability inactive j noise r (projection j)
            spatial (kernel j) (block j) (c j) v w) ≤
        ((p : ℝ) ^ a) ^ (-(10 : ℝ)) := by
  have hcount (j : Fin m) : Fintype.card (AllocatedTaggedRankOutput X E inactive j) ≤ D :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      ((allocatedTaggedRankOutput_sum_card_le (X := X) (E := E) hm inactive).trans hD)
  have h := taggedVectorDesignatedRank_exceptional_probability
    (T := Fin m) (A := Fin L) (I := LayerSamplerLongVariables inactive G B)
    (B := AllocatedTaggedRankOutput X E inactive) (s := m) (m := D) hp ha
    (fun j => j.val) (fun j => Nat.succ_le_of_lt j.isLt) (by simp only [Fintype.card_fin, le_refl]) hcount
    (fun j => allocatedTaggedRankBlock inactive j spatial (kernel j) (block j))
    (fun j => allocatedTaggedRankResidual inactive j noise r (projection j)
      spatial (kernel j) (block j))
    (fun j => allocatedTaggedRankBlock_card inactive j spatial (kernel j) (block j))
    (fun j => allocatedTaggedRankBlock_disjoint inactive j spatial (kernel j) (block j))
    hC hq (by simpa only [Fintype.card_fin] using hL)
  simpa only [allocatedTaggedRankFailureProbability_eq_designated] using h

theorem allocatedTaggedRank_exceptional_probability_uniform {p a L D : ℕ} [NeZero p]
    (hm : 0 < m) (hp : p.Prime) (ha : 0 < a)
    (inactive : LayerSamplerAxis I n → Prop)
    (noise : Option (LayerSamplerVariables G I n B) × X → ZMod (p ^ a))
    (r : CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E (p ^ a))
    (projection : ∀ j, AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ZMod (p ^ a))
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, b.val⟩)
    (hD : Fintype.card X + ∑ j : Fin m,
      (Fintype.card (E j) + Fintype.card (I j) + n j) ≤ D)
    {C : ℝ} (hC : 0 ≤ C)
    (hq : max 2 ((m : ℝ) ^ (4 / modularRankSmallBallExponent m)) ≤ (p : ℝ) ^ a)
    (hL : ⌈2 * (C + D + 10) / modularRankSmallBallExponent m⌉₊ ≤ L) :
    (FiniteProbabilityWeights.uniform
      (∀ j : Fin m, AllocatedTaggedRankOutput X E inactive j → Fin L → ZMod (p ^ a))).eventProbability
      (fun c => ∃ v : LayerSamplerVariables G I n B → ZMod (p ^ a),
        ∃ j : Fin m, ∃ w : AllocatedTaggedRankOutput X E inactive j → ZMod (p ^ a),
        (∃ o, IsUnit (w o)) ∧ ((p : ℝ) ^ a) ^ (-C) <
          allocatedTaggedRankFailureProbability inactive j noise r (projection j)
            spatial (kernel j) (block j) (c j) v w) ≤
        ((p : ℝ) ^ a) ^ (-(10 : ℝ)) := by
  have h := allocatedTaggedRank_exceptional_probability hm hp ha inactive noise r projection
    spatial kernel block (fun _ => 0) hD hC hq hL
  apply le_trans ?_ h
  apply FiniteProbabilityWeights.eventProbability_mono
  intro c hc
  obtain ⟨v, j, w, hw, hbad⟩ := hc
  refine ⟨j, w, hw, ?_⟩
  simpa only [allocatedTaggedRankFailureProbability_eq_designated] using hbad

noncomputable def allocatedCongruenceRankPolynomial {N L : ℕ}
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (noise : Option (LayerSamplerVariables G I n B) × X → ZMod N)
    (r : CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E N)
    (projection : AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ZMod N)
    (spatial : Fin L ↪ G) (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, b.val⟩)
    (c : AllocatedCongruenceRankOutput X E inactive j → Fin L → ZMod N)
    (v : LayerSamplerVariables G I n B → ZMod N)
    (o : AllocatedCongruenceRankOutput X E inactive j) :
    MvPolynomial (LayerSamplerLongVariables inactive G B) (ZMod N) :=
  allocatedTaggedRankPolynomial inactive j noise r projection spatial kernel block
    (Function.extend (allocatedCongruenceOutputEmbedding inactive j) c (fun _ _ => 0)) v
    (allocatedCongruenceOutputEmbedding inactive j o)

omit [Fintype X] [∀ j, Fintype (E j)] in

theorem allocatedCongruenceRankPolynomial_eq_actual {N L : ℕ}
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (noise : Option (LayerSamplerVariables G I n B) × X → ZMod N)
    (r : CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E N)
    (projection : AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ZMod N)
    (spatial : Fin L ↪ G) (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, b.val⟩)
    (c : AllocatedTaggedRankOutput X E inactive j → Fin L → ZMod N)
    (v : LayerSamplerVariables G I n B → ZMod N)
    (o : AllocatedCongruenceRankOutput X E inactive j) :
    allocatedCongruenceRankPolynomial inactive j noise r projection spatial kernel block
      (fun o => c (allocatedCongruenceOutputEmbedding inactive j o)) v o =
      allocatedTaggedRankPolynomial inactive j noise r projection spatial kernel block c v
        (allocatedCongruenceOutputEmbedding inactive j o) := by
  unfold allocatedCongruenceRankPolynomial
  simp only [allocatedTaggedRankPolynomial_eq_designated, designatedVectorComponent,
    (allocatedCongruenceOutputEmbedding (X := X) (E := E) inactive j).injective.extend_apply]

noncomputable def allocatedCongruenceRankFailureProbability {N L : ℕ} [NeZero N]
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (noise : Option (LayerSamplerVariables G I n B) × X → ZMod N)
    (r : CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E N)
    (projection : AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ZMod N)
    (spatial : Fin L ↪ G) (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, b.val⟩)
    (c : AllocatedCongruenceRankOutput X E inactive j → Fin L → ZMod N)
    (v : LayerSamplerVariables G I n B → ZMod N)
    (w : AllocatedCongruenceRankOutput X E inactive j → ZMod N) : ℝ :=
  𝔼 u : Fin j.val → LayerSamplerLongVariables inactive G B → ZMod N,
    if polynomialLinearRow (polynomialIterDifference j.val
      (∑ o, w o • allocatedCongruenceRankPolynomial inactive j noise r projection
        spatial kernel block c v o) u) = 0 then 1 else 0

theorem allocatedCongruenceRankFailureProbability_eq_designated {N L : ℕ} [NeZero N]
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (noise : Option (LayerSamplerVariables G I n B) × X → ZMod N)
    (r : CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E N)
    (projection : AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ZMod N)
    (spatial : Fin L ↪ G) (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, b.val⟩)
    (c : AllocatedCongruenceRankOutput X E inactive j → Fin L → ZMod N)
    (v : LayerSamplerVariables G I n B → ZMod N)
    (w : AllocatedCongruenceRankOutput X E inactive j → ZMod N) :
    allocatedCongruenceRankFailureProbability inactive j noise r projection spatial kernel block c v w =
      vectorDesignatedRankFailureProbability N j.val
        (fun o => allocatedTaggedRankBlock inactive j spatial kernel block
          (allocatedCongruenceOutputEmbedding inactive j o))
        (fun o => allocatedTaggedRankResidual inactive j noise r projection spatial kernel block
          (allocatedCongruenceOutputEmbedding inactive j o)) w c := by
  unfold allocatedCongruenceRankFailureProbability vectorDesignatedRankFailureProbability
    allocatedCongruenceRankPolynomial
  simp only [allocatedTaggedRankPolynomial_eq_designated, designatedVectorComponent,
    (allocatedCongruenceOutputEmbedding (X := X) (E := E) inactive j).injective.extend_apply]

theorem allocatedCongruenceRank_exceptional_probability {p a L D : ℕ} [NeZero p]
    (hm : 0 < m) (hp : p.Prime) (ha : 0 < a)
    (inactive : LayerSamplerAxis I n → Prop)
    (noise : Option (LayerSamplerVariables G I n B) × X → ZMod (p ^ a))
    (r : CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E (p ^ a))
    (projection : ∀ j, AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ZMod (p ^ a))
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, b.val⟩)
    (v : LayerSamplerVariables G I n B → ZMod (p ^ a))
    (hD : Fintype.card X + ∑ j : Fin m, (Fintype.card (E j) + n j) ≤ D)
    {C : ℝ} (hC : 0 ≤ C)
    (hq : max 2 ((m : ℝ) ^ (4 / modularRankSmallBallExponent m)) ≤ (p : ℝ) ^ a)
    (hL : ⌈2 * (C + D + 10) / modularRankSmallBallExponent m⌉₊ ≤ L) :
    (FiniteProbabilityWeights.uniform
      (∀ j : Fin m, AllocatedCongruenceRankOutput X E inactive j → Fin L → ZMod (p ^ a))).eventProbability
      (fun c => ∃ j : Fin m, ∃ w : AllocatedCongruenceRankOutput X E inactive j → ZMod (p ^ a),
        (∃ o, IsUnit (w o)) ∧ ((p : ℝ) ^ a) ^ (-C) <
          allocatedCongruenceRankFailureProbability inactive j noise r (projection j)
            spatial (kernel j) (block j) (c j) v w) ≤
        ((p : ℝ) ^ a) ^ (-(10 : ℝ)) := by
  have hcount (j : Fin m) : Fintype.card (AllocatedCongruenceRankOutput X E inactive j) ≤ D :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      ((allocatedCongruenceRankOutput_sum_card_le (X := X) (E := E) hm inactive).trans hD)
  have h := taggedVectorDesignatedRank_exceptional_probability
    (T := Fin m) (A := Fin L) (I := LayerSamplerLongVariables inactive G B)
    (B := AllocatedCongruenceRankOutput X E inactive) (s := m) (m := D) hp ha
    (fun j => j.val) (fun j => Nat.succ_le_of_lt j.isLt)
    (by simp only [Fintype.card_fin, le_refl]) hcount
    (fun j o => allocatedTaggedRankBlock inactive j spatial (kernel j) (block j)
      (allocatedCongruenceOutputEmbedding inactive j o))
    (fun j o => allocatedTaggedRankResidual inactive j noise r (projection j)
      spatial (kernel j) (block j) (allocatedCongruenceOutputEmbedding inactive j o))
    (fun j o => allocatedTaggedRankBlock_card inactive j spatial (kernel j) (block j)
      (allocatedCongruenceOutputEmbedding inactive j o))
    (fun j o => allocatedTaggedRankBlock_disjoint inactive j spatial (kernel j) (block j)
      (allocatedCongruenceOutputEmbedding inactive j o))
    hC hq (by simpa only [Fintype.card_fin] using hL)
  simpa only [allocatedCongruenceRankFailureProbability_eq_designated] using h

theorem allocatedCongruenceRank_exceptional_probability_uniform {p a L D : ℕ} [NeZero p]
    (hm : 0 < m) (hp : p.Prime) (ha : 0 < a)
    (inactive : LayerSamplerAxis I n → Prop)
    (noise : Option (LayerSamplerVariables G I n B) × X → ZMod (p ^ a))
    (r : CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E (p ^ a))
    (projection : ∀ j, AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ZMod (p ^ a))
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, b.val⟩)
    (hD : Fintype.card X + ∑ j : Fin m, (Fintype.card (E j) + n j) ≤ D)
    {C : ℝ} (hC : 0 ≤ C)
    (hq : max 2 ((m : ℝ) ^ (4 / modularRankSmallBallExponent m)) ≤ (p : ℝ) ^ a)
    (hL : ⌈2 * (C + D + 10) / modularRankSmallBallExponent m⌉₊ ≤ L) :
    (FiniteProbabilityWeights.uniform
      (∀ j : Fin m, AllocatedCongruenceRankOutput X E inactive j → Fin L → ZMod (p ^ a))).eventProbability
      (fun c => ∃ v : LayerSamplerVariables G I n B → ZMod (p ^ a),
        ∃ j : Fin m, ∃ w : AllocatedCongruenceRankOutput X E inactive j → ZMod (p ^ a),
        (∃ o, IsUnit (w o)) ∧ ((p : ℝ) ^ a) ^ (-C) <
          allocatedCongruenceRankFailureProbability inactive j noise r (projection j)
            spatial (kernel j) (block j) (c j) v w) ≤
        ((p : ℝ) ^ a) ^ (-(10 : ℝ)) := by
  have h := allocatedCongruenceRank_exceptional_probability hm hp ha inactive noise r projection
    spatial kernel block (fun _ => 0) hD hC hq hL
  apply le_trans ?_ h
  apply FiniteProbabilityWeights.eventProbability_mono
  intro c hc
  obtain ⟨v, j, w, hw, hbad⟩ := hc
  refine ⟨j, w, hw, ?_⟩
  simpa only [allocatedCongruenceRankFailureProbability_eq_designated] using hbad

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} {L : ℕ}

abbrev AllocatedCongruenceScalarIndex (X : Type*) (E : Fin m → Type*)
    (inactive : LayerSamplerAxis I n → Prop) (L : ℕ) :=
  Σ j : Fin m, AllocatedCongruenceRankOutput X E inactive j × Fin L

def allocatedCongruenceRankBlockFamily (inactive : LayerSamplerAxis I n → Prop)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, b.val⟩) :
    ∀ j, AllocatedCongruenceRankOutput X E inactive j → Fin L →
      Finset (LayerSamplerLongVariables inactive G B) :=
  fun j o => allocatedTaggedRankBlock inactive j spatial (kernel j) (block j)
    (allocatedCongruenceOutputEmbedding inactive j o)

variable [Fintype G] [Fintype X] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
    [∀ a, Fintype (B a)]

noncomputable def allocatedCongruenceRankIntegerResidualFamily
    (inactive : LayerSamplerAxis I n → Prop)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (r : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, b.val⟩) :
    ∀ j, AllocatedCongruenceRankOutput X E inactive j →
      MvPolynomial (LayerSamplerLongVariables inactive G B) ℤ :=
  fun j o => allocatedTaggedRankIntegerResidual inactive j noise r (projection j)
    spatial (kernel j) (block j) (allocatedCongruenceOutputEmbedding inactive j o)

variable (inactive : LayerSamplerAxis I n → Prop)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (r : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, b.val⟩)

local notation "rankS" => allocatedCongruenceRankBlockFamily (X := X) (E := E) inactive spatial kernel block
local notation "rankQ" => allocatedCongruenceRankIntegerResidualFamily inactive noise r projection spatial kernel block

theorem allocatedCongruenceRankFailureProbability_eq_integer_model
    (N : ℕ) [NeZero N] (x : AllocatedCongruenceScalarIndex X E inactive L → ZMod N)
    (v : LayerSamplerVariables G I n B → ZMod N) (j : Fin m)
    (w : AllocatedCongruenceRankOutput X E inactive j → ZMod N) :
    allocatedCongruenceRankFailureProbability inactive j (fun q => (noise q : ZMod N))
      (fun j q i => (r j q i : ZMod N)) (fun b q => (projection j b q : ZMod N))
      spatial (kernel j) (block j) (fun o l => x ⟨j, (o,l)⟩) v w =
      vectorDesignatedRankFailureProbability N j.val (rankS j)
        (fun o => (rankQ j o).map (Int.castRingHom (ZMod N))) w
        (fun o l => x ⟨j, (o,l)⟩) := by
  rw [allocatedCongruenceRankFailureProbability_eq_designated]
  simp only [allocatedCongruenceRankIntegerResidualFamily,
    allocatedTaggedRankIntegerResidual_reduce]
  rfl

def allocatedCongruenceModulusBad (C : ℝ) (N : ℕ) [NeZero N]
    (x : AllocatedCongruenceScalarIndex X E inactive L → ZMod N) : Prop :=
  ∃ v : LayerSamplerVariables G I n B → ZMod N, ∃ j : Fin m,
    ∃ w : AllocatedCongruenceRankOutput X E inactive j → ZMod N,
      (∃ o, IsUnit (w o)) ∧ (N : ℝ) ^ (-C) <
        allocatedCongruenceRankFailureProbability inactive j (fun q => (noise q : ZMod N))
          (fun j q i => (r j q i : ZMod N)) (fun b q => (projection j b q : ZMod N))
          spatial (kernel j) (block j) (fun o l => x ⟨j,(o,l)⟩) v w

theorem allocatedCongruenceModulusBad_iff_scalarCoefficientBad
    (C : ℝ) (N : ℕ) [NeZero N]
    (x : AllocatedCongruenceScalarIndex X E inactive L → ZMod N) :
    allocatedCongruenceModulusBad inactive noise r projection spatial kernel block C N x ↔
      scalarCoefficientBad (fun j : Fin m => j.val) rankS rankQ C N x := by
  unfold allocatedCongruenceModulusBad scalarCoefficientBad
  simp only [allocatedCongruenceRankFailureProbability_eq_integer_model]
  constructor
  · rintro ⟨v, j, w, hw, hbad⟩
    exact ⟨j, w, hw, hbad⟩
  · rintro ⟨j, w, hw, hbad⟩
    exact ⟨fun _ => 0, j, w, hw, hbad⟩

def allocatedCongruenceRankBad (P : Finset ℕ) [∀ p : P, NeZero p.val] (C : ℝ) :
    ℕ → ℕ → (AllocatedCongruenceScalarIndex X E inactive L → ℤ) → Prop :=
  smoothResiduePrimeBad P (fun p a =>
    allocatedCongruenceModulusBad inactive noise r projection spatial kernel block C (p.val ^ a))

theorem allocatedCongruenceRankBad_eq_smoothCoefficientRankBad
    (P : Finset ℕ) [∀ p : P, NeZero p.val] (C : ℝ) :
    allocatedCongruenceRankBad inactive noise r projection spatial kernel block P C =
      smoothCoefficientRankBad P (fun j : Fin m => j.val) rankS rankQ C := by
  funext p a x
  apply propext
  unfold allocatedCongruenceRankBad smoothCoefficientRankBad smoothResiduePrimeBad
  apply exists_congr
  intro hp
  let : NeZero p := inferInstanceAs (NeZero (⟨p, hp⟩ : P).val)
  exact allocatedCongruenceModulusBad_iff_scalarCoefficientBad
    inactive noise r projection spatial kernel block C (p ^ a) _

theorem allocatedCongruenceModulusBad_good (C : ℝ) (N : ℕ) [NeZero N]
    (x : AllocatedCongruenceScalarIndex X E inactive L → ZMod N)
    (hgood : ¬ allocatedCongruenceModulusBad inactive noise r projection spatial kernel block C N x)
    (v : LayerSamplerVariables G I n B → ZMod N) (j : Fin m)
    (w : AllocatedCongruenceRankOutput X E inactive j → ZMod N) (hw : ∃ o, IsUnit (w o)) :
    allocatedCongruenceRankFailureProbability inactive j (fun q => (noise q : ZMod N))
      (fun j q i => (r j q i : ZMod N)) (fun b q => (projection j b q : ZMod N))
      spatial (kernel j) (block j) (fun o l => x ⟨j,(o,l)⟩) v w ≤ (N : ℝ) ^ (-C) :=
  le_of_not_gt (fun hbad => hgood ⟨v, j, w, hw, hbad⟩)

theorem allocatedCongruenceRankBad_good
    (P : Finset ℕ) [∀ p : P, NeZero p.val] (C : ℝ)
    (p : P) (a : ℕ) (x : AllocatedCongruenceScalarIndex X E inactive L → ℤ)
    (hgood : ¬ allocatedCongruenceRankBad inactive noise r projection spatial kernel block
      P C p.val a x)
    (v : LayerSamplerVariables G I n B → ZMod (p.val ^ a)) (j : Fin m)
    (w : AllocatedCongruenceRankOutput X E inactive j → ZMod (p.val ^ a))
    (hw : ∃ o, IsUnit (w o)) :
    allocatedCongruenceRankFailureProbability inactive j (fun q => (noise q : ZMod (p.val ^ a)))
      (fun j q i => (r j q i : ZMod (p.val ^ a)))
      (fun b q => (projection j b q : ZMod (p.val ^ a)))
      spatial (kernel j) (block j) (fun o l => (x ⟨j,(o,l)⟩ : ZMod (p.val ^ a))) v w ≤
        ((p.val ^ a : ℕ) : ℝ) ^ (-C) := by
  have hmod : ¬ allocatedCongruenceModulusBad inactive noise r projection spatial kernel block
      C (p.val ^ a) (fun i => (x i : ZMod (p.val ^ a))) :=
    fun hbad => hgood ⟨p.property, hbad⟩
  exact allocatedCongruenceModulusBad_good inactive noise r projection spatial kernel block C
    (p.val ^ a) (fun i => (x i : ZMod (p.val ^ a))) hmod v j w hw

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*}
    [Fintype G] [∀ j, Fintype (I j)]
    [∀ a, Fintype (B a)] {N L : ℕ}

theorem allocatedCongruenceRankPolynomial_original
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (noise : Option (LayerSamplerVariables G I n B) × X → ZMod N)
    (r : CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E N)
    (projection : AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ZMod N)
    (spatial : Fin L ↪ G) (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩)
    (v : LayerSamplerVariables G I n B → ZMod N)
    (o : AllocatedCongruenceRankOutput X E inactive j) :
    allocatedCongruenceRankPolynomial inactive j noise r projection spatial kernel block
      (fun z => allocatedSelectedRankCoefficients inactive j noise r projection spatial kernel block
        (allocatedCongruenceOutputEmbedding inactive j z)) v o =
      allocatedOriginalTaggedTop inactive j noise r projection v
        (allocatedCongruenceOutputEmbedding inactive j o) := by
  rw [allocatedCongruenceRankPolynomial, allocatedTaggedRankPolynomial_eq_designated,
    allocatedOriginalTaggedTop_eq_designated inactive j noise r projection spatial kernel block]
  simp only [designatedVectorComponent,
    (allocatedCongruenceOutputEmbedding (X := X) (E := E) inactive j).injective.extend_apply]

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

private theorem uniform_eventProbability_le_instances (Y : Type*) (f g : Fintype Y)
    [Nonempty Y] (A : Y → Prop) (r : ℝ)
    (h : @FiniteProbabilityWeights.eventProbability Y f
      (@FiniteProbabilityWeights.uniform Y f _) A ≤ r) :
    @FiniteProbabilityWeights.eventProbability Y g
      (@FiniteProbabilityWeights.uniform Y g _) A ≤ r := by
  cases Subsingleton.elim f g
  exact h

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} {L : ℕ}
    [Fintype G] [Fintype X] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
    [∀ a, Fintype (B a)]

noncomputable local instance congruenceScalarFintype
    (inactive : LayerSamplerAxis I n → Prop) :
    Fintype (AllocatedCongruenceScalarIndex X E inactive L) := inferInstance

noncomputable local instance congruenceScalarDecidableEq
    (inactive : LayerSamplerAxis I n → Prop) :
    DecidableEq (AllocatedCongruenceScalarIndex X E inactive L) := Classical.decEq _

variable (inactive : LayerSamplerAxis I n → Prop)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (r : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, b.val⟩)

local notation "rankS" => allocatedCongruenceRankBlockFamily (X := X) (E := E) inactive spatial kernel block
local notation "rankQ" => allocatedCongruenceRankIntegerResidualFamily inactive noise r projection spatial kernel block

theorem allocatedCongruenceModulusBad_probability {p a D : ℕ} [NeZero p]
    (hm : 0 < m) (hp : p.Prime) (ha : 0 < a)
    (hD : Fintype.card X + ∑ j : Fin m, (Fintype.card (E j) + n j) ≤ D)
    {C : ℝ} (hC : 0 ≤ C)
    (hlarge : modularCoefficientPrimeThreshold m ≤ p ^ a)
    (hL : ⌈2 * (C + D + 10) / modularRankSmallBallExponent m⌉₊ ≤ L) :
    (FiniteProbabilityWeights.uniform
      (AllocatedCongruenceScalarIndex (I := I) (n := n) X E inactive L → ZMod (p ^ a))).eventProbability
      (allocatedCongruenceModulusBad inactive noise r projection spatial kernel block C (p ^ a)) ≤
        1 / ((p ^ a : ℕ) : ℝ) ^ 10 := by
  have hcount (j : Fin m) : Fintype.card (AllocatedCongruenceRankOutput X E inactive j) ≤ D :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      ((allocatedCongruenceRankOutput_sum_card_le (X := X) (E := E) hm inactive).trans hD)
  have h := scalarCoefficientBad_probability
    (T := Fin m) (D := Fin L) (I := LayerSamplerLongVariables inactive G B)
    (B := AllocatedCongruenceRankOutput X E inactive) (s := m) (m := D) hp ha
    (fun j => j.val) (fun j => Nat.succ_le_of_lt j.isLt)
    (by simp only [Fintype.card_fin, le_refl]) hcount rankS rankQ
    (fun j o => allocatedTaggedRankBlock_card inactive j spatial (kernel j) (block j)
      (allocatedCongruenceOutputEmbedding inactive j o))
    (fun j o => allocatedTaggedRankBlock_disjoint inactive j spatial (kernel j) (block j)
      (allocatedCongruenceOutputEmbedding inactive j o))
    hC hlarge (by simpa only [Fintype.card_fin] using hL)
  have heq : allocatedCongruenceModulusBad inactive noise r projection spatial kernel block C (p ^ a) =
      scalarCoefficientBad (fun j : Fin m => j.val) rankS rankQ C (p ^ a) := by
    funext x
    exact propext (allocatedCongruenceModulusBad_iff_scalarCoefficientBad
      inactive noise r projection spatial kernel block C (p ^ a) x)
  rw [heq]
  exact uniform_eventProbability_le_instances _ _ _ _ _ h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical
open FiniteProbabilityWeights

private theorem mixed_uniform_eventProbability_le_instances (Y : Type*) (f g : Fintype Y)
    [Nonempty Y] (F : Y → Prop) (r : ℝ)
    (h : @eventProbability Y f (@uniform Y f _) F ≤ r) :
    @eventProbability Y g (@uniform Y g _) F ≤ r := by
  cases Subsingleton.elim f g
  exact h

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} {L : ℕ}
    [Fintype G] [Fintype X] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
    [∀ a, Fintype (B a)]

noncomputable local instance badProductSmoothIndexFintype (inactive : LayerSamplerAxis I n → Prop) :
    Fintype (AllocatedSmoothRankCoefficientIndex X inactive L) := inferInstance
noncomputable local instance badProductDeckIndexFintype :
    Fintype (AllocatedDeckRankCoefficientIndex E L) := inferInstance
noncomputable local instance badProductDeckIndexDecidableEq :
    DecidableEq (AllocatedDeckRankCoefficientIndex E L) := Classical.decEq _
noncomputable local instance badProductCongruenceIndexFintype (inactive : LayerSamplerAxis I n → Prop) :
    Fintype (AllocatedCongruenceCoefficientIndex X E inactive L) := inferInstance
noncomputable local instance badProductCongruenceIndexDecidableEq (inactive : LayerSamplerAxis I n → Prop) :
    DecidableEq (AllocatedCongruenceCoefficientIndex X E inactive L) := Classical.decEq _

variable (inactive : LayerSamplerAxis I n → Prop)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (r : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, b.val⟩)

def allocatedMixedModulusBad (C : ℝ) (M : ℕ) [NeZero M]
    (x : (AllocatedSmoothRankCoefficientIndex X inactive L ⊕
      AllocatedDeckRankCoefficientIndex E L) → ZMod M) : Prop :=
  allocatedCongruenceModulusBad inactive noise r projection spatial kernel block C M
    (allocatedMixedCoefficientEquiv inactive L (ZMod M) x)

theorem allocatedMixedModulusBad_probability {p a D : ℕ} [NeZero p]
    (hm : 0 < m) (hp : p.Prime) (ha : 0 < a)
    (hD : Fintype.card X + ∑ j : Fin m, (Fintype.card (E j) + n j) ≤ D)
    {C : ℝ} (hC : 0 ≤ C)
    (hlarge : modularCoefficientPrimeThreshold m ≤ p ^ a)
    (hL : ⌈2 * (C + D + 10) / modularRankSmallBallExponent m⌉₊ ≤ L) :
    (uniform ((AllocatedSmoothRankCoefficientIndex X inactive L ⊕
      AllocatedDeckRankCoefficientIndex E L) → ZMod (p ^ a))).eventProbability
        (allocatedMixedModulusBad inactive noise r projection spatial kernel block C (p ^ a)) ≤
      1 / ((p ^ a : ℕ) : ℝ) ^ 10 := by
  have he := allocatedMixedCoefficient_uniform_event (X := X) (E := E) inactive L (p ^ a)
    (allocatedCongruenceModulusBad inactive noise r projection spatial kernel block C (p ^ a))
  have hs := allocatedCongruenceModulusBad_probability inactive noise r projection spatial kernel block
    hm hp ha hD hC hlarge hL
  have hb := he.le.trans (mixed_uniform_eventProbability_le_instances _ _ _ _ _ hs)
  exact mixed_uniform_eventProbability_le_instances _ _ _ _ _ hb

theorem allocatedMixedRankBad_eq {N : ℕ} [NeZero N]
    (P : Finset ℕ) [∀ p : P, NeZero p.val] (C : ℝ) (p a : ℕ)
    (x : AllocatedSmoothRankCoefficientIndex X inactive L → ℤ)
    (deck : AllocatedDeckRankCoefficientIndex E L → ZMod N) :
    mixedSmoothUniformResiduePrimeBad P
      (fun p a => allocatedMixedModulusBad inactive noise r projection spatial kernel block C (p.val ^ a))
      p a (x,deck) =
    allocatedCongruenceRankBad inactive noise r projection spatial kernel block P C p a
      (allocatedMixedSelectedValues inactive x deck) := by
  unfold mixedSmoothUniformResiduePrimeBad allocatedCongruenceRankBad smoothResiduePrimeBad
  simp only [allocatedMixedModulusBad, allocatedMixedCoefficientEquiv_cast]

theorem allocatedMixedRank_primePower_event {N D : ℕ} [NeZero N]
    (hm : 0 < m)
    (center width : AllocatedSmoothRankCoefficientIndex X inactive L → ℝ)
    (hwidth : ∀ j, 0 < width j) (hZ : 0 < shiftedSmoothProductMass center width)
    (P : Finset ℕ) (A : ℕ → ℕ) [∀ p : P, NeZero p.val]
    (hprime : ∀ p ∈ P, p.Prime) (hcover : ∀ p ∈ P, p ^ A p ∣ N)
    (hpositive : ∀ p ∈ P, 0 < A p)
    (hD : Fintype.card X + ∑ j : Fin m, (Fintype.card (E j) + n j) ≤ D)
    {C : ℝ} (hC : 0 ≤ C)
    (hL : ⌈2 * (C + D + 10) / modularRankSmallBallExponent m⌉₊ ≤ L)
    (hthreshold : ∀ p ∈ P, modularCoefficientPrimeThreshold m ≤ p ^ A p)
    (hlarge : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) *
      (∏ p : P, p.val ^ A p.val) ≤ width j) :
    ((shiftedSmoothProductFiniteWeights center width hwidth hZ).prod
      (uniform (AllocatedDeckRankCoefficientIndex E L → ZMod N))).eventProbability
      (fun x => ∀ p : P, allocatedCongruenceModulusBad inactive noise r projection spatial kernel block
        C (p.val ^ A p.val) (fun j =>
          (allocatedMixedSelectedValues inactive x.1.val x.2 j : ZMod (p.val ^ A p.val)))) ≤
      1 / ((∏ p : P, p.val ^ A p.val : ℕ) : ℝ) ^ 10 +
        ∑ j, 16 * (probabilityProfileLipschitz : ℝ) *
          (∏ p : P, p.val ^ A p.val) / width j := by
  have h := mixedSmoothUniform_primePower_event (N := N) center width hwidth hZ P A
    hprime hcover
    (fun p => allocatedMixedModulusBad inactive noise r projection spatial kernel block C (p.val ^ A p.val))
    (fun p => by
      have ht := allocatedMixedModulusBad_probability inactive noise r projection spatial kernel block
        hm (hprime p p.property) (hpositive p p.property) hD hC (hthreshold p p.property) hL
      exact mixed_uniform_eventProbability_le_instances _ _ _ _ _ ht)
    hlarge
  simpa only [allocatedMixedModulusBad, allocatedMixedCoefficientEquiv_cast] using h

theorem allocatedMixedRank_bad_product_probability {N D Q R : ℕ} [NeZero N]
    (hm : 0 < m)
    (center width : AllocatedSmoothRankCoefficientIndex X inactive L → ℝ)
    (hwidth : ∀ j, 0 < width j) (hZ : 0 < shiftedSmoothProductMass center width)
    (P : Finset ℕ) (A : ℕ → ℕ) [∀ p : P, NeZero p.val]
    (hprime : ∀ p ∈ P, p.Prime) (hcover : ∀ p ∈ P, p ^ A p ∣ N)
    (hQ : 1 ≤ Q) (hR : 0 < R) (hdepth : ∀ p ∈ P, p ^ A p ≤ Q)
    (hD : Fintype.card X + ∑ j : Fin m, (Fintype.card (E j) + n j) ≤ D)
    {C : ℝ} (hC : 0 ≤ C)
    (hL : ⌈2 * (C + D + 10) / modularRankSmallBallExponent m⌉₊ ≤ L)
    (hlarge : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) * (max Q (R ^ 2) : ℕ) ≤ width j)
    {η : ℝ} (hη : 0 ≤ η)
    (herror : (∑ j, 16 * (probabilityProfileLipschitz : ℝ) *
      (max Q (R ^ 2) : ℕ) / width j) ≤ η) :
    ((shiftedSmoothProductFiniteWeights center width hwidth hZ).prod
      (uniform (AllocatedDeckRankCoefficientIndex E L → ZMod N))).eventProbability
      (fun x => smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) * R <
        ∏ p ∈ P, p ^ largestTestedBadDepth A
          (fun p a x => allocatedCongruenceRankBad inactive noise r projection spatial kernel block P C
            p a (allocatedMixedSelectedValues inactive x.1.val x.2)) p x) ≤
      2 / (9 * (R : ℝ) ^ 9) + ((Q : ℝ) + (R : ℝ) ^ 2) * η := by
  have h := mixedSmoothUniform_badPrimeProduct_probability (N := N)
    center width hwidth hZ P A
    (fun p a => allocatedMixedModulusBad inactive noise r projection spatial kernel block C (p.val ^ a))
    hprime hcover (modularCoefficientPrimeThreshold_two_le m) hQ hR hdepth
    (fun p a ha _had hlarge => by
      have ht := allocatedMixedModulusBad_probability
        inactive noise r projection spatial kernel block hm (hprime p p.property) ha hD hC hlarge hL
      exact mixed_uniform_eventProbability_le_instances _ _ _ _ _ ht)
    hlarge hη herror
  simpa only [allocatedMixedRankBad_eq] using h

theorem exists_early_allocatedMixedRank_bad_product_cutoff {D : ℕ}
    (hm : 0 < m)
    (hD : Fintype.card X + ∑ j : Fin m, (Fintype.card (E j) + n j) ≤ D)
    {C : ℝ} (hC : 0 ≤ C)
    (hL : ⌈2 * (C + D + 10) / modularRankSmallBallExponent m⌉₊ ≤ L)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℕ, 0 < R ∧ ∀ (Q N : ℕ) [NeZero N]
      (P : Finset ℕ) (A : ℕ → ℕ) [∀ p : P, NeZero p.val]
      (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
      (r : ∀ j : Fin m,
        BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
      (projection : ∀ j, AllocatedDegreeActiveAxis inactive j →
        BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
      (center width : AllocatedSmoothRankCoefficientIndex X inactive L → ℝ)
      (hwidth : ∀ j, 0 < width j) (hZ : 0 < shiftedSmoothProductMass center width),
      1 ≤ Q → (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ^ A p ∣ N) →
      (∀ p ∈ P, p ^ A p ≤ Q) →
      (∀ j, 8 * (probabilityProfileLipschitz : ℝ) * (max Q (R ^ 2) : ℕ) ≤ width j) →
      (∑ j, 16 * (probabilityProfileLipschitz : ℝ) * (max Q (R ^ 2) : ℕ) / width j) ≤
        δ / (2 * ((Q : ℝ) + (R : ℝ) ^ 2)) →
      ((shiftedSmoothProductFiniteWeights center width hwidth hZ).prod
        (uniform (AllocatedDeckRankCoefficientIndex E L → ZMod N))).eventProbability
        (fun x => smallPrimePowerCorrection (modularCoefficientPrimeThreshold m) * R <
          ∏ p ∈ P, p ^ largestTestedBadDepth A
            (fun p a x => allocatedCongruenceRankBad inactive noise r projection spatial kernel block P C
              p a (allocatedMixedSelectedValues inactive x.1.val x.2)) p x) ≤ δ := by
  obtain ⟨R, hR, hradius⟩ := exists_early_badPrime_radius hδ
  refine ⟨R, hR, ?_⟩
  intro Q N _ P A _ noise r projection center width hwidth hZ hQ hprime hcover hdepth hlarge herror
  exact (allocatedMixedRank_bad_product_probability inactive noise r projection spatial kernel block
    hm center width hwidth hZ P A hprime hcover hQ hR hdepth hD hC hL hlarge
    (hradius Q hQ).1.le herror).trans (hradius Q hQ).2

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedModularRankIntegerDecay
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*}
    [Fintype G] [∀ j, Fintype (I j)] [∀ a, Fintype (B a)]
    {N L : ℕ}

noncomputable def allocatedCongruenceIntegerPolynomial
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (base : X → ℤ)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (r : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (v : LayerSamplerVariables G I n B → ℤ) :
    AllocatedCongruenceRankOutput X E inactive j →
      MvPolynomial (LayerSamplerLongVariables inactive G B) ℤ
  | .inl x => conditionPolynomial (allocatedLongEmbedding inactive)
      (allocatedLongEmbedding inactive).injective v
      (C (base x.val) + spatialRankPolynomial (fun d => noise (d, x.val)))
  | .inr (.inl i) => conditionPolynomial (allocatedLongEmbedding inactive)
      (allocatedLongEmbedding inactive).injective v
      (modularBoundedCoefficientPolynomial (j.val + 1) (fun q => r j q i))
  | .inr (.inr a) => conditionPolynomial (allocatedLongEmbedding inactive)
      (allocatedLongEmbedding inactive).injective v
      (modularBoundedCoefficientPolynomial (j.val + 1)
        (projection (allocatedCongruenceIntegerEmbedding inactive j a)))

theorem allocatedCongruenceIntegerPolynomial_degree
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (base : X → ℤ)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (r : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (v : LayerSamplerVariables G I n B → ℤ)
    (o : AllocatedCongruenceRankOutput X E inactive j) :
    (allocatedCongruenceIntegerPolynomial inactive j base noise r projection v o).totalDegree ≤
      j.val + 1 := by
  rcases o with x | i | a
  · apply (conditionPolynomial_totalDegree_le _ _ _ _).trans
    apply (totalDegree_add _ _).trans
    apply max_le
    · rw [totalDegree_C]
      exact Nat.zero_le _
    · exact (spatialRankPolynomial_degree _).trans (by omega)
  · exact (conditionPolynomial_totalDegree_le _ _ _ _).trans
      (modularBoundedCoefficientPolynomial_degree _ _)
  · exact (conditionPolynomial_totalDegree_le _ _ _ _).trans
      (modularBoundedCoefficientPolynomial_degree _ _)

theorem allocatedCongruenceIntegerPolynomial_top_reduce
    (N : ℕ) (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (base : X → ℤ)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (r : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (v : LayerSamplerVariables G I n B → ℤ)
    (o : AllocatedCongruenceRankOutput X E inactive j) :
    (homogeneousComponent (j.val + 1)
      (allocatedCongruenceIntegerPolynomial inactive j base noise r projection v o)).map
        (Int.castRingHom (ZMod N)) =
      allocatedOriginalTaggedTop inactive j (fun q => (noise q : ZMod N))
        (fun j q i => (r j q i : ZMod N)) (fun a q => (projection a q : ZMod N))
        (fun k => (v k : ZMod N)) (allocatedCongruenceOutputEmbedding inactive j o) := by
  rw [← homogeneousComponent_map_ringHom]
  rcases o with x | i | a
  · have hx : j.val + 1 = 1 := by simp only [x.property, zero_add]
    simp only [allocatedCongruenceIntegerPolynomial, conditionPolynomial_map,
      allocatedCongruenceOutputEmbedding_spatial, allocatedOriginalTaggedTop, hx,
      map_add, map_C, Int.coe_castRingHom]
    have hs : (spatialRankPolynomial (fun d => noise (d, x.val))).map
        (Int.castRingHom (ZMod N)) =
        spatialRankPolynomial (fun d => (noise (d, x.val) : ZMod N)) := by
      simp only [spatialRankPolynomial, map_sum, MvPolynomial.map_monomial,
        Int.coe_castRingHom]
    rw [hs]
    simp only [conditionPolynomial, map_add, polynomialTranslate_C, killCompl_C]
    have hc : homogeneousComponent 1 (C (base x.val : ZMod N) :
        MvPolynomial (LayerSamplerLongVariables inactive G B) (ZMod N)) = 0 :=
      homogeneousComponent_eq_zero _ _ (by rw [totalDegree_C]; exact zero_lt_one)
    rw [hc, zero_add]
  · simp only [allocatedCongruenceIntegerPolynomial, conditionPolynomial_map,
      allocatedCongruenceOutputEmbedding_deck, allocatedOriginalTaggedTop,
      modularDeckPolynomial, ← modularBoundedCoefficientPolynomial_map,
      Int.coe_castRingHom]
  · simp only [allocatedCongruenceIntegerPolynomial, conditionPolynomial_map,
      allocatedCongruenceOutputEmbedding_integer, allocatedOriginalTaggedTop,
      ← modularBoundedCoefficientPolynomial_map, Int.coe_castRingHom,
      allocatedCongruenceIntegerEmbedding]
    rfl

theorem allocatedCongruenceIntegerPolynomial_top_eq_actual_rank
    (N : ℕ) (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (base : X → ℤ)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (r : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (spatial : Fin L ↪ G) (kernel : Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩)
    (v : LayerSamplerVariables G I n B → ℤ)
    (o : AllocatedCongruenceRankOutput X E inactive j) :
    (homogeneousComponent (j.val + 1)
      (allocatedCongruenceIntegerPolynomial inactive j base noise r projection v o)).map
        (Int.castRingHom (ZMod N)) =
      allocatedCongruenceRankPolynomial inactive j (fun q => (noise q : ZMod N))
        (fun j q i => (r j q i : ZMod N)) (fun a q => (projection a q : ZMod N))
        spatial kernel block
        (fun z => allocatedSelectedRankCoefficients inactive j (fun q => (noise q : ZMod N))
          (fun j q i => (r j q i : ZMod N)) (fun a q => (projection a q : ZMod N))
          spatial kernel block (allocatedCongruenceOutputEmbedding inactive j z))
        (fun k => (v k : ZMod N)) o := by
  rw [allocatedCongruenceRankPolynomial_original]
  exact allocatedCongruenceIntegerPolynomial_top_reduce N inactive j base noise r projection v o

theorem allocatedCongruenceIntegerPolynomial_spatial_eval
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (base : X → ℤ)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (r : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (v : LayerSamplerVariables G I n B → ℤ)
    (y : LayerSamplerLongVariables inactive G B → ℤ) (x : SpatialDegreeOutput X j) :
    MvPolynomial.eval y
      (allocatedCongruenceIntegerPolynomial inactive j base noise r projection v (.inl x)) =
      BooleanCubeKernel.jointIntegerPhysicalSite
        (Function.extend (allocatedLongEmbedding inactive) y v) (base, noise) x.val := by
  rw [allocatedCongruenceIntegerPolynomial, eval_conditionPolynomial]
  exact spatialRankPolynomial_actual_eval base noise x.val _

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} {L : ℕ}
    [Fintype G] [Fintype X] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
    [∀ a, Fintype (B a)]

variable (inactive : LayerSamplerAxis I n → Prop)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (r : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩)

noncomputable def allocatedCongruenceIntegerSelectedCoefficients :
    AllocatedCongruenceScalarIndex X E inactive L → ℤ
  | ⟨_j, .inl x, l⟩ => noise (spatialKernelRankSlot spatial l, x.val)
  | ⟨j, .inr (.inl i), l⟩ => r j (kernelRankCoefficientSlot (layerSamplerDegree I n) (kernel j) l) i
  | ⟨j, .inr (.inr a), l⟩ => projection j (allocatedCongruenceIntegerEmbedding inactive j a)
      (canonicalPrincipalSubblockSlot (layerSamplerDegree I n)
        ⟨j, Sum.inr a.val⟩ (block j (allocatedCongruenceIntegerEmbedding inactive j a)) l)

local notation "selected" => allocatedCongruenceIntegerSelectedCoefficients
  inactive noise r projection spatial kernel block

omit [Fintype G] [Fintype X] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] [∀ a, Fintype (B a)] in

theorem allocatedCongruenceIntegerSelectedCoefficients_reduce (N : ℕ)
    (j : Fin m) (o : AllocatedCongruenceRankOutput X E inactive j) (l : Fin L) :
    (selected ⟨j, (o,l)⟩ : ZMod N) =
      allocatedSelectedRankCoefficients inactive j (fun q => (noise q : ZMod N))
        (fun j q i => (r j q i : ZMod N)) (fun a q => (projection j a q : ZMod N))
        spatial (kernel j) (block j) (allocatedCongruenceOutputEmbedding inactive j o) l := by
  rcases o with x | i | a <;> rfl

theorem allocatedCongruenceIntegerPolynomial_rank_probability
    (p a : ℕ) [NeZero p] (base : X → ℤ)
    (v : LayerSamplerVariables G I n B → ℤ) (j : Fin m)
    (w : AllocatedCongruenceRankOutput X E inactive j → ZMod (p ^ a)) :
    integerPolynomialRankProbability p a j.val
      (allocatedCongruenceIntegerPolynomial inactive j base noise r (projection j) v) w =
    allocatedCongruenceRankFailureProbability inactive j (fun q => (noise q : ZMod (p ^ a)))
      (fun j q i => (r j q i : ZMod (p ^ a)))
      (fun b q => (projection j b q : ZMod (p ^ a))) spatial (kernel j) (block j)
      (fun o l => (selected ⟨j,(o,l)⟩ : ZMod (p ^ a))) (fun k => (v k : ZMod (p ^ a))) w := by
  unfold integerPolynomialRankProbability allocatedCongruenceRankFailureProbability
  simp only [allocatedCongruenceIntegerSelectedCoefficients_reduce,
    allocatedCongruenceIntegerPolynomial_top_eq_actual_rank
      (p ^ a) inactive j base noise r (projection j) spatial (kernel j) (block j)]
  simp only [polynomialCharacterRow, smul_eq_C_mul]

theorem allocatedCongruenceIntegerPolynomial_rank_of_good
    (P : Finset ℕ) [∀ p : P, NeZero p.val] (C : ℝ) (p : P) (a : ℕ)
    (hgood : ¬ allocatedCongruenceRankBad inactive noise r projection spatial kernel block
      P C p.val a selected)
    (base : X → ℤ) (v : LayerSamplerVariables G I n B → ℤ) (j : Fin m)
    (w : AllocatedCongruenceRankOutput X E inactive j → ZMod (p.val ^ a))
    (hw : ∃ o, IsUnit (w o)) :
    integerPolynomialRankProbability p.val a j.val
      (allocatedCongruenceIntegerPolynomial inactive j base noise r (projection j) v) w ≤
      (p.val : ℝ) ^ (-C * a) := by
  rw [allocatedCongruenceIntegerPolynomial_rank_probability inactive noise r projection spatial kernel block]
  have h := allocatedCongruenceRankBad_good inactive noise r projection spatial kernel block
    P C p a selected hgood (fun k => (v k : ZMod (p.val ^ a))) j w hw
  calc
    _ ≤ ((p.val ^ a : ℕ) : ℝ) ^ (-C) := h
    _ = (p.val : ℝ) ^ (-C * a) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg p.val)]
      congr 1
      ring

theorem allocatedCongruence_crt_characteristic_decay
    (hm : 0 < m) (P : Finset ℕ) [∀ p : P, NeZero p.val]
    (A b e : ℕ → ℕ) (hp : ∀ p ∈ P, p.Prime) (C : ℝ) (hC : 0 ≤ C)
    (hgood : ∀ (p : P) (a : ℕ), b p.val < a → a ≤ A p.val →
      ¬ allocatedCongruenceRankBad inactive noise r projection spatial kernel block
        P C p.val a selected)
    (base : X → ℤ) (v : LayerSamplerVariables G I n B → ℤ)
    (origin : ∀ p : P, LayerSamplerLongVariables inactive G B → ZMod (p.val ^ A p.val))
    (χ : AddChar (∀ j, AllocatedCongruenceRankOutput X E inactive j →
      ZMod (∏ p : P, p.val ^ A p.val)) ℂ) :
    letI : DecidableEq P := Classical.decEq _
    ‖finiteImageCharacteristic (crtPrimePowerPolynomialLaw (V := LayerSamplerLongVariables inactive G B)
        (fun p : P => p.val) (fun p : P => A p.val))
      (crtPrimePowerPolynomialMap (fun p : P => p.val) (fun p : P => A p.val)
        (fun p : P => e p.val)
        (primePower_crt_coprime (fun p : P => p.val) (fun p : P => A p.val)
          (fun p => hp p.val p.property) Subtype.val_injective)
        (fun j => allocatedCongruenceIntegerPolynomial inactive j base noise r (projection j) v)
        origin) χ‖ ≤
      crtPolynomialCharge (fun p : P => p.val) (fun p : P => b p.val)
        (fun p : P => e p.val) m C * (orderOf χ : ℝ) ^ (-modularRankDecayExponent m C) := by
  let : DecidableEq P := Classical.decEq _
  apply crt_integer_polynomial_characteristic_decay hm
    (fun p : P => p.val) (fun p : P => A p.val) (fun p : P => b p.val)
    (fun p : P => e p.val) (fun p => hp p.val p.property) Subtype.val_injective C hC
  · exact fun j o => allocatedCongruenceIntegerPolynomial_degree inactive j base noise r (projection j) v o
  · intro p a ha hA j w hw
    exact allocatedCongruenceIntegerPolynomial_rank_of_good inactive noise r projection spatial kernel block
      P C p a (hgood p a ha hA) base v j w hw

theorem allocatedCongruence_largest_bad_depth_good
    (P : Finset ℕ) [∀ p : P, NeZero p.val] (A : ℕ → ℕ) (C : ℝ)
    (p : P) (a : ℕ)
    (ha : largestTestedBadDepth A
      (allocatedCongruenceRankBad inactive noise r projection spatial kernel block P C)
      p.val selected < a) (hA : a ≤ A p.val) :
    ¬ allocatedCongruenceRankBad inactive noise r projection spatial kernel block
      P C p.val a selected :=
  largestTestedBadDepth_not_bad A _ p.val selected ha hA

noncomputable def allocatedCongruenceBadDepth
    (P : Finset ℕ) [∀ p : P, NeZero p.val] (A : ℕ → ℕ) (C : ℝ) : ℕ → ℕ :=
  fun p => largestTestedBadDepth A
    (allocatedCongruenceRankBad inactive noise r projection spatial kernel block P C) p selected

theorem allocatedCongruence_crt_decay_of_bad_product
    (hm : 0 < m) (P : Finset ℕ) [∀ p : P, NeZero p.val]
    (A e : ℕ → ℕ) (hp : ∀ p ∈ P, p.Prime) (C : ℝ) (hC : 0 ≤ C) (R : ℕ)
    (hbad : (∏ p : P, p.val ^ allocatedCongruenceBadDepth
      inactive noise r projection spatial kernel block P A C p.val) ≤ R)
    (base : X → ℤ) (v : LayerSamplerVariables G I n B → ℤ)
    (origin : ∀ p : P, LayerSamplerLongVariables inactive G B → ZMod (p.val ^ A p.val))
    (χ : AddChar (∀ j, AllocatedCongruenceRankOutput X E inactive j →
      ZMod (∏ p : P, p.val ^ A p.val)) ℂ) :
    letI : DecidableEq P := Classical.decEq _
    ‖finiteImageCharacteristic (crtPrimePowerPolynomialLaw (V := LayerSamplerLongVariables inactive G B)
        (fun p : P => p.val) (fun p : P => A p.val))
      (crtPrimePowerPolynomialMap (fun p : P => p.val) (fun p : P => A p.val)
        (fun p : P => e p.val)
        (primePower_crt_coprime (fun p : P => p.val) (fun p : P => A p.val)
          (fun p => hp p.val p.property) Subtype.val_injective)
        (fun j => allocatedCongruenceIntegerPolynomial inactive j base noise r (projection j) v)
        origin) χ‖ ≤
      ((R * ∏ p : P, p.val ^ e p.val : ℕ) : ℝ) ^
        (modularRankDecayExponent m C * modularRankChargeFactor m) *
        (orderOf χ : ℝ) ^ (-modularRankDecayExponent m C) := by
  let : DecidableEq P := Classical.decEq _
  let b := allocatedCongruenceBadDepth inactive noise r projection spatial kernel block P A C
  have h := allocatedCongruence_crt_characteristic_decay inactive noise r projection spatial kernel block
    hm P A b e hp C hC (fun p a ha hA =>
      allocatedCongruence_largest_bad_depth_good inactive noise r projection spatial kernel block
        P A C p a ha hA) base v origin χ
  exact h.trans (mul_le_mul_of_nonneg_right
    (crtPolynomialCharge_le_of_bad_product (fun p : P => p.val) (fun p : P => b p.val)
      (fun p : P => e p.val) m hC hbad) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Dynamics.PreparedEarlyStructuralPowerBudget
noncomputable section
namespace OAI

section

namespace Erdos3

open VectorPolynomial

def preparationCoordinateCap (s D T : ℕ) : ℕ := D * (T + 1) ^ s + D + T + 1

noncomputable def preparationModulusCap (s M R : ℕ) (p : ℝ) : ℕ :=
  R * preparationHeight p s ^ M

noncomputable def preparationOscillationCap (s n R : ℕ) (p : ℝ) : ℕ :=
  (s + 1) * (n + 1) ^ s * R * n * s * preparationHeight p s

noncomputable def preparationShrink (s n M R : ℕ) (p δ : ℝ) : ℝ :=
  4 * preparationModulusCap s M R p /
    min 1 (δ / (preparationOscillationCap s n R p + 1))

theorem preparationShrink_one_le (s n M : ℕ) {R : ℕ} {p δ : ℝ}
    (hR : 1 ≤ R) (hp : 0 ≤ p) (hδ : 0 < δ) :
    1 ≤ preparationShrink s n M R p δ := by
  have hheight := preparationHeight_pos hp s
  have hQ : 1 ≤ preparationModulusCap s M R p := by
    exact Nat.mul_pos hR (pow_pos hheight M)
  have hρ : 0 < min 1 (δ / (preparationOscillationCap s n R p + 1)) := by positivity
  apply (le_div_iff₀ hρ).mpr
  have hQreal : (1 : ℝ) ≤ preparationModulusCap s M R p := by exact_mod_cast hQ
  have hρle := min_le_left (1 : ℝ) (δ / (preparationOscillationCap s n R p + 1))
  nlinarith

theorem preparationCoordinateCap_bounds {I J : Type} {s D t T : ℕ}
    {L : RankPreparationFamily I J s} (h : L.Sized D t) (ht : t ≤ T) (i : Fin s) :
    Fintype.card (L i).Coord ≤ preparationCoordinateCap s D T ∧
      Fintype.card (L i).Column ≤ preparationCoordinateCap s D T ∧
      Fintype.card (L i).Row + 1 ≤ preparationCoordinateCap s D T := by
  obtain ⟨hc, hb, hr⟩ := h.uniform ht i
  dsimp only [preparationCoordinateCap]
  omega

theorem preparation_section_bound {I J : Type} {s M R : ℕ} {p : ℝ}
    (L : RankPreparationFamily I J s) (i : Fin s) (hp : 0 ≤ p)
    (hM : (M : ℝ) ≤ p) (hR : (R : ℝ) ≤ Real.exp p)
    (hcoords : Fintype.card (L i).Coord ≤ M)
    (hcols : Fintype.card (L i).Column ≤ M) (hrows : Fintype.card (L i).Row + 1 ≤ M) :
    let He := rankCutDirectionHeight (Fintype.card (L i).Coord)
      (Fintype.card (L i).Column) (Fintype.card (L i).Row)
      (preparationHeight p (s - 1 - i.val)) R
    He ≤ preparationHeight p ((s - 1 - i.val) + 1) ∧ He ≤ preparationHeight p s := by
  intro He
  have he : He ≤ preparationHeight p ((s - 1 - i.val) + 1) :=
    rankCutDirectionHeight_le_preparationHeight _ _ _ _ _ _ hp
      ((Nat.cast_le.mpr hcoords).trans hM) ((Nat.cast_le.mpr hcols).trans hM)
      (by exact_mod_cast (Nat.cast_le.mpr hrows).trans hM) le_rfl hR
  exact ⟨he, he.trans (preparationHeight_mono hp (by omega))⟩

theorem preparation_step_caps (s n M R h He c : ℕ) {p δ : ℝ}
    (hp : 0 ≤ p) (hδ : 0 < δ) (hh : h + 1 ≤ s)
    (he : He ≤ preparationHeight p s) (hc : c ≤ M) :
    let K := (((h + 1 : ℕ) : ℝ) + 1) * ((n : ℝ) + 1) ^ (h + 1) * R * n * ((h + 1 : ℕ) : ℝ) * He
    let ρ := min 1 (δ / (K + 1))
    let ρ₀ := min 1 (δ / (preparationOscillationCap s n R p + 1))
    R * He ^ c ≤ preparationModulusCap s M R p ∧ 0 < ρ₀ ∧ ρ₀ ≤ ρ := by
  intro K ρ ρ₀
  have hheight := preparationHeight_pos hp s
  have hq : He ^ c ≤ preparationHeight p s ^ M :=
    (Nat.pow_le_pow_left he c).trans (Nat.pow_le_pow_right hheight hc)
  have hKnat : (h + 1 + 1) * (n + 1) ^ (h + 1) * R * n * (h + 1) * He ≤
      preparationOscillationCap s n R p := by
    unfold preparationOscillationCap
    gcongr
  have hK : K ≤ preparationOscillationCap s n R p := by
    dsimp only [K]
    exact_mod_cast hKnat
  refine ⟨Nat.mul_le_mul_left R hq, by dsimp [ρ₀]; positivity, ?_⟩
  apply min_le_min_left 1
  exact div_le_div_of_nonneg_left hδ.le (by dsimp [K]; positivity) (by linarith)

theorem preparation_large_side {s n M R h He c : ℕ} {p δ N : ℝ}
    (hp : 0 ≤ p) (hδ : 0 < δ) (hh : h + 1 ≤ s)
    (he : He ≤ preparationHeight p s) (hc : c ≤ M)
    (hN : preparationShrink s n M R p δ ≤ N) :
    let K := (((h + 1 : ℕ) : ℝ) + 1) * ((n : ℝ) + 1) ^ (h + 1) * R * n * ((h + 1 : ℕ) : ℝ) * He
    4 * ((R * He ^ c : ℕ) : ℝ) ≤ min 1 (δ / (K + 1)) * N := by
  intro K
  obtain ⟨hq, hρ, hρle⟩ := preparation_step_caps s n M R h He c hp hδ hh he hc
  have hQ0 : 0 ≤ (4 : ℝ) * preparationModulusCap s M R p := by positivity
  have hN0 : 0 ≤ N := (div_nonneg hQ0 hρ.le).trans hN
  have hl := (div_le_iff₀ hρ).mp hN
  have hqr : ((R * He ^ c : ℕ) : ℝ) ≤ preparationModulusCap s M R p := Nat.cast_le.mpr hq
  have hm := mul_le_mul_of_nonneg_right hρle hN0
  nlinarith

theorem preparation_side_loss {s n M R h He c q len : ℕ} {p δ N : ℝ}
    (hp : 0 ≤ p) (hδ : 0 < δ) (hh : h + 1 ≤ s)
    (he : He ≤ preparationHeight p s) (hc : c ≤ M) (hq : q ≤ R * He ^ c)
    (hN : 0 ≤ N)
    (hlen : min 1 (δ / ((((h + 1 : ℕ) : ℝ) + 1) * ((n : ℝ) + 1) ^ (h + 1) *
      R * n * ((h + 1 : ℕ) : ℝ) * He + 1)) * N ≤ 4 * q * len) :
    N ≤ preparationShrink s n M R p δ * len := by
  obtain ⟨hQ, hρ, hρle⟩ := preparation_step_caps s n M R h He c hp hδ hh he hc
  have hm := mul_le_mul_of_nonneg_right hρle hN
  have hqr : (q : ℝ) ≤ preparationModulusCap s M R p := Nat.cast_le.mpr (hq.trans hQ)
  have hlen0 : (0 : ℝ) ≤ len := Nat.cast_nonneg _
  have hb : min 1 (δ / (preparationOscillationCap s n R p + 1)) * N ≤
      (4 * preparationModulusCap s M R p) * len := by nlinarith
  dsimp only [preparationShrink]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hρ).mpr
  nlinarith

end Erdos3

end

section

namespace Erdos3

private theorem preparationCoordinateCap_real_bound {s m D : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hm : m ≤ s) (hD : (D : ℝ) ≤ p) :
    (preparationCoordinateCap m D (m * D) : ℝ) ≤
      p * ((s : ℝ) * p + 1) ^ s + p + (s : ℝ) * p + 1 := by
  have hT : (m : ℝ) * D ≤ (s : ℝ) * p :=
    mul_le_mul (Nat.cast_le.mpr hm) hD (Nat.cast_nonneg D) (Nat.cast_nonneg s)
  have hpowers : ((m : ℝ) * D + 1) ^ m ≤ ((s : ℝ) * p + 1) ^ s :=
    (pow_le_pow_left₀ (by positivity) (add_le_add hT le_rfl) m).trans
      (pow_le_pow_right₀ (by nlinarith [mul_nonneg (Nat.cast_nonneg s) hp]) hm)
  have hmul := mul_le_mul hD hpowers (by positivity : 0 ≤ ((m : ℝ) * D + 1) ^ m) hp
  simp only [preparationCoordinateCap, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
  linarith

theorem exists_preparation_input_power_budget (s e : ℕ) :
    ∃ a E : ℕ, 2 ≤ a ∧ 2 ≤ E ∧ ∀ p : ℝ, 2 ≤ p →
      ∀ m D dim R : ℕ, m ≤ s → (D : ℝ) ≤ p → (dim : ℝ) ≤ p →
        (R : ℝ) ≤ Real.exp ((p + 2) ^ e) →
        let pPrep := (p + 2) ^ a
        let δ := Real.exp (-((p + 2) ^ e))
        let T := m * D
        let M := preparationCoordinateCap m D T
        0 ≤ pPrep ∧ (M : ℝ) ≤ pPrep ∧ (m : ℝ) ≤ pPrep ∧ (dim : ℝ) ≤ pPrep ∧
          (T : ℝ) + 1 ≤ pPrep ∧ 0 < δ ∧
          (δ / ((T : ℝ) * M + 1))⁻¹ ≤ Real.exp pPrep ∧
          (R : ℝ) ≤ Real.exp pPrep ∧
          (pPrep + 2) ^ (budgetDepthExponent 38 m + 7) ≤ (p + 2) ^ E := by
  let Mpoly : Polynomial ℕ :=
    Polynomial.X * (Polynomial.C s * Polynomial.X + 1) ^ s + Polynomial.X +
      Polynomial.C s * Polynomial.X + 1
  let Q : Polynomial ℕ := (Polynomial.X + 2) ^ e +
    (Polynomial.C s * Polynomial.X) * Mpoly + Mpoly +
      Polynomial.C s * Polynomial.X + Polynomial.X + Polynomial.C s + 2
  obtain ⟨a, ha, hbound⟩ := exists_natPolynomial_fixed_power_budget Q
  let E := (a + 2) * (budgetDepthExponent 38 s + 7)
  refine ⟨a, E, ha, by dsimp [E]; nlinarith [preparationExponent_pos s], ?_⟩
  intro p hp m D dim R hm hD hdim hR
  dsimp only
  have hp0 : 0 ≤ p := by linarith
  let Mup := p * ((s : ℝ) * p + 1) ^ s + p + (s : ℝ) * p + 1
  let T := m * D
  let M := preparationCoordinateCap m D T
  let δ := Real.exp (-((p + 2) ^ e))
  let pPrep := (p + 2) ^ a
  have hMup : 0 ≤ Mup := by dsimp [Mup]; positivity
  have hTup : 0 ≤ (s : ℝ) * p := mul_nonneg (Nat.cast_nonneg s) hp0
  have hprod0 : 0 ≤ (s : ℝ) * p * Mup := mul_nonneg hTup hMup
  have hpow0 : 0 ≤ (p + 2) ^ e := by positivity
  have hbudget : (p + 2) ^ e + (s : ℝ) * p * Mup + Mup + (s : ℝ) * p + p + s + 2 ≤ pPrep := by
    simpa [Q, Mpoly, Mup, pPrep, Polynomial.eval₂_pow] using hbound p hp0
  have hM : (M : ℝ) ≤ Mup := preparationCoordinateCap_real_bound hp0 hm hD
  have hT : (T : ℝ) ≤ (s : ℝ) * p := by
    dsimp only [T]
    rw [Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.mpr hm) hD (Nat.cast_nonneg D) (Nat.cast_nonneg s)
  have hTM : (T : ℝ) * M ≤ (s : ℝ) * p * Mup :=
    mul_le_mul hT hM (Nat.cast_nonneg M) hTup
  have hpPrep : 0 ≤ pPrep := by dsimp [pPrep]; positivity
  have hApPrep : (p + 2) ^ e ≤ pPrep := by linarith
  have hshare : (δ / ((T : ℝ) * M + 1))⁻¹ ≤ Real.exp pPrep := by
    calc
      _ = ((T : ℝ) * M + 1) * Real.exp ((p + 2) ^ e) := by
        simp only [δ, div_eq_mul_inv, Real.exp_neg, mul_inv_rev, inv_inv]
      _ ≤ Real.exp ((T : ℝ) * M) * Real.exp ((p + 2) ^ e) :=
        mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_nonneg _)
      _ = Real.exp ((T : ℝ) * M + (p + 2) ^ e) := (Real.exp_add _ _).symm
      _ ≤ Real.exp pPrep := Real.exp_le_exp.mpr (by linarith)
  refine ⟨hpPrep, ?_, ?_, ?_, ?_, Real.exp_pos _, hshare,
    hR.trans (Real.exp_le_exp.mpr hApPrep), ?_⟩
  · exact hM.trans (by linarith)
  · have hmR : (m : ℝ) ≤ s := Nat.cast_le.mpr hm
    linarith
  · exact hdim.trans (by linarith)
  · linarith
  · have hdepth : budgetDepthExponent 38 m + 7 ≤ budgetDepthExponent 38 s + 7 :=
      Nat.add_le_add_right (preparationExponent_mono hm) 7
    exact (pow_le_pow_right₀ (by linarith : 1 ≤ pPrep + 2) hdepth).trans
      (shifted_power_budget_le hp0 a (budgetDepthExponent 38 s + 7))

end Erdos3

end

section

namespace Erdos3

open VectorPolynomial
open scoped BigOperators

private theorem early_preparationCoordinateCap_bound {s m D : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hm : m ≤ s) (hD : (D : ℝ) ≤ p) :
    (preparationCoordinateCap m D (m * D) : ℝ) ≤
      p * ((s : ℝ) * p + 1) ^ s + p + (s : ℝ) * p + 1 := by
  have hT : (m : ℝ) * D ≤ (s : ℝ) * p :=
    mul_le_mul (Nat.cast_le.mpr hm) hD (Nat.cast_nonneg D) (Nat.cast_nonneg s)
  have hpowers : ((m : ℝ) * D + 1) ^ m ≤ ((s : ℝ) * p + 1) ^ s :=
    (pow_le_pow_left₀ (by positivity) (add_le_add hT le_rfl) m).trans
      (pow_le_pow_right₀ (by nlinarith [mul_nonneg (Nat.cast_nonneg s) hp]) hm)
  have hmul := mul_le_mul hD hpowers (by positivity : 0 ≤ ((m : ℝ) * D + 1) ^ m) hp
  simp only [preparationCoordinateCap, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
  linarith

theorem exists_prepared_early_structural_power_budget (s paddingDepth : ℕ) :
    ∃ C : ℕ, 2 ≤ C ∧ ∀ p : ℝ, 2 ≤ p →
      ∀ m D nX : ℕ, m ≤ s → (D : ℝ) ≤ p → (nX : ℝ) ≤ p →
        let M := preparationCoordinateCap m D (m * D)
        let q := max m paddingDepth
        let Jalloc := modularInitialBlockCount q (nX + q * M)
        (M : ℝ) + Jalloc + enlargedPreparedCommonSamplerDimension q M Jalloc +
          allocatedUniformChartLog (M : ℝ) ≤ (p + 2) ^ C := by
  classical
  let K := max s paddingDepth
  let A : ℕ := ∑ r : Fin (K + 1),
    (2 ^ r.val * (2 ^ (2 * r.val) * r.val.factorial + 1) + 1)
  let B : ℕ := ∑ r : Fin (K + 1), ∑ j : Fin r.val, preparedCommonBlockCount r.val j
  let Mpoly : Polynomial ℕ :=
    Polynomial.X * (Polynomial.C s * Polynomial.X + 1) ^ s + Polynomial.X +
      Polynomial.C s * Polynomial.X + 1
  let Jpoly : Polynomial ℕ :=
    Polynomial.C A * (Polynomial.X + Polynomial.C K * Mpoly + 11)
  let P : Polynomial ℕ :=
    Mpoly + Jpoly +
      (Polynomial.C ((K + 1) * (K + 3)) + Mpoly * Polynomial.C K * Polynomial.C B +
        Mpoly + Polynomial.C K + 2 +
        (Polynomial.C (K + 2) + Mpoly * Polynomial.C K * Polynomial.C K) * Jpoly) +
      20 * (Mpoly + 1) ^ 3
  obtain ⟨C, hC, hbound⟩ := exists_natPolynomial_fixed_power_budget P
  refine ⟨C, hC, ?_⟩
  intro p hp m D nX hm hD hnX
  dsimp only
  let M := preparationCoordinateCap m D (m * D)
  let q := max m paddingDepth
  let Jalloc := modularInitialBlockCount q (nX + q * M)
  let Mup := p * ((s : ℝ) * p + 1) ^ s + p + (s : ℝ) * p + 1
  let Jup := (A : ℝ) * (p + (K : ℝ) * Mup + 11)
  have hp0 : 0 ≤ p := by linarith
  have hMup : 0 ≤ Mup := by dsimp [Mup]; positivity
  have hJup : 0 ≤ Jup := by dsimp [Jup]; positivity
  have hq : q ≤ K := max_le_max hm le_rfl
  have hqR : (q : ℝ) ≤ K := Nat.cast_le.mpr hq
  have hA : 2 ^ q * (2 ^ (2 * q) * q.factorial + 1) + 1 ≤ A := by
    exact Finset.single_le_sum
      (f := fun r : Fin (K + 1) =>
        2 ^ r.val * (2 ^ (2 * r.val) * r.val.factorial + 1) + 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨q, Nat.lt_succ_of_le hq⟩)
  have hB : (∑ j : Fin q, preparedCommonBlockCount q j) ≤ B := by
    exact Finset.single_le_sum
      (f := fun r : Fin (K + 1) => ∑ j : Fin r.val, preparedCommonBlockCount r.val j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨q, Nat.lt_succ_of_le hq⟩)
  have hM : (M : ℝ) ≤ Mup := early_preparationCoordinateCap_bound hp0 hm hD
  have hJnat : Jalloc ≤ A * (nX + q * M + 11) :=
    (modularInitialBlockCount_linear_bound q (nX + q * M)).trans
      (Nat.mul_le_mul_right _ hA)
  have hJ : (Jalloc : ℝ) ≤ Jup := by
    have hJreal : (Jalloc : ℝ) ≤ (A : ℝ) * ((nX : ℝ) + (q : ℝ) * M + 11) := by
      exact_mod_cast hJnat
    refine hJreal.trans ?_
    dsimp only [Jup]
    gcongr
  have hdim : (enlargedPreparedCommonSamplerDimension q M Jalloc : ℝ) ≤
      ((K : ℝ) + 1) * (K + 3) + Mup * K * B + Mup + K + 2 +
        (K + 2 + Mup * K * K) * Jup := by
    rw [enlargedPreparedCommonSamplerDimension_polynomial]
    simp only [preparedCommonSamplerDimension, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
      Nat.cast_ofNat]
    have hBR : ((∑ j : Fin q, preparedCommonBlockCount q j : ℕ) : ℝ) ≤ B :=
      Nat.cast_le.mpr hB
    gcongr
  have hchart : allocatedUniformChartLog (M : ℝ) ≤ 20 * (Mup + 1) ^ 3 := by
    unfold allocatedUniformChartLog
    gcongr
  have htotal : Mup + Jup +
      (((K : ℝ) + 1) * (K + 3) + Mup * K * B + Mup + K + 2 +
        (K + 2 + Mup * K * K) * Jup) + 20 * (Mup + 1) ^ 3 ≤ (p + 2) ^ C := by
    simpa [P, Mpoly, Jpoly, Mup, Jup, Polynomial.eval₂_pow,
      Nat.cast_add, Nat.cast_mul] using hbound p hp0
  exact (add_le_add (add_le_add (add_le_add hM hJ) hdim) hchart).trans htotal

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedModularRankAffineProbability
noncomputable section
namespace OAI

section

namespace Erdos3

theorem modularAffineSpatial_power_ratio_le {p : ℝ} (hp : 1 ≤ p)
    {v a : ℕ} (hva : 2 * v ≤ a) :
    p ^ v / p ^ a ≤ (p ^ a) ^ (-(1 : ℝ) / 2) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hexp : (v : ℝ) - a ≤ -(a : ℝ) / 2 := by
    have h : (2 : ℝ) * v ≤ a := by exact_mod_cast hva
    linarith
  calc
    p ^ v / p ^ a = p ^ ((v : ℝ) - (a : ℝ)) := by
      rw [Real.rpow_sub hp0, Real.rpow_natCast, Real.rpow_natCast]
    _ ≤ p ^ (-(a : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hp hexp
    _ = (p ^ a) ^ (-(1 : ℝ) / 2) := by
      rw [← Real.rpow_natCast_mul hp0.le]
      congr 1
      ring

theorem modularRankSmallBallExponent_le_half {m : ℕ} (hm : 2 ≤ m) :
    modularRankSmallBallExponent m ≤ (1 : ℝ) / 2 := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  calc
    modularRankSmallBallExponent m ≤ (2 : ℝ) ^ (-(1 : ℝ)) := by
      unfold modularRankSmallBallExponent
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      linarith
    _ = (1 : ℝ) / 2 := by norm_num

theorem modularAffineSpatial_sqrt_le_tag {q : ℝ} (hq : 1 ≤ q)
    {m : ℕ} (hm : 2 ≤ m) :
    q ^ (-(1 : ℝ) / 2) ≤ (m : ℝ) * q ^ (-modularRankSmallBallExponent m) := by
  have hp : q ^ (-(1 : ℝ) / 2) ≤ q ^ (-modularRankSmallBallExponent m) :=
    Real.rpow_le_rpow_of_exponent_le hq (by
      simpa only [neg_div] using neg_le_neg (modularRankSmallBallExponent_le_half hm))
  exact hp.trans (le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _)
    (by exact_mod_cast (show 1 ≤ m by omega)))

theorem modularAffineSpatial_gcd_cost_le_sqrt {stride p a : ℕ}
    (hstride : 0 < stride) (hp : p.Prime)
    (ha : 2 * stride.factorization p ≤ a) :
    (Nat.gcd ((stride : ZMod (p ^ a)).val) (p ^ a) : ℝ) /
        ((p ^ a : ℕ) : ℝ) ≤ ((p ^ a : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) := by
  rw [zmod_natCast_gcd_primePower_eq_pow_min_factorization hstride hp a,
    min_eq_left (show stride.factorization p ≤ a by omega)]
  push_cast
  exact modularAffineSpatial_power_ratio_le (by exact_mod_cast hp.one_lt.le) ha

theorem modularAffineSpatial_gcd_cost_le_tag {stride p a m : ℕ}
    (hstride : 0 < stride) (hp : p.Prime)
    (ha : 2 * stride.factorization p ≤ a) (hm : 2 ≤ m) :
    (Nat.gcd ((stride : ZMod (p ^ a)).val) (p ^ a) : ℝ) /
        ((p ^ a : ℕ) : ℝ) ≤
      (m : ℝ) * ((p ^ a : ℕ) : ℝ) ^ (-modularRankSmallBallExponent m) := by
  apply (modularAffineSpatial_gcd_cost_le_sqrt hstride hp ha).trans
  apply modularAffineSpatial_sqrt_le_tag _ hm
  exact_mod_cast (Nat.one_le_pow a p hp.pos)

end Erdos3

end

section

namespace Erdos3
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

theorem designatedPolynomial_affine_linearRow_zero_probability_le {A I : Type*}
    [Fintype A] [DecidableEq A] [Fintype I] [decI : DecidableEq I]
    (N : ℕ) [NeZero N] (S : A → Finset I) (selected : A → I)
    (hselected : ∀ i, selected i ∈ S i) (hcard : ∀ i, (S i).card = 1)
    (hdisjoint : Pairwise (fun i j => Disjoint (S i) (S j)))
    (Q : MvPolynomial I (ZMod N)) (offset multiplier : A → ZMod N)
    (u : Fin 0 → I → ZMod N) :
    (𝔼 c : A → ZMod N,
      if polynomialLinearRow (polynomialIterDifference 0
        (Q + ∑ i, (offset i + multiplier i * c i) • ∏ j ∈ S i, X j) u) = 0
        then (1 : ℝ) else 0) ≤
      ∏ i, (Nat.gcd (multiplier i).val N : ℝ) / N := by
  apply uniform_selected_row_zero_probability_le N _ selected
    (fun i => (polynomialIterDifference 0 Q u).coeff
      (Finsupp.single (selected i) 1) + offset i) multiplier
  intro c i
  have h := polynomialIterDifference_disjoint_designated_linearCoeff
    Finset.univ S (fun i => offset i + multiplier i * c i) Q 0 i
    (Finset.mem_univ _) (selected i) (hselected i) (hcard i)
    (fun _ _ _ _ hij => hdisjoint hij) u
  have he (d : DecidableEq I) : @Finset.erase I d (S i) (selected i) = ∅ := by
    let := d
    apply Finset.card_eq_zero.mp
    rw [Finset.card_erase_of_mem (hselected i), hcard]
  simpa only [polynomialLinearRow, squarefreePermanent, he, ite_true, mul_one,
    add_assoc, mul_comm] using h

theorem designatedPolynomial_expected_affine_linearRow_zero_le {A I : Type*}
    [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    (N : ℕ) [NeZero N] (S : A → Finset I)
    (hcard : ∀ i, (S i).card = 1)
    (hdisjoint : Pairwise (fun i j => Disjoint (S i) (S j)))
    (Q : MvPolynomial I (ZMod N)) (offset multiplier : A → ZMod N) :
    (𝔼 c : A → ZMod N, 𝔼 u : Fin 0 → I → ZMod N,
      if polynomialLinearRow (polynomialIterDifference 0
        (Q + ∑ i, (offset i + multiplier i * c i) • ∏ j ∈ S i, X j) u) = 0
        then (1 : ℝ) else 0) ≤
      ∏ i, (Nat.gcd (multiplier i).val N : ℝ) / N := by
  have hnonempty (i : A) : (S i).Nonempty :=
    Finset.card_pos.mp (by rw [hcard]; omega)
  choose selected hselected using hnonempty
  rw [Finset.expect_comm]
  calc
    _ ≤ 𝔼 _u : Fin 0 → I → ZMod N,
        ∏ i, (Nat.gcd (multiplier i).val N : ℝ) / N := by
      apply Finset.expect_le_expect
      intro u _
      exact designatedPolynomial_affine_linearRow_zero_probability_le N S selected
        hselected hcard hdisjoint Q offset multiplier u
    _ = _ := Fintype.expect_const _

theorem affineCoefficientArray_update {A B R : Type*} [DecidableEq B] [Semiring R]
    (offset : B → A → R) (multiplier : B → R) (c : B → A → R)
    (b₀ : B) (d : A → R) :
    (fun b i => offset b i + multiplier b * Function.update c b₀ d b i) =
      Function.update (fun b i => offset b i + multiplier b * c b i) b₀
        (fun i => offset b₀ i + multiplier b₀ * d i) := by
  funext b i
  by_cases hb : b = b₀
  · subst b
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hb]

theorem vectorDesignatedRankFailureProbability_affine_mean_le {A B I : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I] (N : ℕ) [NeZero N]
    (S : B → A → Finset I) (Q : B → MvPolynomial I (ZMod N))
    (w : B → ZMod N) (b₀ : B)
    (hcard : ∀ i, (S b₀ i).card = 1)
    (hdisjoint : Pairwise (fun i j => Disjoint (S b₀ i) (S b₀ j)))
    (offset : B → A → ZMod N) (multiplier : B → ZMod N) :
    (FiniteProbabilityWeights.uniform (B → A → ZMod N)).mean
      (fun c => vectorDesignatedRankFailureProbability N 0 S Q w
        (fun b i => offset b i + multiplier b * c b i)) ≤
      ((Nat.gcd (w b₀ * multiplier b₀).val N : ℝ) / N) ^ Fintype.card A := by
  have hconditional (c : B → A → ZMod N) :
      (𝔼 d : A → ZMod N, vectorDesignatedRankFailureProbability N 0 S Q w
        (fun b i => offset b i + multiplier b * Function.update c b₀ d b i)) ≤
        ((Nat.gcd (w b₀ * multiplier b₀).val N : ℝ) / N) ^ Fintype.card A := by
    simp_rw [affineCoefficientArray_update]
    unfold vectorDesignatedRankFailureProbability
    simp_rw [designatedVectorComponent_update_row, mul_add, ← mul_assoc]
    have h := designatedPolynomial_expected_affine_linearRow_zero_le N (S b₀)
      hcard hdisjoint
      ((∑ b ∈ Finset.univ.erase b₀, w b • designatedVectorComponent S Q
        (fun b i => offset b i + multiplier b * c b i) b) + w b₀ • Q b₀)
      (fun i => w b₀ * offset b₀ i) (fun _ => w b₀ * multiplier b₀)
    simpa only [Finset.prod_const, Finset.card_univ] using h
  rw [FiniteProbabilityWeights.uniform_mean,
    ← expect_uniform_coordinate_refresh b₀ (fun c : B → A → ZMod N =>
      vectorDesignatedRankFailureProbability N 0 S Q w
        (fun b i => offset b i + multiplier b * c b i))]
  calc
    _ ≤ 𝔼 _c : B → A → ZMod N,
        ((Nat.gcd (w b₀ * multiplier b₀).val N : ℝ) / N) ^ Fintype.card A :=
      Finset.expect_le_expect (fun c _ => hconditional c)
    _ = _ := Fintype.expect_const _

theorem vectorDesignatedRankFailureProbability_affine_mean_le_of_unit {A B I : Type*}
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I] (N : ℕ) [NeZero N]
    (S : B → A → Finset I) (Q : B → MvPolynomial I (ZMod N))
    (w : B → ZMod N) (b₀ : B) (hunit : IsUnit (w b₀))
    (hcard : ∀ i, (S b₀ i).card = 1)
    (hdisjoint : Pairwise (fun i j => Disjoint (S b₀ i) (S b₀ j)))
    (offset : B → A → ZMod N) (multiplier : B → ZMod N) :
    (FiniteProbabilityWeights.uniform (B → A → ZMod N)).mean
      (fun c => vectorDesignatedRankFailureProbability N 0 S Q w
        (fun b i => offset b i + multiplier b * c b i)) ≤
      ((Nat.gcd (multiplier b₀).val N : ℝ) / N) ^ Fintype.card A := by
  obtain ⟨unit, hunit⟩ := hunit
  have h := vectorDesignatedRankFailureProbability_affine_mean_le N S Q w b₀
    hcard hdisjoint offset multiplier
  rw [← hunit, zmod_gcd_unit_mul] at h
  exact h

end Erdos3

end

section

namespace Erdos3
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

noncomputable def affineSpatialCoefficients {A B R : Type*} [Semiring R]
    (spatial : B → Prop) (stride : B → ℕ) (offset : B → A → R)
    (c : B → A → R) : B → A → R :=
  fun b i => if spatial b then (stride b : R) * c b i + offset b i else c b i

theorem vectorDesignatedRankFailureProbability_affineSpatial_zero_mean_le
    {A B I : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I] {p a : ℕ} {stride : B → ℕ} [NeZero p]
    (hp : p.Prime) (ha : 0 < a) (spatial : B → Prop)
    (hstride : ∀ b, spatial b → 0 < stride b)
    (hdeep : ∀ b, spatial b → 2 * (stride b).factorization p ≤ a) (offset : B → A → ZMod (p ^ a))
    (S : B → A → Finset I) (Q : B → MvPolynomial I (ZMod (p ^ a)))
    (hcard : ∀ b i, (S b i).card = 1)
    (hdisjoint : ∀ b, Pairwise (fun i j => Disjoint (S b i) (S b j)))
    (w : B → ZMod (p ^ a)) (hprimitive : ∃ b, IsUnit (w b)) :
    (FiniteProbabilityWeights.uniform (B → A → ZMod (p ^ a))).mean
      (fun c => vectorDesignatedRankFailureProbability (p ^ a) 0 S Q w
        (affineSpatialCoefficients spatial stride offset c)) ≤
      (((p : ℝ) ^ a) ^ (-(1 : ℝ) / 2)) ^ Fintype.card A := by
  obtain ⟨b₀, hb₀⟩ := hprimitive
  let off : B → A → ZMod (p ^ a) := fun b i => if spatial b then offset b i else 0
  let mult : B → ZMod (p ^ a) := fun b => if spatial b then (stride b : ZMod (p ^ a)) else 1
  have he (c : B → A → ZMod (p ^ a)) :
      affineSpatialCoefficients spatial stride offset c =
        fun b i => off b i + mult b * c b i := by
    funext b i
    by_cases hb : spatial b <;> simp [affineSpatialCoefficients, off, mult, hb, add_comm]
  simp_rw [he]
  apply (vectorDesignatedRankFailureProbability_affine_mean_le_of_unit (p ^ a)
    S Q w b₀ hb₀ (hcard b₀) (hdisjoint b₀) off mult).trans
  apply pow_le_pow_left₀ (by positivity)
  by_cases hb : spatial b₀
  · simpa only [mult, ite_eq_left hb, Nat.cast_pow] using
      modularAffineSpatial_gcd_cost_le_sqrt (hstride b₀ hb) hp (hdeep b₀ hb)
  · have h := modularAffineSpatial_gcd_cost_le_sqrt (stride := 1)
      (by norm_num) hp (show 2 * Nat.factorization 1 p ≤ a from
        calc
          2 * Nat.factorization 1 p = 0 := by simp
          _ ≤ a := ha.le)
    simpa only [mult, ite_eq_right hb, Nat.cast_one, Nat.cast_pow] using h

theorem affineSpatialCoefficients_eq_self {A B R : Type*} [Semiring R]
    (spatial : B → Prop) (stride : B → ℕ) (offset : B → A → R)
    (c : B → A → R) (hspatial : ∀ b, ¬ spatial b) :
    affineSpatialCoefficients spatial stride offset c = c := by
  funext b i
  simp only [affineSpatialCoefficients, ite_eq_right (hspatial b)]

theorem vectorDesignatedRankFailureProbability_affineSpatial_mean_le
    {A B I : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I] {p a n s : ℕ} {stride : B → ℕ} [NeZero p]
    (hp : p.Prime) (ha : 0 < a) (hs : 2 ≤ s) (hns : n + 1 ≤ s)
    (spatial : B → Prop) (hspatial : ∀ b, spatial b → n = 0)
    (hstride : ∀ b, spatial b → 0 < stride b)
    (hdeep : ∀ b, spatial b → 2 * (stride b).factorization p ≤ a)
    (offset : B → A → ZMod (p ^ a))
    (S : B → A → Finset I) (Q : B → MvPolynomial I (ZMod (p ^ a)))
    (hcard : ∀ b i, (S b i).card = n + 1)
    (hdisjoint : ∀ b, Pairwise (fun i j => Disjoint (S b i) (S b j)))
    (w : B → ZMod (p ^ a)) (hprimitive : ∃ b, IsUnit (w b)) :
    (FiniteProbabilityWeights.uniform (B → A → ZMod (p ^ a))).mean
      (fun c => vectorDesignatedRankFailureProbability (p ^ a) n S Q w
        (affineSpatialCoefficients spatial stride offset c)) ≤
      ((s : ℝ) * ((p : ℝ) ^ a) ^ (-modularRankSmallBallExponent s)) ^ Fintype.card A := by
  by_cases hn : n = 0
  · subst n
    apply (vectorDesignatedRankFailureProbability_affineSpatial_zero_mean_le
      hp ha spatial hstride hdeep offset S Q hcard hdisjoint w hprimitive).trans
    apply pow_le_pow_left₀ (by positivity)
    exact modularAffineSpatial_sqrt_le_tag
      (one_le_pow₀ (by exact_mod_cast hp.one_lt.le)) hs
  · have hnone (b : B) : ¬ spatial b := fun hb => hn (hspatial b hb)
    simp_rw [affineSpatialCoefficients_eq_self spatial stride offset _ hnone]
    exact vectorDesignatedRankFailureProbability_mean_le hp ha hns S Q
      hcard hdisjoint w hprimitive

end Erdos3

end

section

namespace Erdos3
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

theorem taggedVectorDesignatedRank_affineSpatial_exceptional_probability {T A I : Type*}
    [Fintype T] [DecidableEq T] [Fintype A] [DecidableEq A]
    [Fintype I] [DecidableEq I] {B : T → Type*}
    [∀ t, Fintype (B t)] [∀ t, DecidableEq (B t)]
    {p a s m : ℕ} [NeZero p] (hp : p.Prime) (ha : 0 < a)
    (n : T → ℕ) (hns : ∀ t, n t + 1 ≤ s) (hTs : Fintype.card T ≤ s)
    (hBm : ∀ t, Fintype.card (B t) ≤ m)
    (spatial : ∀ t, B t → Prop)
    (hspatial : ∀ t b, spatial t b → n t = 0)
    (stride : ∀ t, B t → ℕ)
    (hstride : ∀ t b, spatial t b → 0 < stride t b)
    (hdeep : ∀ t b, spatial t b → 2 * (stride t b).factorization p ≤ a)
    (offset : ∀ t, B t → A → ZMod (p ^ a))
    (S : ∀ t, B t → A → Finset I)
    (Q : ∀ t, B t → MvPolynomial I (ZMod (p ^ a)))
    (hcard : ∀ t b j, (S t b j).card = n t + 1)
    (hdisjoint : ∀ t b, Pairwise (fun j k => Disjoint (S t b j) (S t b k)))
    {C : ℝ} (hC : 0 ≤ C)
    (hq : max 2 ((s : ℝ) ^ (4 / modularRankSmallBallExponent s)) ≤ (p : ℝ) ^ a)
    (hJ : ⌈2 * (C + m + 10) / modularRankSmallBallExponent s⌉₊ ≤ Fintype.card A) :
    (FiniteProbabilityWeights.uniform (∀ t, B t → A → ZMod (p ^ a))).eventProbability
      (fun c => ∃ t, ∃ w : B t → ZMod (p ^ a), (∃ b, IsUnit (w b)) ∧
        ((p : ℝ) ^ a) ^ (-C) <
          vectorDesignatedRankFailureProbability (p ^ a) (n t) (S t) (Q t) w
          (affineSpatialCoefficients (spatial t) (stride t) (offset t) (c t))) ≤
      ((p : ℝ) ^ a) ^ (-(10 : ℝ)) := by
  let Rows (t : T) := {w : B t → ZMod (p ^ a) // ∃ b, IsUnit (w b)}
  let Row := Σ t, Rows t
  let ρ : Row → (∀ t, B t → A → ZMod (p ^ a)) → ℝ := fun w c =>
    vectorDesignatedRankFailureProbability (p ^ a) (n w.1) (S w.1) (Q w.1) w.2.val
      (affineSpatialCoefficients (spatial w.1) (stride w.1) (offset w.1) (c w.1))
  have hρ (w : Row) (c) : 0 ≤ ρ w c :=
    vectorDesignatedRankFailureProbability_nonneg (p ^ a) (n w.1) (S w.1) (Q w.1) w.2.val
      (affineSpatialCoefficients (spatial w.1) (stride w.1) (offset w.1) (c w.1))
  have hq1 : (1 : ℝ) ≤ (p : ℝ) ^ a := one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
  have hcount (t : T) : (Fintype.card (Rows t) : ℝ) ≤ ((p : ℝ) ^ a) ^ (m : ℝ) := by
    calc
      _ ≤ (Fintype.card (B t → ZMod (p ^ a)) : ℝ) := by
        exact_mod_cast Fintype.card_subtype_le (fun w : B t → ZMod (p ^ a) => ∃ b, IsUnit (w b))
      _ = ((p : ℝ) ^ a) ^ (Fintype.card (B t) : ℝ) := by
        simp [ZMod.card, Real.rpow_natCast]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hq1 (by exact_mod_cast hBm t)
  have hrows : (Fintype.card Row : ℝ) ≤ (s : ℝ) * ((p : ℝ) ^ a) ^ (m : ℝ) := by
    change (Fintype.card (Σ t, Rows t) : ℝ) ≤ _
    rw [Fintype.card_sigma, Nat.cast_sum]
    calc
      _ ≤ ∑ _t : T, ((p : ℝ) ^ a) ^ (m : ℝ) := Finset.sum_le_sum (fun t _ => hcount t)
      _ = (Fintype.card T : ℝ) * ((p : ℝ) ^ a) ^ (m : ℝ) := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hTs) (by positivity)
  have h :
      (FiniteProbabilityWeights.uniform (∀ t, B t → A → ZMod (p ^ a))).eventProbability
        (fun c => ∃ w : Row, ((p : ℝ) ^ a) ^ (-C) < ρ w c) ≤
          ((p : ℝ) ^ a) ^ (-(10 : ℝ)) := by
    by_cases hs : 2 ≤ s
    · apply modularRank_exceptional_probability_of_parameters
        (FiniteProbabilityWeights.uniform (∀ t, B t → A → ZMod (p ^ a))) ρ hρ
        hC (Nat.cast_nonneg m) hq hJ hrows
      intro w
      rw [FiniteProbabilityWeights.uniform_mean]
      change (𝔼 c : ∀ t, B t → A → ZMod (p ^ a),
        vectorDesignatedRankFailureProbability (p ^ a) (n w.1) (S w.1) (Q w.1) w.2.val
          (affineSpatialCoefficients (spatial w.1) (stride w.1) (offset w.1) (c w.1))) ≤ _
      rw [expect_uniform_coordinate (X := fun t => B t → A → ZMod (p ^ a)) w.1
        (fun d => vectorDesignatedRankFailureProbability (p ^ a) (n w.1)
          (S w.1) (Q w.1) w.2.val
          (affineSpatialCoefficients (spatial w.1) (stride w.1) (offset w.1) d))]
      have hh := vectorDesignatedRankFailureProbability_affineSpatial_mean_le
        hp ha hs (hns w.1) (spatial w.1) (hspatial w.1) (hstride w.1) (hdeep w.1) (offset w.1)
        (S w.1) (Q w.1) (hcard w.1) (hdisjoint w.1) w.2.val w.2.property
      simpa only [FiniteProbabilityWeights.uniform_mean] using hh
    · by_cases hs0 : s = 0
      · apply modularRank_exceptional_probability_of_parameters
          (FiniteProbabilityWeights.uniform (∀ t, B t → A → ZMod (p ^ a))) ρ hρ
          hC (Nat.cast_nonneg m) hq hJ hrows
        intro w
        have hh := hns w.1
        omega
      · have hs1 : s = 1 := by omega
        have hJ1 : 2 * (C + m + 10) ≤ (Fintype.card A : ℝ) := by
          have hh := Nat.le_of_ceil_le hJ
          simpa [hs1, modularRankSmallBallExponent] using hh
        have hrows1 : (Fintype.card Row : ℝ) ≤ ((p : ℝ) ^ a) ^ (m : ℝ) := by
          simpa [hs1] using hrows
        apply modularRank_half_exceptional_probability
          (FiniteProbabilityWeights.uniform (∀ t, B t → A → ZMod (p ^ a))) ρ hρ
          hq1 hJ1 hrows1
        intro w
        have hn : n w.1 = 0 := by have hh := hns w.1; omega
        rw [FiniteProbabilityWeights.uniform_mean]
        change (𝔼 c : ∀ t, B t → A → ZMod (p ^ a),
          vectorDesignatedRankFailureProbability (p ^ a) (n w.1) (S w.1) (Q w.1) w.2.val
            (affineSpatialCoefficients (spatial w.1) (stride w.1) (offset w.1) (c w.1))) ≤ _
        rw [expect_uniform_coordinate (X := fun t => B t → A → ZMod (p ^ a)) w.1
        (fun d => vectorDesignatedRankFailureProbability (p ^ a) (n w.1)
          (S w.1) (Q w.1) w.2.val
          (affineSpatialCoefficients (spatial w.1) (stride w.1) (offset w.1) d))]
        have hcard1 : ∀ b j, (S w.1 b j).card = 1 := by
          simpa [hn] using hcard w.1
        have hh := vectorDesignatedRankFailureProbability_affineSpatial_zero_mean_le
          hp ha (spatial w.1) (hstride w.1) (hdeep w.1) (offset w.1) (S w.1) (Q w.1)
          hcard1 (hdisjoint w.1) w.2.val w.2.property
        simpa only [FiniteProbabilityWeights.uniform_mean, hn] using hh
  have hev (c : ∀ t, B t → A → ZMod (p ^ a)) :
      (∃ w : Row, ((p : ℝ) ^ a) ^ (-C) < ρ w c) ↔
        (∃ t, ∃ w : B t → ZMod (p ^ a), (∃ b, IsUnit (w b)) ∧
          ((p : ℝ) ^ a) ^ (-C) <
            vectorDesignatedRankFailureProbability (p ^ a) (n t) (S t) (Q t) w
          (affineSpatialCoefficients (spatial t) (stride t) (offset t) (c t))) := by
    constructor
    · rintro ⟨⟨t, ⟨w, hw⟩⟩, hh⟩
      exact ⟨t, w, hw, hh⟩
    · rintro ⟨t, w, hw, hh⟩
      exact ⟨⟨t, ⟨w, hw⟩⟩, hh⟩
  simpa only [hev] using h

end Erdos3

end

section

namespace Erdos3
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

variable {T D I : Type*} [Fintype T] [DecidableEq T]
  [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  {B : T → Type*} [∀ t, Fintype (B t)] [∀ t, DecidableEq (B t)]

theorem scalarCoefficientBad_affineSpatial_probability_eq (n : T → ℕ)
    (S : ∀ t, B t → D → Finset I) (Q : ∀ t, B t → MvPolynomial I ℤ)
    (C : ℝ) (M : ℕ) [NeZero M]
    (spatial : ∀ t, B t → Prop) (stride : ∀ t, B t → ℕ)
    (offset : ∀ t, B t → D → ZMod M) :
    (FiniteProbabilityWeights.uniform ((Σ t, B t × D) → ZMod M)).eventProbability
      (fun x => scalarCoefficientBad n S Q C M
        (fun j => affineSpatialCoefficients (spatial j.1) (stride j.1) (offset j.1)
          (scalarCoefficientTupleEquiv x j.1) j.2.1 j.2.2)) =
    (FiniteProbabilityWeights.uniform (∀ t, B t → D → ZMod M)).eventProbability
      (fun c => ∃ t, ∃ w : B t → ZMod M, (∃ b, IsUnit (w b)) ∧
        (M : ℝ) ^ (-C) < vectorDesignatedRankFailureProbability M (n t) (S t)
          (fun b => (Q t b).map (Int.castRingHom (ZMod M))) w
          (affineSpatialCoefficients (spatial t) (stride t) (offset t) (c t))) := by
  let e := scalarCoefficientTupleEquiv (T := T) (B := B) (D := D) (V := ZMod M)
  have h := uniform_mean_surjective_hom e.toAddMonoidHom e.surjective
    (fun c => @ite ℝ (∃ t, ∃ w : B t → ZMod M, (∃ b, IsUnit (w b)) ∧
      (M : ℝ) ^ (-C) < vectorDesignatedRankFailureProbability M (n t) (S t)
        (fun b => (Q t b).map (Int.castRingHom (ZMod M))) w
        (affineSpatialCoefficients (spatial t) (stride t) (offset t) (c t)))
      (Classical.propDecidable _) 1 0)
  exact h

theorem scalarCoefficientBad_affineSpatial_probability {p a s m : ℕ} [NeZero p]
    (hp : p.Prime) (ha : 0 < a)
    (n : T → ℕ) (hns : ∀ t, n t + 1 ≤ s) (hTs : Fintype.card T ≤ s)
    (hBm : ∀ t, Fintype.card (B t) ≤ m)
    (spatial : ∀ t, B t → Prop)
    (hspatial : ∀ t b, spatial t b → n t = 0)
    (stride : ∀ t, B t → ℕ)
    (hstride : ∀ t b, spatial t b → 0 < stride t b)
    (hdeep : ∀ t b, spatial t b → 2 * (stride t b).factorization p ≤ a)
    (offset : ∀ t, B t → D → ZMod (p ^ a))
    (S : ∀ t, B t → D → Finset I) (Q : ∀ t, B t → MvPolynomial I ℤ)
    (hcard : ∀ t b j, (S t b j).card = n t + 1)
    (hdisjoint : ∀ t b, Pairwise (fun j k => Disjoint (S t b j) (S t b k)))
    {C : ℝ} (hC : 0 ≤ C)
    (hlarge : modularCoefficientPrimeThreshold s ≤ p ^ a)
    (hJ : ⌈2 * (C + m + 10) / modularRankSmallBallExponent s⌉₊ ≤ Fintype.card D) :
    (FiniteProbabilityWeights.uniform ((Σ t, B t × D) → ZMod (p ^ a))).eventProbability
      (fun x => scalarCoefficientBad n S Q C (p ^ a)
        (fun j => affineSpatialCoefficients (spatial j.1) (stride j.1) (offset j.1)
          (scalarCoefficientTupleEquiv x j.1) j.2.1 j.2.2)) ≤
      1 / ((p ^ a : ℕ) : ℝ) ^ 10 := by
  rw [scalarCoefficientBad_affineSpatial_probability_eq]
  have h := taggedVectorDesignatedRank_affineSpatial_exceptional_probability
    hp ha n hns hTs hBm spatial hspatial stride hstride hdeep offset S
    (fun t b => (Q t b).map (Int.castRingHom (ZMod (p ^ a)))) hcard hdisjoint hC
    (modularCoefficientPrimeThreshold_le_primePower hlarge) hJ
  simpa only [Nat.cast_pow, primePower_rpow_neg_ten] using h

end Erdos3

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical

variable {m : ℕ} {X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {L : ℕ} {R : Type*}

def allocatedCongruenceIsSpatial (inactive : LayerSamplerAxis I n → Prop)
    (j : Fin m) : AllocatedCongruenceRankOutput X E inactive j → Prop
  | .inl _ => True
  | .inr _ => False

theorem allocatedCongruenceIsSpatial_degree
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (o : AllocatedCongruenceRankOutput X E inactive j)
    (ho : allocatedCongruenceIsSpatial inactive j o) : j.val = 0 := by
  cases o with
  | inl x => exact x.property
  | inr o => exact False.elim ho

def allocatedCongruenceAffineCoefficients [Semiring R]
    (inactive : LayerSamplerAxis I n → Prop) (stride : X → R)
    (offset c : AllocatedCongruenceCoefficientIndex X E inactive L → R) :
    AllocatedCongruenceCoefficientIndex X E inactive L → R
  | ⟨j,.inl x,l⟩ => offset ⟨j,.inl x,l⟩ + stride x.val * c ⟨j,.inl x,l⟩
  | ⟨j,.inr o,l⟩ => c ⟨j,.inr o,l⟩

theorem allocatedCongruenceAffineCoefficients_spatial [Semiring R]
    (inactive : LayerSamplerAxis I n → Prop) (stride : X → R)
    (offset c : AllocatedCongruenceCoefficientIndex X E inactive L → R)
    (j : Fin m) (x : SpatialDegreeOutput X j) (l : Fin L) :
    allocatedCongruenceAffineCoefficients inactive stride offset c ⟨j,.inl x,l⟩ =
      offset ⟨j,.inl x,l⟩ + stride x.val * c ⟨j,.inl x,l⟩ := rfl

theorem allocatedCongruenceAffineCoefficients_nonspatial [Semiring R]
    (inactive : LayerSamplerAxis I n → Prop) (stride : X → R)
    (offset c : AllocatedCongruenceCoefficientIndex X E inactive L → R)
    (j : Fin m) (o : E j ⊕ AllocatedCongruenceIntegerAxis inactive j) (l : Fin L) :
    allocatedCongruenceAffineCoefficients inactive stride offset c ⟨j,.inr o,l⟩ =
      c ⟨j,.inr o,l⟩ := rfl

theorem allocatedCongruenceAffineCoefficients_intCast
    (inactive : LayerSamplerAxis I n → Prop) (stride : X → ℤ)
    (offset c : AllocatedCongruenceCoefficientIndex X E inactive L → ℤ) (N : ℕ) :
    (fun j => ((allocatedCongruenceAffineCoefficients (R := ℤ) inactive stride offset c j : ℤ) : ZMod N)) =
      allocatedCongruenceAffineCoefficients inactive (fun x => (stride x : ZMod N))
        (fun j => (offset j : ZMod N)) (fun j => (c j : ZMod N)) := by
  funext j
  rcases j with ⟨j,(x | o),l⟩
  · simp only [allocatedCongruenceAffineCoefficients, Int.cast_add, Int.cast_mul]
  · rfl

noncomputable def allocatedMixedAffineSelectedValues
    (inactive : LayerSamplerAxis I n → Prop) (stride : X → ℤ)
    (offset : AllocatedCongruenceCoefficientIndex X E inactive L → ℤ)
    {N : ℕ} (x : AllocatedSmoothRankCoefficientIndex X inactive L → ℤ)
    (deck : AllocatedDeckRankCoefficientIndex E L → ZMod N) :
    AllocatedCongruenceCoefficientIndex X E inactive L → ℤ :=
  allocatedCongruenceAffineCoefficients inactive stride offset
    (allocatedMixedSelectedValues inactive x deck)

theorem allocatedMixedAffineSelectedValues_cast
    (inactive : LayerSamplerAxis I n → Prop) (stride : X → ℤ)
    (offset : AllocatedCongruenceCoefficientIndex X E inactive L → ℤ)
    {N : ℕ} [NeZero N] (M : ℕ)
    (x : AllocatedSmoothRankCoefficientIndex X inactive L → ℤ)
    (deck : AllocatedDeckRankCoefficientIndex E L → ZMod N) :
    allocatedCongruenceAffineCoefficients inactive (fun x => (stride x : ZMod M))
      (fun j => (offset j : ZMod M))
      (allocatedMixedCoefficientEquiv inactive L (ZMod M)
        (Sum.elim (fun j => (x j : ZMod M)) (fun j => ZMod.cast (deck j)))) =
      (fun j => (allocatedMixedAffineSelectedValues inactive stride offset x deck j : ZMod M)) := by
  rw [allocatedMixedCoefficientEquiv_cast]
  exact (allocatedCongruenceAffineCoefficients_intCast inactive stride offset _ M).symm

theorem allocatedMixedAffineSelectedValues_natCast
    (inactive : LayerSamplerAxis I n → Prop) (stride : X → ℕ)
    (offset : AllocatedCongruenceCoefficientIndex X E inactive L → ℤ)
    {N : ℕ} [NeZero N] (M : ℕ)
    (x : AllocatedSmoothRankCoefficientIndex X inactive L → ℤ)
    (deck : AllocatedDeckRankCoefficientIndex E L → ZMod N) :
    allocatedCongruenceAffineCoefficients inactive (fun x => (stride x : ZMod M))
      (fun j => (offset j : ZMod M))
      (allocatedMixedCoefficientEquiv inactive L (ZMod M)
        (Sum.elim (fun j => (x j : ZMod M)) (fun j => ZMod.cast (deck j)))) =
      (fun j => (allocatedMixedAffineSelectedValues inactive (fun x => (stride x : ℤ))
        offset x deck j : ZMod M)) := by
  simpa only [Int.cast_natCast] using
    allocatedMixedAffineSelectedValues_cast inactive (fun x => (stride x : ℤ)) offset M x deck

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} {L : ℕ} {R : Type*}

def allocatedFullSmoothAffine [Semiring R] (stride : X → R)
    (residue : Option (LayerSamplerVariables G I n B) × X → R)
    (z : AllocatedFullSmoothCoefficientIndex G X I n B → R) :
    AllocatedFullSmoothCoefficientIndex G X I n B → R
  | .inl t => residue t + stride t.2 * z (.inl t)
  | .inr t => z (.inr t)

def allocatedSelectedNoiseOffset [Semiring R]
    (inactive : LayerSamplerAxis I n → Prop) (spatial : Fin L ↪ G)
    (residue : Option (LayerSamplerVariables G I n B) × X → R) :
    AllocatedCongruenceCoefficientIndex X E inactive L → R
  | ⟨_j,.inl x,l⟩ => residue (some (.inl (spatial l)),x.val)
  | ⟨_j,.inr _,_l⟩ => 0

def allocatedSelectedSmoothAffine [Semiring R]
    (inactive : LayerSamplerAxis I n → Prop) (spatial : Fin L ↪ G)
    (stride : X → R) (residue : Option (LayerSamplerVariables G I n B) × X → R)
    (z : AllocatedSmoothRankCoefficientIndex X inactive L → R) :
    AllocatedSmoothRankCoefficientIndex X inactive L → R
  | ⟨j,.inl x,l⟩ => residue (some (.inl (spatial l)),x.val) + stride x.val * z ⟨j,.inl x,l⟩
  | ⟨j,.inr i,l⟩ => z ⟨j,.inr i,l⟩

theorem allocatedFullSmoothAffine_extend [Semiring R]
    (inactive : LayerSamplerAxis I n → Prop) (spatial : Fin L ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j,a.val⟩)
    (stride : X → R) (residue : Option (LayerSamplerVariables G I n B) × X → R)
    (selected : AllocatedSmoothRankCoefficientIndex X inactive L → R)
    (fixed : AllocatedFullSmoothCoefficientIndex G X I n B → R) :
    allocatedFullSmoothAffine stride residue
      (Function.extend (allocatedSmoothFullEmbedding inactive spatial block) selected fixed) =
      Function.extend (allocatedSmoothFullEmbedding inactive spatial block)
        (allocatedSelectedSmoothAffine inactive spatial stride residue selected)
        (allocatedFullSmoothAffine stride residue fixed) := by
  let F : AllocatedFullSmoothCoefficientIndex G X I n B → R → R :=
    fun t v => match t with
    | .inl t => residue t + stride t.2 * v
    | .inr _ => v
  have hs : (fun a => F (allocatedSmoothFullEmbedding inactive spatial block a) (selected a)) =
      allocatedSelectedSmoothAffine inactive spatial stride residue selected := by
    funext a
    rcases a with ⟨j,(x | i),l⟩ <;> rfl
  have h := map_coordinate_extend (allocatedSmoothFullEmbedding inactive spatial block) F selected fixed
  have hf (z : AllocatedFullSmoothCoefficientIndex G X I n B → R) :
      (fun t => F t (z t)) = allocatedFullSmoothAffine stride residue z := by
    funext t
    rcases t with t | t <;> rfl
  rw [hs, hf, hf] at h
  exact h

theorem allocatedMixedSelectedValues_affine {N : ℕ}
    (inactive : LayerSamplerAxis I n → Prop) (spatial : Fin L ↪ G)
    (stride : X → ℤ) (residue : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (selected : AllocatedSmoothRankCoefficientIndex X inactive L → ℤ)
    (deck : AllocatedDeckRankCoefficientIndex E L → ZMod N) :
    allocatedMixedSelectedValues inactive
      (allocatedSelectedSmoothAffine inactive spatial stride residue selected) deck =
      allocatedMixedAffineSelectedValues inactive stride
        (allocatedSelectedNoiseOffset inactive spatial residue) selected deck := by
  funext a
  rcases a with ⟨j,(x | e | i),l⟩ <;> rfl

theorem allocatedMixedFullArray_affine_refresh_selected {N : ℕ}
    (inactive : LayerSamplerAxis I n → Prop) (spatial : Fin L ↪ G)
    (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j,a.val⟩)
    (stride : X → ℤ) (residue : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (selectedSmooth : AllocatedSmoothRankCoefficientIndex X inactive L → ℤ)
    (selectedDeck : AllocatedDeckRankCoefficientIndex E L → ZMod N)
    (smooth : AllocatedFullSmoothCoefficientIndex G X I n B → ℤ)
    (deck : CoefficientDeckScalarIndex (LayerSamplerVariables G I n B) E → ZMod N)
    (continuous : AllocatedFullContinuousCoefficientIndex G I n B → ℤ) :
    allocatedMixedFullArray
      (allocatedFullSmoothAffine stride residue
        (Function.extend (allocatedSmoothFullEmbedding inactive spatial block) selectedSmooth smooth))
      (fun k => ((Function.extend (allocatedDeckFullEmbedding kernel) selectedDeck deck k).val : ℤ)) continuous =
      Function.extend (allocatedCongruenceActualCoefficientEmbedding inactive spatial kernel block)
        (allocatedMixedAffineSelectedValues inactive stride
          (allocatedSelectedNoiseOffset inactive spatial residue) selectedSmooth selectedDeck)
        (allocatedMixedFullArray (allocatedFullSmoothAffine stride residue smooth)
          (fun k => (deck k).val) continuous) := by
  rw [allocatedFullSmoothAffine_extend, allocatedMixedFullArray_refresh_selected,
    allocatedMixedSelectedValues_affine]

theorem allocatedFullSmoothAffine_intCast
    (stride : X → ℤ) (residue : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (z : AllocatedFullSmoothCoefficientIndex G X I n B → ℤ) (N : ℕ) :
    (fun t => ((allocatedFullSmoothAffine (R := ℤ) stride residue z t : ℤ) : ZMod N)) =
      allocatedFullSmoothAffine (fun x => (stride x : ZMod N))
        (fun t => (residue t : ZMod N)) (fun t => (z t : ZMod N)) := by
  funext t
  rcases t with t | t
  · simp only [allocatedFullSmoothAffine, Int.cast_add, Int.cast_mul]
  · rfl

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

private theorem affine_uniform_eventProbability_le_instances (Y : Type*) (f g : Fintype Y)
    [Nonempty Y] (A : Y → Prop) (r : ℝ)
    (h : @FiniteProbabilityWeights.eventProbability Y f
      (@FiniteProbabilityWeights.uniform Y f _) A ≤ r) :
    @FiniteProbabilityWeights.eventProbability Y g
      (@FiniteProbabilityWeights.uniform Y g _) A ≤ r := by
  cases Subsingleton.elim f g
  exact h

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} {L : ℕ}

def allocatedCongruenceNaturalStride (inactive : LayerSamplerAxis I n → Prop)
    (stride : X → ℕ) (j : Fin m) : AllocatedCongruenceRankOutput X E inactive j → ℕ
  | .inl x => stride x.val
  | .inr _ => 1

theorem allocatedCongruenceAffineCoefficients_eq_scalar {R : Type*} [CommRing R]
    (inactive : LayerSamplerAxis I n → Prop) (stride : X → ℕ)
    (offset c : AllocatedCongruenceCoefficientIndex X E inactive L → R) :
    allocatedCongruenceAffineCoefficients inactive (fun x => (stride x : R)) offset c =
      fun j => affineSpatialCoefficients (allocatedCongruenceIsSpatial inactive j.1)
        (allocatedCongruenceNaturalStride inactive stride j.1)
        (fun o l => offset ⟨j.1,o,l⟩) (scalarCoefficientTupleEquiv c j.1) j.2.1 j.2.2 := by
  funext j
  rcases j with ⟨j, (x | o), l⟩
  · simp [allocatedCongruenceAffineCoefficients, affineSpatialCoefficients,
      allocatedCongruenceIsSpatial, allocatedCongruenceNaturalStride,
      scalarCoefficientTupleEquiv, add_comm]
  · simp [allocatedCongruenceAffineCoefficients, affineSpatialCoefficients,
      allocatedCongruenceIsSpatial, scalarCoefficientTupleEquiv]

variable [Fintype G] [Fintype X] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
    [∀ a, Fintype (B a)]

noncomputable local instance affineCongruenceScalarFintype
    (inactive : LayerSamplerAxis I n → Prop) :
    Fintype (AllocatedCongruenceScalarIndex X E inactive L) := inferInstance

noncomputable local instance affineCongruenceScalarDecidableEq
    (inactive : LayerSamplerAxis I n → Prop) :
    DecidableEq (AllocatedCongruenceScalarIndex X E inactive L) := Classical.decEq _

variable (inactive : LayerSamplerAxis I n → Prop)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (r : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, b.val⟩)

local notation "rankS" => allocatedCongruenceRankBlockFamily (X := X) (E := E) inactive spatial kernel block
local notation "rankQ" => allocatedCongruenceRankIntegerResidualFamily inactive noise r projection spatial kernel block

theorem allocatedCongruenceModulusBad_affine_probability {p a D : ℕ} [NeZero p]
    (hm : 0 < m) (hp : p.Prime) (ha : 0 < a)
    (hD : Fintype.card X + ∑ j : Fin m, (Fintype.card (E j) + n j) ≤ D)
    (stride : X → ℕ) (hstride : ∀ x, 0 < stride x)
    (hdeep : ∀ x, 2 * (stride x).factorization p ≤ a)
    (offset : AllocatedCongruenceCoefficientIndex X E inactive L → ZMod (p ^ a))
    {C : ℝ} (hC : 0 ≤ C)
    (hlarge : modularCoefficientPrimeThreshold m ≤ p ^ a)
    (hL : ⌈2 * (C + D + 10) / modularRankSmallBallExponent m⌉₊ ≤ L) :
    (FiniteProbabilityWeights.uniform
      (AllocatedCongruenceCoefficientIndex (I := I) (n := n) X E inactive L → ZMod (p ^ a))).eventProbability
      (fun c => allocatedCongruenceModulusBad inactive noise r projection spatial kernel block C (p ^ a)
        (allocatedCongruenceAffineCoefficients inactive (fun x => (stride x : ZMod (p ^ a))) offset c)) ≤
        1 / ((p ^ a : ℕ) : ℝ) ^ 10 := by
  have hcount (j : Fin m) : Fintype.card (AllocatedCongruenceRankOutput X E inactive j) ≤ D :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
      ((allocatedCongruenceRankOutput_sum_card_le (X := X) (E := E) hm inactive).trans hD)
  have hstride' (j : Fin m) (o : AllocatedCongruenceRankOutput X E inactive j)
      (ho : allocatedCongruenceIsSpatial inactive j o) :
      0 < allocatedCongruenceNaturalStride inactive stride j o := by
    cases o with
    | inl x => exact hstride x.val
    | inr o => exact False.elim ho
  have hdeep' (j : Fin m) (o : AllocatedCongruenceRankOutput X E inactive j)
      (ho : allocatedCongruenceIsSpatial inactive j o) :
      2 * (allocatedCongruenceNaturalStride inactive stride j o).factorization p ≤ a := by
    cases o with
    | inl x => exact hdeep x.val
    | inr o => exact False.elim ho
  have h := scalarCoefficientBad_affineSpatial_probability
    (T := Fin m) (D := Fin L) (I := LayerSamplerLongVariables inactive G B)
    (B := AllocatedCongruenceRankOutput X E inactive) (s := m) (m := D) hp ha
    (fun j => j.val) (fun j => Nat.succ_le_of_lt j.isLt)
    (by simp only [Fintype.card_fin, le_refl]) hcount
    (allocatedCongruenceIsSpatial inactive)
    (allocatedCongruenceIsSpatial_degree inactive)
    (allocatedCongruenceNaturalStride inactive stride) hstride' hdeep'
    (fun j o l => offset ⟨j,o,l⟩) rankS rankQ
    (fun j o => allocatedTaggedRankBlock_card inactive j spatial (kernel j) (block j)
      (allocatedCongruenceOutputEmbedding inactive j o))
    (fun j o => allocatedTaggedRankBlock_disjoint inactive j spatial (kernel j) (block j)
      (allocatedCongruenceOutputEmbedding inactive j o))
    hC hlarge (by simpa only [Fintype.card_fin] using hL)
  have heq : (fun c => allocatedCongruenceModulusBad inactive noise r projection
      spatial kernel block C (p ^ a)
      (allocatedCongruenceAffineCoefficients inactive
        (fun x => (stride x : ZMod (p ^ a))) offset c)) =
      fun c => scalarCoefficientBad (fun j : Fin m => j.val) rankS rankQ C (p ^ a)
        (fun j => affineSpatialCoefficients (allocatedCongruenceIsSpatial inactive j.1)
          (allocatedCongruenceNaturalStride inactive stride j.1)
          (fun o l => offset ⟨j.1,o,l⟩) (scalarCoefficientTupleEquiv c j.1) j.2.1 j.2.2) := by
    funext c
    apply propext
    rw [allocatedCongruenceModulusBad_iff_scalarCoefficientBad,
      allocatedCongruenceAffineCoefficients_eq_scalar]
  rw [heq]
  exact affine_uniform_eventProbability_le_instances _ _ _ _ _ h

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedModularRankActualRefreshBad
noncomputable section
namespace OAI

section

namespace Erdos3

theorem extend_restrict_disjoint_fiber {T A S K R : Type*} {U : T → Type*}
    (full : (Σ t, U t) ↪ K) (slot : ∀ t, A ↪ U t)
    (selected : S ↪ K) (reindex : T × A ≃ S)
    (hselected : ∀ t a, selected (reindex (t,a)) = full ⟨t, slot t a⟩)
    (f : K → R) (c : S → R) (t : T) (u : U t) :
    Function.extend selected c f (full ⟨t,u⟩) =
      Function.extend (slot t) (fun a => c (reindex (t,a)))
        (fun z => f (full ⟨t,z⟩)) u := by
  classical
  by_cases hu : ∃ a, slot t a = u
  · obtain ⟨a,rfl⟩ := hu
    rw [← hselected t a, selected.injective.extend_apply,
      (slot t).injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ hu]
    apply Function.extend_apply'
    rintro ⟨z,hz⟩
    obtain ⟨⟨s,a⟩,rfl⟩ := reindex.surjective z
    rw [hselected] at hz
    have htu := full.injective hz
    have hst : s = t := congrArg Sigma.fst htu
    subst s
    have hlocal : slot t a = u := eq_of_heq (Sigma.mk.inj htu).2
    exact hu ⟨a,hlocal⟩

theorem map_extend_selected {A K R S : Type*} (slot : A ↪ K)
    (map : R → S) (fixed : K → R) (fresh : A → R) (k : K) :
    map (Function.extend slot fresh fixed k) =
      Function.extend slot (fun a => map (fresh a)) (fun z => map (fixed z)) k := by
  classical
  by_cases hk : ∃ a, slot a = k
  · obtain ⟨a,rfl⟩ := hk
    rw [slot.injective.extend_apply, slot.injective.extend_apply]
  · rw [Function.extend_apply' _ _ _ hk, Function.extend_apply' _ _ _ hk]

end Erdos3

namespace Erdos3.VectorPolynomial
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} {L : ℕ}

def allocatedCongruenceCoefficientReindex
    (inactive : LayerSamplerAxis I n → Prop) (L : ℕ) :
    ((Σ j : Fin m, AllocatedCongruenceRankOutput X E inactive j) × Fin L) ≃
      AllocatedCongruenceCoefficientIndex X E inactive L where
  toFun k := ⟨k.1.1, k.1.2, k.2⟩
  invFun k := (⟨k.1,k.2.1⟩,k.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem allocatedActualRefresh_component {R : Type*}
    (inactive : LayerSamplerAxis I n → Prop)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j, a.val⟩)
    (f : AllocatedActualCoefficientIndex G X I E n B → R)
    (c : AllocatedCongruenceCoefficientIndex X E inactive L → R)
    (j : Fin m) (o : AllocatedCongruenceRankOutput X E inactive j)
    (q : AllocatedRankComponentCoefficient (G := G) (B := B) inactive j o) :
    Function.extend (allocatedCongruenceActualCoefficientEmbedding inactive spatial kernel block)
      c f (allocatedRankComponentCoefficientEmbedding inactive ⟨⟨j,o⟩,q⟩) =
      Function.extend (allocatedRankComponentSelectedEmbedding inactive spatial kernel block j o)
        (fun l => c ⟨j,o,l⟩)
        (fun z => f (allocatedRankComponentCoefficientEmbedding inactive ⟨⟨j,o⟩,z⟩)) q := by
  exact extend_restrict_disjoint_fiber
    (allocatedRankComponentCoefficientEmbedding inactive)
    (fun t => allocatedRankComponentSelectedEmbedding inactive spatial kernel block t.1 t.2)
    (allocatedCongruenceActualCoefficientEmbedding inactive spatial kernel block)
    (allocatedCongruenceCoefficientReindex inactive L)
    (fun t l => (allocatedRankComponentCoefficientEmbedding_selected
      inactive spatial kernel block t.1 t.2 l).symm) f c ⟨j,o⟩ q

theorem allocatedActualRefresh_component_reduce
    (N : ℕ) (inactive : LayerSamplerAxis I n → Prop)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j, a.val⟩)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (c : AllocatedCongruenceCoefficientIndex X E inactive L → ℤ)
    (j : Fin m) (o : AllocatedCongruenceRankOutput X E inactive j)
    (q : AllocatedRankComponentCoefficient (G := G) (B := B) inactive j o) :
    ((Function.extend (allocatedCongruenceActualCoefficientEmbedding inactive spatial kernel block)
      c f (allocatedRankComponentCoefficientEmbedding inactive ⟨⟨j,o⟩,q⟩) : ℤ) : ZMod N) =
      Function.extend (allocatedRankComponentSelectedEmbedding inactive spatial kernel block j o)
        (fun l => (c ⟨j,o,l⟩ : ZMod N))
        (fun z => (f (allocatedRankComponentCoefficientEmbedding inactive ⟨⟨j,o⟩,z⟩) : ZMod N)) q := by
  rw [allocatedActualRefresh_component]
  exact map_extend_selected
    (allocatedRankComponentSelectedEmbedding inactive spatial kernel block j o)
    (fun z : ℤ => (z : ZMod N)) _ _ q

variable [Fintype G] [∀ j, Fintype (I j)] [∀ a, Fintype (B a)]

theorem allocatedActualRefresh_original_congruence
    (N : ℕ) (inactive : LayerSamplerAxis I n → Prop)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j, a.val⟩)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (c : AllocatedCongruenceCoefficientIndex X E inactive L → ℤ)
    (j : Fin m) (v : LayerSamplerVariables G I n B → ZMod N)
    (o : AllocatedCongruenceRankOutput X E inactive j) :
    let refreshed := fun z => ((Function.extend
      (allocatedCongruenceActualCoefficientEmbedding inactive spatial kernel block) c f z : ℤ) : ZMod N)
    let fixed := fun z => (f z : ZMod N)
    allocatedOriginalTaggedTop inactive j (allocatedReadNoise refreshed) (allocatedReadDeck refreshed)
      (fun a => allocatedReadProjection refreshed ⟨j,a.val⟩) v
      (allocatedCongruenceOutputEmbedding inactive j o) =
      allocatedCongruenceRankPolynomial inactive j (allocatedReadNoise fixed) (allocatedReadDeck fixed)
        (fun a => allocatedReadProjection fixed ⟨j,a.val⟩) spatial (kernel j) (block j)
        (fun z l => (c ⟨j,z,l⟩ : ZMod N)) v o := by
  dsimp only
  let fresh : AllocatedCongruenceRankOutput X E inactive j → Fin L → ZMod N :=
    fun z l => (c ⟨j,z,l⟩ : ZMod N)
  have hext (z : AllocatedCongruenceRankOutput X E inactive j) :
      Function.extend (allocatedCongruenceOutputEmbedding inactive j) fresh (fun _ _ => 0)
        (allocatedCongruenceOutputEmbedding inactive j z) = fresh z :=
    (allocatedCongruenceOutputEmbedding inactive j).injective.extend_apply _ _ z
  rcases o with x | i | a
  · have hx : Function.extend (allocatedCongruenceOutputEmbedding inactive j) fresh
        (fun _ _ => 0) (.inl x) = fresh (.inl x) := hext (.inl x)
    have hc := funext (allocatedActualRefresh_component_reduce N inactive spatial kernel block
      f c j (.inl x))
    change homogeneousComponent 1 (conditionPolynomial (allocatedLongEmbedding inactive)
      (allocatedLongEmbedding inactive).injective v (spatialRankPolynomial _)) = _
    unfold allocatedCongruenceRankPolynomial
    change _ = homogeneousComponent 1 (conditionPolynomial (allocatedLongEmbedding inactive)
      (allocatedLongEmbedding inactive).injective v (spatialRankPolynomial
        (Function.extend (spatialKernelRankSlot spatial)
          (Function.extend (allocatedCongruenceOutputEmbedding inactive j) fresh (fun _ _ => 0)
            (.inl x)) _)))
    rw [hx]
    exact congrArg (fun coefficients => homogeneousComponent 1
      (conditionPolynomial (allocatedLongEmbedding inactive)
        (allocatedLongEmbedding inactive).injective v (spatialRankPolynomial coefficients))) hc
  · have hi : Function.extend (allocatedCongruenceOutputEmbedding inactive j) fresh
        (fun _ _ => 0) (.inr (.inl i)) = fresh (.inr (.inl i)) := hext (.inr (.inl i))
    have hc := funext (allocatedActualRefresh_component_reduce N inactive spatial kernel block
      f c j (.inr (.inl i)))
    unfold allocatedCongruenceRankPolynomial
    simp only [allocatedCongruenceOutputEmbedding_deck, allocatedTaggedRankPolynomial,
      allocatedDegreeRankPolynomial, allocatedOriginalTaggedTop, modularDeckPolynomial,
      resampleCoefficientDeckCoordinate_apply]
    change _ = homogeneousComponent (j.val + 1)
      (conditionPolynomial (allocatedLongEmbedding inactive) (allocatedLongEmbedding inactive).injective v
        (modularBoundedCoefficientPolynomial (j.val + 1)
          (Function.extend (kernelRankCoefficientSlot (layerSamplerDegree I n) (kernel j))
            (Function.extend (allocatedCongruenceOutputEmbedding inactive j) fresh (fun _ _ => 0)
              (.inr (.inl i))) _)))
    rw [hi]
    exact congrArg (fun coefficients => homogeneousComponent (j.val + 1)
      (conditionPolynomial (allocatedLongEmbedding inactive)
        (allocatedLongEmbedding inactive).injective v
        (modularBoundedCoefficientPolynomial (j.val + 1) coefficients))) hc
  · have ha : Function.extend (allocatedCongruenceOutputEmbedding inactive j) fresh
        (fun _ _ => 0) (.inr (.inr (allocatedCongruenceIntegerEmbedding inactive j a))) =
          fresh (.inr (.inr a)) := hext (.inr (.inr a))
    have hc := funext (allocatedActualRefresh_component_reduce N inactive spatial kernel block
      f c j (.inr (.inr a)))
    unfold allocatedCongruenceRankPolynomial
    simp only [allocatedCongruenceOutputEmbedding_integer, allocatedTaggedRankPolynomial,
      allocatedDegreeRankPolynomial, allocatedOriginalTaggedTop]
    change _ = homogeneousComponent (j.val + 1)
      (conditionPolynomial (allocatedLongEmbedding inactive) (allocatedLongEmbedding inactive).injective v
        (modularBoundedCoefficientPolynomial (j.val + 1)
          (Function.extend (canonicalPrincipalSubblockSlot (layerSamplerDegree I n)
            ⟨j,.inr a.val⟩ (block j (allocatedCongruenceIntegerEmbedding inactive j a)))
            (Function.extend (allocatedCongruenceOutputEmbedding inactive j) fresh (fun _ _ => 0)
              (.inr (.inr (allocatedCongruenceIntegerEmbedding inactive j a)))) _)))
    rw [ha]
    exact congrArg (fun coefficients => homogeneousComponent (j.val + 1)
      (conditionPolynomial (allocatedLongEmbedding inactive)
        (allocatedLongEmbedding inactive).injective v
        (modularBoundedCoefficientPolynomial (j.val + 1) coefficients))) hc

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} {L : ℕ}
    [Fintype G] [Fintype X] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
    [∀ a, Fintype (B a)]

variable (inactive : LayerSamplerAxis I n → Prop)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j, a.val⟩)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (c : AllocatedCongruenceCoefficientIndex X E inactive L → ℤ)

local notation "refreshed" => Function.extend
  (allocatedCongruenceActualCoefficientEmbedding inactive spatial kernel block) c f
local notation "selected" => allocatedCongruenceIntegerSelectedCoefficients inactive
  (allocatedReadNoise refreshed) (allocatedReadDeck refreshed)
  (fun j a => allocatedReadProjection refreshed (Sigma.mk j (Subtype.val a))) spatial kernel block

omit [Fintype X] [∀ j, Fintype (E j)] in

theorem allocatedActualRefresh_rank_polynomial
    (N : ℕ) (j : Fin m) (v : LayerSamplerVariables G I n B → ZMod N)
    (o : AllocatedCongruenceRankOutput X E inactive j) :
    allocatedCongruenceRankPolynomial inactive j
      (fun q => ((allocatedReadNoise refreshed q : ℤ) : ZMod N))
      (fun j q i => ((allocatedReadDeck refreshed j q i : ℤ) : ZMod N))
      (fun a q => ((allocatedReadProjection refreshed ⟨j,a.val⟩ q : ℤ) : ZMod N))
      spatial (kernel j) (block j) (fun z l => (selected ⟨j,z,l⟩ : ZMod N)) v o =
    allocatedCongruenceRankPolynomial inactive j
      (fun q => ((allocatedReadNoise f q : ℤ) : ZMod N))
      (fun j q i => ((allocatedReadDeck f j q i : ℤ) : ZMod N))
      (fun a q => ((allocatedReadProjection f ⟨j,a.val⟩ q : ℤ) : ZMod N))
      spatial (kernel j) (block j) (fun z l => (c ⟨j,z,l⟩ : ZMod N)) v o := by
  simp only [allocatedCongruenceIntegerSelectedCoefficients_reduce,
    allocatedCongruenceRankPolynomial_original]
  exact allocatedActualRefresh_original_congruence N inactive spatial kernel block f c j v o

theorem allocatedActualRefresh_rank_probability
    (N : ℕ) [NeZero N] (j : Fin m) (v : LayerSamplerVariables G I n B → ZMod N)
    (w : AllocatedCongruenceRankOutput X E inactive j → ZMod N) :
    allocatedCongruenceRankFailureProbability inactive j
      (fun q => ((allocatedReadNoise refreshed q : ℤ) : ZMod N))
      (fun j q i => ((allocatedReadDeck refreshed j q i : ℤ) : ZMod N))
      (fun a q => ((allocatedReadProjection refreshed ⟨j,a.val⟩ q : ℤ) : ZMod N))
      spatial (kernel j) (block j) (fun z l => (selected ⟨j,z,l⟩ : ZMod N)) v w =
    allocatedCongruenceRankFailureProbability inactive j
      (fun q => ((allocatedReadNoise f q : ℤ) : ZMod N))
      (fun j q i => ((allocatedReadDeck f j q i : ℤ) : ZMod N))
      (fun a q => ((allocatedReadProjection f ⟨j,a.val⟩ q : ℤ) : ZMod N))
      spatial (kernel j) (block j) (fun z l => (c ⟨j,z,l⟩ : ZMod N)) v w := by
  unfold allocatedCongruenceRankFailureProbability
  simp only [allocatedActualRefresh_rank_polynomial]

theorem allocatedActualRefresh_modulusBad
    (C : ℝ) (N : ℕ) [NeZero N] :
    allocatedCongruenceModulusBad inactive
      (allocatedReadNoise refreshed) (allocatedReadDeck refreshed)
      (fun j a => allocatedReadProjection refreshed ⟨j,a.val⟩) spatial kernel block
      C N (fun z => (selected z : ZMod N)) =
    allocatedCongruenceModulusBad inactive
      (allocatedReadNoise f) (allocatedReadDeck f)
      (fun j a => allocatedReadProjection f ⟨j,a.val⟩) spatial kernel block
      C N (fun z => (c z : ZMod N)) := by
  unfold allocatedCongruenceModulusBad
  simp only [allocatedActualRefresh_rank_probability]

theorem allocatedActualRefresh_rankBad
    (P : Finset ℕ) [∀ p : P, NeZero p.val] (C : ℝ) (p a : ℕ) :
    allocatedCongruenceRankBad inactive
      (allocatedReadNoise refreshed) (allocatedReadDeck refreshed)
      (fun j a => allocatedReadProjection refreshed ⟨j,a.val⟩) spatial kernel block
      P C p a selected =
    allocatedCongruenceRankBad inactive
      (allocatedReadNoise f) (allocatedReadDeck f)
      (fun j a => allocatedReadProjection f ⟨j,a.val⟩) spatial kernel block P C p a c := by
  unfold allocatedCongruenceRankBad smoothResiduePrimeBad
  apply propext
  apply exists_congr
  intro hp
  let : NeZero p := inferInstanceAs (NeZero (⟨p,hp⟩ : P).val)
  exact (allocatedActualRefresh_modulusBad inactive spatial kernel block f c C (p ^ a)).to_iff

theorem allocatedActualRefresh_badDepth
    (P : Finset ℕ) [∀ p : P, NeZero p.val] (A : ℕ → ℕ) (C : ℝ) (p : ℕ) :
    allocatedCongruenceBadDepth inactive
      (allocatedReadNoise refreshed) (allocatedReadDeck refreshed)
      (fun j a => allocatedReadProjection refreshed ⟨j,a.val⟩) spatial kernel block P A C p =
    largestTestedBadDepth A
      (allocatedCongruenceRankBad inactive
        (allocatedReadNoise f) (allocatedReadDeck f)
        (fun j a => allocatedReadProjection f ⟨j,a.val⟩) spatial kernel block P C) p c := by
  unfold allocatedCongruenceBadDepth largestTestedBadDepth
  simp only [allocatedActualRefresh_rankBad]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.RankPreparationIteration
noncomputable section
namespace OAI

section

namespace Erdos3.RankPreparationFamily

open VectorPolynomial
open scoped BigOperators

theorem exists_uniform_step {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
    {s D t T R : ℕ} {p δ : ℝ} (L : RankPreparationFamily I J s) (N : I → ℕ)
    (hp : 0 ≤ p) (hR : 1 ≤ R) (hRp : (R : ℝ) ≤ Real.exp p) (hδ : 0 < δ)
    (ht : t ≤ T) (hsize : L.Sized D t) (hheight : L.PreparedHeights p R)
    (hM : (preparationCoordinateCap s D T : ℝ) ≤ p)
    (hbad : ¬ ∀ u, HasLayerSamplingRank (u.val + 1) (fun i => (N i : ℝ)) R (L u).space (L u).poly)
    (f : (∀ i, Fin (N i)) → ℝ) :
    let M := preparationCoordinateCap s D T
    let Q := preparationModulusCap s M R p
    let C := preparationShrink s (Fintype.card I) M R p δ
    (∀ i, C ≤ N i) →
    ∃ (q : ℕ) (S : ResidueBoxSlice N q) (L' : RankPreparationFamily I J s)
      (ip : J → MvPolynomial I ℤ) (c : J → ℝ) (err : (∀ i, Fin (S.length i)) → J → ℝ),
      L'.potential + 1 ≤ L.potential ∧ L'.Sized D (t + 1) ∧ L'.PreparedHeights p R ∧
      0 < q ∧ q ≤ Q ∧ (∀ i, 0 < S.length i ∧ (N i : ℝ) ≤ C * S.length i) ∧
      ((𝔼 x, f x) ≤ 𝔼 x : (∀ i, Fin (S.length i)), f (S.point x)) ∧
      (∀ j, (ip j).totalDegree ≤ s) ∧ (∀ x j, |err x j| ≤ M * δ) ∧
      ∀ x j, L.value (fun i => ((S.point x i).val : ℝ)) j =
        L'.value (fun i => ((x i).val : ℝ)) j +
        (MvPolynomial.eval (fun i => ((x i).val : ℤ)) (ip j) : ℝ) + c j + err x j := by
  classical
  intro M Q C hlarge
  have hC := preparationShrink_one_le s (Fintype.card I) M hR hp hδ
  have hN (i : I) : 0 < N i := by
    have h := hC.trans (hlarge i)
    exact_mod_cast h
  push Not at hbad
  obtain ⟨u, hfail⟩ := hbad
  obtain ⟨hcoord, hcol, hrow⟩ := preparationCoordinateCap_bounds hsize ht u
  let He := rankCutDirectionHeight (Fintype.card (L u).Coord) (Fintype.card (L u).Column)
    (Fintype.card (L u).Row) (preparationHeight p (s - 1 - u.val)) R
  obtain ⟨heNext, heGlobal⟩ := preparation_section_bound L u hp hM hRp hcoord hcol hrow
  have hlargeStep (i : I) := preparation_large_side hp hδ (Nat.succ_le_of_lt u.isLt)
    heGlobal hcoord (hlarge i)
  have hcaps := preparation_step_caps s (Fintype.card I) M R u.val He
    (Fintype.card (L u).Coord) hp hδ (Nat.succ_le_of_lt u.isLt) heGlobal hcoord
  by_cases hu : u.val = 0
  · obtain ⟨a, e, q, S, ip, c, err, ha, heH, hpotential, hvalid, hq, hqbound, hlength,
      hscore, hip, herr, hid⟩ := exists_absorb_slice_step L u hu N
        (fun i => preparationHeight p (s - 1 - i.val)) (fun _ => preparationHeight_pos hp _)
        hR hδ hN hheight hfail f hlargeStep
    let L' := (L.absorb u a e).reindex S.polynomial
    refine ⟨q, S, L', ip, c, err, hpotential, (hsize.absorb u a e).reindex S.polynomial,
      hvalid, hq, hqbound.trans hcaps.1, ?_, hscore, ?_, ?_, hid⟩
    · intro i
      exact ⟨(hlength i).1, preparation_side_loss hp hδ (Nat.succ_le_of_lt u.isLt)
        heGlobal hcoord hqbound (Nat.cast_nonneg _) (hlength i).2⟩
    · intro j
      exact (hip j).trans (Nat.succ_le_of_lt u.isLt)
    · intro x j
      exact (herr x j).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcoord) hδ.le)
  · let v : Fin s := ⟨u.val - 1, by omega⟩
    have hlevel : u.val = v.val + 1 := by dsimp [v]; omega
    obtain ⟨a, e, q, S, l, ip, c, err, ha, heH, hpotential, hvalid, hq, hqbound, hlength,
      hscore, hip, herr, hid⟩ := exists_descend_slice_step L u v hlevel N
        (fun i => preparationHeight p (s - 1 - i.val)) (fun _ => preparationHeight_pos hp _)
        hR hδ hN hheight hfail f hlargeStep
    let L' := (L.descend u v a e l).reindex S.polynomial
    refine ⟨q, S, L', ip, c, err, hpotential,
      (hsize.descend u v hlevel a e l).reindex S.polynomial, ?_, hq,
      hqbound.trans hcaps.1, ?_, hscore, ?_, ?_, hid⟩
    · intro i
      apply (hvalid i).mono_height
      split_ifs with hi
      · subst i
        apply max_le le_rfl
        have hd : s - 1 - v.val = (s - 1 - u.val) + 1 := by omega
        rwa [hd]
      · exact le_rfl
    · intro i
      exact ⟨(hlength i).1, preparation_side_loss hp hδ (Nat.succ_le_of_lt u.isLt)
        heGlobal hcoord hqbound (Nat.cast_nonneg _) (hlength i).2⟩
    · intro j
      exact (hip j).trans (Nat.succ_le_of_lt u.isLt)
    · intro x j
      exact (herr x j).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcoord) hδ.le)

end Erdos3.RankPreparationFamily

end

section

namespace Erdos3.RankPreparationFamily

open VectorPolynomial
open scoped BigOperators

theorem exists_prepared_family {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
    {s D t T R : ℕ} {p δ : ℝ} (r : ℕ) (L : RankPreparationFamily I J s) (N : I → ℕ)
    (hp : 0 ≤ p) (hR : 1 ≤ R) (hRp : (R : ℝ) ≤ Real.exp p) (hδ : 0 < δ)
    (hpot : L.potential ≤ r) (ht : t + r ≤ T)
    (hsize : L.Sized D t) (hheight : L.PreparedHeights p R)
    (hM : (preparationCoordinateCap s D T : ℝ) ≤ p)
    (f : (∀ i, Fin (N i)) → ℝ) :
    let M := preparationCoordinateCap s D T
    let Q := preparationModulusCap s M R p
    let C := preparationShrink s (Fintype.card I) M R p δ
    (∀ i, C ^ (r + 1) ≤ N i) →
    ∃ (q : ℕ) (S : ResidueBoxSlice N q) (L' : RankPreparationFamily I J s)
      (ip : J → MvPolynomial I ℤ) (c : J → ℝ) (err : (∀ i, Fin (S.length i)) → J → ℝ),
      L'.potential ≤ L.potential ∧ L'.Sized D (t + r) ∧ L'.PreparedHeights p R ∧
      (∀ u, HasLayerSamplingRank (u.val + 1) (fun i => (S.length i : ℝ)) R (L' u).space (L' u).poly) ∧
      0 < q ∧ q ≤ Q ^ r ∧ (∀ i, 0 < S.length i ∧ (N i : ℝ) ≤ C ^ r * S.length i) ∧
      ((𝔼 x, f x) ≤ 𝔼 x : (∀ i, Fin (S.length i)), f (S.point x)) ∧
      (∀ j, (ip j).totalDegree ≤ s) ∧ (∀ x j, |err x j| ≤ r * M * δ) ∧
      ∀ x j, L.value (fun i => ((S.point x i).val : ℝ)) j =
        L'.value (fun i => ((x i).val : ℝ)) j +
        (MvPolynomial.eval (fun i => ((x i).val : ℤ)) (ip j) : ℝ) + c j + err x j := by
  classical
  intro M Q C hlarge
  induction r using Nat.strong_induction_on generalizing t L N with
  | ind r ih =>
    have hC : 1 ≤ C := preparationShrink_one_le s (Fintype.card I) M hR hp hδ
    have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC
    have hQ : 1 ≤ Q := Nat.mul_pos hR (pow_pos (preparationHeight_pos hp s) M)
    have hN (i : I) : 0 < N i := by
      have hn : (1 : ℝ) ≤ N i := (one_le_pow₀ hC).trans (hlarge i)
      exact_mod_cast hn
    by_cases hgood : ∀ u, HasLayerSamplingRank (u.val + 1) (fun i => (N i : ℝ)) R (L u).space (L u).poly
    · refine ⟨1, ResidueBoxSlice.identity N, L, fun _ => 0, fun _ => 0, fun _ _ => 0,
        le_rfl, hsize.mono (Nat.le_add_right t r), hheight, hgood, by omega,
        one_le_pow₀ hQ, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        refine ⟨hN i, ?_⟩
        exact le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ hC)
      · change (𝔼 x, f x) ≤ 𝔼 x : (∀ i, Fin (N i)), f ((ResidueBoxSlice.identity N).point x)
        simp only [ResidueBoxSlice.identity_point, le_refl]
      · intro j
        simp
      · intro x j
        simp only [abs_zero]
        positivity
      · intro x j
        change (∀ i, Fin (N i)) at x
        simp only [ResidueBoxSlice.identity_point, map_zero, Int.cast_zero, add_zero]
    · have hside (i : I) : C ≤ N i := by
        have hpow : C ≤ C ^ (r + 1) := by
          simpa only [pow_one] using pow_le_pow_right₀ hC (Nat.le_add_left 1 r)
        exact hpow.trans (hlarge i)
      obtain ⟨q₁, S₁, L₁, ip₁, c₁, e₁, hdrop, hsize₁, hheight₁, hq₁, hq₁bound,
        hlength₁, hscore₁, hip₁, he₁, hid₁⟩ :=
        exists_uniform_step L N hp hR hRp hδ (by omega) hsize hheight hM hgood f hside
      have hr : 0 < r := by omega
      obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
      subst r
      have hnext (i : I) : C ^ (r' + 1) ≤ S₁.length i := by
        apply le_of_mul_le_mul_left (a := C) _ hCpos
        calc
          C * C ^ (r' + 1) = C ^ (r' + 1 + 1) := by rw [pow_succ]; ring
          _ ≤ N i := hlarge i
          _ ≤ C * S₁.length i := (hlength₁ i).2
      obtain ⟨q₂, S₂, L₂, ip₂, c₂, e₂, hpot₂, hsize₂, hheight₂, hgood₂, hq₂,
        hq₂bound, hlength₂, hscore₂, hip₂, he₂, hid₂⟩ :=
        ih r' (Nat.lt_succ_self r') L₁ S₁.length (by omega) (by omega) hsize₁ hheight₁
          (fun x => f (S₁.point x)) hnext
      refine ⟨q₁ * q₂, S₁.comp S₂, L₂,
        fun j => S₂.reindexInteger (ip₁ j) + ip₂ j, fun j => c₁ j + c₂ j,
        fun x j => e₁ (S₂.point x) j + e₂ x j,
        hpot₂.trans (by omega), ?_, hheight₂, hgood₂, Nat.mul_pos hq₁ hq₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · convert hsize₂ using 1; omega
      · calc
          q₁ * q₂ ≤ Q * Q ^ r' := Nat.mul_le_mul hq₁bound hq₂bound
          _ = Q ^ (r' + 1) := by rw [pow_succ]; ring
      · intro i
        refine ⟨(hlength₂ i).1, ?_⟩
        calc
          (N i : ℝ) ≤ C * S₁.length i := (hlength₁ i).2
          _ ≤ C * (C ^ r' * S₂.length i) := mul_le_mul_of_nonneg_left (hlength₂ i).2 hCpos.le
          _ = C ^ (r' + 1) * (S₁.comp S₂).length i := by
            change C * (C ^ r' * (S₂.length i : ℝ)) = C ^ (r' + 1) * S₂.length i
            rw [pow_succ]
            ring
      · change (𝔼 x, f x) ≤ 𝔼 x : (∀ i, Fin (S₂.length i)), f ((S₁.comp S₂).point x)
        simpa only [ResidueBoxSlice.comp_point] using hscore₁.trans hscore₂
      · intro j
        exact (MvPolynomial.totalDegree_add _ _).trans
          (max_le (S₂.reindexInteger_degree _ (hip₁ j)) (hip₂ j))
      · intro x j
        calc
          |e₁ (S₂.point x) j + e₂ x j| ≤ |e₁ (S₂.point x) j| + |e₂ x j| := abs_add_le _ _
          _ ≤ M * δ + r' * M * δ := add_le_add (he₁ _ _) (he₂ _ _)
          _ = (r' + 1 : ℕ) * M * δ := by push_cast; ring
      · exact compose_slice_identity S₁ S₂ ip₁ ip₂ c₁ c₂ e₁ e₂ hid₁ hid₂

end Erdos3.RankPreparationFamily

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.AllocatedModularRankAffineFullWitness
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} {L : ℕ}

theorem allocatedCongruenceIntegerSelectedCoefficients_read
    (inactive : LayerSamplerAxis I n → Prop)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j, a.val⟩)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ) :
    allocatedCongruenceIntegerSelectedCoefficients inactive
      (allocatedReadNoise f) (allocatedReadDeck f)
      (fun j a => allocatedReadProjection f ⟨j, a.val⟩) spatial kernel block =
      f ∘ allocatedCongruenceActualCoefficientEmbedding inactive spatial kernel block := by
  funext s
  rcases s with ⟨j, (x | i | a), l⟩ <;> rfl

theorem allocatedCongruenceIntegerSelectedCoefficients_refresh
    (inactive : LayerSamplerAxis I n → Prop)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ (j : Fin m) (a : AllocatedDegreeActiveAxis inactive j), Fin L ↪ B ⟨j, a.val⟩)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (c : AllocatedCongruenceCoefficientIndex X E inactive L → ℤ) :
    let refreshed := Function.extend
      (allocatedCongruenceActualCoefficientEmbedding inactive spatial kernel block) c f
    allocatedCongruenceIntegerSelectedCoefficients inactive
      (allocatedReadNoise refreshed) (allocatedReadDeck refreshed)
      (fun j a => allocatedReadProjection refreshed ⟨j, a.val⟩) spatial kernel block = c := by
  dsimp only
  rw [allocatedCongruenceIntegerSelectedCoefficients_read]
  funext s
  exact (allocatedCongruenceActualCoefficientEmbedding inactive spatial kernel block).injective.extend_apply
    c f s

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} {L : ℕ}
    [Fintype G] [Fintype X] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
    [∀ a, Fintype (B a)]

def allocatedResidueModulusBad
    (inactive : LayerSamplerAxis I n → Prop) (C : ℝ) (M : ℕ) [NeZero M]
    (f : AllocatedActualCoefficientIndex G X I E n B → ZMod M) : Prop :=
  ∃ v : LayerSamplerVariables G I n B → ZMod M, ∃ j : Fin m,
    ∃ w : AllocatedCongruenceRankOutput X E inactive j → ZMod M,
      (∃ o, IsUnit (w o)) ∧ (M : ℝ) ^ (-C) <
        (𝔼 u : Fin j.val → LayerSamplerLongVariables inactive G B → ZMod M,
          if polynomialLinearRow (polynomialIterDifference j.val
            (∑ o, w o • allocatedOriginalTaggedTop inactive j
              (allocatedReadNoise f) (allocatedReadDeck f)
              (fun a => allocatedReadProjection f ⟨j,a.val⟩) v
              (allocatedCongruenceOutputEmbedding inactive j o)) u) = 0 then 1 else 0)

def allocatedActualModulusBad
    (inactive : LayerSamplerAxis I n → Prop)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, b.val⟩)
    (C : ℝ) (M : ℕ) [NeZero M]
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ) : Prop :=
  allocatedCongruenceModulusBad inactive (allocatedReadNoise f) (allocatedReadDeck f)
    (fun j a => allocatedReadProjection f ⟨j,a.val⟩) spatial kernel block C M
    (fun z => (allocatedCongruenceIntegerSelectedCoefficients inactive
      (allocatedReadNoise f) (allocatedReadDeck f)
      (fun j a => allocatedReadProjection f ⟨j,a.val⟩) spatial kernel block z : ZMod M))

theorem allocatedActualModulusBad_eq_residue
    (inactive : LayerSamplerAxis I n → Prop)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, b.val⟩)
    (C : ℝ) (M : ℕ) [NeZero M]
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ) :
    allocatedActualModulusBad inactive spatial kernel block C M f =
      allocatedResidueModulusBad inactive C M (fun i => (f i : ZMod M)) := by
  unfold allocatedActualModulusBad allocatedCongruenceModulusBad
    allocatedCongruenceRankFailureProbability allocatedResidueModulusBad
  simp only [allocatedCongruenceIntegerSelectedCoefficients_reduce,
    allocatedCongruenceRankPolynomial_original]
  rfl

theorem allocatedActualModulusBad_congr_residue
    (inactive : LayerSamplerAxis I n → Prop)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, b.val⟩)
    (C : ℝ) (M : ℕ) [NeZero M]
    (f g : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (hfg : ∀ i, (f i : ZMod M) = (g i : ZMod M)) :
    allocatedActualModulusBad inactive spatial kernel block C M f ↔
      allocatedActualModulusBad inactive spatial kernel block C M g := by
  rw [allocatedActualModulusBad_eq_residue, allocatedActualModulusBad_eq_residue]
  exact (congrArg (allocatedResidueModulusBad inactive C M) (funext hfg)).to_iff

def allocatedResiduePrimePowerWitness
    (inactive : LayerSamplerAxis I n → Prop) (C : ℝ)
    (P : Finset ℕ) [∀ p : P, NeZero p.val] (A : ℕ → ℕ)
    (M : ℕ) (hdiv : ∀ p : P, p.val ^ A p.val ∣ M)
    (fM : AllocatedActualCoefficientIndex G X I E n B → ZMod M) : Prop :=
  ∀ p : P, allocatedResidueModulusBad inactive C (p.val ^ A p.val)
    (fun i => ZMod.castHom (hdiv p) (ZMod (p.val ^ A p.val)) (fM i))

theorem allocatedResiduePrimePowerWitness_iff_actual
    (inactive : LayerSamplerAxis I n → Prop)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, b.val⟩)
    (C : ℝ) (P : Finset ℕ) [∀ p : P, NeZero p.val] (A : ℕ → ℕ)
    (M : ℕ) (hdiv : ∀ p : P, p.val ^ A p.val ∣ M)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ) :
    allocatedResiduePrimePowerWitness inactive C P A M hdiv (fun i => (f i : ZMod M)) ↔
      ∀ p : P, allocatedActualModulusBad inactive spatial kernel block C (p.val ^ A p.val) f := by
  unfold allocatedResiduePrimePowerWitness
  apply forall_congr'
  intro p
  rw [allocatedActualModulusBad_eq_residue]
  have hcast : (fun i => ZMod.castHom (hdiv p) (ZMod (p.val ^ A p.val)) (f i : ZMod M)) =
      (fun i => (f i : ZMod (p.val ^ A p.val))) := by
    funext i
    exact map_intCast _ _
  rw [hcast]

omit [Fintype X] [∀ j, Fintype (E j)] in

theorem allocatedOriginalCongruenceTop_congr_outputs
    (inactive : LayerSamplerAxis I n → Prop) (M : ℕ)
    (f g : AllocatedActualCoefficientIndex G X I E n B → ZMod M)
    (hnoise : allocatedReadNoise f = allocatedReadNoise g)
    (hdeck : allocatedReadDeck f = allocatedReadDeck g)
    (hinteger : ∀ (j : Fin m) (i : Fin (n j)),
      allocatedReadProjection f ⟨j,Sum.inr i⟩ = allocatedReadProjection g ⟨j,Sum.inr i⟩)
    (j : Fin m) (v : LayerSamplerVariables G I n B → ZMod M)
    (o : AllocatedCongruenceRankOutput X E inactive j) :
    allocatedOriginalTaggedTop inactive j (allocatedReadNoise f) (allocatedReadDeck f)
      (fun a => allocatedReadProjection f ⟨j,a.val⟩) v
      (allocatedCongruenceOutputEmbedding inactive j o) =
    allocatedOriginalTaggedTop inactive j (allocatedReadNoise g) (allocatedReadDeck g)
      (fun a => allocatedReadProjection g ⟨j,a.val⟩) v
      (allocatedCongruenceOutputEmbedding inactive j o) := by
  rcases o with x | i | a
  · simp only [allocatedCongruenceOutputEmbedding_spatial, allocatedOriginalTaggedTop, hnoise]
  · simp only [allocatedCongruenceOutputEmbedding_deck, allocatedOriginalTaggedTop, hdeck]
  · simp only [allocatedCongruenceOutputEmbedding_integer, allocatedOriginalTaggedTop, hinteger]

theorem allocatedResidueModulusBad_congr_outputs
    (inactive : LayerSamplerAxis I n → Prop) (C : ℝ) (M : ℕ) [NeZero M]
    (f g : AllocatedActualCoefficientIndex G X I E n B → ZMod M)
    (hnoise : allocatedReadNoise f = allocatedReadNoise g)
    (hdeck : allocatedReadDeck f = allocatedReadDeck g)
    (hinteger : ∀ (j : Fin m) (i : Fin (n j)),
      allocatedReadProjection f ⟨j,Sum.inr i⟩ = allocatedReadProjection g ⟨j,Sum.inr i⟩) :
    allocatedResidueModulusBad inactive C M f = allocatedResidueModulusBad inactive C M g := by
  unfold allocatedResidueModulusBad
  simp only [allocatedOriginalCongruenceTop_congr_outputs inactive M f g hnoise hdeck hinteger]

theorem allocatedResiduePrimePowerWitness_congr_outputs
    (inactive : LayerSamplerAxis I n → Prop) (C : ℝ)
    (P : Finset ℕ) [∀ p : P, NeZero p.val] (A : ℕ → ℕ)
    (M : ℕ) (hdiv : ∀ p : P, p.val ^ A p.val ∣ M)
    (f g : AllocatedActualCoefficientIndex G X I E n B → ZMod M)
    (hnoise : allocatedReadNoise f = allocatedReadNoise g)
    (hdeck : allocatedReadDeck f = allocatedReadDeck g)
    (hinteger : ∀ (j : Fin m) (i : Fin (n j)),
      allocatedReadProjection f ⟨j,Sum.inr i⟩ = allocatedReadProjection g ⟨j,Sum.inr i⟩) :
    allocatedResiduePrimePowerWitness inactive C P A M hdiv f =
      allocatedResiduePrimePowerWitness inactive C P A M hdiv g := by
  unfold allocatedResiduePrimePowerWitness
  apply propext
  apply forall_congr'
  intro p
  apply Eq.to_iff
  apply allocatedResidueModulusBad_congr_outputs
  · funext q
    exact congrArg (ZMod.castHom (hdiv p) (ZMod (p.val ^ A p.val))) (congrFun hnoise q)
  · funext j q i
    exact congrArg (ZMod.castHom (hdiv p) (ZMod (p.val ^ A p.val)))
      (congrFun (congrFun (congrFun hdeck j) q) i)
  · intro j i
    funext q
    exact congrArg (ZMod.castHom (hdiv p) (ZMod (p.val ^ A p.val))) (congrFun (hinteger j i) q)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} {L : ℕ}
    [Fintype G] [Fintype X] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
    [∀ a, Fintype (B a)]
variable (inactive : LayerSamplerAxis I n → Prop)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, b.val⟩)
    (P : Finset ℕ) [∀ p : P, NeZero p.val] (C : ℝ)

def allocatedActualPrimeBad (p a : ℕ)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ) : Prop :=
  ∃ hp : p ∈ P, letI : NeZero p := inferInstanceAs (NeZero (⟨p, hp⟩ : P).val)
    allocatedActualModulusBad inactive spatial kernel block C (p ^ a) f

theorem allocatedActualPrimeBad_iff_modulusBad (p : P) (a : ℕ)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ) :
    allocatedActualPrimeBad inactive spatial kernel block P C p.val a f ↔
      allocatedActualModulusBad inactive spatial kernel block C (p.val ^ a) f := by
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨p.property, h⟩

theorem allocatedActualPrimeBad_eq_rankBad (p a : ℕ)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ) :
    allocatedActualPrimeBad inactive spatial kernel block P C p a f =
      allocatedCongruenceRankBad inactive (allocatedReadNoise f) (allocatedReadDeck f)
        (fun j a => allocatedReadProjection f ⟨j, a.val⟩) spatial kernel block P C p a
        (allocatedCongruenceIntegerSelectedCoefficients inactive
          (allocatedReadNoise f) (allocatedReadDeck f)
          (fun j a => allocatedReadProjection f ⟨j, a.val⟩) spatial kernel block) := rfl

theorem allocatedActualPrimeBad_false_of_notMem {p : ℕ} (hp : p ∉ P) (a : ℕ)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ) :
    ¬ allocatedActualPrimeBad inactive spatial kernel block P C p a f := by
  rintro ⟨h, _⟩
  exact hp h

theorem allocatedActualPrimeBad_depth (A : ℕ → ℕ) (p : ℕ)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ) :
    largestTestedBadDepth A (allocatedActualPrimeBad inactive spatial kernel block P C) p f =
      allocatedCongruenceBadDepth inactive (allocatedReadNoise f) (allocatedReadDeck f)
        (fun j a => allocatedReadProjection f ⟨j, a.val⟩) spatial kernel block P A C p := by
  unfold allocatedCongruenceBadDepth largestTestedBadDepth
  apply congrArg (fun t : Finset ℕ => t.sup id)
  apply Finset.filter_congr
  intro a _
  exact (allocatedActualPrimeBad_eq_rankBad inactive spatial kernel block P C p a f).to_iff

theorem allocatedActualPrimeBad_prescribedDeep_eq (cutoff : ℕ → ℕ) (p a : ℕ)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ) :
    prescribedDeepBad cutoff (allocatedActualPrimeBad inactive spatial kernel block P C) p a f =
      prescribedDeepBad cutoff
        (allocatedCongruenceRankBad inactive (allocatedReadNoise f) (allocatedReadDeck f)
          (fun j a => allocatedReadProjection f ⟨j, a.val⟩) spatial kernel block P C) p a
        (allocatedCongruenceIntegerSelectedCoefficients inactive
          (allocatedReadNoise f) (allocatedReadDeck f)
          (fun j a => allocatedReadProjection f ⟨j, a.val⟩) spatial kernel block) := rfl

theorem allocatedActualPrimeBad_deep_depth (A cutoff : ℕ → ℕ) (p : ℕ)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ) :
    largestTestedBadDepth A
      (prescribedDeepBad cutoff (allocatedActualPrimeBad inactive spatial kernel block P C)) p f =
      largestTestedBadDepth A
        (prescribedDeepBad cutoff
          (allocatedCongruenceRankBad inactive (allocatedReadNoise f) (allocatedReadDeck f)
            (fun j a => allocatedReadProjection f ⟨j, a.val⟩) spatial kernel block P C)) p
        (allocatedCongruenceIntegerSelectedCoefficients inactive
          (allocatedReadNoise f) (allocatedReadDeck f)
          (fun j a => allocatedReadProjection f ⟨j, a.val⟩) spatial kernel block) := by
  unfold largestTestedBadDepth
  apply congrArg (fun t : Finset ℕ => t.sup id)
  apply Finset.filter_congr
  intro a _
  exact (allocatedActualPrimeBad_prescribedDeep_eq inactive spatial kernel block P C cutoff p a f).to_iff

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical
open FiniteProbabilityWeights

private theorem affineWitness_uniform_le (Y : Type*) (f g : Fintype Y)
    [Nonempty Y] (F : Y → Prop) (r : ℝ)
    (h : @eventProbability Y f (@uniform Y f _) F ≤ r) :
    @eventProbability Y g (@uniform Y g _) F ≤ r := by
  cases Subsingleton.elim f g
  exact h

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} {L : ℕ}
    [Fintype G] [Fintype X] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
    [∀ a, Fintype (B a)]

noncomputable local instance affineWitnessSmoothIndexFintype (inactive : LayerSamplerAxis I n → Prop) :
    Fintype (AllocatedSmoothRankCoefficientIndex X inactive L) := inferInstance
noncomputable local instance affineWitnessDeckIndexFintype :
    Fintype (AllocatedDeckRankCoefficientIndex E L) := inferInstance
noncomputable local instance affineWitnessDeckIndexDecidableEq :
    DecidableEq (AllocatedDeckRankCoefficientIndex E L) := Classical.decEq _
noncomputable local instance affineWitnessCongruenceIndexFintype (inactive : LayerSamplerAxis I n → Prop) :
    Fintype (AllocatedCongruenceCoefficientIndex X E inactive L) := inferInstance
noncomputable local instance affineWitnessCongruenceIndexDecidableEq (inactive : LayerSamplerAxis I n → Prop) :
    DecidableEq (AllocatedCongruenceCoefficientIndex X E inactive L) := Classical.decEq _

variable (inactive : LayerSamplerAxis I n → Prop)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (r : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, b.val⟩)

def allocatedAffineMixedModulusBad (stride : X → ℕ)
    (offset : AllocatedCongruenceCoefficientIndex X E inactive L → ℤ)
    (C : ℝ) (M : ℕ) [NeZero M]
    (x : (AllocatedSmoothRankCoefficientIndex X inactive L ⊕
      AllocatedDeckRankCoefficientIndex E L) → ZMod M) : Prop :=
  allocatedCongruenceModulusBad inactive noise r projection spatial kernel block C M
    (allocatedCongruenceAffineCoefficients inactive (fun x => (stride x : ZMod M))
      (fun j => (offset j : ZMod M)) (allocatedMixedCoefficientEquiv inactive L (ZMod M) x))

theorem allocatedAffineMixedModulusBad_probability {p a D : ℕ} [NeZero p]
    (hm : 0 < m) (hp : p.Prime) (ha : 0 < a)
    (hD : Fintype.card X + ∑ j : Fin m, (Fintype.card (E j) + n j) ≤ D)
    (stride : X → ℕ) (hstride : ∀ x, 0 < stride x)
    (hdeep : ∀ x, 2 * (stride x).factorization p ≤ a)
    (offset : AllocatedCongruenceCoefficientIndex X E inactive L → ℤ)
    {C : ℝ} (hC : 0 ≤ C)
    (hlarge : modularCoefficientPrimeThreshold m ≤ p ^ a)
    (hL : ⌈2 * (C + D + 10) / modularRankSmallBallExponent m⌉₊ ≤ L) :
    (uniform ((AllocatedSmoothRankCoefficientIndex X inactive L ⊕
      AllocatedDeckRankCoefficientIndex E L) → ZMod (p ^ a))).eventProbability
        (allocatedAffineMixedModulusBad inactive noise r projection spatial kernel block
          stride offset C (p ^ a)) ≤ 1 / ((p ^ a : ℕ) : ℝ) ^ 10 := by
  have he := allocatedMixedCoefficient_uniform_event (X := X) (E := E) inactive L (p ^ a)
    (fun c => allocatedCongruenceModulusBad inactive noise r projection spatial kernel block C (p ^ a)
      (allocatedCongruenceAffineCoefficients inactive (fun x => (stride x : ZMod (p ^ a)))
        (fun j => (offset j : ZMod (p ^ a))) c))
  have hs := allocatedCongruenceModulusBad_affine_probability inactive noise r projection
    spatial kernel block hm hp ha hD stride hstride hdeep
    (fun j => (offset j : ZMod (p ^ a))) hC hlarge hL
  have hb := he.le.trans (affineWitness_uniform_le _ _ _ _ _ hs)
  exact affineWitness_uniform_le _ _ _ _ _ hb

theorem allocatedAffineMixed_primePower_event {N D : ℕ} [NeZero N]
    (hm : 0 < m) (stride : X → ℕ) (hstride : ∀ x, 0 < stride x)
    (offset : AllocatedCongruenceCoefficientIndex X E inactive L → ℤ)
    (center width : AllocatedSmoothRankCoefficientIndex X inactive L → ℝ)
    (hwidth : ∀ j, 0 < width j) (hZ : 0 < shiftedSmoothProductMass center width)
    (P : Finset ℕ) (A : ℕ → ℕ) [∀ p : P, NeZero p.val]
    (hprime : ∀ p ∈ P, p.Prime) (hcover : ∀ p ∈ P, p ^ A p ∣ N)
    (hpositive : ∀ p ∈ P, 0 < A p)
    (hdeep : ∀ p ∈ P, ∀ x, 2 * (stride x).factorization p ≤ A p)
    (hD : Fintype.card X + ∑ j : Fin m, (Fintype.card (E j) + n j) ≤ D)
    {C : ℝ} (hC : 0 ≤ C)
    (hL : ⌈2 * (C + D + 10) / modularRankSmallBallExponent m⌉₊ ≤ L)
    (hthreshold : ∀ p ∈ P, modularCoefficientPrimeThreshold m ≤ p ^ A p)
    (hlarge : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) *
      (∏ p : P, p.val ^ A p.val) ≤ width j) :
    ((shiftedSmoothProductFiniteWeights center width hwidth hZ).prod
      (uniform (AllocatedDeckRankCoefficientIndex E L → ZMod N))).eventProbability
      (fun x => ∀ p : P, allocatedCongruenceModulusBad inactive noise r projection spatial kernel block
        C (p.val ^ A p.val) (fun j =>
          (allocatedMixedAffineSelectedValues inactive (fun x => (stride x : ℤ)) offset
            x.1.val x.2 j : ZMod (p.val ^ A p.val)))) ≤
      1 / ((∏ p : P, p.val ^ A p.val : ℕ) : ℝ) ^ 10 +
        ∑ j, 16 * (probabilityProfileLipschitz : ℝ) *
          (∏ p : P, p.val ^ A p.val) / width j := by
  have h := mixedSmoothUniform_primePower_event (N := N) center width hwidth hZ P A
    hprime hcover
    (fun p => allocatedAffineMixedModulusBad inactive noise r projection spatial kernel block
      stride offset C (p.val ^ A p.val))
    (fun p => by
      have ht := allocatedAffineMixedModulusBad_probability inactive noise r projection spatial kernel block
        hm (hprime p p.property) (hpositive p p.property) hD stride hstride (hdeep p p.property)
        offset hC (hthreshold p p.property) hL
      exact affineWitness_uniform_le _ _ _ _ _ ht)
    hlarge
  simpa only [allocatedAffineMixedModulusBad, allocatedMixedAffineSelectedValues_natCast] using h

theorem allocatedAffineMixedActual_primePower_event
    (fixed : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    {N D : ℕ} [NeZero N]
    (hm : 0 < m) (stride : X → ℕ) (hstride : ∀ x, 0 < stride x)
    (offset : AllocatedCongruenceCoefficientIndex X E inactive L → ℤ)
    (center width : AllocatedSmoothRankCoefficientIndex X inactive L → ℝ)
    (hwidth : ∀ j, 0 < width j) (hZ : 0 < shiftedSmoothProductMass center width)
    (P : Finset ℕ) (A : ℕ → ℕ) [∀ p : P, NeZero p.val]
    (hprime : ∀ p ∈ P, p.Prime) (hcover : ∀ p ∈ P, p ^ A p ∣ N)
    (hpositive : ∀ p ∈ P, 0 < A p)
    (hdeep : ∀ p ∈ P, ∀ x, 2 * (stride x).factorization p ≤ A p)
    (hD : Fintype.card X + ∑ j : Fin m, (Fintype.card (E j) + n j) ≤ D)
    {C : ℝ} (hC : 0 ≤ C)
    (hL : ⌈2 * (C + D + 10) / modularRankSmallBallExponent m⌉₊ ≤ L)
    (hthreshold : ∀ p ∈ P, modularCoefficientPrimeThreshold m ≤ p ^ A p)
    (hlarge : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) *
      (∏ p : P, p.val ^ A p.val) ≤ width j) :
    ((shiftedSmoothProductFiniteWeights center width hwidth hZ).prod
      (uniform (AllocatedDeckRankCoefficientIndex E L → ZMod N))).eventProbability
      (fun x => ∀ p : P, allocatedActualModulusBad inactive spatial kernel block C (p.val ^ A p.val)
        (Function.extend (allocatedCongruenceActualCoefficientEmbedding inactive spatial kernel block)
          (allocatedMixedAffineSelectedValues inactive (fun x => (stride x : ℤ)) offset x.1.val x.2) fixed)) ≤
      1 / ((∏ p : P, p.val ^ A p.val : ℕ) : ℝ) ^ 10 +
        ∑ j, 16 * (probabilityProfileLipschitz : ℝ) *
          (∏ p : P, p.val ^ A p.val) / width j := by
  have h := allocatedAffineMixed_primePower_event inactive
    (allocatedReadNoise fixed) (allocatedReadDeck fixed)
    (fun j a => allocatedReadProjection fixed ⟨j,a.val⟩) spatial kernel block hm stride hstride offset
    center width hwidth hZ P A hprime hcover hpositive hdeep hD hC hL hthreshold hlarge
  simpa only [allocatedActualModulusBad, allocatedActualRefresh_modulusBad] using h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical
open FiniteProbabilityWeights
attribute [local irreducible] allocatedActualModulusBad allocatedMixedFullArray independentProductPMF

private theorem affine_decide_eq_classical (p : Prop) [d : Decidable p] :
    @decide p d = @decide p (Classical.propDecidable p) := by
  cases Subsingleton.elim d (Classical.propDecidable p)
  rfl

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} {L : ℕ}
    [Fintype G] [Fintype X] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
    [∀ a, Fintype (B a)]

noncomputable local instance affineFullWitnessSmoothFintype :
    Fintype (AllocatedFullSmoothCoefficientIndex G X I n B) := inferInstance
noncomputable local instance affineFullWitnessSmoothDecidableEq :
    DecidableEq (AllocatedFullSmoothCoefficientIndex G X I n B) := Classical.decEq _
noncomputable local instance affineFullWitnessSelectedSmoothDecidableEq (inactive : LayerSamplerAxis I n → Prop) :
    DecidableEq (AllocatedSmoothRankCoefficientIndex X inactive L) := Classical.decEq _
noncomputable local instance affineFullWitnessDeckFintype :
    Fintype (CoefficientDeckScalarIndex (LayerSamplerVariables G I n B) E) := inferInstance
noncomputable local instance affineFullWitnessDeckDecidableEq :
    DecidableEq (CoefficientDeckScalarIndex (LayerSamplerVariables G I n B) E) := Classical.decEq _
noncomputable local instance affineFullWitnessSelectedSmoothFintype (inactive : LayerSamplerAxis I n → Prop) :
    Fintype (AllocatedSmoothRankCoefficientIndex X inactive L) := inferInstance
noncomputable local instance affineFullWitnessSelectedDeckFintype :
    Fintype (AllocatedDeckRankCoefficientIndex E L) := inferInstance
noncomputable local instance affineFullWitnessSelectedDeckDecidableEq :
    DecidableEq (AllocatedDeckRankCoefficientIndex E L) := Classical.decEq _

theorem allocatedAffineProductMixed_primePower_event
    (inactive : LayerSamplerAxis I n → Prop)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, b.val⟩)
    (continuous : AllocatedFullContinuousCoefficientIndex G I n B → ℤ)
    (stride : X → ℕ) (hstride : ∀ x, 0 < stride x)
    (residue : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (laws : AllocatedFullSmoothCoefficientIndex G X I n B → PMF ℤ)
    {N D : ℕ} [NeZero N] (hm : 0 < m)
    (center width : AllocatedSmoothRankCoefficientIndex X inactive L → ℝ)
    (hwidth : ∀ j, 0 < width j) (hZ : 0 < shiftedSmoothProductMass center width)
    (hcoordinate : ∀ i, laws (allocatedSmoothFullEmbedding inactive spatial block i) =
      shiftedSmoothCoefficientPMF (center i) (width i) (hwidth i)
        (shiftedSmoothProductMass_coordinate_pos center width hwidth hZ i))
    (P : Finset ℕ) (A : ℕ → ℕ) [∀ p : P, NeZero p.val]
    (hprime : ∀ p ∈ P, p.Prime) (hcover : ∀ p ∈ P, p ^ A p ∣ N)
    (hpositive : ∀ p ∈ P, 0 < A p)
    (hdeep : ∀ p ∈ P, ∀ x, 2 * (stride x).factorization p ≤ A p)
    (hD : Fintype.card X + ∑ j : Fin m, (Fintype.card (E j) + n j) ≤ D)
    {C : ℝ} (hC : 0 ≤ C)
    (hL : ⌈2 * (C + D + 10) / modularRankSmallBallExponent m⌉₊ ≤ L)
    (hthreshold : ∀ p ∈ P, modularCoefficientPrimeThreshold m ≤ p ^ A p)
    (hlarge : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) *
      (∏ p : P, p.val ^ A p.val) ≤ width j) :
    (((independentProductPMF laws).bind
      (fun x => (PMF.uniformOnFinite
        (CoefficientDeckScalarIndex (LayerSamplerVariables G I n B) E → ZMod N)).map
        (fun deck => decide (∀ p : P,
          allocatedActualModulusBad inactive spatial kernel block C (p.val ^ A p.val)
            (allocatedMixedFullArray (allocatedFullSmoothAffine (fun x => (stride x : ℤ)) residue x)
            (fun i => (deck i).val) continuous))))) true).toReal ≤
      1 / ((∏ p : P, p.val ^ A p.val : ℕ) : ℝ) ^ 10 +
        ∑ j, 16 * (probabilityProfileLipschitz : ℝ) * (∏ p : P, p.val ^ A p.val) / width j := by
  let e := allocatedSmoothFullEmbedding (X := X) inactive spatial block
  let d := allocatedDeckFullEmbedding (E := E) (I := I) (n := n) (B := B) kernel
  let bad : (AllocatedFullSmoothCoefficientIndex G X I n B → ℤ) →
      (CoefficientDeckScalarIndex (LayerSamplerVariables G I n B) E → ZMod N) → Prop :=
    fun x deck => ∀ p : P,
    allocatedActualModulusBad inactive spatial kernel block C (p.val ^ A p.val)
      (allocatedMixedFullArray (allocatedFullSmoothAffine (fun x => (stride x : ℤ)) residue x)
            (fun i => (deck i).val) continuous)
  let δ : ℝ := 1 / ((∏ p : P, p.val ^ A p.val : ℕ) : ℝ) ^ 10 +
    ∑ j, 16 * (probabilityProfileLipschitz : ℝ) * (∏ p : P, p.val ^ A p.val) / width j
  have hδ : 0 ≤ δ := add_nonneg (by positivity)
    (Finset.sum_nonneg (fun j _ => div_nonneg (by positivity) (hwidth _).le))
  have hconditional : ∀ (fixed : AllocatedFullSmoothCoefficientIndex G X I n B → ℤ)
      (fixedDeck : CoefficientDeckScalarIndex (LayerSamplerVariables G I n B) E → ZMod N),
      ((shiftedSmoothProductFiniteWeights center width hwidth hZ).prod
        (uniform (AllocatedDeckRankCoefficientIndex E L → ZMod N))).eventProbability
        (fun z => bad (Function.extend e z.1.val fixed) (Function.extend d z.2 fixedDeck)) ≤ δ := by
    intro fixed fixedDeck
    have h := allocatedAffineMixedActual_primePower_event inactive spatial kernel block
      (allocatedMixedFullArray
        (allocatedFullSmoothAffine (fun x => (stride x : ℤ)) residue fixed)
        (fun i => (fixedDeck i).val) continuous) hm stride hstride
      (allocatedSelectedNoiseOffset inactive spatial residue)
      center width hwidth hZ P A hprime hcover hpositive hdeep hD hC hL hthreshold hlarge
    simpa only [e, d, bad, δ, allocatedMixedFullArray_affine_refresh_selected] using h
  simpa only [bad, δ, affine_decide_eq_classical] using
    independentProduct_uniform_smooth_selected_event_probability_le
      e d laws center width hwidth hZ hcoordinate N bad hδ hconditional

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ForecastJointNativeResidue
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped Classical

variable {m : ℕ} {X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (L : ℕ)
local notation "short" => allocatedShortAxis (I := I) U basis L
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E short)

def forecastJointNativeResidue {A : Type*}
    (deck : ∀ j, E j → A) (r : X ⊕ AllocatedActiveIntegerAxis U basis L → A) : Out → A
  | ⟨_, .inl x⟩ => r (.inl x.val)
  | ⟨j, .inr (.inl e)⟩ => deck j e
  | ⟨j, .inr (.inr i)⟩ => r (.inr ⟨⟨j, i.val⟩, Nat.lt_of_not_ge i.property⟩)

theorem forecastJointNativeResidue_integer (q : ℕ)
    (u : X → ℤ) (ks : AllocatedShortIntegerAxis U basis L → ℤ)
    (ka : AllocatedActiveIntegerAxis U basis L → ℤ) (deck : ∀ j, E j → ℤ) :
    forecastJointNativeResidue (I := I) U basis L (fun j e => (deck j e : ZMod q))
        (Sum.elim (fun x => (u x : ZMod q)) (fun a => (ka a : ZMod q))) =
      fun output => (forecastCongruenceOutput (R := ℤ) short u
        (fun j => Sum.elim (fun i => forecastIntegerAxisMerge U basis L ks ka ⟨j, i⟩)
          (deck j)) output : ZMod q) := by
  funext output
  rcases output with ⟨j, x | e | i⟩
  · rfl
  · rfl
  · change (ka ⟨⟨j, i.val⟩, Nat.lt_of_not_ge i.property⟩ : ZMod q) =
      (forecastIntegerAxisMerge U basis L ks ka ⟨j, i.val⟩ : ZMod q)
    rw [forecastIntegerAxisMerge_active U basis L ks ka ⟨⟨j, i.val⟩, Nat.lt_of_not_ge i.property⟩]

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Lattices.ForecastNativeResidueTest
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open Module
open scoped Classical Matrix

variable {m : ℕ} {X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
variable (inactive : LayerSamplerAxis I n → Prop)

def forecastNativeSpatialResidue (hm : 0 < m) {R : Type*}
    (out : Sigma (AllocatedCongruenceRankOutput X E inactive) → R) : X → R :=
  fun x => out ⟨⟨0, hm⟩, .inl ⟨x, rfl⟩⟩

theorem forecastNativeSpatialResidue_output (hm : 0 < m) {R : Type*}
    (u : X → R) (label : ∀ j, Fin (n j) ⊕ E j → R) :
    forecastNativeSpatialResidue inactive hm (forecastCongruenceOutput inactive u label) = u := rfl

theorem forecastNativeSpatialResidue_reduction (hm : 0 < m) {q d : ℕ} (hd : d ∣ q)
    (u : X → ℤ) (label : ∀ j, Fin (n j) ⊕ E j → ℤ) :
    zmodPiReduction hd (forecastNativeSpatialResidue inactive hm
      (fun a => (forecastCongruenceOutput (R := ℤ) inactive u label a : ZMod q))) =
      fun x => (u x : ZMod d) := by
  funext x
  exact map_intCast (ZMod.castHom hd (ZMod d)) (u x)

noncomputable def forecastNativeSheetResidue (q : ℕ)
    (frozen : ∀ j, {i : Fin (n j) // inactive ⟨j, .inr i⟩} → ℤ)
    (out : Sigma (AllocatedCongruenceRankOutput X E inactive) → ZMod q)
    (j : Fin m) (i : Fin (n j)) : ZMod q :=
  if hi : inactive ⟨j, .inr i⟩ then (frozen j ⟨i, hi⟩ : ZMod q)
  else out ⟨j, .inr (.inr ⟨i, hi⟩)⟩

def forecastNativeFreeDeckResidue {R : Type*}
    (out : Sigma (AllocatedCongruenceRankOutput X E inactive) → R)
    (j : Fin m) (e : E j) : R := out ⟨j, .inr (.inl e)⟩

noncomputable def forecastNativeCoordinateResidue (q : ℕ)
    (frozen : ∀ j, {i : Fin (n j) // inactive ⟨j, .inr i⟩} → ℤ)
    (out : Sigma (AllocatedCongruenceRankOutput X E inactive) → ZMod q)
    (j : Fin m) : Fin (n j) ⊕ E j → ZMod q :=
  Sum.elim (forecastNativeSheetResidue inactive q frozen out j)
    (forecastNativeFreeDeckResidue inactive out j)

theorem forecastNativeCoordinateResidue_output (q : ℕ) (u : X → ℤ)
    (label : ∀ j, Fin (n j) ⊕ E j → ℤ) :
    forecastNativeCoordinateResidue inactive q (fun j i => label j (.inl i.val))
      (fun a => (forecastCongruenceOutput (R := ℤ) inactive u label a : ZMod q)) =
      fun j i => (label j i : ZMod q) := by
  funext j i
  cases i with
  | inl i =>
    simp only [forecastNativeCoordinateResidue, Sum.elim_inl, forecastNativeSheetResidue]
    split <;> rfl
  | inr e => rfl

variable {J : Fin m → Type*} [∀ j, Fintype (J j)] [∀ j, Fintype (E j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

noncomputable def forecastNativeDeckResidueMatrix (q : ℕ) [NeZero q] (j : Fin m) :
    Matrix (J j) (Fin (n j) ⊕ E j) ℤ :=
  Classical.choose (exists_bounded_integerMap_residue_matrix
    (standardLatticeCoordinates (euclideanSubspace (U j)) (bW j) (b j) (hb j)).symm.toLinearMap q)

theorem forecastNativeDeckResidueMatrix_bounds (q : ℕ) [NeZero q] (j : Fin m)
    (a : J j) (i : Fin (n j) ⊕ E j) :
    0 ≤ forecastNativeDeckResidueMatrix U b hb bW q j a i ∧
      forecastNativeDeckResidueMatrix U b hb bW q j a i < q :=
  (Classical.choose_spec (exists_bounded_integerMap_residue_matrix
    (standardLatticeCoordinates (euclideanSubspace (U j)) (bW j) (b j) (hb j)).symm.toLinearMap q)).1 a i

theorem forecastNativeDeckResidueMatrix_apply (q : ℕ) [NeZero q] (j : Fin m)
    (label : Fin (n j) ⊕ E j → ℤ) :
    integerResidueMatrix (forecastNativeDeckResidueMatrix U b hb bW q j) q *ᵥ
        integerResidueMap _ q label =
      integerResidueMap _ q
        ((standardLatticeCoordinates (euclideanSubspace (U j)) (bW j) (b j) (hb j)).symm label) :=
  ((Classical.choose_spec (exists_bounded_integerMap_residue_matrix
    (standardLatticeCoordinates (euclideanSubspace (U j)) (bW j) (b j) (hb j)).symm.toLinearMap q)).2 label).symm

noncomputable def forecastNativeAmbientDeckResidue (q : ℕ) [NeZero q]
    (frozen : ∀ j, {i : Fin (n j) // inactive ⟨j, .inr i⟩} → ℤ)
    (out : Sigma (AllocatedCongruenceRankOutput X E inactive) → ZMod q) :
    (Σ j, J j) → ZMod q := fun a =>
  (integerResidueMatrix (forecastNativeDeckResidueMatrix U b hb bW q a.1) q *ᵥ
    forecastNativeCoordinateResidue inactive q frozen out a.1) a.2

theorem forecastNativeAmbientDeckResidue_output (q : ℕ) [NeZero q]
    (u : X → ℤ) (sheet : ∀ j, Fin (n j) → ℤ) (deck : ∀ j, E j → ℤ) :
    forecastNativeAmbientDeckResidue inactive U b hb bW q (fun j i => sheet j i.val)
      (fun a => (forecastCongruenceOutput (R := ℤ) inactive u (fun j => Sum.elim (sheet j) (deck j)) a : ZMod q)) =
      fun a : Σ j, J j =>
        (latticeDeckInteger (euclideanSubspace (U a.1)) (bW a.1) (b a.1) (hb a.1)
          (sheet a.1) (deck a.1) a.2 : ZMod q) := by
  unfold forecastNativeAmbientDeckResidue
  have hcoord := forecastNativeCoordinateResidue_output inactive q u
    (fun j => Sum.elim (sheet j) (deck j))
  simp only [Sum.elim_inl] at hcoord
  simp only [hcoord]
  funext a
  exact congrFun (forecastNativeDeckResidueMatrix_apply U b hb bW q a.1
    (Sum.elim (sheet a.1) (deck a.1))) a.2

theorem forecastNativeAmbientDeckResidue_reduction (q : ℕ) [NeZero q]
    {d : ℕ} (hd : d ∣ q) (u : X → ℤ)
    (sheet : ∀ j, Fin (n j) → ℤ) (deck : ∀ j, E j → ℤ) :
    zmodPiReduction hd
      (forecastNativeAmbientDeckResidue inactive U b hb bW q (fun j i => sheet j i.val)
        (fun a => (forecastCongruenceOutput (R := ℤ) inactive u
          (fun j => Sum.elim (sheet j) (deck j)) a : ZMod q))) =
      fun a : Σ j, J j =>
        (latticeDeckInteger (euclideanSubspace (U a.1)) (bW a.1) (b a.1) (hb a.1)
          (sheet a.1) (deck a.1) a.2 : ZMod d) := by
  rw [forecastNativeAmbientDeckResidue_output]
  funext a
  exact map_intCast (ZMod.castHom hd (ZMod d)) _

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module
open scoped Classical NNReal
variable {m : ℕ} {X : Type*} [Fintype X]
variable {I E : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
variable {n : Fin m → ℕ} {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, Submodule.span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (bW : ∀ j, Basis (E j) ℤ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (R : Fin m → ℝ) (P : LayerSamplerAxis I n → Prop) [DecidablePred P]
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X E P)
local notation "Output" => (Σ _a : {a : LayerSamplerAxis I n // ¬P a}, Unit)
local notation "Domain" => (((Σ _ : X, Unit ⊕ Empty) → ℝ) × (Output → ℝ))

namespace NormalizedPolynomialTwist
variable {periodCap coverCap : ℝ} {L : ℝ≥0}
variable (W : NormalizedPolynomialTwist X (Σ j, J j) periodCap coverCap L)

noncomputable def forecastResidueTest (q : ℕ) [NeZero q] (hm : 0 < m)
    (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
    (sheet : ∀ j, {i : Fin (n j) // P ⟨j, .inr i⟩} → ℤ)
    (frozen : {a : LayerSamplerAxis I n // P a} → ℝ)
    (center : X → ℝ) (τ : ℝ) (out : Out → ZMod q) : Domain → ℂ :=
  W.forecastPullback U b o R P
    (zmodPiReduction hperiod (forecastNativeSpatialResidue P hm out))
    (zmodPiReduction hcover (forecastNativeAmbientDeckResidue P U b hb bW q sheet out))
    center τ frozen

theorem forecastResidueTest_bounds (q : ℕ) [NeZero q] (hm : 0 < m)
    (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
    (sheet : ∀ j, {i : Fin (n j) // P ⟨j, .inr i⟩} → ℤ)
    (frozen : {a : LayerSamplerAxis I n // P a} → ℝ)
    (center : X → ℝ) (τ : ℝ) (out : Out → ZMod q) :
    (∀ y, ‖W.forecastResidueTest U b hb o bW R P q hm hperiod hcover sheet frozen center τ out y‖ ≤ 1) ∧
      LipschitzWith (L * max ‖τ / 8‖₊ (forecastNativeAmbientLip U b o R))
        (W.forecastResidueTest U b hb o bW R P q hm hperiod hcover sheet frozen center τ out) :=
  ⟨W.forecastPullback_norm_le U b o R P _ _ center τ frozen,
    W.forecastPullback_lipschitz U b o R P _ _ center τ frozen⟩

theorem forecastResidueTest_eq_eval (q : ℕ) [NeZero q] (hm : 0 < m)
    (hperiod : W.modulus ∣ q) (hcover : W.cover ∣ q)
    (hR : ∀ j, R j ≠ 0) (base u : X → ℤ) (N : X → ℕ) (hN : ∀ x, 0 < N x)
    {τ : ℝ} (hτ : τ ≠ 0)
    (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) (deck : ∀ j, E j → ℤ)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hmem : ∀ j a, coefficients (poly j) a ∈ U j)
    (hchart : let _ : NeZero W.cover := ⟨W.cover_pos.ne'⟩
      ∀ j, BooleanCubeKernel.physicalSingleSiteValue U W.cover poly hmem (fun x => (u x : ℝ)) j () =
        normalizedCoveredChart (euclideanSubspace (U j)) (b j) (hb j) (bW j) W.cover
          (orthonormalMixedChart (o j) (w j), integerResidueMap (E j) W.cover (deck j))) :
    W.forecastResidueTest U b hb o bW R P q hm hperiod hcover
      (fun j i => (w j).2 i.val)
      (fun a => allocatedFullMixedSiteValue (R := R) U b w a.val)
      (fun x => (base x : ℝ) / N x) τ
      (fun a => (forecastCongruenceOutput (R := ℤ) P u
        (fun j => Sum.elim (w j).2 (deck j)) a : ZMod q))
      ((fun a => ((u a.1 : ℝ) - base a.1) / (τ * N a.1 / 8)),
        fun a : Output => allocatedFullMixedSiteValue (R := R) U b w a.1.val) =
      W.eval N poly u := by
  unfold forecastResidueTest
  rw [forecastNativeSpatialResidue_reduction, forecastNativeAmbientDeckResidue_reduction]
  exact W.forecastPullback_eval_of_chart U b o R P hR base u N hN hτ hb bW w deck poly hmem hchart

end NormalizedPolynomialTwist
end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Sampling.ForecastActualPhysicalSourceContinuous
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

variable {m : ℕ} {I : Fin m → Type*} {n : Fin m → ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (L : ℕ)

theorem allocatedShortIntegerSelection_exhaustive (a : LayerSamplerAxis I n)
    (ha : allocatedShortAxis U b L a) :
    ∃ i : AllocatedShortIntegerAxis U b L,
      (⟨(allocatedShortIntegerSelection U b L i).1,
        Sum.inr (allocatedShortIntegerSelection U b L i).2⟩ : LayerSamplerAxis I n) = a := by
  obtain ⟨i, hi⟩ := (allocatedShortIntegerAxisEquiv (I := I) U b L).surjective ⟨a, ha⟩
  exact ⟨i, congrArg Subtype.val hi⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open Module Submodule _root_.Set _root_.OAI.Set
open scoped Classical NNReal

variable {m : ℕ} {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R : Fin m → ℝ} (r : ℝ≥0) (hr : 0 < r)
variable (hR : ∀ j, 0 < R j) (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
variable (hchart : ∀ j v,
  ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ C j * ‖v‖)
variable (hbudget : ∀ j,
  C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable {E : Fin m → Type*} [∀ j, Fintype (E j)]
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (d : ℕ) [NeZero d]

local notation "single" => (fun _ : Fin m => Unit)
local notation "chart" => mixedCoveredJetChart (O := single) U o b hb bW d
local notation "region" => mixedCoveredJetRegion (O := single) (E := E) U o b d
  (fun j _ => standardLatticeClosedQuarterBox (J j))

include hR hC hchart hbudget in
theorem forecastBufferedPhysicalChartCutoff_eq
    (z : MixedCoveredJetSource I single E n d) (hz : z ∈ region) :
    allocatedBufferedTorusCutoff (R := R) U b o r hr
        (coveredJetAmbientTorus U d (chart z)) =
      normalizedCoordinateCutoff (LayerSamplerAxis I n) r hr
        (allocatedFullMixedSiteValue (R := R) U b
          (fun j => mixedArrayRegroup _ _ _ (z.1 j) ())) := by
  rw [coveredJetAmbientTorus_chart U b hb o bW d z]
  have hsmall : ∀ i, |mixedJetAmbientPoint U b o z.1 i| < 1 / 2 := by
    rintro ⟨j, t, i⟩
    exact ((hz j (mem_univ j) t (mem_univ t)).1 i).trans_lt (by norm_num)
  rw [allocatedBufferedTorusCutoff_local U b o r hr hR C hC hchart hbudget _ hsmall]
  unfold allocatedBufferedAmbientCutoff
  rw [allocatedFullAmbientSiteCoordinates_point]

include hR hC hchart hbudget in
theorem forecastBufferedPhysicalChartCutoff_eq_one
    (z : MixedCoveredJetSource I single E n d) (hz : z ∈ region)
    (hcut : normalizedCoordinateCutoff (LayerSamplerAxis I n) r hr
      (allocatedFullMixedSiteValue (R := R) U b
        (fun j => mixedArrayRegroup _ _ _ (z.1 j) ())) = 1) :
    allocatedBufferedTorusCutoff (R := R) U b o r hr
      (coveredJetAmbientTorus U d (chart z)) = 1 :=
  (forecastBufferedPhysicalChartCutoff_eq U b o r hr hR C hC hchart hbudget hb bW d z hz).trans hcut

include hR hC hchart hbudget in
theorem forecastBufferedPhysicalChartCutoff_eq_one_of_box
    (z : MixedCoveredJetSource I single E n d) (hz : z ∈ region)
    (hbox : ∀ a, |allocatedFullMixedSiteValue (R := R) U b
      (fun j => mixedArrayRegroup _ _ _ (z.1 j) ()) a| ≤ (r : ℝ)) :
    allocatedBufferedTorusCutoff (R := R) U b o r hr
      (coveredJetAmbientTorus U d (chart z)) = 1 :=
  forecastBufferedPhysicalChartCutoff_eq_one U b o r hr hR C hC hchart hbudget hb bW d z hz
    ((normalizedCoordinateCutoff_spec (LayerSamplerAxis I n) r hr).2.2.2.1 _ hbox)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3

open scoped BigOperators Classical Matrix

theorem integerMatrix_mulVec_scaled_bound {O K : Type*} [Fintype K]
    (A : Matrix O K ℤ) (z : K → ℤ) (T : K → ℝ) (hT : ∀ k, 0 < T k)
    {H M R : ℝ} (hM : 0 ≤ M)
    (hA : ∀ o k, |(A o k : ℝ)| / T k ≤ M)
    (hz : ∀ k, |(z k : ℝ) / H| * T k ≤ R) (o : O) :
    |((A *ᵥ z) o : ℝ) / H| ≤ (Fintype.card K : ℝ) * M * R := by
  calc
    _ = |∑ k, (A o k : ℝ) * ((z k : ℝ) / H)| := by
      simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul,
        Finset.sum_div, mul_div_assoc]
    _ ≤ ∑ k, |(A o k : ℝ) * ((z k : ℝ) / H)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : K, M * R := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      calc
        _ ≤ (M * T k) * |(z k : ℝ) / H| :=
          mul_le_mul_of_nonneg_right ((div_le_iff₀ (hT k)).mp (hA o k)) (abs_nonneg _)
        _ = M * (|(z k : ℝ) / H| * T k) := by ring
        _ ≤ M * R := mul_le_mul_of_nonneg_left (hz k) hM
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]

theorem rationalInactiveForecast_eq_zero_of_not_mem_range
    {I Ω Z J : Type*} [Fintype I] [Fintype Ω] [Fintype J] [DecidableEq J]
    (inactive : FiniteProbabilityWeights I) (active : I → FiniteProbabilityWeights Ω)
    (gridPoint : I → Z) (Y : I → Ω → J → ℤ) (N : ℕ) [NeZero N]
    (gridVolume : ℝ) (z : Z) (b : J → ZMod N)
    (hz : ∀ i, gridPoint i ≠ z) :
    rationalInactiveForecast inactive active gridPoint Y N gridVolume z b = 0 := by
  simp [rationalInactiveForecast, FiniteProbabilityWeights.fiberMean, hz,
    FiniteProbabilityWeights.mean]

namespace VectorPolynomial

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable {A : Type*}

theorem forecastInactiveFixedOutput_scaled_bound
    (selected : A → Σ j : Fin m, Fin (n j))
    (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U b hR hσ S
      (selected a).1 (selected a).2 d).support)
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (x : G → IntegerScalarCubeBox Empty S.value)
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U b S))
    (a : A) (row : (Finset.univ : Finset (Finset Empty))) :
    |(forecastInactiveFixedOutput B U b S selected c x y a row : ℝ) /
      basisAxisScale (b (selected a).1) (selected a).2| ≤
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B)
        ((selected a).1.val + 1)) : ℝ) * R (selected a).1 := by
  let root := allocatedPhysicalCubeRoot B U b S (fun _ => 0) x y
  let dirs := allocatedPhysicalCubeDirections B U b S x y
  have hT : ∀ k, 0 < layerSamplerBox B U b S k :=
    fun k => zero_lt_one.trans_le (layerSamplerBox_one_le B U b S k)
  have hroot (k) : |(root k : ℝ) / layerSamplerBox B U b S k| ≤ 1 := by
    simpa only [allocatedPhysicalRootAllowance_zero] using
      allocatedPhysicalCube_root_normalized B U b S x y (fun _ => 0) k
  have hmat : ∀ o e,
      |(boundedCoefficientJetMatrix root dirs ((selected a).1.val + 1)
        (fun t : (Finset.univ : Finset (Finset Empty)) => (t : Finset Empty)) o e : ℝ)| /
        monomialScale (layerSamplerBox B U b S) e.val ≤ 1 := by
    intro o e
    simpa using boundedCoefficientJetMatrix_scaled_entry_bound root dirs
      (layerSamplerBox B U b S) hT hroot
      (allocatedPhysicalCube_directions_normalized B U b S x y) _ _ o e
  have hbound := integerMatrix_mulVec_scaled_bound _ (c a)
    (fun e : BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) => monomialScale (layerSamplerBox B U b S) e.val)
    (fun e => monomialScale_pos _ hT e.val) zero_le_one hmat
    (fun e => allocatedLayerIntegerCoefficient_scaled_bound B U b hR hσ S
      (selected a).1 (hσ1 a) (selected a).2 e (c a e) (hc a e)) row
  simpa only [forecastInactiveFixedOutput, root, dirs, mul_one] using hbound

theorem forecastInactiveFixedOutput_normalized_bound
    (selected : A → Σ j : Fin m, Fin (n j))
    (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U b hR hσ S
      (selected a).1 (selected a).2 d).support)
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (x : G → IntegerScalarCubeBox Empty S.value)
    (y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U b S))
    (a : A) (row : (Finset.univ : Finset (Finset Empty))) :
    |(forecastInactiveFixedOutput B U b S selected c x y a row : ℝ) /
      basisAxisScale (b (selected a).1) (selected a).2 / R (selected a).1| ≤
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B)
        ((selected a).1.val + 1)) : ℝ) := by
  rw [abs_div, abs_of_pos (hR _), div_le_iff₀ (hR _)]
  exact forecastInactiveFixedOutput_scaled_bound B U b S hR hσ selected c hc hσ1 x y a row

theorem forecastInactiveFixed_rational_eq_zero_of_outside
    (selected : A → Σ j : Fin m, Fin (n j))
    (c : ∀ a, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
      ((selected a).1.val + 1) → ℤ)
    (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U b hR hσ S
      (selected a).1 (selected a).2 d).support)
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (x : G → IntegerScalarCubeBox Empty S.value)
    {Ω Out : Type*} [Fintype Ω] [Fintype Out] [DecidableEq Out]
    (law : FiniteProbabilityWeights
      (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty (allocatedPrincipalSides B U b S)))
    (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
      (allocatedPrincipalSides B U b S) → FiniteProbabilityWeights Ω)
    (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
      (allocatedPrincipalSides B U b S) → Ω → Out → ℤ)
    (N : ℕ) [NeZero N] (volume : ℝ) (z : A → ℤ) (out : Out → ZMod N)
    (a : A)
    (hz : (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B)
        ((selected a).1.val + 1)) : ℝ) <
      |(z a : ℝ) / basisAxisScale (b (selected a).1) (selected a).2 / R (selected a).1|) :
    rationalInactiveForecast law active (forecastInactiveFixedOutput B U b S selected c x)
      Y N volume (fun a _ => z a) out = 0 := by
  apply rationalInactiveForecast_eq_zero_of_not_mem_range
  intro y heq
  let row : (Finset.univ : Finset (Finset Empty)) := ⟨∅, Finset.mem_univ _⟩
  have hb := forecastInactiveFixedOutput_normalized_bound B U b S hR hσ
    selected c hc hσ1 x y a row
  rw [heq] at hb
  exact (not_lt_of_ge hb) hz

end VectorPolynomial
end Erdos3

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type*} [Fintype G]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (b : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)
variable (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)

variable {A : Type*}
variable (selected : A → Σ j : Fin m, Fin (n j))

variable (c : ∀ a : A, BoundedCoefficientExponent (LayerSamplerVariables G I n B)
  ((selected a).1.val + 1) → ℤ)
variable (hc : ∀ a d, c a d ∈ (allocatedLayerIntegerPMFs B U b hR hσ S
  (selected a).1 (selected a).2 d).support)
variable (hσ1 : ∀ a : A, σ (selected a).1 ≤ 1)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω Out : Type*} [Fintype Ω] [Fintype Out] [DecidableEq Out]
variable (law : FiniteProbabilityWeights (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U b S))) (active : (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U b S)) → FiniteProbabilityWeights Ω)
variable (Y : (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U b S)) → Ω → Out → ℤ) (N : ℕ) [NeZero N]
variable (volume : ℝ) (out : Out → ZMod N)
variable (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ))

include hR hσ hc hσ1

theorem forecastOriginalSource_coordinates_bound
    (hexhaustive : ∀ a, (allocatedShortAxis (I := I) U b S.value) a → ∃ i, (⟨(selected i).1, Sum.inr (selected i).2⟩ : LayerSamplerAxis I n) = a)
    {r : ℝ}
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ r)
    (hactive : ∀ a, ¬(allocatedShortAxis (I := I) U b S.value) a → |(allocatedFullMixedSiteValue (R := R) U b w) a| ≤ r)
    (hf : (rationalInactiveForecast law active
  (forecastInactiveFixedOutput B U b S selected c x) Y N volume
  (fun a _ => Prod.snd (w (Sigma.fst (selected a))) (Sigma.snd (selected a))) out) ≠ 0) : ∀ a, |(allocatedFullMixedSiteValue (R := R) U b w) a| ≤ r := by
  intro a
  by_cases ha : (allocatedShortAxis (I := I) U b S.value) a
  · obtain ⟨i, haxis⟩ := hexhaustive a ha
    rw [← haxis]
    change |((w (selected i).1).2 (selected i).2 : ℝ) /
      basisAxisScale (b (selected i).1) (selected i).2 / R (selected i).1| ≤ r
    by_contra hn
    have hlarge := lt_of_le_of_lt (hradius (selected i).1) (lt_of_not_ge hn)
    exact hf (forecastInactiveFixed_rational_eq_zero_of_outside B U b S hR hσ selected c hc
      hσ1 x law active Y N volume (fun a => (w (selected a).1).2 (selected a).2) out i hlarge)
  · exact hactive a ha

include hR hσ hc hσ1

theorem forecastOriginalSource_cutoff_eq_one
    (hexhaustive : ∀ a, (allocatedShortAxis (I := I) U b S.value) a → ∃ i, (⟨(selected i).1, Sum.inr (selected i).2⟩ : LayerSamplerAxis I n) = a)
    (r : ℝ≥0) (hr : 0 < r)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ r)
    (hactive : ∀ a, ¬(allocatedShortAxis (I := I) U b S.value) a → |(allocatedFullMixedSiteValue (R := R) U b w) a| ≤ r)
    (hf : (rationalInactiveForecast law active
  (forecastInactiveFixedOutput B U b S selected c x) Y N volume
  (fun a _ => Prod.snd (w (Sigma.fst (selected a))) (Sigma.snd (selected a))) out) ≠ 0) : normalizedCoordinateCutoff (LayerSamplerAxis I n) r hr (allocatedFullMixedSiteValue (R := R) U b w) = 1 :=
  (normalizedCoordinateCutoff_spec (LayerSamplerAxis I n) r hr).2.2.2.1 (allocatedFullMixedSiteValue (R := R) U b w)
    (forecastOriginalSource_coordinates_bound B U b S hR hσ selected c hc hσ1 x law active Y N volume
      out w hexhaustive hradius hactive hf)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X Zsp : Type*} [Fintype G] [Fintype X]
  [Fintype Zsp] [DecidableEq Zsp]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
variable (S : LayerSamplerScale (G := G) B U basis R σ)
variable (s : Empty ↪ Zsp) (root : Zsp → ℤ) (D : Matrix Empty Zsp ℤ)
  (hp : (selectedSpatialPivot root D s).det ≠ 0)
  {W L : ℝ} (hW : 0 ≤ W) (hL : 0 < L)

variable (hB : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    4 ≤ Fintype.card (B a.val))
  (lower width : ∀ a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a},
    B a.val × Fin (layerSamplerDegree I n a.val) → ℝ)
  {δ : ℝ} (hδ : 0 < δ)
  (hw : ∀ a p, δ ≤ width a p) (hl : ∀ a p, 0 ≤ lower a p)

variable {A : Type*}
variable (selected : A → Σ j : Fin m, Fin (n j))
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
  (allocatedLayerWidths B U basis S j)
  (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
variable (hroot : (∑ j, |(root j : ℝ)|) ≤ W)
variable (hwidth : ∀ a p, |lower a p| + |width a p| ≤ 1)
variable (hσ1 : ∀ a : A, σ (selected a).1 ≤ 1)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω Out : Type*} [Fintype Ω] [Fintype Out] [DecidableEq Out]
variable (active : (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)) → FiniteProbabilityWeights Ω)
variable (Y : (PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)) → Ω → Out → ℤ) (N : ℕ) [NeZero N]
variable (volume : ℝ) (out : Out → ZMod N)
variable (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ))
variable (y : (Σ _ : X, Unit ⊕ Empty) → ℝ)
include hR hσ hδ hw hl hs hroot hwidth hσ1 in

theorem allocatedOriginalSampleSource_cutoff
    (hexhaustive : ∀ a, allocatedShortAxis (I := I) U basis S.value a → ∃ i,
      (⟨(selected i).1, Sum.inr (selected i).2⟩ : LayerSamplerAxis I n) = a)
    (r : ℝ≥0) (hr : 0 < r) (hr3 : (3 : ℝ) ≤ r)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ r) :
    let coords := allocatedFullMixedSiteValue (R := R) U basis w
    let density := allocatedOriginalSampleForecastDensity (X := X)
      B U basis S s root D hp hW hL hB lower width
    let law := principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
      (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)
    let forecast := rationalInactiveForecast law active
      (forecastInactiveFixedOutput B U basis S selected
        (allocatedOriginalSampleInactiveCoefficients B selected sample) x) Y N volume
      (fun a _ => (w (selected a).1).2 (selected a).2) out
    let source := density sample
      (y, forecastNormalizedActiveCoordinates (allocatedShortAxis (I := I) U basis S.value) coords) * forecast
    (source ≠ 0 → normalizedCoordinateCutoff (LayerSamplerAxis I n) r hr coords = 1) ∧
      normalizedCoordinateCutoff (LayerSamplerAxis I n) r hr coords * source = source ∧
      (normalizedCoordinateCutoff (LayerSamplerAxis I n) r hr coords : ℂ) *
        (source : ℂ) = (source : ℂ) := by
  intro coords density law forecast source
  have hone : source ≠ 0 →
      normalizedCoordinateCutoff (LayerSamplerAxis I n) r hr coords = 1 := by
    intro hsource
    have hparts := mul_ne_zero_iff.mp hsource
    have hactive := allocatedOriginalSampleForecastDensity_nonzero_active_bounds (X := X)
      B U basis hR hσ S s root D hp hW hL hB lower width hδ hw hl
      sample hs hroot hwidth y coords hparts.1
    exact forecastOriginalSource_cutoff_eq_one B U basis S hR hσ selected
      (allocatedOriginalSampleInactiveCoefficients B selected sample)
      (allocatedOriginalSampleInactiveCoefficients_supported B selected U basis hR hσ S sample hs)
      hσ1 x law active Y N volume out w hexhaustive r hr hradius
      (fun a ha => (hactive ⟨a, ha⟩).trans hr3) hparts.2
  have hmul : normalizedCoordinateCutoff (LayerSamplerAxis I n) r hr coords * source = source := by
    by_cases hsource : source = 0
    · rw [hsource, mul_zero]
    · rw [hone hsource, one_mul]
  exact ⟨hone, hmul, by
    simpa only [Complex.ofReal_mul] using congrArg Complex.ofReal hmul⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Active" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Principal" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)
local notation "law" => principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)
local notation "single" => (fun _ : Fin m => Unit)

variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℝ)
variable {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω] {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout short)
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω →
  Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (volume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)

noncomputable def forecastDensityPhysicalDeckSource (u : X → ℤ)
    (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) (deck : ∀ j, Eout j → ℤ) : ℂ := by
  exact (density ((fun a : Spatial => ((u a.1 : ℝ) - base a.1) / (τ * physicalN a.1 / 8)),
    forecastNormalizedActiveCoordinates short (allocatedFullMixedSiteValue (R := R) U basis w)) : ℂ) *
  (rationalInactiveForecast law active
    (forecastInactiveFixedOutput B U basis S selected
      (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
    Y N volume (fun a _ => (w (selected a).1).2 (selected a).2)
    (fun output => (forecastCongruenceOutput (R := ℤ) short u
      (fun j => Sum.elim (w j).2 (deck j)) output : ZMod N)) : ℂ)

local notation "deckSource" => forecastDensityPhysicalDeckSource B U basis S density selected sample x
  active Y N volume base physicalN τ

noncomputable def forecastDensityPhysicalChartSource (u : X → ℤ)
    (z : MixedCoveredJetSource I single Eout n N) : ℂ :=
  deckSource u (fun j => mixedArrayRegroup _ _ _ (z.1 j) ())
    (fun j i => ((z.2 j () i).val : ℤ))

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "chart" => mixedCoveredJetChart (O := single) U o basis hb bW N
local notation "region" => mixedCoveredJetRegion (O := single) (E := Eout) U o basis N
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "chartSource" => forecastDensityPhysicalChartSource B U basis S density selected sample x
  active Y N volume base physicalN τ

noncomputable def forecastDensityPhysicalTarget
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hpoly : ∀ j v, coefficients (poly j) v ∈ U j) (u : X → ℤ) : ℂ :=
  restrictedComplexChartDensity chart region 1 (chartSource u)
    (physicalSingleSiteValue U N poly hpoly (fun i => (u i : ℝ)))

local notation "target" => forecastDensityPhysicalTarget B U basis S density selected sample x
  active Y N volume base physicalN τ o hb bW

theorem forecastDensityPhysicalTarget_integer_deck
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hpoly : ∀ j v, coefficients (poly j) v ∈ U j) (u : X → ℤ)
    (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) (deck : ∀ j, Eout j → ℤ)
    (hdeck : ∀ j, normalizedLatticeRepresentative (euclideanSubspace (U j)) (basis j) (hb j)
      (orthonormalMixedChart (o j) (w j)) + ((bW j).equivFun.symm (deck j)).val =
        physicalEuclideanSitePoint U poly hpoly (fun i => (u i : ℝ)) j)
    (hquarter : ∀ j i, |normalizedLatticePoint (euclideanSubspace (U j)) (basis j)
      (orthonormalMixedChart (o j) (w j)) i| ≤ 1 / 4) :
    target poly hpoly u = deckSource u w deck := by
  let z : MixedCoveredJetSource I single Eout n N :=
    (fun j => (fun i _ => (w j).1 i, fun i _ => (w j).2 i),
      fun j _ => integerResidueMap (Eout j) N (deck j))
  have hz : z ∈ region := by
    intro j _ t _
    exact ⟨hquarter j, Set.mem_univ _⟩
  have hchart : chart z = physicalSingleSiteValue U N poly hpoly (fun i => (u i : ℝ)) := by
    funext j t
    cases t
    rw [physicalSingleSiteValue_eq_mk]
    exact (normalizedCoveredChart_of_integer_deck (euclideanSubspace (U j))
      (bW j) (basis j) (hb j) N _ (orthonormalMixedChart (o j) (w j))
      (deck j) (hdeck j)).symm
  unfold forecastDensityPhysicalTarget
  rw [← hchart, restrictedComplexChartDensity_apply _ _ _ _
    (mixedCoveredJetChart_injOn U o basis hb bW N _
      (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))) hz,
    Complex.ofReal_one, one_mul]
  have houtput : (fun output => (forecastCongruenceOutput (R := ℤ) short u
      (fun j => Sum.elim (w j).2 (fun i => (((deck j i : ZMod N).val : ℕ) : ℤ)))
        output : ZMod N)) =
      (fun output => (forecastCongruenceOutput (R := ℤ) short u
        (fun j => Sum.elim (w j).2 (deck j)) output : ZMod N)) := by
    funext output
    rcases output with ⟨j, a | a | a⟩
    · rfl
    · simpa only [forecastCongruenceOutput, Sum.elim_inr, Int.cast_natCast]
        using ZMod.natCast_zmod_val (deck j a : ZMod N)
    · rfl
  change deckSource u w (fun j i => ((deck j i : ZMod N).val : ℤ)) = _
  unfold forecastDensityPhysicalDeckSource
  rw [houtput]

theorem forecastDensityPhysicalDeckSource_cutoff
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (hexhaustive : ∀ a, short a → ∃ i,
      (⟨(selected i).1, Sum.inr (selected i).2⟩ : LayerSamplerAxis I n) = a)
    (hactive : ∀ y, density y ≠ 0 → ∀ a, |y.2 a| ≤ 3)
    (r : ℝ≥0) (hr : 0 < r) (hr3 : (3 : ℝ) ≤ r)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ r)
    (u : X → ℤ) (w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ)) (deck : ∀ j, Eout j → ℤ)
    (hnonzero : deckSource u w deck ≠ 0) :
    normalizedCoordinateCutoff (LayerSamplerAxis I n) r hr
      (allocatedFullMixedSiteValue (R := R) U basis w) = 1 := by
  unfold forecastDensityPhysicalDeckSource at hnonzero
  have hparts := mul_ne_zero_iff.mp hnonzero
  have hd : density ((fun a : Spatial => ((u a.1 : ℝ) - base a.1) / (τ * physicalN a.1 / 8)),
      forecastNormalizedActiveCoordinates short (allocatedFullMixedSiteValue (R := R) U basis w)) ≠ 0 := by
    exact_mod_cast hparts.1
  apply forecastOriginalSource_cutoff_eq_one B U basis S hR hσ selected
    (allocatedOriginalSampleInactiveCoefficients B selected sample)
    (allocatedOriginalSampleInactiveCoefficients_supported B selected U basis hR hσ S sample hs)
    hσ1 x law active Y N volume _ w hexhaustive r hr hradius
  · intro a ha
    exact ((hactive _ hd) ⟨⟨a, ha⟩, ()⟩).trans hr3
  · exact_mod_cast hparts.2

theorem forecastDensityPhysicalTarget_cutoff
    (hR : ∀ j, 0 < R j) (r : ℝ≥0) (hr : 0 < r)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
      C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (hsource : ∀ u w deck, deckSource u w deck ≠ 0 →
      normalizedCoordinateCutoff (LayerSamplerAxis I n) r hr
        (allocatedFullMixedSiteValue (R := R) U basis w) = 1)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hpoly : ∀ j v, coefficients (poly j) v ∈ U j) (u : X → ℤ)
    (hnonzero : target poly hpoly u ≠ 0) :
    allocatedBufferedTorusCutoff (R := R) U basis o r hr
      (fun a => ((eval (fun i => (u i : ℝ)) (poly a.1)) a.2.2 : UnitAddCircle)) = 1 := by
  have hinj := mixedCoveredJetChart_injOn U o basis hb bW N
    (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
  have hmem : physicalSingleSiteValue U N poly hpoly (fun i => (u i : ℝ)) ∈ chart '' region := by
    by_contra hn
    exact hnonzero (restrictedComplexChartDensity_zero chart region 1 (chartSource u) hn)
  obtain ⟨z, hz, hvalue⟩ := hmem
  have hznonzero : chartSource u z ≠ 0 := by
    intro hzero
    apply hnonzero
    unfold forecastDensityPhysicalTarget
    rw [← hvalue, restrictedComplexChartDensity_apply chart region 1 (chartSource u) hinj hz,
      hzero, mul_zero]
  have hc := hsource u (fun j => mixedArrayRegroup _ _ _ (z.1 j) ())
    (fun j i => ((z.2 j () i).val : ℤ)) hznonzero
  have hcut := forecastBufferedPhysicalChartCutoff_eq_one U basis o r hr
    hR C hC hchart hbudget hb bW N z hz hc
  rw [hvalue, physicalSingleSiteValue_ambient] at hcut
  exact hcut

theorem forecastDensityPhysicalTarget_cutoff_of_active_support
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (hs : ∀ j, mixedArraySupported (allocatedLayerCenters B U basis S j)
      (allocatedLayerWidths B U basis S j)
      (allocatedLayerIntegerPMFs B U basis hR hσ S j) (sample j))
    (hσ1 : ∀ a, σ (selected a).1 ≤ 1)
    (hexhaustive : ∀ a, short a → ∃ i,
      (⟨(selected i).1, Sum.inr (selected i).2⟩ : LayerSamplerAxis I n) = a)
    (hactive : ∀ y, density y ≠ 0 → ∀ a, |y.2 a| ≤ 3)
    (r : ℝ≥0) (hr : 0 < r) (hr3 : (3 : ℝ) ≤ r)
    (hradius : ∀ j : Fin m, (Fintype.card (BoundedCoefficientExponent
      (LayerSamplerVariables G I n B) (j.val + 1)) : ℝ) ≤ r)
    (C : Fin m → ℝ) (hC : ∀ j, 0 ≤ C j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (basis j)).symm v‖ ≤
      C j * ‖v‖)
    (hbudget : ∀ j, C j * (((Fintype.card (I j) : ℝ) + 1) * (2 * (r : ℝ) * R j)) ≤ 1 / 4)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hpoly : ∀ j v, coefficients (poly j) v ∈ U j) (u : X → ℤ)
    (hnonzero : target poly hpoly u ≠ 0) :
    allocatedBufferedTorusCutoff (R := R) U basis o r hr
      (fun a => ((eval (fun i => (u i : ℝ)) (poly a.1)) a.2.2 : UnitAddCircle)) = 1 := by
  apply forecastDensityPhysicalTarget_cutoff B U basis S density selected sample x
    active Y N volume base physicalN τ o hb bW hR r hr C hC hchart hbudget
    (fun u w deck => forecastDensityPhysicalDeckSource_cutoff B U basis S density selected sample x
      active Y N volume base physicalN τ hR hσ hs hσ1 hexhaustive hactive r hr hr3 hradius u w deck)
    poly hpoly u hnonzero

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Active" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Principal" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)
local notation "law" => principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)
local notation "single" => (fun _ : Fin m => Unit)

variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℝ)
variable {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω] {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout short)
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω →
  Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (volume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)

theorem forecastDensityPhysicalChartSource_normalized_raw_point
    (hR : ∀ j, 0 < R j)
    (hselected : ∀ a, basisAxisScale (basis (selected a).1) (selected a).2 ≤
      S.value ^ ((selected a).1.val + 1))
    (u : X → ℤ) (v : (Σ j, I j) → ℝ)
    (ks : AllocatedShortIntegerAxis U basis S.value → ℤ)
    (ka : AllocatedActiveIntegerAxis U basis S.value → ℤ)
    (deck : ForecastSingleDeckResidues Eout N) :
    forecastDensityPhysicalChartSource B U basis S density selected sample x
      active Y N volume base physicalN τ u
      (forecastSingleMixedRawPoint I Eout n N (fun a => R a.1 * v a)
        (forecastIntegerAxisMerge U basis S.value ks ka) deck) =
    (density ((fun a : Spatial => ((u a.1 : ℝ) - base a.1) / (τ * physicalN a.1 / 8)),
      forecastActiveCoordinateJoin U basis S.value v
        (fun a => (ka a : ℝ) / allocatedActiveIntegerGridScale U basis R S.value a)) : ℂ) *
    (rationalInactiveForecast law active
      (forecastInactiveFixedOutput B U basis S selected
        (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
      Y N volume (fun a _ => ks ⟨selected a, hselected a⟩)
      (fun output => (forecastCongruenceOutput (R := ℤ) short u
        (fun j => Sum.elim (fun i => forecastIntegerAxisMerge U basis S.value ks ka ⟨j, i⟩)
          (fun i => ((deck j () i).val : ℤ))) output : ZMod N)) : ℂ) := by
  let w : ∀ j, (I j → ℝ) × (Fin (n j) → ℤ) :=
    fun j => (fun i => R j * v ⟨j, i⟩,
      fun i => forecastIntegerAxisMerge U basis S.value ks ka ⟨j, i⟩)
  have hactive : forecastNormalizedActiveCoordinates short
      (allocatedFullMixedSiteValue (R := R) U basis w) =
      forecastActiveCoordinateJoin U basis S.value v
        (fun a => (ka a : ℝ) / allocatedActiveIntegerGridScale U basis R S.value a) := by
    rw [forecastActiveCoordinateJoin_mixed]
    congr 1
    · funext a
      change R a.1 * v a / R a.1 = v a
      exact mul_div_cancel_left₀ (v a) (hR a.1).ne'
    · funext a
      change ((forecastIntegerAxisMerge U basis S.value ks ka a.val : ℤ) : ℝ) / _ = _
      rw [forecastIntegerAxisMerge_active]
  have hgrid : (fun a (_ : (Finset.univ : Finset (Finset Empty))) =>
      forecastIntegerAxisMerge U basis S.value ks ka (selected a)) =
      (fun a (_ : (Finset.univ : Finset (Finset Empty))) => ks ⟨selected a, hselected a⟩) := by
    funext a t
    exact forecastIntegerAxisMerge_short U basis S.value ks ka ⟨selected a, hselected a⟩
  change (density (_, forecastNormalizedActiveCoordinates short
    (allocatedFullMixedSiteValue (R := R) U basis w)) : ℂ) * _ = _
  rw [hactive]
  congr 2
  congr 1

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Active" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Principal" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)
local notation "law" => principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)
local notation "single" => (fun _ : Fin m => Unit)

variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℝ)
variable {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω] {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout short)
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω →
  Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (volume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)

theorem forecastDensityPhysicalChartSource_measurable
    (hdensity : Measurable density) (u : X → ℤ) :
    Measurable (forecastDensityPhysicalChartSource B U basis S density selected sample x
      active Y N volume base physicalN τ u) := by
  let source := MixedCoveredJetSource I single Eout n N
  let w : source → ∀ j, (I j → ℝ) × (Fin (n j) → ℤ) :=
    fun z j => mixedArrayRegroup _ _ _ (z.1 j) ()
  have hw : Measurable w := by
    apply Measurable.of_eval
    intro j
    exact (measurable_pi_apply ()).comp
      ((mixedArrayRegroup _ _ _).measurable.comp
        ((measurable_pi_apply j).comp measurable_fst))
  have hcoord : Measurable (fun z : source =>
      forecastNormalizedActiveCoordinates short (allocatedFullMixedSiteValue (R := R) U basis (w z))) :=
    (forecastNormalizedActiveCoordinates_lipschitz short).continuous.measurable.comp
      ((allocatedFullMixedSiteValue_continuous (I := I) (R := R) U basis).measurable.comp hw)
  have hreal : Measurable (fun z : source => density
      ((fun a : Spatial => ((u a.1 : ℝ) - base a.1) / (τ * physicalN a.1 / 8)),
        forecastNormalizedActiveCoordinates short
          (allocatedFullMixedSiteValue (R := R) U basis (w z)))) :=
    hdensity.comp (measurable_const.prodMk hcoord)
  let integerData : source → (∀ j, Fin (n j) → ℤ) × (∀ j, Eout j → ℤ) :=
    fun z => (fun j i => (z.1 j).2 i (), fun j i => ((z.2 j () i).val : ℤ))
  have hdata : Measurable integerData := by
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro j
      apply Measurable.of_eval
      intro i
      exact (measurable_pi_apply ()).comp ((measurable_pi_apply i).comp
        (measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst)))
    · exact (measurable_of_finite
        (fun v : ∀ j, Unit → Eout j → ZMod N => fun j i => ((v j () i).val : ℤ))).comp
        measurable_snd
  let rational : (∀ j, Fin (n j) → ℤ) × (∀ j, Eout j → ℤ) → ℝ :=
    fun v => rationalInactiveForecast law active
      (forecastInactiveFixedOutput B U basis S selected
        (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
      Y N volume (fun a _ => v.1 (selected a).1 (selected a).2)
      (fun output => (forecastCongruenceOutput (R := ℤ) short u
        (fun j => Sum.elim (v.1 j) (v.2 j)) output : ZMod N))
  have hrational : Measurable rational := measurable_of_countable rational
  exact hreal.complex_ofReal.mul ((hrational.comp hdata).complex_ofReal)

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j))
  (euclideanSubspace (U j)))]
variable (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
variable [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]

local notation "chart" => mixedCoveredJetChart (O := single) U o basis hb bW N
local notation "region" => mixedCoveredJetRegion (O := single) (E := Eout) U o basis N
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "chartSource" => forecastDensityPhysicalChartSource B U basis S density selected sample x
  active Y N volume base physicalN τ
local notation "haar" => Measure.pi (fun j => Measure.pi (fun _ : Unit => ν j))
local notation "raw" => mixedCoveredJetRawReference (I := I) (O := single) (E := Eout) (n := n) N

theorem forecastDensityPhysicalChartSource_weighted_haar_integral
    (hdensity : Measurable density) (u : X → ℤ)
    (test : EuclideanJetLayers U single → ℂ) (htest : Measurable test) :
    (∫ y, restrictedComplexChartDensity chart region 1 (chartSource u) y * test y ∂haar) =
      (coveredJetArrayScale (O := single) U : ℂ) *
        ∫ z in region, chartSource u z * test (chart z) ∂raw := by
  exact mixedCoveredJet_weighted_complex_integral U o basis hb bW N ν _
    (fun j _ => (standardLatticeClosedQuarterBox_isCompact (J j)).isClosed.measurableSet)
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
    (chartSource u)
    (forecastDensityPhysicalChartSource_measurable B U basis S density selected sample x
      active Y N volume base physicalN τ hdensity u) test htest

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Active" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Principal" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)
local notation "law" => principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)
local notation "single" => (fun _ : Fin m => Unit)

variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℝ)
variable {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω] {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout short)
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω →
  Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (volume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)

local notation "deckSource" => forecastDensityPhysicalDeckSource B U basis S density selected sample x
  active Y N volume base physicalN τ

variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable (hb : ∀ j, Submodule.span ℤ (Set.range (basis j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (bW : ∀ j, Module.Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))

local notation "chart" => mixedCoveredJetChart (O := single) U o basis hb bW N
local notation "region" => mixedCoveredJetRegion (O := single) (E := Eout) U o basis N
  (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
local notation "chartSource" => forecastDensityPhysicalChartSource B U basis S density selected sample x
  active Y N volume base physicalN τ

local notation "target" => forecastDensityPhysicalTarget B U basis S density selected sample x
  active Y N volume base physicalN τ o hb bW

theorem forecastDensityPhysicalTarget_norm_le
    {M : ℝ} (hM : 0 ≤ M)
    (hsource : ∀ (z : A → ℤ) (outPoint : Out → ZMod N)
        (y : (Spatial → ℝ) × (Active → ℝ)),
      ‖(density y : ℂ) * (rationalInactiveForecast law active
        (forecastInactiveFixedOutput B U basis S selected
          (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
        Y N volume (fun a _ => z a) outPoint : ℂ)‖ ≤ M)
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hpoly : ∀ j v, coefficients (poly j) v ∈ U j) (u : X → ℤ) :
    ‖target poly hpoly u‖ ≤ M := by
  have hinj := mixedCoveredJetChart_injOn U o basis hb bW N
    (fun j (_ : Unit) => standardLatticeClosedQuarterBox (J j))
    (fun j _ => standardLatticeClosedQuarterBox_subset_smallBox (J j))
  have hbound (z : MixedCoveredJetSource I single Eout n N) :
      ‖chartSource u z‖ ≤ M := by
    exact hsource _ _ _
  have h := restrictedComplexChartDensity_norm_le chart region hinj (chartSource u)
    hM hbound (physicalSingleSiteValue U N poly hpoly (fun i => (u i : ℝ)))
  simpa only [forecastDensityPhysicalTarget] using h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open MeasureTheory BooleanCubeKernel
open scoped BigOperators Classical NNReal Matrix

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
variable {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
variable (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
variable {J : Fin m → Type*} [∀ j, Fintype (J j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

local notation "short" => allocatedShortAxis (I := I) U basis S.value
local notation "Spatial" => (Σ _ : X, Unit ⊕ Empty)
local notation "Active" => (Σ _a : {a : LayerSamplerAxis I n // ¬short a}, Unit)
local notation "Principal" => PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S)
local notation "law" => principalTupleWeights (α := Empty) B (layerSamplerDegree I n)
  (allocatedPrincipalSides B U basis S) (allocatedPrincipalSides_pos B U basis S)
local notation "single" => (fun _ : Fin m => Unit)

variable (density : (((Σ _ : X, Unit ⊕ Empty) → ℝ) ×
  ((Σ _a : {a : LayerSamplerAxis I n // ¬allocatedShortAxis (I := I) U basis S.value a}, Unit) → ℝ)) → ℝ)
variable {A : Type*} (selected : A → Σ j : Fin m, Fin (n j))
variable (sample : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
variable (x : G → IntegerScalarCubeBox Empty S.value)
variable {Ω : Type*} [Fintype Ω] {Eout : Fin m → Type*} [∀ j, Fintype (Eout j)]
local notation "Out" => Sigma (AllocatedCongruenceRankOutput X Eout short)
variable (active : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → FiniteProbabilityWeights Ω)
variable (Y : PrincipalIntegerTuples B (layerSamplerDegree I n) Empty
  (allocatedPrincipalSides B U basis S) → Ω →
  Sigma (AllocatedCongruenceRankOutput X Eout (allocatedShortAxis (I := I) U basis S.value)) → ℤ)
variable (N : ℕ) [NeZero N] (volume : ℝ)
variable (base : X → ℤ) (physicalN : X → ℕ) (τ : ℝ)

theorem forecastDensityPhysicalChartSource_continuous
    (hdensity : Continuous density) (u : X → ℤ) :
    Continuous (forecastDensityPhysicalChartSource B U basis S density selected sample x
      active Y N volume base physicalN τ u) := by
  let source := MixedCoveredJetSource I single Eout n N
  let w : source → ∀ j, (I j → ℝ) × (Fin (n j) → ℤ) :=
    fun z j => mixedArrayRegroup _ _ _ (z.1 j) ()
  have hw : Continuous w := by
    change Continuous (fun z : source => fun j =>
      ((fun i => (z.1 j).1 i ()), (fun i => (z.1 j).2 i ())))
    dsimp only [source]
    fun_prop
  have hcoord : Continuous (fun z : source =>
      forecastNormalizedActiveCoordinates short (allocatedFullMixedSiteValue (R := R) U basis (w z))) :=
    (forecastNormalizedActiveCoordinates_lipschitz short).continuous.comp
      ((allocatedFullMixedSiteValue_continuous (I := I) (R := R) U basis).comp hw)
  have hreal : Continuous (fun z : source => density
      ((fun a : Spatial => ((u a.1 : ℝ) - base a.1) / (τ * physicalN a.1 / 8)),
        forecastNormalizedActiveCoordinates short
          (allocatedFullMixedSiteValue (R := R) U basis (w z)))) :=
    hdensity.comp (continuous_const.prodMk hcoord)
  let integerData : source → (∀ j, Fin (n j) → ℤ) × (∀ j, Eout j → ℤ) :=
    fun z => (fun j i => (z.1 j).2 i (), fun j i => ((z.2 j () i).val : ℤ))
  have hdata : Continuous integerData := by
    apply Continuous.prodMk
    · change Continuous (fun z : source => fun j i => (z.1 j).2 i ())
      dsimp only [source]
      fun_prop
    · exact (continuous_of_discreteTopology
        (f := fun v : ∀ j, Unit → Eout j → ZMod N => fun j i => ((v j () i).val : ℤ))).comp
        continuous_snd
  let rational : (∀ j, Fin (n j) → ℤ) × (∀ j, Eout j → ℤ) → ℝ :=
    fun v => rationalInactiveForecast law active
      (forecastInactiveFixedOutput B U basis S selected
        (allocatedOriginalSampleInactiveCoefficients B selected sample) x)
      Y N volume (fun a _ => v.1 (selected a).1 (selected a).2)
      (fun output => (forecastCongruenceOutput (R := ℤ) short u
        (fun j => Sum.elim (v.1 j) (v.2 j)) output : ZMod N))
  have hrational : Continuous rational := continuous_of_discreteTopology
  exact (Complex.continuous_ofReal.comp hreal).mul
    (Complex.continuous_ofReal.comp (hrational.comp hdata))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.PreparedPolynomialLayer
noncomputable section
namespace OAI

section

namespace Erdos3

open VectorPolynomial
open scoped BigOperators

theorem exists_prepared_polynomial_layer {I J : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {j R : ℕ} {p δ : ℝ} (P : VectorPolynomial I ℝ (J → ℝ))
    (hP : DegreeLE (fun _ => 1) (j + 1) P) (hp : 0 ≤ p)
    (hR : 1 ≤ R) (hRp : (R : ℝ) ≤ Real.exp p) (hδ : 0 < δ)
    (N : I → ℕ) (f : (∀ i, Fin (N i)) → ℝ) :
    let D := Fintype.card J
    let T := (j + 1) * D
    let M := preparationCoordinateCap (j + 1) D T
    let share := δ / ((T : ℝ) * M + 1)
    let Q := preparationModulusCap (j + 1) M R p
    let C := preparationShrink (j + 1) (Fintype.card I) M R p share
    (M : ℝ) ≤ p → (∀ i, C ^ (T + 1) ≤ N i) →
    ∃ (q : ℕ) (S : ResidueBoxSlice N q) (L : RankPreparationFamily I J (j + 1))
      (ip : J → MvPolynomial I ℤ) (c : J → ℝ) (err : (∀ i, Fin (S.length i)) → J → ℝ),
      (∑ u, (L u).rank) ≤ T ∧ L.Sized D T ∧ L.PreparedHeights p R ∧
      (∀ u, HasLayerSamplingRank (u.val + 1) (fun i => (S.length i : ℝ)) R (L u).space (L u).poly) ∧
      0 < q ∧ q ≤ Q ^ T ∧ (∀ i, 0 < S.length i ∧ (N i : ℝ) ≤ C ^ T * S.length i) ∧
      ((𝔼 x, f x) ≤ 𝔼 x : (∀ i, Fin (S.length i)), f (S.point x)) ∧
      (∀ k, (ip k).totalDegree ≤ j + 1) ∧ (∀ x k, |err x k| ≤ δ) ∧
      ∀ x k, eval (fun i => ((S.point x i).val : ℝ)) P k =
        L.value (fun i => ((x i).val : ℝ)) k +
        (MvPolynomial.eval (fun i => ((x i).val : ℤ)) (ip k) : ℝ) + c k + err x k := by
  classical
  intro D T M share Q C hM hlarge
  have hshare : 0 < share := by dsimp [share]; positivity
  let L₀ := RankPreparationFamily.initial (j := j) P
  have hpot : L₀.potential = T := RankPreparationFamily.initial_potential P
  obtain ⟨q, S, L, ip, c, err, hpotL, hsize, hheight, hgood, hq, hqbound, hlength,
    hscore, hip, herr, hid⟩ :=
    RankPreparationFamily.exists_prepared_family (t := 0) (T := T) T L₀ N hp hR hRp hshare
      hpot.le (by omega) (RankPreparationFamily.initial_sized P)
      (RankPreparationFamily.initial_heights P hp hP) hM f hlarge
  refine ⟨q, S, L, ip, c, err, ?_, ?_, hheight, hgood, hq, hqbound, hlength,
    hscore, hip, ?_, ?_⟩
  · exact (sum_ranks_le_potential (fun u => (L u).rank)).trans (hpotL.trans hpot.le)
  · simpa only [Nat.zero_add] using hsize
  · intro x k
    apply (herr x k).trans
    have hden : 0 < (T : ℝ) * M + 1 := by positivity
    change (T : ℝ) * M * (δ / ((T : ℝ) * M + 1)) ≤ δ
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hden).mpr
    nlinarith
  · intro x k
    have h := hid x k
    rw [RankPreparationFamily.initial_value] at h
    exact h

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedModularRankRationalDecay
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} {L : ℕ}
    [Fintype G] [Fintype X] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
    [∀ a, Fintype (B a)]

variable (inactive : LayerSamplerAxis I n → Prop)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (r : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : ∀ j, AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, a.val⟩)

theorem allocatedCongruence_crt_rational_decay_of_bad_product
    (hm : 0 < m) (P : Finset ℕ) [∀ p : P, NeZero p.val]
    (A e : ℕ → ℕ) (hp : ∀ p ∈ P, p.Prime) (C : ℝ) (hC : 0 ≤ C) (R : ℕ)
    (hbad : (∏ p : P, p.val ^ allocatedCongruenceBadDepth
      inactive noise r projection spatial kernel block P A C p.val) ≤ R)
    (base : X → ℤ) (v : LayerSamplerVariables G I n B → ℤ)
    (origin : ∀ p : P, LayerSamplerLongVariables inactive G B → ZMod (p.val ^ A p.val))
    (χ : AddChar (Sigma (AllocatedCongruenceRankOutput X E inactive) →
      ZMod (∏ p : P, p.val ^ A p.val)) ℂ) :
    letI : DecidableEq P := Classical.decEq _
    ‖finiteImageCharacteristic (crtPrimePowerPolynomialLaw (V := LayerSamplerLongVariables inactive G B)
        (fun p : P => p.val) (fun p : P => A p.val))
      (fun x j => (crtPrimePowerIntegerPolynomialOutput (fun p : P => p.val) (fun p : P => A p.val)
        (fun p : P => e p.val)
        (primePower_crt_coprime (fun p : P => p.val) (fun p : P => A p.val)
          (fun p => hp p.val p.property) Subtype.val_injective)
        (fun j => allocatedCongruenceIntegerPolynomial inactive j base noise r (projection j) v)
        origin x j : ZMod (∏ p : P, p.val ^ A p.val))) χ‖ ≤
      ((R * ∏ p : P, p.val ^ e p.val : ℕ) : ℝ) ^
        (modularRankDecayExponent m C * modularRankChargeFactor m) *
        (orderOf χ : ℝ) ^ (-modularRankDecayExponent m C) := by
  let : DecidableEq P := Classical.decEq _
  let b := allocatedCongruenceBadDepth inactive noise r projection spatial kernel block P A C
  have h := crt_integer_polynomial_rational_characteristic_decay hm
    (fun p : P => p.val) (fun p : P => A p.val) (fun p : P => b p.val) (fun p : P => e p.val)
    (fun p => hp p.val p.property) Subtype.val_injective C hC
    (fun j => allocatedCongruenceIntegerPolynomial inactive j base noise r (projection j) v)
    (fun j o => allocatedCongruenceIntegerPolynomial_degree inactive j base noise r (projection j) v o)
    (fun p a ha hA j w hw =>
      allocatedCongruenceIntegerPolynomial_rank_of_good inactive noise r projection spatial kernel block
        P C p a (allocatedCongruence_largest_bad_depth_good inactive noise r projection spatial kernel block
          P A C p a ha hA) base v j w hw) origin χ
  exact h.trans (mul_le_mul_of_nonneg_right
    (crtPolynomialCharge_le_of_bad_product (fun p : P => p.val) (fun p : P => b p.val)
      (fun p : P => e p.val) m hC hbad) (Real.rpow_nonneg (Nat.cast_nonneg _) _))

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Polynomial.AllocatedSeparatedCongruencePolynomial
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial

open _root_.MvPolynomial _root_.OAI.MvPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*}
    [Fintype G] [∀ j, Fintype (I j)] [∀ a, Fintype (B a)]

noncomputable def allocatedUnconditionedCongruenceIntegerPolynomial
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (base : X → ℤ)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (r : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ) :
    AllocatedCongruenceRankOutput X E inactive j →
      MvPolynomial (LayerSamplerVariables G I n B) ℤ
  | .inl x => C (base x.val) + spatialRankPolynomial (fun d => noise (d, x.val))
  | .inr (.inl i) => modularBoundedCoefficientPolynomial (j.val + 1) (fun q => r j q i)
  | .inr (.inr a) => modularBoundedCoefficientPolynomial (j.val + 1)
      (projection (allocatedCongruenceIntegerEmbedding inactive j a))

noncomputable def allocatedSeparatedCongruencePolynomial
    (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (base : X → ℤ)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (r : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (o : AllocatedCongruenceRankOutput X E inactive j) :
    MvPolynomial (LayerSamplerLongVariables inactive G B ⊕
      (PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty)) ℤ :=
  rename (samplerSeparatedVariable inactive (layerSamplerDegree I n))
    (allocatedUnconditionedCongruenceIntegerPolynomial inactive j base noise r projection o)

variable (inactive : LayerSamplerAxis I n → Prop) (j : Fin m)
    (base : X → ℤ)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (r : ∀ j : Fin m,
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (projection : AllocatedDegreeActiveAxis inactive j →
      BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → ℤ)
    (o : AllocatedCongruenceRankOutput X E inactive j)

theorem allocatedUnconditionedCongruenceIntegerPolynomial_degree :
    (allocatedUnconditionedCongruenceIntegerPolynomial inactive j base noise r projection o).totalDegree ≤
      j.val + 1 := by
  rcases o with x | i | a
  · apply (totalDegree_add _ _).trans
    apply max_le
    · rw [totalDegree_C]
      exact Nat.zero_le _
    · exact (spatialRankPolynomial_degree _).trans (by omega)
  · exact modularBoundedCoefficientPolynomial_degree _ _
  · exact modularBoundedCoefficientPolynomial_degree _ _

theorem allocatedSeparatedCongruencePolynomial_degree :
    (allocatedSeparatedCongruencePolynomial inactive j base noise r projection o).totalDegree ≤
      j.val + 1 :=
  (totalDegree_rename_le _ _).trans
    (allocatedUnconditionedCongruenceIntegerPolynomial_degree inactive j base noise r projection o)

theorem allocatedUnconditionedCongruenceIntegerPolynomial_condition
    (v : LayerSamplerVariables G I n B → ℤ) :
    conditionPolynomial (allocatedLongEmbedding inactive) (allocatedLongEmbedding inactive).injective v
      (allocatedUnconditionedCongruenceIntegerPolynomial inactive j base noise r projection o) =
      allocatedCongruenceIntegerPolynomial inactive j base noise r projection v o := by
  rcases o with x | i | a <;> rfl

theorem allocatedSeparatedCongruencePolynomial_eval
    (long : LayerSamplerLongVariables inactive G B → ℤ)
    (raw : PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty → ℤ) :
    MvPolynomial.eval (Sum.elim long raw)
      (allocatedSeparatedCongruencePolynomial inactive j base noise r projection o) =
      MvPolynomial.eval long (allocatedCongruenceIntegerPolynomial inactive j base noise r projection
        (samplerFrozenRaw (layerSamplerDegree I n) raw) o) := by
  rw [allocatedSeparatedCongruencePolynomial, eval_rename_samplerSeparatedVariable]
  rw [← allocatedUnconditionedCongruenceIntegerPolynomial_condition]
  rfl

theorem allocatedSeparatedCongruencePolynomial_integerLongOutput
    (raw : PrincipalTupleIndex B (layerSamplerDegree I n) × Option Empty → ℤ)
    (N : ℕ) (long : LayerSamplerLongVariables inactive G B → ZMod N) :
    integerLongPolynomialOutput
      (allocatedSeparatedCongruencePolynomial inactive j base noise r projection) raw N long o =
      MvPolynomial.eval (fun k => ((long k).val : ℤ))
        (allocatedCongruenceIntegerPolynomial inactive j base noise r projection
          (samplerFrozenRaw (layerSamplerDegree I n) raw) o) :=
  allocatedSeparatedCongruencePolynomial_eval inactive j base noise r projection o _ raw

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.AllocatedShortRankWitnessWidth
noncomputable section
namespace OAI

section

namespace Erdos3.VectorPolynomial
open scoped Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} {L : ℕ}

def allocatedReadCoefficientChartResidues {M : ℕ}
    (f : AllocatedActualCoefficientIndex G X I E n B → ZMod M) :
    CoefficientChartResidues (LayerSamplerVariables G I n B) n E M :=
  fun j q => Sum.elim (fun i => allocatedReadProjection f ⟨j,Sum.inr i⟩ q)
    (allocatedReadDeck f j q)

def allocatedChartActualResidues {M : ℕ}
    (noise : Option (LayerSamplerVariables G I n B) × X → ZMod M)
    (chart : CoefficientChartResidues (LayerSamplerVariables G I n B) n E M) :
    AllocatedActualCoefficientIndex G X I E n B → ZMod M :=
  allocatedMixedFullArray
    (Sum.elim noise (fun ⟨j,q,i⟩ => chart j q (Sum.inl i)))
    (fun ⟨j,q,i⟩ => chart j q (Sum.inr i)) (fun _ => 0)

@[simp] theorem allocatedChartActualResidues_noise {M : ℕ}
    (noise : Option (LayerSamplerVariables G I n B) × X → ZMod M)
    (chart : CoefficientChartResidues (LayerSamplerVariables G I n B) n E M) :
    allocatedReadNoise (allocatedChartActualResidues noise chart) = noise := rfl

@[simp] theorem allocatedChartActualResidues_deck {M : ℕ}
    (noise : Option (LayerSamplerVariables G I n B) × X → ZMod M)
    (chart : CoefficientChartResidues (LayerSamplerVariables G I n B) n E M) :
    allocatedReadDeck (allocatedChartActualResidues noise chart) =
      fun j q i => chart j q (Sum.inr i) := rfl

@[simp] theorem allocatedChartActualResidues_integer {M : ℕ}
    (noise : Option (LayerSamplerVariables G I n B) × X → ZMod M)
    (chart : CoefficientChartResidues (LayerSamplerVariables G I n B) n E M)
    (j : Fin m) (i : Fin (n j)) :
    allocatedReadProjection (allocatedChartActualResidues noise chart) ⟨j,Sum.inr i⟩ =
      fun q => chart j q (Sum.inl i) := rfl

variable [Fintype G] [Fintype X] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
    [∀ a, Fintype (B a)]

def allocatedChartResiduePrimePowerWitness
    (inactive : LayerSamplerAxis I n → Prop) (C : ℝ)
    (P : Finset ℕ) [∀ p : P, NeZero p.val] (A : ℕ → ℕ)
    (M : ℕ) (hdiv : ∀ p : P, p.val ^ A p.val ∣ M)
    (noise : Option (LayerSamplerVariables G I n B) × X → ZMod M)
    (chart : CoefficientChartResidues (LayerSamplerVariables G I n B) n E M) : Prop :=
  allocatedResiduePrimePowerWitness inactive C P A M hdiv
    (allocatedChartActualResidues noise chart)

theorem allocatedChartResiduePrimePowerWitness_read
    (inactive : LayerSamplerAxis I n → Prop) (C : ℝ)
    (P : Finset ℕ) [∀ p : P, NeZero p.val] (A : ℕ → ℕ)
    (M : ℕ) (hdiv : ∀ p : P, p.val ^ A p.val ∣ M)
    (f : AllocatedActualCoefficientIndex G X I E n B → ZMod M) :
    allocatedChartResiduePrimePowerWitness inactive C P A M hdiv
      (allocatedReadNoise f) (allocatedReadCoefficientChartResidues f) =
      allocatedResiduePrimePowerWitness inactive C P A M hdiv f := by
  unfold allocatedChartResiduePrimePowerWitness
  apply allocatedResiduePrimePowerWitness_congr_outputs
  · rfl
  · rfl
  · intro j i
    rfl

theorem allocatedChartResiduePrimePowerWitness_iff_actual
    (inactive : LayerSamplerAxis I n → Prop)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, b.val⟩)
    (C : ℝ) (P : Finset ℕ) [∀ p : P, NeZero p.val] (A : ℕ → ℕ)
    (M : ℕ) (hdiv : ∀ p : P, p.val ^ A p.val ∣ M)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ) :
    allocatedChartResiduePrimePowerWitness inactive C P A M hdiv
      (allocatedReadNoise (fun i => (f i : ZMod M)))
      (allocatedReadCoefficientChartResidues (fun i => (f i : ZMod M))) ↔
      ∀ p : P, allocatedActualModulusBad inactive spatial kernel block C (p.val ^ A p.val) f := by
  rw [allocatedChartResiduePrimePowerWitness_read]
  exact allocatedResiduePrimePowerWitness_iff_actual inactive spatial kernel block C P A M hdiv f

omit [Fintype G] [Fintype X] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)] [∀ a, Fintype (B a)] in

theorem allocatedReadCoefficientChartResidues_sampler
    (M : ℕ) (f : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (x : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (hinteger : ∀ (j : Fin m) (i : Fin (n j))
      (q : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)),
      allocatedReadProjection f ⟨j,Sum.inr i⟩ q = (x j).2 i q) :
    allocatedReadCoefficientChartResidues (fun i => (f i : ZMod M)) =
      coefficientSamplerChartResidues M x (fun j q i => ((allocatedReadDeck f j q i : ℤ) : ZMod M)) := by
  funext j q i
  cases i with
  | inl i => exact congrArg (fun z : ℤ => (z : ZMod M)) (hinteger j i q)
  | inr i => rfl

theorem allocatedChartResiduePrimePowerWitness_sampler_iff_actual
    (inactive : LayerSamplerAxis I n → Prop)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, b.val⟩)
    (C : ℝ) (P : Finset ℕ) [∀ p : P, NeZero p.val] (A : ℕ → ℕ)
    (M : ℕ) (hdiv : ∀ p : P, p.val ^ A p.val ∣ M)
    (f : AllocatedActualCoefficientIndex G X I E n B → ℤ)
    (x : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (hinteger : ∀ (j : Fin m) (i : Fin (n j))
      (q : BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1)),
      allocatedReadProjection f ⟨j,Sum.inr i⟩ q = (x j).2 i q) :
    allocatedChartResiduePrimePowerWitness inactive C P A M hdiv
      (fun q => ((allocatedReadNoise f q : ℤ) : ZMod M))
      (coefficientSamplerChartResidues M x (fun j q i => ((allocatedReadDeck f j q i : ℤ) : ZMod M))) ↔
      ∀ p : P, allocatedActualModulusBad inactive spatial kernel block C (p.val ^ A p.val) f := by
  rw [← allocatedReadCoefficientChartResidues_sampler M f x hinteger]
  exact allocatedChartResiduePrimePowerWitness_iff_actual inactive spatial kernel block C P A M hdiv f

theorem allocatedChartResiduePrimePowerWitness_mixedArray_iff_actual
    (inactive : LayerSamplerAxis I n → Prop)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j, b.val⟩)
    (C : ℝ) (P : Finset ℕ) [∀ p : P, NeZero p.val] (A : ℕ → ℕ)
    (M : ℕ) (hdiv : ∀ p : P, p.val ^ A p.val ∣ M)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (x : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n)
    (deck : ∀ j, BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val + 1) → E j → ℤ)
    (continuous : AllocatedFullContinuousCoefficientIndex G I n B → ℤ) :
    allocatedChartResiduePrimePowerWitness inactive C P A M hdiv
      (fun q => (noise q : ZMod M))
      (coefficientSamplerChartResidues M x (fun j q i => (deck j q i : ZMod M))) ↔
      ∀ p : P, allocatedActualModulusBad inactive spatial kernel block C (p.val ^ A p.val)
        (allocatedMixedFullArray
          (Sum.elim noise (fun ⟨j,q,i⟩ => (x j).2 i q))
          (fun ⟨j,q,i⟩ => deck j q i) continuous) := by
  exact allocatedChartResiduePrimePowerWitness_sampler_iff_actual
    inactive spatial kernel block C P A M hdiv
    (allocatedMixedFullArray
      (Sum.elim noise (fun ⟨j,q,i⟩ => (x j).2 i q))
      (fun ⟨j,q,i⟩ => deck j q i) continuous) x (fun _ _ _ => rfl)

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} {I E : Fin m → Type*} {n : Fin m → ℕ}
    {B : LayerSamplerAxis I n → Type*} {L : ℕ}
variable [Fintype G] [Fintype X] [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
    [∀ a, Fintype (B a)]

theorem allocatedChartResiduePrimePowerWitness_integerDeck_iff
    (inactive : LayerSamplerAxis I n → Prop)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j,b.val⟩)
    (C : ℝ) (P : Finset ℕ) [∀ p : P, NeZero p.val] (A : ℕ → ℕ)
    (q : ℕ) [NeZero q] (hdiv : ∀ p : P, p.val ^ A p.val ∣ q)
    (noise : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (a : CoefficientIntegerScalarIndex (LayerSamplerVariables G I n B) n → ℤ)
    (r : CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E q) :
    allocatedChartResiduePrimePowerWitness inactive C P A q hdiv
      (fun v => (noise v : ZMod q)) (coefficientIntegerDeckChartResidues q a r) ↔
    ∀ p : P, allocatedActualModulusBad inactive spatial kernel block C (p.val ^ A p.val)
      (allocatedMixedFullArray (Sum.elim noise a)
        (fun ⟨j,e,i⟩ => ((r j e i).val : ℤ)) (fun _ => 0)) := by
  let f := allocatedMixedFullArray (Sum.elim noise a)
    (fun ⟨j,e,i⟩ => ((r j e i).val : ℤ)) (fun _ => 0)
  have hchart : allocatedReadCoefficientChartResidues (fun i => (f i : ZMod q)) =
      coefficientIntegerDeckChartResidues q a r := by
    funext j e i
    cases i with
    | inl i => rfl
    | inr i =>
      change (((r j e i).val : ℤ) : ZMod q) = r j e i
      simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  have h := allocatedChartResiduePrimePowerWitness_iff_actual
    inactive spatial kernel block C P A q hdiv f
  rw [hchart] at h
  exact h

variable (B) {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (S : LayerSamplerScale (G := G) B U b R σ)

theorem allocatedSpatialRankReferenceLaw
    (inactive : LayerSamplerAxis I n → Prop)
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j,b.val⟩)
    (C : ℝ) (P : Finset ℕ) [∀ p : P, NeZero p.val] (A : ℕ → ℕ)
    (q : ℕ) [NeZero q] (hdiv : ∀ p : P, p.val ^ A p.val ∣ q)
    (noiseLaw : PMF (Option (LayerSamplerVariables G I n B) × X → ℤ)) :
    (∑' z, (noiseLaw z).toReal *
      ∫ a : CoefficientSamplerArrays (K := LayerSamplerVariables G I n B) I n ×
          CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E q,
        (if allocatedChartResiduePrimePowerWitness inactive C P A q hdiv
          (fun v => (z v : ZMod q)) (coefficientSamplerChartResidues q a.1 a.2)
          then (1 : ℝ) else 0)
        ∂(allocatedCoefficientSource B U b hR hσ S).prod
          (PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E q)).toMeasure) =
    ((noiseLaw.bind fun z => (allocatedCoefficientIntegerPMF B U b hR hσ S).bind
      fun a => (PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E q)).map
        fun r => decide (∀ p : P, allocatedActualModulusBad inactive spatial kernel block C (p.val ^ A p.val)
          (allocatedMixedFullArray (Sum.elim z a)
            (fun ⟨j,e,i⟩ => ((r j e i).val : ℤ)) (fun _ => 0)))) true).toReal := by
  have h := allocatedSpatialCoefficientReferenceLaw B U b hR hσ S q noiseLaw
    (PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E q))
    (allocatedChartResiduePrimePowerWitness inactive C P A q hdiv)
  simpa only [allocatedChartResiduePrimePowerWitness_integerDeck_iff
    inactive spatial kernel block C P A q hdiv] using h

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
    {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (S : LayerSamplerScale (G := G) B U basis R σ)

noncomputable local instance spatialReferenceSmoothFintype :
    Fintype (AllocatedFullSmoothCoefficientIndex G X I n B) := inferInstance
noncomputable local instance spatialReferenceDeckFintype :
    Fintype (CoefficientDeckScalarIndex (LayerSamplerVariables G I n B) E) := inferInstance
noncomputable local instance spatialReferenceDeckDecidableEq :
    DecidableEq (CoefficientDeckScalarIndex (LayerSamplerVariables G I n B) E) := Classical.decEq _

theorem allocatedSpatialRank_cell_bind_eq
    (stride : X → ℕ) (hstride : ∀ x, 0 < stride x)
    (residue : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (V : Option (LayerSamplerVariables G I n B) × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
      (residueProfileWidth stride V)) (N : ℕ) [NeZero N]
    {Y : Type*}
    (test : (AllocatedFullSmoothCoefficientIndex G X I n B → ℤ) →
      (CoefficientDeckScalarIndex (LayerSamplerVariables G I n B) E → ZMod N) → Y) :
    ((residueSmoothPMF residue stride hstride V hV hZ).bind fun noise =>
      (allocatedCoefficientIntegerPMF B U basis hR hσ S).bind fun a =>
        (PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E N)).map
          fun deck => test (Sum.elim noise a) (coefficientDeckScalarEquiv deck)) =
    ((independentProductPMF (allocatedFullSmoothScalarPMF B U basis hR hσ S
      (residueSmoothScalarPMFs residue stride hstride V hV hZ))).bind fun z =>
        (PMF.uniformOnFinite
          (CoefficientDeckScalarIndex (LayerSamplerVariables G I n B) E → ZMod N)).map
          fun deck => test (allocatedFullSmoothAffine (fun x => (stride x : ℤ)) residue z) deck) := by
  rw [allocatedFullSmoothProductPMF_factorization, PMF.bind_bind]
  simp_rw [PMF.bind_map]
  rw [residueSmoothPMF, residueSmoothIndexPMF_eq_independent, PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext noise
  apply congrArg (PMF.bind _)
  funext a
  simp only [Function.comp_apply]
  have haff : Sum.elim (residueLatticeArray residue stride noise) a =
      allocatedFullSmoothAffine (fun x => (stride x : ℤ)) residue (Sum.elim noise a) := by
    funext t
    cases t <;> rfl
  rw [haff]
  exact coefficientDeckScalar_uniform_test N
    (test (allocatedFullSmoothAffine (fun x => (stride x : ℤ)) residue (Sum.elim noise a)))

noncomputable def allocatedSpatialRankSelectedWidth {L : ℕ}
    (spatial : Fin L ↪ G) (stride : X → ℕ)
    (V : Option (LayerSamplerVariables G I n B) × X → ℝ) :
    AllocatedSmoothRankCoefficientIndex X (allocatedGridAxis (I := I) U basis S.value) L → ℝ :=
  allocatedSelectedSmoothWidth B U basis S (allocatedGridAxis (I := I) U basis S.value)
    (fun l x => residueProfileWidth stride V (some (.inl (spatial l)),x))

theorem allocatedSpatialRank_cell_event {L N D : ℕ} [NeZero N]
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis
      (allocatedGridAxis (I := I) U basis S.value) j, Fin L ↪ B ⟨j,b.val⟩)
    (hm : 0 < m) (stride : X → ℕ) (hstride : ∀ x, 0 < stride x)
    (residue : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (V : Option (LayerSamplerVariables G I n B) × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
      (residueProfileWidth stride V))
    (P : Finset ℕ) (A : ℕ → ℕ) [∀ p : P, NeZero p.val]
    (hprime : ∀ p ∈ P, p.Prime) (hcover : ∀ p ∈ P, p ^ A p ∣ N)
    (hpositive : ∀ p ∈ P, 0 < A p)
    (hdeep : ∀ p ∈ P, ∀ x, 2 * (stride x).factorization p ≤ A p)
    (hD : Fintype.card X + ∑ j : Fin m, (Fintype.card (E j) + n j) ≤ D)
    {C : ℝ} (hC : 0 ≤ C)
    (hL : ⌈2 * (C + D + 10) / modularRankSmallBallExponent m⌉₊ ≤ L)
    (hthreshold : ∀ p ∈ P, modularCoefficientPrimeThreshold m ≤ p ^ A p)
    (hlarge : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) *
      (∏ p : P, p.val ^ A p.val) ≤ allocatedSpatialRankSelectedWidth B U basis S spatial stride V j) :
    (((residueSmoothPMF residue stride hstride V hV hZ).bind fun noise =>
      (allocatedCoefficientIntegerPMF B U basis hR hσ S).bind fun a =>
      (PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E N)).map
        fun deck => decide (∀ p : P, allocatedActualModulusBad
          (allocatedGridAxis (I := I) U basis S.value) spatial kernel block C (p.val ^ A p.val)
          (allocatedMixedFullArray (Sum.elim noise a)
            (fun ⟨j,e,i⟩ => ((deck j e i).val : ℤ)) (fun _ => 0)))) true).toReal ≤
      1 / ((∏ p : P, p.val ^ A p.val : ℕ) : ℝ) ^ 10 +
        ∑ j, 16 * (probabilityProfileLipschitz : ℝ) * (∏ p : P, p.val ^ A p.val) /
          allocatedSpatialRankSelectedWidth B U basis S spatial stride V j := by
  let inactive := allocatedGridAxis (I := I) U basis S.value
  let noiseCenter : Fin L → X → ℝ :=
    fun l x => residueProfileCenter residue stride (some (.inl (spatial l)),x)
  let noiseWidth : Fin L → X → ℝ :=
    fun l x => residueProfileWidth stride V (some (.inl (spatial l)),x)
  let center := allocatedSelectedSmoothCenter B U basis S inactive noiseCenter
  let width := allocatedSelectedSmoothWidth B U basis S inactive noiseWidth
  let noisePMF := residueSmoothScalarPMFs residue stride hstride V hV hZ
  let laws := allocatedFullSmoothScalarPMF B U basis hR hσ S noisePMF
  have hnw : ∀ l x, 0 < noiseWidth l x :=
    fun l x => residueProfileWidth_pos stride V hstride hV _
  have hnm : ∀ l x, 0 < shiftedSmoothSampleSum (noiseCenter l x) (noiseWidth l x) :=
    fun l x => shiftedSmoothProductMass_coordinate_pos _ _
      (residueProfileWidth_pos stride V hstride hV) hZ _
  have hactive := allocatedGridPrincipalRank_active B U basis S
  have hw : ∀ j, 0 < width j :=
    allocatedSelectedSmoothWidth_pos B U basis hR S inactive noiseWidth hnw
  have hmasses : ∀ j, 0 < shiftedSmoothSampleSum (center j) (width j) :=
    allocatedSelectedSmoothMass_pos B U basis hR S inactive noiseCenter noiseWidth hnm hactive
  have hz : 0 < shiftedSmoothProductMass center width := by
    rw [shiftedSmoothProductMass_eq_prod _ _ hw]
    exact Finset.prod_pos (fun j _ => hmasses j)
  have hcoordinate : ∀ i, laws (allocatedSmoothFullEmbedding inactive spatial block i) =
      shiftedSmoothCoefficientPMF (center i) (width i) (hw i)
        (shiftedSmoothProductMass_coordinate_pos center width hw hz i) := by
    intro i
    exact allocatedFullSmoothScalarPMF_selected B U basis hR hσ S inactive spatial block
      noiseCenter noiseWidth noisePMF hnw hnm (fun _ _ => rfl) hactive i
  have h := allocatedAffineProductMixed_primePower_event inactive spatial kernel block
    (fun _ => 0) stride hstride residue laws hm center width hw hz hcoordinate
    P A hprime hcover hpositive hdeep hD hC hL hthreshold hlarge
  let test := fun (smooth : AllocatedFullSmoothCoefficientIndex G X I n B → ℤ)
      (deck : CoefficientDeckScalarIndex (LayerSamplerVariables G I n B) E → ZMod N) =>
    decide (∀ p : P, allocatedActualModulusBad inactive spatial kernel block C (p.val ^ A p.val)
      (allocatedMixedFullArray smooth (fun t => ((deck t).val : ℤ)) (fun _ => 0)))
  have he := allocatedSpatialRank_cell_bind_eq B U basis hR hσ S stride hstride residue V hV hZ N test
  exact (congrArg (fun p : PMF Bool => (p true).toReal) he).trans_le h

theorem allocatedSpatialRank_reference_event {L N D : ℕ} [NeZero N]
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis
      (allocatedGridAxis (I := I) U basis S.value) j, Fin L ↪ B ⟨j,b.val⟩)
    (hm : 0 < m) (stride : X → ℕ) (hstride : ∀ x, 0 < stride x)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
    (V : Option (LayerSamplerVariables G I n B) × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z)
    (hscale : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth stride V z)
    (P : Finset ℕ) (A : ℕ → ℕ) [∀ p : P, NeZero p.val]
    (hprime : ∀ p ∈ P, p.Prime) (hcover : ∀ p ∈ P, p ^ A p ∣ N)
    (hpositive : ∀ p ∈ P, 0 < A p)
    (hdeep : ∀ p ∈ P, ∀ x, 2 * (stride x).factorization p ≤ A p)
    (hD : Fintype.card X + ∑ j : Fin m, (Fintype.card (E j) + n j) ≤ D)
    {C : ℝ} (hC : 0 ≤ C)
    (hL : ⌈2 * (C + D + 10) / modularRankSmallBallExponent m⌉₊ ≤ L)
    (hthreshold : ∀ p ∈ P, modularCoefficientPrimeThreshold m ≤ p ^ A p)
    (hlarge : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) *
      (∏ p : P, p.val ^ A p.val) ≤ allocatedSpatialRankSelectedWidth B U basis S spatial stride V j) :
    (((selectedResidueSmoothPMF stride cells V hV hZ).bind fun noise =>
      (allocatedCoefficientIntegerPMF B U basis hR hσ S).bind fun a =>
      (PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E N)).map
        fun deck => decide (∀ p : P, allocatedActualModulusBad
          (allocatedGridAxis (I := I) U basis S.value) spatial kernel block C (p.val ^ A p.val)
          (allocatedMixedFullArray (Sum.elim noise a)
            (fun ⟨j,e,i⟩ => ((deck j e i).val : ℤ)) (fun _ => 0)))) true).toReal ≤
      1 / ((∏ p : P, p.val ^ A p.val : ℕ) : ℝ) ^ 10 +
        ∑ j, 16 * (probabilityProfileLipschitz : ℝ) * (∏ p : P, p.val ^ A p.val) /
          allocatedSpatialRankSelectedWidth B U basis S spatial stride V j := by
  have hc (r : cells) : 0 < shiftedSmoothProductMass
      (residueProfileCenter (boundedColumnResidueRepresentative stride r.val) stride)
      (residueProfileWidth stride V) := by
    rw [shiftedSmoothProductMass_eq_prod _ _ (residueProfileWidth_pos stride V hstride hV)]
    exact Finset.prod_pos (fun z _ => shiftedSmoothSampleSum_pos _ (hscale z))
  apply selectedResidueSmoothPMF_bind_le_of_cells stride hstride cells V hV hZ hc
  intro r
  exact allocatedSpatialRank_cell_event B U basis hR hσ S spatial kernel block hm stride hstride
    (boundedColumnResidueRepresentative stride r.val) V hV (hc r) P A hprime hcover hpositive
    hdeep hD hC hL hthreshold hlarge

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open Module Submodule MeasureTheory
open scoped BigOperators Classical NNReal

variable {m : ℕ} {G : Type} [Fintype G] {I : Fin m → Type} [∀ j, Fintype (I j)]
variable {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type) [∀ a, Fintype (B a)]
variable {J E : Fin m → Type} [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)] [∀ j, Fintype (E j)]
variable (U : ∀ j, Submodule ℝ (J j → ℝ))
variable (bW : ∀ j, Basis (E j) ℤ
  (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))))
variable (b : ∀ j, Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
variable (hb : ∀ j, span ℤ (Set.range (b j)) = projectedIntegerLattice (euclideanSubspace (U j)))
variable (o : ∀ j, OrthonormalBasis (I j) ℝ (euclideanSubspace (U j)))
variable {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U b R σ)

variable (C V : Fin m → ℝ≥0)
variable (hC : ∀ j x, ‖normalizedOrthogonalChart (euclideanSubspace (U j)) (b j) x‖ ≤ C j * ‖x‖)
variable (hV : ∀ j, 0 ≤ mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ∧
  mixedDensityCovolumeRatio (euclideanSubspace (U j)) (b j) ≤ V j)

include hC hV in

theorem exists_allocated_physical_rank_witness_comparison
    (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j) (hσ1 : ∀ j, σ j ≤ 1)
    (Cinv : Fin m → ℝ) (hCinv : ∀ j, 0 ≤ Cinv j)
    (hchart : ∀ j v, ‖(normalizedOrthogonalChart (euclideanSubspace (U j)) (b j)).symm v‖ ≤ Cinv j * ‖v‖)
    (hsmall : ∀ j, Cinv j * ((Fintype.card (I j) : ℝ) + 1) * R j ≤ 1/4)
    (q : ℕ) [NeZero q] (hq : 0 < q)
    {P δ : ℝ} (hP : 0 ≤ P) (hmP : (m : ℝ) ≤ P)
    (hK : (Fintype.card (LayerSamplerVariables G I n B) : ℝ) ≤ P)
    (hRP : ∀ j, (R j)⁻¹ ≤ Real.exp P) (hσP : ∀ j, (σ j)⁻¹ ≤ Real.exp P)
    (hcount : ∀ j : Fin m,
      (Fintype.card (BoundedCoefficientExponent (LayerSamplerVariables G I n B) (j.val+1)) : ℝ) ≤ P)
    (hI : ∀ j, (Fintype.card (I j) : ℝ) ≤ P) (hn : ∀ j, (n j : ℝ) ≤ P)
    (hJ : ∀ j, (Fintype.card (J j) : ℝ) ≤ P)
    (hAP : (probabilityProfileLipschitz : ℝ) ≤ Real.exp P)
    (hLP : (S.value : ℝ) ≤ Real.exp P)
    (hCP : ∀ j, (C j : ℝ) ≤ Real.exp P) (hVP : ∀ j, (V j : ℝ) ≤ Real.exp P)
    (hqP : (q : ℝ) ≤ Real.exp P) (hδ : 0 < δ) (hδP : δ⁻¹ ≤ Real.exp P)
    [∀ j, IsZLattice ℝ (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j)))]
    [CompactSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [MeasurableSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    [BorelSpace (CoefficientTorus (K := LayerSamplerVariables G I n B) U)]
    (μ : Measure (CoefficientTorus (K := LayerSamplerVariables G I n B) U))
    [μ.IsAddLeftInvariant] [IsProbabilityMeasure μ]
    (ν : ∀ j, Measure (euclideanSubspace (U j) ⧸
      (latticeSection (standardEuclideanLattice (J j)) (euclideanSubspace (U j))).toAddSubgroup))
    [∀ j, (ν j).IsAddLeftInvariant] [∀ j, IsProbabilityMeasure (ν j)]
    {X : Type} [Fintype X] [DecidableEq X]
    (poly : ∀ j, VectorPolynomial X ℝ (J j → ℝ))
    (hp : ∀ j, DegreeLE (1 : X → ℕ) (j.val + 1) (poly j))
    (hm : ∀ j e, coefficients (poly j) e ∈ U j)
    {Ps ε ρ Rs Smax : ℝ} (hPs : 0 ≤ Ps) (hX : (Fintype.card X : ℝ) ≤ Ps)
    (hframe : (Fintype.card (Option (LayerSamplerVariables G I n B) × X) : ℝ) ≤ Ps)
    (hqPs : (q : ℝ) ≤ Real.exp Ps)
    (hε : 0 < ε) (hρ : 0 < ρ) (hεPs : 1 / ε ≤ Real.exp Ps) (hρPs : 1 / ρ ≤ Real.exp Ps)
    (stride : X → ℕ) (hstride : ∀ x, 0 < stride x)
    (hSmax : 0 ≤ Smax) (hSmaxPs : Smax ≤ Real.exp Ps) (hstrideMax : ∀ x, ((stride x * q : ℕ) : ℝ) ≤ Smax)
    (H : X → ℝ)
    (hsize : ∀ x, Real.exp ((Ps + allocatedMaskedTiltedConstant m) ^ allocatedMaskedTiltedConstant m) ≤ H x)
    (hrank : ∀ j, HasLayerSamplingRank (j.val + 1) H Rs (U j) (poly j))
    (hRs : Real.exp ((Ps + allocatedMaskedTiltedConstant m) ^ allocatedMaskedTiltedConstant m) ≤ Rs)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
    (hcells : cells.Nonempty)
    (inactive : LayerSamplerAxis I n → Prop) {L : ℕ}
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ a : AllocatedDegreeActiveAxis inactive j, Fin L ↪ B ⟨j,a.val⟩)
    (rankC : ℝ) (primes : Finset ℕ) [∀ p : primes, NeZero p.val] (depth : ℕ → ℕ)
    (hdiv : ∀ p : primes, p.val ^ depth p.val ∣ q)
    (width : Option (LayerSamplerVariables G I n B) × X → ℝ) (hwidth : ∀ z, 0 < width z)
    (hwide : ∀ z, ρ * H z.2 ≤ width z)
    (hfreqPs : (4 * allocatedFourierLogBudget m P + 2)^4 ≤ Ps)
    (hmassPs : 4 * allocatedFourierLogBudget m P * (4 * allocatedFourierLogBudget m P + 2)^4 +
      allocatedFourierLogBudget m P ≤ Ps)
    (hsmallError : 2 * δ + ε ≤ 1 / 2) :
    let Dphysical := fun z : Option (LayerSamplerVariables G I n B) × X → ℤ =>
      allocatedCoefficientDensity B U b hb o hR hσ S
        (affineSampleCoefficientTorus U poly hm (fun k x => (z (k, x) : ℝ)))
    let sample := fun z : Option (LayerSamplerVariables G I n B) × X → ℤ =>
      affineCoefficientCoverSample U poly hm q (fun k x => (z (k, x) : ℝ))
    ∃ hD0 : ∀ z, 0 ≤ Dphysical z,
    ∃ hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells width z,
    ∃ hDpos : 0 < selectedResidueDensityMass stride cells width Dphysical,
      |selectedResidueDensityMass stride cells width Dphysical - 1| ≤ 2 * δ + ε ∧
      1 / 2 ≤ selectedResidueDensityMass stride cells width Dphysical ∧
      selectedResidueDensityMass stride cells width Dphysical ≤ 3 / 2 ∧
      |(∑' z, (selectedResidueDensityPMF stride cells width hwidth hZ Dphysical hD0 hDpos z).toReal *
          (if coefficientDeckChartEvent U bW b hb o q (allocatedChartResiduePrimePowerWitness inactive rankC primes depth q hdiv
            (fun v => (z v : ZMod q))) (sample z) then 1 else 0)) -
        (((selectedResidueSmoothPMF stride cells width hwidth hZ).bind fun z =>
          (allocatedCoefficientIntegerPMF B U b hR hσ S).bind fun a =>
            (PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E q)).map
              fun r => decide (∀ p : primes, allocatedActualModulusBad inactive spatial kernel block
                rankC (p.val ^ depth p.val) (allocatedMixedFullArray (Sum.elim z a)
                  (fun ⟨j,e,i⟩ => ((r j e i).val : ℤ)) (fun _ => 0)))) true).toReal| ≤
        12 * (2 * δ + ε) := by
  dsimp only
  obtain ⟨hD0, hZ, hDpos, hmass, hlower, hupper, he⟩ :=
    exists_allocated_spatial_witness_comparison B U bW b hb o S C V hC hV
      hR hσ hσ1 Cinv hCinv hchart hsmall q hq hP hmP hK hRP hσP hcount hI hn hJ hAP hLP
      hCP hVP hqP hδ hδP μ ν poly hp hm hPs hX hframe hqPs hε hρ hεPs hρPs stride hstride
      hSmax hSmaxPs hstrideMax H hsize hrank hRs cells hcells
      (allocatedChartResiduePrimePowerWitness inactive rankC primes depth q hdiv)
      width hwidth hwide hfreqPs hmassPs hsmallError
  have href := allocatedSpatialRankReferenceLaw (E := E) B U b hR hσ S inactive spatial kernel block
    rankC primes depth q hdiv (selectedResidueSmoothPMF stride cells width hwidth hZ)
  rw [href] at he
  exact ⟨hD0, hZ, hDpos, hmass, hlower, hupper, he⟩

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial
open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I E : Fin m → Type*} [∀ j, Fintype (I j)] [∀ j, Fintype (E j)]
    {n : Fin m → ℕ} (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (hR : ∀ j, 0 < R j) (hσ : ∀ j, 0 < σ j)
    (S : LayerSamplerScale (G := G) B U basis R σ)

noncomputable local instance shortSpatialReferenceSmoothFintype :
    Fintype (AllocatedFullSmoothCoefficientIndex G X I n B) := inferInstance
noncomputable local instance shortSpatialReferenceDeckFintype :
    Fintype (CoefficientDeckScalarIndex (LayerSamplerVariables G I n B) E) := inferInstance
noncomputable local instance shortSpatialReferenceDeckDecidableEq :
    DecidableEq (CoefficientDeckScalarIndex (LayerSamplerVariables G I n B) E) := Classical.decEq _

theorem allocatedShortPrincipalRank_active (j : Fin m)
    (i : AllocatedCongruenceIntegerAxis (allocatedShortAxis (I := I) U basis S.value) j) :
    S.value ^ (j.val + 1) < basisAxisScale (basis j) i.val := by
  exact Nat.lt_of_not_ge i.property

noncomputable def allocatedShortRankSelectedWidth {L : ℕ}
    (spatial : Fin L ↪ G) (stride : X → ℕ)
    (V : Option (LayerSamplerVariables G I n B) × X → ℝ) :
    AllocatedSmoothRankCoefficientIndex X (allocatedShortAxis (I := I) U basis S.value) L → ℝ :=
  allocatedSelectedSmoothWidth B U basis S (allocatedShortAxis (I := I) U basis S.value)
    (fun l x => residueProfileWidth stride V (some (.inl (spatial l)),x))

theorem allocatedShortRank_cell_event {L N D : ℕ} [NeZero N]
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis
      (allocatedShortAxis (I := I) U basis S.value) j, Fin L ↪ B ⟨j,b.val⟩)
    (hm : 0 < m) (stride : X → ℕ) (hstride : ∀ x, 0 < stride x)
    (residue : Option (LayerSamplerVariables G I n B) × X → ℤ)
    (V : Option (LayerSamplerVariables G I n B) × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < shiftedSmoothProductMass (residueProfileCenter residue stride)
      (residueProfileWidth stride V))
    (P : Finset ℕ) (A : ℕ → ℕ) [∀ p : P, NeZero p.val]
    (hprime : ∀ p ∈ P, p.Prime) (hcover : ∀ p ∈ P, p ^ A p ∣ N)
    (hpositive : ∀ p ∈ P, 0 < A p)
    (hdeep : ∀ p ∈ P, ∀ x, 2 * (stride x).factorization p ≤ A p)
    (hD : Fintype.card X + ∑ j : Fin m, (Fintype.card (E j) + n j) ≤ D)
    {C : ℝ} (hC : 0 ≤ C)
    (hL : ⌈2 * (C + D + 10) / modularRankSmallBallExponent m⌉₊ ≤ L)
    (hthreshold : ∀ p ∈ P, modularCoefficientPrimeThreshold m ≤ p ^ A p)
    (hlarge : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) *
      (∏ p : P, p.val ^ A p.val) ≤ allocatedShortRankSelectedWidth B U basis S spatial stride V j) :
    (((residueSmoothPMF residue stride hstride V hV hZ).bind fun noise =>
      (allocatedCoefficientIntegerPMF B U basis hR hσ S).bind fun a =>
      (PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E N)).map
        fun deck => decide (∀ p : P, allocatedActualModulusBad
          (allocatedShortAxis (I := I) U basis S.value) spatial kernel block C (p.val ^ A p.val)
          (allocatedMixedFullArray (Sum.elim noise a)
            (fun ⟨j,e,i⟩ => ((deck j e i).val : ℤ)) (fun _ => 0)))) true).toReal ≤
      1 / ((∏ p : P, p.val ^ A p.val : ℕ) : ℝ) ^ 10 +
        ∑ j, 16 * (probabilityProfileLipschitz : ℝ) * (∏ p : P, p.val ^ A p.val) /
          allocatedShortRankSelectedWidth B U basis S spatial stride V j := by
  let inactive := allocatedShortAxis (I := I) U basis S.value
  let noiseCenter : Fin L → X → ℝ :=
    fun l x => residueProfileCenter residue stride (some (.inl (spatial l)),x)
  let noiseWidth : Fin L → X → ℝ :=
    fun l x => residueProfileWidth stride V (some (.inl (spatial l)),x)
  let center := allocatedSelectedSmoothCenter B U basis S inactive noiseCenter
  let width := allocatedSelectedSmoothWidth B U basis S inactive noiseWidth
  let noisePMF := residueSmoothScalarPMFs residue stride hstride V hV hZ
  let laws := allocatedFullSmoothScalarPMF B U basis hR hσ S noisePMF
  have hnw : ∀ l x, 0 < noiseWidth l x :=
    fun l x => residueProfileWidth_pos stride V hstride hV _
  have hnm : ∀ l x, 0 < shiftedSmoothSampleSum (noiseCenter l x) (noiseWidth l x) :=
    fun l x => shiftedSmoothProductMass_coordinate_pos _ _
      (residueProfileWidth_pos stride V hstride hV) hZ _
  have hactive := allocatedShortPrincipalRank_active B U basis S
  have hw : ∀ j, 0 < width j :=
    allocatedSelectedSmoothWidth_pos B U basis hR S inactive noiseWidth hnw
  have hmasses : ∀ j, 0 < shiftedSmoothSampleSum (center j) (width j) :=
    allocatedSelectedSmoothMass_pos B U basis hR S inactive noiseCenter noiseWidth hnm hactive
  have hz : 0 < shiftedSmoothProductMass center width := by
    rw [shiftedSmoothProductMass_eq_prod _ _ hw]
    exact Finset.prod_pos (fun j _ => hmasses j)
  have hcoordinate : ∀ i, laws (allocatedSmoothFullEmbedding inactive spatial block i) =
      shiftedSmoothCoefficientPMF (center i) (width i) (hw i)
        (shiftedSmoothProductMass_coordinate_pos center width hw hz i) := by
    intro i
    exact allocatedFullSmoothScalarPMF_selected B U basis hR hσ S inactive spatial block
      noiseCenter noiseWidth noisePMF hnw hnm (fun _ _ => rfl) hactive i
  have h := allocatedAffineProductMixed_primePower_event inactive spatial kernel block
    (fun _ => 0) stride hstride residue laws hm center width hw hz hcoordinate
    P A hprime hcover hpositive hdeep hD hC hL hthreshold hlarge
  let test := fun (smooth : AllocatedFullSmoothCoefficientIndex G X I n B → ℤ)
      (deck : CoefficientDeckScalarIndex (LayerSamplerVariables G I n B) E → ZMod N) =>
    decide (∀ p : P, allocatedActualModulusBad inactive spatial kernel block C (p.val ^ A p.val)
      (allocatedMixedFullArray smooth (fun t => ((deck t).val : ℤ)) (fun _ => 0)))
  have he := allocatedSpatialRank_cell_bind_eq B U basis hR hσ S stride hstride residue V hV hZ N test
  exact (congrArg (fun p : PMF Bool => (p true).toReal) he).trans_le h

theorem allocatedShortRank_reference_event {L N D : ℕ} [NeZero N]
    (spatial : Fin L ↪ G) (kernel : ∀ j : Fin m, Fin L × Fin (j.val + 1) ↪ G)
    (block : ∀ j, ∀ b : AllocatedDegreeActiveAxis
      (allocatedShortAxis (I := I) U basis S.value) j, Fin L ↪ B ⟨j,b.val⟩)
    (hm : 0 < m) (stride : X → ℕ) (hstride : ∀ x, 0 < stride x)
    (cells : Finset (ColumnResiduePattern (Option (LayerSamplerVariables G I n B)) X stride))
    (V : Option (LayerSamplerVariables G I n B) × X → ℝ) (hV : ∀ z, 0 < V z)
    (hZ : 0 < ∑' z, selectedResidueSmoothWeight stride cells V z)
    (hscale : ∀ z, 8 * (probabilityProfileLipschitz : ℝ) ≤ residueProfileWidth stride V z)
    (P : Finset ℕ) (A : ℕ → ℕ) [∀ p : P, NeZero p.val]
    (hprime : ∀ p ∈ P, p.Prime) (hcover : ∀ p ∈ P, p ^ A p ∣ N)
    (hpositive : ∀ p ∈ P, 0 < A p)
    (hdeep : ∀ p ∈ P, ∀ x, 2 * (stride x).factorization p ≤ A p)
    (hD : Fintype.card X + ∑ j : Fin m, (Fintype.card (E j) + n j) ≤ D)
    {C : ℝ} (hC : 0 ≤ C)
    (hL : ⌈2 * (C + D + 10) / modularRankSmallBallExponent m⌉₊ ≤ L)
    (hthreshold : ∀ p ∈ P, modularCoefficientPrimeThreshold m ≤ p ^ A p)
    (hlarge : ∀ j, 8 * (probabilityProfileLipschitz : ℝ) *
      (∏ p : P, p.val ^ A p.val) ≤ allocatedShortRankSelectedWidth B U basis S spatial stride V j) :
    (((selectedResidueSmoothPMF stride cells V hV hZ).bind fun noise =>
      (allocatedCoefficientIntegerPMF B U basis hR hσ S).bind fun a =>
      (PMF.uniformOnFinite (CoefficientDeckResidues (K := LayerSamplerVariables G I n B) E N)).map
        fun deck => decide (∀ p : P, allocatedActualModulusBad
          (allocatedShortAxis (I := I) U basis S.value) spatial kernel block C (p.val ^ A p.val)
          (allocatedMixedFullArray (Sum.elim noise a)
            (fun ⟨j,e,i⟩ => ((deck j e i).val : ℤ)) (fun _ => 0)))) true).toReal ≤
      1 / ((∏ p : P, p.val ^ A p.val : ℕ) : ℝ) ^ 10 +
        ∑ j, 16 * (probabilityProfileLipschitz : ℝ) * (∏ p : P, p.val ^ A p.val) /
          allocatedShortRankSelectedWidth B U basis S spatial stride V j := by
  have hc (r : cells) : 0 < shiftedSmoothProductMass
      (residueProfileCenter (boundedColumnResidueRepresentative stride r.val) stride)
      (residueProfileWidth stride V) := by
    rw [shiftedSmoothProductMass_eq_prod _ _ (residueProfileWidth_pos stride V hstride hV)]
    exact Finset.prod_pos (fun z _ => shiftedSmoothSampleSum_pos _ (hscale z))
  apply selectedResidueSmoothPMF_bind_le_of_cells stride hstride cells V hV hZ hc
  intro r
  exact allocatedShortRank_cell_event B U basis hR hσ S spatial kernel block hm stride hstride
    (boundedColumnResidueRepresentative stride r.val) V hV (hc r) P A hprime hcover hpositive
    hdeep hD hC hL hthreshold hlarge

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

omit [Fintype X] in

theorem allocatedSpatialRankSelectedWidth_common_gap {L : ℕ}
    (spatial : Fin L ↪ G) (stride : X → ℕ)
    (V : Option (LayerSamplerVariables G I n B) × X → ℝ) {W : ℝ}
    (hprincipal : ∀ j i, S.value ^ (j.val + 1) < basisAxisScale (basis j) i →
      8 * (probabilityProfileLipschitz : ℝ) * W ≤
        (layerSamplerGapWidth (G := G) B R ⟨j, i⟩ / 2) *
          ((basisAxisScale (basis j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1)))
    (hspatial : ∀ l x, 8 * (probabilityProfileLipschitz : ℝ) * W ≤
      residueProfileWidth stride V (some (.inl (spatial l)), x)) :
    ∀ a, 8 * (probabilityProfileLipschitz : ℝ) * W ≤
      allocatedSpatialRankSelectedWidth B U basis S spatial stride V a := by
  rintro ⟨j, (x | i), l⟩
  · exact hspatial l x.val
  · exact hprincipal j i.val (allocatedGridPrincipalRank_active B U basis S j i)

theorem allocatedSpatialRankSelectedWidth_budget {L : ℕ}
    (spatial : Fin L ↪ G) (stride : X → ℕ)
    (V : Option (LayerSamplerVariables G I n B) × X → ℝ) {cap W κ : ℝ}
    (hcap : 0 < cap) (hκ : 0 < κ) (hcapW : cap ≤ W)
    (hprincipal : ∀ j i, S.value ^ (j.val + 1) < basisAxisScale (basis j) i →
      8 * (probabilityProfileLipschitz : ℝ) * W ≤
        (layerSamplerGapWidth (G := G) B R ⟨j, i⟩ / 2) *
          ((basisAxisScale (basis j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1)))
    (hspatial : ∀ l x, 8 * (probabilityProfileLipschitz : ℝ) * W ≤
      residueProfileWidth stride V (some (.inl (spatial l)), x))
    (hbudget : 2 * (Fintype.card (AllocatedSmoothRankCoefficientIndex X
        (allocatedGridAxis (I := I) U basis S.value) L) : ℝ) * cap / κ ≤ W) :
    (∀ a, 8 * (probabilityProfileLipschitz : ℝ) * cap ≤
      allocatedSpatialRankSelectedWidth B U basis S spatial stride V a) ∧
    (∑ a, 16 * (probabilityProfileLipschitz : ℝ) * cap /
      allocatedSpatialRankSelectedWidth B U basis S spatial stride V a) ≤ κ := by
  apply finite_residue_error_common_gap_budget
    (allocatedSpatialRankSelectedWidth B U basis S spatial stride V)
    (lt_of_lt_of_le zero_lt_one probabilityProfileLipschitz_one_le) hcap hκ hcapW
  · exact allocatedSpatialRankSelectedWidth_common_gap B U basis S spatial stride V hprincipal hspatial
  · exact hbudget

end Erdos3.VectorPolynomial

end

section

namespace Erdos3.VectorPolynomial

open scoped BigOperators Classical

variable {m : ℕ} {G X : Type*} [Fintype G] [Fintype X]
    {I : Fin m → Type*} [∀ j, Fintype (I j)] {n : Fin m → ℕ}
    (B : LayerSamplerAxis I n → Type*) [∀ a, Fintype (B a)]
    {J : Fin m → Type*} [∀ j, Fintype (J j)]
    (U : ∀ j, Submodule ℝ (J j → ℝ))
    (basis : ∀ j, Module.Basis (Fin (n j)) ℝ (euclideanSubspace (U j))ᗮ)
    {R σ : Fin m → ℝ} (S : LayerSamplerScale (G := G) B U basis R σ)

omit [Fintype X] in

theorem allocatedShortRankSelectedWidth_common_gap {L : ℕ}
    (spatial : Fin L ↪ G) (stride : X → ℕ)
    (V : Option (LayerSamplerVariables G I n B) × X → ℝ) {W : ℝ}
    (hprincipal : ∀ j i, S.value ^ (j.val + 1) < basisAxisScale (basis j) i →
      8 * (probabilityProfileLipschitz : ℝ) * W ≤
        (layerSamplerGapWidth (G := G) B R ⟨j, i⟩ / 2) *
          ((basisAxisScale (basis j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1)))
    (hspatial : ∀ l x, 8 * (probabilityProfileLipschitz : ℝ) * W ≤
      residueProfileWidth stride V (some (.inl (spatial l)), x)) :
    ∀ a, 8 * (probabilityProfileLipschitz : ℝ) * W ≤
      allocatedShortRankSelectedWidth B U basis S spatial stride V a := by
  rintro ⟨j, (x | i), l⟩
  · exact hspatial l x.val
  · exact hprincipal j i.val (allocatedShortPrincipalRank_active B U basis S j i)

theorem allocatedShortRankSelectedWidth_budget {L : ℕ}
    (spatial : Fin L ↪ G) (stride : X → ℕ)
    (V : Option (LayerSamplerVariables G I n B) × X → ℝ) {cap W κ : ℝ}
    (hcap : 0 < cap) (hκ : 0 < κ) (hcapW : cap ≤ W)
    (hprincipal : ∀ j i, S.value ^ (j.val + 1) < basisAxisScale (basis j) i →
      8 * (probabilityProfileLipschitz : ℝ) * W ≤
        (layerSamplerGapWidth (G := G) B R ⟨j, i⟩ / 2) *
          ((basisAxisScale (basis j) i : ℝ) / (S.value : ℝ) ^ (j.val + 1)))
    (hspatial : ∀ l x, 8 * (probabilityProfileLipschitz : ℝ) * W ≤
      residueProfileWidth stride V (some (.inl (spatial l)), x))
    (hbudget : 2 * (Fintype.card (AllocatedSmoothRankCoefficientIndex X
        (allocatedShortAxis (I := I) U basis S.value) L) : ℝ) * cap / κ ≤ W) :
    (∀ a, 8 * (probabilityProfileLipschitz : ℝ) * cap ≤
      allocatedShortRankSelectedWidth B U basis S spatial stride V a) ∧
    (∑ a, 16 * (probabilityProfileLipschitz : ℝ) * cap /
      allocatedShortRankSelectedWidth B U basis S spatial stride V a) ≤ κ := by
  apply finite_residue_error_common_gap_budget
    (allocatedShortRankSelectedWidth B U basis S spatial stride V)
    (lt_of_lt_of_le zero_lt_one probabilityProfileLipschitz_one_le) hcap hκ hcapW
  · exact allocatedShortRankSelectedWidth_common_gap B U basis S spatial stride V hprincipal hspatial
  · exact hbudget

end Erdos3.VectorPolynomial

end

end OAI
end

-- OAI.Combinatorics.Progressions.Estimates.PreparationLogCost
noncomputable section
namespace OAI

section

namespace Erdos3

theorem preparationModulusCap_le_exp {s M R : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hM : (M : ℝ) ≤ p) (hR : (R : ℝ) ≤ Real.exp p) :
    (preparationModulusCap s M R p : ℝ) ≤
      Real.exp ((p + 2) ^ (budgetDepthExponent 38 s + 2)) := by
  let e := budgetDepthExponent 38 s
  let X := (p + 2) ^ e
  have hX : 1 ≤ X := one_le_pow₀ (by linarith)
  have hheight := preparationHeight_le_exp p s
  have hpow := pow_le_pow_left₀ (Nat.cast_nonneg (preparationHeight p s)) hheight M
  rw [← Real.exp_nat_mul] at hpow
  have hb : (M : ℝ) * X + p ≤ (p + 2) ^ (e + 2) := by
    calc
      (M : ℝ) * X + p ≤ p * X + p * X := by gcongr; nlinarith
      _ = (2 * p) * X := by ring
      _ ≤ (p + 2) ^ 2 * X := by gcongr; nlinarith
      _ = (p + 2) ^ (e + 2) := by dsimp [X]; rw [pow_add]; ring
  unfold preparationModulusCap
  push_cast
  calc
    _ ≤ Real.exp p * Real.exp (M * X) := mul_le_mul hR hpow (by positivity) (Real.exp_nonneg _)
    _ = Real.exp (M * X + p) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr hb

theorem preparationShrink_le_exp {s n M R : ℕ} {p δ : ℝ}
    (hp : 0 ≤ p) (hs : (s : ℝ) ≤ p) (hn : (n : ℝ) ≤ p) (hM : (M : ℝ) ≤ p)
    (hR : (R : ℝ) ≤ Real.exp p) (hδ : 0 < δ) (hδinv : δ⁻¹ ≤ Real.exp p) :
    preparationShrink s n M R p δ ≤ Real.exp ((p + 2) ^ (budgetDepthExponent 38 s + 6)) := by
  let e := budgetDepthExponent 38 s
  let U := (p + 2) ^ (e + 2)
  have hbase : 1 ≤ p + 2 := by linarith
  have hU : 1 ≤ U := one_le_pow₀ hbase
  have hpU : p ≤ U := le_power_budget hp (by omega)
  have hnp : (n : ℝ) + 1 ≤ Real.exp p := (by linarith : (n : ℝ) + 1 ≤ p + 1).trans (Real.add_one_le_exp p)
  have hsp : (s : ℝ) + 1 ≤ Real.exp p := (by linarith : (s : ℝ) + 1 ≤ p + 1).trans (Real.add_one_le_exp p)
  have hep : Real.exp p ≤ Real.exp U := Real.exp_le_exp.mpr hpU
  have hnU : (n : ℝ) ≤ Real.exp U := (by linarith : (n : ℝ) ≤ (n : ℝ) + 1).trans (hnp.trans hep)
  have hsU : (s : ℝ) ≤ Real.exp U := (by linarith : (s : ℝ) ≤ (s : ℝ) + 1).trans (hsp.trans hep)
  have hp2 : p ^ 2 ≤ U :=
    (pow_le_pow_left₀ hp (by linarith : p ≤ p + 2) 2).trans (pow_le_pow_right₀ hbase (by omega))
  have hnPower : ((n : ℝ) + 1) ^ s ≤ Real.exp U := by
    apply (pow_le_pow_left₀ (by positivity) hnp s).trans
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right hs hp).trans (by nlinarith [hp2]))
  have hheight : (preparationHeight p s : ℝ) ≤ Real.exp U :=
    (preparationHeight_le_exp p s).trans (Real.exp_le_exp.mpr (pow_le_pow_right₀ hbase (by omega)))
  have hK : (preparationOscillationCap s n R p : ℝ) ≤ Real.exp (6 * U) := by
    have hb : (preparationOscillationCap s n R p : ℝ) ≤
        Real.exp U * Real.exp U * Real.exp U * Real.exp U * Real.exp U * Real.exp U := by
      unfold preparationOscillationCap
      push_cast
      gcongr
      · exact hsp.trans hep
      · exact hR.trans hep
    apply hb.trans_eq
    repeat rw [← Real.exp_add]
    congr 1
    ring
  have htwo : (2 : ℝ) ≤ Real.exp U := by linarith [Real.add_one_le_exp U]
  have hK1 : (preparationOscillationCap s n R p : ℝ) + 1 ≤ Real.exp (7 * U) := by
    have he1 : 1 ≤ Real.exp (6 * U) := Real.one_le_exp (by positivity)
    calc
      _ ≤ 2 * Real.exp (6 * U) := by linarith
      _ ≤ Real.exp U * Real.exp (6 * U) := mul_le_mul_of_nonneg_right htwo (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hδlower : Real.exp (-U) ≤ δ := by
    rw [Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos U) hδ).mpr (hδinv.trans hep)
  let ρ := min 1 (δ / (preparationOscillationCap s n R p + 1))
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρlower : Real.exp (-8 * U) ≤ ρ := by
    apply le_min
    · exact Real.exp_le_one_iff.mpr (by linarith)
    · apply (le_div_iff₀ (by positivity : 0 < (preparationOscillationCap s n R p : ℝ) + 1)).mpr
      calc
        _ ≤ Real.exp (-8 * U) * Real.exp (7 * U) := mul_le_mul_of_nonneg_left hK1 (Real.exp_nonneg _)
        _ = Real.exp (-U) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ δ := hδlower
  have hfour : (4 : ℝ) ≤ Real.exp (2 * U) := by
    calc
      (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ Real.exp U * Real.exp U := mul_le_mul htwo htwo (by norm_num) (Real.exp_nonneg _)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have hC : preparationShrink s n M R p δ ≤ Real.exp (11 * U) := by
    apply (div_le_iff₀ hρ).mpr
    calc
      _ ≤ Real.exp (2 * U) * Real.exp U :=
        mul_le_mul hfour (preparationModulusCap_le_exp hp hM hR) (Nat.cast_nonneg _) (Real.exp_nonneg _)
      _ = Real.exp (11 * U) * Real.exp (-8 * U) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (11 * U) * ρ := mul_le_mul_of_nonneg_left hρlower (Real.exp_nonneg _)
  apply hC.trans (Real.exp_le_exp.mpr ?_)
  have hb4 : (11 : ℝ) ≤ (p + 2) ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) (by linarith : 2 ≤ p + 2) 4
    norm_num at h
    linarith
  calc
    11 * U ≤ (p + 2) ^ 4 * U := mul_le_mul_of_nonneg_right hb4 (by positivity)
    _ = (p + 2) ^ (e + 6) := by dsimp [U]; rw [← pow_add]; congr 1; omega

theorem preparation_total_cost_le_exp {s n M R T : ℕ} {p δ : ℝ}
    (hp : 0 ≤ p) (hs : (s : ℝ) ≤ p) (hn : (n : ℝ) ≤ p) (hM : (M : ℝ) ≤ p)
    (hT : (T : ℝ) + 1 ≤ p) (hR : (R : ℝ) ≤ Real.exp p)
    (hδ : 0 < δ) (hδinv : δ⁻¹ ≤ Real.exp p) :
    ((preparationModulusCap s M R p ^ T : ℕ) : ℝ) ≤
        Real.exp ((p + 2) ^ (budgetDepthExponent 38 s + 7)) ∧
      preparationShrink s n M R p δ ^ (T + 1) ≤
        Real.exp ((p + 2) ^ (budgetDepthExponent 38 s + 7)) := by
  have hbase : 1 ≤ p + 2 := by linarith
  have hQ := preparationModulusCap_le_exp (s := s) hp hM hR
  have hC := preparationShrink_le_exp hp hs hn hM hR hδ hδinv
  constructor
  · push_cast
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hQ T).trans
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc
      (T : ℝ) * (p + 2) ^ (budgetDepthExponent 38 s + 2) ≤
          (p + 2) * (p + 2) ^ (budgetDepthExponent 38 s + 2) := by gcongr; linarith
      _ = (p + 2) ^ (budgetDepthExponent 38 s + 3) := by rw [pow_succ]; ring
      _ ≤ _ := pow_le_pow_right₀ hbase (by omega)
  · have hC0 : 0 ≤ preparationShrink s n M R p δ := by
      unfold preparationShrink
      positivity
    apply (pow_le_pow_left₀ hC0 hC (T + 1)).trans
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    calc
      ((T + 1 : ℕ) : ℝ) * (p + 2) ^ (budgetDepthExponent 38 s + 6) ≤
          (p + 2) * (p + 2) ^ (budgetDepthExponent 38 s + 6) := by
            gcongr
            push_cast
            linarith
      _ = _ := by rw [pow_succ]; ring

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Geometry.SpatialTwoBlockEquiv
noncomputable section
namespace OAI

section

namespace Erdos3
open scoped Classical

def twoKernelCopies (X : Type*) : X ⊕ X ≃ Fin 2 × X where
  toFun := Sum.elim (fun x => (0, x)) (fun x => (1, x))
  invFun z := if z.1 = 0 then Sum.inl z.2 else Sum.inr z.2
  left_inv := by intro z; cases z <;> simp
  right_inv := by rintro ⟨i, x⟩; fin_cases i <;> simp

def twoKernelEmbedding {X G : Type*} (blocks : Fin 2 × X ↪ G) : X ⊕ X ↪ G :=
  (twoKernelCopies X).toEmbedding.trans blocks

abbrev SpatialKernelRemainder {X G : Type*} (blocks : Fin 2 × X ↪ G) :=
  {g : G // g ∉ Set.range (twoKernelEmbedding blocks)}

noncomputable def spatialTwoBlockEquiv {X G : Type*} (blocks : Fin 2 × X ↪ G) :
    G ≃ X ⊕ (X ⊕ SpatialKernelRemainder blocks) :=
  ((Equiv.sumCongr (Equiv.ofInjective (twoKernelEmbedding blocks)
      (twoKernelEmbedding blocks).injective) (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range (twoKernelEmbedding blocks)))).symm.trans
      (Equiv.sumAssoc X X (SpatialKernelRemainder blocks))

@[simp] theorem spatialTwoBlockEquiv_symm_first {X G : Type*}
    (blocks : Fin 2 × X ↪ G) (x : X) :
    (spatialTwoBlockEquiv blocks).symm (Sum.inl x) = blocks (0, x) := rfl

@[simp] theorem spatialTwoBlockEquiv_symm_second {X G : Type*}
    (blocks : Fin 2 × X ↪ G) (x : X) :
    (spatialTwoBlockEquiv blocks).symm (Sum.inr (Sum.inl x)) = blocks (1, x) := rfl

theorem fixedSpatialKernelBlock_first {X G : Type*} [Fintype X] [Fintype G]
    (blocks : Fin 2 × X ↪ G) (W L : ℝ) (z : Option G × X → ℝ) (x i : X) :
    fixedSpatialKernelBlock (spatialTwoBlockEquiv blocks) W L z false x i =
      (L / (1 + W)) * z (some (blocks (0, i)), x) := rfl

theorem fixedSpatialKernelBlock_second {X G : Type*} [Fintype X] [Fintype G]
    (blocks : Fin 2 × X ↪ G) (W L : ℝ) (z : Option G × X → ℝ) (x i : X) :
    fixedSpatialKernelBlock (spatialTwoBlockEquiv blocks) W L z true x i =
      (L / (1 + W)) * z (some (blocks (1, i)), x) := rfl

end Erdos3

end

end OAI
end

-- OAI.Combinatorics.Progressions.Linear.PreparedDeterminingRank
noncomputable section
namespace OAI

section

namespace Erdos3

open Module Submodule VectorPolynomial
open scoped BigOperators

namespace RankPreparationFamily

variable {X J : Type} {m : ℕ} (L : RankPreparationFamily X J m)

theorem determining_card :
    Fintype.card (Σ j, PreparedSamplerContinuous L j) = ∑ j, (L j).rank := by
  simp only [Fintype.card_sigma, PreparedSamplerContinuous, Fintype.card_fin]

theorem determining_card_le_potential :
    Fintype.card (Σ j, PreparedSamplerContinuous L j) ≤ L.potential := by
  rw [L.determining_card]
  exact sum_ranks_le_potential (fun j => (L j).rank)

variable (U : ∀ j, Submodule ℝ ((L j).Coord → ℝ))
variable (b : ∀ j, Basis (Fin (preparedSamplerTransverse L j)) ℝ
  (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous L j) ℝ
  (euclideanSubspace (U j)))
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (bW : ∀ j, Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (L j).Coord) (euclideanSubspace (U j))))
variable (hb : ∀ j, span ℤ (Set.range (b j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))

include U b o bW hb

theorem lattice_determining_card : Fintype.card (Σ j, Eout j) = ∑ j, (L j).rank := by
  rw [Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [PreparedSamplerContinuous, Fintype.card_fin] using
    allocatedLatticeDimension_eq U b o hb bW j

theorem lattice_determining_card_le {D : ℕ}
    (hprepared : (∑ j, (L j).rank) ≤ m * D) :
    Fintype.card (Σ j, Eout j) ≤ m * D := by
  rw [L.lattice_determining_card U b o bW hb]
  exact hprepared

theorem recovered_lattice_rank_bound {s d₀ d D E : ℕ}
    (hprepared : (∑ j, (L j).rank) ≤ m * D)
    (hD : D ≤ d) (hE : E ≤ d₀ + s * (d - D)) (hm : m ≤ s) :
    Fintype.card (Σ j, Eout j) + E ≤ d₀ + s * d :=
  recursive_patch_step_rank_bound hD hE
    (L.lattice_determining_card_le U b o bW hb hprepared) hm

end RankPreparationFamily

namespace PolynomialPatch

variable {X J σ : Type} {m s d₀ d D E : ℕ} (L : RankPreparationFamily X J m)
variable (U : ∀ j, Submodule ℝ ((L j).Coord → ℝ))
variable (b : ∀ j, Basis (Fin (preparedSamplerTransverse L j)) ℝ
  (euclideanSubspace (U j))ᗮ)
variable (o : ∀ j, OrthonormalBasis (PreparedSamplerContinuous L j) ℝ
  (euclideanSubspace (U j)))
variable {Eout : Fin m → Type} [∀ j, Fintype (Eout j)]
variable (bW : ∀ j, Basis (Eout j) ℤ
  (latticeSection (standardEuclideanLattice (L j).Coord) (euclideanSubspace (U j))))
variable (hb : ∀ j, span ℤ (Set.range (b j)) =
  projectedIntegerLattice (euclideanSubspace (U j)))
variable (hprepared : (∑ j, (L j).rank) ≤ m * D)
variable (hs : 1 ≤ s) (hD : D ≤ d) (hE : E ≤ d₀ + s * (d - D)) (hm : m ≤ s)

noncomputable def padPreparedRecoveredRank
    (Q : PolynomialPatch σ s (Fintype.card (Σ j, Eout j) + E)) :
    PolynomialPatch σ s (d₀ + s * d) :=
  Q.padRank hs (L.recovered_lattice_rank_bound U b o bW hb hprepared hD hE hm)

@[simp] theorem padPreparedRecoveredRank_value
    (Q : PolynomialPatch σ s (Fintype.card (Σ j, Eout j) + E)) (x : σ → ℝ) :
    (Q.padPreparedRecoveredRank L U b o bW hb hprepared hs hD hE hm).value x =
      Q.value x := padRank_value _ _ _ _

@[simp] theorem padPreparedRecoveredRank_lip
    (Q : PolynomialPatch σ s (Fintype.card (Σ j, Eout j) + E)) :
    (Q.padPreparedRecoveredRank L U b o bW hb hprepared hs hD hE hm).kernel.lip =
      Q.kernel.lip + 4 := padRank_lip _ _ _

end PolynomialPatch
end Erdos3

end

end OAI
end

