import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBridge

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 Lean4 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/-! 在二进赋值图上定义四项零和式的局部条件。数域部分分别记录有限素位的对数权重与判别式项。 -/

/- P.M60413 · DirectionalValuations.DirRatFunc -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial Equiv
def w262820 (k : Type) [Field k] : Prop := ∀ (u : Fin 4 → k[X]) (m : k[X]) (d r : ℕ), ∑ i, u i = 0 →
  (∀ i, u i ≠ 0) → (∀ i j, i ≠ j → u i + u j ≠ 0) → (∀ π, Irreducible π → ∃ i, ¬ π ∣ u i) → 0 < d →
  (∃ i, (u i).natDegree = d) → (∀ i, (u i).natDegree = d ∨
    ((u i).natDegree < d ∧ (u i).natDegree + 7 ≤ d + r)) → m ≠ 0 →
  (∀ i π, Irreducible π → π ∣ u i → π ^ 7 ∣ u i * m) → 14 ≤ m.natDegree + r
def w216952 : Prop := ∀ (k : Type) [Field k] [CharZero k], w262820 k
section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (u : Fin 4 → F)
variable (K) in
def w985607 (P : Fin 4 → ℤ → Prop) : Prop := ∀ v, PlaceImpl K v → (∃ t, primrecSucc (v t) = 1) → ∀ i, P i (valuationIdentity v u i)
def w731249 (k : Fin 4 → ℕ) : Prop := (∀ i, Odd (k i)) ∧ ∑ i, (1 : ℚ) / k i < 2 ∧ ∀ σ : Perm (Fin 4),
  (1 : ℚ) / k (σ 0) + 1 / k (σ 1) + 1 / Nat.lcm (k (σ 2)) (k (σ 3)) < 1 ∨
  (1 : ℚ) / k (σ 2) + 1 / k (σ 3) + 1 / Nat.lcm (k (σ 0)) (k (σ 1)) < 1
def PlacePrimrecSuccCondition_3 (v : Valuation F Γ) : Prop := PlaceImpl K v ∧ (∃ t, primrecSucc (v t) ≠ 0) ∧ ∃ (n r : Fin 4 → ℚ) (κ : K), κ ≠ 0 ∧
  (∃ i j, r i ≠ r j) ∧ (∀ i j, i ≠ j → n i + n j ≠ 0) ∧ ∀ i, n i ≠ 0 ∧ padicValRat 2 (n i) = 0 ∧
    v (u i - n i) < 1 ∧ v (subringIdentity D (u i) - algebraMap K F (κ * r i)) < 1
variable {D} (S : DualNumberInProof 2 K F D) (q0 : F → F) (q : S.Dir → F → F)
def MatrixAlgCondition : Prop := ∃ i j, S.finsuppStrictBound (u i) = maxCoordinateValuation S.finsuppStrictBound u ∧ ∀ c : K, ¬ S.finsuppStrictBound (u j / u i - algebraMap K F c) < 1
def v739766 (d : S.Dir) : ℤ := primrecSucc (dEqAdd D (S.w d) (S.δ d) u)
def Sub : Prop := ∃ f : S.Dir → ℤ, f.support.Finite ∧ (∀ d, v739766 u S d ≤ f d) ∧ ∑ᶠ d, f d ≤ 0
def Flat : Prop := ∀ d, v739766 u S d = 0
def w830753 (I : Set (Fin 4)) : Prop := Flat u S ∧ ∀ k d, (k ∈ I → normedFieldEqNorm D (S.w d) (S.δ d) (q d) u k = dEqAdd D S.finsuppStrictBound S.δ0 u) ∧
  (k ∉ I → ∃ Y, primrecSucc Y = 0 ∧ normedFieldEqNorm D (S.w d) (S.δ d) (q d) u k ≤ Y ∧ Y < dEqAdd D S.finsuppStrictBound S.δ0 u)
end
def w775528 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F], Derivation K F F → (Fin 4 → F) → Prop) : Prop :=
  ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F] (D : Derivation K F F)
    (u : Fin 4 → F), SubMatrixRelEqCases D u → P D u
def w941030 : Prop := w775528 fun {K _} _ _ _ D u => BaseCondition_3 D → w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ k, w731249 k → ¬ w985607 K u fun i e => (k i : ℤ) ∣ e
def w068118 : Prop := w775528 fun {K _} _ _ _ D u => BaseCondition_3 D → w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ v, ¬ PlacePrimrecSuccCondition_3 D u v
def Val (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F], Derivation K F F → (Fin 4 → F) →
    Valuation F Γ → (F → F) → (F → F) → Prop) : Prop :=
  w775528 fun D u => ∀ w δ q, w 2 < 1 → IsHomogeneousSubalgebraCondition 2 w δ → BoundMaxOfFnData w δ q → P D u w δ q
def ForAllDataInProof (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}, (Fin 4 → F) →
    (S : DualNumberInProof 2 K F D) → (F → F) → (S.Dir → F → F) → Prop) : Prop :=
  w775528 fun {K F} _ _ _ D u => ∀ (S : DualNumberInProof 2 K F D) q0 q, (∃ t, FieldCharZeroCharZeroQuotData S t) → BoundMaxOfFnData S.finsuppStrictBound S.δ0 q0 →
    (∀ d, BoundMaxOfFnData (S.w d) (S.δ d) (q d)) → P u S q0 q
def SubmonoidEndCondition (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) {B : Set F},
    ValuationEvalCondition D B (fun δ q => univImageUniv D δ q u) → Prop) : Prop :=
  w775528 fun {K _} _ _ _ D u => w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ B, algebraMapIdentity u ⊆ B →
    ∀ C : ValuationEvalCondition D B (fun δ q => univImageUniv D δ q u), P u C
def w589376 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (D : Derivation K (RatFunc K) (RatFunc K))
  (S : DualNumberInProof 2 K (RatFunc K) D), D RatFunc.X = 1 → S.AlgOfSizeQuotOfSizeCondition → (∃ t, FieldCharZeroCharZeroQuotData S t) ∧ ∀ d, ∃ t, MaxCondition_4 (S.w d) t
def w546351 : Prop := w775528 fun {_ F} _ _ _ _ _ => ∀ (w : Valuation F Γ) δ t, w 2 < 1 → IsHomogeneousSubalgebraCondition 2 w δ → MaxCondition_4 w t →
  ∃ q, BoundMaxOfFnData w δ q
def v602443 : Prop := Val fun D _ w δ q => ∀ g h g', g ≠ 0 → h ≠ 0 → g' ≠ 0 →
  w (natDegreeIdentity D δ q (g * g') h - natDegreeIdentity D δ q g h - natDegreeIdentity D δ q g' h) ≤ w 2 * max (size D w δ g h) (size D w δ g' h) ^ 2 ∧
  w (natDegreeIdentity D δ q (-1) h - subringIdentity D h ^ 2) ≤ w 2 * w (subringIdentity D h) ^ 2 ∧
  w (natDegreeIdentity D δ q h h - subringIdentity D h ^ 2) ≤ w 2 * w (subringIdentity D h) ^ 2 ∧ (w h ≤ 1 → w (1 + h) = 1 →
    w ((1 + h) ^ 2 * natDegreeIdentity D δ q g (1 + h) - h ^ 2 * natDegreeIdentity D δ q g h - h * subringIdentity D g * (subringIdentity D h - subringIdentity D g)) ≤
      w 2 * max (w (jjImpl D δ g (1 + h))) (w (subringIdentity D g)) * w (subringIdentity D g))
def v870906 : Prop := Val fun D u w δ q => w (u 3) = maxCoordinateValuation w u →
  w (u 1 * jjImpl D δ (u 1 / u 3) (u 2 / u 3) + u 0 * jjImpl D δ (u 0 / u 3) (u 2 / u 3)) ≤ w (u 3 * subringIdentity D (u 2 / u 3)) ∧
  w (u 1 ^ 2 * prodMemF D δ q u + u 0 ^ 2 * prodMemF D δ q (u ∘ swap 0 1) - u 0 * u 1 * subringIdentity D (u 2 / u 3) * gam D u) ≤
    w 2 * max (max (w (u 1) * size D w δ (u 1 / u 3) (u 2 / u 3)) (w (u 0) * size D w δ (u 0 / u 3) (u 2 / u 3)))
      (w (u 3 * subringIdentity D (u 2 / u 3))) ^ 2
def w648018 : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} _ S q0 q => ∀ d g h, g ≠ 0 → h ≠ 0 →
  S.finsuppStrictBound (natDegreeIdentity D (S.δ d) (q d) g h - natDegreeIdentity D S.δ0 q0 g h) ≤ S.finsuppStrictBound 2 * size D S.finsuppStrictBound S.δ0 g h ^ 2
def v652425 : Prop := Val fun D u w δ _ => dEqAdd D w δ u ≠ 0 ∧ (∀ σ : Perm (Fin 4), dEqAdd D w δ (u ∘ σ) = dEqAdd D w δ u) ∧
  (pairedWronskianRatio D w u < maxWronskianRatio D w u → dEqAdd D w δ u = maxNonnegative_2 D w δ u)
def ForAllDataValCondition : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} u S _ _ => ∀ d, logLeNatAbs (dEqAdd D (S.w d) (S.δ d) u) = logLeNatAbs (dEqAdd D S.finsuppStrictBound S.δ0 u)
def w558669 : Prop := Val fun D u w δ q => (∀ k, ∃ (σ : Perm (Fin 4)) (E : _), σ 0 = k ∧ GamEquivCondition D w δ q (u ∘ σ) E) ∧
  ∀ E, GamEquivCondition D w δ q u E → isUnitIffEval w u E ≤ dEqAdd D w δ u ∧ ∀ (σ : Perm (Fin 4)) E', σ 0 = 0 → GamEquivCondition D w δ q (u ∘ σ) E' →
    isUnitIffEval w u (E - E') ≤ w 2 ^ 49 * dEqAdd D w δ u
def v942538 : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} u S q0 q => ∀ d (σ : Perm (Fin 4)) E E', σ 0 = 0 →
  GamEquivCondition D S.finsuppStrictBound S.δ0 q0 u E → GamEquivCondition D (S.w d) (S.δ d) (q d) (u ∘ σ) E' →
  isUnitIffEval S.finsuppStrictBound u (E - E') ≤ S.finsuppStrictBound 2 ^ 49 * dEqAdd D S.finsuppStrictBound S.δ0 u
def w277112 : Prop := Val fun D u w δ q => SubmoduleCondition D w δ q u → pairedWronskianRatio D w u < maxWronskianRatio D w u →
  pairedWronskianRatio D w u < smallerPairValuationRatio w u ^ 2 * maxWronskianRatio D w u ∧ (¬ CondSuccCondition D w u → smallerPairValuationRatio w u < 1 ∧ dEqAdd D w δ u = (smallerPairValuationRatio w u * maxWronskianRatio D w u) ^ 14) ∧
  (CondSuccCondition D w u → dEqAdd D w δ u = (smallerPairValuationRatio w u * maxWronskianRatio D w u) ^ 6 * maxNonnegative D w δ u ^ 8 ∧ maxNonnegative D w δ u < smallerPairValuationRatio w u * maxWronskianRatio D w u ∧
    (maxWronskianRatio D w u * pairedWronskianRatio D w u) ^ 7 < dEqAdd D w δ u ∧
    ((w (u 0 + u 1) / maxCoordinateValuation w u) ^ 7 * maxWronskianRatio D w u ^ 2 / smallerPairValuationRatio w u ^ 5) ^ 7 < dEqAdd D w δ u)
def w335885 : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} u S q0 _ => ¬ SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u → Sub u S
def w889121 : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} u S q0 _ => SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u → ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u → ¬ ArithmeticLevelSevenCondition S.finsuppStrictBound u →
  Sub u S ∧ (Flat u S → (∀ d, ¬ NonnegativeMaxNonnegativeCondition D (S.w d) u) ∧ (MatrixAlgCondition u S → ∀ d i j k l, i ≠ j → k ≠ l →
    S.w d (u i + u j) = S.w d (u k + u l)))
def w404534 : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} u S q0 _ => SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u → ¬ NonnegativeMaxNonnegativeCondition D S.finsuppStrictBound u → ArithmeticLevelSevenCondition S.finsuppStrictBound u →
  Sub u S ∧ (Flat u S → ∀ d, ¬ NonnegativeMaxNonnegativeCondition D (S.w d) u)
def w778987 : Prop := ForAllDataInProof fun {K F} _ _ _ {D} u S q0 _ => SubmoduleCondition D S.finsuppStrictBound S.δ0 q0 u → pairedWronskianRatio D S.finsuppStrictBound u < maxWronskianRatio D S.finsuppStrictBound u →
  Sub u S ∧ (Flat u S → S.finsuppStrictBound (u 0) = S.finsuppStrictBound (u 1) → S.finsuppStrictBound (u 0) < maxCoordinateValuation S.finsuppStrictBound u →
    (∀ c : K, ¬ S.finsuppStrictBound (u 0 / u 1 - algebraMap K F c) < 1) →
    ∀ d, primrecSucc (S.w d (subringIdentity D (u 1 / u 3) ^ 7 * ((u 0 + u 1) / u 3) ^ 2)) = 0)
def ForAllDataValuationIdentityCondition : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} u S _ q => ∀ d B, algebraMapIdentity u ⊆ B → (S.LeadInlCarrier B d → 0 ≤ v739766 u S d) ∧
  (SubalgebraBaseCondition S (q d) B d → ∀ k, 0 ≤ primrecSucc (normedFieldEqNorm D (S.w d) (S.δ d) (q d) u k))
def SubmonoidEndPlaceCondition : Prop := w775528 fun {K _} _ _ _ D u => ∀ w δ v (n e a : ℤ), PlaceImpl K v → 0 ≤ e → 0 ≤ a →
  (∀ g, D g ≠ 0 → (0 ≤ primrecSucc (v g) → n ≤ primrecSucc (v (D g))) ∧ n - e ≤ primrecSucc (v (D g)) - primrecSucc (v g)) → (∀ g, v (δ g) ≤ v g) →
  (∀ i, valuationIdentity v u i = 0 ∨ a ≤ valuationIdentity v u i) → (∀ g ∈ algebraMapIff D δ u, primrecSucc (w g) = primrecSucc (v g) ∧ (w g ≤ 1 → v g ≤ 1)) →
  98 * n - 14 * max (7 * e - a) 0 ≤ primrecSucc (dEqAdd D w δ u)
def w913223 : Prop := ForAllDataInProof fun {K _} _ _ _ {D} u S _ q => w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ d k,
  ValuationPlaceCondition S (q d) (univImageUniv D (S.δ d) (q d) u) d → normedFieldEqNorm D (S.w d) (S.δ d) (q d) u k ≠ 0 →
  0 ≤ primrecSucc (normedFieldEqNorm D (S.w d) (S.δ d) (q d) u k) ∧
  (primrecSucc (normedFieldEqNorm D (S.w d) (S.δ d) (q d) u k) = 0 → ∀ i, 7 ∣ valuationIdentity (S.w d) u i)
def SubmonoidEndCondition_2 : Prop := w775528 fun D u => ∀ w w' δ q, ((∀ g ∈ algebraMapIff D δ u, (w g ≤ 1 ↔ w' g ≤ 1)) →
    ∃ g ∈ algebraMapIff D δ u, dEqAdd D w δ u = w g ∧ dEqAdd D w' δ u = w' g) ∧ algebraMapIff D δ u ⊆ univImageUniv D δ q u ∧
  ((∀ g ∈ univImageUniv D δ q u, (w g ≤ 1 ↔ w' g ≤ 1)) → ∀ k,
    (normedFieldEqNorm D w δ q u k = 0 ∧ normedFieldEqNorm D w' δ q u k = 0) ∨ ∃ g ∈ univImageUniv D δ q u, normedFieldEqNorm D w δ q u k = w g ∧ normedFieldEqNorm D w' δ q u k = w' g)
def w635590 : Prop := ForAllDataInProof fun u S _ _ => Sub u S
def w950006 : Prop := w775528 fun {K F} _ _ _ D _ => ∀ (S : DualNumberInProof 2 K F D) X (g : F) (r : ℕ) (c : Fin r → K) (k : Fin r → ℕ) (l : ℕ),
  PrimrecSuccBaseCondition S X → S.finsuppStrictBound g = 1 → (∀ a : K, ¬ S.finsuppStrictBound (g - algebraMap K F a) < 1) → (∀ i, Odd (k i)) → Odd l →
  (∀ i, S.finsuppStrictBound (algebraMap K F (c i)) ≤ 1 ∧ ∀ j, i ≠ j → S.finsuppStrictBound (algebraMap K F (c i - c j)) = 1) → 0 < r →
  (∀ d, d ∉ X → (primrecSucc (S.w d g) < 0 → (l : ℤ) ∣ primrecSucc (S.w d g)) ∧ ∀ i, 0 < primrecSucc (S.w d (g - algebraMap K F (c i))) →
    (k i : ℤ) ∣ primrecSucc (S.w d (g - algebraMap K F (c i)))) → (r : ℚ) - 1 ≤ ∑ i, (1 : ℚ) / k i + 1 / l
def w924343 : Prop := ForAllDataInProof fun {_ _} _ _ _ {D} u S _ q => ∀ I, I.Nonempty → w830753 u S q I → MatrixAlgCondition u S →
  (∀ d, maxWronskianRatio D (S.w d) u ≤ maxWronskianRatio D S.finsuppStrictBound u) → ∃ σ : Perm (Fin 4), pairedWronskianRatio D S.finsuppStrictBound (u ∘ σ) < maxWronskianRatio D S.finsuppStrictBound u ∧
    (I = Set.univ ∨ I = {σ 0, σ 1})
def PointImpl : Prop := Val fun {K _} _ _ _ D u w δ q => ∀ v, PlacePrimrecSuccCondition_3 D u v → generatorsCondition 2 K (univImageUniv D δ q u) w δ v →
  ∃ k, w 2 ^ 49 * dEqAdd D w δ u < normedFieldEqNorm D w δ q u k
section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) {B : Set F}
  (C : ValuationEvalCondition D B fun δ q => univImageUniv D δ q u)
def v445937 (k : Fin 4 → ℕ) : Prop := ∀ x d, ValuationPlaceCondition (C.S x) (C.q x d) (univImageUniv D ((C.S x).δ d) (C.q x d) u) d →
  ∀ i, (k i : ℤ) ∣ valuationIdentity ((C.S x).w d) u i
def w020247 (I : Set (Fin 4)) : Prop := (∃ X, ∀ x, dEqAdd D (C.S x).finsuppStrictBound (C.S x).δ0 u = X) ∧ ∀ x, w830753 u (C.S x) (C.q x) I
end
def PermCondition : Prop := SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C => (∃ I, w020247 u C I) ∧ (v445937 u C (fun _ => 7) ∨ ∀ x d k,
  normedFieldEqNorm D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u k ≤ (C.S x).w d 2 ^ 49 * dEqAdd D ((C.S x).w d) ((C.S x).δ d) u)
def w159059 : Prop := SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C => ∀ I, I.Nonempty → w020247 u C I → ∃ (σ : Perm (Fin 4)) (x : _),
  MatrixAlgCondition u (C.S x) ∧ pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < maxWronskianRatio D (C.S x).finsuppStrictBound u ∧ (I = Set.univ ∨ I = {σ 0, σ 1})
def w647518 : Prop := SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C => w020247 u C Set.univ → ∀ (σ : Perm (Fin 4)) x,
  MatrixAlgCondition u (C.S x) → ¬ pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < maxWronskianRatio D (C.S x).finsuppStrictBound u
def w418697 : Prop := SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C => ∀ (σ : Perm (Fin 4)) x, w020247 u C {σ 0, σ 1} →
  MatrixAlgCondition u (C.S x) → ¬ pairedWronskianRatio D (C.S x).finsuppStrictBound (u ∘ σ) < maxWronskianRatio D (C.S x).finsuppStrictBound u
def w228040 : Prop := SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C => w020247 u C ∅ → (∃ x, ¬ NonnegativeMaxNonnegativeCondition D (C.S x).finsuppStrictBound u) →
  ∀ k, w731249 k → ¬ v445937 u C k
def w286344 : Prop := SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C => w020247 u C ∅ → (∀ x, NonnegativeMaxNonnegativeCondition D (C.S x).finsuppStrictBound u) →
  ∀ k, w731249 k → ¬ v445937 u C k
def w851393 : Prop := w546351 ∧ v602443 ∧ v870906 ∧ w648018
def Loc : Prop := w851393 ∧ v652425 ∧ ForAllDataValCondition ∧ w558669 ∧ v942538 ∧ w277112
def placeMax : Prop := Loc ∧ w335885 ∧ w889121 ∧ w404534 ∧ w778987 ∧ w635590 ∧ ForAllDataValuationIdentityCondition ∧ SubmonoidEndPlaceCondition ∧ w913223 ∧ SubmonoidEndCondition_2
def w052174 : Prop := v602443 → v870906
def w466008 : Prop := w851393 → v652425
def AlgPlaceMaxCondition : Prop := w851393 → v652425 → ForAllDataValCondition
def w419456 : Prop := w851393 → v652425 → w558669
def w622630 : Prop := w851393 → v652425 → w558669 → v942538
def w709921 : Prop := w851393 → v652425 → w277112
def w518447 : Prop := v652425 → w335885 → w889121 → w404534 → w778987 → w635590
def AbcStatementRelativeInequalityAt : Prop := IsAlgClosedCharZeroCondition → w589376 → placeMax → w262820 (PadicAlgCl 2)
def w101302 : Prop := w262820 (PadicAlgCl 2) → w216952
def w434137 : Prop := PermCondition → w159059 → w647518 → w418697 → w228040 → w286344 → SubmonoidEndCondition_2 → PointImpl → w941030 ∧ w068118
def w715914 : Prop := Loc → w335885
def w068199 : Prop := Loc → w889121
def w202038 : Prop := Loc → w404534
def w815293 : Prop := Loc → w778987
def w927513 : Prop := Loc → w924343
def w028886 : Prop := Loc → PointImpl
def PlaceMaxPermConditionCondition : Prop := placeMax → PermCondition
def w271748 : Prop := placeMax → w924343 → w159059
def w365096 : Prop := placeMax → w647518
def w183809 : Prop := placeMax → w418697
def w943127 : Prop := placeMax → w950006 → w228040
def w695869 : Prop := placeMax → w950006 → w286344
theorem w846923 (l : IsAlgClosedCharZeroCondition) (a1 : w589376) (a2 : w546351) (a3 : v602443) (w560602 : w052174) (w531508 : w648018) (w747348 : w466008)
    (w583709 : AlgPlaceMaxCondition) (w462446 : w419456) (w810668 : w622630) (w623347 : w709921) (c1 : w715914) (c2 : w068199)
    (w915672 : w202038) (w905775 : w815293) (w383179 : w518447) (d1 : ForAllDataValuationIdentityCondition) (d2 : SubmonoidEndPlaceCondition) (d3 : w913223)
    (w485701 : SubmonoidEndCondition_2) (e1 : AbcStatementRelativeInequalityAt) (e2 : w101302) (f1 : w950006) (f2 : w927513) (w207706 : w028886)
    (g1 : PlaceMaxPermConditionCondition) (g2 : w271748) (w731638 : w365096) (w969539 : w183809)
    (w120277 : w943127) (w393090 : w695869) (w002667 : w434137) : w216952 ∧ w941030 ∧ w068118 :=
  have A : w851393 := ⟨a2, a3, w560602 a3, w531508⟩
  have L : Loc := ⟨A, w747348 A, w583709 A (w747348 A), w462446 A (w747348 A), w810668 A (w747348 A) (w462446 A (w747348 A)), w623347 A (w747348 A)⟩
  have G : placeMax := ⟨L, c1 L, c2 L, w915672 L, w905775 L, w383179 (w747348 A) (c1 L) (c2 L) (w915672 L) (w905775 L), d1, d2, d3, w485701⟩
  ⟨e2 (e1 l a1 G), w002667 (g1 G) (g2 G (f2 L)) (w731638 G) (w969539 G) (w120277 G f1) (w393090 G f1) w485701 (w207706 L)⟩
end Arithmetic.LevelSeven
end
end

/- P.M68112 · FourTermFunctionFields.IsNondegenerateZeroSum -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Polynomial IntermediateField
section w771794
def w856042 (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p
def w586998 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ) (C : ℝ),
  G.IsHomogeneous e ∧ ¬ (∑ i, MvPolynomial.X i) ∣ G ∧
  ∀ a : Fin n → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 → (∀ i, a i ≠ 0) → MvPolynomial.eval a G ≠ 0 →
    ∀ i, |(a i : ℝ)| ≤ C * (w856042 (∏ j, a j).natAbs : ℝ) ^ (1 + ε)
def w808530 (f : ℤ[X]) (a b : ℤ) : ℤ :=
  ∑ i ∈ Finset.range (f.natDegree + 1), f.coeff i * a ^ i * b ^ (f.natDegree - i)
def w043987 : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ ε > (0 : ℝ), ∃ c > (0 : ℝ), ∀ a b : ℤ, IsCoprime a b →
    b * w808530 f a b ≠ 0 →
      c * max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - ε) ≤ (w856042 (b * w808530 f a b).natAbs : ℝ)
end w771794
def IsNondegenerateZeroSum {R : Type} [AddCommGroup R] (s : Fin 4 → R) : Prop :=
  ∑ i, s i = 0 ∧ (∀ i, s i ≠ 0) ∧ ∀ i j, i ≠ j → s i + s j ≠ 0
def w020112 : Prop := {s : Fin 4 → ℤ | IsNondegenerateZeroSum s ∧ Finset.univ.gcd s = 1 ∧ (∀ i, Odd (s i)) ∧
  ∀ i (l : ℕ), l.Prime → (l : ℤ) ∣ s i → (l : ℤ) ^ 7 ∣ s i}.Finite
def w268670 : Prop := {s : Fin 4 → ℤ | ∑ i, s i = 0 ∧ (∀ i j, i ≠ j → IsCoprime (s i) (s j)) ∧
  ∀ i (l : ℕ), l.Prime → (l : ℤ) ∣ s i → (l : ℤ) ^ 7 ∣ s i}.Finite
def w177257 : Prop := ∀ c : Fin 4 → ℤ, {s : Fin 4 → ℤ | IsNondegenerateZeroSum s ∧ ∃ (x : Fin 4 → ℤ) (k : Fin 4 → ℕ),
  (∀ i, 7 ≤ k i ∧ s i = c i * x i ^ k i) ∧ Finset.univ.gcd x = 1 ∧
  ((∀ i j, k i = 8 → k j = 8 → i = j) ∨ ∀ i, Odd (s i))}.Finite
def Cone (T : Fin 4 → Set ℕ) : Prop := ∀ i, 0 ∈ T i ∧ ∀ n ∈ T i, (n = 0 ∨ 7 ≤ n) ∧ ∀ e, e * n ∈ T i
def w323743 (M : ℕ) (T : Fin 4 → Set ℕ) : Set (Fin 4 → ℤ) := {s | IsNondegenerateZeroSum s ∧ Finset.univ.gcd s = 1 ∧
  ∀ i (l : ℕ), l.Prime → ¬ l ∣ M → padicValInt l (s i) ∈ T i}
def w891620 {L : Type} [Field L] [Algebra ℚ L] (u : Fin 4 → L) (S : Set (Fin 4 → ℤ)) : Prop :=
  IsNondegenerateZeroSum u ∧ u 0 = 1 ∧ {r : Fin 4 → ℚ | (∃ s ∈ S, r = fun i => (s i : ℚ) / s 0) ∧
    ∃ O ∈ pointsImpl ℚ L, ∀ i, O.valuation (u i - algebraMap ℚ L (r i)) < 1}.Infinite
def v804745 {L : Type} [Field L] [Algebra ℚ L] (u : Fin 4 → L) (T : Fin 4 → Set ℕ) : Prop :=
  ∀ v : Valuation L Γ, PlaceImpl ℚ v → ∀ i, (valuationIdentity v u i).toNat ∈ T i
def w582952 (Q : ∀ {L : Type} [Field L] [Algebra ℚ L], (Fin 4 → L) → Prop) : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℚ L] (f : ℚ[X]) (t y : L) (u : Fin 4 → L), Squarefree f → f.natDegree = 3 →
    TranscendentalAevalCondition f t y → Q u
def w722201 : Prop := w582952 fun u => ∀ k : Fin 4 → ℕ, (∀ i, 7 ≤ k i ∧ k i ≤ 14) →
  (∀ i j, k i = 8 → k j = 8 → i = j) → (1 : ℚ) / 2 ≤ ∑ i, 1 / (k i : ℚ) →
  v804745 u (fun i => {n | k i ∣ n}) → ¬ w891620 u Set.univ
def w925906 : Prop := w582952 fun u => v804745 u (fun _ => {n | n = 0 ∨ 7 ≤ n}) →
  ¬ w891620 u {s | ∀ i, Odd (s i)}
def w542939 : Prop := w582952 fun u => ∀ k : Fin 4 → ℕ, (∀ i, 7 ≤ k i) → ∑ i, 1 / (k i : ℚ) < 1 / 2 →
  v804745 u (fun i => {n | n = 0 ∨ k i ≤ n}) → ¬ w891620 u Set.univ
def w209440 : Prop := ∀ (M : ℕ) (T : Fin 4 → Set ℕ) (S : Set (Fin 4 → ℤ)), M ≠ 0 → Cone T → S ⊆ w323743 M T →
  S.Infinite → ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (u : Fin 4 → L), SquarefreeNatDegreeCondition ℚ L ∧ w891620 u S
def w595614 : Prop := ∀ (M : ℕ) (T : Fin 4 → Set ℕ) (L : Type) [Field L] [Algebra ℚ L] (t : L) (u : Fin 4 → L),
  M ≠ 0 → Cone T → ℚ⟮t⟯ = ⊤ → ¬ w891620 u (w323743 M T)
def w930170 : Prop := w582952 fun u => ∀ (M : ℕ) (T : Fin 4 → Set ℕ), M ≠ 0 → Cone T → w891620 u (w323743 M T) →
  v804745 u T
def w355470 : Prop := w586998 → MordellImpl → BinaryPolynomialNatDegreeCondition → w209440
def w035518 : Prop := w043987 → w216952 → w595614
def w911022 : Prop := w043987 → w930170
def w862343 : Prop := BaseConditionCondition → w941030 → w722201
def w153512 : Prop := BaseConditionCondition → TopologicalSpaceNcardCondition → w068118 → w925906
def w782506 : Prop := BaseConditionCondition → w542939
def w471721 : Prop := w209440 → w595614 → w930170 → w925906 → w020112 ∧ w268670
def w549503 : Prop := w209440 → w595614 → w930170 → w925906 → w722201 → w542939 → w177257
end Arithmetic.LevelSeven
end
end

/- P.M90886 · FourTermFunctionFields.Lam -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv
section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F)
  (w : Valuation F Γ) (δ q : F → F) (u : Fin 4 → F)
def lam : F := subringIdentity D (u 1 / u 3)
def w563421 : F := subringIdentity D (u 0 / u 1) / lam D u
def w721339 : F := jjImpl D δ (u 0 / u 1) (u 1 / u 3) / lam D u
def v930430 (c : F) : F := w563421 D u + D (w563421 D u) / lam D u + c * w563421 D u ^ 2
def w281531 (c : F) : F := δ (w563421 D u) - δ (u 1 / u 3) / (u 1 / u 3) * D (w563421 D u) / lam D u + c * w563421 D u * 2 * w721339 D δ u
def v778588 : F := deletedCoordinateMinor D u (fun i => D (D (u i))) 0
def w859662 : Fin 4 → F := u ∘ (if w (u 1) < w (u 0) then swap 0 1 else 1 : Perm (Fin 4)) ∘
  (if w (u 3) < w (u 2) then swap 2 3 else 1 : Perm (Fin 4))
def w574720 : Γ := w (u 0 * u 1 * u 3 * v930430 D u (if w (u 0) < w (u 1) then 1 / 7 else 1) ^ 4 / u 2 ^ 3)
def w822701 : Γ := w (u 0 * u 1 * w281531 D δ u (if w (u 0) < w (u 1) then 1 / 7 else 0) ^ 4) / maxCoordinateValuation w u ^ 2
def w476996 : Γ := if w (u 2) = w (u 3) then w574720 D w (w859662 w u) else w574720 D w (existsFrameFlat (w859662 w u))
def w680947 : Γ := w822701 D w δ (w859662 w u)
def w580876 : Γ := max (w680947 D w δ u) (w680947 D w δ (existsFrameFlat u))
def SubDegLowFlagData (Θ : Γ) : Prop := w (u 3) = maxCoordinateValuation w u → Θ ≤ w (u 1 / u 3) ∧
  w ((u 0 + u 1) / u 3) ^ 7 ≤ max (w 2 ^ 7 * Θ ^ 4) (Θ ^ 7) ∧
  w (u 0 / u 1 * w563421 D u ^ 7) ≤ max (w 2 ^ 7 * Θ ^ 4 / w (u 1 / u 3) ^ 3) (Θ ^ 7) ∧
  w ((u 0 / u 1) ^ 2 * w721339 D δ u ^ 14) ≤ max (w 2 ^ 7) (w (u 0 / u 1) ^ 2) ∧
  if w (u 0 + u 1) < w (u 1) then w (u 1 * nonnegativeMaxNonnegative D δ u / lam D u) ^ 2 = Θ * w (u 1 / u 3) else w (u 1 / u 3) = Θ
def One (L Θ : Γ) : Prop := w (lam D (w859662 w u)) = L ∧ w (u 0 + u 1) < maxCoordinateValuation w u ∧
  SubDegLowFlagData D w δ (w859662 w u) Θ ∧ SubDegLowFlagData D w δ (existsFrameFlat (w859662 w u)) Θ
def w257818 : Set F := algebraMapIdentity u ∪ {g | (∃ i j, g = subringIdentity D (u i / u j)) ∨ g = v778588 D u ^ 4 ∨ g = (∏ i, u i) ^ 3}
def v013067 : Set F := univImage 100 (rangeEqTop D δ u ++ (Finset.univ : Finset (Perm (Fin 4))).toList.flatMap fun σ =>
  w721339 D δ (u ∘ σ) :: nonnegativeMaxNonnegative D δ (u ∘ σ) :: [0, 1, 1 / 7, 1 / 8].flatMap fun c => [v930430 D (u ∘ σ) c, w281531 D δ (u ∘ σ) c])
variable (K) in
def w956620 (r : ℤ) (v : Valuation F Γ) : Prop := PlaceImpl K v ∧ (∃ t, primrecSucc (v t) ≠ 0) ∧
  ∃ (n : Fin 4 → ℚ) (σ : Perm (Fin 4)), (∀ i, n i ≠ 0 ∧ v (u i - n i) < 1) ∧
    r + padicValRat 2 (n (σ 3)) ≤ padicValRat 2 (n (σ 0)) ∧ r + padicValRat 2 (n (σ 3)) ≤ padicValRat 2 (n (σ 1))
variable {D} (S : DualNumberInProof 2 K F D)
def w582286 (L Θ : Γ) : Prop := L ≠ 0 ∧ primrecSucc L = 0 ∧ Θ ≠ 0 ∧ primrecSucc Θ = 0 ∧ Θ ≤ S.finsuppStrictBound 2 ∧ One D S.finsuppStrictBound S.δ0 u L Θ ∧
  ∀ d, One D (S.w d) (S.δ d) u L Θ
def w526652 (Θ : Γ) : Prop := w476996 D S.finsuppStrictBound u ≤ S.finsuppStrictBound 8 ^ 4 * Θ ^ 2 ∧ ∀ d, w476996 D (S.w d) u ≤ S.finsuppStrictBound 8 ^ 4 * Θ ^ 2
def w749538 (Θ : Γ) : Prop := S.finsuppStrictBound 2 ^ 4 * Θ ^ 2 ≤ w580876 D S.finsuppStrictBound S.δ0 u ∧ ∀ d, w580876 D (S.w d) (S.δ d) u ≤ w580876 D S.finsuppStrictBound S.δ0 u
end
def ValuationEvalCondition.mono {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {B : Set F}
    {T T' : (F → F) → (F → F) → Set F} (C : ValuationEvalCondition D B T) (h : ∀ δ q, T' δ q ⊆ T δ q) : ValuationEvalCondition D B T' :=
  { C with
    kinds := fun x d => (C.kinds x d).imp_right (Or.imp_right fun ⟨v, a, b, c, e, f⟩ =>
      ⟨v, a, b, c, e, fun g hg => f g (h _ _ hg)⟩)
    edge := fun e e' he => have ⟨a, b, l, c, f⟩ := C.edge e e' he
      ⟨a, b, l, c, fun g hg => f g (h _ _ hg)⟩
    marks := fun v w573381 hb => have ⟨x, d, a, b⟩ := C.marks v w573381 hb
      ⟨x, d, fun g hg => a g (h _ _ hg), b⟩ }
def w303228 : Prop := w775528 fun {K _} _ _ _ D u => PairSpaceCondition D → BaseCondition_3 D → w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ v, w956620 K u 1 v → ∀ v', PlaceImpl K v' → (∃ t, primrecSucc (v' t) = 1) → ∑ i, valuationIdentity v' u i ∣ 8 ∨ ∀ i, valuationIdentity v' u i = 0
def w763275 : Prop := w775528 fun {K _} _ _ _ D u => BaseCondition_3 D → w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e) →
  ∀ v, ¬ w956620 K u 7 v
def w142417 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}, (Fin 4 → F) →
    DualNumberInProof 2 K F D → Γ → Prop) : Prop :=
  w775528 fun {K F} _ _ _ D u => ∀ (S : DualNumberInProof 2 K F D) L Θ, w582286 u S L Θ → P u S Θ
def w393561 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} {V : Type}, (Fin 4 → F) →
    (V → DualNumberInProof 2 K F D) → Γ → Prop) : Prop :=
  w775528 fun {K _} _ _ _ D u => w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ B, w257818 D u ⊆ B →
    ∀ (C : ValuationEvalCondition D B fun δ _ => v013067 D δ u) L Θ, (∀ x, w582286 u (C.S x) L Θ) → P u C.S Θ
def w200138 : Prop := SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C => w020247 u C ∅ ∧ ∀ x d k,
  normedFieldEqNorm D ((C.S x).w d) ((C.S x).δ d) (C.q x d) u k ≤ (C.S x).w d 2 ^ 49 * dEqAdd D ((C.S x).w d) ((C.S x).δ d) u
def w022176 : Prop := SubmonoidEndCondition fun {_ _} _ _ _ {_} u {_} C => ∀ x d, smallerPairValuationRatio ((C.S x).w d) u ≤ (C.S x).w d 2 →
  ∃ L Θ, ∀ y, w582286 u (C.S y) L Θ
def w687860 : Prop := w142417 fun {_ _} _ _ _ {D} u S Θ =>
  (∀ d, logLeNatAbs (max (w476996 D (S.w d) u) (S.finsuppStrictBound 8 ^ 4 * Θ ^ 2)) = logLeNatAbs (max (w476996 D S.finsuppStrictBound u) (S.finsuppStrictBound 8 ^ 4 * Θ ^ 2))) ∧
  (S.finsuppStrictBound 8 ^ 4 * Θ ^ 2 < w476996 D S.finsuppStrictBound u → (∀ d, w476996 D (S.w d) u ≤ w476996 D S.finsuppStrictBound u) → ∀ d, w476996 D (S.w d) u = w476996 D S.finsuppStrictBound u)
def w731940 : Prop := w142417 fun {_ _} _ _ _ {D} u S Θ => w526652 u S Θ → (MatrixAlgCondition u S → S.finsuppStrictBound 2 ^ 4 * Θ ^ 2 ≤ w580876 D S.finsuppStrictBound S.δ0 u) ∧
  ∃ Y, Y ≠ 0 ∧ primrecSucc Y = 0 ∧ Y < max (w580876 D S.finsuppStrictBound S.δ0 u) (S.finsuppStrictBound 2 ^ 4 * Θ ^ 2) ∧ ∀ d, ∀ b ∈ [u, existsFrameFlat u],
    logLeNatAbs (max (w680947 D (S.w d) (S.δ d) b) Y) = logLeNatAbs (max (w680947 D S.finsuppStrictBound S.δ0 b) Y)
def w940889 : Prop := w142417 fun {_ _} _ _ _ {D} u S Θ => w526652 u S Θ → w749538 u S Θ → ¬ MatrixAlgCondition u S → ∀ b ∈ [u, existsFrameFlat u],
  w680947 D S.finsuppStrictBound S.δ0 b = w580876 D S.finsuppStrictBound S.δ0 u → ∀ d, w680947 D (S.w d) (S.δ d) b = w580876 D S.finsuppStrictBound S.δ0 u
def w574294 : Prop := w142417 fun {_ _} _ _ _ {D} u S Θ => w526652 u S Θ → w749538 u S Θ → MatrixAlgCondition u S →
  ∃ b ∈ [u, existsFrameFlat u], ∃ d, S.w d (b 1) < S.w d (b 3) ∧ w680947 D (S.w d) (S.δ d) b = w580876 D S.finsuppStrictBound S.δ0 u
def w529416 : Prop := w142417 fun {K _} _ _ _ {D} u S _ => w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ d q,
  ValuationPlaceCondition S q (v013067 D (S.δ d) u) d → 0 ≤ primrecSucc (w476996 D (S.w d) u) ∧ ∀ b ∈ [w859662 (S.w d) u, existsFrameFlat (w859662 (S.w d) u)],
    primrecSucc (S.w d (b 1 / b 3)) = 0 ∧ 0 ≤ primrecSucc (w822701 D (S.w d) (S.δ d) b) ∧
    (8 ∣ primrecSucc (S.w d (b 0 / b 1)) → 0 ≤ primrecSucc (S.w d (b 0 / b 1 * w563421 D b ^ 8)) ∧
      0 ≤ primrecSucc (S.w d (b 0 / b 1 * w721339 D (S.δ d) b ^ 8))) ∧ (primrecSucc (S.w d (b 0 / b 1)) ≠ 0 →
    (w822701 D (S.w d) (S.δ d) b ≠ 0 → primrecSucc (w822701 D (S.w d) (S.δ d) b) = 0 → primrecSucc (S.w d (b 0 / b 1)) = 8 ∧
      w822701 D (S.w d) (S.δ d) b = S.w d (b 0 * b 1 * (w563421 D b * w721339 D (S.δ d) b / 4) ^ 4 / b 3 ^ 2) ∧
      w476996 D (S.w d) u = S.w d (b 0 * b 1 * (w563421 D b ^ 2 / 8) ^ 4 / b 3 ^ 2)) ∧
    (w476996 D (S.w d) u ≠ 0 → primrecSucc (w476996 D (S.w d) u) = 0 → primrecSucc (S.w d (b 0 / b 1)) = 8 ∧
      w476996 D (S.w d) u = S.w d (b 0 * b 1 * (w563421 D b ^ 2 / 8) ^ 4 / b 3 ^ 2)))
def w078447 : Prop := w393561 fun {_ _} _ _ _ {D _} u S Θ => (∀ x, w526652 u (S x) Θ) ∨
  (v778588 D u ≠ 0 ∧ D (v778588 D u ^ 4 / (∏ i, u i) ^ 3) = 0 ∧ ∀ x, (S x).finsuppStrictBound 2 ^ 7 < Θ)
def w336670 : Prop := w393561 fun u S Θ => ¬ ∀ x, w526652 u (S x) Θ
def v028199 : Prop := w775528 fun {K _} _ _ _ D u => PairSpaceCondition D → w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e) → v778588 D u ≠ 0 →
  D (v778588 D u ^ 4 / (∏ i, u i) ^ 3) = 0 → ∀ v, PlaceImpl K v → (∃ t, primrecSucc (v t) = 1) →
    ∑ i, valuationIdentity v u i ∣ 8 ∨ ∀ i, valuationIdentity v u i = 0
def w196558 : Prop := PermCondition → w159059 → w647518 → w418697 → w228040 → w286344 → w200138
def w182625 : Prop := placeMax → w200138 → w022176
def w650954 : Prop := w687860 → w529416 → w078447
def w892027 : Prop := w731940 → w940889 → w574294 → w529416 → w336670
def w895605 : Prop := w022176 → w078447 → w336670 → v028199 → w303228 ∧ w763275
end Arithmetic.LevelSeven
end
end

/- P.M29179 · FourTermFunctionFields.ArithmeticCondition -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
def w598138 : Prop := ∀ (L : Type) [Field L] [Algebra ℂ L] (u : Fin 4 → L), IsCurveFunctionField ℂ L → functionFieldGenus ℂ L ≤ 1 →
  ∑ i, u i = 0 → (∀ i, u i ≠ 0) → (∀ i j, i ≠ j → u i + u j ≠ 0) → (∃ i j, Transcendental ℂ (u i / u j)) →
  w985607 ℂ u (fun _ e => e = 0 ∨ 7 ≤ e) → TwoAdicEighthPowers.BoxCondition_2 fun i => algebraMap L (AlgebraicClosure L) (u i)
section
variable {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F} (u : Fin 4 → F) (S : DualNumberInProof 2 K F D)
def PlacePrimrecSuccCondition_2 (q : F → F) (T : Set F) (d : S.Dir) (v : Valuation F Γ) : Prop := PlaceImpl K v ∧ (∃ t, primrecSucc (v t) = 1) ∧
  (∀ g, D g ≠ 0 → (0 ≤ primrecSucc (v g) → 0 ≤ primrecSucc (v (D g))) ∧ -1 ≤ primrecSucc (v (D g)) - primrecSucc (v g)) ∧
  (∀ g, v (S.δ d g) ≤ v g ∧ v (q g) ≤ v g ^ 2) ∧ ∀ g ∈ T, primrecSucc (S.w d g) = primrecSucc (v g) ∧ (S.w d g ≤ 1 → v g ≤ 1)
def v307400 {B : Set F} {T : (F → F) → (F → F) → Set F} (C : ValuationEvalCondition D B T) : Prop :=
  (∃ l : K → K, ∀ x d c, (C.S x).δ d (algebraMap K F c) = algebraMap K F (l c)) ∧
  ∀ v, PlaceImpl K v → (∃ g ∈ B, primrecSucc (v g) ≠ 0) → ∃ x d v', (∀ g, v g ≤ 1 ↔ v' g ≤ 1) ∧
    PlacePrimrecSuccCondition_2 (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d v'
variable (D) in
def w695740 : Prop := ∀ (B : Set F) (T : (F → F) → (F → F) → Set F), B.Finite → (∀ δ q, (T δ q).Finite) →
  ∃ C : ValuationEvalCondition D B T, v307400 C
def w582286 (L Θ : Γ) : Prop := L ≠ 0 ∧ primrecSucc L = 0 ∧ Θ ≠ 0 ∧ primrecSucc Θ = 0 ∧ Θ < 1 ∧ One D S.finsuppStrictBound S.δ0 u L Θ ∧
  ∀ d, One D (S.w d) (S.δ d) u L Θ
def w594461 (L Θ : Γ) : Prop := smallerPairValuationRatio S.finsuppStrictBound u = 1 → S.finsuppStrictBound (gam D u) ^ 7 ≤ S.finsuppStrictBound 2 ^ 7 * Θ ^ 4 * L ^ 7
def w526652 (Θ : Γ) : Prop := w476996 D S.finsuppStrictBound u ≤ S.finsuppStrictBound 2 ^ 4 * Θ ^ 2 ∧ ∀ d, w476996 D (S.w d) u ≤ S.finsuppStrictBound 2 ^ 4 * Θ ^ 2
def w026054 (Θ : Γ) (d : S.Dir) : Prop := ∀ b ∈ [w859662 (S.w d) u, existsFrameFlat (w859662 (S.w d) u)],
  primrecSucc (S.w d (b 0 / b 1)) = 8 → S.w d (b 0 * b 1 * (w563421 D b ^ 2 / 8) ^ 4 / b 3 ^ 2) ≤ S.finsuppStrictBound 8 ^ 4 * Θ ^ 2
end
def w142417 (P : ∀ {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}, (Fin 4 → F) →
    DualNumberInProof 2 K F D → Γ → Prop) : Prop :=
  w775528 fun {K F} _ _ _ D u => ∀ (S : DualNumberInProof 2 K F D) L Θ, w582286 u S L Θ → P u S Θ
def w633546 : Prop := w775528 fun {K F} _ _ _ D u => PairSpaceCondition D → IsCurveFunctionField K F → w695740 D →
  w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e) → w985607 K u fun _ e => e = 0 ∨ e = 8
def w730952 : Prop := Over fun p _ _ _ _ D => p = 2 → ∀ l (A : GenIndexLocRedData l D), A.AtTopMeasureCondition → PairSpaceCondition D → w695740 D
def w873555 : Prop := AbsoluteValueCastCondition fun p _ F _ _ D => p = 2 → PairSpaceCondition D ∧ IsCurveFunctionField (PadicAlgCl p) F ∧ w695740 D
def w022176 : Prop := SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C => ∀ x, LevelSeven.pairedWronskianRatio D (C.S x).finsuppStrictBound u < LevelSeven.maxWronskianRatio D (C.S x).finsuppStrictBound u →
  ∃ L Θ, ∀ y, w582286 u (C.S y) L Θ ∧ w594461 u (C.S y) L Θ
def w731940 : Prop := w142417 fun {_ _} _ _ _ {D} u S Θ => w526652 u S Θ → (MatrixAlgCondition u S → S.finsuppStrictBound 2 ^ 4 * Θ ^ 2 ≤ w580876 D S.finsuppStrictBound S.δ0 u) ∧
  ∃ Y, Y ≠ 0 ∧ primrecSucc Y = 0 ∧ Y < max (w580876 D S.finsuppStrictBound S.δ0 u) (S.finsuppStrictBound 2 ^ 4 * Θ ^ 2) ∧ ∀ d, ∀ b ∈ [u, existsFrameFlat u],
    logLeNatAbs (max (w680947 D (S.w d) (S.δ d) b) Y) = logLeNatAbs (max (w680947 D S.finsuppStrictBound S.δ0 b) Y)
def w940889 : Prop := w142417 fun {_ _} _ _ _ {D} u S Θ => w526652 u S Θ → w749538 u S Θ → ¬ MatrixAlgCondition u S → ∀ b ∈ [u, existsFrameFlat u],
  w680947 D S.finsuppStrictBound S.δ0 b = w580876 D S.finsuppStrictBound S.δ0 u → ∀ d, w680947 D (S.w d) (S.δ d) b = w580876 D S.finsuppStrictBound S.δ0 u
def w574294 : Prop := w142417 fun {_ _} _ _ _ {D} u S Θ => w526652 u S Θ → w749538 u S Θ → MatrixAlgCondition u S →
  ∃ b ∈ [u, existsFrameFlat u], ∃ d, S.w d (b 1) < S.w d (b 3) ∧ w680947 D (S.w d) (S.δ d) b = w580876 D S.finsuppStrictBound S.δ0 u
def w938812 : Prop := w142417 fun {K _} _ _ _ {D} u S _ => w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ d q,
  ValuationPlaceCondition S q (v013067 D (S.δ d) u) d → ∀ b ∈ [w859662 (S.w d) u, existsFrameFlat (w859662 (S.w d) u)],
    primrecSucc (S.w d (b 1 / b 3)) = 0 ∧ 0 ≤ primrecSucc (w822701 D (S.w d) (S.δ d) b) ∧
    (8 ∣ primrecSucc (S.w d (b 0 / b 1)) → 0 ≤ primrecSucc (S.w d (b 0 / b 1 * w563421 D b ^ 8)) ∧
      0 ≤ primrecSucc (S.w d (b 0 / b 1 * w721339 D (S.δ d) b ^ 8))) ∧ (primrecSucc (S.w d (b 0 / b 1)) ≠ 0 →
    w822701 D (S.w d) (S.δ d) b ≠ 0 → primrecSucc (w822701 D (S.w d) (S.δ d) b) = 0 → primrecSucc (S.w d (b 0 / b 1)) = 8 ∧
      w822701 D (S.w d) (S.δ d) b = S.w d (b 0 * b 1 * (w563421 D b * w721339 D (S.δ d) b / 4) ^ 4 / b 3 ^ 2))
def w336670 : Prop := w775528 fun {K _} _ _ _ D u => w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ B, w257818 D u ⊆ B →
  ∀ (C : ValuationEvalCondition D B fun δ _ => v013067 D δ u) L Θ, ¬ ∀ x, w582286 u (C.S x) L Θ ∧ w526652 u (C.S x) Θ ∧
    ∀ d, (∃ e', C.Edge ⟨x, d⟩ e') ∨ w026054 u (C.S x) Θ d
def v748001 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (u : Fin 4 → F) (v : Valuation F Γ), IsCurveFunctionField K F → PairSpaceCondition D → (∀ i, u i ≠ 0) → u 0 = 1 →
  w985607 K u (fun _ e => 8 ∣ e) → PlaceImpl K v → (∃ t, primrecSucc (v t) ≠ 0) →
  ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (j : F →ₐ[K] L) (a : Fin 4 → L), IsCurveFunctionField K L ∧ functionFieldGenus K L ≤ 1 ∧
    (∀ i, a i ^ 8 = j (u i)) ∧ ∃ O ∈ pointsImpl K L, ∀ g, j g ∈ O ↔ v g ≤ 1
def w498333 : Prop := OverBaseCondition → SubmoduleConditionDetCondition → AevalIdentityCondition_3 → w730952
def w222185 : Prop := PrimePadicAlgClCondition → ModelInProof → OverValuationConditionCondition → OverMaxConditionCondition_2 → OverMaxConditionCondition → w730952 → w873555
def w182625 : Prop := placeMax → w200138 → w022176
def w892027 : Prop := w731940 → w940889 → w574294 → w938812 → w336670
def w647741 : Prop := placeMax → w200138 → w022176 → w938812 → w336670 → w633546
def w003204 : Prop := BinaryPolynomialNatDegreeCondition → w216952 → w873555 → w633546 → v748001 → TwoAdicEighthPowers.CharZeroIsAlgClosedCondition_33 → w598138
end Arithmetic.FourTermFunctionFields
end
end

/- P.M64407 · FourTermFunctionFields.OddGcd -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs
def FullImpl : Prop := ∀ M : ℕ, Odd M → {s : Fin 4 → ℤ | IsNondegenerateZeroSum s ∧ Finset.univ.gcd s = 1 ∧
  ∀ i (l : ℕ), l.Prime → ¬ l ∣ M → (l : ℤ) ∣ s i → (l : ℤ) ^ 7 ∣ s i}.Finite
def w042021 : Prop := ∀ c : Fin 4 → ℤ, {s : Fin 4 → ℤ | IsNondegenerateZeroSum s ∧ ∃ (x : Fin 4 → ℤ) (k : Fin 4 → ℕ),
  (∀ i, 7 ≤ k i ∧ s i = c i * x i ^ k i) ∧ Finset.univ.gcd x = 1 ∧
  ((∃ i, k i ≠ 8) ∨ ∀ i, Odd (c i))}.Finite
def w011116 : Prop := w582952 fun u => v804745 u (fun _ => {n | n = 0 ∨ 7 ≤ n}) →
  ¬ w891620 u {s | IsNondegenerateZeroSum s ∧ ∃ i j k, i ≠ j ∧ 2 ^ 7 ∣ s i ∧ 2 ^ 7 ∣ s j ∧ Odd (s k)}
def w624181 : Prop := w582952 fun u => ∀ T, Cone T → v804745 u T →
  w891620 u {s | IsNondegenerateZeroSum s ∧ ∃ i j k, i ≠ j ∧ Even (s i) ∧ Even (s j) ∧ Odd (s k)} → ∀ i, 8 ∈ T i
def w793475 : Prop := BaseConditionCondition → w763275 → w011116
def w182901 : Prop := BaseConditionCondition → w303228 → w624181
def w874576 : Prop := w209440 → w595614 → w930170 → w925906 → w011116 → FullImpl
def w424799 : Prop := w209440 → w595614 → w930170 → w925906 → w624181 → FullImpl → w042021
end Arithmetic.LevelSeven
end
end

/- P.M53959 · PolynomialValueRadicals.Frame -/
section
noncomputable section
namespace Arithmetic.LevelSeven.DegreeBounds
open Classical MvPolynomial Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs IntermediateField NumberField Height Module
section w771794
def v992012 (g : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ ∑ a ∈ P.support, (P.coeff a).natAbs ≤ 2 ^ g
def w015560 (e K : ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ a : Fin (n + 1) → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ v992012 (e g) H ∧ eval (Fin.init a) H = 0) ∨
      ∀ i, |(a i : ℝ)| ≤ K g * (w856042 (∏ j, a j).natAbs : ℝ) ^ (1 + 1 / (g + 1) : ℝ)
def w793295 (K : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable → ∀ H n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ a b : ℤ, IsCoprime a b → b * w808530 f a b ≠ 0 →
      max |(a : ℝ)| |(b : ℝ)| ^ ((f.natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) ≤
        (K f.natDegree H n : ℝ) * (w856042 (b * w808530 f a b).natAbs : ℝ)
def v686540 (g : ℕ) (h : ℝ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ g ∧ (∑ a ∈ P.support, |(P.coeff a : ℝ)|) ≤ Real.exp h
def v915932 {σ Ω : Type} [CommRing Ω] (I : Set (MvPolynomial σ ℤ)) (u : σ → Ω) : Prop :=
  ∀ f ∈ I, MvPolynomial.aeval u f = 0
def w769429 (n : ℕ) (J : ℝ) (F : Type) [Field F] [NumberField F] : Prop :=
  finrank ℚ F ≤ n ∧ Real.log |(discr F : ℝ)| ≤ J
def w830581 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (h : ℝ) (σ : Type) [Fintype σ] (I : Set (MvPolynomial σ ℤ)),
  Fintype.card σ ≤ g → 0 ≤ h → (∀ f ∈ I, v686540 g h f) → (∃ u : σ → AlgebraicClosure ℚ, v915932 I u) →
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (u : σ → F), w769429 (G g) (G g * (1 + h)) F ∧ v915932 I u ∧
      ∀ i, logHeight₁ (u i) ≤ G g * (1 + h)
end w771794
def v925712 (s : Fin 4 → ℤ) : ℕ :=
  ((∏ i, s i).natAbs.primeFactors.filter fun l : ℕ => ∃ i, (l : ℤ) ∣ s i ∧ ¬ (l : ℤ) ^ 7 ∣ s i).prod id
def v258725 (n : ℕ) : ℕ := 84 * (n ^ 2 + n + 1)
def w354734 (n : ℕ) : ℕ := (9 * n) ^ 7
def w123713 (n : ℕ) : ℕ := 2 ^ (5 * n + 5) ^ 2
def w771071 (G : ℕ → ℕ) (n : ℕ) : ℕ := G (w354734 n ^ 4) * (1 + w354734 n ^ 4)
def bound (k n : ℕ) (G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : ℕ :=
  (k + 2 + (Finset.range (6 * n ^ 2 + 1)).sup fun d => ρ d (w123713 n) (2 * v258725 n)) ^ (4 * v258725 n) * 2 ^ (w771071 G n + w354734 n) ^ 7
def v534810 (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ s : Fin 4 → ℤ, IsNondegenerateZeroSum s → Finset.univ.gcd s = 1 →
  Odd (v925712 s) → ∀ i, (s i).natAbs ≤ bound (K 3) ((e 3 + 3) ^ 3) G ρ * v925712 s ^ (2 * v258725 ((e 3 + 3) ^ 3))
def w499505 (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (c x : Fin 4 → ℤ) (k : Fin 4 → ℕ), (∀ i, Odd (c i)) →
  (∀ i, 7 ≤ k i) → IsNondegenerateZeroSum (fun i => c i * x i ^ k i) → Finset.univ.gcd x = 1 → ∀ i, (x i ^ k i).natAbs ≤
    bound (K 3) ((e 3 + 3) ^ 3) G ρ * (∏ i, c i).natAbs ^ (2 * v258725 ((e 3 + 3) ^ 3) + 1)
def w531056 : Prop := ∀ e K G ρ, v534810 e K G ρ → w499505 e K G ρ
variable (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ)
def natDegreeNeEval {R : Type} [CommRing R] (z x y : R) (i : Fin 4) : R := c i 0 * z + c i 1 * x + c i 2 * y
def top : Polynomial ℚ := aeval ![1, Polynomial.X] (homogeneousComponent Ψ.totalDegree Ψ)
structure Frame (s : Fin 4 → ℤ) (a b d : ℤ) : Prop where
  size : v992012 n Ψ ∧ ∀ i j, (c i j).natAbs ≤ 2 ^ n
  w403806 : Irreducible (map (Int.castRingHom ℚ) Ψ)
  inf : (top Ψ).natDegree = Ψ.totalDegree ∧ (top Ψ).Separable ∧ ∀ i, IsCoprime (top Ψ) (natDegreeNeEval c 0 1 Polynomial.X i)
  sum : ∀ j, ∑ i, c i j = 0
  gEqInl : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = natDegreeNeEval c z x y
  point : IsNondegenerateZeroSum s ∧ Finset.univ.gcd s = 1 ∧ s = natDegreeNeEval c b a d ∧ b ≠ 0 ∧ aeval ![(a / b : ℚ), d / b] Ψ = 0
def v665085 : Prop := (f.map (Int.castRingHom ℚ)).Separable ∧ f.natDegree ≤ 6 * n ^ 2 ∧ (∀ i, |f.coeff i| ≤ w123713 n) ∧
  ∀ x y : AlgebraicClosure ℚ, aeval ![x, y] Ψ = 0 → (aeval ![x, y] (pderiv 1 Ψ) = 0 ∨ ∃ i, natDegreeNeEval c 1 x y i = 0) →
    Polynomial.aeval x f = 0
def v296206 (a b d : ℤ) (L : Type) [Field L] [Algebra ℚ L] (x y : L) : Prop := IsCurveFunctionField ℚ L ∧ Transcendental ℚ x ∧
  ℚ⟮x, y⟯ = ⊤ ∧ aeval ![x, y] Ψ = 0 ∧ ∃ O ∈ pointsImpl ℚ L, ∃ E : Derivation ℚ L L, E x = 1 ∧ (∀ g ∈ O, E g ∈ O) ∧
    O.valuation (x - algebraMap ℚ L (a / b)) < 1 ∧ O.valuation (y - algebraMap ℚ L (d / b)) < 1
def v490912 (a : Fin 7) : ℕ := if a = 0 then 1 else (6 + (a : ℕ)) / a
def w133511 {L : Type} [Field L] [Algebra ℚ L] (x y : L) : Prop := ∃ (T : Finset (Valuation L Γ)) (dg : _ → ℕ)
  (cl : _ → Fin 4 × Fin 7), (∀ v, v ∈ T ↔ PlaceImpl ℚ v ∧ (∃ t, primrecSucc (v t) = 1) ∧ v (Polynomial.aeval x f) < 1) ∧
  (∀ v ∈ T, ((cl v).2 = 0 ∨ primrecSucc (v (natDegreeNeEval c 1 x y (cl v).1)) = (cl v).2) ∧ ∀ g : Fin (dg v + 1) → L, (∀ j, v (g j) ≤ 1) →
    ∃ q : Fin (dg v + 1) → ℚ, q ≠ 0 ∧ v (∑ j, q j • g j) < 1) ∧
  ∑ v ∈ T, dg v * (84 / v490912 (cl v).2) + 168 * Ψ.totalDegree < 84 * Ψ.totalDegree * f.natDegree
section
variable (k : Type) [Field k] (Q : k → Prop)
def up : MvPolynomial (Fin 2) k := Polynomial.aeval (X 0) f
def v364617 (P : MvPolynomial (Fin 2) k) : Prop := P.totalDegree ≤ w354734 n ∧ ∀ m, Q (P.coeff m)
def w112121 (P : MvPolynomial (Fin 2) k) : Prop := v364617 n k Q P ∧ ∃ r : Fin n → Polynomial k,
  (∀ j, v364617 n k Q (Polynomial.aeval (X 0) (r j))) ∧ map (Int.castRingHom k) Ψ ∣
    P ^ n + ∑ j, Polynomial.aeval (X 0) (r j) * P ^ (j : ℕ) * (up f k ^ (2 * n ^ 2)) ^ (n - j)
def v692232 : Prop := ∃ (π g h A U : MvPolynomial (Fin 2) k) (r : Polynomial k)
    (E : Fin 4 → Fin 7 → Fin 7 → MvPolynomial (Fin 2) k),
  let F := up f k; let φ := F ^ (2 * n ^ 2); let Z := fun P => map (Int.castRingHom k) Ψ ∣ P
  (∀ P ∈ [π, g, h], w112121 n Ψ f k Q P) ∧ (∀ i a j, w112121 n Ψ f k Q (E i a j)) ∧ v364617 n k Q A ∧ v364617 n k Q U ∧
  A.totalDegree + 2 * v258725 n < v258725 n * f.natDegree ∧ r.Monic ∧ v364617 n k Q (Polynomial.aeval (X 0) r) ∧
  Z (U * A - Polynomial.aeval (X 0) r) ∧ Z (π ^ n - F * g * φ ^ (n - 1)) ∧ Z (∑ i, ∑ a, E i a 0 - φ - F * h) ∧
  ∀ i a, (a ≠ 0 → Z (E i a 0 * natDegreeNeEval c 1 (X 0) (X 1) i * φ - π * E i a 1 - F * E i a 2 * φ) ∧
      Z (E i a 0 * π ^ (a : ℕ) - (natDegreeNeEval c 1 (X 0) (X 1) i * E i a 3 + F ^ 7 * E i a 4) * φ ^ (a : ℕ))) ∧
    Z ((E i a 0 * A - F ^ v258725 n * E i a 6) * φ ^ (v258725 n / v490912 a) - π ^ (v258725 n / v490912 a) * E i a 5)
end
def w065918 : Prop := ∀ m k (H : MvPolynomial (Fin 3) ℤ) (s : Fin 4 → ℤ), H ≠ 0 → H.IsHomogeneous k → v992012 m H →
  eval (Fin.init s) H = 0 → IsNondegenerateZeroSum s → Finset.univ.gcd s = 1 →
  ∃ Ψ c a b d, Frame ((m + 3) ^ 3) Ψ c s a b d
def v782116 : Prop := ∀ n Ψ c s a b d, Frame n Ψ c s a b d → ∃ f, v665085 n Ψ c f
def v374654 : Prop := ∀ n Ψ c f s a b d, Frame n Ψ c s a b d → v665085 n Ψ c f → w808530 f a b ≠ 0 →
  ∃ (L : Type) (_ : Field L) (_ : Algebra ℚ L) (x y : L), v296206 Ψ a b d L x y
def w822221 : Prop := ∀ n Ψ c s a b d (L : Type) [Field L] [Algebra ℚ L] (x y t z : L) (p : Polynomial ℚ),
  Frame n Ψ c s a b d → Odd (v925712 s) → v296206 Ψ a b d L x y → Squarefree p → p.natDegree = 3 → TranscendentalAevalCondition p t z →
  ¬ v804745 (natDegreeNeEval c 1 x y) fun _ => {e | e = 0 ∨ 7 ≤ e}
def v028199 : Prop := ∀ n Ψ c f s a b d (L : Type) [Field L] [Algebra ℚ L] (x y : L), Frame n Ψ c s a b d →
  Odd (v925712 s) → v665085 n Ψ c f → v296206 Ψ a b d L x y → w133511 Ψ c f x y
def w806347 : Prop := ∀ n Ψ c f s a b d (L : Type) [Field L] [Algebra ℚ L] (x y : L), Frame n Ψ c s a b d →
  v665085 n Ψ c f → v296206 Ψ a b d L x y → w133511 Ψ c f x y → v692232 n Ψ c f ℚ fun _ => True
def v472481 : Prop := ∀ G n Ψ c f s a b d, w830581 G → Frame n Ψ c s a b d → v665085 n Ψ c f →
  (v692232 n Ψ c f ℚ fun _ => True) → ∃ (F : Type) (_ : Field F) (_ : NumberField F),
    w769429 (w771071 G n) (w771071 G n) F ∧ v692232 n Ψ c f F fun q => logHeight₁ q ≤ w771071 G n
def w777685 : Prop := ∀ n (J : ℕ) Ψ c f s a b d (F : Type) [Field F] [NumberField F] (g a' b' : ℤ),
  Frame n Ψ c s a b d → v665085 n Ψ c f → w769429 J J F → (v692232 n Ψ c f F fun q => logHeight₁ q ≤ J) →
  a = g * a' → b = g * b' → IsCoprime a' b' → w808530 f a' b' ≠ 0 →
  max a'.natAbs b'.natAbs ≤ 2 ^ (J + w354734 n) ^ 3 ∨
    w856042 (w808530 f a' b').natAbs ^ v258725 n * max a'.natAbs b'.natAbs ^ (2 * v258725 n + 1) ≤
      v925712 s ^ v258725 n * 2 ^ (J + w354734 n) ^ 6 * max a'.natAbs b'.natAbs ^ (v258725 n * f.natDegree)
def v687229 : Prop := ∀ n Ψ c s a b d (g a' b' : ℤ), Frame n Ψ c s a b d → a = g * a' → b = g * b' →
  ∀ i, (s i).natAbs ≤ 2 ^ (3 * n + 2) * max a'.natAbs b'.natAbs
def w349912 : Prop := BaseConditionCondition → w068118 → w763275 → w822221
def w625959 : Prop := w216952 → BinaryPolynomialNatDegreeCondition → w822221 → v028199
def w893810 : Prop := ∀ e K G ρ, w015560 e K → w793295 ρ → w830581 G → w065918 → v782116 → v374654 →
  v028199 → w806347 → v472481 → w777685 → v687229 → v534810 e K G ρ
end Arithmetic.LevelSeven.DegreeBounds
end
end

/- P.M03121 · PolynomialValueRadicals.Count -/
section
noncomputable section
namespace Arithmetic.LevelSeven.Field
open Classical MvPolynomial Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven.DegreeBounds IntermediateField NumberField Height Module
open IsDedekindDomain TwoAdicEighthPowers
section w771794
def w302033 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F),
    (∃ H : MvPolynomial (Fin n) ℤ, H ≠ 0 ∧ v992012 (e g) H ∧ aeval x H = 0) ∨
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1),
        Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)
def ht {F : Type} [Field F] [NumberField F] (x : F) : ℝ := logHeight₁ x / finrank ℚ F
def v655071 {F : Type} [Field F] [NumberField F] (P : HeightOneSpectrum (𝓞 F) → Prop) : ℝ :=
  ∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : P v), Real.log (Ideal.absNorm v.asIdeal)
def w295008 (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : Polynomial ℤ, (f.map (Int.castRingHom ℚ)).Separable → ∀ H d n : ℕ, (∀ i, |f.coeff i| ≤ (H : ℤ)) →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F,
      Polynomial.aeval x (f.map (Int.castRingHom ℚ)) ≠ 0 →
      (((f.map (Int.castRingHom ℚ)).natDegree : ℝ) - 1 - 1 / ((n : ℝ) + 1)) * ht x ≤
        (v655071 fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨
          v.valuation F (Polynomial.aeval x (f.map (Int.castRingHom ℚ))) < 1) / finrank ℚ F +
        (A f.natDegree H d n : ℝ) * (1 + Real.log |(discr F : ℝ)|)
def w583472 : Prop := ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (i : F →+* M) (x : F),
  ht (i x) = ht x
def w342707 (G : ℕ → ℕ) : Prop := ∀ (m : ℕ) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E],
  finrank ℚ F * finrank ℚ E ≤ m → ∃ (M : Type) (_ : Field M) (_ : NumberField M) (_ : F →+* M) (_ : E →+* M),
    w769429 m (G m * (1 + Real.log |(discr F : ℝ)| + Real.log |(discr E : ℝ)|)) M
end w771794
def smallOrderWeight {F : Type} [Field F] [NumberField F] (s : Fin 4 → F) : ℝ := v655071 fun v : HeightOneSpectrum (𝓞 F) =>
  ∃ i j, (∀ k, v.valuation F (s k) ≤ v.valuation F (s j)) ∧ v.valuation F (s i / s j) < 1 ∧
    WithZero.exp (-7 : ℤ) < v.valuation F (s i / s j)
def bound (k n d : ℕ) (G G' : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ :=
  5 * k + d * (2 * v258725 n * ((Finset.range (6 * n ^ 2 + 1) ×ˢ Finset.range (d * w771071 G n + 1)).sup fun p =>
    A p.1 (w123713 n) p.2 (2 * v258725 n)) * (1 + G' (d * w771071 G n) * (1 + w771071 G n)) + (w771071 G n + w354734 n) ^ 7)
def v534810 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (G G' : ℕ → ℕ) (A : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), IsNondegenerateZeroSum s →
    (BoxCondition_2 fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨ logHeight s ≤ (2 * v258725 ((e 3 + 3) ^ 3) : ℕ) * smallOrderWeight s +
      bound (C 3 (finrank ℚ F)) ((e 3 + 3) ^ 3) (finrank ℚ F) G G' A * (1 + Real.log |(discr F : ℝ)|)
section
variable (n : ℕ) (Ψ : MvPolynomial (Fin 2) ℤ) (c : Fin 4 → Fin 3 → ℤ) (f : Polynomial ℤ) {k : Type} [Field k]
structure Frame (s : Fin 4 → k) (b x y : k) : Prop where
  size : v992012 n Ψ ∧ ∀ i j, (c i j).natAbs ≤ 2 ^ n
  w403806 : Irreducible (map (Int.castRingHom ℚ) Ψ)
  inf : (top Ψ).natDegree = Ψ.totalDegree ∧ (top Ψ).Separable ∧ ∀ i, IsCoprime (top Ψ) (natDegreeNeEval c 0 1 Polynomial.X i)
  sum : ∀ j, ∑ i, c i j = 0
  gEqInl : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = natDegreeNeEval c z x y
  point : IsNondegenerateZeroSum s ∧ (∀ i, s i = b * natDegreeNeEval c 1 x y i) ∧ aeval ![x, y] Ψ = 0
def v721114 : Prop := (f.map (Int.castRingHom ℚ)).Separable ∧ f.natDegree ≤ 6 * n ^ 2 ∧ ∀ i, |f.coeff i| ≤ w123713 n
variable (Φ : MvPolynomial (Fin 2) k) (Q : k → Prop)
def v665085 : Prop := ∀ x y : k, eval ![x, y] Φ = 0 → (eval ![x, y] (pderiv 1 Φ) = 0 ∨ ∃ i, natDegreeNeEval c 1 x y i = 0) →
  Polynomial.aeval x f = 0
structure v932501 (L : Type) [Field L] [Algebra k L] (x y : L) : Prop where
  w403806 : Irreducible Φ ∧ Φ.totalDegree ≤ n
  inf : ∀ t : Polynomial k, t = aeval ![1, Polynomial.X] (homogeneousComponent Φ.totalDegree Φ) →
    t.natDegree = Φ.totalDegree ∧ t.Separable ∧ ∀ i, IsCoprime t (natDegreeNeEval c 0 1 Polynomial.X i)
  gEqInl : ∀ v : Fin 4 → ℤ, ∑ i, v i = 0 → ∃ z x y, v = natDegreeNeEval c z x y
  cover : v721114 n f ∧ v665085 c f Φ
  field : IsCurveFunctionField k L ∧ Transcendental k x ∧ k⟮x, y⟯ = ⊤ ∧ aeval ![x, y] Φ = 0 ∧ IsNondegenerateZeroSum (natDegreeNeEval c 1 x y)
def w133511 {L : Type} [Field L] [Algebra k L] (x y : L) : Prop := ∃ (T : Finset (Valuation L Γ))
  (cl : _ → Fin 4 × Fin 7), (∀ v, v ∈ T ↔ PlaceImpl k v ∧ (∃ t, primrecSucc (v t) = 1) ∧ v (Polynomial.aeval x f) < 1) ∧
  (∀ v ∈ T, (cl v).2 = 0 ∨ primrecSucc (v (natDegreeNeEval c 1 x y (cl v).1)) = (cl v).2) ∧
  ∑ v ∈ T, 84 / v490912 (cl v).2 + 168 * Φ.totalDegree < 84 * Φ.totalDegree * f.natDegree
def w112121 (P : MvPolynomial (Fin 2) k) : Prop := v364617 n k Q P ∧ ∃ r : Fin n → Polynomial k,
  (∀ j, v364617 n k Q (Polynomial.aeval (X 0) (r j))) ∧
    Φ ∣ P ^ n + ∑ j, Polynomial.aeval (X 0) (r j) * P ^ (j : ℕ) * (up f k ^ (2 * n ^ 2)) ^ (n - j)
def v692232 : Prop := ∃ (π g h A U : MvPolynomial (Fin 2) k) (r : Polynomial k)
    (E : Fin 4 → Fin 7 → Fin 7 → MvPolynomial (Fin 2) k),
  let F := up f k; let φ := F ^ (2 * n ^ 2); let Z := fun P => Φ ∣ P
  (∀ P ∈ [π, g, h], w112121 n f Φ Q P) ∧ (∀ i a j, w112121 n f Φ Q (E i a j)) ∧ v364617 n k Q A ∧ v364617 n k Q U ∧
  A.totalDegree + 2 * v258725 n < v258725 n * f.natDegree ∧ r.Monic ∧ v364617 n k Q (Polynomial.aeval (X 0) r) ∧
  Z (U * A - Polynomial.aeval (X 0) r) ∧ Z (π ^ n - F * g * φ ^ (n - 1)) ∧ Z (∑ i, ∑ a, E i a 0 - φ - F * h) ∧
  ∀ i a, (a ≠ 0 → Z (E i a 0 * natDegreeNeEval c 1 (X 0) (X 1) i * φ - π * E i a 1 - F * E i a 2 * φ) ∧
      Z (E i a 0 * π ^ (a : ℕ) - (natDegreeNeEval c 1 (X 0) (X 1) i * E i a 3 + F ^ 7 * E i a 4) * φ ^ (a : ℕ))) ∧
    Z ((E i a 0 * A - F ^ v258725 n * E i a 6) * φ ^ (v258725 n / v490912 a) - π ^ (v258725 n / v490912 a) * E i a 5)
def w015133 (P : MvPolynomial (Fin 2) k → Prop) : Prop := ∃ r ≤ n, ∃ Φ : Fin r → MvPolynomial (Fin 2) k,
  ∏ j, Φ j = map (Int.castRingHom k) Ψ ∧ ∀ j, P (Φ j)
end
def w461013 (P : ∀ {F : Type} [Field F] [NumberField F], ℕ → MvPolynomial (Fin 2) ℤ → (Fin 4 → Fin 3 → ℤ) →
    (Fin 4 → F) → F → F → Prop) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] n Ψ c (s : Fin 4 → F) b x y, Frame n Ψ c s b x y → P n Ψ c s x y
def w932892 : Prop := ∀ e C, w302033 e C → ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), IsNondegenerateZeroSum s →
  (∃ H : MvPolynomial (Fin 2) ℤ, H ≠ 0 ∧ v992012 (e 3) H ∧ aeval ![s 1 / s 0, s 2 / s 0] H = 0) ∨
    logHeight s ≤ 5 * smallOrderWeight s + 5 * C 3 (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) + finrank ℚ F * 20
def w065918 : Prop := ∀ (F : Type) [Field F] [NumberField F] m (H : MvPolynomial (Fin 2) ℤ) (s : Fin 4 → F), H ≠ 0 →
  v992012 m H → aeval ![s 1 / s 0, s 2 / s 0] H = 0 → IsNondegenerateZeroSum s → ∃ Ψ c b x y, Frame ((m + 3) ^ 3) Ψ c s b x y
def v782116 : Prop := w461013 fun n Ψ c _ _ _ => ∃ f, v721114 n f ∧ v665085 c f (map (Int.castRingHom ℂ) Ψ)
def v265048 : Prop := w461013 fun n Ψ c _ _ _ => ∀ f, v721114 n f → v665085 c f (map (Int.castRingHom ℂ) Ψ) →
  w015133 n Ψ fun Φ : MvPolynomial (Fin 2) ℂ => ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L) (x y : L), v932501 n c f Φ L x y
def v028199 : Prop := ∀ n c f (Φ : MvPolynomial (Fin 2) ℂ) (L : Type) [Field L] [Algebra ℂ L] (x y : L),
  v932501 n c f Φ L x y → w133511 c f Φ x y ∨ BoxCondition_2 fun i => algebraMap L (AlgebraicClosure L) (natDegreeNeEval c 1 x y i)
def w806347 : Prop := ∀ n c f (Φ : MvPolynomial (Fin 2) ℂ) (L : Type) [Field L] [Algebra ℂ L] (x y : L),
  v932501 n c f Φ L x y → w133511 c f Φ x y → v692232 n c f Φ fun _ => True
def w733592 : Prop := w461013 fun {F} _ _ _ Ψ c s _ _ => ∀ (L : Type) [Field L] [CharZero L] (x y : L),
  Transcendental ℚ x → aeval ![x, y] Ψ = 0 → BoxCondition_2 (natDegreeNeEval c 1 x y) → BoxCondition_2 fun i => algebraMap F (AlgebraicClosure F) (s i)
def v472481 : Prop := w461013 fun n Ψ c _ _ _ => ∀ G f, w830581 G → v721114 n f →
  (w015133 n Ψ fun Φ : MvPolynomial (Fin 2) ℂ => v692232 n c f Φ fun _ => True) →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E), w769429 (w771071 G n) (w771071 G n) E ∧
    w015133 n Ψ fun Φ : MvPolynomial (Fin 2) E => v692232 n c f Φ fun q => logHeight₁ q ≤ w771071 G n
def SupportMonomialCondition : Prop := ∀ n c f (E M : Type) [Field E] [Field M] (i : E →+* M) Φ (Q : E → Prop) (Q' : M → Prop),
  (∀ q, Q q → Q' (i q)) → v692232 n c f Φ Q → v692232 n c f (map i Φ) Q'
def w766825 : Prop := ∀ (F M : Type) [Field F] [NumberField F] [Field M] [NumberField M] (i : F →+* M) (s : Fin 4 → F),
  (∀ k, s k ≠ 0) → smallOrderWeight (i ∘ s) / finrank ℚ M ≤ smallOrderWeight s / finrank ℚ F
def w777685 : Prop := w461013 fun {F} _ _ n _ c s x y => ∀ (J : ℕ) f Φ, v721114 n f → eval ![x, y] Φ = 0 →
  (v692232 n c f Φ fun q => ht q ≤ J) → Polynomial.aeval x f ≠ 0 → ht x ≤ (J + w354734 n) ^ 3 ∨
    v258725 n * (v655071 fun v : HeightOneSpectrum (𝓞 F) => 1 < v.valuation F x ∨
        v.valuation F (Polynomial.aeval x f) < 1) / finrank ℚ F + (v258725 n + 1) * ht x ≤
      v258725 n * smallOrderWeight s / finrank ℚ F + (J + w354734 n) ^ 6 + v258725 n * f.natDegree * ht x
def v687229 : Prop := w461013 fun {F} _ _ n _ _ s x _ => logHeight s ≤ logHeight₁ x + finrank ℚ F * (3 * n + 2) ∧
  ∀ f, v721114 n f → Polynomial.aeval x f = 0 → ht x ≤ w354734 n
def w625959 : Prop := w216952 → BinaryPolynomialNatDegreeCondition → FourTermFunctionFields.w598138 → v028199
def w893810 : Prop := ∀ e C G G' A, w302033 e C → w295008 A → w830581 G → w342707 G' → w583472 → w932892 → w065918 →
  v782116 → v265048 → v028199 → w806347 → w733592 → v472481 → SupportMonomialCondition → w766825 → w777685 → v687229 → v534810 e C G G' A
end Arithmetic.LevelSeven.Field
end
end

/- P.M44674 · PolynomialValueRadicals.NumberFieldBasisCondition -/
section
noncomputable section
namespace Arithmetic.LevelSeven.Field
open NumberField IsDedekindDomain TwoAdicEighthPowers
def w177257 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (c : Fin 4 → F),
  S.Finite → {s : Fin 4 → F | IsNondegenerateZeroSum s ∧ ∃ (x : Fin 4 → F) (n : Fin 4 → ℕ), (∃ i, n i ≠ 8) ∧
    (∀ i, 7 ≤ n i ∧ s i = c i * x i ^ n i / (c 0 * x 0 ^ n 0)) ∧
    ∀ v ∉ S, (Finset.univ.sup fun i => v.valuation F (x i)) = 1}.Finite
def w335546 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (i : Fin 4),
  S.Finite → {s : Fin 4 → F | s 0 = 1 ∧ IsNondegenerateZeroSum s ∧ (BoxCondition_2 fun j => algebraMap F (AlgebraicClosure F) (s j)) ∧
    ∀ v ∉ S, v.valuation F (s i) ≠ WithZero.exp (-8 : ℤ) * Finset.univ.sup fun j => v.valuation F (s j)}.Finite
def w311907 : Prop := ∀ A, w295008 A → w335546
def w549503 : Prop := ∀ e C G G' A, v534810 e C G G' A → w335546 → w177257
end Arithmetic.LevelSeven.Field
end
end

/- P.M20795 · PlaneOcticHeights.FermatSurfaceStatements -/
section
noncomputable section
namespace Arithmetic.PlaneOctic
open NumberField IsDedekindDomain Height Module Arithmetic.LevelSeven Arithmetic.LevelSeven.Field Arithmetic.PadicValuationGraphs
section w738162
variable {R : Type} [CommRing R]
def w324735 (m p t : R) : R :=
  m ^ 4 - p * t * (5248 * m ^ 2 + 81920 * m * (p + t) + 262144 * (p ^ 2 + t ^ 2) + 192512 * p * t)
def w016495 (u : Fin 4 → R) : R := w324735 ((u 0 - u 1) ^ 2 - 4 * (u 2 * u 3)) (u 0 * u 1) (u 2 * u 3)
def v137121 (j : Fin 3) : Equiv.Perm (Fin 4) := Equiv.swap 1 j.succ
def w978455 (u : Fin 4 → R) : Prop := ∃ j, w016495 (u ∘ v137121 j) = 0
variable (R) in
def w686491 : Set (R × R) := {P | P.2 ^ 2 = P.1 ^ 3 + P.1 + 2}
def v477196 (P : R × R) : Fin 4 → R :=
  ![(P.1 ^ 2 + 3 - 2 * P.2) ^ 2, (P.1 ^ 2 + 3 + 2 * P.2) ^ 2, -2 * (P.1 + 1) ^ 4, -32]
end w738162
def w446596 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (u : Fin 4 → K),
  (∑ i, u i = 0 ∧ w016495 u = 0) ↔ ∃ c : K, u = c • ![1, 1, -2, 0] ∨ ∃ P ∈ w686491 K, u = c • v477196 P
def v405209 : Prop := ∃ d : Polynomial ℚ, d ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (F : Subfield K),
  ∀ P ∈ w686491 K, Polynomial.aeval P.1 d ≠ 0 → (∀ i, v477196 P i ∈ F) → P.1 ∈ F ∧ P.2 ∈ F
def w603879 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K],
  Irreducible (w016495 ![.X 0, .X 1, .X 2, -(.X 0 + .X 1 + .X 2)] : MvPolynomial (Fin 3) K) ∧
    Function.Injective fun j => {u : Fin 4 → K | ∑ i, u i = 0 ∧ w016495 (u ∘ v137121 j) = 0}
def FullImpl {F : Type} [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))) (a : Fin 4 → F) : Prop :=
  ∀ v ∉ S, ∀ k, (∀ j, v.valuation F (a j) ≤ v.valuation F (a k)) →
    ∀ i, v.valuation F (a i / a k) = 1 ∨ v.valuation F (a i / a k) ≤ WithZero.exp (-7 : ℤ)
def v605873 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))), S.Finite →
  ∀ a : Fin 4 → F, IsNondegenerateZeroSum a → FullImpl S a → w978455 a ∨
    logHeight a ≤ ack 13 28 * v655071 (· ∈ S) + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)
def w944804 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Set (HeightOneSpectrum (𝓞 F))), S.Finite →
  (∀ v ∉ S, v.valuation F 2 = 1) → ({a : Fin 4 → F | a 0 = 1 ∧ IsNondegenerateZeroSum a ∧ FullImpl S a}.Infinite ↔ (w686491 F).Infinite)
def NumberFieldHeightOneSpectrum_29 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∃ v : HeightOneSpectrum (𝓞 F), v.valuation F 2 = WithZero.exp (-1 : ℤ)) →
    {P : Projectivization F (Fin 4 → F) | P.rep 0 ^ 8 + P.rep 1 ^ 8 = P.rep 2 ^ 8 + P.rep 3 ^ 8 ∧
      P.rep 0 ^ 8 + P.rep 1 ^ 8 ≠ 0 ∧ P.rep 0 ^ 8 ≠ P.rep 2 ^ 8 ∧ P.rep 0 ^ 8 ≠ P.rep 3 ^ 8}.Finite
def HeightLe {F : Type} [Field F] [NumberField F] (n N : ℕ) (c x : Fin 4 → F) : Prop :=
  N * logHeight x ≤ logHeight c⁻¹ + (ack 13 28 * (v655071 fun v : HeightOneSpectrum (𝓞 F) =>
    ∃ i, v.valuation F (c i) ≠ 1) + ack 13 (finrank ℚ F + n) * (1 + Real.log |(discr F : ℝ)|))
def OffLines : Prop := ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 7 ≤ N → N ≠ 8 → ∀ c x : Fin 4 → F,
  (∀ i, c i ≠ 0) → ∑ i, c i * x i ^ N = 0 → (∀ i j, i ≠ j → c i * x i ^ N + c j * x j ^ N ≠ 0) → HeightLe 29 N c x
section Curves
variable (k : Type) [Field k]
def w345138 {L : Type} [Field L] [Algebra k L] (a : Fin 4 → L) : Prop := ∃ i j, Transcendental k (a i / a j)
def v439092 {L : Type} [Field L] [Algebra k L] (a : Fin 4 → L) : Set (Fin 4 → k) :=
  {x | ∀ (n : ℕ) (G : MvPolynomial (Fin 4) k), G.IsHomogeneous n → MvPolynomial.aeval a G = 0 →
    MvPolynomial.eval x G = 0}
def w063157 (N : ℕ) : Set (Set (Fin 4 → k)) := {C | ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (a : Fin 4 → L),
  IsCurveFunctionField k L ∧ functionFieldGenus k L ≤ 1 ∧ w345138 k a ∧ ∑ i, a i ^ N = 0 ∧ C = v439092 k a}
variable {k} in
def w124057 {L : Type} [Field L] [Algebra k L] (ζ η : k) (y : Fin 4 → L) : Prop := y 0 = ζ • y 1 ∧ y 2 = η • y 3
variable {k} in
def w479730 {L : Type} [Field L] [Algebra k L] (δ β γ : k) (y : Fin 4 → L) : Prop :=
  δ • y 0 ^ 2 - γ ^ 2 • y 1 ^ 2 = (δ * β) • (y 2 * y 3) ∧ δ • y 2 ^ 2 + β ^ 2 • y 3 ^ 2 = (δ * γ) • (y 0 * y 1)
def v094498 (N : ℕ) : Set (Set (Fin 4 → k)) :=
  {C | ∃ (j : Fin 3) (ζ η : k), ζ ^ N = -1 ∧ η ^ N = -1 ∧ C = {x | w124057 ζ η (x ∘ v137121 j)}}
def w018971 : Set (Set (Fin 4 → k)) :=
  {C | ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧ C = {x | w479730 δ β γ (x ∘ v137121 j)}}
end Curves
def CharZeroIsAlgClosedCondition_33 : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (N : ℕ), 7 ≤ N →
  w063157 k N = if N = 8 then v094498 k N ∪ w018971 k else v094498 k N
def w624524 : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k],
  (∀ N, 0 < N → (v094498 k N).ncard = 3 * N ^ 2) ∧ (w018971 k).ncard = 384 ∧ Disjoint (v094498 k 8) (w018971 k)
end Arithmetic.PlaneOctic
end
end

/- P.M85440 · PlaneOcticHeights.ArithmeticCondition -/
section
noncomputable section
namespace Arithmetic.PlaneOctic
open NumberField IsDedekindDomain Height Module Arithmetic.LevelSeven Arithmetic.LevelSeven.Field Arithmetic.PadicValuationGraphs Arithmetic.TwoAdicEighthPowers
def w487288 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), IsNondegenerateZeroSum s →
  (BoxCondition_2 fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨
    logHeight s ≤ ack 13 28 * smallOrderWeight s + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)
def NonzeroBound : Prop := ∀ (F : Type) [Field F] [NumberField F] (N : ℕ), 7 ≤ N → N ≠ 8 → ∀ c x : Fin 4 → F,
  (IsNondegenerateZeroSum fun i => c i * x i ^ N) → HeightLe 28 N c x
def SubmoduleCondition : Prop := ∀ (k L : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L], IsCurveFunctionField k L →
  functionFieldGenus k L ≤ 1 → SquarefreeNatDegreeCondition k L
def w189391 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L], IsCurveFunctionField k L →
  FiniteDimensional k (regularDifferentials k L)
def w014167 : Prop := ∀ (K : Type) [Field K] (u : Fin 4 → K), BoxCondition_2 u → w978455 u
def w465779 : Prop := ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (u : Fin 4 → K), ∑ i, u i = 0 →
  w978455 u → BoxCondition_2 u
def w565876 : Prop := w446596 → w465779
def v633830 : Prop := ∀ (F : Type) [Field F] [CharZero F],
  {u : Fin 4 → F | u 3 = -32 ∧ ∑ i, u i = 0 ∧ w016495 u = 0 ∧ u ∉ v477196 '' w686491 F}.Finite
def w631774 : Prop := w446596 → v405209 → v633830
def w603119 : Prop := w487288 → w014167 → v605873
def w211238 : Prop := v605873 → v633830 → w944804
def ArithmeticCondition_280 : Prop := v605873 → v633830 → NumberFieldHeightOneSpectrum_29
def RemoveZeroCoordinates : Prop := NonzeroBound → OffLines
def v748001 : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (f : Polynomial k), Squarefree f →
  0 < f.natDegree → ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (t y : L), IsCurveFunctionField k L ∧ TranscendentalAevalCondition f t y
def w030404 : Prop := w446596 → v748001 → w603879
def w062329 (k : Type) [Field k] : Prop := ∀ (L : Type) [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L), 7 ≤ N →
  IsCurveFunctionField k L → functionFieldGenus k L ≤ 1 → w345138 k a → (IsNondegenerateZeroSum fun i => a i ^ N) → w978455 fun i => a i ^ N
def w001466 : Prop := FourTermFunctionFields.w598138 → w014167 → w062329 ℂ
def w042021 : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k], w062329 k
def w424799 : Prop := SubmoduleCondition → CharZeroTrdegCondition → v748001 → w062329 ℂ → w042021
def w060531 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (P : L × L) (τ : L) (c : k)
  (m n : ℕ), IsCurveFunctionField k L → P ∈ w686491 L → Transcendental k P.1 → c ≠ 0 → 0 < m → 2 * m < n →
    τ ^ n = c • (P.1 + 1) ^ m → 2 ≤ functionFieldGenus k L
def w760080 : Prop := w189391 → w060531
def w258757 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [Field L] [Algebra k L] (N : ℕ) (a : Fin 4 → L), 7 ≤ N →
  IsCurveFunctionField k L → functionFieldGenus k L ≤ 1 → w345138 k a → ∑ i, a i ^ N = 0 → (w978455 fun i => a i ^ N) →
    N = 8 ∧ ∀ i j, i ≠ j → Transcendental k (a i / a j)
def w500461 : Prop := w446596 → v405209 → w060531 → w258757
def v645707 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L] (a : Fin 4 → L),
  (BoxCondition_2 fun i => algebraMap L (AlgebraicClosure L) (a i ^ 8)) →
    ∃ (j : Fin 3) (δ β γ : k), δ ^ 2 = -2 ∧ β ^ 8 = 4 ∧ γ ^ 8 = 4 ∧ w479730 δ β γ (a ∘ v137121 j)
def w268449 : Prop := ∀ (k L : Type) [Field k] [Field L] [Algebra k L] (ζ η : k) (a : Fin 4 → L),
  w345138 k a → w124057 ζ η a → v439092 k a = {x | w124057 ζ η x}
def w979801 : Prop := ∀ (k L : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field L] [Algebra k L] (δ β γ : k)
  (a : Fin 4 → L), δ ^ 2 = -2 → β ^ 8 = 4 → γ ^ 8 = 4 → w345138 k a → w479730 δ β γ a →
    v439092 k a = {x | w479730 δ β γ x}
def w863305 : Prop := ∀ (k : Type) [Field k] [CharZero k] [IsAlgClosed k] (δ β γ : k), δ ^ 2 = -2 → β ^ 8 = 4 →
  γ ^ 8 = 4 → ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (a : Fin 4 → L), IsCurveFunctionField k L ∧ functionFieldGenus k L = 1 ∧
    w345138 k a ∧ w479730 δ β γ a ∧ ∑ i, a i ^ 8 = 0
def w798144 : Prop := CharZeroTrdegCondition → v748001 → w863305
def ArithmeticCondition_168 : Prop := w042021 → w258757 → w465779 → v645707 → w268449 → w979801 → w863305 → CharZeroIsAlgClosedCondition_33
end Arithmetic.PlaneOctic
end
end

/- P.M03032 · PolynomialValueRadicals.SmoothCondition -/
section
noncomputable section
namespace Arithmetic.LevelSeven.DegreeBounds
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs
def w301767 (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ s : Fin 4 → ℤ, IsNondegenerateZeroSum s → Finset.univ.gcd s = 1 →
  ∀ i, (s i).natAbs ≤ bound (K 3) ((e 3 + 3) ^ 3) G ρ * v925712 s ^ (2 * v258725 ((e 3 + 3) ^ 3))
def w035562 (e K G : ℕ → ℕ) (ρ : ℕ → ℕ → ℕ → ℕ) : Prop := ∀ (c x : Fin 4 → ℤ) (k : Fin 4 → ℕ),
  (∀ i, 7 ≤ k i) → IsNondegenerateZeroSum (fun i => c i * x i ^ k i) → Finset.univ.gcd x = 1 → ∀ i, (x i ^ k i).natAbs ≤
    bound (K 3) ((e 3 + 3) ^ 3) G ρ * (∏ i, c i).natAbs ^ (2 * v258725 ((e 3 + 3) ^ 3) + 1)
def w737251 : Prop := ∀ (R : Type) [Field R] [CharZero R] (u : Fin 4 → ℚ), IsNondegenerateZeroSum u →
  ¬ TwoAdicEighthPowers.BoxCondition_2 fun i => (u i : R)
def v748001 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (D : Derivation K F F) (u : Fin 4 → F) (v : Valuation F Γ), IsCurveFunctionField K F → PairSpaceCondition D → (∀ i, u i ≠ 0) → u 0 = 1 →
  w985607 K u (fun _ e => 8 ∣ e) → PlaceImpl K v → (∃ t, primrecSucc (v t) ≠ 0) →
  ∃ (L : Type) (_ : Field L) (_ : Algebra K L) (j : F →ₐ[K] L) (a : Fin 4 → L), IsCurveFunctionField K L ∧ functionFieldGenus K L ≤ 1 ∧
    (∀ i, a i ^ 8 = j (u i)) ∧ ∃ O ∈ pointsImpl K L, ∀ g, j g ∈ O ↔ v g ≤ 1
def w726305 : Prop := ∀ n Ψ c s a b d (L : Type) [Field L] [Algebra ℚ L] (x y t z : L) (p : Polynomial ℚ),
  Frame n Ψ c s a b d → v296206 Ψ a b d L x y → Squarefree p → p.natDegree = 3 → TranscendentalAevalCondition p t z →
  ¬ v804745 (natDegreeNeEval c 1 x y) fun _ => {e | e = 0 ∨ 7 ≤ e}
def w621101 : Prop := ∀ n Ψ c f s a b d (L : Type) [Field L] [Algebra ℚ L] (x y : L), Frame n Ψ c s a b d →
  v665085 n Ψ c f → v296206 Ψ a b d L x y → w133511 Ψ c f x y
def w015711 : Prop := PrimePadicAlgClCondition → ModelInProof → OverValuationConditionCondition → OverMaxConditionCondition_2 → OverMaxConditionCondition → OverBaseConditionCondition → w822221 → w303228 → v748001 →
  BinaryPolynomialNatDegreeCondition → TwoAdicEighthPowers.PadicAlgClCharZeroCondition → FourTermEighthPowers.FrameGenusCondition → FourTermEighthPowers.CharZeroDerivationCondition_12 → TwoAdicEighthPowers.ForAllDataBoxConditionCondition → w737251 → w726305
def w036594 : Prop := w216952 → BinaryPolynomialNatDegreeCondition → w726305 → w621101
def w489413 : Prop := ∀ e K G ρ, w015560 e K → w793295 ρ → w830581 G → w065918 → v782116 → v374654 →
  w621101 → w806347 → v472481 → w777685 → v687229 → w301767 e K G ρ ∧ w035562 e K G ρ
end Arithmetic.LevelSeven.DegreeBounds
end
end

/- P.M73788 · DirectionalValuations.ArithmeticLevelSevenCondition -/
section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers
def w448512 {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ) (δ q : F → F)
    (u : Fin 4 → F) (k : Fin 4) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 4)) (E : F), σ 0 = k ∧ GamEquivCondition D w δ q (u ∘ σ) E ∧ isUnitIffEval w (u ∘ σ) E = dEqAdd D w δ u
def w833231 : Prop := Loc → Val fun D u w δ q => w (u 0) < maxCoordinateValuation w u → w (u 1) < maxCoordinateValuation w u → w448512 D w δ q u 0 →
  (pp D w u 0 1 * pp D w u 1 3) ^ 7 = dEqAdd D w δ u
def w876747 : Prop := Loc → Val fun D u w δ q => pairedWronskianRatio D w u < maxWronskianRatio D w u → w (u 0) = maxCoordinateValuation w u → w448512 D w δ q u 0 →
  w448512 D w δ q u 1
def w914093 : Prop := Loc → Val fun D u w δ q => ¬ NonnegativeMaxNonnegativeCondition D w u → w448512 D w δ q u 0 → w448512 D w δ q u 1 →
  ¬ w448512 D w δ q u 2 → ¬ w448512 D w δ q u 3 → w (u 0) = maxCoordinateValuation w u ∧ w (u 1) = maxCoordinateValuation w u ∧
    (w (u 2) = maxCoordinateValuation w u → w (u 3) = maxCoordinateValuation w u → w (subringIdentity D (u 0 / u 1)) < w (subringIdentity D (u 0 / u 3)))
def w294410 : Prop := w775528 fun D u => ∀ w, pairedWronskianRatio D w u < maxWronskianRatio D w u → w (u 0 + u 1) < maxCoordinateValuation w u ∧
  ((∀ i, w (u i) = maxCoordinateValuation w u) → w (subringIdentity D (u 0 / u 1)) < w (subringIdentity D (u 0 / u 3)))
def ArithmeticLevelSevenCondition_2 : Prop := w833231 → w876747 → w914093 → w294410 → w183809
end Arithmetic.LevelSeven
end

/- P.M31026 · FourTermFunctionFields.ArithmeticCondition2 -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
def w367251 : Prop := SubmonoidEndCondition fun {_ _} _ _ _ {D} u {_} C => (∃ x, ¬ NonnegativeMaxNonnegativeCondition D (C.S x).finsuppStrictBound u) →
  (∀ x d m i, (C.S x).w d (u m) < maxCoordinateValuation ((C.S x).w d) u → i ≠ m → (C.S x).w d (u i) = maxCoordinateValuation ((C.S x).w d) u) ∧
  ∃ L, L ≠ 0 ∧ primrecSucc L = 0 ∧ ∀ x, (∀ i, (C.S x).finsuppStrictBound (u i) = maxCoordinateValuation (C.S x).finsuppStrictBound u) →
    (∀ i j, i ≠ j → (C.S x).finsuppStrictBound (subringIdentity D (u i / u j)) = L) ∧ (C.S x).finsuppStrictBound (gam D u) ≤ (C.S x).finsuppStrictBound 2 * L ∧
    ∀ d i j k, i ≠ j → i ≠ k → j ≠ k →
      (C.S x).finsuppStrictBound (natDegreeIdentity D ((C.S x).δ d) (C.q x d) (-u i / u k) (-u j / u k)) < L ^ 2
def w315993 : Prop := w775528 fun {K F} _ _ _ D u => IsCurveFunctionField K F → w985607 K u (fun _ e => e = 0 ∨ 7 ≤ e) → ∀ k : K,
  ∃ T₀ : Set F, T₀.Finite ∧
  ∀ B T (C : ValuationEvalCondition D B T) L Θ, w257818 D u ⊆ B → (∀ δ q, v013067 D δ u ⊆ T δ q ∧ T₀ ⊆ T δ q) →
    (∀ x, w582286 u (C.S x) L Θ ∧ w594461 u (C.S x) L Θ) →
    (∃ x d v, PlacePrimrecSuccCondition_2 (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d v ∧ v (u 0) < maxCoordinateValuation v u ∧
      (v (u 2) = v (u 3) → v (subringIdentity D (u 2 / u 3) - algebraMap K F k) < 1)) →
    (∀ x d v, PlacePrimrecSuccCondition_2 (C.S x) (C.q x d) (T ((C.S x).δ d) (C.q x d)) d v → ∀ i, valuationIdentity v u i = 0 ∨ valuationIdentity v u i = 8) ∨
      ∀ x, w526652 u (C.S x) Θ ∧ ∀ d, (∃ e', C.Edge ⟨x, d⟩ e') ∨ w026054 u (C.S x) Θ d
def w081144 : Prop := placeMax → w200138 → w367251
def w631531 : Prop := w938812 → w315993
end Arithmetic.FourTermFunctionFields
end
end

/- P.M13148 · FourTermFunctionFields.PadicAlgCl9Fin -/
section
noncomputable section
namespace Arithmetic.FourTermFunctionFields
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Arithmetic.LevelSeven
open Equiv
namespace w685646
open Polynomial IntermediateField
theorem fin {K F : Type} [Field K] [Field F] [Algebra K F] {D : Derivation K F F}
    {α : K} {x y : F} (h : NumberFieldSmoothCurveCondition_2 D α x y) : FiniteDimensional K⟮x⟯ F := by
  let L := K⟮x⟯
  have hx : x ∈ L := IntermediateField.mem_adjoin_simple_self K x
  let w229205 : L := ⟨x, hx⟩
  let P : L[X] := X ^ 2 + C (algebraMap K L α * w229205 + 1) * X - C (w229205 ^ 3)
  have hP : P.Monic := by
    simp only [P]
    monicity!
  have hy : IsIntegral L y := by
    refine ⟨P, hP, ?_⟩
    simp only [P, eval₂_sub, eval₂_add, eval₂_mul, eval₂_C, eval₂_X,
      eval₂_pow]
    have e1 : algebraMap L F w229205 = x := rfl
    have e2 : algebraMap L F (algebraMap K L α) = algebraMap K F α := rfl
    simp only [map_add, map_mul, map_pow, map_one, e1, e2]
    linear_combination h.eq
  have htop : L⟮y⟯ = ⊤ := by
    rw [← IntermediateField.restrictScalars_eq_top_iff (K := K),
      IntermediateField.adjoin_simple_adjoin_simple]
    exact h.gen
  have := IntermediateField.adjoin.finiteDimensional hy
  rw [htop] at this
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
theorem aevalEqAlgebraMap {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
    {D : Derivation K F F} {α : K} {x y : F} (h : NumberFieldSmoothCurveCondition_2 D α x y) : IsCurveFunctionField K F := by
  refine ⟨⟨x, h.free, fin h⟩, fun z hz => ?_⟩
  have hi : IsIntegral K z := hz.isIntegral
  have h1 : (minpoly K z).natDegree = 1 := by
    have := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi)
    exact natDegree_eq_of_degree_eq_some this
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp h1
  exact ⟨c, hc⟩
end w685646
theorem w685646 : w222185 := by
  intro w610815 w849866 w035643 w864562 w976806 w915272 p _ k L _ _ _ _ e f t y hp3 hsq w795580 w065700
  obtain ⟨F, w768789, iA, D, j, κ, E, ⟨α, x, y', hT, hD⟩, hj, hκ, hDE, w618899⟩ :=
    w849866 p k L e f t y hp3 hsq w795580 w065700
  refine ⟨F, w768789, iA, D, j, κ, E, fun hp2 => ?_, hj, hκ, hDE, w618899⟩
  have w353514 : α ^ 3 ≠ 27 := by
    rcases hT with ⟨_, h2⟩ | h1
    · intro h0
      rw [h0, sub_self, norm_zero] at h2
      exact zero_ne_one h2
    · intro h0
      have hn : ‖α‖ ^ 3 ≤ 1 := by
        rw [← norm_pow, h0]
        exact_mod_cast IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) 27
      have : 1 < ‖α‖ ^ 3 := one_lt_pow₀ h1 (by norm_num)
      linarith
  have w948087 : PairSpaceCondition D := w035643 p F D α x y' hD w353514
  have hC : IsCurveFunctionField (PadicAlgCl p) F := w685646.aevalEqAlgebraMap hD
  obtain ⟨l, hl⟩ := w610815 p
  obtain ⟨A, hA⟩ : ∃ A : GenIndexLocRedData l D, A.AtTopMeasureCondition := by
    rcases hT with ⟨h1, h2⟩ | h1
    · exact w864562 p F D l α x y' hl hD h1 h2
    · exact w976806 p F D l α x y' hl hD h1
  exact ⟨w948087, hC, w915272 p F D hp2 l A hA w948087⟩
end Arithmetic.FourTermFunctionFields
end
end

/- P.M78037 · FourTermFunctionFields.NonemptyIffNeEmpty -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Classical Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs Equiv
theorem w278134 : w196558 := by
  intro hP hL hA hT h0 h1 K F _ _ _ _ _ D u hs hu B hB C
  obtain ⟨⟨I, hI⟩, w157548⟩ := hP K F D u hs hu B hB C
  have hI0 : I = ∅ := by
    by_contra w713276
    obtain ⟨σ, x, hm, hlt, w574403⟩ :=
      hL K F D u hs hu B hB C I (Set.nonempty_iff_ne_empty.2 w713276) hI
    rcases w574403 with rfl | rfl
    · exact hA K F D u hs hu B hB C hI σ x hm hlt
    · exact hT K F D u hs hu B hB C σ x hI hm hlt
  subst hI0
  refine ⟨hI, ?_⟩
  rcases w157548 with hd | hq
  · have w718974 : w731249 (fun _ => 7) := by
      refine ⟨fun _ => ⟨3, rfl⟩, ?_, fun σ => Or.inl ?_⟩
      · simp
        norm_num
      · simp [Nat.lcm_self]
        norm_num
    by_cases hz : ∃ x, ¬ NonnegativeMaxNonnegativeCondition D (C.S x).finsuppStrictBound u
    · exact absurd hd (h0 K F D u hs hu B hB C hI hz _ w718974)
    · push Not at hz
      exact absurd hd (h1 K F D u hs hu B hB C hI hz _ w718974)
  · exact hq
end Arithmetic.LevelSeven
end
end
