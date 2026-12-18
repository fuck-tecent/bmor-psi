import Conjectures.Goldbach.AlreadFourTerm.Abc.WittCoordinates
import Mathlib


/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M56484 -/
section
noncomputable section
namespace Arithmetic
open APF APF.PPM.WCP MvPolynomial
open NumberField in
def WittEvaluationBound (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → Q * (1 + Real.log |(discr F : ℝ)|) ≤ J →
    (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5) →
    (∀ i, (ρ i).totalDegree ≤ k ∧ (∀ a, Q * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧ eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ intHt (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (intHt (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → intHt M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResGeo.PFC p))) ∧
      ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (ResGeo.PFC p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2)) 
          (fun l => aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (l, q.2)) (ρ q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, grpOver p _ _ (X (u j, i))) ^ g j) s,
        ev (ResGeo.PFC p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

end Arithmetic
end
end

/- P.M78463 -/
section
namespace w313156

open NumberField Height MvPolynomial Module

def MatDer {ι B : Type} [DecidableEq B] (β : ι → B) (n : ℕ) (G : MvPolynomial ι ℤ) : Prop :=
  (∃ k : B → ℕ, G.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) ∧ G.totalDegree ≤ n ∧
    ∀ α, (G.coeff α).natAbs ≤ n

noncomputable def w485692 {ι B F : Type} [Field F] [NumberField F] (β : ι → B) (x : ι → F) (b : B) : ℝ :=
  logHeight fun l : {l // β l = b} => x l

def w299671 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (σ ν B : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype B] [DecidableEq B]
    (β : σ ⊕ ν → B) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ n → (∀ i, MatDer β n (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
      (∀ s t, v s (.inl t) = if s = t then 1 else 0) → (∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ MatDer (β ∘ .inl) (e n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun I : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl} => (Matrix.of fun s t => v s (I.1 t)).det) ≤
          ∑ s, w485692 β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b, w485692 β x b +
            C n (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def valAuxL : Prop := ∃ e C, w299671 e C

def w547078 : Prop := ∃ e C, Computable e ∧ Computable₂ C ∧ w299671 e C

end w313156
end

/- P.M91011 -/
section
namespace AbcStatement

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def w586998 : Prop := ∀ n : ℕ, 3 ≤ n → ∀ ε > (0 : ℝ), ∃ (G : MvPolynomial (Fin n) ℤ) (e : ℕ) (C : ℝ),
  G.IsHomogeneous e ∧ ¬ (∑ i, X i) ∣ G ∧
  ∀ a : Fin n → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 → (∀ i, a i ≠ 0) → eval a G ≠ 0 →
    ∀ i, |(a i : ℝ)| ≤ C * (naturalRadical (∏ j, a j).natAbs : ℝ) ^ (1 + ε)

def w356657 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin n) K),
  3 ≤ n → n < N → F.IsHomogeneous N →
  (∀ x : Fin n → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) →
  ∃ G : MvPolynomial (Fin n) K, ¬ F ∣ G ∧ ∀ x : Fin n → K, eval x F = 0 → eval x G = 0

structure Pair : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  M : ℕ
  x : Fin (M + 1) → K
  x_zero : x 0 = 1
  x_ne : ∀ b, x b ≠ 0
  w501751 : IntermediateField.adjoin ℚ (Set.range x) = ⊤
  n : ℕ
  evalEqPoly : Basis (Fin n) K (Derivation ℚ K K)
  r : ℕ
  g : Fin r → MvPolynomial (Fin (M + 1)) ℤ
  deg : Fin r → ℕ
  homogeneous : ∀ j, (g j).IsHomogeneous (deg j)
  proper : ∃ j, aeval x (g j) ≠ 0

instance (P : Pair) : Field P.K := P.field
instance (P : Pair) : CharZero P.K := P.charZero

namespace Pair
variable (P : Pair)

def chartA (b : Fin (P.M + 1)) : Subalgebra ℚ P.K := Algebra.adjoin ℚ (Set.range fun i => P.x i / P.x b)

def w317210 (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.chartA b)) (y : P.K) : Prop :=
  ∃ s : P.chartA b, s ∉ q.asIdeal ∧ (s : P.K) * y ∈ P.chartA b

def w000290 (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.chartA b)) (u : P.K) : Prop :=
  u ≠ 0 ∧ ∀ j, ∃ N : ℕ, P.w317210 b q (aeval (fun i => P.x i / P.x b) (P.g j) ^ N * u) ∧
    P.w317210 b q (aeval (fun i => P.x i / P.x b) (P.g j) ^ N * u⁻¹)

noncomputable def w965591 (u : Fin P.n → P.K) : P.K := (Matrix.of fun i j => P.evalEqPoly j (u i) / u i).det

def w248041 (m k : ℕ) (f : P.K) : Prop :=
  ∀ b q, ∃ (t : ℕ) (c : Fin t → P.K) (u : Fin t → Fin m → Fin P.n → P.K),
    (∀ a, P.w317210 b q (c a)) ∧ (∀ a e i, P.w000290 b q (u a e i)) ∧
      f / P.x b ^ k = ∑ a, c a * ∏ e, P.w965591 (u a e)

noncomputable def w372658 {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) : ℝ :=
  (∑ᶠ (v : HeightOneSpectrum (𝓞 F))
    (_ : ∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j),
      log (Ideal.absNorm v.asIdeal)) / finrank ℚ F

structure w743066 {N : ℕ} (f : Fin N → P.K) where
  A : Subalgebra ℚ P.K
  fg : A.FG
  w548865 : ∀ i, P.x i ∈ A
  w339672 : ∀ i, f i ∈ A

def w983143 (m k : ℕ) {N : ℕ} {f : Fin N → P.K} (U : P.w743066 f) (d : ℕ) (ε : ℝ) (err : ℝ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ φ : U.A →ₐ[ℚ] F,
    logHeight (fun i => φ ⟨f i, U.w339672 i⟩) / d ≤ m * P.w372658 (fun i => φ ⟨P.x i, U.w548865 i⟩) +
      (k + ε) * (logHeight (fun i => φ ⟨P.x i, U.w548865 i⟩) / d) + err (log |(discr F : ℝ)|)
end Pair

def w477406 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.w248041 m k (f i)) →
  ∀ d, ∀ ε > 0, ∃ (U : P.w743066 f) (C : ℝ), P.w983143 m k U d ε fun L => C * (1 + L)

def w620450 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.w248041 m k (f i)) →
  ∀ ε > 0, ∃ U : P.w743066 f, ∀ d, ∃ C : ℝ, P.w983143 m k U d ε fun L => C * (1 + L)

def w818979 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.w248041 m k (f i)) →
  ∀ d, ∀ ε > 0, ∃ (U : P.w743066 f) (C : ℝ), P.w983143 m k U d ε fun L => m * (L / d) + C

def w610495 : Prop := ∀ (P : Pair) (m : ℕ) (f : Fin (P.n + 1) → P.K), 0 < P.n → (∀ i, P.w248041 m 0 (f i)) →
  AlgebraicIndependent ℚ (fun i : Fin P.n => f i.succ / f 0) →
  ∀ (F : Type) [Field F] [NumberField F] (B : ℝ), ∃ U : P.w743066 f,
    ∀ φ : U.A →ₐ[ℚ] F, B < P.w372658 fun i => φ ⟨P.x i, U.w548865 i⟩

end AbcStatement
end

/- P.M24050 -/
section
namespace AbcStatement

open NumberField Real Module

def w725609 (d : ℕ) (ε C : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + ε) * (logarithmicRadical x + log |(discr F : ℝ)| / d) + C

def w162257 : Prop := ∀ ε > 0, ∀ d, ∃ C, w725609 d ε C

def w253360 : Prop := ∃ C : ℕ → ℕ → ℕ, Computable₂ C ∧ ∀ d n : ℕ, w725609 d (1 / (n + 1)) (C d n)

end AbcStatement
end

/- P.M53298 -/
section
noncomputable section
namespace Arithmetic.V
open NumberField Height Module AbcStatement

def w693344 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K) (u : ι → K) :
    K := (Matrix.of fun a i => d a (u i) / u i).det

structure PtA (K F : Type) [Field K] [Field F] where
  A : Subring K
  φ : A →+* F

open Classical in
def PtA.val {K F : Type} [Field K] [Field F] (z : PtA K F) (y : K) : F := if h : y ∈ z.A then z.φ ⟨y, h⟩ else 0

open Classical in
def w449595 {F B ι : Type} [Field F] [NumberField F] (j : B → F) (u : B → ι → F) (a : InfinitePlace F → B)
    (b : FinitePlace F → B) : ℝ :=
  ∑ v : InfinitePlace F, v.mult * Real.log (v (j (a v))) +
    ∑ᶠ w : FinitePlace F, (Real.log (w (j (b w))) -
      if ∃ i, w (u (b w) i) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)

structure v386368 : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  κ : IntermediateField ℚ K
  w775708 : κ.FG
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0

instance (P : v386368) : Field P.K := P.field
instance (P : v386368) : CharZero P.K := P.charZero

def w922935 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ J₀ Q : ℕ, WittEvaluationBound d ι κ n s k J₀ Q

def w866641 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (s : ℕ) (T : Fin s → K),
  IsTranscendenceBasis κ T →
    ∃ D : Fin s → Derivation ℚ K K, (∀ i, ∀ x ∈ κ, D i x = 0) ∧ ∀ i j, D i (T j) = if i = j then 1 else 0

def v910554 : Prop := ∀ (X : v386368) (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (evalEqPoly : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), (∀ a i, u a i ≠ 0) →
  (∀ a, w693344 evalEqPoly (u a) ≠ 0) →
    ∃ (ψ : X.K) (S G : Finset X.K) (N : ℕ), (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ ψ ∈ G ∧
      ∀ (F : Type) [Field F] (z : PtA X.K F), (∀ g ∈ G, g ∈ z.A) → z.val ψ ≠ 0 ∧
        ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ c ∈ S, w (z.val c) ≤ μ) → ∀ a, ∃ e : Fin X.s → Fin n,
          z.val (w693344 X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
          w (z.val ψ * z.val (ι (w693344 evalEqPoly (u a)))) ≤ N * μ * w (z.val (w693344 X.D (ι ∘ u a ∘ e))) ∧
          (IsNonarchimedean w →
            w (z.val ψ * z.val (ι (w693344 evalEqPoly (u a)))) ≤ μ * w (z.val (w693344 X.D (ι ∘ u a ∘ e))))

def MatFld (𝒟 : Set ℕ) : Prop := ∀ (X : v386368), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β i, ξ β i ≠ 0) → (∀ β, w693344 X.D (ξ β) ≠ 0) →
    ∃ S G : Finset X.K, (∀ c ∈ S, c ∈ X.κ) ∧ S ⊆ G ∧ (∀ i, X.T i ∈ G) ∧ ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ,
      ∀ d ∈ 𝒟, ∀ c > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (z : PtA X.K F) (J : ℝ), (∀ g ∈ G, g ∈ z.A) → 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          (∀ y ∈ S, ht (z.val y) ≤ ρ * J) → (∀ g ∈ G, ht (z.val g) ≤ C * J) → ∀ a b,
          δ * d * J ≤ w449595 (fun β => z.val (w693344 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ c * J) ∧
            MvPolynomial.eval (fun i => z.val (X.T i)) H = 0

def w389554 (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ) : Prop := ∀ (P : Pair) (B : Type) [Fintype B] (u : B → Fin P.n → P.K),
  (∀ β i, u β i ≠ 0) → (∀ β, P.w965591 (u β) ≠ 0) → ∀ ε > (0 : ℝ),
    ∃ G : Finset P.K, ∀ d ∈ 𝒟, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ z : PtA P.K F, (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : P.K) ∈ z.A) → ∀ a b,
        w449595 (fun β => z.val (P.w965591 (u β))) (fun β i => z.val (u β i)) a b ≤
          ε * logHeight (fun i => z.val (P.x i)) + err C (Real.log |(discr F : ℝ)|)

def w616573 (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.w248041 m k (f i)) →
  ∀ ε > 0, ∃ U : P.w743066 f, ∀ d ∈ 𝒟, ∃ C : ℝ, P.w983143 m k U d ε fun L => C * (1 + L)

def w144575 : Prop := w922935 → ∀ d, MatFld {d}
def w386459 : Prop := w922935 → MatFld Set.univ
def w631774 : Prop := w866641 → v910554 → ∀ 𝒟, MatFld 𝒟 → w389554 𝒟 fun C L => C * (1 + L)
def w801586 : Prop := ∀ 𝒟, (w389554 𝒟 fun C L => C * (1 + L)) → w616573 𝒟
def w764226 : Prop := (∀ d, w389554 {d} fun C L => L + C) → w818979
def w261913 : Prop := w477406 → w610495
def w168230 : Prop := w477406 → w586998
def w038804 : Prop := w610495 → w356657
def w445758 : Prop := (w477406 → Uniform) ∧ (w818979 → w162257)

theorem w961120 (w166170 : w922935) (dual : w866641) (contraction : v910554) (gate : w144575)
    (w691511 : w631774) (w961102 : w801586) : w477406 := fun P m k N f hf d ε hε =>
  let ⟨U, hU⟩ := w961102 _ (w691511 dual contraction _ (gate w166170 d)) P m k N f hf ε hε
  let ⟨C, hC⟩ := hU d rfl
  ⟨U, C, hC⟩

theorem w898472 (w166170 : w922935) (dual : w866641) (contraction : v910554) (gate : w386459)
    (w691511 : w631774) (w961102 : w801586) : w620450 := fun P m k N f hf ε hε =>
  let ⟨U, hU⟩ := w961102 _ (w691511 dual contraction _ (gate w166170)) P m k N f hf ε hε
  ⟨U, fun d => hU d trivial⟩

end Arithmetic.V
end
end

/- P.M11438 -/
section
noncomputable section
namespace Arithmetic.V.valAuxL
open w313156 AbcStatement NumberField Height MvPolynomial Module

structure JetSystem : Type 1 where
  σ : Type
  ν : Type
  B : Type
  [w285934 : Fintype σ]
  [w451581 : DecidableEq σ]
  [w299964 : Fintype ν]
  [w811347 : DecidableEq ν]
  [w487938 : Fintype B]
  [w762532 : DecidableEq B]
  β : σ ⊕ ν → B
  ρ : ν → MvPolynomial (σ ⊕ ν) ℤ
  homogeneous : ∀ i, ∃ k : B → ℕ, (ρ i).IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k

instance (P : JetSystem) : Fintype P.σ := P.w285934
instance (P : JetSystem) : DecidableEq P.σ := P.w451581
instance (P : JetSystem) : Fintype P.ν := P.w299964
instance (P : JetSystem) : DecidableEq P.ν := P.w811347
instance (P : JetSystem) : Fintype P.B := P.w487938
instance (P : JetSystem) : DecidableEq P.B := P.w762532

namespace JetSystem
variable (S : JetSystem)

def OrderHypotheses {F : Type} [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) : Prop :=
  (∀ i, aeval x (S.ρ i) = 0) ∧ (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).det ≠ 0 ∧
    (∀ s t, v s (.inl t) = if s = t then 1 else 0) ∧ ∀ s i, ∑ l, v s l * aeval x (pderiv l (S.ρ i)) = 0

def w349835 {F : Type} [Field F] (v : S.σ → S.σ ⊕ S.ν → F) :
    {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} → F :=
  fun I => (Matrix.of fun s t => v s (I.1 t)).det

def rhs {F : Type} [Field F] [NumberField F] (ε : ℝ) (C : ℕ → ℝ) (x : S.σ ⊕ S.ν → F) : ℝ :=
  ∑ s, w485692 S.β x (S.β (.inl s)) + ε * ∑ b, w485692 S.β x b +
    C (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w536890 {F : Type} [Field F] (e : ℕ) (x : S.σ ⊕ S.ν → F) : Prop :=
  ∃ H : MvPolynomial S.σ ℤ, H ≠ 0 ∧ MatDer (S.β ∘ Sum.inl) e H ∧ aeval (x ∘ Sum.inl) H = 0

def NumRk5 (ε : ℝ) (e : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.OrderHypotheses x v →
    S.w536890 e x ∨ logHeight (S.w349835 v) ≤ S.rhs ε C x

def w892719 (lead : S.B → S.σ) : Prop := ∀ s, S.β (.inl (lead (S.β (.inl s)))) = S.β (.inl s)

def w192684 {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) : Prop :=
  (∀ s, x (.inl s) ≠ 0) ∧ ∀ s, x (.inl (lead (S.β (.inl s)))) = 1

def w074647 (lead : S.B → S.σ) (ε : ℝ) (e : ℕ) (C : ℕ → ℝ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.OrderHypotheses x v →
    S.w192684 lead x → S.w536890 e x ∨ logHeight (S.w349835 v) ≤ S.rhs ε C x

abbrev LeadInlCarrier (lead : S.B → S.σ) : Type := {s : S.σ // lead (S.β (.inl s)) ≠ s}

abbrev Frame : Type := (S.B → S.σ ⊕ S.ν) × (S.σ → S.σ ⊕ S.ν) × (S.σ → Fin 3)

def w794167 {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) (k : S.Frame) (t : S.LeadInlCarrier lead) : F :=
  x (k.2.1 t) / x (k.1 (S.β (.inl t))) + ((k.2.2 t : ℕ) : F)

def w105166 {F : Type} [Field F] (lead : S.B → S.σ) (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F)
    (k : S.Frame) : F :=
  (Matrix.of fun s t : S.LeadInlCarrier lead =>
    (v s.1 (k.2.1 t) * x (k.1 (S.β (.inl t.1))) - x (k.2.1 t) * v s.1 (k.1 (S.β (.inl t.1)))) /
      x (k.1 (S.β (.inl t.1))) ^ 2 / S.w794167 lead x k t).det

structure BinGauss (lead : S.B → S.σ) : Type 1 where
  P : Pair
  X : S.σ ⊕ S.ν → P.K
  zero : ∀ i, aeval X (S.ρ i) = 0
  jacobian : (Matrix.of fun i j => aeval X (pderiv (.inr j) (S.ρ i))).det ≠ 0
  w867146 : ∀ s, X (.inl (lead (S.β (.inl s)))) = 1
  w734224 : ∀ b, P.x b = 1 ∨ ∃ l, P.x b = X l
  coord : ∀ l, X l = 0 ∨ ∃ b, P.x b = X l
  free : Fin P.n ≃ S.LeadInlCarrier lead
  dual : ∀ j s, P.evalEqPoly j (X (.inl s)) = if (free j).1 = s then 1 else 0

def BinGauss.gen {S : JetSystem} {lead : S.B → S.σ} (M : S.BinGauss lead) (l : S.σ ⊕ S.ν) : Algebra.adjoin ℚ (Set.range M.X) :=
  ⟨M.X l, Algebra.subset_adjoin (Set.mem_range_self l)⟩

def v290240 (lead : S.B → S.σ) : Prop :=
  ∃ (k : ℕ) (M : Fin k → S.BinGauss lead), ∀ G : (j : Fin k) → Finset (M j).P.K, ∃ (e : ℕ) (H : MvPolynomial S.σ ℤ),
    H ≠ 0 ∧ MatDer (S.β ∘ Sum.inl) e H ∧ ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
      (v : S.σ → S.σ ⊕ S.ν → F), S.OrderHypotheses x v → S.w192684 lead x → aeval (x ∘ Sum.inl) H ≠ 0 →
      ∃ (j : Fin k) (z : PtA (M j).P.K F), (∀ g ∈ G j, g ∈ z.A) ∧ (∀ q : ℚ, (q : (M j).P.K) ∈ z.A) ∧
        ∀ l, ∃ h : (M j).X l ∈ z.A, z.φ ⟨_, h⟩ = x l

end JetSystem

open JetSystem

def w049159 : Prop :=
  (∀ S : JetSystem, ∀ ε > (0 : ℝ), ∃ (e : ℕ) (C : ℕ → ℝ), S.NumRk5 ε e C) → valAuxL

def w661221 : Prop := ∀ (S : JetSystem) (ε : ℝ), 0 < ε →
  (∀ lead, S.w892719 lead → ∃ (e : ℕ) (C : ℕ → ℝ), S.w074647 lead ε e C) → ∃ (e : ℕ) (C : ℕ → ℝ), S.NumRk5 ε e C

def w449102 : Prop := ∀ (S : JetSystem) (F : Type) [Field F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
  S.OrderHypotheses x v → ∀ l, (∀ s, S.β (.inl s) ≠ S.β l) → x l = 0

def w657308 : Prop := ∀ (S : JetSystem) (lead : S.B → S.σ), S.w892719 lead →
  ∃ (k : ℕ) (M : Fin k → S.BinGauss lead), ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F)
    (v : S.σ → S.σ ⊕ S.ν → F), S.OrderHypotheses x v → S.w192684 lead x →
    ∃ (j : Fin k) (φ : Algebra.adjoin ℚ (Set.range (M j).X) →ₐ[ℚ] F), ∀ l, φ ((M j).gen l) = x l

def w069332 : Prop := ∀ (S : JetSystem) (lead : S.B → S.σ), S.w892719 lead → ∀ (M : S.BinGauss lead) (G : Finset M.P.K),
  ∃ (e : ℕ) (H : MvPolynomial S.σ ℤ), H ≠ 0 ∧ MatDer (S.β ∘ Sum.inl) e H ∧
    ∀ (F : Type) [Field F] [NumberField F] (φ : Algebra.adjoin ℚ (Set.range M.X) →ₐ[ℚ] F),
      aeval (fun s => φ (M.gen (.inl s))) H ≠ 0 → ∃ z : PtA M.P.K F, (∀ g ∈ G, g ∈ z.A) ∧
        (∀ q : ℚ, (q : M.P.K) ∈ z.A) ∧ ∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = φ (M.gen l)

def w140625 : Prop := w657308 → w069332 → ∀ (S : JetSystem) (lead : S.B → S.σ), S.w892719 lead → S.v290240 lead

def w699226 : Prop := ∀ (S : JetSystem) (lead : S.B → S.σ), S.w892719 lead → ∃ c : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.OrderHypotheses x v →
    S.w192684 lead x → ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.w105166 lead x v (a w) ≠ 0 ∧ ∀ t, S.w794167 lead x (a w) t ≠ 0) ∧
      (∀ w, S.w105166 lead x v (b w) ≠ 0 ∧ ∀ t, S.w794167 lead x (b w) t ≠ 0) ∧
      logHeight (S.w349835 v) ≤ w449595 (S.w105166 lead x v) (S.w794167 lead x) a b +
        ∑ s, w485692 S.β x (S.β (.inl s)) + c * finrank ℚ F

def w247603 : Prop := ∀ (S : JetSystem) (lead : S.B → S.σ) (M : S.BinGauss lead), ∀ ε > (0 : ℝ),
  ∃ G : Finset M.P.K, ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F) (z : PtA M.P.K F), S.OrderHypotheses x v → S.w192684 lead x →
      (∀ g ∈ G, g ∈ z.A) → (∀ q : ℚ, (q : M.P.K) ∈ z.A) → (∀ l, ∃ h : M.X l ∈ z.A, z.φ ⟨_, h⟩ = x l) →
      ∀ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
        (∀ w, S.w105166 lead x v (a w) ≠ 0 ∧ ∀ t, S.w794167 lead x (a w) t ≠ 0) →
        (∀ w, S.w105166 lead x v (b w) ≠ 0 ∧ ∀ t, S.w794167 lead x (b w) t ≠ 0) →
        w449595 (S.w105166 lead x v) (S.w794167 lead x) a b ≤
          ε * logHeight (fun i => z.val (M.P.x i)) + C * (1 + Real.log |(discr F : ℝ)|)

def w064094 : Prop := w389554 Set.univ (fun C L => C * (1 + L)) → w247603

def w872462 : Prop := ∀ (ι B F : Type) [Fintype ι] [Fintype B] [DecidableEq B] [Field F] [NumberField F]
  (β : ι → B) (x : ι → F) (m : ℕ) (y : Fin (m + 1) → F), y 0 = 1 → (∀ j, y j = 1 ∨ ∃ l, y j = x l) →
    (∀ l, x l ≠ 0 → ∃ l', β l' = β l ∧ x l' = 1) → logHeight y ≤ ∑ b, w485692 β x b

def w370997 : Prop := (∀ (S : JetSystem) (lead : S.B → S.σ), S.w892719 lead → S.v290240 lead) → w699226 →
  w247603 → w872462 → w449102 →
    ∀ (S : JetSystem) (lead : S.B → S.σ), S.w892719 lead → ∀ ε > (0 : ℝ), ∃ (e : ℕ) (C : ℕ → ℝ),
      S.w074647 lead ε e C

theorem w324983 (w166170 : w922935) (dual : w866641) (contraction : v910554) (gate : w386459)
    (w691511 : w631774) (w671104 : w049159) (normal : w661221) (euler : w449102)
    (components : w657308) (exit : w069332) (covering : w140625) (maximalEqLog : w699226)
    (frames : w064094) (rootA : w872462) (bound : w370997) : valAuxL :=
  w671104 fun S ε hε => normal S ε hε fun lead hl =>
    bound (covering components exit) maximalEqLog (frames (w691511 dual contraction _ (gate w166170))) rootA euler
      S lead hl ε hε

end Arithmetic.V.valAuxL
end
end

/- P.M60333 -/
section
noncomputable section
namespace Arithmetic.V.MatrixLinearIndependentCondition
open AbcStatement NumberField Height Real Module MvPolynomial

def w806722 (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : P.K :=
  aeval (fun i => P.x i / P.x b) p

structure v748001 (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) where
  msLeVolume : ℕ
  algMapIff : ℕ
  chartA : Fin msLeVolume → Fin (P.M + 1)
  s : Fin msLeVolume → MvPolynomial (Fin (P.M + 1)) ℤ
  r : Fin msLeVolume → MvPolynomial (Fin (P.M + 1)) ℤ
  den : ℕ
  den_pos : 0 < den
  partition : ∀ b, ∑ t with chartA t = b, w806722 P b (r t * s t) = den
  c : Fin msLeVolume → Fin N → Fin algMapIff → MvPolynomial (Fin (P.M + 1)) ℤ
  u : Fin msLeVolume → Fin algMapIff → Fin m → Fin P.n → P.K
  expand : ∀ t i, w806722 P (chartA t) (s t) * (f i / P.x (chartA t) ^ k) =
    ∑ a, w806722 P (chartA t) (c t i a) * ∏ l, P.w965591 (u t a l)
  unit : ∀ t a l i, u t a l i ≠ 0 ∧ ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
    w806722 P (chartA t) (s t * P.g j ^ n) * u t a l i = w806722 P (chartA t) p ∧
    w806722 P (chartA t) (s t * P.g j ^ n) * (u t a l i)⁻¹ = w806722 P (chartA t) p'

def logNorm {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : ℝ :=
  log (Ideal.absNorm w.maximalIdeal.asIdeal)

def w621167 (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (w : FinitePlace F) : Prop :=
  ∀ j, ∃ b, w (aeval y (P.g j)) < w (y b) ^ P.deg j

structure w691286 {F B ι κ μ : Type} [Field F] [NumberField F] {m : ℕ} (k R : ℕ) (y : κ → F) (x : μ → F)
    (J : B → F) (U : B → ι → F) (suppLeLog : FinitePlace F → Prop) (w636813 : Fin m → InfinitePlace F → B)
    (w348315 : Fin m → FinitePlace F → B) : Prop where
  infinite : ∀ (w : InfinitePlace F) i, w (y i) ≤ R * (⨆ b, w (x b)) ^ k * ∏ l, w (J (w636813 l w))
  finite : ∀ (w : FinitePlace F) i, w (R : F) * w (y i) ≤ (⨆ b, w (x b)) ^ k * ∏ l, w (J (w348315 l w))
  unit : ∀ w : FinitePlace F, w (R : F) = 1 → ¬ suppLeLog w → ∀ l i, w (U (w348315 l w) i) = 1

def w276457 (P : Pair) {F : Type} [Field F] [CharZero F] (y : Fin (P.M + 1) → F) : Prop :=
  ∀ (e : ℕ) (p : MvPolynomial (Fin (P.M + 1)) ℚ), p.IsHomogeneous e → aeval P.x p = 0 → aeval y p = 0

def w203079 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K),
  (∀ i, P.w248041 m k (f i)) → Nonempty (v748001 P m k f)

def w311242 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), f ≠ 0 → v748001 P m k f →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (G : Finset P.K), 0 < R ∧ (∀ a i, u a i ≠ 0) ∧
    (∀ a, P.w965591 (u a) ≠ 0) ∧ ∀ (F : Type) [Field F] [NumberField F] (z : PtA P.K F), (∀ g ∈ G, g ∈ z.A) →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.w965591 (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (w636813 : Fin m → InfinitePlace F → Fin n) (w348315 : Fin m → FinitePlace F → Fin n),
        w691286 k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.w965591 (u a)))
          (fun a i => z.val (u a i)) (w621167 P fun b => z.val (P.x b)) w636813 w348315

def w739761 : Prop := ∀ (F B ι κ μ : Type) [Field F] [NumberField F] [Fintype B] [Fintype ι] [Fintype κ]
  [Fintype μ] (m k R : ℕ) (y : κ → F) (x : μ → F) (J : B → F) (U : B → ι → F) (suppLeLog : FinitePlace F → Prop)
  (w636813 : Fin m → InfinitePlace F → B) (w348315 : Fin m → FinitePlace F → B), 0 < R → y ≠ 0 → x ≠ 0 →
  (∀ a, J a ≠ 0) → (∀ a i, U a i ≠ 0) → {w | suppLeLog w}.Finite → w691286 k R y x J U suppLeLog w636813 w348315 →
  logHeight y ≤ k * logHeight x + ∑ l, w449595 J U (w636813 l) (w348315 l) + m * (∑ᶠ (w) (_ : suppLeLog w), logNorm w) +
    (m + 2) * finrank ℚ F * log R

def w919304 : Prop := ∀ (P : Pair) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F),
  P.w372658 y = (∑ᶠ (w) (_ : w621167 P y w), logNorm w) / finrank ℚ F ∧ 0 ≤ P.w372658 y ∧
    ((∃ j, aeval y (P.g j) ≠ 0) → {w | w621167 P y w}.Finite)

def w004218 : Prop := ∀ (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ), w389554 𝒟 err →
  ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.w248041 m k (f i)) → f ≠ 0 → ∀ ε > (0 : ℝ),
    ∃ U : P.w743066 f, ∀ d ∈ 𝒟, ∃ C C' : ℝ, P.w983143 m k U d ε fun L => m * (err C L / d) + C'

def w481073 : Prop := w203079 → w311242 → w739761 → w919304 → w004218

def w908754 : Prop := w919304 → w004218 → w801586 ∧ w764226

def w684872 : Prop := ∃ (P : Pair) (f : Fin 2 → P.K), (∀ i, P.w248041 1 0 (f i)) ∧ ∀ U : P.w743066 f, ∃ B : ℝ,
  ∀ (d : ℕ) (ε : ℝ) (err : ℝ → ℝ), P.w983143 1 0 U d ε err →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      ht x ≤ B ∨ (1 - ε) * ht x ≤ logarithmicRadical x + err (log |(discr F : ℝ)|)

def w728003 : Prop := w684872 → w445758

def w794844 : Prop := ∀ (P : Pair) (A : Subalgebra ℚ P.K) (hx : ∀ b, P.x b ∈ A), A.FG →
  ∃ (e : ℕ) (G : MvPolynomial (Fin (P.M + 1)) ℤ), G.IsHomogeneous e ∧ aeval P.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [CharZero F] (y : Fin (P.M + 1) → F), y 0 = 1 → w276457 P y → aeval y G ≠ 0 →
      ∃ φ : A →ₐ[ℚ] F, ∀ b, φ ⟨P.x b, hx b⟩ = y b

def w794233 : Prop := ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin n) K),
  3 ≤ n → 0 < N → F.IsHomogeneous N →
  (∀ x : Fin n → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) → Prime F

structure BinGauss {K : Type} [Field K] (P : Pair) (F : MvPolynomial (Fin (P.n + 2)) K) where
  ι : K →+* P.K
  z : Fin (P.n + 2) → P.K
  z_zero : z 0 = 1
  e : Fin (P.M + 1) → Fin (P.n + 2)
  γ : Fin (P.M + 1) → K
  aevalIffSumAlgEquiv : e 0 = 0
  w734224 : ∀ b, P.x b = ι (γ b) * z (e b)
  gEqInl : ∀ i, ∃ b, e b = i
  w509576 : ∀ b c, ι c ∈ P.chartA b
  empty : ∀ j, P.g j = 1
  specIdentity : ∀ (d : ℕ) (p : MvPolynomial (Fin (P.n + 2)) K), p.IsHomogeneous d → (eval₂ ι z p = 0 ↔ F ∣ p)
  dual : ∀ i j : Fin P.n, P.evalEqPoly j (z i.succ.castSucc) = if i = j then 1 else 0

def w649720 : Prop := ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin (n + 2)) K),
  2 ≤ N → F.IsHomogeneous N → Prime F → pderiv (Fin.last _) F ≠ 0 →
  ∃ (P : Pair) (h : n = P.n), Nonempty (BinGauss P (rename (Fin.cast (congrArg (· + 2) h)) F))

def w230243 : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Pair) (N : ℕ)
  (F : MvPolynomial (Fin (P.n + 2)) K) (X : BinGauss P F), P.n + 2 < N → F.IsHomogeneous N →
  (∀ x : Fin (P.n + 2) → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) →
  ∀ i, P.w248041 1 0 (X.z i / eval₂ X.ι X.z (pderiv (Fin.last _) F))

def w714586 : Prop := w794844 → w794233 → w649720 → w230243 → w038804

theorem w364928 (cover : w203079) (normLeEval : w311242) (sum : w739761) (count : w919304)
    (fmA : w481073) (w498829 : w908754) : w801586 ∧ w764226 :=
  w498829 count (fmA cover normLeEval sum count)

theorem w131743 (pair : w684872) (glue : w728003) : w445758 := glue pair

theorem w573273 (points : w794844) (prime : w794233) (model : w649720)
    (residue : w230243) (glue : w714586) : w038804 := glue points prime model residue

end Arithmetic.V.MatrixLinearIndependentCondition
end
end

/- P.M81607 -/
section
namespace Arithmetic.V.w159965

open MvPolynomial

variable (k : ℕ)

def w747048 : Type := FractionRing (MvPolynomial (Fin k) ℚ)

noncomputable instance : Field (w747048 k) := inferInstanceAs (Field (FractionRing _))

noncomputable instance : Algebra (MvPolynomial (Fin k) ℚ) (w747048 k) :=
  inferInstanceAs (Algebra _ (FractionRing _))

instance : IsFractionRing (MvPolynomial (Fin k) ℚ) (w747048 k) :=
  inferInstanceAs (IsFractionRing _ (FractionRing _))

instance : CharZero (w747048 k) :=
  charZero_of_injective_algebraMap (IsFractionRing.injective (MvPolynomial (Fin k) ℚ) (w747048 k))

instance : IsScalarTower ℚ (MvPolynomial (Fin k) ℚ) (w747048 k) :=
  IsScalarTower.of_algebraMap_eq fun q => by
    rw [eq_ratCast (algebraMap ℚ (w747048 k)), ← RingHom.comp_apply, eq_ratCast]

instance : Algebra.FormallyEtale (MvPolynomial (Fin k) ℚ) (w747048 k) :=
  Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors _)

noncomputable def w453405 : Module.Basis (Fin k) (w747048 k) Ω[w747048 k⁄ℚ] :=
  (KaehlerDifferential.isBaseChange_of_formallyEtale ℚ (MvPolynomial (Fin k) ℚ) (w747048 k)).basis
    (KaehlerDifferential.mvPolynomialBasis ℚ (Fin k))

noncomputable def w196163 :
    Module.Basis (Fin k) (w747048 k) (Derivation ℚ (w747048 k) (w747048 k)) :=
  (w453405 k).dualBasis.map (KaehlerDifferential.linearMapEquivDerivation ℚ (w747048 k))

theorem w818083 (i j : Fin k) :
    w196163 k j (algebraMap (MvPolynomial (Fin k) ℚ) (w747048 k) (X i)) = if i = j then 1 else 0 := by
  have h1 : ∀ y, w196163 k j y = (w453405 k).dualBasis j (KaehlerDifferential.D ℚ (w747048 k) y) :=
    fun _ => rfl
  have h2 : KaehlerDifferential.D ℚ (w747048 k) (algebraMap (MvPolynomial (Fin k) ℚ) (w747048 k) (X i)) =
      w453405 k i := by
    rw [w453405, IsBaseChange.basis_apply, KaehlerDifferential.mvPolynomialBasis_apply,
      KaehlerDifferential.map_D]
  rw [h1, h2, Module.Basis.dualBasis_apply_self]

end Arithmetic.V.w159965
end

/- P.M86778 -/
section
noncomputable section
namespace Arithmetic.V.valAuxL.w094451
open MvPolynomial Finset

variable (S : JetSystem)

def v015178 {F : Type} [Field F] (v : S.σ → S.σ ⊕ S.ν → F) (I : S.σ → S.σ ⊕ S.ν) : F :=
  (Matrix.of fun s t => v s (I t)).det

theorem w525516 {F : Type} [Field F] (x : S.σ ⊕ S.ν → F)
    (hx : ∀ i, aeval x (S.ρ i) = 0) (B : S.B) (i : S.ν) :
    ∑ l ∈ univ.filter (fun l => S.β l = B), x l * aeval x (pderiv l (S.ρ i)) = 0 := by
  obtain ⟨k, hk⟩ := S.homogeneous i
  have hB : (S.ρ i).IsWeightedHomogeneous (fun l => (Pi.single (S.β l) 1 : S.B → ℕ) B) (k B) := by
    intro d hd
    rw [← hk hd, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_apply]
    simp only [Pi.smul_apply]
  have e := congrArg (aeval x) hB.sum_weight_X_mul_pderiv
  simp only [map_sum, map_nsmul, map_mul, aeval_X, hx i, smul_zero] at e
  rw [← e, Finset.sum_filter]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases hl : S.β l = B
  · simp [hl]
  · simp [hl, Pi.single_apply, Ne.symm hl]

theorem w109393 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F}
    (h : S.OrderHypotheses x v) (B : S.B) (l : S.σ ⊕ S.ν) :
    ∑ r ∈ univ.filter (fun r => S.β (.inl r) = B), x (.inl r) * v r l =
      if S.β l = B then x l else 0 := by
  obtain ⟨hz, hdetAux, hvAux, htan⟩ := h
  obtain ⟨w, hw⟩ : ∃ w : S.σ ⊕ S.ν → F, ∀ l, w l = (if S.β l = B then x l else 0) -
      ∑ r ∈ univ.filter (fun r => S.β (.inl r) = B), x (.inl r) * v r l := ⟨_, fun _ => rfl⟩
  have hwl : ∀ t, w (.inl t) = 0 := by
    intro t
    rw [hw]
    simp only [hvAux, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ,
      true_and]
    split_ifs <;> simp
  have hwt : ∀ i, ∑ l, w l * aeval x (pderiv l (S.ρ i)) = 0 := by
    intro i
    simp only [hw, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    have h1 : ∑ l, (if S.β l = B then x l else 0) * aeval x (pderiv l (S.ρ i)) = 0 := by
      have e0 := w525516 S x hz B i
      rw [Finset.sum_filter] at e0
      exact Eq.trans (Finset.sum_congr rfl fun l _ => by split_ifs <;> simp) e0
    have h2 : ∀ r, ∑ l, x (.inl r) * v r l * aeval x (pderiv l (S.ρ i)) = 0 := fun r => by
      simp only [mul_assoc, ← Finset.mul_sum, htan r i, mul_zero]
    rw [h1, Finset.sum_eq_zero fun r _ => h2 r, sub_zero]
  have hwr : (fun j => w (.inr j)) = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero hdetAux
    funext i
    have e := hwt i
    rw [Fintype.sum_sum_type] at e
    simp only [hwl, zero_mul, Finset.sum_const_zero, zero_add] at e
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← e]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hw0 : w l = 0 := by
    cases l with
    | inl t => exact hwl t
    | inr j => exact congrFun hwr j
  rw [hw] at hw0
  exact (sub_eq_zero.mp hw0).symm

theorem w007149 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F}
    (h : S.OrderHypotheses x v) (abv : AbsoluteValue F ℝ) (κ : ℝ)
    (hκ : ∀ (f : S.σ → F) (m : ℝ), 0 ≤ m → (∀ i, abv (f i) ≤ m) → abv (∑ i, f i) ≤ κ * m)
    {I : S.σ → S.σ ⊕ S.ν} (hI : ∀ t, S.β (I t) = S.β (.inl t)) (s : S.σ) {b : S.σ ⊕ S.ν}
    (hb : S.β b = S.β (.inl s)) (hmax : ∀ l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x b))
    (hxb : x b ≠ 0) :
    ∃ t, S.β (.inl t) = S.β (.inl s) ∧
      abv (v015178 S v I) ≤ κ * abv (v015178 S v (Function.update I t b)) := by
  classical
  set A : Matrix S.σ S.σ F := Matrix.of fun r t => v r (I t) with hA
  have hc : ∀ t, Matrix.cramer A (fun r => v r b) t = v015178 S v (Function.update I t b) := by
    intro t
    rw [Matrix.cramer_apply, v015178]
    congr 1
    ext r t'
    by_cases ht : t' = t
    · subst ht
      simp [Matrix.updateCol_apply]
    · simp [Matrix.updateCol_apply, hA, ht, Function.update_of_ne ht]
  have key : v015178 S v I * x b = ∑ t, (if S.β (I t) = S.β (.inl s) then x (I t) else 0) *
      v015178 S v (Function.update I t b) := by
    have e := congrArg (fun y : S.σ → F =>
      ∑ r ∈ univ.filter (fun r => S.β (.inl r) = S.β (.inl s)), x (.inl r) * y r)
      (Matrix.mulVec_cramer A (fun r => v r b))
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, hc] at e
    have lhs : ∑ r ∈ univ.filter (fun r => S.β (.inl r) = S.β (.inl s)),
        x (.inl r) * ∑ t, A r t * v015178 S v (Function.update I t b) =
        ∑ t, (if S.β (I t) = S.β (.inl s) then x (I t) else 0) * v015178 S v (Function.update I t b) := by
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.sum_mul, ← w109393 S h]
      rfl
    have rhs : ∑ r ∈ univ.filter (fun r => S.β (.inl r) = S.β (.inl s)), x (.inl r) * (A.det * v r b) =
        v015178 S v I * x b := by
      simp only [mul_left_comm _ A.det, ← Finset.mul_sum, w109393 S h, hb, if_true]
      rfl
    rw [← lhs, ← rhs]
    exact e.symm
  obtain ⟨t0, ht0Aux, w904768⟩ := Finset.exists_max_image (univ.filter fun t => S.β (.inl t) = S.β (.inl s))
    (fun t => abv (v015178 S v (Function.update I t b))) ⟨s, by simp⟩
  refine ⟨t0, (Finset.mem_filter.mp ht0Aux).2, ?_⟩
  have w291390 : 0 < abv (x b) := abv.pos hxb
  have hsum := hκ (fun t => (if S.β (I t) = S.β (.inl s) then x (I t) else 0) *
      v015178 S v (Function.update I t b)) (abv (x b) * abv (v015178 S v (Function.update I t0 b)))
    (by positivity) (fun t => by
      split_ifs with hCardBd14
      · rw [map_mul]
        exact mul_le_mul (hmax _ hCardBd14) (w904768 t (by simp [← hI t, hCardBd14])) (abv.nonneg _) (abv.nonneg _)
      · simp only [zero_mul, map_zero]
        positivity)
  rw [← key, map_mul] at hsum
  have h2 : abv (v015178 S v I) * abv (x b) ≤
      (κ * abv (v015178 S v (Function.update I t0 b))) * abv (x b) := by
    calc _ ≤ κ * (abv (x b) * abv (v015178 S v (Function.update I t0 b))) := hsum
      _ = _ := by ring
  exact le_of_mul_le_mul_right h2 w291390

theorem w081159 {F : Type} [Field F] (abv : AbsoluteValue F ℝ) (v : S.σ → S.σ ⊕ S.ν → F)
    (I : S.σ → S.σ ⊕ S.ν) (e : Equiv.Perm S.σ) : abv (v015178 S v (I ∘ e)) = abv (v015178 S v I) := by
  have h : v015178 S v (I ∘ e) = (Equiv.Perm.sign e : ℤ) * v015178 S v I := by
    rw [v015178, v015178, ← Matrix.det_permute']
    rfl
  rw [h, map_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign e) with he | he <;> simp [he]

theorem w006420 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F}
    (h : S.OrderHypotheses x v) {lead : S.B → S.σ} (abv : AbsoluteValue F ℝ) (κ : ℝ) (hOneBd3 : 1 ≤ κ)
    (hκ : ∀ (f : S.σ → F) (m : ℝ), 0 ≤ m → (∀ i, abv (f i) ≤ m) → abv (∑ i, f i) ≤ κ * m)
    (b : S.B → S.σ ⊕ S.ν) (hb : ∀ s, S.β (b (S.β (.inl s))) = S.β (.inl s))
    (hmax : ∀ s l, S.β l = S.β (.inl s) → abv (x l) ≤ abv (x (b (S.β (.inl s)))))
    (hxb : ∀ s, x (b (S.β (.inl s))) ≠ 0) :
    ∃ I : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (I t) = S.β (.inl t)) ∧
      (∀ s, lead (S.β (.inl s)) = s → I s = b (S.β (.inl s))) ∧
      ∀ J : S.σ → S.σ ⊕ S.ν, (∀ t, S.β (J t) = S.β (.inl t)) →
        abv (v015178 S v J) ≤ κ ^ Fintype.card S.σ * abv (v015178 S v I) := by
  classical
  set good : Finset (S.σ → S.σ ⊕ S.ν) := univ.filter fun I => (∀ t, S.β (I t) = S.β (.inl t)) ∧
    ∀ s, lead (S.β (.inl s)) = s → I s = b (S.β (.inl s)) with hgood
  have hNeA : good.Nonempty := by
    refine ⟨fun t => if lead (S.β (.inl t)) = t then b (S.β (.inl t)) else .inl t, ?_⟩
    simp only [hgood, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun t => ?_, fun s hs => by simp [hs]⟩
    split_ifs
    · exact hb t
    · rfl
  obtain ⟨I, w859584, w651298⟩ := Finset.exists_max_image good (fun I => abv (v015178 S v I)) hNeA
  have w913273 := w859584
  simp only [hgood, Finset.mem_filter, Finset.mem_univ, true_and] at w913273
  refine ⟨I, w913273.1, w913273.2, ?_⟩
  set suppLeLog : (S.σ → S.σ ⊕ S.ν) → Finset S.σ := fun J =>
    univ.filter fun r => lead (S.β (.inl r)) = r ∧ J r ≠ b (S.β (.inl r)) with hUnivGtGood
  have hM0Aux : 0 ≤ abv (v015178 S v I) := abv.nonneg _
  have w531677 : ∀ J, (∀ t, S.β (J t) = S.β (.inl t)) → suppLeLog J = ∅ → abv (v015178 S v J) ≤ abv (v015178 S v I) := by
    intro J hJA w531709
    apply w651298
    simp only [hgood, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hJA, fun s hs => ?_⟩
    by_contra hNeA
    have hmem : s ∈ suppLeLog J := by simp [hUnivGtGood, hs, hNeA]
    rw [w531709] at hmem
    simp at hmem
  have step : ∀ n : ℕ, ∀ J, (∀ t, S.β (J t) = S.β (.inl t)) → (suppLeLog J).card ≤ n →
      abv (v015178 S v J) ≤ κ ^ n * abv (v015178 S v I) := by
    intro n
    induction n with
    | zero =>
      intro J hJA hc
      simpa using w531677 J hJA (Finset.card_eq_zero.mp (Nat.le_zero.mp hc))
    | succ n ih =>
      intro J hJA hc
      by_cases w531709 : suppLeLog J = ∅
      · calc abv (v015178 S v J) ≤ abv (v015178 S v I) := w531677 J hJA w531709
          _ ≤ κ ^ (n + 1) * abv (v015178 S v I) := le_mul_of_one_le_left hM0Aux (one_le_pow₀ hOneBd3)
      obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr w531709
      have hs' : lead (S.β (.inl s)) = s ∧ J s ≠ b (S.β (.inl s)) := by simpa [hUnivGtGood] using hs
      obtain ⟨t, ht, hle⟩ := w007149 S h abv κ hκ hJA s (hb s) (hmax s) (hxb s)
      set J' : S.σ → S.σ ⊕ S.ν := Function.update J t (b (S.β (.inl s))) ∘ Equiv.swap s t with hJ'
      have w577735 : ∀ r, S.β (J' r) = S.β (.inl r) := by
        intro r
        simp only [hJ', Function.comp_apply]
        by_cases hrs : r = s
        · rw [hrs, Equiv.swap_apply_left, Function.update_self, hb s]
        by_cases hrtImpl : r = t
        · have hst : s ≠ t := fun hh => hrs (hrtImpl.trans hh.symm)
          rw [hrtImpl, Equiv.swap_apply_right, Function.update_of_ne hst, hJA s, ← ht]
        · rw [Equiv.swap_apply_of_ne_of_ne hrs hrtImpl, Function.update_of_ne hrtImpl, hJA r]
      have hsub : suppLeLog J' ⊆ (suppLeLog J).erase s := by
        intro r hr
        have hr' : lead (S.β (.inl r)) = r ∧ J' r ≠ b (S.β (.inl r)) := by simpa [hUnivGtGood] using hr
        have hrs : r ≠ s := by
          intro hh
          apply hr'.2
          rw [hh, hJ', Function.comp_apply, Equiv.swap_apply_left, Function.update_self]
        have hrtImpl : r ≠ t := by
          intro hh
          apply hrs
          rw [← hr'.1, hh, ht, hs'.1]
        have w495434 : J' r = J r := by
          rw [hJ', Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hrs hrtImpl, Function.update_of_ne hrtImpl]
        rw [Finset.mem_erase]
        refine ⟨hrs, ?_⟩
        simp only [hUnivGtGood, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hr'.1, w495434 ▸ hr'.2⟩
      have hc' : (suppLeLog J').card ≤ n := by
        have h1 := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem hs] at h1
        omega
      have h2 := ih J' w577735 hc'
      rw [hJ', w081159 S] at h2
      calc abv (v015178 S v J) ≤ κ * abv (v015178 S v (Function.update J t (b (S.β (.inl s))))) := hle
        _ ≤ κ * (κ ^ n * abv (v015178 S v I)) := mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = κ ^ (n + 1) * abv (v015178 S v I) := by ring
  intro J hJA
  exact step _ J hJA (Finset.card_le_univ _)

end Arithmetic.V.valAuxL.w094451
end
end

/- P.M14306 -/
section
namespace Arithmetic.V.w159965

open MvPolynomial AbcStatement

variable (k : ℕ)

noncomputable def w221017 : Fin (k + 2) → MvPolynomial (Fin k) ℚ :=
  Fin.cons (α := fun _ => MvPolynomial (Fin k) ℚ) 1
    (Fin.snoc (α := fun _ => MvPolynomial (Fin k) ℚ) X (-(1 + ∑ i, X i)))

@[simp] theorem w765475 : w221017 k 0 = 1 := by
  simp [w221017]

@[simp] theorem w510092 (i : Fin k) : w221017 k i.castSucc.succ = X i := by
  simp [w221017]

@[simp] theorem w989959 : w221017 k (Fin.last (k + 1)) = -(1 + ∑ i, X i) := by
  rw [← Fin.succ_last]
  simp [w221017]

theorem w053215 : ∑ i, w221017 k i = 0 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.succ_last, w765475, w510092, w989959]
  ring

theorem w074320 (i : Fin (k + 2)) : w221017 k i ≠ 0 := by
  induction i using Fin.cases with
  | zero => simp
  | succ j =>
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, w989959]
      intro h
      have := congrArg (eval (0 : Fin k → ℚ)) h
      simp at this
    | cast i => rw [w510092]; exact X_ne_zero i

noncomputable def w348401 (i : Fin (k + 2)) : w747048 k :=
  algebraMap (MvPolynomial (Fin k) ℚ) (w747048 k) (w221017 k i)

theorem w044324 (i : Fin (k + 2)) : w348401 k i ≠ 0 := by
  rw [w348401, Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact w074320 k i

theorem w337045 : ∑ i, w348401 k i = 0 := by
  simp only [w348401, ← map_sum, w053215, map_zero]

theorem w796612 (p : MvPolynomial (Fin k) ℚ) :
    algebraMap (MvPolynomial (Fin k) ℚ) (w747048 k) p ∈
      IntermediateField.adjoin ℚ (Set.range (w348401 k)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact IntermediateField.algebraMap_mem _ a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    refine mul_mem hp (IntermediateField.subset_adjoin _ _ ⟨i.castSucc.succ, ?_⟩)
    simp [w348401]

theorem w321898 : IntermediateField.adjoin ℚ (Set.range (w348401 k)) = ⊤ := by
  rw [eq_top_iff]
  intro z _
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin k) ℚ) z
  exact div_mem (w796612 k p) (w796612 k q)

noncomputable def w373006 : MvPolynomial (Fin (k + 2)) ℤ := ∏ i, X i

theorem w374087 : (w373006 k).IsHomogeneous (k + 2) := by
  have := IsHomogeneous.prod (Finset.univ : Finset (Fin (k + 2))) (fun i => (X i : MvPolynomial (Fin (k + 2)) ℤ))
    (fun _ => 1) (fun i _ => isHomogeneous_X ℤ i)
  simpa [w373006] using this

noncomputable def w018343 : Pair where
  K := w747048 k
  M := k + 1
  x := w348401 k
  x_zero := by simp [w348401]
  x_ne := w044324 k
  w501751 := w321898 k
  n := k
  evalEqPoly := w196163 k
  r := 1
  g := fun _ => w373006 k
  deg := fun _ => k + 2
  homogeneous := fun _ => w374087 k
  proper := ⟨0, by
    simp only [w373006, map_prod, aeval_X]
    exact Finset.prod_ne_zero_iff.2 fun i _ => w044324 k i⟩

end Arithmetic.V.w159965
end

/- P.M72177 -/
section
noncomputable section
namespace Arithmetic.V.MatrixLinearIndependentCondition.PosMatSubD
open AbcStatement MvPolynomial

section Value
variable {K F : Type} [Field K] [Field F] (z : PtA K F)

theorem evalEqC {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := dif_pos h

theorem valEqZero2 : z.val 0 = 0 := by rw [evalEqC z (zero_mem _)]; exact map_zero z.φ

theorem valEqOne : z.val 1 = 1 := by rw [evalEqC z (one_mem _)]; exact map_one z.φ

theorem addNeRat {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [evalEqC z ha, evalEqC z hb, evalEqC z (add_mem ha hb), ← map_add]; rfl

theorem algMap2 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [evalEqC z ha, evalEqC z hb, evalEqC z (mul_mem ha hb), ← map_mul]; rfl

theorem v855644 {a : K} (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, valEqOne]
  | succ n ih => rw [pow_succ, pow_succ, algMap2 z (pow_mem ha n) ha, ih]

theorem v009364 (n : ℕ) : z.val (n : K) = n := by
  induction n with
  | zero => rw [Nat.cast_zero, Nat.cast_zero, valEqZero2]
  | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, addNeRat z (natCast_mem _ n) (one_mem _), ih, valEqOne]

theorem v082918 {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i, g i ∈ z.A) :
    z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.sum_empty, valEqZero2]
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, addNeRat z (h a) (sum_mem fun i _ => h i), ih]

theorem w427006 {ι : Type} (s : Finset ι) (g : ι → K) (h : ∀ i, g i ∈ z.A) :
    z.val (∏ i ∈ s, g i) = ∏ i ∈ s, z.val (g i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.prod_empty, Finset.prod_empty, valEqOne]
  · intro a s ha ih
    rw [Finset.prod_insert ha, Finset.prod_insert ha, algMap2 z (h a) (prod_mem fun i _ => h i), ih]

theorem v122144 {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) (h0 : a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ ∧ z.val a ≠ 0 := by
  have h : z.val a * z.val a⁻¹ = 1 := by rw [← algMap2 z ha ha', mul_inv_cancel₀ h0, valEqOne]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩

theorem w921950 {σ : Type} (ξ : σ → K) (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    aeval ξ p ∈ z.A ∧ z.val (aeval ξ p) = aeval (fun i => z.val (ξ i)) p := by
  let w714578 : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval w714578 p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval w714578 p).2
  refine ⟨hmem, ?_⟩
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval w714578 p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ w714578) = fun i => z.val (ξ i) := funext fun i => (evalEqC z (hξ i)).symm
  rw [evalEqC z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

end Value

section Cover
variable (P : Pair) {F : Type} [Field F] (z : PtA P.K F)

theorem w484975 (hx : ∀ b, P.x b ∈ z.A) (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (b : Fin (P.M + 1))
    (p : MvPolynomial (Fin (P.M + 1)) ℤ) :
    w806722 P b p ∈ z.A ∧ z.val (w806722 P b p) = aeval (fun i => z.val (P.x i) / z.val (P.x b)) p := by
  have hξ : ∀ i, P.x i / P.x b ∈ z.A := fun i => by rw [div_eq_mul_inv]; exact mul_mem (hx i) (hxi b)
  obtain ⟨h1, h2⟩ := w921950 z _ hξ p
  refine ⟨h1, ?_⟩
  have h3 : (fun i => z.val (P.x i / P.x b)) = fun i => z.val (P.x i) / z.val (P.x b) := by
    funext i
    rw [div_eq_mul_inv (P.x i), algMap2 z (hx i) (hxi b), (v122144 z (hx b) (hxi b) (P.x_ne b)).1,
      div_eq_mul_inv (z.val (P.x i))]
  rw [w806722, h2, h3]

theorem w768791 {m k N : ℕ} {f : Fin N → P.K} (C : v748001 P m k f) (hx : ∀ b, P.x b ∈ z.A)
    (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (b : Fin (P.M + 1)) :
    ∑ t with C.chartA t = b, aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.r t * C.s t) = (C.den : F) := by
  rw [← v009364 z C.den, ← C.partition b,
    v082918 z _ (fun t => w806722 P b (C.r t * C.s t)) fun t => (w484975 P z hx hxi b _).1]
  exact Finset.sum_congr rfl fun t _ => ((w484975 P z hx hxi b _).2).symm

theorem w907692 {m k N : ℕ} {f : Fin N → P.K} (C : v748001 P m k f) (hx : ∀ b, P.x b ∈ z.A)
    (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (hf : ∀ i, f i ∈ z.A) (hJA : ∀ t a l, P.w965591 (C.u t a l) ∈ z.A)
    (t : Fin C.msLeVolume) (i : Fin N) :
    aeval (fun j => z.val (P.x j) / z.val (P.x (C.chartA t))) (C.s t) *
        (z.val (f i) / z.val (P.x (C.chartA t)) ^ k) =
      ∑ a, aeval (fun j => z.val (P.x j) / z.val (P.x (C.chartA t))) (C.c t i a) *
        ∏ l, z.val (P.w965591 (C.u t a l)) := by
  have he : f i / P.x (C.chartA t) ^ k = f i * (P.x (C.chartA t))⁻¹ ^ k := by rw [inv_pow, div_eq_mul_inv]
  have hm : f i / P.x (C.chartA t) ^ k ∈ z.A := by rw [he]; exact mul_mem (hf i) (pow_mem (hxi _) k)
  have hL : z.val (w806722 P (C.chartA t) (C.s t) * (f i / P.x (C.chartA t) ^ k)) =
      aeval (fun j => z.val (P.x j) / z.val (P.x (C.chartA t))) (C.s t) *
        (z.val (f i) / z.val (P.x (C.chartA t)) ^ k) := by
    rw [algMap2 z (w484975 P z hx hxi _ _).1 hm, (w484975 P z hx hxi _ _).2, he,
      algMap2 z (hf i) (pow_mem (hxi _) k), v855644 z (hxi _), (v122144 z (hx _) (hxi _) (P.x_ne _)).1,
      div_eq_mul_inv (z.val (f i)), inv_pow]
  have hR : z.val (∑ a, w806722 P (C.chartA t) (C.c t i a) * ∏ l, P.w965591 (C.u t a l)) =
      ∑ a, aeval (fun j => z.val (P.x j) / z.val (P.x (C.chartA t))) (C.c t i a) *
        ∏ l, z.val (P.w965591 (C.u t a l)) := by
    rw [v082918 z _ (fun a => w806722 P (C.chartA t) (C.c t i a) * ∏ l, P.w965591 (C.u t a l))
      fun a => mul_mem (w484975 P z hx hxi _ _).1 (prod_mem fun l _ => hJA t a l)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [algMap2 z (w484975 P z hx hxi _ _).1 (prod_mem fun l _ => hJA t a l), (w484975 P z hx hxi _ _).2,
      w427006 z _ _ fun l => hJA t a l]
  rw [← hL, ← hR, C.expand t i]

theorem w737646 {m k N : ℕ} {f : Fin N → P.K} (C : v748001 P m k f) (hx : ∀ b, P.x b ∈ z.A)
    (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (hu : ∀ t a l i, C.u t a l i ∈ z.A) (hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A)
    (t : Fin C.msLeVolume) (a : Fin C.algMapIff) (l : Fin m) (i : Fin P.n) (j : Fin P.r) :
    z.val (C.u t a l i) ≠ 0 ∧ ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
      aeval (fun j => z.val (P.x j) / z.val (P.x (C.chartA t))) (C.s t) *
          aeval (fun j => z.val (P.x j) / z.val (P.x (C.chartA t))) (P.g j) ^ n * z.val (C.u t a l i) =
        aeval (fun j => z.val (P.x j) / z.val (P.x (C.chartA t))) p ∧
      aeval (fun j => z.val (P.x j) / z.val (P.x (C.chartA t))) (C.s t) *
          aeval (fun j => z.val (P.x j) / z.val (P.x (C.chartA t))) (P.g j) ^ n * (z.val (C.u t a l i))⁻¹ =
        aeval (fun j => z.val (P.x j) / z.val (P.x (C.chartA t))) p' := by
  obtain ⟨hu0, hj⟩ := C.unit t a l i
  obtain ⟨n, p, p', e1, e2⟩ := hj j
  have hvAux := v122144 z (hu t a l i) (hui t a l i) hu0
  refine ⟨hvAux.2, n, p, p', ?_, ?_⟩
  · have h := congrArg z.val e1
    rw [algMap2 z (w484975 P z hx hxi _ _).1 (hu t a l i), (w484975 P z hx hxi _ _).2,
      (w484975 P z hx hxi _ _).2, map_mul, map_pow] at h
    exact h
  · have h := congrArg z.val e2
    rw [algMap2 z (w484975 P z hx hxi _ _).1 (hui t a l i), (w484975 P z hx hxi _ _).2,
      (w484975 P z hx hxi _ _).2, map_mul, map_pow, hvAux.1] at h
    exact h

end Cover

end Arithmetic.V.MatrixLinearIndependentCondition.PosMatSubD
end
end

/- P.M07304 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open MvPolynomial WVD APF.PPM.WCP
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

structure TotalTop (R : Type) [CommRing R] [Algebra K R] (s H : ℕ) where
  F : ℕ → Submodule K R
  mono : Monotone F
  one : (1 : R) ∈ F 0
  mul : ∀ {a b x y}, x ∈ F a → y ∈ F b → x * y ∈ F (a + b)
  fin : ∀ D, Module.Finite K (F D) ∧ Module.finrank K (F D) ≤ H * (D + 1) ^ s
abbrev w632181 (R : Type) [CommRing R] (s m : ℕ) := MvPolynomial (Fin s × Fin m) R
def w125640 {s m : ℕ} (i : Fin s) (v : Fin s × Fin m) : ℕ := if v.1 = i then p ^ (v.2 + 1 : ℕ) else 0
def w944057 {s m : ℕ} (v : Fin s × Fin m) : ℕ := (v.2 + 1) * p ^ (v.2 + 1 : ℕ)
def w733208 {R σ : Type} [CommRing R] [Algebra K R] (x : σ → R) (P : MvPolynomial σ (WittVector p K)) : R :=
  eval₂ ((algebraMap K R).comp (WittVector.constantCoeff (p := p) (R := K))) x P
def wittVec22 {A σ : Type} [CommRing A] [Algebra K A] (x : σ → WittVector p A) (P : MvPolynomial σ (WittVector p K)) : WittVector p A :=
  eval₂ (WVD.coeffEqSupp p K A) x P
def inlE {A : Type} [CommRing A] {m : ℕ} (x₀ : A) (y : Fin m → A) : WittVector p A :=
  WittVector.mk p fun j => match j with | 0 => x₀ | j + 1 => if h : j < m then y ⟨j, h⟩ else 0
structure v883623 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalTop K R s H) (g : ℕ) (y : R) (ξ : Fin s → R) where
  i₀ : Fin s
  P : MvPolynomial (Option (Fin s)) (WittVector p K)
  u : R
  u' : R
  deg : P.totalDegree < g
  mem : y ∈ Φ.F 1 ∧ (∀ i, ξ i ∈ Φ.F 1) ∧ u ∈ Φ.F 1 ∧ u' ∈ Φ.F 1
  zero : w733208 p K (fun o : Option (Fin s) => o.elim y ξ) P = 0
  hu : u * w733208 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none P) = 1
  hu' : u' * w733208 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some i₀) P) = 1
def v883623.M {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : TotalTop K R s H} {g : ℕ} {y : R} {ξ : Fin s → R} (E : v883623 p K Φ g y ξ) : R := -(E.u * w733208 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv (some E.i₀) E.P))
def v883623.M' {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : TotalTop K R s H} {g : ℕ} {y : R} {ξ : Fin s → R} (E : v883623 p K Φ g y ξ) : R := -(E.u' * w733208 p K (fun o : Option (Fin s) => o.elim y ξ) (pderiv none E.P))
structure v370472 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalTop K R s H) (g : ℕ) (B : Type) where
  ξ : B → Fin s → R
  finIdx : B → Fin s → R
  inv : ∀ β i, ξ β i * finIdx β i = 1 ∧ ξ β i ∈ Φ.F 1 ∧ finIdx β i ∈ Φ.F 1
  root : B
  par : B → B
  rk : B → ℕ
  w768924 : ∀ β, rk β ≤ s
  w947049 : rk root = 0
  pos : B → Fin s
  E : ∀ β, β ≠ root → v883623 p K Φ g (ξ (par β) (pos β)) (ξ β)
  step : ∀ β h, rk (par β) < rk β ∧ (E β h).i₀ = pos β ∧ ∀ i ≠ pos β, ξ (par β) i = ξ β i
  jac : B → R
  w075627 : jac root = 1
  w270071 : ∀ β h, jac β = jac (par β) * (E β h).M
structure v370472.Pt {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} {Φ : TotalTop K R s H} {g : ℕ} {B : Type} (𝒯 : v370472 p K Φ g B) (m : ℕ) (A : Type) [CommRing A] [Algebra K A] where
  f : R →ₐ[K] A
  x : B → Fin s → WittVector p A
  subMemL : ∀ β i, (x β i).coeff 0 = f (𝒯.ξ β i)
  statement_eq_proof_type : ∀ β ≠ 𝒯.root, ∀ i ≠ 𝒯.pos β, ∀ j ≤ m, (x (𝒯.par β) i).coeff j = (x β i).coeff j
  rel : ∀ β h, ∀ j ≤ m, (wittVec22 p K (fun o : Option (Fin s) => o.elim (x (𝒯.par β) (𝒯.pos β)) (x β)) (𝒯.E β h).P).coeff j = 0
def w537215 (R : Type) [CommRing R] {s : ℕ} (m : ℕ) (e : Fin s → ℤ) (i₀ : Fin s) : w632181 R s m →ₐ[R] w632181 R s m :=
  aeval fun v => ((inlE p (A := w632181 R s m) 1 (fun j => X (i₀, j)) ^ (e v.1  %  (p : ℤ) ^ m).toNat *
    (if v.1 = i₀ then 1 else inlE p (A := w632181 R s m) 1 fun j => X (v.1, j)) : WittVector p (w632181 R s m))).coeff (v.2 + 1)

def w286904 : Prop := ∀ (s g H l c' : ℕ) (B R : Type) [Fintype B] [CommRing R] [Algebra K R]
  (Φ : TotalTop K R s H) (𝒯 : v370472 p K Φ g B), 0 < s → 0 < g → 0 < H → 2 * 2 ^ l ≤ p →
  100 * Fintype.card B * H * (2000 * g * s ^ 3) ^ s < 2 ^ c' →
  let m := 2 ^ l; let c := 4 * c'
  ∃ (Q : psIdl K fun _ : Fin s => m + 1) (q : B → w632181 R s m), Q ≠ 0 ∧ Q ∈ smDep p _ K 1 (s * (l + c + 1) : ℕ) ∧
    (∀ β, (∀ b, (q β).coeff b ∈ Φ.F (27 * g * s ^ 2 * c * p ^ m)) ∧ PolyH (w944057 p) ((m * s * (l + c) + c) * p ^ m) (q β) ∧
      ∀ e i₀, PolyH (w125640 p i₀) ((l + c + ∑ i, (e i).natAbs) * p ^ m) (w537215 p R m e i₀ (q β))) ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (z : 𝒯.Pt p K m A) (β : B),
      APF.PPM.WCP.ev K _ (z.x 𝒯.root) Q = z.f (𝒯.jac β * ∏ i, 𝒯.ξ β i) ^ (l * p ^ m) *
        eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff (v.2 + 1) * z.f (𝒯.finIdx β v.1) ^ p ^ (v.2 + 1 : ℕ)) (q β)


end Arithmetic.submoduleMatrix.elim2
end
end

/- P.M04866 -/
section
noncomputable section
namespace Arithmetic.V.valAuxL.w442329
open Finset w094451

variable (S : JetSystem)

theorem w232360 {F : Type} [Field F] {x : S.σ ⊕ S.ν → F} {v : S.σ → S.σ ⊕ S.ν → F}
    (h : S.OrderHypotheses x v) {lead : S.B → S.σ} (hl : S.w892719 lead) (hN : S.w192684 lead x) (k : S.Frame)
    (hI : ∀ t, S.β (k.2.1 t) = S.β (.inl t))
    (hlead : ∀ s, lead (S.β (.inl s)) = s → k.2.1 s = k.1 (S.β (.inl s)))
    (hxb : ∀ s, x (k.1 (S.β (.inl s))) ≠ 0) (hu : ∀ t, S.w794167 lead x k t ≠ 0) :
    v015178 S v k.2.1 =
      (∏ s, x (k.1 (S.β (.inl s)))) * (∏ t, S.w794167 lead x k t) * S.w105166 lead x v k := by
  classical
  set I := k.2.1
  have hlt : ∀ r t, lead (S.β (.inl r)) = r → lead (S.β (.inl t)) = t → S.β (.inl t) = S.β (.inl r) → t = r :=
    fun r t hr ht hb => by rw [← hr, ← ht, hb]
  have hll : ∀ t, lead (S.β (.inl (lead (S.β (.inl t))))) = lead (S.β (.inl t)) := fun t => by rw [hl t]
  have w246029 : ∀ t, I (lead (S.β (.inl t))) = k.1 (S.β (.inl t)) := fun t => by
    rw [hlead _ (hll t), hl t]
  set L : Matrix S.σ S.σ F := Matrix.of fun r s' => if lead (S.β (.inl r)) = r then
    (if S.β (.inl s') = S.β (.inl r) then x (.inl s') else 0) else (if r = s' then 1 else 0) with hL
  set A : Matrix S.σ S.σ F := Matrix.of fun s t => v s (I t) with hA
  set R : Matrix S.σ S.σ F := Matrix.of fun t' t => (if t' = t then 1 else 0) -
    (if lead (S.β (.inl t)) = t then 0 else
      if t' = lead (S.β (.inl t)) then x (I t) / x (k.1 (S.β (.inl t))) else 0) with hR
  have w569935 : ∀ r t, (L * A) r t = if lead (S.β (.inl r)) = r then
      (if S.β (.inl t) = S.β (.inl r) then x (I t) else 0) else v r (I t) := by
    intro r t
    rw [Matrix.mul_apply]
    by_cases hr : lead (S.β (.inl r)) = r
    · simp only [hL, hA, Matrix.of_apply, hr, if_true, ite_mul, zero_mul]
      rw [← Finset.sum_filter, w109393 S h, hI t]
    · simp [hL, hA, hr, ite_mul]
  have w398792 : ∀ r t, (L * A * R) r t = (L * A) r t - (if lead (S.β (.inl t)) = t then 0 else
      (L * A) r (lead (S.β (.inl t))) * (x (I t) / x (k.1 (S.β (.inl t))))) := by
    intro r t
    rw [Matrix.mul_apply]
    by_cases ht : lead (S.β (.inl t)) = t
    · simp [hR, ht]
    · simp [hR, ht, mul_sub, Finset.sum_sub_distrib]
  set p : S.σ → Prop := fun s => lead (S.β (.inl s)) ≠ s
  set e := Equiv.sumCompl p
  have w454687 : L.det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self e, ← Matrix.fromBlocks_toBlocks (L.submatrix e e)]
    have h12 : (L.submatrix e e).toBlocks₁₂ = 0 := by
      ext r s'
      have hr : ¬ lead (S.β (.inl r.1)) = r.1 := r.2
      have hrs : r.1 ≠ s'.1 := fun hh => r.2 (hh ▸ (not_not.mp s'.2))
      simp [Matrix.toBlocks₁₂, e, hL, hr, hrs]
    have h11Aux : (L.submatrix e e).toBlocks₁₁ = 1 := by
      ext r s'
      have hr : ¬ lead (S.β (.inl r.1)) = r.1 := r.2
      simp [Matrix.toBlocks₁₁, e, hL, hr, Matrix.one_apply, Subtype.ext_iff]
    have memComplSingletonIff_2 : (L.submatrix e e).toBlocks₂₂ = 1 := by
      ext r s'
      have hr : lead (S.β (.inl r.1)) = r.1 := not_not.mp r.2
      have hs : lead (S.β (.inl s'.1)) = s'.1 := not_not.mp s'.2
      simp only [Matrix.toBlocks₂₂, e, hL, Matrix.of_apply, Matrix.submatrix_apply, Equiv.sumCompl_apply_inr,
        hr, if_true, Matrix.one_apply, Subtype.ext_iff]
      by_cases hrs : r.1 = s'.1
      · have h1 := hN.2 r.1
        rw [hr] at h1
        simp [← hrs, h1]
      · have hb : ¬ S.β (.inl s'.1) = S.β (.inl r.1) := fun hb => hrs (hlt _ _ hr hs hb).symm
        simp [hrs, hb]
    rw [h12, Matrix.det_fromBlocks_zero₁₂, h11Aux, memComplSingletonIff_2]
    simp
  have w296507 : R.det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self e, ← Matrix.fromBlocks_toBlocks (R.submatrix e e)]
    have h12 : (R.submatrix e e).toBlocks₁₂ = 0 := by
      ext r s'
      have hs : lead (S.β (.inl s'.1)) = s'.1 := not_not.mp s'.2
      have hrs : r.1 ≠ s'.1 := fun hh => r.2 (hh ▸ hs)
      simp [Matrix.toBlocks₁₂, e, hR, hs, hrs]
    have h11Aux : (R.submatrix e e).toBlocks₁₁ = 1 := by
      ext r s'
      have hs : ¬ lead (S.β (.inl s'.1)) = s'.1 := s'.2
      have hrlImpl : r.1 ≠ lead (S.β (.inl s'.1)) := fun hh => r.2 (by rw [hh, hll])
      simp [Matrix.toBlocks₁₁, e, hR, hs, hrlImpl, Matrix.one_apply, Subtype.ext_iff]
    have memComplSingletonIff_2 : (R.submatrix e e).toBlocks₂₂ = 1 := by
      ext r s'
      have hs : lead (S.β (.inl s'.1)) = s'.1 := not_not.mp s'.2
      simp [Matrix.toBlocks₂₂, e, hR, hs, Matrix.one_apply, Subtype.ext_iff]
    rw [h12, Matrix.det_fromBlocks_zero₁₂, h11Aux, memComplSingletonIff_2]
    simp
  set M := (L * A * R).submatrix e e with hM
  have h21 : M.toBlocks₂₁ = 0 := by
    ext r t
    have hr : lead (S.β (.inl r.1)) = r.1 := not_not.mp r.2
    have ht : ¬ lead (S.β (.inl t.1)) = t.1 := t.2
    simp only [hM, Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.submatrix_apply, e, Equiv.sumCompl_apply_inr,
      Equiv.sumCompl_apply_inl, w398792, w569935, hr, ht, if_true, if_false, Matrix.zero_apply, hl t.1, w246029]
    split_ifs
    · field_simp [hxb t.1]; ring
    · simp
  have memComplSingletonIff_2 : M.toBlocks₂₂ = Matrix.diagonal fun r => x (k.1 (S.β (.inl r.1))) := by
    ext r t
    have hr : lead (S.β (.inl r.1)) = r.1 := not_not.mp r.2
    have ht : lead (S.β (.inl t.1)) = t.1 := not_not.mp t.2
    simp only [hM, Matrix.toBlocks₂₂, Matrix.of_apply, Matrix.submatrix_apply, e, Equiv.sumCompl_apply_inr,
      w398792, w569935, hr, ht, if_true, sub_zero, Matrix.diagonal_apply, Subtype.ext_iff]
    by_cases hrtImpl : r.1 = t.1
    · have h1 := hlead t.1 ht
      simp [hrtImpl, h1]
    · have hb : ¬ S.β (.inl t.1) = S.β (.inl r.1) := fun hb => hrtImpl (hlt _ _ hr ht hb).symm
      simp [hrtImpl, Ne.symm hrtImpl, hb]
  have h11Aux : ∀ s t : {s // p s}, M.toBlocks₁₁ s t =
      v s.1 (I t.1) - v s.1 (k.1 (S.β (.inl t.1))) * (x (I t.1) / x (k.1 (S.β (.inl t.1)))) := by
    intro s t
    have hs : ¬ lead (S.β (.inl s.1)) = s.1 := s.2
    have ht : ¬ lead (S.β (.inl t.1)) = t.1 := t.2
    simp only [hM, Matrix.toBlocks₁₁, Matrix.of_apply, Matrix.submatrix_apply, e, Equiv.sumCompl_apply_inl,
      w398792, w569935, hs, ht, if_false, w246029]
  have hJA : S.w105166 lead x v k =
      (∏ t : {s // p s}, (x (k.1 (S.β (.inl t.1))) * S.w794167 lead x k t)⁻¹) * M.toBlocks₁₁.det := by
    rw [JetSystem.w105166, ← Matrix.det_mul_row]
    congr 1
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, h11Aux]
    have hx := hxb t.1
    have hut := hu t
    field_simp
    ring
  have w152692 : A.det = M.toBlocks₁₁.det * ∏ r : {s // ¬ p s}, x (k.1 (S.β (.inl r.1))) := by
    have e1 : (L * A * R).det = A.det := by rw [Matrix.det_mul, Matrix.det_mul, w454687, w296507]; ring
    have hM' := Matrix.fromBlocks_toBlocks M
    rw [← e1, ← Matrix.det_submatrix_equiv_self e, ← hM]
    conv_lhs => rw [← hM']
    rw [h21, Matrix.det_fromBlocks_zero₂₁, memComplSingletonIff_2, Matrix.det_diagonal]
  have hprodA : ∏ s, x (k.1 (S.β (.inl s))) = (∏ t : {s // p s}, x (k.1 (S.β (.inl t.1)))) *
      ∏ r : {s // ¬ p s}, x (k.1 (S.β (.inl r.1))) := by
    rw [← Equiv.prod_comp e, Fintype.prod_sum_type]
    rfl
  have hNeA : ∏ t : {s // p s}, (x (k.1 (S.β (.inl t.1))) * S.w794167 lead x k t) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun t _ => mul_ne_zero (hxb t.1) (hu t)
  have w342205 : M.toBlocks₁₁.det =
      (∏ t : {s // p s}, (x (k.1 (S.β (.inl t.1))) * S.w794167 lead x k t)) * S.w105166 lead x v k := by
    rw [hJA, ← mul_assoc, ← Finset.prod_mul_distrib]
    simp only [mul_inv_cancel₀ (mul_ne_zero (hxb _) (hu _)), Finset.prod_const_one, one_mul]
  show A.det = _
  rw [w152692, w342205, hprodA, Finset.prod_mul_distrib]
  ring

end Arithmetic.V.valAuxL.w442329
end
end

/- P.M32015 -/
section
namespace Arithmetic.V.w159965

open MvPolynomial AbcStatement

variable (k : ℕ)

theorem v687924 {K : Type} [Field K] [Algebra ℚ K] (D : Derivation ℚ K K) {a b : K} (ha : a ≠ 0)
    (hb : b ≠ 0) : D (a / b) / (a / b) = D a / a - D b / b := by
  have h := D.leibniz (a / b) b
  rw [div_mul_cancel₀ a hb, smul_eq_mul, smul_eq_mul] at h
  have key : D (a / b) = (D a - a / b * D b) / b := by
    rw [eq_div_iff hb]
    linear_combination -h
  rw [key]
  field_simp

theorem w355453 {K : Type} [Field K] (d w v : Fin k → K) (hd : ∀ i, d i ≠ 0) :
    (Matrix.of fun i j => (if i = j then d i else 0) + w i * v j).det =
      (∏ i, d i) * (1 + ∑ i, v i * (w i / d i)) := by
  have h : (Matrix.of fun i j => (if i = j then d i else 0) + w i * v j) =
      Matrix.diagonal d * (1 + Matrix.replicateCol (Fin 1) (fun i => w i / d i) * Matrix.replicateRow (Fin 1) v) := by
    ext i j
    rw [Matrix.diagonal_mul]
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.replicateCol_apply,
      Matrix.replicateRow_apply, Finset.univ_unique, Finset.sum_singleton]
    split_ifs with hij
    · subst hij; field_simp [hd i]
    · field_simp [hd i]; ring
  rw [h, Matrix.det_mul, Matrix.det_diagonal]
  congr 1
  have h1 := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1) (fun i => w i / d i) v
  rw [dotProduct] at h1
  convert h1 using 3
  ext i j
  simp [Matrix.mul_apply]

section w639649

variable {k}

theorem w969271 (j : Fin k) : w196163 k j (w348401 k 0) = 0 := by
  simp [w348401]

theorem w202738 (i j : Fin k) :
    w196163 k j (w348401 k i.castSucc.succ) = if i = j then 1 else 0 := by
  rw [w348401, w510092, w818083]

theorem w406671 (j : Fin k) : w196163 k j (w348401 k (Fin.last (k + 1))) = -1 := by
  simp [w348401, w818083]

end w639649

def w700453 : Fin (k + 2) → Fin k → Fin (k + 2) × Fin (k + 2) :=
  Fin.cases (fun j => (j.castSucc.succ, Fin.last (k + 1)))
    (Fin.lastCases (motive := fun _ => Fin k → Fin (k + 2) × Fin (k + 2)) (fun j => (j.castSucc.succ, 0))
      (fun m j => if j = m then (Fin.last (k + 1), 0) else (j.castSucc.succ, 0)))

noncomputable def w278216 (o : Fin (k + 2)) (j : Fin k) : w747048 k :=
  w348401 k (w700453 k o j).1 / w348401 k (w700453 k o j).2

def w089386 (o : Fin (k + 2)) : ℚ := if o = Fin.last (k + 1) then 1 else -1

section SubgroupCoreConditionCondition

variable {k}

theorem w388797 (i j : Fin k) :
    w196163 k j (w348401 k i.castSucc.succ) / w348401 k i.castSucc.succ =
      if i = j then (w348401 k i.castSucc.succ)⁻¹ else 0 := by
  rw [w202738]; split_ifs <;> simp

theorem w124610 (j : Fin k) :
    w196163 k j (w348401 k (Fin.last (k + 1))) / w348401 k (Fin.last (k + 1)) =
      -(w348401 k (Fin.last (k + 1)))⁻¹ := by
  rw [w406671, neg_div, one_div]

theorem w516811 : w348401 k 0 = 1 := by simp [w348401]

theorem w410869 : ∏ i, w348401 k i =
    (∏ i : Fin k, w348401 k i.castSucc.succ) * w348401 k (Fin.last (k + 1)) := by
  rw [Fin.prod_univ_succ, Fin.prod_univ_castSucc, w516811, one_mul, Fin.succ_last]

theorem w481297 : ∑ i : Fin k, w348401 k i.castSucc.succ =
    -1 - w348401 k (Fin.last (k + 1)) := by
  have h := w337045 k
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, w516811, Fin.succ_last] at h
  linear_combination h

theorem w492845 : ∏ i : Fin k, w348401 k i.castSucc.succ ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => w044324 k _

theorem w799382 (o : Fin (k + 2)) (i j : Fin k) :
    w196163 k j (w278216 k o i) / w278216 k o i =
      w196163 k j (w348401 k (w700453 k o i).1) / w348401 k (w700453 k o i).1 -
        w196163 k j (w348401 k (w700453 k o i).2) / w348401 k (w700453 k o i).2 :=
  v687924 _ (w044324 k _) (w044324 k _)

theorem w555573 (o : Fin (k + 2)) :
    (Matrix.of fun i j => w196163 k j (w278216 k o i) / w278216 k o i).det * ∏ i, w348401 k i =
      w089386 k o * w348401 k o := by
  have hs0 := w044324 k (Fin.last (k + 1))
  have ht0Aux : ∀ i : Fin k, (w348401 k i.castSucc.succ)⁻¹ ≠ 0 :=
    fun i => inv_ne_zero (w044324 k _)
  have hP := w492845 (k := k)
  rw [w410869]
  induction o using Fin.cases with
  | zero =>
    have hM : (Matrix.of fun i j => w196163 k j (w278216 k 0 i) / w278216 k 0 i) =
        Matrix.of fun i j => (if i = j then (w348401 k i.castSucc.succ)⁻¹ else 0) +
          (w348401 k (Fin.last (k + 1)))⁻¹ * 1 := by
      ext i j
      rw [Matrix.of_apply, Matrix.of_apply, w799382]
      simp only [w700453, Fin.cases_zero]
      rw [w388797, w124610]
      ring
    have h0 : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := fun h => by simpa using congrArg Fin.val h
    rw [hM, w355453 k _ _ _ ht0Aux, Finset.prod_inv_distrib, w089386, if_neg h0, w516811]
    have hS : ∑ i : Fin k, 1 * ((w348401 k (Fin.last (k + 1)))⁻¹ / (w348401 k i.castSucc.succ)⁻¹) =
        (∑ i : Fin k, w348401 k i.castSucc.succ) / w348401 k (Fin.last (k + 1)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      field_simp
    rw [hS, w481297]
    field_simp
    ring
  | succ o =>
    induction o using Fin.lastCases with
    | last =>
      have hM : (Matrix.of fun i j => w196163 k j (w278216 k (Fin.last k).succ i) /
            w278216 k (Fin.last k).succ i) =
          Matrix.of fun i j => (if i = j then (w348401 k i.castSucc.succ)⁻¹ else 0) + 0 * 0 := by
        ext i j
        rw [Matrix.of_apply, Matrix.of_apply, w799382]
        simp only [w700453, Fin.cases_succ, Fin.lastCases_last]
        rw [w388797, w969271]
        ring
      rw [hM, w355453 k _ _ _ ht0Aux, Finset.prod_inv_distrib, w089386, if_pos (Fin.succ_last k)]
      rw [Fin.succ_last]
      simp only [zero_mul, zero_div, Finset.sum_const_zero, add_zero, mul_one, Rat.cast_one, one_mul]
      field_simp
    | cast m =>
      have hM : (Matrix.of fun i j => w196163 k j (w278216 k m.castSucc.succ i) /
            w278216 k m.castSucc.succ i) =
          Matrix.of fun i j => (if i = j then (w348401 k i.castSucc.succ)⁻¹ else 0) +
            (if i = m then 1 else 0) * (-(w348401 k (Fin.last (k + 1)))⁻¹ -
              if j = m then (w348401 k m.castSucc.succ)⁻¹ else 0) := by
        ext i j
        rw [Matrix.of_apply, Matrix.of_apply, w799382]
        simp only [w700453, Fin.cases_succ, Fin.lastCases_castSucc]
        by_cases himAux : i = m
        · subst himAux
          simp only [if_true]
          rw [w124610, w969271]
          by_cases hij : i = j
          · subst hij; simp
          · simp [hij, Ne.symm hij]
        · simp only [if_neg himAux]
          rw [w388797, w969271]
          ring
      have hNeA : m.castSucc.succ ≠ Fin.last (k + 1) := by
        rw [← Fin.succ_last]; exact fun h => (Fin.castSucc_lt_last m).ne (Fin.succ_injective _ h)
      rw [hM, w355453 k _ _ _ ht0Aux, Finset.prod_inv_distrib, w089386, if_neg hNeA]
      have hS : ∑ i : Fin k, (-(w348401 k (Fin.last (k + 1)))⁻¹ -
            if i = m then (w348401 k m.castSucc.succ)⁻¹ else 0) *
            ((if i = m then 1 else 0) / (w348401 k i.castSucc.succ)⁻¹) =
          (-(w348401 k (Fin.last (k + 1)))⁻¹ - (w348401 k m.castSucc.succ)⁻¹) *
            w348401 k m.castSucc.succ := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro i _ hi; simp [hi]
        · simp
      rw [hS]
      have hm0 := w044324 k m.castSucc.succ
      field_simp
      ring

theorem w524214 (o : Fin (k + 2)) :
    @Eq (w747048 k) ((w018343 k).w965591 (w278216 k o))
      (w089386 k o * w348401 k o / ∏ i, w348401 k i) :=
  eq_div_of_mul_eq (Finset.prod_ne_zero_iff.2 fun i _ => w044324 k i)
    (w555573 o)

end SubgroupCoreConditionCondition

end Arithmetic.V.w159965
end

/- P.M07374 -/
section
noncomputable section
namespace Arithmetic.V.MatrixLinearIndependentCondition.PosMatSubD
open AbcStatement NumberField MvPolynomial

theorem w306198 {σ L : Type} [CommRing L] {g : MvPolynomial σ ℤ} {d : ℕ}
    (hg : g.IsHomogeneous d) (c : L) (y : σ → L) : aeval (fun i => c * y i) g = c ^ d * aeval y g := by
  conv_lhs => rw [g.as_sum]
  conv_rhs => rw [g.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i ∈ s.support, s i = d := by
    have := hg (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring

section primeAlgNumbers
variable {F : Type} [Field F] [NumberField F]

theorem w789708 (w : FinitePlace F) (n : ℤ) : w (n : F) ≤ 1 := by
  have h : ((n : 𝓞 F) : F) = n := by simp
  rw [← h, ← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one F w.maximalIdeal _

theorem w479527 (w : FinitePlace F) (n : ℕ) : w (n : F) ≤ 1 := by
  simpa using w789708 w (n : ℤ)

theorem w058067 (w : FinitePlace F) {σ : Type} (ξ : σ → F) (hξ : ∀ i, w (ξ i) ≤ 1)
    (p : MvPolynomial σ ℤ) : w (aeval ξ p) ≤ 1 := by
  induction p using MvPolynomial.induction_on
  next a =>
    rw [aeval_C, algebraMap_int_eq, eq_intCast]
    exact w789708 w a
  next p q hp hq =>
    rw [map_add]
    exact (FinitePlace.add_le w _ _).trans (max_le hp hq)
  next p i hp =>
    rw [map_mul, aeval_X, map_mul]
    calc w (aeval ξ p) * w (ξ i) ≤ 1 * 1 := mul_le_mul hp (hξ i) (apply_nonneg _ _) zero_le_one
      _ = 1 := one_mul 1

theorem w266678 (w : FinitePlace F) {ι : Type} (s : Finset ι) (g : ι → F) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i ∈ s, w (g i) ≤ M) : w (∑ i ∈ s, g i) ≤ M :=
  Finset.sum_induction g (fun v => w v ≤ M) (fun a b ha hb => (FinitePlace.add_le w a b).trans (max_le ha hb))
    (by simpa using hM) h

theorem w823990 (w : InfinitePlace F) (n : ℤ) : w (n : F) = |(n : ℝ)| := by
  rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]

theorem w646200 (w : InfinitePlace F) (n : ℕ) : w (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

end primeAlgNumbers

theorem w845271 {σ : Type} (p : MvPolynomial σ ℤ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (F : Type) [Field F] [NumberField F] (w : InfinitePlace F) (ξ : σ → F),
      (∀ i, w (ξ i) ≤ 1) → w (aeval ξ p) ≤ L := by
  induction p using MvPolynomial.induction_on
  next a =>
    refine ⟨|(a : ℝ)|, abs_nonneg _, ?_⟩
    intro F _ _ w ξ _
    exact (show w (aeval ξ (C a)) = |(a : ℝ)| by
      rw [aeval_C, algebraMap_int_eq, eq_intCast, w823990]).le
  next p q ihp ihq =>
    obtain ⟨L₁, h₁, hp⟩ := ihp
    obtain ⟨L₂, h₂, hq⟩ := ihq
    refine ⟨L₁ + L₂, add_nonneg h₁ h₂, ?_⟩
    intro F _ _ w ξ hξ
    rw [map_add]
    exact (w.1.add_le _ _).trans (add_le_add (hp F w ξ hξ) (hq F w ξ hξ))
  next p i ihp =>
    obtain ⟨L, hL, hp⟩ := ihp
    refine ⟨L, hL, ?_⟩
    intro F _ _ w ξ hξ
    rw [map_mul, aeval_X, map_mul]
    calc w (aeval ξ p) * w (ξ i) ≤ L * 1 := mul_le_mul (hp F w ξ hξ) (hξ i) (apply_nonneg _ _) hL
      _ = L := mul_one L

theorem w703703 {σ ι : Type} [Fintype ι] (p : ι → MvPolynomial σ ℤ) :
    ∃ L : ℕ, ∀ i (F : Type) [Field F] [NumberField F] (w : InfinitePlace F) (ξ : σ → F),
      (∀ j, w (ξ j) ≤ 1) → w (aeval ξ (p i)) ≤ L := by
  choose L hnGe hL using fun i => w845271 (p i)
  refine ⟨⌈∑ i, L i⌉₊, ?_⟩
  intro i F _ _ w ξ hξ
  exact (hL i F w ξ hξ).trans
    ((Finset.single_le_sum (fun j _ => hnGe j) (Finset.mem_univ i)).trans (Nat.le_ceil _))

theorem w090183 {F T L : Type} [Field F] [Fintype T] [Fintype L] (v : F → ℝ) (hv₀ : v 0 = 0)
    (hvAux : ∀ x, x ≠ 0 → 0 < v x) (J : T → L → F) (h : ∃ a, ∏ l, J a l ≠ 0) :
    ∃ a, (∀ l, J a l ≠ 0) ∧ ∀ a', ∏ l, v (J a' l) ≤ ∏ l, v (J a l) := by
  obtain ⟨a₀, h₀⟩ := h
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image Finset.univ (fun a => ∏ l, v (J a l)) ⟨a₀, Finset.mem_univ _⟩
  refine ⟨a, fun l hl => ?_, fun a' => ha a' (Finset.mem_univ _)⟩
  have hpos : 0 < ∏ l, v (J a₀ l) :=
    Finset.prod_pos fun l _ => hvAux _ (Finset.prod_ne_zero_iff.1 h₀ l (Finset.mem_univ _))
  have h0 : ∏ l, v (J a l) = 0 := Finset.prod_eq_zero (Finset.mem_univ l) (by rw [hl, hv₀])
  have := ha a₀ (Finset.mem_univ _)
  linarith

end Arithmetic.V.MatrixLinearIndependentCondition.PosMatSubD
end
end

/- P.M14627 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.elim2
open MvPolynomial WVD APF.PPM.WCP

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p]

def w403795 {S : Type} [CommRing S] (Φ : MulSubgroups S) (α : ℕ) (γ : ℤ) (m : ℕ) (a : WittVector p S) : Prop :=
  ∀ j ≤ m, a.coeff j ∈ Φ.F ((γ + α * j) * (p : ℤ) ^ j)

def w048226 : Prop := ∀ (S : Type) [CommRing S] [CharP S p] (Φ : MulSubgroups S) (α m : ℕ), Monotone Φ.F →
  (∃ Ψ : MulSubgroups (WittVector p S), Monotone Ψ.F ∧ ∀ γ a, a ∈ Ψ.F γ ↔ w403795 p Φ α γ m a) ∧
  (∀ γ a, AnalyticAtH Φ γ m a → w403795 p Φ α γ m a ∧ (a.coeff 0 = 0 → w403795 p Φ α (γ - α) m a)) ∧
  ∀ γ (ι : Type) (t : Finset ι) (a : ι → WittVector p S), (∀ i ∈ t, w403795 p Φ α γ m (a i)) →
    ∀ j, 1 ≤ j → j ≤ m →
      (∑ i ∈ t, a i).coeff j - ∑ i ∈ t, (a i).coeff j ∈ Φ.F ((γ - α + α * j) * (p : ℤ) ^ j)

def w738273 : Prop := ∀ (Λ W σ : Type) [CommRing Λ] [CommRing W] [Fintype σ] [DecidableEq σ] (c : Λ →+* W)
  (Ψ : MulSubgroups W) (κ δ g : ℕ) (a h : σ → W) (P : MvPolynomial σ Λ), Monotone Ψ.F → (∀ x, c x ∈ Ψ.F 0) →
  (∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ))) → P.totalDegree ≤ g →
  eval₂ c a P ∈ Ψ.F ((κ * g : ℕ) : ℤ) ∧
    eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i ∈ Ψ.F ((κ * g : ℕ) - 2 * (δ : ℤ))

def w568536 : Prop := ∀ (Λ S σ : Type) [CommRing Λ] [CommRing S] [CharP S p] [Fintype σ] [DecidableEq σ]
  (c : Λ →+* WittVector p S) (a : σ → WittVector p S) (P : MvPolynomial σ Λ) (j : ℕ),
  (eval₂ c a P).coeff (j + 1) = ∑ i, (eval₂ c a (pderiv i P)).coeff 0 ^ p ^ (j + 1) * (a i).coeff (j + 1) +
    (eval₂ c (fun i => depSR.algIndepEqZero j (a i)) P).coeff (j + 1)

def w914589 : Prop := w738273 → w568536 p

def w549586 {s : ℕ} (g : ℕ) (i₀ i : Fin s) : ℕ := if i = i₀ then 4 * g else 8 * g

def w808482 {s m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ) (b : Fin s × Fin m →₀ ℕ) : ℤ :=
  x - α * Finsupp.weight (w944057 p) b + ∑ i, (w549586 g i₀ i : ℤ) * Finsupp.weight (w125640 p i) b

def w002191 {R : Type} [CommRing R] [Algebra K R] {s H : ℕ} (Φ : TotalTop K R s H) {m : ℕ} (g α : ℕ) (i₀ : Fin s) (x : ℤ)
    (Q : w632181 R s m) : Prop :=
  ∀ b, (w808482 p g α i₀ x b < 0 → Q.coeff b = 0) ∧ Q.coeff b ∈ Φ.F (w808482 p g α i₀ x b).toNat

def w145357 : Prop := ∀ (s H m g α : ℕ) (R : Type) [CommRing R] [Algebra K R] (Φ : TotalTop K R s H) (i₀ : Fin s),
  ∃ Ψ : MulSubgroups (w632181 R s m), Monotone Ψ.F ∧ (∀ x Q, Q ∈ Ψ.F x ↔ w002191 p K Φ g α i₀ x Q) ∧
    (∀ (D : ℕ) r, r ∈ Φ.F D → C r ∈ Ψ.F D) ∧
    ∀ v : Fin s × Fin m, X v ∈ Ψ.F ((α * ((v.2 : ℕ) + 1) - w549586 g i₀ v.1 : ℤ) * (p : ℤ) ^ ((v.2 : ℕ) + 1))

def w031176 : Prop := ∀ (s g H m : ℕ) (R : Type) [CommRing R] [Algebra K R] (Φ : TotalTop K R s H) (y : R)
  (ξ : Fin s → R) (E : v883623 p K Φ g y ξ), 0 < g → ∃ η : Fin m → w632181 R s m,
    (∀ α ≥ 8 * g, ∀ j : Fin m, w002191 p K Φ g α E.i₀ ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
      (C (E.M' ^ p ^ ((j : ℕ) + 1)) * η j)) ∧
    ∀ (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A) (x : Fin s → WittVector p A),
      Y.coeff 0 = f y → (∀ i, (x i).coeff 0 = f (ξ i)) →
      (∀ j ≤ m, (wittVec22 p K (fun o : Option (Fin s) => o.elim Y x) E.P).coeff j = 0) →
      ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) = eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η j)

def w090059 : Prop := w048226 p → w738273 → w568536 p → w145357 p K → w031176 p K

def v448075 {s m : ℕ} (l y w₀ : ℕ) (b : Fin s × Fin m →₀ ℕ) : Prop :=
  (∀ i, |(Finsupp.weight (w125640 p i) b : ℤ) - l * p ^ m| ≤ y * p ^ m) ∧
    Finsupp.weight (w944057 p) b ≤ w₀ ∧ w₀ ≤ Finsupp.weight (w944057 p) b + y * p ^ m

def inlBd2 {R : Type} [CommRing R] {s m : ℕ} (i₀ : Fin s) (η : Fin m → w632181 R s m) (M' : R) (N : ℕ)
    (Q : w632181 R s m) : w632181 R s m :=
  C (M' ^ N) * aeval (fun v : Fin s × Fin m => if v.1 = i₀ then η v.2 else X v) Q

def w175769 : Prop := ∀ (s H m g l c w₀ D : ℕ) (R : Type) [CommRing R] [Algebra K R] (Φ : TotalTop K R s H)
  (i₀ : Fin s) (M M' : R) (η : Fin m → w632181 R s m) (Q : w632181 R s m), M * M' = 1 → M ∈ Φ.F g → M' ∈ Φ.F g →
  (∀ α ≥ 8 * g, ∀ j : Fin m, w002191 p K Φ g α i₀ ((α * ((j : ℕ) + 1) - 4 * g : ℤ) * (p : ℤ) ^ ((j : ℕ) + 1))
    (C (M' ^ p ^ ((j : ℕ) + 1)) * η j)) →
  (∀ b ∈ Q.support, v448075 p l c w₀ b) → (∀ b, Q.coeff b ∈ Φ.F D) →
  PolyH (w944057 p) w₀ (inlBd2 i₀ η M' (l * p ^ m) Q) ∧
    ∀ y ≥ c, ∀ b, v448075 p l y w₀ b → (inlBd2 i₀ η M' (l * p ^ m) Q).coeff b ∈ Φ.F (D + 25 * g * s * y * p ^ m)

def w412580 : Prop := w145357 p K → w175769 p K

def w883176 {R : Type} [CommRing R] {s m : ℕ} (ξ finIdx : Fin s → R) (N : ℕ) (Q : w632181 R s m) : w632181 R s m :=
  C ((∏ i, finIdx i) ^ N) * aeval (fun v : Fin s × Fin m => C (ξ v.1 ^ p ^ ((v.2 : ℕ) + 1)) * X v) Q

def w739749 : Prop := ∀ (s H m l c w₀ D : ℕ) (R : Type) [CommRing R] [Algebra K R] (Φ : TotalTop K R s H)
  (ξ finIdx : Fin s → R) (Q : w632181 R s m),
  (∀ i, ξ i * finIdx i = 1 ∧ ξ i ∈ Φ.F 1 ∧ finIdx i ∈ Φ.F 1) → (∀ b ∈ Q.support, v448075 p l c w₀ b) →
  (∀ b, Q.coeff b ∈ Φ.F D) →
  PolyH (w944057 p) w₀ (w883176 p ξ finIdx (l * p ^ m) Q) ∧
    (∀ b, (w883176 p ξ finIdx (l * p ^ m) Q).coeff b ∈ Φ.F (D + s * c * p ^ m)) ∧
    ∀ (A : Type) [CommRing A] (f : R →+* A) (x : Fin s × Fin m → A), eval₂ f x Q =
      f (∏ i, ξ i) ^ (l * p ^ m) *
        eval₂ f (fun v => x v * f (finIdx v.1) ^ p ^ ((v.2 : ℕ) + 1)) (w883176 p ξ finIdx (l * p ^ m) Q)

def w970494 : Prop := ∀ (s m : ℕ) (R : Type) [CommRing R] [Algebra K R] (e : Fin s → ℤ) (i₀ : Fin s) (Q : w632181 R s m),
  (∀ N, PolyH (w944057 p) N Q → PolyH (w944057 p) N (w537215 p R m e i₀ Q)) ∧
  (∀ V : Submodule K R, (∀ b, Q.coeff b ∈ V) → ∀ b, (w537215 p R m e i₀ Q).coeff b ∈ V) ∧
  ∀ (A : Type) [CommRing A] (f : R →+* A) (v' : Fin s × Fin m → A), eval₂ f v' (w537215 p R m e i₀ Q) =
    eval₂ f (fun v => ((inlE p 1 (fun j => v' (i₀, j)) ^ (e v.1  %  (p : ℤ) ^ m).toNat *
      (if v.1 = i₀ then 1 else inlE p 1 fun j => v' (v.1, j)) : WittVector p A)).coeff ((v.2 : ℕ) + 1)) Q

open Classical in
def w234217 {s m : ℕ} (x : ENNReal) (A : (Fin s × Fin m →₀ ℕ) → Prop) : ENNReal :=
  ∑' b, if A b then x ^ Finsupp.weight (w944057 p) b else 0

def w647782 : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p → ∃ x : ENNReal, 0 < x ∧ x < 1 ∧ x ^ p ^ 2 ^ l = 2⁻¹ ∧
  w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧ w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤

def w317964 : Prop := ∀ (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p → 0 < x → x < 1 → x ^ p ^ 2 ^ l = 2⁻¹ →
  ∀ (i : Fin s) (y : ℕ),
    2 ^ (y / 2) * w234217 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (w125640 p i) b) ≤
      4 * w234217 p (s := s) (m := 2 ^ l) x (fun _ => True)

def w186662 : Prop := ∀ (s l : ℕ) (x : ENNReal), 2 * 2 ^ l ≤ p → 0 < x → x < 1 → x ^ p ^ 2 ^ l = 2⁻¹ →
  ∀ (i : Fin s) (y : ℕ),
    2 ^ y * w234217 p (m := 2 ^ l) x (fun b => Finsupp.weight (w125640 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      2 * w234217 p (s := s) (m := 2 ^ l) x (fun _ => True)

def w448165 : Prop := ∀ (s l : ℕ), 2 * 2 ^ l ≤ p → ∃ x : ENNReal, 0 < x ∧ x < 1 ∧ x ^ p ^ 2 ^ l = 2⁻¹ ∧
  w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ 0 ∧ w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) ≠ ⊤ ∧
  ∀ (i : Fin s) (y : ℕ),
    2 ^ (y / 2) * w234217 p (m := 2 ^ l) x (fun b => (l + y) * p ^ 2 ^ l < Finsupp.weight (w125640 p i) b) ≤
      4 * w234217 p (s := s) (m := 2 ^ l) x (fun _ => True) ∧
    2 ^ y * w234217 p (m := 2 ^ l) x (fun b => Finsupp.weight (w125640 p i) b + y * p ^ 2 ^ l < l * p ^ 2 ^ l) ≤
      2 * w234217 p (s := s) (m := 2 ^ l) x (fun _ => True)

def w940290 : Prop := ∀ (s g n₀ l c' : ℕ), 0 < s → 0 < g → 0 < n₀ → 2 * 2 ^ l ≤ p →
  100 * n₀ * (2000 * g * s ^ 3) ^ s < 2 ^ c' →
  let m := 2 ^ l; let c := 4 * c'
  ∃ w₀ : ℕ, n₀ * ((∑ᶠ (y : ℕ) (_ : c < y), {b : Fin s × Fin m →₀ ℕ | v448075 p l y w₀ b ∧ ¬ v448075 p l (y - 1) w₀ b}.ncard *
        (52 * g * s ^ 2 * y * p ^ m) ^ s) +
      ∑ᶠ (e : Fin s → ℤ) (i₀ : Fin s), {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (w944057 p) b ≤ w₀ ∧
        (l + c + ∑ i, (e i).natAbs) * p ^ m < Finsupp.weight (w125640 p i₀) b}.ncard * (52 * g * s ^ 2 * c * p ^ m) ^ s) <
    {b : Fin s × Fin m →₀ ℕ | v448075 p l c w₀ b}.ncard * (p ^ m + 1) ^ s

def w129932 : Prop := w448165 p → w940290 p

def w959609 : Prop := ∀ (U R ι : Type) [AddCommGroup U] [Module K U] [Module.Finite K U] [AddCommGroup R]
  [Module K R] [Fintype ι] (st : ι → ℕ) (f : ι → U →ₗ[K] R) (W : ι → Submodule K R), (∀ n, Module.Finite K (W n)) →
  (∀ n u, (∀ n', st n' < st n → f n' u = 0) → f n u ∈ W n) →
  ∑ n, Module.finrank K (W n) < Module.finrank K U → ∃ u ≠ 0, ∀ n, f n u = 0

def w770573 {R : Type} [CommRing R] [Algebra K R] {s H g m : ℕ} {Φ : TotalTop K R s H} {B : Type}
    [DecidableEq B] (𝒯 : v370472 p K Φ g B) (η : B → Fin m → w632181 R s m) (N : ℕ) (Q₀ : w632181 R s m) :
    ℕ → B → w632181 R s m
  | 0, _ => Q₀
  | n + 1, β => if h : β = 𝒯.root then Q₀ else
      inlBd2 (𝒯.pos β) (η β) (𝒯.E β h).M' N (w770573 𝒯 η N Q₀ n (𝒯.par β))

def w048518 : Prop := ∀ (s g H m N : ℕ) (B R : Type) [DecidableEq B] [CommRing R] [Algebra K R]
  (Φ : TotalTop K R s H) (𝒯 : v370472 p K Φ g B) (η : B → Fin m → w632181 R s m),
  (∀ β (h : β ≠ 𝒯.root) (A : Type) [CommRing A] [Algebra K A] (f : R →ₐ[K] A) (Y : WittVector p A)
      (x : Fin s → WittVector p A), Y.coeff 0 = f (𝒯.ξ (𝒯.par β) (𝒯.pos β)) → (∀ i, (x i).coeff 0 = f (𝒯.ξ β i)) →
      (∀ j ≤ m, (wittVec22 p K (fun o : Option (Fin s) => o.elim Y x) (𝒯.E β h).P).coeff j = 0) →
      ∀ j : Fin m, Y.coeff ((j : ℕ) + 1) = eval₂ f.toRingHom (fun v => (x v.1).coeff ((v.2 : ℕ) + 1)) (η β j)) →
  ∀ (Q₀ : w632181 R s m) (A : Type) [CommRing A] [Algebra K A] (z : 𝒯.Pt p K m A) (β : B),
    eval₂ z.f.toRingHom (fun v => (z.x 𝒯.root v.1).coeff ((v.2 : ℕ) + 1)) Q₀ =
      z.f (𝒯.jac β) ^ N *
        eval₂ z.f.toRingHom (fun v => (z.x β v.1).coeff ((v.2 : ℕ) + 1)) (w770573 p K 𝒯 η N Q₀ (𝒯.rk β) β)

def w409890 : Prop := w031176 p K → w175769 p K → w739749 p K → w970494 p K →
  w940290 p → w959609 K → w048518 p K → w286904 p K

end Arithmetic.submoduleMatrix.elim2
end
end

/- P.M08593 -/
section
noncomputable section
namespace Arithmetic.V.RationalAbc
open NumberField Module AbcStatement Filter Matrix

structure w946322 (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)] :
    Type 1 where
  L : Type
  [field : Field L]
  [charZero : CharZero L]
  val : ∀ i, L → F i
  val_one : ∀ᶠ i in U, val i 1 = 1
  val_add : ∀ x y, ∀ᶠ i in U, val i (x + y) = val i x + val i y
  val_mul : ∀ x y, ∀ᶠ i in U, val i (x * y) = val i x * val i y
  bounded : ∀ x, ∃ C : ℝ, ∀ᶠ i in U, ht (val i x) ≤ C * J i
  complete : ∀ (a : ∀ i, F i) (C : ℝ), (∀ᶠ i in U, ht (a i) ≤ C * J i) → ∃ x, ∀ᶠ i in U, val i x = a i

instance {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)] (P : w946322 U J F) : Field P.L := P.field
instance {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)] (P : w946322 U J F) : CharZero P.L := P.charZero

def w946322.CharZeroH {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
    (𝔸 : w946322 U J F) (x : 𝔸.L) : Prop := ∀ ε > (0 : ℝ), ∀ᶠ i in U, ht (𝔸.val i x) ≤ ε * J i

def w440787 (w : Option Nat.Primes) (x : ℚ) : ℝ := w.elim |(x : ℝ)| fun q => (padicNorm q x : ℚ)

structure UFZero : Type 1 where
  U : Ultrafilter ℕ
  J : ℕ → ℝ
  tendsto : Tendsto J U atTop
  𝔸 : w946322 U J fun _ => ℚ
  E : ℕ → Finset Nat.Primes
  η : ℝ
  mass : ∀ᶠ i in U, ∑ q ∈ E i, Real.log (q : ℕ) ≤ η * J i

structure FldZeroZero (𝒮 : UFZero) : Type 1 where
  K : Type
  [field : Field K]
  [charZero : CharZero K]
  ι : K →+* 𝒮.𝔸.L
  κ : IntermediateField ℚ K
  mem_iff : ∀ x, x ∈ κ ↔ 𝒮.𝔸.CharZeroH (ι x)
  gEqInl : ∀ y, 𝒮.𝔸.CharZeroH y → ∃ x, ι x = y
  fg : (⊤ : IntermediateField κ K).FG
  s : ℕ
  T : Fin s → K
  basis : IsTranscendenceBasis κ T
  D : Fin s → Derivation ℚ K K
  vertical : ∀ i, ∀ x ∈ κ, D i x = 0
  dual : ∀ i j, D i (T j) = if i = j then 1 else 0

instance {𝒮 : UFZero} (P : FldZeroZero 𝒮) : Field P.K := P.field
instance {𝒮 : UFZero} (P : FldZeroZero 𝒮) : CharZero P.K := P.charZero

namespace FldZeroZero
variable {𝒮 : UFZero} (X : FldZeroZero 𝒮)

def CharZero2 (Φ : Finset X.K) : Prop :=
  (∀ f ∈ Φ, f ≠ 0) ∧ ∀ i, X.T i ∈ Φ ∧ 1 + X.T i ∈ Φ ∧ 1 + (X.T i)⁻¹ ∈ Φ

def CharZero4 (i : ℕ) (w : Option Nat.Primes) (f : X.K) : Prop :=
  ∀ q, w = some q → q ∉ 𝒮.E i → w440787 w (𝒮.𝔸.val i (X.ι f)) = 1

def w628129 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (f : X.K) : Fin r → 𝒮.𝔸.L := fun a => X.ι (v a f / f)

def w497895 {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) (i : ℕ) (w : Option Nat.Primes) : ℝ :=
  ⨆ f : {f : Fin r → X.K // ∀ k, f k ∈ Φ ∧ X.CharZero4 i w (f k)},
    w440787 w (𝒮.𝔸.val i (Matrix.of fun a k => m (f.1 k) a).det)

def intE {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) : ℝ :=
  limsup (fun i => (∑ᶠ w, Real.log (X.w497895 Φ m i w)) / 𝒮.J i) 𝒮.U

def ElimExp {r : ℕ} (Φ : Finset X.K) (m : X.K → Fin r → 𝒮.𝔸.L) (a : Fin r) (μ : ℝ) : Prop :=
  ∀ᶠ i in 𝒮.U, ∀ w, ∀ f ∈ Φ, X.CharZero4 i w f →
    w440787 w (𝒮.𝔸.val i (m f a)) ≤ w.elim (Real.exp (μ * 𝒮.J i)) fun _ => 1

def w794445 {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) (μ : ℝ) : Prop :=
  ∃ e : Matrix (Fin r) (Fin r) 𝒮.𝔸.L, e.det ≠ 0 ∧ ∀ a, X.ElimExp Φ (fun f => e *ᵥ X.w628129 v f) a μ

def w026923 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v

def w901989 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  X.w026923 v ∧ ∀ a b, ⁅v a, v b⁆ ∈ Submodule.span X.K (Set.range v)

def intCoeff {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) : ℝ :=
  X.intE Φ (X.w628129 X.D) - X.intE Φ (X.w628129 v)

def w465757 {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) : Prop :=
  ∃ (b : ℕ) (t : Fin b → X.K), b + r = X.s ∧ AlgebraicIndependent X.κ t ∧ ∀ a k, v a (t k) = 0
end FldZeroZero

def w188345 : Prop := ∀ (U : Ultrafilter ℕ) (J : ℕ → ℝ) (F : ℕ → Type) [∀ i, Field (F i)]
  [∀ i, NumberField (F i)], Tendsto J U atTop → Nonempty (w946322 U J F)

def w605869 : Prop := ∀ 𝒮 : UFZero, (∀ y : Finset 𝒮.𝔸.L, ∃ X : FldZeroZero 𝒮,
    X.ι.fieldRange = Subfield.closure ({x | 𝒮.𝔸.CharZeroH x} ∪ y)) ∧ ∀ X : FldZeroZero 𝒮, X.w901989 X.D

open Classical in
def w838243 : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, w693344 X.D (ξ β) ≠ 0) → ∀ ε > (0 : ℝ), ∀ᶠ i in 𝒮.U, ∀ b : Option Nat.Primes → B,
    ∑ᶠ w, (Real.log (w440787 w (𝒮.𝔸.val i (X.ι (w693344 X.D (ξ (b w)))))) -
      w.elim 0 fun q => if ∃ k, w440787 w (𝒮.𝔸.val i (X.ι (ξ (b w) k))) ≠ 1 then Real.log (q : ℕ) else 0) ≤ ε * 𝒮.J i

def w316587 : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (Φ Φ' : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.CharZero2 Φ → X.CharZero2 Φ' → Φ ⊆ Φ' → X.w026923 v → X.intCoeff Φ v ≤ X.intCoeff Φ' v

def w248512 : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (Φ : Finset X.K) (r : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K) (lam : ℝ), 0 < lam → X.CharZero2 Φ → X.w901989 v →
    (∀ Φ', X.CharZero2 Φ' → Φ ⊆ Φ' → X.w794445 Φ' v (-lam)) → X.w465757 v

def w501200 : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K),
  X.CharZero2 Φ → X.w026923 v → X.w465757 v → X.intCoeff Φ v ≤ 𝒮.η

def w139311 : Prop := ∀ (𝒮 : UFZero) (X : FldZeroZero 𝒮) (Φ : Finset X.K), X.CharZero2 Φ →
  ∀ ε > (0 : ℝ), X.w794445 Φ X.D (𝒮.η + ε)

def w949818 : Prop := w866641 → MatFld {1} → w838243

end Arithmetic.V.RationalAbc
end
end

/- P.M41403 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
open MvPolynomial WVD APF.PPM.WCP Arithmetic.submoduleMatrix.elim2

structure w875186 (Λ 𝒜 : Type) [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] (s g ρ : ℕ) (G B : Type) where
  gen : G → 𝒜
  fr : B → Fin s → G
  fr' : B → Fin s → G
  inv : ∀ β i, gen (fr β i) * gen (fr' β i) = 1
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  w768924 : ∀ β, rk β ≤ s
  w947049 : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
  P : B → MvPolynomial (Option (Fin s)) Λ
  u : B → G
  u' : B → G
  deg : ∀ β, (P β).totalDegree < g
  rel : ∀ β ≠ root, aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β))) (P β) = 0 ∧
    gen (u β) * aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β))) (pderiv none (P β)) = 1 ∧
    gen (u' β) * aeval (fun o : Option (Fin s) => gen (o.elim (fr (par β) (pos β)) (fr β))) (pderiv (some (pos β)) (P β)) = 1
  jac : B → 𝒜
  w075627 : jac root = 1
  w270071 : ∀ β ≠ root, jac β * gen (u' β) = -(jac (par β) * gen (u β))
  δ : MvPolynomial (Fin s) Λ
  ω : Fin (ρ + 1) → 𝒜
  w692732 : ω 0 = 1
  w657911 : IsUnit (aeval (fun i => gen (fr root i)) δ) ∧ δ.totalDegree ≤ g
  table : ∀ x a, ∃ μ : Fin (ρ + 1) → MvPolynomial (Fin s) Λ, (∀ b, (μ b).totalDegree ≤ g) ∧
    aeval (fun i => gen (fr root i)) δ * gen x * ω a = ∑ b, aeval (fun i => gen (fr root i)) (μ b) * ω b

namespace w875186
variable {Λ 𝒜 G B : Type} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] {s g ρ : ℕ}

def exMatTr (M : w875186 Λ 𝒜 s g ρ G B) (β : B) : 𝒜 := M.jac β * ∏ i, M.gen (M.fr β i)

end w875186

abbrev w650207 (s m : ℕ) := (Option (Fin s) × Fin (m + 1)) ⊕ Fin s

variable (p : ℕ) [Fact p.Prime]

def w112940 {s m : ℕ} : w650207 s m → ℕ := Sum.elim (fun v => p ^ (v.2 : ℕ)) fun _ => 1

def w617962 {s m : ℕ} {A : Type} [CommRing A] (u : WittVector p A) (u' : Fin s → WittVector p A) (t : Fin s → A) :
    w650207 s m → A :=
  Sum.elim (fun v => (v.1.elim u u').coeff v.2) t

variable (K : Type) [Field K] [CharP K p]

def w875186.w615009 {Λ 𝒜 G B : Type} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] {s g ρ : ℕ}
    (M : w875186 Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K) (l m D κ : ℕ) (Q : psIdl K fun _ : Fin s => m + 1)
    (β : B) (e : Fin s → ℤ) (ε N : ℕ) : Prop :=
  ∃ R : MvPolynomial (G ⊕ w650207 s m) K, PolyH (Sum.elim 1 0) D R ∧ PolyH (Sum.elim 0 (w112940 p)) κ R ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (χ : 𝒜 →+* TruncatedWittVector p (m + 1) S)
      (u : WittVector p S) (u' : Fin s → WittVector p S) (t : Fin s → S),
      (∀ c, χ (algebraMap Λ 𝒜 c) = WittVector.truncate (m + 1) (WittVector.map (algebraMap K S) (σ c))) →
      IsUnit (u.coeff 0) → (∀ i, t i * (u' i).coeff 0 = u.coeff 0 ^ ε) →
      (∀ i, χ (M.gen (M.fr β i)) * WittVector.truncate (m + 1) u ^ (-e i).toNat =
        WittVector.truncate (m + 1) (u ^ (e i).toNat * u' i)) →
      u.coeff 0 ^ N * ev K _ (fun i => (χ (M.gen (M.fr M.root i))).out) Q =
        (χ (M.exMatTr β)).coeff 0 ^ (l * p ^ m) * aeval (Sum.elim (fun a => (χ (M.gen a)).coeff 0) (w617962 p u u' t)) R

def w865998 : Prop := ∀ (Λ 𝒜 G B : Type) [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] [Fintype B] [DecidableEq B]
  (s g ρ l c' : ℕ) (M : w875186 Λ 𝒜 s g ρ G B) (σ : Λ →+* WittVector p K), 0 < s → 2 * 2 ^ l ≤ p →
  100 * Fintype.card B * ((ρ + 1) * g ^ s) * (2000 * g * s ^ 3) ^ s < 2 ^ c' →
  ∃ Q : psIdl K (fun _ : Fin s => 2 ^ l + 1), Q ≠ 0 ∧ Q ∈ smDep p _ K 1 (s * (l + 4 * c' + 1) : ℕ) ∧ ∀ β,
    M.w615009 p K σ l (2 ^ l) (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l)
      (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q β 0 0 0 ∧
    (∀ e : Fin s → ℤ, (∃ i, ¬ (p : ℤ) ∣ e i) →
      M.w615009 p K σ l (2 ^ l) (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l)
        (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q β e 0
        (min (l + 4 * c' + ∑ i, (e i).natAbs) (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l)) ∧
    ∀ e : Fin s → ℤ, M.w615009 p K σ l (2 ^ l) (27 * g * s ^ 2 * (4 * c') * p ^ 2 ^ l)
      (4 * (2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l) Q β e 1 ((2 ^ l * s * (l + 4 * c') + 4 * c') * p ^ 2 ^ l)

end Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition
end
end

/- P.M46643 -/
section
noncomputable section
open scoped ENNReal

namespace Arithmetic.submoduleMatrix.elim2.w364115


def countA {α : Type} (A : Set α) : ℝ≥0∞ := ∑' a, A.indicator 1 a

theorem w588255 {α : Type} (A : Set α) : (A.ncard : ℝ≥0∞) ≤ countA A := by
  classical
  rcases A.finite_or_infinite with hA | hA
  · rw [Set.ncard_eq_toFinset_card A hA, countA]
    calc ((hA.toFinset.card : ℕ) : ℝ≥0∞) = ∑ a ∈ hA.toFinset, A.indicator 1 a := by
          rw [Finset.sum_congr rfl fun a ha => Set.indicator_of_mem (hA.mem_toFinset.1 ha) _]
          simp
      _ ≤ ∑' a, A.indicator 1 a := ENNReal.sum_le_tsum _
  · rw [hA.ncard]
    simp

theorem w342270 {α : Type} {A : Set α} (hA : A.Finite) : (A.ncard : ℝ≥0∞) = countA A := by
  classical
  rw [Set.ncard_eq_toFinset_card A hA, countA,
    tsum_eq_sum (s := hA.toFinset) fun a ha => Set.indicator_of_notMem (by simpa using ha) _,
    Finset.sum_congr rfl fun a ha => Set.indicator_of_mem (hA.mem_toFinset.1 ha) _]
  simp

theorem v422658 {α : Type} {A B : Set α} (h : A ⊆ B) : countA A ≤ countA B :=
  ENNReal.tsum_le_tsum fun a => Set.indicator_le_indicator_of_subset h (fun _ => zero_le) a

theorem w023111 {α : Type} (F : α → ℕ) : ((∑ᶠ a, F a : ℕ) : ℝ≥0∞) ≤ ∑' a, (F a : ℝ≥0∞) := by
  by_cases h : (Function.support F).Finite
  · rw [finsum_eq_sum F h]
    push_cast
    exact ENNReal.sum_le_tsum _
  · rw [finsum_of_infinite_support h]
    simp

theorem w079300 (r : ℝ≥0∞) (k : ℕ) :
    ∑' n, (if k ≤ n then r ^ n else 0) = r ^ k * (1 - r)⁻¹ := by
  rw [← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_left,
    ← (add_right_injective k).tsum_eq (f := fun n => if k ≤ n then r ^ n else 0)]
  · simp [pow_add]
  · intro n hn
    by_cases h : k ≤ n
    · exact ⟨n - k, by simp only; omega⟩
    · simp [h] at hn

theorem w799970 (h : ℕ → ℝ≥0∞) : ∑' y, h (y / 4) = 4 * ∑' k, h k := by
  rw [← (Nat.divModEquiv 4).symm.tsum_eq]
  have key : ∀ c : ℕ × Fin 4, (Nat.divModEquiv 4).symm c / 4 = c.1 := by
    rintro ⟨k, r⟩
    simp [Nat.divModEquiv] <;> omega
  simp only [key]
  refine (ENNReal.tsum_prod (f := fun a (_ : Fin 4) => h a)).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [tsum_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem w531193 (k : ℕ) :
    ∑' y, (if k ≤ y / 4 then (2⁻¹ : ℝ≥0∞) ^ (y / 4) else 0) = 8 * 2⁻¹ ^ k := by
  rw [w799970 (fun n => if k ≤ n then (2⁻¹ : ℝ≥0∞) ^ n else 0), w079300,
    ENNReal.one_sub_inv_two, inv_inv]
  ring

theorem w554269 : ∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2) ≤ 8 := by
  let φ : ℤ → ℕ := fun n => 2 * n.natAbs + if n < 0 then 1 else 0
  have hφ : Function.Injective φ := by
    intro a b hab
    simp only [φ] at hab
    have h1 : a.natAbs = b.natAbs := by split_ifs at hab <;> omega
    rcases Int.natAbs_eq_natAbs_iff.1 h1 with h | h
    · exact h
    · split_ifs at hab <;> omega
  have hdivAux : ∀ n, φ n / 4 = n.natAbs / 2 := by
    intro n
    simp only [φ]
    split_ifs <;> omega
  calc ∑' n : ℤ, (2⁻¹ : ℝ≥0∞) ^ (n.natAbs / 2) = ∑' n : ℤ, (fun k => (2⁻¹ : ℝ≥0∞) ^ (k / 4)) (φ n) := by
        simp only [hdivAux]
    _ ≤ ∑' k, (2⁻¹ : ℝ≥0∞) ^ (k / 4) := ENNReal.tsum_comp_le_tsum_of_injective hφ (fun k => (2⁻¹ : ℝ≥0∞) ^ (k / 4))
    _ = 8 := by
        have := w531193 0
        simpa using this

theorem w560068 (g : ℤ → ℝ≥0∞) : ∀ s : ℕ, ∑' e : Fin s → ℤ, ∏ i, g (e i) = (∑' n, g n) ^ s
  | 0 => by simp
  | s + 1 => by
    rw [← (Fin.consEquiv fun _ => ℤ).tsum_eq]
    refine (ENNReal.tsum_prod (f := fun a b => ∏ i, g ((Fin.consEquiv fun _ => ℤ) (a, b) i))).trans ?_
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, w560068 g s, pow_succ]
    try ring

theorem w907934 {a s : ℕ} (ha : 0 < a) (hs : 0 < s) (y : ℕ) :
    y ^ s ≤ (a * s) ^ s * 2 ^ (y / a) := by
  have hk1Aux : y ≤ a * s * 2 ^ (y / (a * s)) :=
    (Nat.lt_mul_div_succ y (Nat.mul_pos ha hs)).le.trans (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)
  have hk2Aux : y / (a * s) * s ≤ y / a := by
    rw [Nat.le_div_iff_mul_le ha]
    calc y / (a * s) * s * a = y / (a * s) * (a * s) := by ring
      _ ≤ y := Nat.div_mul_le_self y (a * s)
  calc y ^ s ≤ (a * s * 2 ^ (y / (a * s))) ^ s := Nat.pow_le_pow_left hk1Aux s
    _ = (a * s) ^ s * 2 ^ (y / (a * s) * s) := by rw [mul_pow, ← pow_mul]
    _ ≤ (a * s) ^ s * 2 ^ (y / a) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos hk2Aux)

theorem w588770 {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : a * c ≤ b * c := by gcongr

theorem w744380 {a b : ℝ≥0∞} (h : a ≤ b) (c : ℝ≥0∞) : c * a ≤ c * b := by gcongr

theorem w708091 (n : ℕ) : (2⁻¹ : ℝ≥0∞) ^ n * 2 ^ n = 1 := by
  rw [← mul_pow, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_pow]

theorem w596321 (c n t : ℕ) :
    (c : ℝ≥0∞) * 2⁻¹ ^ n = ((c * 2 ^ t : ℕ) : ℝ≥0∞) * 2⁻¹ ^ (t + n) := by
  push_cast
  rw [pow_add, mul_assoc, ← mul_assoc ((2 : ℝ≥0∞) ^ t), mul_comm ((2 : ℝ≥0∞) ^ t), w708091,
    one_mul]

theorem w939882 {a b k j : ℕ} (h : a * 2 ^ j ≤ b * 2 ^ k) :
    (a : ℝ≥0∞) * 2⁻¹ ^ k ≤ b * 2⁻¹ ^ j := by
  rw [w596321 a k j, w596321 b j k, add_comm k j]
  gcongr

theorem w087790 {a b k j : ℕ} (h : (a : ℝ≥0∞) * 2⁻¹ ^ k ≤ b * 2⁻¹ ^ j) :
    a * 2 ^ j ≤ b * 2 ^ k := by
  rw [w596321 a k j, w596321 b j k, add_comm k j] at h
  have h2 := w588770 h (2 ^ (j + k))
  rw [mul_assoc, mul_assoc, w708091, mul_one, mul_one] at h2
  exact_mod_cast h2

theorem w812810 {a c : ℝ≥0∞} {k : ℕ} (h : 2 ^ k * a ≤ c) : a ≤ c * 2⁻¹ ^ k :=
  calc a = 2⁻¹ ^ k * (2 ^ k * a) := by rw [← mul_assoc, w708091, one_mul]
    _ ≤ 2⁻¹ ^ k * c := by gcongr
    _ = c * 2⁻¹ ^ k := mul_comm _ _

theorem w890639 {a : ℝ≥0∞} (ha : a ≤ 1) {i j : ℕ} (h : i ≤ j) : a ^ j ≤ a ^ i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  calc a ^ i * a ^ k ≤ a ^ i * 1 := by gcongr; exact pow_le_one₀ (zero_le) ha
    _ = a ^ i := mul_one _

theorem w538450 : ∀ s : ℕ, s * 5 ^ s ≤ 5 * 6 ^ s
  | 0 => by norm_num
  | k + 1 => by
    have ih := w538450 k
    have h5 : 5 ^ k ≤ 6 ^ k := Nat.pow_le_pow_left (by norm_num) k
    rw [pow_succ, pow_succ]
    nlinarith

theorem w726331 (s : ℕ) : 2 * (112 * s + 4 * s * 8 ^ s) * 208 ^ s ≤ 100 * 2000 ^ s := by
  have ha : 224 * s * 208 ^ s ≤ 50 * 2000 ^ s := by
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
    have h1 : 1 + k ≤ 2 ^ (1 + k) := Nat.lt_two_pow_self.le
    have h2 : 416 ^ k ≤ 2000 ^ k := Nat.pow_le_pow_left (by norm_num) k
    calc 224 * (1 + k) * 208 ^ (1 + k) ≤ 224 * 2 ^ (1 + k) * 208 ^ (1 + k) := by gcongr
      _ = 224 * 416 * 416 ^ k := by rw [mul_assoc, ← mul_pow, pow_add]; ring
      _ ≤ 224 * 416 * 2000 ^ k := by gcongr
      _ ≤ 50 * 2000 ^ (1 + k) := by rw [pow_add, pow_one]; omega
  have hb : 8 * s * 8 ^ s * 208 ^ s ≤ 50 * 2000 ^ s := by
    have h1 : s * 1664 ^ s * 5 ^ s ≤ 5 * 2000 ^ s * 5 ^ s := by
      calc s * 1664 ^ s * 5 ^ s = s * 5 ^ s * 1664 ^ s := by ring
        _ ≤ 5 * 6 ^ s * 1664 ^ s := Nat.mul_le_mul_right _ (w538450 s)
        _ = 5 * 9984 ^ s := by rw [mul_assoc, ← mul_pow]; norm_num
        _ ≤ 5 * 10000 ^ s := by gcongr; norm_num
        _ = 5 * 2000 ^ s * 5 ^ s := by rw [mul_assoc, ← mul_pow]; norm_num
    have h2 := Nat.le_of_mul_le_mul_right h1 (by positivity)
    calc 8 * s * 8 ^ s * 208 ^ s = 8 * (s * 1664 ^ s) := by
          rw [show (1664 : ℕ) = 8 * 208 by norm_num, mul_pow]; ring
      _ ≤ 8 * (5 * 2000 ^ s) := by gcongr
      _ ≤ 50 * 2000 ^ s := by omega
  nlinarith

theorem w935563 {x Q a b : ℝ≥0∞} (L R : ℕ → ℕ) (hAevalGtElim : Q ≠ 0) (elimAux_170 : Q ≠ ⊤)
    (hL : ∑' w, x ^ w * (L w : ℝ≥0∞) ≤ a * Q) (hR : b * Q ≤ ∑' w, x ^ w * (R w : ℝ≥0∞)) (hab : a < b) :
    ∃ w, L w < R w := by
  by_contra h
  push_neg at h
  have h1 : b * Q ≤ a * Q :=
    hR.trans ((ENNReal.tsum_le_tsum fun w => w744380 (Nat.cast_le.2 (h w)) _).trans hL)
  have h2 : b ≤ a := by
    have h3 := w588770 h1 Q⁻¹
    rwa [mul_assoc, mul_assoc, ENNReal.mul_inv_cancel hAevalGtElim elimAux_170, mul_one, mul_one] at h3
  exact absurd hab (not_lt.2 h2)

theorem w119004 {x β γ : ℝ≥0∞} {n₀ : ℕ} {B C : ℕ → ℕ} (hB : ∑' w, x ^ w * (B w : ℝ≥0∞) ≤ β)
    (hC : ∑' w, x ^ w * (C w : ℝ≥0∞) ≤ γ) : ∑' w, x ^ w * ((n₀ * (B w + C w) : ℕ) : ℝ≥0∞) ≤ n₀ * (β + γ) := by
  calc ∑' w, x ^ w * ((n₀ * (B w + C w) : ℕ) : ℝ≥0∞)
        = n₀ * (∑' w, x ^ w * (B w : ℝ≥0∞) + ∑' w, x ^ w * (C w : ℝ≥0∞)) := by
        rw [← ENNReal.tsum_add, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun w => ?_
        push_cast
        ring
    _ ≤ n₀ * (β + γ) := by gcongr

theorem w377392 {α : Type} {x β : ℝ≥0∞} (S : ℕ → Set α) (hfin : ∀ w, (S w).Finite) (T s : ℕ)
    (hS : β ≤ ∑' w, x ^ w * countA (S w)) :
    ((T ^ s : ℕ) : ℝ≥0∞) * β ≤ ∑' w, x ^ w * (((S w).ncard * (T + 1) ^ s : ℕ) : ℝ≥0∞) := by
  calc ((T ^ s : ℕ) : ℝ≥0∞) * β ≤ ((T ^ s : ℕ) : ℝ≥0∞) * ∑' w, x ^ w * countA (S w) := by gcongr
    _ = ∑' w, x ^ w * (countA (S w) * ((T ^ s : ℕ) : ℝ≥0∞)) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun w => ?_
        ring
    _ ≤ ∑' w, x ^ w * (((S w).ncard * (T + 1) ^ s : ℕ) : ℝ≥0∞) := by
        refine ENNReal.tsum_le_tsum fun w => ?_
        rw [Nat.cast_mul, w342270 (hfin w)]
        gcongr
        exact Nat.le_succ T

theorem w268494 {s g n₀ c' : ℕ} (hs : 0 < s) (hg : 0 < g) (hn₀ : 0 < n₀)
    (hc' : 100 * n₀ * (2000 * g * s ^ 3) ^ s < 2 ^ c') :
    n₀ * ((112 * s + 4 * s * 8 ^ s) * (208 * g * s ^ 3) ^ s) * 2 < 2 ^ c' ∧ 14 * s ≤ 2 ^ (2 * c') := by
  refine ⟨?_, ?_⟩
  · have e1 : (208 * g * s ^ 3) ^ s = 208 ^ s * (g * s ^ 3) ^ s := by rw [mul_assoc, mul_pow]
    have e2 : (2000 * g * s ^ 3) ^ s = 2000 ^ s * (g * s ^ 3) ^ s := by rw [mul_assoc, mul_pow]
    rw [e2] at hc'
    rw [e1]
    calc n₀ * ((112 * s + 4 * s * 8 ^ s) * (208 ^ s * (g * s ^ 3) ^ s)) * 2
          = n₀ * (g * s ^ 3) ^ s * (2 * (112 * s + 4 * s * 8 ^ s) * 208 ^ s) := by ring
      _ ≤ n₀ * (g * s ^ 3) ^ s * (100 * 2000 ^ s) := Nat.mul_le_mul_left _ (w726331 s)
      _ = 100 * n₀ * (2000 ^ s * (g * s ^ 3) ^ s) := by ring
      _ < 2 ^ c' := hc'
  · have h1 : 2000 * g * s ^ 3 ≤ (2000 * g * s ^ 3) ^ s := Nat.le_self_pow hs.ne' _
    have h2 : s ≤ s ^ 3 := Nat.le_self_pow (by norm_num) s
    have h3 : 2 ^ c' ≤ 2 ^ (2 * c') := Nat.pow_le_pow_right two_pos (by omega)
    calc 14 * s ≤ 2000 * g * s ^ 3 := by nlinarith
      _ ≤ (2000 * g * s ^ 3) ^ s := h1
      _ ≤ 100 * n₀ * (2000 * g * s ^ 3) ^ s := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ 2 ^ c' := hc'.le
      _ ≤ 2 ^ (2 * c') := h3

end Arithmetic.submoduleMatrix.elim2.w364115
end
end

/- P.M51393 -/
section
noncomputable section
namespace Arithmetic.V.MatrixLinearIndependentCondition
open AbcStatement MvPolynomial

section Homogenize
variable {σ R : Type*} [CommRing R] (i : σ)

def w456546 (p : MvPolynomial σ R) : MvPolynomial σ R :=
  ∑ e ∈ Finset.range (p.totalDegree + 1), X i ^ (p.totalDegree - e) * homogeneousComponent e p

theorem w395220 (p : MvPolynomial σ R) :
    (w456546 i p).IsHomogeneous p.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun e he => ?_
  have heAux : e ≤ p.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp he)
  have h := (isHomogeneous_X_pow i (p.totalDegree - e)).mul (homogeneousComponent_isHomogeneous e p)
  rwa [Nat.sub_add_cancel heAux] at h

theorem w238464 {S : Type*} [CommRing S] [Algebra R S] (p : MvPolynomial σ R) (y : σ → S)
    (hy : y i = 1) : aeval y (w456546 i p) = aeval y p := by
  conv_rhs => rw [← sum_homogeneousComponent p]
  simp [w456546, map_sum, hy]

theorem w874579 (p : MvPolynomial σ ℚ) :
    ∃ (N : ℕ) (p' : MvPolynomial σ ℤ), 0 < N ∧ map (algebraMap ℤ ℚ) p' = C (N : ℚ) * p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c.den, C c.num, c.den_pos, ?_⟩
    rw [map_C, ← C_mul, mul_comm, Rat.mul_den_eq_num]
    simp
  | add p q hp hq =>
    obtain ⟨N, p', hN, hp'⟩ := hp
    obtain ⟨M, q', hM, hq'⟩ := hq
    refine ⟨N * M, C (M : ℤ) * p' + C (N : ℤ) * q', Nat.mul_pos hN hM, ?_⟩
    rw [map_add, map_mul, map_mul, map_C, map_C, hp', hq']
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast, Nat.cast_mul, C_mul]
    ring
  | mul_X p j hp =>
    obtain ⟨N, p', hN, hp'⟩ := hp
    exact ⟨N, p' * X j, hN, by rw [map_mul, hp', map_X, mul_assoc]⟩

end Homogenize

theorem w048075 (P : Pair) {F : Type} [Field F] [CharZero F] {y : Fin (P.M + 1) → F}
    (hy0 : y 0 = 1) (hy : w276457 P y) {p : MvPolynomial (Fin (P.M + 1)) ℚ} (hp : aeval P.x p = 0) :
    aeval y p = 0 := by
  rw [← w238464 0 p y hy0]
  refine hy _ _ (w395220 0 p) ?_
  rw [w238464 0 p P.x P.x_zero]
  exact hp

theorem w860837 (P : Pair) (a : P.K) : ∃ p q : MvPolynomial (Fin (P.M + 1)) ℚ,
    aeval P.x q ≠ 0 ∧ a * aeval P.x q = aeval P.x p := by
  have ha : a ∈ IntermediateField.adjoin ℚ (Set.range P.x) := by
    rw [P.w501751]
    exact IntermediateField.mem_top
  rw [IntermediateField.mem_adjoin_range_iff] at ha
  obtain ⟨r, s, rfl⟩ := ha
  by_cases hs : aeval P.x s = 0
  · exact ⟨0, 1, by simp, by simp [hs]⟩
  · exact ⟨r, s, hs, div_mul_cancel₀ _ hs⟩

def w996956 (P : Pair) (q : MvPolynomial (Fin (P.M + 1)) ℚ) : Subalgebra ℚ P.K := {
  carrier := {a | ∃ (n : ℕ) (p : MvPolynomial (Fin (P.M + 1)) ℚ), a * aeval P.x q ^ n = aeval P.x p}
  mul_mem' := by
    rintro a b ⟨n, p, hp⟩ ⟨m, p', hp'⟩
    exact ⟨n + m, p * p', by rw [map_mul, ← hp, ← hp', pow_add]; ring⟩, add_mem' := by
    rintro a b ⟨n, p, hp⟩ ⟨m, p', hp'⟩
    refine ⟨n + m, p * q ^ m + p' * q ^ n, ?_⟩
    rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hp, ← hp', pow_add]
    ring
  algebraMap_mem' c := ⟨0, C c, by rw [pow_zero, mul_one, aeval_C]⟩ }

variable (P : Pair) (q : MvPolynomial (Fin (P.M + 1)) ℚ) {F : Type} [Field F] [CharZero F]
  (y : Fin (P.M + 1) → F)

theorem w919533 {a : P.K} : a ∈ w996956 P q ↔
    ∃ (n : ℕ) (p : MvPolynomial (Fin (P.M + 1)) ℚ), a * aeval P.x q ^ n = aeval P.x p :=
  Iff.rfl

def w492717 (a : w996956 P q) : F :=
  aeval y (Classical.choose (Classical.choose_spec ((w919533 P q).mp a.2))) /
    aeval y q ^ Classical.choose ((w919533 P q).mp a.2)

theorem w677848 (hy0 : y 0 = 1) (hy : w276457 P y) (hq : aeval y q ≠ 0) {a : P.K} {n m : ℕ}
    {p p' : MvPolynomial (Fin (P.M + 1)) ℚ} (h : a * aeval P.x q ^ n = aeval P.x p)
    (h' : a * aeval P.x q ^ m = aeval P.x p') :
    aeval y p / aeval y q ^ n = aeval y p' / aeval y q ^ m := by
  have hx : aeval P.x (p * q ^ m - p' * q ^ n) = 0 := by
    rw [map_sub, map_mul, map_mul, map_pow, map_pow, ← h, ← h']
    ring
  have hy' := w048075 P hy0 hy hx
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, sub_eq_zero] at hy'
  rw [div_eq_div_iff (pow_ne_zero _ hq) (pow_ne_zero _ hq)]
  exact hy'

theorem w946182 (hy0 : y 0 = 1) (hy : w276457 P y) (hq : aeval y q ≠ 0) (a : w996956 P q) {n : ℕ}
    {p : MvPolynomial (Fin (P.M + 1)) ℚ} (h : (a : P.K) * aeval P.x q ^ n = aeval P.x p) :
    w492717 P q y a = aeval y p / aeval y q ^ n :=
  w677848 P q y hy0 hy hq
    (Classical.choose_spec (Classical.choose_spec ((w919533 P q).mp a.2))) h

def w021680 (hy0 : y 0 = 1) (hy : w276457 P y) (hq : aeval y q ≠ 0) : w996956 P q →+* F where
  toFun := w492717 P q y
  map_one' := by
    rw [w946182 P q y hy0 hy hq 1 (n := 0) (p := 1) (by simp)]
    simp
  map_zero' := by
    rw [w946182 P q y hy0 hy hq 0 (n := 0) (p := 0) (by simp)]
    simp
  map_mul' a b := by
    obtain ⟨n, p, hp⟩ := (w919533 P q).mp a.2
    obtain ⟨m, p', hp'⟩ := (w919533 P q).mp b.2
    rw [w946182 P q y hy0 hy hq a hp, w946182 P q y hy0 hy hq b hp',
      w946182 P q y hy0 hy hq (a * b) (n := n + m) (p := p * p')
        (by rw [Subalgebra.coe_mul, map_mul, ← hp, ← hp', pow_add]; ring),
      map_mul, pow_add, mul_div_mul_comm]
  map_add' a b := by
    obtain ⟨n, p, hp⟩ := (w919533 P q).mp a.2
    obtain ⟨m, p', hp'⟩ := (w919533 P q).mp b.2
    rw [w946182 P q y hy0 hy hq a hp, w946182 P q y hy0 hy hq b hp',
      w946182 P q y hy0 hy hq (a + b) (n := n + m) (p := p * q ^ m + p' * q ^ n)
        (by rw [Subalgebra.coe_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hp, ← hp', pow_add]; ring),
      div_add_div _ _ (pow_ne_zero _ hq) (pow_ne_zero _ hq), map_add, map_mul, map_mul, map_pow, map_pow, pow_add]
    ring

theorem w536984 : w794844 := by
  classical
  intro P A hx hA
  obtain ⟨t, rfl⟩ := hA
  choose p' q' hq' hpq' using w860837 P
  have w255491 : aeval P.x (∏ a ∈ t, q' a) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun a _ => hq' a
  have hle : Algebra.adjoin ℚ (t : Set P.K) ≤ w996956 P (∏ a ∈ t, q' a) := by
    rw [Algebra.adjoin_le_iff]
    intro a ha
    refine (w919533 P _).mpr ⟨1, p' a * ∏ b ∈ t.erase a, q' b, ?_⟩
    rw [pow_one, map_mul, map_prod, map_prod,
      ← Finset.mul_prod_erase t (fun b => aeval P.x (q' b)) (Finset.mem_coe.mp ha), ← mul_assoc, hpq' a]
  obtain ⟨N, Q, hN, hQ⟩ := w874579 (∏ a ∈ t, q' a)
  have hG : ∀ {S : Type} [CommRing S] [Algebra ℚ S] (z : Fin (P.M + 1) → S), z 0 = 1 →
      aeval z (w456546 0 Q) = (N : S) * aeval z (∏ a ∈ t, q' a) := by
    intro S _ _ z hz
    rw [w238464 0 Q z hz, ← aeval_map_algebraMap ℚ, hQ, map_mul, aeval_C, map_natCast]
  refine ⟨Q.totalDegree, w456546 0 Q, w395220 0 Q, ?_, ?_⟩
  · rw [hG P.x P.x_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hN.ne') w255491
  · intro F _ _ y hy0 hy w312585
    have hqyImpl : aeval y (∏ a ∈ t, q' a) ≠ 0 := by
      rw [hG y hy0] at w312585
      exact right_ne_zero_of_mul w312585
    refine ⟨(w021680 P _ y hy0 hy hqyImpl).toRatAlgHom.comp (Subalgebra.inclusion hle), fun b => ?_⟩
    show w492717 P _ y (Subalgebra.inclusion hle ⟨P.x b, hx b⟩) = y b
    rw [w946182 P _ y hy0 hy hqyImpl _ (n := 0) (p := X b) (by simp)]
    simp

end Arithmetic.V.MatrixLinearIndependentCondition
end
end

/- P.M47933 -/
section
noncomputable section
namespace Arithmetic.V.valAuxL
open MvPolynomial

theorem w330128 {ι B : Type} [Fintype ι] [DecidableEq B] {β : ι → B}
    {φ : MvPolynomial ι ℤ} {k : B → ℕ} (h : φ.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) (b : B) :
    φ.IsWeightedHomogeneous (fun l => (Pi.single (β l) 1 : B → ℕ) b) (k b) := by
  intro d hd
  have hk := congrFun (h hd) b
  rw [Finsupp.weight_eq_sum] at hk ⊢
  rw [← hk, Finset.sum_apply]
  rfl

theorem w525516 {ι B F : Type} [Fintype ι] [DecidableEq B] [Field F] {β : ι → B}
    {φ : MvPolynomial ι ℤ} {k : B → ℕ} (h : φ.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) (b : B)
    {x : ι → F} (hx : aeval x φ = 0) :
    ∑ l, (Pi.single (β l) 1 : B → ℕ) b • (x l * aeval x (pderiv l φ)) = 0 := by
  have e := congrArg (aeval x) ((w330128 h b).sum_weight_X_mul_pderiv)
  simpa [map_sum, map_nsmul, hx] using e

theorem w448752 : w449102 := by
  intro S F _ x v hyp l hl
  obtain ⟨hzeroA, hdetAux, -, -⟩ := hyp
  set b := S.β l
  set y : S.ν → F := fun j => (Pi.single (S.β (.inr j)) 1 : S.B → ℕ) b • x (.inr j) with hy
  have hmul : (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))).mulVec y = 0 := by
    funext i
    obtain ⟨k, hk⟩ := S.homogeneous i
    have e := w525516 hk b (hzeroA i)
    rw [Fintype.sum_sum_type] at e
    have h0 : ∀ s, (Pi.single (S.β (.inl s)) 1 : S.B → ℕ) b = 0 := fun s =>
      Pi.single_eq_of_ne (Ne.symm (hl s)) _
    simp only [h0, zero_smul, Finset.sum_const_zero, zero_add] at e
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, hy]
    rw [← e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_smul_comm, mul_comm]
  have hy0 := Matrix.eq_zero_of_mulVec_eq_zero hdetAux hmul
  cases l with
  | inl s => exact absurd rfl (hl s)
  | inr j =>
    have := congrFun hy0 j
    simpa [hy, b] using this

end Arithmetic.V.valAuxL
end
end
