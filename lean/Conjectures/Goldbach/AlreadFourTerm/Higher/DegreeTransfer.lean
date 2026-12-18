import Conjectures.Goldbach.AlreadFourTerm.Abc.FieldGenerators
import Conjectures.Goldbach.AlreadFourTerm.Abc.WittCoordinates
import Conjectures.Goldbach.AlreadFourTerm.Higher.CharacteristicReduction
import Conjectures.Goldbach.AlreadFourTerm.Higher.HeightFramework




/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M06456 -/
section
noncomputable section
namespace Arithmetic.V.v621234
open APF APF.PPM.WCP MvPolynomial Arithmetic.V.v756704
open Arithmetic.submoduleMatrix.Core (BinGauss w647678)
open Arithmetic.submoduleMatrix.v542217 (MatCoeffCarrier v483322)

def w884527 {γ Φ B S : Type} {s : ℕ} [CommRing S] (𝓜 : BinGauss γ s Φ B) (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S) :
    Prop := IsUnit (w021680 c T 𝓜.dl) ∧ w930919 c T Θ 𝓜.W = 0 ∧ ∀ f, w021680 c T 𝓜.dl * v f = w930919 c T Θ (𝓜.el f)

def v519249 : Prop := ∀ (p : ℕ) [Fact p.Prime] (S ν κ : Type) [CommRing S] [Fintype ν] [Fintype κ] [DecidableEq κ]
  (Φ : WVD.MulSubgroups S) (m c t : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)), Monotone Φ.F →
  (∀ i a, WVD.AnalyticAtH Φ c m ((N i).coeff a)) →
  (∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)) →
    ∃ η : Pt p ν (psIdl S fun _ : κ => m + 1), ∀ i, ∀ j ≤ m,
      (η i).coeff j ∈ smDep3 p _ S 1 ((p : ℝ) ^ j / p ^ m) ∧
      (∀ J, ((η i).coeff j).coeff J ∈ Φ.F (2 * c * ∑ k, (domDeg p J k : ℤ))) ∧
      (η i - eval₂ (WittVector.map C) (Sum.elim η (aevalId p _ S)) (N i)).coeff j ∈ smDep3 p _ S 1 t

def w567295 : Prop := ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [CharP A p] (n : ℕ)
  (g : Polynomial (WittVector p A)) (θ : WittVector p A), 0 < n → w647678 n (g.eval θ) 0 →
  IsUnit (((Polynomial.derivative g).eval θ).coeff 0) → ∃ θ', g.eval θ' = 0 ∧ w647678 n θ' θ

def w309416 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K ζ : Type) [Field K] [CharP K p] [Fintype ζ] (n k : ℕ)
  (R : MatCoeffCarrier K n ζ), 0 < n → R ∈ smDep p _ K 1 k → ∃ R' : MatCoeffCarrier K n (Option ζ), R' ∈ smDep2 p _ K 1 (n * k : ℕ) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : Pt p ζ S),
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' = (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R

def w678160 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  w072041 𝓜 I → w233324 𝓜 I → ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n t : ℕ)
    (c : γ → WittVector p K), 0 < n → w094771 I c → ∃ ρ : Pt p Φ (psIdl (MatCoeffCarrier K n Φ) fun _ : Fin s => n),
      (∀ f, ∀ j < n, ((ρ f).coeff j).coeff 0 = 0 ∧ ∀ J, ((ρ f).coeff j).coeff J ∈ smDep p _ K 1 (N * idlEqP p 1 J)) ∧
      ∀ (A : Type) [CommRing A] [Algebra K A] (T ε : Pt p (Fin s) A) (Θ : WittVector p A) (v : Pt p Φ A),
        w884527 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) T Θ v →
        (∀ J : ProjH fun _ : Fin s => n, t ≤ idlEqP p 1 J → ev K _ ε (monomial J 1) = 0) →
        ∃ (carrierA : WittVector p A) (v' : Pt p Φ A),
          w884527 𝓜 (fun g => WittVector.map (algebraMap K A) (c g)) (T + ε) carrierA v' ∧ ∀ f, w647678 n (v' f) (v f *
            (1 + WittVector.map (eval₂Hom (ev K _ v).toRingHom fun x => (ε x.1.1).coeff x.1.2) (ρ f)))

def w047766 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  w072041 𝓜 I → w233324 𝓜 I → ∀ n t : ℕ, 0 < n → ∃ D' : ℕ, ∀ (p : ℕ) [Fact p.Prime]
    (c : γ → WittVector p (ResGeo.PFC p)), w094771 I c → ∀ (κ : v943885 Φ B s) (l E k : ℕ) Q R,
    R ∈ smDep p _ _ 1 k → κ.FpDual 𝓜 l E p n c Q R → ∀ J, idlEqP p 1 J ≤ t →
      ∃ R', R' ∈ smDep p _ _ 1 (k + D' : ℕ) ∧ κ.FpDual 𝓜 l (E + D') p n c (D p _ J Q) R'

def w552280 : Prop := ∀ s n k : ℕ, 0 < n → ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (Q : MatCoeffCarrier K n (Fin s)), Q ≠ 0 → Q ∈ smDep p _ K 1 k →
    ∃ (m : ℕ) (J : Fin m → ProjH fun _ : Fin s => n) (A : Fin m → MatCoeffCarrier K n (Fin s)) (h : MvPolynomial (Fin s) K),
      h ≠ 0 ∧ h.totalDegree ≤ e ∧ grpOver p _ K h = ∑ i, A i * D p K (J i) Q ∧
      ∀ i, idlEqP p 1 (J i) ≤ (2 * (s + 1) * n : ℕ) ∧ A i ∈ smDep p _ K 1 e

def w456965 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  w072041 𝓜 I → w233324 𝓜 I → ∀ n : ℕ, 0 < n → ∃ D' : ℕ, ∀ k a : ℕ, ∃ e : ℕ, ∀ (p : ℕ) [Fact p.Prime], e < p →
    ∀ c : γ → WittVector p (ResGeo.PFC p), w094771 I c → ∀ Q₀ : MatCoeffCarrier (ResGeo.PFC p) n (Fin s), Q₀ ≠ 0 →
    Q₀ ∈ smDep p _ _ 1 k → ∃ (m : ℕ) (Q A : Fin m → MatCoeffCarrier (ResGeo.PFC p) n (Fin s))
      (h : MvPolynomial (Fin s) (ResGeo.PFC p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ grpOver p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ smDep p _ _ 1 e ∧ ∀ (κ : v943885 Φ B s) (l E : ℕ) R₀, R₀ ∈ smDep p _ _ 1 k → κ.FpDual 𝓜 l E p n c Q₀ R₀ →
        ∃ R, R ∈ smDep p _ _ 1 e ∧ v943885.FpDual 𝓜 { κ with N := a * κ.N } (a * l) (a * E + D') p n c (Q i) R

def w046125 : Prop := v483322 → w309416
def w595824 : Prop := v519249 → w567295 → w678160
def w092489 : Prop := w678160 → w309416 → w047766
def w932006 : Prop := w309416 → w552280
def w824582 : Prop := w047766 → w552280 → w456965

theorem w299005 (hGGIndepHspanHsize : v483322) (fixed : v519249) (lift : w567295) (clear : w046125)
    (w518335 : w595824) (taylor : w092489) (w030589 : w932006) (family : w824582) :
    w456965 := family (taylor (w518335 fixed lift) (clear hGGIndepHspanHsize)) (w030589 (clear hGGIndepHspanHsize))

end Arithmetic.V.v621234
end
end

/- P.M05035 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.w930355
open MvPolynomial IntermediateField

abbrev w222586 (s : ℕ) := MvPolynomial (Fin s) ℤ
abbrev w932981 (s : ℕ) := FractionRing (w222586 s)
abbrev w384117 (s : ℕ) := AlgebraicClosure (w932981 s)
abbrev w658516 (s : ℕ) := integralClosure (w222586 s) (w384117 s)
abbrev w246491 (s : ℕ) := IntermediateField (w932981 s) (w384117 s)

abbrev v671116 {s : ℕ} : w222586 s →+* w658516 s := algebraMap (w222586 s) (w658516 s)

def w577011 {s : ℕ} (K : w246491 s) (i : Fin s) : K :=
  algebraMap (w932981 s) K (algebraMap (w222586 s) (w932981 s) (MvPolynomial.X i))

def v489348 (X b : ℕ) {s : ℕ} (y : w658516 s) : Prop :=
  ∀ (χ : w658516 s →+* ℂ) (r : ℝ), 1 ≤ r → (∀ i, ‖χ (v671116 (MvPolynomial.X i))‖ ≤ r) → ‖χ y‖ ≤ (X * r) ^ b

def w046834 (X b : ℕ) {s : ℕ} {K : w246491 s} (f : K) : Prop :=
  ∃ y z : w658516 s, (y : w384117 s) ∈ K ∧ (z : w384117 s) ∈ K ∧ v489348 X b y ∧ v489348 X b z ∧ z ≠ 0 ∧
    (f : w384117 s) * z = y

structure w297992 {s : ℕ} (K : w246491 s) where
  D : Fin s → Derivation ℤ K K
  coord : ∀ i j, D i (w577011 K j) = if i = j then 1 else 0

def w297992.det {s : ℕ} {K : w246491 s} (𝒟 : w297992 K) (v : Fin s → K) : K := (Matrix.of fun a i => 𝒟.D i (v a)).det

def w689631 : Prop :=
  ∀ (σ : Type) (X a b : ℕ) (P P' : MvPolynomial σ ℤ), 2 ≤ X →
    (MatDer X a P → a ≤ b → MatDer X b P) ∧ (MatDer X b P → MatDer X b (-P)) ∧
    (MatDer X a P → MatDer X b P' → MatDer X (max a b + 1) (P + P')) ∧
    (MatDer X a P → MatDer X b P' → MatDer X (a + b) (P * P')) ∧
    (∀ i, MatDer X b P → MatDer X (2 * b) (pderiv i P)) ∧
    ∀ (τ : Type) (Q : σ → MvPolynomial τ ℤ), MatDer X a P → (∀ i, MatDer X b (Q i)) → MatDer X (a + a * b) (aeval Q P)

def MaxDerivationCond : Prop :=
  ∀ (s X a b : ℕ) (y y' : w658516 s), 2 ≤ X →
    (v489348 X a y → a ≤ b → v489348 X b y) ∧ (v489348 X b y → v489348 X b (-y)) ∧
    (v489348 X a y → v489348 X b y' → v489348 X (max a b + 1) (y + y')) ∧
    (v489348 X a y → v489348 X b y' → v489348 X (a + b) (y * y')) ∧
    (∀ P : w222586 s, MatDer X b P → v489348 X b (v671116 P)) ∧
    (∀ (ι : Type) (P : MvPolynomial ι ℤ) (v : ι → w658516 s), MatDer X a P → (∀ i, v489348 X b (v i)) →
      v489348 X (a + a * b) (aeval v P)) ∧
    ∀ (φ : w384117 s ≃ₐ[w932981 s] w384117 s) (hφ : IsIntegral (w222586 s) (φ y)), v489348 X b y →
      v489348 X b (⟨φ y, hφ⟩ : w658516 s)

def w997316 : Prop :=
  ∀ (s : ℕ) (t : Fin s → ℂ), ∃ χ : w658516 s →+* ℂ, ∀ i, χ (v671116 (MvPolynomial.X i)) = t i

def w075802 : Prop :=
  ∀ (X b s : ℕ) (q : Polynomial (w658516 s)) (y : w658516 s), 2 ≤ X → q.Monic → (∀ k, v489348 X b (q.coeff k)) →
    q.IsRoot y → v489348 X (b + 1) y

def w482196 : Prop :=
  ∀ (s n : ℕ) (q : Polynomial (w658516 s)) (χ : w658516 s →+* ℂ) (c : Fin n → ℂ), q.Monic →
    q.map χ = ∏ i, (Polynomial.X - Polynomial.C (c i)) →
    ∃ y : Fin n → w658516 s, q = ∏ i, (Polynomial.X - Polynomial.C (y i)) ∧ ∀ i, χ (y i) = c i

def w567295 : Prop :=
  ∀ (s : ℕ) (q : Polynomial (w658516 s)) (χ : w658516 s →+* ℂ) (c : ℂ), q.Monic → (q.map χ).IsRoot c →
    ∃ y, q.IsRoot y ∧ χ y = c

def w740872 : Prop :=
  ∀ (X b s : ℕ) (P : w222586 s), 2 ≤ X → v489348 X b (v671116 P) →
    P.totalDegree ≤ b ∧ (∀ a, (P.coeff a).natAbs ≤ X ^ b) ∧ MatDer X (b + s * b) P

def w297708 : Prop := w997316 → w740872

def w999631 : Prop :=
  ∀ (X b N s : ℕ) (K : w246491 s) [FiniteDimensional (w932981 s) K] (y : w658516 s) (hy : (y : w384117 s) ∈ K),
    2 ≤ X → Module.finrank (w932981 s) K ≤ N → v489348 X b y →
    w901085 X ((s + 1) * (N * b + N)) (minpoly (w222586 s) y) ∧ (minpoly (w222586 s) y).natDegree ≤ N ∧
    (∃ P : w222586 s, algebraMap (w222586 s) (w932981 s) P = Algebra.trace (w932981 s) K ⟨y, hy⟩ ∧ v489348 X (b + N) (v671116 P)) ∧
    ∃ (P : w222586 s) (y' : w658516 s), (y' : w384117 s) ∈ K ∧ v671116 P = y * y' ∧ (y ≠ 0 → P ≠ 0) ∧
      v489348 X (2 * (N * b + N)) (v671116 P) ∧ v489348 X (2 * (N * b + N)) y'

def w009733 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Θ : w658516 s), 2 ≤ X → s ≤ b → v489348 X b Θ → (minpoly (w222586 s) Θ).natDegree ≤ b →
    ∃ ν : w222586 s, ν ≠ 0 ∧ MatDer X (G b) ν ∧
      (∃ e : Polynomial (w222586 s),
        Polynomial.aeval Θ (minpoly (w222586 s) Θ).derivative * Polynomial.aeval Θ e = v671116 (ν ^ 2)) ∧
      ∀ y : w658516 s, (y : w384117 s) ∈ (w932981 s)⟮(Θ : w384117 s)⟯ → v489348 X b y →
        ∃ e : Polynomial (w222586 s), w901085 X (G b) e ∧ v671116 ν * y = Polynomial.aeval Θ e

def w352716 : Prop :=
  ∀ (s : ℕ) (K : w246491 s) [FiniteDimensional (w932981 s) K], Nonempty (w297992 K)

def v389074 : Prop :=
  ∀ (R ι : Type) [CommRing R] [Fintype ι] (D : Derivation ℤ R R) (v : ι → R) (P : MvPolynomial ι ℤ),
    D (aeval v P) = ∑ o, aeval v (pderiv o P) * D (v o)

def w945755 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (K : w246491 s) [FiniteDimensional (w932981 s) K] (𝒟 : w297992 K), 2 ≤ X → s ≤ b →
    Module.finrank (w932981 s) K ≤ b →
    (∀ f : K, w046834 X b f → w046834 X b f⁻¹ ∧ ∀ i, w046834 X (G b) (𝒟.D i f)) ∧
    (∀ v : Fin s → K, (∀ a, w046834 X b (v a)) → w046834 X (G b) (𝒟.det v)) ∧
    ∀ (ι : Type) [Fintype ι] (v : ι → K) (P : MvPolynomial ι ℤ), Fintype.card ι ≤ b → (∀ i, w046834 X b (v i)) →
      MatDer X b P → w046834 X (G b) (aeval v P)

def w742051 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Θ : w658516 s) (𝒟 : w297992 (w932981 s)⟮(Θ : w384117 s)⟯) (v : Option (Fin s) → (w932981 s)⟮(Θ : w384117 s)⟯)
    (j : Fin s), 2 ≤ X → s ≤ b → v489348 X b Θ → (minpoly (w222586 s) Θ).natDegree ≤ b → (∀ o, w046834 X b (v o)) →
    𝒟.det (fun i => v (some i)) ≠ 0 → 𝒟.det (Function.update (fun i => v (some i)) j (v none)) ≠ 0 →
    ∃ P, MatDer X (G b) P ∧ aeval v P = 0 ∧ aeval v (pderiv none P) ≠ 0 ∧ aeval v (pderiv (some j) P) ≠ 0

def w722575 : Prop := MaxDerivationCond → w740872 → w999631

end Arithmetic.submoduleMatrix.w930355
end
end

/- P.M43053 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.w249689
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.Core Arithmetic.submoduleMatrix.v542217

def v176865 : Prop := v483322 → ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c e θ b : ℕ) (A C Y : MatCoeffCarrier K n (α ⊕ β))
  (I : ProjH fun _ : α ⊕ β => n), 0 < n → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → C ∈ smDep p _ K 1 b →
  w445050 p K n den ^ e * A - C * Y ∈ maxIdealId p K n (θ + 1 : ℕ) b (rel p K n den num) * smDep p _ K 1 b → idlEqP p 1 I ≤ θ →
  w445050 p K n den ^ (e * (θ + 1)) * D p K I A ∈
    (Submodule.span K {x | ∃ I', idlEqP p 1 I' ≤ θ ∧ x = D p K I' Y} ⊔ sm15 p K n b (rel p K n den num)) *
      smDep p _ K 1 ((c + 2) * b + c * e * (θ + 1) : ℕ)

def maximalEqLog {φ R : Type} [One R] (v : R) (u : φ → R) : ℕ → Option φ → R
  | 1, none => 1
  | 1, some f => u f
  | _, none => v
  | _, some _ => 1
def w737394 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (ι κ φ : Type) (n k k' : ℕ) (r : Pt p κ (MatCoeffCarrier K n ι))
  (τ : ι → ℝ) (γ : ℕ → ℝ) (v a g h t w ℓ : MatCoeffCarrier K n ι) (u : φ → MatCoeffCarrier K n ι) (𝒳 : Submodule K (MatCoeffCarrier K n ι)), 2 * k + 2 ≤ k' → 1 ≤ k →
  v - (1 + a * g) ∈ sm15 p K n k r * smDep p _ K 1 k → a ∈ smDep p _ K 1 1 → g ∈ smDep p _ K 1 k → t ∈ smDep p _ K 1 1 →
  w ∈ smDep p _ K 1 1 → h ∈ smDep p _ K 1 k → ℓ ∈ smDep p _ K 1 1 → ℓ ∈ smDep p _ K τ (γ 2) → 𝒳 ≤ smDep p _ K 1 k → 𝒳 ≤ smDep p _ K τ (γ 1) →
  (∀ f, ∀ X ∈ 𝒳, ∃ B ∈ smDep p _ K 1 k, X - u f * B ∈ smDep p _ K 1 k ∧ X - u f * B ∈ smDep p _ K τ (γ 0) ∧
    g * (X - u f * B) ∈ sm15 p K n k r * smDep p _ K 1 k) →
  g * h ∈ (𝒳 ⊔ sm15 p K n k r) * smDep p _ K 1 k → ℓ - (t * h + v * w) ∈ sm15 p K n k r →
  ℓ ∈ null p K n k' r τ γ (maximalEqLog v u) 3
def w164863 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] (n : ℕ), 0 < n →
  (∀ F : MvPolynomial ι ℤ, grpOver p (fun _ : ι => n) K (MvPolynomial.map (Int.castRingHom K) F) =
    (aeval (aevalId p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1)) ∧
  (∀ (κ : Type) (r : Pt p κ (MatCoeffCarrier K n ι)) (k : ℕ) (i : κ), 1 ≤ k → (r i).coeff 0 ^ p ^ (n - 1) ∈ sm15 p K n k r) ∧
  (∀ (F : MvPolynomial ι K) (τ : ι → ℝ) (t₀ : ℝ), 0 ≤ t₀ → (∀ l ∈ F.vars, τ l ≤ t₀) →
    grpOver p (fun _ : ι => n) K F ∈ smDep p _ K τ (t₀ * F.totalDegree)) ∧
  ∀ (F : MvPolynomial ι K) (z : ι → ℤ), ev K _ (wittVec2 p K z) (grpOver p (fun _ : ι => n) K F) = eval (fun l => (z l : K)) F
def w579639 : Prop := ∀ (d : ℤ) (E : ℕ) (X : ℝ), d ≠ 0 → 0 ≤ X →
  ∃ a : ℤ, 0 < 1 + a * d ^ E ∧ X ≤ intHt (1 + a * d ^ E) ∧ intHt (1 + a * d ^ E) ≤ X + E * intHt d + 2 ∧ intHt a ≤ X + 1
def w956705 : Prop := ∀ (ι : Type) [Fintype ι] (F : MvPolynomial ι ℤ) (z : ι → ℤ) (k : ℕ) (A B : ℝ), F.totalDegree ≤ k →
  0 ≤ A → 0 ≤ B → (∀ a, intHt (F.coeff a) ≤ A) → (∀ l, intHt (z l) ≤ B) → intHt (eval z F) ≤ A + k * B + k * Fintype.card ι
abbrev w331980 (σ : Type) (κ : ℕ) : Type := {a : σ →₀ ℕ // a.degree = κ}
def w630761 : Prop := w528128 → ∀ (σ : Type) [Fintype σ] (κ m k : ℕ), 0 < m → ∃ (J₀ C : ℕ) (_ : Fintype (w331980 σ κ))
  (_ : DecidableEq (w331980 σ κ)), ∀ (J : ℝ) (x : σ → ℤ) (v : ℤ), J₀ ≤ J → (∀ s, intHt (x s) ≤ k * J) → 0 < v → (κ * k + 2) * J ≤ intHt v →
    (¬ ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ CharZeroH κ m J H ∧ eval x H = 0) →
    ∃ (t : w331980 σ κ → ℤ) (w y : w331980 σ κ → w331980 σ κ → ℤ), (∀ b i, y b i = t b * eval x (monomial i.1 1) + v * w b i) ∧
      (Matrix.of y).det ≠ 0 ∧ intHt (Matrix.of y).det ≤ C * intHt v ∧
      ∀ b i, intHt (y b i) ≤ intHt v - J / (4 * m) ∧ intHt (t b) ≤ intHt v ∧ intHt (w b i) ≤ intHt v
def w311403 (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
    (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
    (∀ l, intHt (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → CharZeroH k Q J den → (∀ l, CharZeroH k Q J (num l)) →
    eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
    (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
    0 ≤ γ → γ + 1 / k ≤ ∑ f, intHt (z (.inl (u f))) / J → M ≠ 0 → intHt M ≤ k * J →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ smDep p _ (ResGeo.PFC p) τ γ,
      v734020 p (ResGeo.PFC p) n (up p den) (fun l => up p (num l)) e u k P) →
    ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ CharZeroH κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0

def w333928 (s n k t a κ E k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : MatCoeffCarrier K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    w445050 p K n (β := β) den ≠ 0 → v734020 p K n den num e u k P → ∃ 𝒳, w808508 p K n den num e u a t κ E k' P 𝒳

def w934162 (σ : Type) [Fintype σ] (κ m k J₀ C : ℕ) [Fintype (w331980 σ κ)] [DecidableEq (w331980 σ κ)] : Prop :=
  ∀ (J : ℝ) (x : σ → ℤ) (v : ℤ), J₀ ≤ J → (∀ s, intHt (x s) ≤ k * J) → 0 < v → (κ * k + 2) * J ≤ intHt v →
    (¬ ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ CharZeroH κ m J H ∧ eval x H = 0) →
    ∃ (t : w331980 σ κ → ℤ) (w y : w331980 σ κ → w331980 σ κ → ℤ), (∀ b i, y b i = t b * eval x (monomial i.1 1) + v * w b i) ∧
      (Matrix.of y).det ≠ 0 ∧ intHt (Matrix.of y).det ≤ C * intHt v ∧
      ∀ b i, intHt (y b i) ≤ intHt v - J / (4 * m) ∧ intHt (t b) ≤ intHt v ∧ intHt (w b i) ≤ intHt v

abbrev SACarrier (α β σ : Type) (κ : ℕ) : Type := (α ⊕ β) ⊕ (Fin 3 ⊕ w331980 σ κ ⊕ w331980 σ κ × w331980 σ κ ⊕ w331980 σ κ × w331980 σ κ)
abbrev w287700 (β σ : Type) (κ : ℕ) : Type := β ⊕ (Fin 2 ⊕ w331980 σ κ × w331980 σ κ)
def w042063 (k κ E k' m C a : ℕ) : ℕ :=
  (C + 1) * (k + 1) ^ 2 * (k * k' + κ * k + E * (k ^ 2 + 2) + k + 4) + 4 * m + 2 * (k' + E + κ + 1) + a + 2

def w766367 : Prop := v483322 → w737394 → w164863 → w579639 → w956705 →
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k t κ E k' m J₁ C₁ mulEq_70 w205314 AevalEqSubmodSystem : ℕ)
    [Fintype (w331980 σ κ)] [DecidableEq (w331980 σ κ)], 0 < n → 0 < k → 0 < m →
    w333928 (Fintype.card σ) n k t (k * (k * t + 1)) κ E k' → w934162 σ κ m k J₁ C₁ →
    w933915 (SACarrier α β σ κ) (w287700 β σ κ) (Option φ) n 3 mulEq_70 w205314 AevalEqSubmodSystem → w042063 k κ E k' m C₁ (k * (k * t + 1)) ≤ mulEq_70 →
    w311403 α β σ φ n k κ m (w205314 + J₁ + k * Fintype.card α + 4 * AevalEqSubmodSystem + 1) (2 * AevalEqSubmodSystem + 1)

def w065807 : Prop := w737394 → w164863 → w579639 → w956705 → w630761 → w808822

def hom {ι : Type} (k : ℕ) (F : MvPolynomial ι ℤ) : MvPolynomial (Option ι) ℤ :=
  ∑ a ∈ F.support, monomial (a.mapDomain some + Finsupp.single none (k - a.degree)) (F.coeff a)
def w409182 : Prop := ∀ (ι : Type) (k : ℕ),
  (∀ F : MvPolynomial ι ℤ, F.totalDegree ≤ k → (hom k F).totalDegree ≤ k ∧ (∀ a, (hom k F).coeff a = 0 ∨ ∃ b, (hom k F).coeff a = F.coeff b) ∧
    ∀ (S : Type) [CommRing S] (x : Option ι → S) (t : ι → S), (∀ l, x (some l) = x none * t l) →
      aeval x (hom k F) = x none ^ k * aeval t F) ∧
  ∀ (H : MvPolynomial (Option ι) ℤ) (x : Option ι → ℤ) (t : ι → ℚ) (m : ℕ) (J : ℝ), 0 ≤ J → H ≠ 0 → H.IsHomogeneous k → CharZeroH k m J H →
    x none ≠ 0 → (∀ l, (x (some l) : ℚ) = x none * t l) → eval x H = 0 → ValSMon k m J t
def w851483 : Prop := ∀ (ι ι' : Type) (e : ι → ι') (k k' Q : ℕ) (J : ℝ) (F : MvPolynomial ι ℤ) (a a' : ι' →₀ ℕ),
  Function.Injective e → 3 * Q ≤ J → CharZeroH k (3 * Q) J F → k + a.degree ≤ k' → k + a'.degree ≤ k' →
  CharZeroH k' Q J (rename e F * monomial a 1) ∧ CharZeroH k' Q J (rename e F * (monomial a 1 - monomial a' 1))
def w008488 : Prop := ∀ (ι : Type) [Fintype ι] (t : ι → ℚ) (B : ℝ), (∀ l, Height.logHeight₁ (t l) ≤ B) → 0 ≤ B →
  ∃ (N : ℤ) (x : ι → ℤ), 0 < N ∧ (∀ l, (x l : ℚ) = N * t l) ∧ intHt N ≤ Fintype.card ι * B ∧ (∀ l, intHt (x l) ≤ Fintype.card ι * B) ∧
    ∀ q : ℕ, q.Prime → (∀ l, 0 ≤ padicValRat q (t l)) → ¬ (q : ℤ) ∣ N
def ClsPrimesCondition : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (a d : φ → ℤ) (b : ℤ), b ≠ 0 → (∀ f, a f ≠ 0 ∧ d f ≠ 0) →
  (∀ q : Nat.Primes, ¬ ((q : ℕ) : ℤ) ∣ d (cls q)) →
  ∃ u A B lam mu : φ → ℤ, (∀ f, 0 < u f ∧ A f * u f * b = B f * a f ∧ lam f * B f * d f + mu f * u f = 1 ∧
      intHt (u f) ≤ intHt (a f) ∧ intHt (A f) ≤ intHt (a f) ∧ intHt (B f) ≤ intHt b ∧ intHt (lam f) ≤ intHt (a f) ∧ intHt (mu f) ≤ intHt b + intHt (d f) + 1) ∧
    Pairwise (fun f f' => IsCoprime (u f) (u f')) ∧
    ∑ᶠ q : Nat.Primes, (padicValRat q ((a (cls q) : ℚ) / b) : ℝ) * Real.log (q : ℕ) ≤ ∑ f, intHt (u f)
def w407161 : Prop := ∀ (φ : Type) [Fintype φ] (cls : Nat.Primes → φ) (x : φ → ℚ) (y : ℚ), (∀ f, x f ≠ 0) → y ≠ 0 →
  ∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q) * y) : ℝ) * Real.log (q : ℕ) =
    (∑ᶠ q : Nat.Primes, (padicValRat q (x (cls q)) : ℝ) * Real.log (q : ℕ)) + Real.log |(y : ℝ)|
abbrev LeadInlCarrier (σ ν φ : Type) : Type := Option (σ ⊕ ν) ⊕ Option φ ⊕ φ × Fin 3
abbrev MvPInlCarrier (ζ φ : Type) : Type := Option φ × ζ ⊕ φ × Fin 2
section
variable {σ ν ζ φ : Type} [Fintype φ] [DecidableEq φ] (k a : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ)
  (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
def optionLeftEqZero (σ ν : Type) (T : Finset φ) : MvPolynomial (LeadInlCarrier σ ν φ) ℤ :=
  X (.inl none) * (∏ f : Option φ, X (.inr (.inl f))) * ∏ f ∈ T, X (.inr (.inr (f, 0)))
def o097893 (σ : Type) (f : Option φ) : MvPolynomial (LeadInlCarrier σ ν φ) ℤ := X (.inl (some (.inr (bi f))))
def w931249 : MvPolynomial (LeadInlCarrier σ ν φ) ℤ := rename .inl (hom k D) * (o097893 bi σ none * optionLeftEqZero σ ν Finset.univ)
def w800194 : MvPInlCarrier ζ φ → MvPolynomial (LeadInlCarrier σ ν φ) ℤ
  | .inl (f, w) => rename .inl (hom k (b f w)) * (X (.inr (.inl f)) * o097893 bi σ none * optionLeftEqZero σ ν Finset.univ)
  | .inr (f, i) => rename .inl (hom k D) * (optionLeftEqZero σ ν (Finset.univ.erase f) *
      if i = 0 then X (.inr (.inr (f, 1))) * o097893 bi σ (some f) * X (.inr (.inl none)) ^ a
      else o097893 bi σ none * (1 - X (.inr (.inr (f, 2))) * X (.inr (.inr (f, 1))) * X (.inr (.inl (some f))) ^ a))
end
def w099640 : Prop := v483322 → w409182 → ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ]
  (n k : ℕ), 0 < n → 0 < k → ∃ k', ∀ (p : ℕ) [Fact p.Prime] (D : MvPolynomial (σ ⊕ ν) ℤ)
    (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) (Q₀ : MatCoeffCarrier (ResGeo.PFC p) n σ)
    (R : Option φ → MatCoeffCarrier (ResGeo.PFC p) n ζ), D.totalDegree ≤ k → (∀ f w, (b f w).totalDegree ≤ k) → Q₀ ≠ 0 →
    Q₀ ∈ smDep p _ _ 1 k → (∀ f, R f ∈ smDep p _ _ 1 k ∧ w049283 p n D (b f) (bi f) Q₀ (R f)) →
    ∃ P, v734020 p (ResGeo.PFC p) n (up p (w931249 k D bi)) (fun l => up p (w800194 k (n * k) D b bi l))
        (fun s : Option σ => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0))) k' P ∧
      ∀ (τ : LeadInlCarrier σ ν φ ⊕ MvPInlCarrier ζ φ → ℝ) (t₀ : ℝ), τ (.inl (.inr (.inl none))) = t₀ → (∀ w, τ (.inr (.inl (none, w))) = t₀) →
        P ∈ smDep p _ _ τ (t₀ * (n * k : ℕ))
def w996363 (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ] (n k k' : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (D : MvPolynomial (σ ⊕ ν) ℤ)
    (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν) (Q₀ : MatCoeffCarrier (ResGeo.PFC p) n σ)
    (R : Option φ → MatCoeffCarrier (ResGeo.PFC p) n ζ), D.totalDegree ≤ k → (∀ f w, (b f w).totalDegree ≤ k) → Q₀ ≠ 0 →
    Q₀ ∈ smDep p _ _ 1 k → (∀ f, R f ∈ smDep p _ _ 1 k ∧ w049283 p n D (b f) (bi f) Q₀ (R f)) →
    ∃ P, v734020 p (ResGeo.PFC p) n (up p (w931249 k D bi)) (fun l => up p (w800194 k (n * k) D b bi l))
        (fun s : Option σ => .inl (s.map .inl)) (fun f => .inr (.inr (f, 0))) k' P ∧
      ∀ (τ : LeadInlCarrier σ ν φ ⊕ MvPInlCarrier ζ φ → ℝ) (t₀ : ℝ), τ (.inl (.inr (.inl none))) = t₀ → (∀ w, τ (.inr (.inl (none, w))) = t₀) →
        P ∈ smDep p _ _ τ (t₀ * (n * k : ℕ))

def w492142 (n k k' w205606 w351312 w187785 w162877 : ℕ) : ℕ :=
  8 * (n * k + 2) * (w187785 + 1) * (w205606 + w351312 + 2) ^ 2 * (k + 1) ^ 3 + k' + 2 * k + 2 * w162877 + n * k + 3

def w270373 : Prop := w409182 → w851483 → w008488 → ClsPrimesCondition → w407161 → w956705 →
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] [DecidableEq φ] (n k k' w132921 κ m w546469 w762839 : ℕ),
    0 < n → 0 < k → w996363 σ ν ζ φ n k k' →
    w311403 (LeadInlCarrier σ ν φ) (MvPInlCarrier ζ φ) (Option σ) φ n w132921 κ m w546469 w762839 →
    w492142 n k k' (Fintype.card σ) (Fintype.card ν) (Fintype.card ζ) (Fintype.card φ) ≤ w132921 →
    w679151 σ ν ζ φ n k κ m (w546469 + w132921 * (Fintype.card σ + Fintype.card ν + Fintype.card ζ + Fintype.card φ + 2) + 3 * w762839 + 1)
      (3 * w762839 + 2 * n * k ^ 2 + 1)

def w041575 : Prop := w270373 → w409182 → w851483 → w008488 → ClsPrimesCondition → w407161 → w956705 → w099640 → w705271

end Arithmetic.submoduleMatrix.w249689
end
end

/- P.M84101 -/
section
noncomputable section
namespace Arithmetic.V.v801307.w206212
open NumberField Module AbcStatement Height
open Arithmetic.modularCard (varLocalHeight logDiscr)
open Arithmetic.V.v801307.w220312

variable {F : Type} [Field F] [NumberField F]

theorem w825967 (hH : w291650) (v : InfinitePlace F) (x : 𝓞 F) :
    v (x : F) ≤ Real.exp (varLocalHeight x) := by
  obtain ⟨-, h⟩ := hH F
  obtain ⟨-, -, -, h0, -, -, -, -, h8Aux, -⟩ := h x x
  exact (h8Aux (varLocalHeight x) h0).mp le_rfl v

theorem w596325 (hH : w291650) (x : 𝓞 F) : 0 ≤ varLocalHeight x := by
  obtain ⟨-, h⟩ := hH F
  obtain ⟨-, -, -, h0, -⟩ := h x x
  exact h0

theorem w440727 (hH : w291650) (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ v : InfinitePlace F, v (x : F) ≤ Real.exp L) : varLocalHeight x ≤ L := by
  obtain ⟨-, h'⟩ := hH F
  obtain ⟨-, -, -, -, -, -, -, -, h8Aux, -⟩ := h' x x
  exact (h8Aux L hL).mpr h

theorem w561220 (hH : w291650) {x : 𝓞 F} (hx : x ≠ 0) :
    intHt (Algebra.norm ℤ x) = ∑ v : InfinitePlace F, v.mult * Real.log (v (x : F)) := by
  obtain ⟨-, h⟩ := hH F
  obtain ⟨-, -, -, -, -, -, -, h7, -⟩ := h x x
  exact h7 hx

theorem normLeFinrank (hH : w291650) (x : 𝓞 F) : intHt (Algebra.norm ℤ x) ≤ finrank ℚ F * varLocalHeight x := by
  obtain ⟨-, h⟩ := hH F
  obtain ⟨-, -, -, -, -, -, h6Aux, -⟩ := h x x
  exact h6Aux

theorem arithmeticEqLog (hH : w291650) (n : ℤ) : varLocalHeight (n : 𝓞 F) = intHt n := by
  obtain ⟨-, h⟩ := hH F
  obtain ⟨-, -, -, -, -, -, -, -, -, h9Aux⟩ := h 0 0
  exact h9Aux n

theorem w825331 {v : InfinitePlace F} {u : F} (hu : u ≠ 0) {t δ : ℝ}
    (h : |Real.log (v u) - t| ≤ δ) : Real.exp (t - δ) ≤ v u ∧ v u ≤ Real.exp (t + δ) := by
  have hp : 0 < v u := InfinitePlace.pos_iff.mpr hu
  have h' := abs_le.mp h
  constructor
  · calc Real.exp (t - δ) ≤ Real.exp (Real.log (v u)) := Real.exp_le_exp.mpr (by linarith)
      _ = v u := Real.exp_log hp
  · calc v u = Real.exp (Real.log (v u)) := (Real.exp_log hp).symm
      _ ≤ Real.exp (t + δ) := Real.exp_le_exp.mpr (by linarith)

theorem w873682 {x : 𝓞 F} (hx : x ≠ 0) :
    Real.log (Ideal.absNorm (Ideal.span {x})) = intHt (Algebra.norm ℤ x) := by
  have hs : Ideal.span {x} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hN : Ideal.absNorm (Ideal.span {x}) ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  rw [Ideal.absNorm_span_singleton] at hN ⊢
  have h0 : Algebra.norm ℤ x ≠ 0 := fun h => hN (by rw [h]; rfl)
  have hc : (((Algebra.norm ℤ x).natAbs : ℕ) : ℝ) = |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  have h1 : (1 : ℝ) ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
  unfold intHt
  rw [hc, max_eq_right h1]

theorem w218934 (hH : w291650) (hCD : w452771) {ζ : Type} [Fintype ζ]
    (z : ζ → F) :
    ∃ I : Ideal (𝓞 F), I ≠ ⊥ ∧ Real.log (Ideal.absNorm I) ≤ (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z i) ∧
      ∀ n ∈ I, ∃ m : Option ζ → 𝓞 F, m none = n ∧ (∀ i, (m (some i) : F) = n * z i) ∧
        Ideal.absNorm (Ideal.span (Set.range m)) * Ideal.absNorm I = Ideal.absNorm (Ideal.span {n}) := by
  classical
  obtain ⟨D, y, hD0, w409957, hy⟩ := hCD F ζ z
  set Do : 𝓞 F := ((D : ℤ) : 𝓞 F) with w767005
  have hDF : ((Do : 𝓞 F) : F) = (D : F) := by simp [w767005]
  have w827351 : (D : F) ≠ 0 := by exact_mod_cast hD0.ne'
  have w809025 : Do ≠ 0 := fun h => w827351 (by rw [← hDF, h]; simp)
  let c : Option ζ → 𝓞 F := fun o => Option.elim o Do y
  set 𝔠 := Ideal.span (Set.range c) with hMulRightApply
  have hle : Ideal.span {Do} ≤ 𝔠 :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span ⟨none, rfl⟩)
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.mpr hle
  have hs0 : Ideal.span {Do} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hI0 : I ≠ ⊥ := by rintro rfl; exact hs0 (by rw [hI, Ideal.mul_bot])
  have w692062 : Ideal.absNorm 𝔠 ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; intro h; exact hs0 (by rw [hI, h, Ideal.bot_mul])
  have w492223 : Ideal.absNorm I ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have hIdealEqPosOfNeZero_2 : Ideal.absNorm I ≤ Ideal.absNorm (Ideal.span {Do}) := by
    rw [hI, map_mul]; exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero w692062)
  refine ⟨I, hI0, ?_, ?_⟩
  · have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD0
    have hlpAux : intHt (D : ℤ) = Real.log D := by
      unfold intHt; rw [max_eq_right (by rw [Int.cast_natCast, abs_of_nonneg (by positivity)]; exact hD1)]
      rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
    have h1 : Real.log (Ideal.absNorm I) ≤ Real.log (Ideal.absNorm (Ideal.span {Do})) :=
      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero w492223) (by exact_mod_cast hIdealEqPosOfNeZero_2)
    rw [w873682                   w809025] at h1
    have h2 := normLeFinrank hH Do
    rw [w767005, arithmeticEqLog hH, hlpAux] at h2
    have hd0Aux : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
    calc Real.log (Ideal.absNorm I) ≤ finrank ℚ F * Real.log D := h1.trans h2
      _ ≤ finrank ℚ F * (finrank ℚ F * ∑ i, ht (z i)) := mul_le_mul_of_nonneg_left w409957 hd0Aux
      _ = (finrank ℚ F : ℝ) ^ 2 * ∑ i, ht (z i) := by ring
  · intro n hn
    have hmem : ∀ i, Do ∣ n * y i := fun i => by
      have : n * y i ∈ Ideal.span {Do} := by
        rw [hI, mul_comm]; exact Ideal.mul_mem_mul hn (Ideal.subset_span ⟨some i, rfl⟩)
      exact Ideal.mem_span_singleton.mp this
    choose e he using hmem
    let m : Option ζ → 𝓞 F := fun o => Option.elim o n e
    refine ⟨m, rfl, fun i => ?_, ?_⟩
    · have h1 : (n : F) * (y i : F) = (Do : F) * (e i : F) := by exact_mod_cast he i
      rw [(hy i).1, hDF] at h1
      apply mul_left_cancel₀ w827351
      change (D : F) * (e i : F) = (D : F) * ((n : F) * z i)
      rw [← h1]; ring
    · have hspanA := w901879 Do n m c (fun o => by
        cases o with
        | none => exact mul_comm _ _
        | some i => exact (he i).symm)
      have h2 := congrArg Ideal.absNorm hspanA
      rw [map_mul, map_mul, hI, map_mul] at h2
      rw [← hMulRightApply] at h2
      have h3 : Ideal.absNorm 𝔠 * (Ideal.absNorm (Ideal.span (Set.range m)) * Ideal.absNorm I) =
          Ideal.absNorm 𝔠 * Ideal.absNorm (Ideal.span {n}) := by
        rw [mul_comm (Ideal.absNorm 𝔠) (Ideal.absNorm (Ideal.span {n})), ← h2]; ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero w692062) h3

theorem w385561 {φ : Type} [Fintype φ] (L₀ : 𝓞 F) (L : φ → 𝓞 F) (h₀ : L₀ ≠ 0) :
    ∃ mvPEqDet : Ideal (𝓞 F), mvPEqDet ≠ ⊥ ∧
      Ideal.absNorm (Ideal.span (Set.range fun o : Option φ => Option.elim o L₀ L)) * Ideal.absNorm mvPEqDet
        = Ideal.absNorm (Ideal.span {L₀}) ∧
      ∀ U ∈ mvPEqDet, U ≠ 0 → ∃ (M : ℕ) (g : φ → 𝓞 F) (μ : 𝓞 F), 0 < M ∧
        M * Ideal.absNorm mvPEqDet = Ideal.absNorm (Ideal.span {U}) ∧
        (M : 𝓞 F) * L₀ = U * (∑ f, g f * L f + μ * L₀) := by
  classical
  set x : Option φ → 𝓞 F := fun o => Option.elim o L₀ L with hx
  set gg := Ideal.span (Set.range x) with hgg
  have hle : Ideal.span {L₀} ≤ gg :=
    (Ideal.span_singleton_le_iff_mem _).mpr (Ideal.subset_span ⟨none, rfl⟩)
  obtain ⟨mvPEqDet, hIdealGtElim⟩ := Ideal.dvd_iff_le.mpr hle
  have hs0 : Ideal.span {L₀} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  refine ⟨mvPEqDet, fun h => hs0 (by rw [hIdealGtElim, h, Ideal.mul_bot]), by rw [hIdealGtElim, map_mul], fun U hU hU0Aux => ?_⟩
  obtain ⟨mm, hmm⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hU)
  have w770191 : Ideal.span {U} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have w300728 : mm ≠ ⊥ := fun h => w770191 (by rw [hmm, h, Ideal.mul_bot])
  have w344011 : ((Ideal.absNorm mm : ℕ) : 𝓞 F) ∈ mm := Ideal.absNorm_mem mm
  have hmem : ((Ideal.absNorm mm : ℕ) : 𝓞 F) * L₀ ∈ Ideal.span {U} * gg := by
    have : Ideal.span {U} * gg = mm * Ideal.span {L₀} := by rw [hmm, hIdealGtElim]; ring
    rw [this]; exact Ideal.mul_mem_mul w344011 (Ideal.mem_span_singleton_self L₀)
  obtain ⟨zzA, w808970, w752057⟩ := Ideal.mem_span_singleton_mul.mp hmem
  obtain ⟨cc, hcc⟩ := (Submodule.mem_span_range_iff_exists_fun (𝓞 F)).mp w808970
  refine ⟨Ideal.absNorm mm, fun f => cc (some f), cc none,
    Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff]), by rw [hmm, map_mul, mul_comm], ?_⟩
  rw [← w752057, ← hcc, Fintype.sum_option]
  simp only [hx, Option.elim, smul_eq_mul]
  ring

end Arithmetic.V.v801307.w206212
end
end

/- P.M48614 -/
section
noncomputable section
namespace Arithmetic.V.w618655.MatFld
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement Arithmetic.submoduleMatrix.v542217 Arithmetic.V.v801307
open Arithmetic.modularCard (varLocalHeight logDiscr)
open Fintype (card)
variable (G : ℕ → ℕ)

def w420545 (g : ℕ) {γ ι ζ φ : Type} (𝒜 : v748001 γ ι ζ φ) : Prop :=
  BddDegA g 𝒜.D ∧ w596923 g 𝒜.W ∧ (∀ f i, w596923 g (𝒜.z f i)) ∧ ∀ f, w596923 g (𝒜.β f)

def w649349 {γ σ ν ζ φ : Type} (𝒜 : v748001 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (d e : ℕ) (δ C r ρ : ℝ) :
    Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 + Real.log |(discr F : ℝ)| ≤ ρ * J → w094771 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → w021680 c t 𝒜.D ≠ 0 → w930919 c t ϑ 𝒜.W = 0 → (∀ f, w930919 c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (w930919 c t ϑ (𝒜.z (b w) i) / w021680 c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (w930919 c t ϑ (𝒜.z (a v) i) / w021680 c t 𝒜.D) ≤ 1) →
      δ * J ≤ w136331 (fun f => w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) a b →
      w739731 e (r * J) fun l => t (.inl l)

def w457236 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : v748001 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d g : ℕ) (δ C r : ℝ), q 𝒜.W.natDegree → 0 < n → 𝒜.v961944 I →
    𝒜.w026080 I n k e → n + k + e + d + card γ + card σ + card ν + card ζ + card φ ≤ g → w420545 g 𝒜 →
    1 ≤ g * δ → C ≤ g → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧ w649349 𝒜 I d e δ C r ρ

def w338079 : Prop := ∀ n N : ℕ, 0 < n → ∃ t ≤ G (n + N), ∀ k κ a : ℕ, ∃ E k' : ℕ,
  E + k' ≤ G (n + N + k + κ + a) ∧ ∀ (p : ℕ) [Fact p.Prime]
  (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ), den.totalDegree ≤ N →
  (∀ l, (num l).totalDegree ≤ N) → w445050 p K n (β := β) den ≠ 0 → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
  MvPDen p K n den num e u τ γ κ k → w363468 p K n den num e u τ (a * γ + t₀ * t) a a κ E k'

def w682094 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d a a' κ E g : ℕ) (r : ℝ),
  0 < n → n + k + d + a + a' + κ + E + card γ + card α + card β + card σ ≤ g → BddDegA g den →
  (∀ l, BddDegA g (num l)) → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    w980936 den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤ a * intHt (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ResGeo.PFC p),
      w445050 p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      w363468 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    w094033 κ (r * J) fun i => z (.inl (e i))

def w134138 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d κ g : ℕ) (r : ℝ),
  0 < n → 0 < k → n + k + d + κ + card γ + card α + card β + card σ ≤ g → BddDegA g den →
  (∀ l, BddDegA g (num l)) → 1 ≤ g * r → ∃ ρ : ℝ, 1 ≤ G g * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    w980936 den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1 / k) * J ≤ intHt (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ResGeo.PFC p),
      MvPDen p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    w094033 κ (r * J) fun i => z (.inl (e i))

def w247575 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k →
  ∃ ρ : ℝ, 1 ≤ G (d + card ι + card κ + n + s + k) * ρ ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    logDiscr F ≤ ρ * J → (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, varLocalHeight ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (intHt (Algebra.norm ℤ (z (u j))) / J)) → M ≠ 0 → intHt M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResGeo.PFC p))) ∧
      ∀ Q ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (ResGeo.PFC p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, grpOver p _ _ (X (u j, i))) ^ g j) s,
        ev (ResGeo.PFC p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) Q = 0

def w627133 : Prop := ∀ (d a c : ℕ) (Γ : Fin d → ℕ), ∃ k ≤ G (d + a + c + ∑ i, Γ i),
  ∀ (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] (n : ℕ)
  (I : Submodule K (MatCoeffCarrier K n ι)) (g : MatCoeffCarrier K n ι) (h ℓ t w v : Fin d → MatCoeffCarrier K n ι), g ∈ smDep p _ K 1 c →
  (∀ i, h i ∈ smDep p _ K 1 c ∧ ℓ i ∈ smDep p _ K 1 c ∧ t i ∈ smDep p _ K 1 c ∧ w i ∈ smDep p _ K 1 c ∧ v i ∈ smDep p _ K 1 c ∧
    ℓ i - (t i * h i + w i * v i) ∈ I) →
  let F : ℕ → MatCoeffCarrier K n ι := fun j => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ i ^ (a + Γ i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ Γ i else h i ^ a
  ∀ j : Fin d, F (j + 1) ∈ smDep p _ K 1 k ∧
    F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ Γ j} ⊔ I ⊔ Submodule.span K {F j}) * smDep p _ K 1 k

def w207829 : Prop := ∀ (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ, C ≤ G (d + card μ) ∧
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, varLocalHeight (y i) ≤ Y) → L + Y + C * logDiscr F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, varLocalHeight (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      varLocalHeight (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * logDiscr F ∧
      varLocalHeight (t b) ≤ 2 * Real.log w ∧ varLocalHeight (v b i) ≤ 2 * Real.log w

def w709533 : Prop := ∀ (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ) (g : ℕ), BddDegA g f →
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ g) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L → (∀ j, varLocalHeight (c j) ≤ L) →
    (∀ a, varLocalHeight ((specialize c f).coeff a) ≤ G g * L) ∧ ∀ x : α → 𝓞 F, (∀ l, varLocalHeight (x l) ≤ L) → varLocalHeight (w021680 c x f) ≤ G g * L

def w973198 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : 𝓞 F) (m : ℤ), m ≠ 0 →
  ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ varLocalHeight y ≤ intHt m + G (finrank ℚ F) * logDiscr F

def w615660 : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₀ ≤ G (d + N + n + k + a + a' + κ + E),
  ∀ Γ : ℕ → ℕ, ∀ k' ≥ G (d + N + n + k + a + a' + κ + E + ∑ j ∈ Finset.range d, Γ j),
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : v409706 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, w363468 p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + Γ i) * s + Γ i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : Pt p (v409706 α β μ × Fin d) K,
      (∀ Q ∈ null (ι := v409706 α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C) (fun l => aevalId p (fun _ : v409706 α β μ × Fin d => n) K (l, q.2))
          (w101214 (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, grpOver p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j = 0 then 1 else Γ (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0

def w583528 : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A g : ℕ) (C : ℝ), card ζ + card φ + d + A ≤ g →
  C ≤ g → ∃ N ≤ G g,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J : ℝ) (z : φ → ζ → F) (β : φ → F)
    (a : InfinitePlace F → φ) (b : FinitePlace F → φ), logDiscr F ≤ J → (∀ f i, ht (z f i) ≤ C * J) →
    (∀ f, β f ≠ 0 ∧ ht (β f) ≤ C * J) → (∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) →
    (∀ (v : InfinitePlace F) i, v (z (a v) i) ≤ 1) →
    ∃ (n : φ → Bool → 𝓞 F) (w : φ → Bool → ζ → 𝓞 F) (y g : φ → 𝓞 F) (U M μ : 𝓞 F) (ν ν' : ℝ),
      (∀ f s, n f s ≠ 0 ∧ varLocalHeight (n f s) ≤ ν ∧ ∀ i, (w f s i : F) = n f s * z f i ∧ varLocalHeight (w f s i) ≤ ν) ∧
      (∀ f, varLocalHeight (y f) ≤ ν' ∧ varLocalHeight (g f) ≤ N * J) ∧ ν ≤ N * J ∧ ν' ≤ N * J ∧ U ≠ 0 ∧ varLocalHeight U ≤ N * J ∧ M ≠ 0 ∧
      varLocalHeight M ≤ N * logDiscr F ∧ varLocalHeight μ ≤ N * J ∧ ∑ f, (y f : F) * n f true ^ A / β f ≠ 0 ∧
      (M : F) * ∑ f, (y f : F) * n f true ^ A / β f =
        U * (∑ f, (g f : F) * n f false ^ A / β f + μ * ∑ f, (y f : F) * n f true ^ A / β f) ∧
      d * (ν' + A * ν) + w136331 β a b ≤ intHt (Algebra.norm ℤ U) + N * logDiscr F

def w341158 : Prop := ∀ (γ ι ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : v748001 γ ι ζ φ) (A e g : ℕ),
  𝒜.W.natDegree = 1 → A + e + card ζ + card φ ≤ g → w420545 g 𝒜 →
  ∃ den cof num, BddDegA (G g) den ∧ BddDegA (G g) cof ∧ (∀ l, BddDegA (G g) (num l)) ∧ w807485 𝒜 A e den cof num

def w825353 : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  (𝒜 : v748001 γ (σ ⊕ ν) ζ φ) (n k e g : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 → w807485 𝒜 (n * k) e den cof num →
  n + k + e + card σ + card ν + card ζ + card φ ≤ g → w420545 g 𝒜 → BddDegA g den → BddDegA g cof →
  (∀ l, BddDegA g (num l)) → ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (ResGeo.PFC p))
    (c : γ → WittVector p (ResGeo.PFC p)), (∀ g, c' (some g) = c' none * c g) →
    ∀ (m : ℕ) (Q A : Fin m → MatCoeffCarrier (ResGeo.PFC p) n σ) (R : Fin m → φ → MatCoeffCarrier (ResGeo.PFC p) n ζ)
      (h : MvPolynomial σ (ResGeo.PFC p)), h ≠ 0 → h.totalDegree ≤ e → grpOver p _ _ h = ∑ i, A i * Q i →
    (∀ i, A i ∈ smDep p _ _ 1 k ∧ ∀ f, R i f ∈ smDep p _ _ 1 k ∧ 𝒜.FpDual p n c f (Q i) (R i f)) →
    ∀ (τ : LeadInlCarrier (σ ⊕ ν) φ ⊕ v834387 ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (LeadInlCarrier.v796865 f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ G g, MvPDen p _ n (specialize c' den) (fun l => specialize c' (num l)) LeadInlCarrier.v412643 (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def w791717 : Prop := ∀ G G', Lift G G' → w333841 G → w247575 G'
def w414464 : Prop := ∀ G G', Lift G G' → w627133 G'
def w487287 : Prop := v483322 → ∀ G G', Lift G G' → w627133 G → w615660 G'
def w298177 : Prop := ∀ G G', Lift G G' → w709533 G'
def w559380 : Prop := submoduleMatrix.Core.w198181 → ∀ G G', Lift G G' →
  w973198 G' ∧ w207829 G'
def w542569 : Prop := w041269 → ∀ G G', v383889 1 G G' → w247575 G → w615660 G →
  w207829 G → w709533 G → w682094 G'
def w652234 : Prop := v483322 → ∀ G G', Lift G G' → w338079 G'
def w093826 : Prop := ∀ G G', Lift G G' → w338079 G → w709533 G → w682094 G →
  w134138 G'
def w546717 : Prop := w041269 → w452771 → ∀ G G', Lift G G' → w973198 G → w583528 G'
def w967222 : Prop := ∀ G G', Lift G G' → w341158 G'
def w344063 : Prop := v483322 → ∀ G G', Lift G G' → w709533 G → w825353 G'
def w467986 : Prop := w452771 → ∀ G G', Lift G G' → w134138 G → w583528 G →
  w341158 G → w825353 G → w709533 G → w332159 G → w457236 G' (· = 1)

end Arithmetic.V.w618655.MatFld
end
end

/- P.M44174 -/
section
noncomputable section
namespace Arithmetic.V.v748001
open APF APF.PPM.WCP Polynomial

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ)

def w714333 {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (k : ℝ) : Submodule K S :=
  (smDep p (fun _ : η => n) K 1 k).map (ev K _ x).toLinearMap

def w130144 {η S : Type} [CommRing S] [Algebra K S] (x : η → WittVector p S) (c : ℝ) (a : WittVector p S) : Prop :=
  ∀ j < n, a.coeff j ∈ w714333 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n)
end

def w800262 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S),
    Monotone (w714333 p K n x) ∧ (1 : S) ∈ w714333 p K n x 0 ∧
    (∀ a b y z, y ∈ w714333 p K n x a → z ∈ w714333 p K n x b → y * z ∈ w714333 p K n x (a + b)) ∧
    (∀ l, w130144 p K n x 1 (x l)) ∧ (∀ m : ℤ, w130144 p K n x 0 m) ∧
    (∀ (c : ℕ) a b, w130144 p K n x c a → w130144 p K n x c b → w130144 p K n x c (a + b) ∧ w130144 p K n x c (-a)) ∧
    (∀ (c c' : ℕ) a b, w130144 p K n x c a → w130144 p K n x c' b → w130144 p K n x (c + c' : ℕ) (a * b)) ∧
    ∀ (η' : Type) (y : η' → WittVector p S) (c : ℕ) (k : ℝ), (∀ l, w130144 p K n x c (y l)) →
      w714333 p K n y k ≤ w714333 p K n x (c * k)

def w321566 : Prop := ∀ G c n : ℕ, ∃ c' : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type)
  [CommRing S] [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S),
    g.natDegree ≤ G → (∀ k, w130144 p K n x c (g.coeff k)) → g.eval θ = 0 → u * ((derivative g).eval θ).coeff 0 = 1 →
    w130144 p K n x c (WittVector.teichmuller p (θ.coeff 0)) → w130144 p K n x c (WittVector.teichmuller p u) →
    w130144 p K n x c' θ

def w823928 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S) (v u : S) (c k : ℕ), 0 < n → v * u = 1 →
    w130144 p K n x c (WittVector.teichmuller p v) →
    ∀ y ∈ w714333 p K n (fun o : Option η => o.elim (WittVector.teichmuller p u) x) k,
      v ^ (k * p ^ (n - 1)) * y ∈ w714333 p K n x ((c + 1) * k : ℕ)

def w962286 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n N : ℕ) (η S : Type) [CommRing S]
  [Algebra K S] (x : η → WittVector p S) (e : Fin N → S) (k : ℝ), 0 < n →
    (∀ j < N, ∃ l, (∏ i, (X - C (e i))).coeff j = (x l).coeff 0) →
    ∀ y ∈ w714333 p K n (fun o : Option η => o.elim (WittVector.teichmuller p e)
      fun l => WittVector.map (Pi.constRingHom (Fin N) S) (x l)) k, ∑ i, y i ∈ w714333 p K n x k

def expBd {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S) (i : Fin N) : S :=
  (derivative (∏ j, (X - C (ε j)))).eval (ε i) * ε i

def v415492 : Prop := ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, 0 < E ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
  [CharP K p] (η ζ Ω : Type) [Field Ω] [Algebra K Ω] (x : η → WittVector p Ω) (ε : Fin N → WittVector p Ω)
  (Z : Fin N → ζ → WittVector p Ω) (a : ζ → Fin (M + 1) → η) (R : psIdl K fun _ : ζ => n) (y : Ω),
    (∀ i, (expBd ε i).coeff 0 ≠ 0) → (∀ j < N, ∃ l, (∏ i, (X - C (ε i))).coeff j = x l) →
    (∀ i w, ε i ^ M * Z i w = ∑ j, x (a w j) * ε i ^ (M - j)) → R ∈ smDep p _ K 1 k → (∀ i, y = ev K _ (Z i) R) →
    (∑ i, expBd ε i ^ E).coeff 0 ^ p ^ (n - 1) * y ∈ w714333 p K n x k'

def w121183 : Prop := ∀ N E : ℕ, ∃ τ : MvPolynomial (Fin N) ℤ, ∀ (S : Type) [CommRing S] (ε : Fin N → S),
  MvPolynomial.aeval (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) τ = ∑ i, expBd ε i ^ E

def v413340 : Prop := ∀ (S : Type) [CommRing S] [IsDomain S] (N : ℕ) (Θ : Fin N → S) (ϑ u : S),
  let W := ∏ i, (X - C (Θ i))
  let η := W.eval ϑ * u
  let ε := fun i => (∏ j ∈ Finset.univ.erase i, (ϑ - Θ j)) * u
  u * (derivative W).eval ϑ = 1 → η ≠ 0 → (∀ i, ε i * (ϑ - Θ i) = η) ∧
    (∀ j < N, (∏ i, (X - C (ε i))).coeff j = (-1) ^ (N - j) * (hasseDeriv (N - j) W).eval ϑ * η ^ (N - j - 1) * u) ∧
    ∀ (M : ℕ) (a : S[X]) (i : Fin N), a.natDegree ≤ M →
      ε i ^ M * a.eval (Θ i) = ∑ j : Fin (M + 1), (hasseDeriv j a).eval ϑ * (-η) ^ (j : ℕ) * ε i ^ (M - j)

def w156565 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [CharP Ω p] [IsAlgClosed Ω]
  (W : (WittVector p Ω)[X]), W.Monic → (W.map WittVector.constantCoeff).Separable →
    ∃ Θ : Fin W.natDegree → WittVector p Ω, W = ∏ i, (X - C (Θ i)) ∧ Function.Injective fun i => (Θ i).coeff 0

def w895891 : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : v748001 γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n : ℕ)
  (c : γ → WittVector p (ResGeo.PFC p)) (f : φ) (Q₀ : psIdl (ResGeo.PFC p) fun _ : σ => n) (k : ℝ), 0 < n → 𝒜.W = X →
    (∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra (ResGeo.PFC p) Ω] (x : Pt p (σ ⊕ ν) Ω) (β : WittVector p Ω)
      (Z : Pt p ζ Ω), let c' := fun g => WittVector.map (algebraMap (ResGeo.PFC p) Ω) (c g)
      Function.Injective (ev (ResGeo.PFC p) (fun _ : σ ⊕ ν => n) x) → (w021680 c' x 𝒜.D).coeff 0 ≠ 0 →
      (∀ i, w021680 c' x 𝒜.D * Z i = w930919 c' x 0 (𝒜.z f i)) → w021680 c' x 𝒜.D * β = w930919 c' x 0 (𝒜.β f) →
      ∃ y ∈ w714333 p (ResGeo.PFC p) n Z k,
        ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * y) →
    ∃ R ∈ smDep p _ (ResGeo.PFC p) 1 k, 𝒜.FpDual p n c f Q₀ R

abbrev Base (N M : ℕ) (ζ : Type) : Type := Fin N ⊕ Option ζ × Fin (M + 1) ⊕ Unit

structure v696127 {γ σ ν ζ φ : Type} (𝒜 : v748001 γ (σ ⊕ ν) ζ φ) (M : ℕ) (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ)
    (ℬ : v748001 γ (σ ⊕ Option ν) (Base 𝒜.W.natDegree M ζ) φ) : Prop where
  trivial : ℬ.W = X
  values : ∀ (S : Type) [CommRing S] (c : γ → S) (x : σ ⊕ Option ν → S), IsUnit (w021680 c x ℬ.D) →
    let χ := w021680 c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    ∃ u : S, u * (derivative (𝒜.W.map χ)).eval ϑ = 1 ∧ IsUnit (χ 𝒜.D) ∧ ∀ f, IsUnit (((𝒜.β f).map χ).eval ϑ) ∧
      let η := (𝒜.W.map χ).eval ϑ * u
      (∀ β, w021680 c x ℬ.D * β = w930919 c x 0 (ℬ.β f) → χ 𝒜.D * β = ((𝒜.β f).map χ).eval ϑ) ∧
      ∀ Z : Base 𝒜.W.natDegree M ζ → S, (∀ w, w021680 c x ℬ.D * Z w = w930919 c x 0 (ℬ.z f w)) →
        (∀ j, Z (.inl j) = (-1) ^ (𝒜.W.natDegree - j) * (hasseDeriv (𝒜.W.natDegree - j) (𝒜.W.map χ)).eval ϑ *
          η ^ (𝒜.W.natDegree - j - 1) * u) ∧
        (∀ i j, χ 𝒜.D * Z (.inr (.inl (some i, j))) = (hasseDeriv j ((𝒜.z f i).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        (∀ j, ((𝒜.β f).map χ).eval ϑ * Z (.inr (.inl (none, j))) =
          (hasseDeriv j ((𝒜.β f).map χ)).eval ϑ * (-η) ^ (j : ℕ)) ∧
        MvPolynomial.aeval (fun j => Z (.inl j)) τ * Z (.inr (.inr ())) = 1
  ne_zero : ∀ (F : Type) [Field F] (c : γ → F) (x : σ ⊕ Option ν → F),
    let χ := w021680 c (x ∘ Sum.map id some)
    let ϑ := x (.inr none)
    χ 𝒜.D ≠ 0 → (𝒜.W.map χ).eval ϑ = 0 → (derivative (𝒜.W.map χ)).eval ϑ ≠ 0 →
      (∀ f, ((𝒜.β f).map χ).eval ϑ ≠ 0) →
      MvPolynomial.aeval (fun j : Fin 𝒜.W.natDegree => if (j : ℕ) + 1 = 𝒜.W.natDegree then (-1 : F) else 0) τ ≠ 0 →
      w021680 c x ℬ.D ≠ 0

def v304901 : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : v748001 γ (σ ⊕ ν) ζ φ) (M : ℕ)
  (τ : MvPolynomial (Fin 𝒜.W.natDegree) ℤ), ∃ ℬ, v696127 𝒜 M τ ℬ

def w754724 {N : ℕ} (E : ℕ) (τ : MvPolynomial (Fin N) ℤ) : Prop := ∀ (S : Type) [CommRing S] (ε : Fin N → S),
  MvPolynomial.aeval (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) τ = ∑ i, expBd ε i ^ E

def w022963 {γ σ ν ζ φ : Type} (𝒜 : v748001 γ (σ ⊕ ν) ζ φ) (p : ℕ) [Fact p.Prime] (n k : ℕ)
    (c : γ → WittVector p (ResGeo.PFC p)) (f : φ) (Q₀ : psIdl (ResGeo.PFC p) fun _ : σ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (ResGeo.PFC p) S] (x : Pt p (σ ⊕ ν) S),
    let c' := fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)
    (w021680 c' x 𝒜.D).coeff 0 ≠ 0 → ∃ R ∈ smDep p (fun _ : ζ => n) (ResGeo.PFC p) 1 k,
      ∀ (Θ β : WittVector p S) (Z : Pt p ζ S), w930919 c' x Θ 𝒜.W = 0 →
        (∀ i, w021680 c' x 𝒜.D * Z i = w930919 c' x Θ (𝒜.z f i)) → w021680 c' x 𝒜.D * β = w930919 c' x Θ (𝒜.β f) →
        ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * ev (ResGeo.PFC p) _ Z R

def w161598 : Prop := ∀ N M n k : ℕ, 0 < n → ∃ E k' : ℕ, 0 < E ∧ k ≤ k' ∧
  ∀ (γ σ ν ζ φ : Type) (𝒜 : v748001 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) τ ℬ, 𝒜.W.natDegree = N →
    (∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M) → 𝒜.v961944 I → w754724 E τ → v696127 𝒜 M τ ℬ →
    ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (ResGeo.PFC p)) f Q₀, w094771 I c → w022963 𝒜 p n k c f Q₀ →
      ∃ R' ∈ smDep p _ (ResGeo.PFC p) 1 k', ℬ.FpDual p n c f Q₀ R'

def w418316 : Prop := ∀ (γ σ ν ζ φ : Type) (𝒜 : v748001 γ (σ ⊕ ν) ζ φ) (I : Ideal (MvPolynomial γ ℤ)) (M E : ℕ)
  τ ℬ (d e : ℕ) (δ C : ℝ), 0 < E → 𝒜.v961944 I → w754724 E τ → v696127 𝒜 M τ ℬ →
    ℬ.w150162 I d e δ C → 𝒜.w150162 I d e δ C

def w267156 : Prop := w800262 → w321566 → w823928 → w962286 → v415492
def w969188 : Prop := w800262 → v415492 → v413340 → w156565 → w895891 → w161598

theorem w999600 (sum : w121183) (base : v304901) (form : w161598) (lift : w418316) : w727392 := by
  intro h γ σ ν ζ φ _ _ _ _ _ 𝒜 I n k e d _ hn etaleLam fmA δ hδ C
  obtain ⟨M, hM⟩ : ∃ M, ∀ f, (𝒜.β f).natDegree ≤ M ∧ ∀ i, (𝒜.z f i).natDegree ≤ M := by
    obtain ⟨M₁, h₁⟩ := (Set.finite_range fun f => (𝒜.β f).natDegree).bddAbove
    obtain ⟨M₂, h₂⟩ := (Set.finite_range fun q : φ × ζ => (𝒜.z q.1 q.2).natDegree).bddAbove
    exact ⟨max M₁ M₂, fun f => ⟨le_max_of_le_left (h₁ ⟨f, rfl⟩), fun i => le_max_of_le_right (h₂ ⟨(f, i), rfl⟩)⟩⟩
  obtain ⟨E, k', hE, hk, form⟩ := form 𝒜.W.natDegree M n k hn
  obtain ⟨τ, hτ⟩ := sum 𝒜.W.natDegree E
  obtain ⟨ℬ, hℬ⟩ := base γ σ ν ζ φ 𝒜 M τ
  have et' : ℬ.v961944 I := fun S _ c x Θ _ _ _ => by simp [hℬ.trivial, w930919]
  have w502181 : ℬ.w026080 I n k' e := fun p _ hp c hc => by
    obtain ⟨m, Q, A, R, g, h₀, he, hg, hR⟩ := fmA p (hk.trans_lt hp) c hc
    choose R' h₁ h₂ using fun i f => form γ σ ν ζ φ 𝒜 I τ ℬ rfl hM etaleLam hτ hℬ p c f (Q i) hc
      fun S _ _ _ x hD => ⟨R i f, ((hR i).2 f).1, fun Θ β Z => ((hR i).2 f).2 S x Θ β Z hD⟩
    exact ⟨m, Q, A, R', g, h₀, he, hg, fun i =>
      ⟨depIffSupp.2 fun a ha => (depIffSupp.1 (hR i).1 a ha).trans (Nat.cast_le.2 hk), fun f => ⟨h₁ i f, h₂ i f⟩⟩⟩
  exact lift γ σ ν ζ φ 𝒜 I M E τ ℬ d e δ C hE etaleLam hτ hℬ
    (h γ σ (Option ν) _ φ ℬ I n k' e d (by simp [hℬ.trivial]) hn et' w502181 δ hδ C)

end Arithmetic.V.v748001
end
end

/- P.M49831 -/
section
noncomputable section
namespace Arithmetic.V.v756704
open APF APF.PPM.WCP NumberField Module AbcStatement
open Arithmetic.submoduleMatrix.Core (BinGauss)

def w787351 {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (𝒞 : Set (v943885 Φ B s)) (l D n k p₀ : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p₀ < p → ∀ c : γ → WittVector p (ResGeo.PFC p), w094771 I c →
    ∃ Q : psIdl (ResGeo.PFC p) fun _ : Fin s => n, Q ≠ 0 ∧ Q ∈ smDep p _ _ 1 k ∧
      ∀ κ ∈ 𝒞, ∃ R, R ∈ smDep p _ _ 1 k ∧ κ.FpDual 𝓜 l D p n c Q R

def w679521 : Prop := ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B), 0 < s →
  ∃ D c : ℕ, ∀ l : ℕ, ∃ n W k : ℕ, 0 < n ∧ ∀ (A : ℕ) (I : Ideal (MvPolynomial γ ℤ)), w072041 𝓜 I →
    w787351 𝓜 I {κ | κ.NatAbsMin l c W A} l D n k (max k A)

def w116489 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    w072041 𝓜 I → w233324 𝓜 I → ∀ n k : ℕ, 0 < n → ∀ C : ℝ, ∃ e : ℕ,
    ∀ (𝒞 : Set (v943885 Φ B s)) (l D p₀ d : ℕ) (C' : ℝ), 𝒞.Finite → w787351 𝓜 I 𝒞 l D n k p₀ →
    ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ)
          (a : InfinitePlace F → v943885 Φ B s) (b : FinitePlace F → v943885 Φ B s),
          1 + Real.log |(discr F : ℝ)| ≤ ρ * J → w094771 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J →
          (∀ f, ht (v f) ≤ C * J) → (∀ j, ht (u j : F) ≤ C' * J) → w021680 c t 𝓜.dl ≠ 0 → w930919 c t ϑ 𝓜.W = 0 →
          (∀ f, w021680 c t 𝓜.dl * v f = w930919 c t ϑ (𝓜.el f)) →
          (∀ w, a w ∈ 𝒞 ∧ ∀ i, w ((a w).tower 𝓜 v u i) ≤ 1) → (∀ w, b w ∈ 𝒞 ∧ ∀ i, w ((b w).tower 𝓜 v u i) ≤ 1) →
          d * J ≤ w136331 (fun κ : v943885 Φ B s => κ.mvP4 𝓜 l D v u) a b → w739731 e (r * J) t

def w119245 : Prop := w138618 → w664717 →
  (∀ (p : ℕ) [Fact p.Prime], Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w865998 p (ResGeo.PFC p)) → w679521

def w394318 : Prop :=
  v621234.w456965 → w641554 → w124178 → (v861628 fun _ => True) → w116489

def w453236 : Prop := w679521 → w116489 → w711889 → w915604 → w429776 Set.univ

theorem w560809 (w572856 : ∀ (p : ℕ) [Fact p.Prime], Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition.w865998 p (ResGeo.PFC p))
    (family : v621234.w456965) (w960936 : w138618) (w650267 : w664717) (cover : w641554)
    (finite : w711889) (sizes : w124178) (values : w839990) (below : w182898) (loc : w486023)
    (height : w037438) (valE2 : w391917) (choice : w458346) (fmA : w119245)
    (formula : w394318) (gate : w453236) : w266647 := fun product =>
  gate (fmA w960936 w650267 w572856) (formula family cover sizes product) finite
    (choice sizes values (valE2 below) loc height)

end Arithmetic.V.v756704
end
end

/- P.M08193 -/
section
noncomputable section
namespace Arithmetic.V.v801307.w162509
open NumberField Module AbcStatement Height
open Arithmetic.modularCard (varLocalHeight logDiscr)
open Arithmetic.V.v801307.w220312 Arithmetic.V.v801307.w206212

variable {F : Type} [Field F] [NumberField F]

theorem w203496 {φ : Type} [Fintype φ] (v : InfinitePlace F) (t : φ → F) (f₀ : φ) (c : ℝ)
    (h0 : Real.exp c ≤ v (t f₀)) (h1 : ∀ f ≠ f₀, v (t f) ≤ Real.exp c / (2 * Fintype.card φ)) :
    Real.exp c / 2 ≤ v (∑ f, t f) := by
  classical
  have : Nonempty φ := ⟨f₀⟩
  have hcard : (0 : ℝ) < Fintype.card φ := by exact_mod_cast Fintype.card_pos
  set R := ∑ f ∈ Finset.univ.erase f₀, t f with hR
  have hsplit : ∑ f, t f = t f₀ + R := (Finset.add_sum_erase _ _ (Finset.mem_univ f₀)).symm
  have htriAux : v (t f₀) ≤ v (∑ f, t f) + v R := by
    have e : t f₀ = ∑ f, t f + -R := by rw [hsplit]; ring
    calc v (t f₀) = v.1 (∑ f, t f + -R) := by rw [InfinitePlace.coe_apply, ← e]
      _ ≤ v.1 (∑ f, t f) + v.1 (-R) := v.1.add_le _ _
      _ = v (∑ f, t f) + v R := by rw [AbsoluteValue.map_neg]; rfl
  have w551013 : v R ≤ Real.exp c / 2 := by
    calc v R = v.1 (∑ f ∈ Finset.univ.erase f₀, t f) := rfl
      _ ≤ ∑ f ∈ Finset.univ.erase f₀, v.1 (t f) := v.1.sum_le _ _
      _ ≤ ∑ f ∈ Finset.univ.erase f₀, Real.exp c / (2 * Fintype.card φ) :=
          Finset.sum_le_sum fun f hf => h1 f (Finset.ne_of_mem_erase hf)
      _ ≤ ∑ f : φ, Real.exp c / (2 * Fintype.card φ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by positivity)
      _ = Real.exp c / 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  linarith

theorem w039206 {ζ φ : Type} [Fintype ζ] [Fintype φ] (A : ℕ) (z : φ → ζ → F)
    (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ)
    (hzb : ∀ (w : FinitePlace F) i, w (z (b w) i) ≤ 1) (hβ : ∀ f, β f ≠ 0) (Θ E : F) (hΘ : Θ ≠ 0)
    (hE : E ≠ 0) (n' : φ → 𝓞 F) (hn' : ∀ f, n' f ≠ 0) (m : φ → Option ζ → 𝓞 F)
    (hm0 : ∀ f, m f none = n' f) (hm : ∀ f i, (m f (some i) : F) = n' f * z f i)
    (L₀ : 𝓞 F) (L : φ → 𝓞 F) (hnGe : (L₀ : F) = E * Θ) (hL : ∀ f, (L f : F) = E * n' f ^ A / β f)
    (mvPEqDet : Ideal (𝓞 F))
    (hIdealGtElim : Ideal.absNorm (Ideal.span (Set.range fun o : Option φ => Option.elim o L₀ L)) *
      Ideal.absNorm mvPEqDet = Ideal.absNorm (Ideal.span {L₀})) :
    ∑ v : InfinitePlace F, v.mult * (Real.log (v Θ) + Real.log (v (β (a v)))) + w136331 β a b
      - A * ∑ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) ≤
      Real.log (Ideal.absNorm mvPEqDet) := by
  classical
  have w373132 : ∀ f, (n' f : F) ≠ 0 := fun f h => hn' f (by exact_mod_cast h)
  have w440636 : L₀ ≠ 0 := fun h => mul_ne_zero hE hΘ (by rw [← hnGe, h]; simp)
  obtain ⟨S1, hS1⟩ := w581009 β hβ
  obtain ⟨w649985, hS2⟩ := w581009 (fun f => (n' f : F)) w373132
  obtain ⟨w831177, w578794⟩ := w581009 (fun _ : Unit => Θ) (fun _ => hΘ)
  obtain ⟨w005260, w224482⟩ := w581009 (fun _ : Unit => E) (fun _ => hE)
  set S := S1 ∪ w649985 ∪ w831177 ∪ w005260 with hS
  have w101389 : ∀ w ∉ S, ∀ f, w (β f) = 1 := fun w hw => hS1 w (by simp [hS] at hw; tauto)
  have hSn : ∀ w ∉ S, ∀ f, w (n' f : F) = 1 := fun w hw => hS2 w (by simp [hS] at hw; tauto)
  have w387680 : ∀ w ∉ S, w Θ = 1 := fun w hw => w578794 w (by simp [hS] at hw; tauto) ()
  have hSE : ∀ w ∉ S, w E = 1 := fun w hw => w224482 w (by simp [hS] at hw; tauto) ()
  have w613383 : ∀ w ∉ S, w (L₀ : F) = 1 := fun w hw => by rw [hnGe, map_mul, hSE w hw, w387680 w hw, one_mul]
  have w484739 : ∀ w : FinitePlace F, 0 < w Θ := fun w => FinitePlace.pos_iff.mpr hΘ
  have pE : ∀ w : FinitePlace F, 0 < w E := fun w => FinitePlace.pos_iff.mpr hE
  have pβ : ∀ (w : FinitePlace F) f, 0 < w (β f) := fun w f => FinitePlace.pos_iff.mpr (hβ f)
  have existsIsUnitFactorial_2 : ∀ (w : FinitePlace F) f, 0 < w (n' f : F) := fun w f => FinitePlace.pos_iff.mpr (w373132 f)
  set x : Option φ → 𝓞 F := fun o => Option.elim o L₀ L with hx
  have hgg := w757398 x none w440636 S w613383
  have w723073 := w757398 (fun _ : Unit => L₀) () w440636 S w613383
  rw [Set.range_const] at w723073
  simp only [ciSup_const] at w723073
  have hmn : ∀ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f)))) =
      - ∑ w ∈ S, Real.log (⨆ j, w (m f j : F)) := fun f =>
    w757398 (m f) none (by rw [hm0]; exact hn' f) S (fun w hw => by rw [hm0]; exact hSn w hw f)
  have w998055 : Ideal.absNorm (Ideal.span (Set.range x)) ≠ 0 := by
    intro h; rw [h, zero_mul] at hIdealGtElim
    have : Ideal.span {L₀} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    exact this (Ideal.absNorm_eq_zero_iff.mp hIdealGtElim.symm)
  have w851368 : Ideal.absNorm mvPEqDet ≠ 0 := by
    intro h; rw [h, mul_zero] at hIdealGtElim
    have : Ideal.span {L₀} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
    exact this (Ideal.absNorm_eq_zero_iff.mp hIdealGtElim.symm)
  have diffExp : Real.log (Ideal.absNorm mvPEqDet) =
      Real.log (Ideal.absNorm (Ideal.span {L₀})) - Real.log (Ideal.absNorm (Ideal.span (Set.range x))) := by
    rw [← hIdealGtElim]; push_cast
    rw [Real.log_mul (by exact_mod_cast w998055) (by exact_mod_cast w851368)]; ring
  have w066048 : ∀ (w : FinitePlace F) f, 0 < w (L f : F) := fun w f => by
    rw [hL]
    exact FinitePlace.pos_iff.mpr (div_ne_zero (mul_ne_zero hE (pow_ne_zero _ (w373132 f))) (hβ f))
  have w735537 : ∀ w : FinitePlace F, w (L (b w) : F) ≤ ⨆ o, w (x o : F) := fun w =>
    le_ciSup (f := fun o => w (x o : F)) (Set.finite_range fun o => w (x o : F)).bddAbove (some (b w))
  have hstepA : ∀ w : FinitePlace F, Real.log (w (L (b w) : F)) - Real.log (w (L₀ : F)) =
      A * Real.log (w (n' (b w) : F)) - Real.log (w (β (b w))) - Real.log (w Θ) := fun w => by
    rw [hL, hnGe, map_div₀, map_mul, map_mul, map_pow,
      Real.log_div (mul_pos (pE w) (pow_pos (existsIsUnitFactorial_2 w _) _)).ne' (pβ w _).ne',
      Real.log_mul (pE w).ne' (pow_pos (existsIsUnitFactorial_2 w _) _).ne', Real.log_mul (pE w).ne' (w484739 w).ne', Real.log_pow]
    ring
  have w309742 : ∀ w : FinitePlace F, (⨆ j, w (m (b w) j : F)) = w (n' (b w) : F) := fun w => by
    apply le_antisymm
    · apply ciSup_le
      intro j
      cases j with
      | none => rw [hm0]
      | some i => rw [hm, map_mul]; exact mul_le_of_le_one_right (existsIsUnitFactorial_2 w _).le (hzb w i)
    · have h := le_ciSup (f := fun j => w (m (b w) j : F))
        (Set.finite_range fun j => w (m (b w) j : F)).bddAbove none
      simpa [hm0] using h
  have w855649 : ∀ (w : FinitePlace F) f, Real.log (⨆ j, w (m f j : F)) ≤ 0 := fun w f =>
    Real.log_nonpos ((apply_nonneg w _).trans (le_ciSup (f := fun j => w (m f j : F))
        (Set.finite_range fun j => w (m f j : F)).bddAbove none))
      (ciSup_le fun j => w038942 w (m f j))
  have hn_ge : ∀ w : FinitePlace F, ∑ f, Real.log (⨆ j, w (m f j : F)) ≤ Real.log (w (n' (b w) : F)) :=
    fun w => by
      rw [← w309742 w]
      have h := Finset.single_le_sum (f := fun f => -Real.log (⨆ j, w (m f j : F)))
        (fun f _ => neg_nonneg.mpr (w855649 w f)) (Finset.mem_univ (b w))
      simp only [Finset.sum_neg_distrib] at h
      linarith
  have w536155 := w641599 hΘ S w387680
  have horder : w136331 β a b =
      -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ w ∈ S, Real.log (w (β (b w)))) := by
    unfold w136331
    congr 2
    apply finsum_eq_sum_of_support_subset
    intro w hw
    rw [Finset.mem_coe]
    by_contra h
    exact (Function.mem_support.mp hw) (by rw [w101389 w h (b w), Real.log_one])
  have hmainA : ∑ w ∈ S, (A * Real.log (w (n' (b w) : F)) - Real.log (w (β (b w))) - Real.log (w Θ)) ≤
      Real.log (Ideal.absNorm mvPEqDet) := by
    rw [diffExp, hgg, w723073]
    have h1 : ∀ w ∈ S, A * Real.log (w (n' (b w) : F)) - Real.log (w (β (b w))) - Real.log (w Θ) ≤
        Real.log (⨆ o, w (x o : F)) - Real.log (w (L₀ : F)) := fun w _ => by
      rw [← hstepA w]
      have h := Real.log_le_log (w066048 w (b w)) (w735537 w)
      linarith
    calc _ ≤ ∑ w ∈ S, (Real.log (⨆ o, w (x o : F)) - Real.log (w (L₀ : F))) := Finset.sum_le_sum h1
      _ = _ := by rw [Finset.sum_sub_distrib]; ring
  have hnS : -(∑ f, Real.log (Ideal.absNorm (Ideal.span (Set.range (m f))))) ≤
      ∑ w ∈ S, Real.log (w (n' (b w) : F)) := by
    simp only [hmn]
    rw [Finset.sum_neg_distrib, neg_neg, Finset.sum_comm]
    exact Finset.sum_le_sum fun w _ => hn_ge w
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have e1 : ∑ v : InfinitePlace F, v.mult * (Real.log (v Θ) + Real.log (v (β (a v)))) =
      ∑ v : InfinitePlace F, v.mult * Real.log (v Θ) + ∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) := by
    rw [← Finset.sum_add_distrib]; congr 1; ext v; ring
  have e2 : ∑ w ∈ S, (A * Real.log (w (n' (b w) : F)) - Real.log (w (β (b w))) - Real.log (w Θ)) =
      A * ∑ w ∈ S, Real.log (w (n' (b w) : F)) - ∑ w ∈ S, Real.log (w (β (b w))) -
        ∑ w ∈ S, Real.log (w Θ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [horder]
  nlinarith [hmainA, e1, e2, w536155, mul_le_mul_of_nonneg_left hnS hA]

end Arithmetic.V.v801307.w162509
end
end

/- P.M44687 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.w930355
open Arithmetic.submoduleMatrix.Core MvPolynomial IntermediateField

structure w647568 (X b s d : ℕ) (t : Fin s → ℚ) (c : Fin d → ℂ) where
  Θ : w658516 s
  hΘ : v489348 X b Θ ∧ (minpoly (w222586 s) Θ).natDegree ≤ b
  χ : w658516 s →+* ℂ
  hχ : ∀ i, χ (v671116 (MvPolynomial.X i)) = t i
  g₀ : ℤ
  hg : g₀ ≠ 0 ∧ g₀.natAbs ≤ X ^ b
  y : Fin d → w658516 s
  hy : ∀ i, (y i : w384117 s) ∈ (w932981 s)⟮(Θ : w384117 s)⟯ ∧ v489348 X b (y i) ∧ χ (y i) = g₀ * c i
  ζ : w658516 s
  hζ : (ζ : w384117 s) ∈ (w932981 s)⟮(Θ : w384117 s)⟯ ∧ ζ ^ d.factorial = 1 ∧ IsPrimitiveRoot (χ ζ) d.factorial
  coords : ∀ j, ∃ P : MvPolynomial (Fin d) ℤ,
    aeval (fun i => (y i : w384117 s) / g₀) P = ((v671116 (MvPolynomial.X j) : w658516 s) : w384117 s)

def v182658 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s n : ℕ) (g : Fin n → w658516 s), 2 ≤ X → n ≤ b → (∀ k, v489348 X b (g k)) →
    Module.finrank (w932981 s) (adjoin (w932981 s) (Set.range fun k => (g k : w384117 s))) ≤ b →
    ∃ Θ : w658516 s, v489348 X (G b) Θ ∧ (minpoly (w222586 s) Θ).natDegree ≤ b ∧
      ∀ k, (g k : w384117 s) ∈ (w932981 s)⟮(Θ : w384117 s)⟯

def NumFieldLmulCharpolyCond (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (S : MvPIsLeft X b s r (w913974 d x₀))
    (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)), Module.finrank ℚ F = d → s + r = d → 0 < d → 2 ≤ X → d ≤ b →
    Nonempty (w647568 X (G b) s d S.v812463 fun i => σ i x₀)

structure v540362 (X b : ℕ) {s : ℕ} {Φ : Type} (Θ : w658516 s) (f : Φ → (w932981 s)⟮(Θ : w384117 s)⟯) where
  dl : w222586 s
  δ : w222586 s
  el : Φ → Polynomial (w222586 s)
  small : MatDer X b dl ∧ MatDer X b δ ∧ w901085 X b (minpoly (w222586 s) Θ) ∧
    ∀ φ, w901085 X b (el φ) ∧ w901085 X b (minpoly (w222586 s) (Polynomial.aeval Θ (el φ)))
  ne : δ ≠ 0 ∧ dl ∣ δ
  rel : ∀ φ, ((v671116 dl : w658516 s) : w384117 s) * (f φ : w384117 s) = (Polynomial.aeval Θ (el φ) : w658516 s)
  A : Type
  [ring : CommRing A]
  ι : A →+* (w932981 s)⟮(Θ : w384117 s)⟯
  inj : Function.Injective ι
  T : Fin s → A
  x : Φ → A
  lift : (∀ i, ι (T i) = w577011 _ i) ∧ ∀ φ, ι (x φ) = f φ
  spec : ∀ (S : Type) [CommRing S] (T' : Fin s → S) (carrierA : S) (v : Φ → S), IsUnit (aeval T' dl) →
    (minpoly (w222586 s) Θ).eval₂ (aeval T').toRingHom carrierA = 0 →
    (∀ φ, aeval T' dl * v φ = (el φ).eval₂ (aeval T').toRingHom carrierA) →
    IsUnit ((minpoly (w222586 s) Θ).derivative.eval₂ (aeval T').toRingHom carrierA) ∧
    (∀ φ, (minpoly (w222586 s) (Polynomial.aeval Θ (el φ))).eval₂ (aeval T').toRingHom
      ((el φ).eval₂ (aeval T').toRingHom carrierA) = 0) ∧
    ∃ ρ : A →+* S, (∀ i, ρ (T i) = T' i) ∧ ∀ φ, ρ (x φ) = v φ
  sep : ∀ χ : w658516 s →+* ℂ, χ (v671116 δ) ≠ 0 → ∀ φ,
    ((minpoly (w222586 s) (Polynomial.aeval Θ (el φ))).map (χ.comp v671116)).Separable ∧
    ∀ c, ((minpoly (w222586 s) (Polynomial.aeval Θ (el φ))).map (χ.comp v671116)).IsRoot c →
      ∃ ϑ, ((minpoly (w222586 s) Θ).map (χ.comp v671116)).IsRoot ϑ ∧ c = (el φ).eval₂ (χ.comp v671116) ϑ

def w971394 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (Φ : Type) [Fintype Φ] (Θ : w658516 s) (f : Φ → (w932981 s)⟮(Θ : w384117 s)⟯), 2 ≤ X → s ≤ b →
    Fintype.card Φ ≤ b → v489348 X b Θ → (minpoly (w222586 s) Θ).natDegree ≤ b → (∀ φ, w046834 X b (f φ)) →
    Nonempty (v540362 X (G b) Θ f)

def w109198 {s : ℕ} {K : w246491 s} {srMvP : Type} (v : srMvP → K) (β : Fin s → Option srMvP) (i : Fin s) : K :=
  (β i).elim (w577011 K i) v

def w591980 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s : ℕ) (srMvP : Type) [Fintype srMvP] [DecidableEq srMvP] (Θ : w658516 s) (𝒟 : w297992 (w932981 s)⟮(Θ : w384117 s)⟯)
    (v : srMvP → (w932981 s)⟮(Θ : w384117 s)⟯), 2 ≤ X → 0 < s → s ≤ b → v489348 X b Θ →
    (minpoly (w222586 s) Θ).natDegree ≤ b → (∀ a, w046834 X b (v a)) →
    ∃ (S : Finset (Fin s → Option srMvP)) (root : S) (par : S → S) (pos : S → Fin s)
      (P : S → MvPolynomial (Option (Fin s)) ℤ),
      root.1 = (fun _ => none) ∧ (∀ β : S, 𝒟.det (w109198 v β) ≠ 0 ∧ MatDer X (G b) (P β)) ∧
      (∀ β ≠ root, β.1 (pos β) ≠ none ∧ (par β).1 = Function.update β.1 (pos β) none ∧
        aeval (fun o => o.elim (w577011 _ (pos β)) (w109198 v β)) (P β) = 0 ∧
        aeval (fun o => o.elim (w577011 _ (pos β)) (w109198 v β)) (pderiv none (P β)) ≠ 0 ∧
        aeval (fun o => o.elim (w577011 _ (pos β)) (w109198 v β)) (pderiv (some (pos β)) (P β)) ≠ 0 ∧
        𝒟.det (w109198 v (par β)) * aeval (fun o => o.elim (w577011 _ (pos β)) (w109198 v β)) (pderiv none (P β)) =
          -(aeval (fun o => o.elim (w577011 _ (pos β)) (w109198 v β)) (pderiv (some (pos β)) (P β)) *
            𝒟.det (w109198 v β))) ∧
      ∀ H : Fin s → srMvP, 𝒟.det (fun a => v (H a)) ≠ 0 → ∃ π : Equiv.Perm (Fin s), (fun a => some (H (π a))) ∈ S

def w485880 : Prop :=
  ∀ (K L : Type) [Field K] [Field L] (Γ : Subring (K × L)) {d s : ℕ} (ζ : K) (ζ' : L) (x : Fin d → K) (x' : Fin d → L)
    (g : Fin d → Fin s → K) (g' : Fin d → Fin s → L), (ζ, ζ') ∈ Γ →
    (∀ i, (x i, x' i) ∈ Γ ∧ ((x i)⁻¹, (x' i)⁻¹) ∈ Γ ∧ ∀ j, (g i j, g' i j) ∈ Γ) →
    (∀ b : v719381 d, (b.algMap ζ x, b.algMap ζ' x') ∈ Γ ∧ (b.val ζ x, b.val ζ' x') ∈ Γ ∧
      ∀ j, (b.w466165 ζ x g j, b.w466165 ζ' x' g' j) ∈ Γ) ∧
    ∀ H : Fin s → v719381 d, (∀ a, (((H a).algMap ζ x)⁻¹, ((H a).algMap ζ' x')⁻¹) ∈ Γ) →
      (v882934 ζ x g H, v882934 ζ' x' g' H) ∈ Γ

def w281935 : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] {d s : ℕ} (D : Fin s → Derivation ℤ K K) (ζ : K) (x : Fin d → K),
    ζ ^ d.factorial = 1 →
    (∀ (b : v719381 d) j, D j (b.algMap ζ x) = b.w466165 ζ x (fun i j => D j (x i)) j) ∧
    ∀ H : Fin s → v719381 d, (∀ a, (H a).algMap ζ x ≠ 0) →
      (Matrix.of fun a j => D j ((H a).val ζ x)).det = (∏ a, (H a).val ζ x) * v882934 ζ x (fun i j => D j (x i)) H

def w017585 (G : ℕ → ℕ) : Prop :=
  ∀ (d : ℕ) (b : v719381 d), ∃ P P' : MvPolynomial (Option (Fin d × Bool)) ℤ, MatDer 2 (G d) P ∧ MatDer 2 (G d) P' ∧
    ∀ (K : Type) [Field K] (ζ : K) (x : Fin d → K),
      aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) P = b.algMap ζ x ∧
      aeval (fun o : Option (Fin d × Bool) => o.elim ζ fun p => if p.2 then (x p.1)⁻¹ else x p.1) P' = b.val ζ x

def w083998 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : Polynomial ℚ), q ≠ 0 → ∃ L : IntermediateField ℚ ℂ,
    FiniteDimensional ℚ L ∧ IsGalois ℚ L ∧ Nat.card (L ≃ₐ[ℚ] L) ≤ (q.natDegree + Module.finrank ℚ F).factorial ∧
    (∀ z : ℂ, Polynomial.aeval z q = 0 → z ∈ L) ∧ ∀ (σ : F →ₐ[ℚ] ℂ) y, σ y ∈ L

def w496856 : Prop :=
  ∀ (L : Type) [Field L] {d s : ℕ} (g : Fin d → Fin s → L), (∀ j, ∃ c : Fin d → L, ∑ i, c i • g i = Pi.single j 1) →
    ∃ A : Fin s → Fin d, (Matrix.of fun a => g (A a)).det ≠ 0

def w896750 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] {d : ℕ} (σ : Fin d ≃ (F →ₐ[ℚ] ℂ)) (x : F), Module.finrank ℚ F = d →
    ((Algebra.lmul ℚ F x).charpoly).map (algebraMap ℚ ℂ) = ∏ i, (Polynomial.X - Polynomial.C (σ i x))

def w259408 : Prop := w896750 → w949550 w757616

def w202075 : Prop :=
  w896750 → w997316 → MaxDerivationCond → w075802 → w482196 → w949550 v182658 →
    w949550 NumFieldLmulCharpolyCond

def w523887 : Prop :=
  MaxDerivationCond → w997316 → w740872 → w999631 → w949550 w009733

def w792302 : Prop :=
  w689631 → MaxDerivationCond → w999631 → v389074 → w949550 w945755

def w660794 : Prop :=
  MaxDerivationCond → w997316 → w740872 → w999631 → v389074 → w949550 w742051

def w027675 : Prop := v389074 → w949550 w742051 → w949550 w591980

def w528922 : Prop :=
  w689631 → MaxDerivationCond → w997316 → w075802 → w482196 → w567295 → w740872 → w999631 →
    w949550 w009733 → w949550 w971394

def w596990 : Prop :=
  w689631 → MaxDerivationCond → w997316 → w075802 → w482196 → w567295 → w740872 → w999631 →
    w949550 w393822

end Arithmetic.submoduleMatrix.w930355
end
end

/- P.M29971 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.w249689
open APF APF.PPM.WCP MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem w896042 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : smDep p dep K ω γ ≤ smDep p dep K ω γ' :=
  fun _ hQ => depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h

theorem depMembership_2 {ω : ι → ℝ} {γ : ℝ} (h : 0 ≤ γ) : (1 : psIdl K dep) ∈ smDep p dep K ω γ := by
  have h0 : (1 : psIdl K dep) ∈ smDep p dep K ω 0 := by
    simpa using powDep (p := p) (ω := ω) (γ := 0) (Q := (0 : psIdl K dep)) (zero_mem _) 0
  exact w896042 h h0

theorem xMemMul {M M' N N' : Submodule K (psIdl K dep)} (hM : M ≤ M') (hN : N ≤ N') {x : psIdl K dep}
    (hx : x ∈ M * N) : x ∈ M' * N' :=
  (mul_le_mul' hM hN : M * N ≤ M' * N') hx

theorem depBound_8 {ω : ι → ℝ} (γ γ' : ℝ) :
    smDep p dep K ω γ * smDep p dep K ω γ' ≤ smDep p dep K ω (γ + γ') :=
  Submodule.mul_le.2 fun _ hQ _ hR => mulDep hQ hR

theorem w413573 {ω : ι → ℝ} {M : Submodule K (psIdl K dep)} {s t : ℝ} {x y : psIdl K dep}
    (hx : x ∈ M * smDep p dep K ω s) (hy : y ∈ smDep p dep K ω t) : x * y ∈ M * smDep p dep K ω (s + t) := by
  have := Submodule.mul_mem_mul hx hy
  rw [mul_assoc M] at this
  exact xMemMul le_rfl (depBound_8 s t) this

theorem w500730 {ω : ι → ℝ} {M M' : Submodule K (psIdl K dep)} {s s' : ℝ} {x : psIdl K dep}
    (hM : M ≤ M') (hs : s ≤ s') (hx : x ∈ M * smDep p dep K ω s) : x ∈ M' * smDep p dep K ω s' :=
  xMemMul hM (w896042 hs) hx

theorem w375598 {ω : ι → ℝ} {M : Submodule K (psIdl K dep)} {s : ℝ} (hs : 0 ≤ s) {x : psIdl K dep}
    (hx : x ∈ M) : x ∈ M * smDep p dep K ω s := by
  have h := Submodule.mul_mem_mul hx (depMembership_2 (p := p) (dep := dep) (K := K) (ω := ω) hs)
  rwa [mul_one] at h

omit [Fact p.Prime] in
theorem w467095 {ω : ι → ℝ} (S S' : Submodule K (psIdl K dep)) {s : ℝ} {x : psIdl K dep}
    (hx : x ∈ smDep p dep K ω s) : x ∈ (Submodule.span K {(1 : psIdl K dep)} ⊔ S ⊔ S') * smDep p dep K ω s := by
  have h := Submodule.mul_mem_mul (Submodule.mem_sup_left (T := S') (Submodule.mem_sup_left (T := S)
    (Submodule.mem_span_singleton_self (R := K) (1 : psIdl K dep)))) hx
  rwa [one_mul] at h

theorem w256114 {N M : Submodule K (psIdl K dep)} (hNM : N ≤ M) {v a g Y : psIdl K dep}
    {k q s b : ℝ} (hvAux : v - (1 + a * g) ∈ N * smDep p dep K 1 k) (ha : a ∈ smDep p dep K 1 1)
    (hY : Y ∈ smDep p dep K 1 q) (hMulMemDep : g * Y ∈ M * smDep p dep K 1 s) (hq : q ≤ b) (hs : s + 1 ≤ b)
    (hAddLeB : k + q ≤ b) : Y ∈ (Submodule.span K {v} ⊔ M) * smDep p dep K 1 b := by
  have e : Y = v * Y - (g * Y) * a - (v - (1 + a * g)) * Y := by ring
  rw [e]
  refine sub_mem (sub_mem ?_ ?_) ?_
  · exact xMemMul le_sup_left (w896042 hq)
      (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) hY)
  · exact w500730 le_sup_right hs (w413573 hMulMemDep ha)
  · exact w500730 (hNM.trans le_sup_right) hAddLeB (w413573 hvAux hY)
end

section maximalEqLog
variable {φ R : Type} [One R] (v : R) (u : φ → R) (f : φ)
theorem w447310 : maximalEqLog v u 0 none = v := rfl
theorem w736707 : maximalEqLog v u 0 (some f) = 1 := rfl
theorem w952043 : maximalEqLog v u 1 none = 1 := rfl
theorem w138234 : maximalEqLog v u 1 (some f) = u f := rfl
theorem w695160 : maximalEqLog v u 2 none = v := rfl
theorem w856224 : maximalEqLog v u 2 (some f) = 1 := rfl
end maximalEqLog

theorem xMemArith {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
    {r : Pt p κ (psIdl K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → psIdl K fun _ : ι => n} {j : ℕ}
    {x : psIdl K fun _ : ι => n} (h1 : x ∈ smDep p _ K 1 k) (h2 : x ∈ smDep p _ K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ sm15 p K n k r ⊔ null p K n k r τ γ U j) * smDep p _ K 1 k) :
    x ∈ null p K n k r τ γ U (j + 1) := by
  rw [null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem unfoldSubmodLe {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ : Type} {n k k' : ℕ} (hk : k ≤ k')
    (r : Pt p κ (psIdl K fun _ : ι => n)) : sm15 p K n k r ≤ sm15 p K n k' r :=
  Submodule.map_mono (inf_le_inf_left _ (w896042 (Nat.cast_le.2 hk)))

theorem w488786 : w737394 := by
  intro p _ K _ ι κ φ n k k' r τ γ v a g h t w ℓ u 𝒳 hk _ hvAux ha hg ht hw _ hℓ w133444 w283097 w048716 hX hgh w788156
  have hk' : (2 * k + 2 : ℝ) ≤ k' := by exact_mod_cast hk
  have hk0Aux : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hN := unfoldSubmodLe (K := K) (ι := ι) (n := n) (show k ≤ k' by omega) r
  have w150152 : ∀ f, ∀ X ∈ 𝒳, ∀ B ∈ smDep p _ K 1 k, X - u f * B ∈ smDep p _ K 1 k →
      X - u f * B ∈ smDep p _ K τ (γ 0) → g * (X - u f * B) ∈ sm15 p K n k r * smDep p _ K 1 k →
      X - u f * B ∈ null p K n k' r τ γ (maximalEqLog v u) 1 := by
    intro f X _ B _ hY w615822 hMulMemDep
    refine xMemArith (j := 0) (w896042 (by linarith) hY) w615822 ?_
    rintro (_ | f')
    · rw [w447310]
      have := w256114 (b := k') le_rfl hvAux ha hY hMulMemDep (by linarith) (by linarith) (by linarith)
      exact w500730 (sup_le (le_sup_left.trans le_sup_left) (hN.trans (le_sup_right.trans le_sup_left)))
        le_rfl this
    · rw [w736707]
      exact w467095 _ _ (w896042 (by linarith) hY)
  have w536460 : 𝒳 ≤ null p K n k' r τ γ (maximalEqLog v u) 2 := by
    intro X w438400
    refine xMemArith (j := 1) (w896042 (by linarith) (w283097 w438400)) (w048716 w438400) ?_
    rintro (_ | f)
    · rw [w952043]
      exact w467095 _ _ (w896042 (by linarith) (w283097 w438400))
    · obtain ⟨B, hB, hY, w615822, hMulMemDep⟩ := hX f X w438400
      rw [w138234]
      have e : X = u f * B + (X - u f * B) := by ring
      rw [e]
      refine add_mem ?_ ?_
      · exact xMemMul (le_sup_left.trans le_sup_left) (w896042 (by linarith))
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (u f)) hB)
      · exact w500730 le_sup_right le_rfl
          (w375598 (by linarith) (w150152 f X w438400 B hB hY w615822 hMulMemDep))
  refine xMemArith (j := 2) (w896042 (by linarith) hℓ) w133444 ?_
  rintro (_ | f)
  · rw [w695160]
    have w995718 : g * ℓ ∈ (𝒳 ⊔ sm15 p K n k r ⊔ Submodule.span K {v}) * smDep p _ K 1 (k + 1) := by
      have e : g * ℓ = (g * h) * t + v * (g * w) + (ℓ - (t * h + v * w)) * g := by ring
      rw [e]
      refine add_mem (add_mem ?_ ?_) ?_
      · exact w500730 le_sup_left le_rfl (w413573 hgh ht)
      · exact xMemMul le_sup_right le_rfl
          (Submodule.mul_mem_mul (Submodule.mem_span_singleton_self v) (mulDep hg hw))
      · exact w500730 ((le_sup_right).trans le_sup_left) (by linarith)
          (Submodule.mul_mem_mul w788156 hg)
    have := w256114 (b := k') (le_sup_right.trans le_sup_left) hvAux ha hℓ w995718
      (by linarith) (by linarith) (by linarith)
    refine w500730 ?_ le_rfl this
    refine sup_le (le_sup_left.trans le_sup_left) (sup_le (sup_le ?_ ?_) (le_sup_left.trans le_sup_left))
    · exact w536460.trans le_sup_right
    · exact hN.trans (le_sup_right.trans le_sup_left)
  · rw [w856224]
    exact w467095 _ _ (w896042 (by linarith) hℓ)

end Arithmetic.submoduleMatrix.w249689
end
end

/- P.M81379 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.w930355
open MvPolynomial

variable {σ : Type}

theorem w536653 {f g : σ →₀ ℕ} (h : f ≤ g) : (f.sum fun _ e => e) ≤ g.sum fun _ e => e := by
  have hg : g = f + (g - f) := (add_tsub_cancel_of_le h).symm
  conv_rhs => rw [hg]
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  exact Nat.le_add_right _ _

theorem w673611 (m : σ →₀ ℕ) (i : σ) : m i ≤ m.sum fun _ e => e := by
  have h := w536653 (Finsupp.single_le_iff.mpr (le_refl (m i)))
  rwa [Finsupp.sum_single_index rfl] at h

theorem w652168 (m : σ →₀ ℕ) (c : ℤ) :
    (monomial m c).totalDegree ≤ m.sum fun _ e => e := by
  by_cases hc : c = 0
  · simp [hc]
  · rw [totalDegree_monomial _ hc]

theorem w567830 {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)} (h : P.support ⊆ S) :
    w526300 P = ∑ m ∈ S, (P.coeff m).natAbs := by
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [mem_support_iff, not_not] at hm
  rw [hm, Int.natAbs_zero]

theorem w187810 (P Q : MvPolynomial σ ℤ) : w526300 (P + Q) ≤ w526300 P + w526300 Q := by
  classical
  rw [w567830 (support_add (p := P) (q := Q)),
    w567830 (Finset.subset_union_left (s₂ := Q.support)),
    w567830 (Finset.subset_union_right (s₁ := P.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun m _ => by rw [MvPolynomial.coeff_add]; exact Int.natAbs_add_le _ _

theorem w423254 (P : MvPolynomial σ ℤ) : w526300 (-P) = w526300 P := by
  simp [w526300, support_neg, MvPolynomial.coeff_neg, Int.natAbs_neg]

theorem w289370 (m : σ →₀ ℕ) (c : ℤ) : w526300 (monomial m c) = c.natAbs := by
  classical
  unfold w526300
  rw [support_monomial]
  split_ifs with h
  · simp [h]
  · simp [MvPolynomial.coeff_monomial]

theorem w802252 : w526300 (0 : MvPolynomial σ ℤ) = 0 := by simp [w526300]

theorem w775602 : w526300 (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, C_apply, w289370]; rfl

theorem w856059 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w526300 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, w526300 (f j) := by
  classical
  refine Finset.induction_on s (by simp [w802252]) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (w187810 _ _).trans (Nat.add_le_add_left ih _)

theorem w748342 (P Q : MvPolynomial σ ℤ) : w526300 (P * Q) ≤ w526300 P * w526300 Q := by
  calc w526300 (P * Q)
      = w526300 (∑ a ∈ P.support, ∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) := by
        rfl
    _ ≤ ∑ a ∈ P.support, w526300 (∑ b ∈ Q.support, monomial (a + b) (P.coeff a * Q.coeff b)) :=
        w856059 _ _
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a * Q.coeff b).natAbs :=
        Finset.sum_le_sum fun a _ => (w856059 _ _).trans
          (le_of_eq (Finset.sum_congr rfl fun b _ => w289370 _ _))
    _ = w526300 P * w526300 Q := by
        unfold w526300
        rw [Finset.sum_mul]
        simp only [Int.natAbs_mul, Finset.mul_sum]

theorem w473754 (P : MvPolynomial σ ℤ) (k : ℕ) : w526300 (P ^ k) ≤ w526300 P ^ k := by
  induction k with
  | zero => simp [w775602]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (w748342 _ _).trans (Nat.mul_le_mul_right _ ih)

theorem w192587 {ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w526300 (∏ j ∈ s, f j) ≤ ∏ j ∈ s, w526300 (f j) := by
  classical
  refine Finset.induction_on s (by simp [w775602]) ?_
  intro a s ha ih
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (w748342 _ _).trans (Nat.mul_le_mul_left _ ih)

theorem w526343 {X : ℕ} (hX : 2 ≤ X) (b : ℕ) : b ≤ X ^ b := by
  induction b with
  | zero => exact Nat.zero_le _
  | succ b ih =>
    rw [pow_succ]
    have h1 : 1 ≤ X ^ b := Nat.one_le_pow _ _ (by omega)
    nlinarith

theorem w336911 {τ : Type} {X b : ℕ} (Q : σ → MvPolynomial τ ℤ) (hQ : ∀ i, MatDer X b (Q i))
    (m : σ →₀ ℕ) (c : ℤ) :
    (aeval Q (monomial m c)).totalDegree ≤ b * m.sum (fun _ e => e) ∧
      w526300 (aeval Q (monomial m c)) ≤ c.natAbs * X ^ (b * m.sum fun _ e => e) := by
  rw [aeval_monomial, algebraMap_eq]
  have hprodA : m.prod (fun i k => Q i ^ k) = ∏ i ∈ m.support, Q i ^ m i := rfl
  have hdegAux : (m.sum fun _ e => e) = ∑ i ∈ m.support, m i := rfl
  rw [hprodA, hdegAux]
  constructor
  · refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add, Finset.mul_sum]
    refine (totalDegree_finsetProd _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (totalDegree_pow _ _).trans ?_
    rw [mul_comm b]
    exact Nat.mul_le_mul_left _ (hQ i).1
  · refine (w748342 _ _).trans ?_
    rw [C_apply, w289370]
    refine Nat.mul_le_mul_left _ ((w192587 _ _).trans ?_)
    calc ∏ i ∈ m.support, w526300 (Q i ^ m i) ≤ ∏ i ∈ m.support, (X ^ b) ^ m i :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _)
            (fun i _ => (w473754 _ _).trans (Nat.pow_le_pow_left (hQ i).2 _))
      _ = X ^ (b * ∑ i ∈ m.support, m i) := by
          simp_rw [← pow_mul]
          rw [Finset.prod_pow_eq_pow_sum, Finset.mul_sum]

theorem w848758 : w689631 := by
  intro σ X a b P P' hX
  have hX1 : 0 < X := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨hd, hn⟩ hab
    exact ⟨hd.trans hab, hn.trans (Nat.pow_le_pow_right hX1 hab)⟩
  · rintro ⟨hd, hn⟩
    exact ⟨by rw [totalDegree_neg]; exact hd, by rw [w423254]; exact hn⟩
  · rintro ⟨hd, hn⟩ ⟨hd', hn'⟩
    refine ⟨(totalDegree_add _ _).trans ((max_le_max hd hd').trans (Nat.le_succ _)), ?_⟩
    refine (w187810 _ _).trans ?_
    have h1 : X ^ a ≤ X ^ max a b := Nat.pow_le_pow_right hX1 (le_max_left _ _)
    have h2 : X ^ b ≤ X ^ max a b := Nat.pow_le_pow_right hX1 (le_max_right _ _)
    rw [pow_succ]
    nlinarith
  · rintro ⟨hd, hn⟩ ⟨hd', hn'⟩
    refine ⟨(totalDegree_mul _ _).trans (Nat.add_le_add hd hd'), ?_⟩
    rw [pow_add]
    exact (w748342 _ _).trans (Nat.mul_le_mul hn hn')
  · rintro i ⟨hd, hn⟩
    have hsum : pderiv i P = ∑ m ∈ P.support, monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)) := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum]
      exact Finset.sum_congr rfl fun m _ => pderiv_monomial
    rw [hsum]
    constructor
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
      refine (w652168 _ _).trans ((w536653 tsub_le_self).trans ?_)
      exact (le_totalDegree hm).trans (hd.trans (by omega))
    · refine (w856059 _ _).trans ?_
      calc ∑ m ∈ P.support, w526300 (monomial (m - Finsupp.single i 1) (P.coeff m * (m i : ℤ)))
          ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * b := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [w289370, Int.natAbs_mul, Int.natAbs_natCast]
            exact Nat.mul_le_mul_left _ ((w673611 m i).trans ((le_totalDegree hm).trans hd))
        _ = w526300 P * b := by rw [w526300, Finset.sum_mul]
        _ ≤ X ^ b * X ^ b := Nat.mul_le_mul hn (w526343 hX b)
        _ = X ^ (2 * b) := by rw [two_mul, pow_add]
  · intro τ Q ⟨hd, hn⟩ hQ
    have hsum : aeval Q P = ∑ m ∈ P.support, aeval Q (monomial m (P.coeff m)) := by
      conv_lhs => rw [P.as_sum]
      rw [map_sum]
    have hm : ∀ m ∈ P.support, b * (m.sum fun _ e => e) ≤ a * b := fun m hm => by
      rw [mul_comm a]; exact Nat.mul_le_mul_left _ ((le_totalDegree hm).trans hd)
    rw [hsum]
    constructor
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hmem => ?_)
      exact ((w336911 Q hQ m _).1.trans (hm m hmem)).trans (Nat.le_add_left _ _)
    · refine (w856059 _ _).trans ?_
      calc ∑ m ∈ P.support, w526300 (aeval Q (monomial m (P.coeff m)))
          ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * X ^ (a * b) :=
            Finset.sum_le_sum fun m hmem => (w336911 Q hQ m _).2.trans
              (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX1 (hm m hmem)))
        _ = w526300 P * X ^ (a * b) := by rw [w526300, Finset.sum_mul]
        _ ≤ X ^ a * X ^ (a * b) := Nat.mul_le_mul_right _ hn
        _ = X ^ (a + a * b) := by rw [pow_add]

end Arithmetic.submoduleMatrix.w930355
end
end

/- P.M04836 -/
section
noncomputable section
namespace Arithmetic.v262029.w374723.Field.MatIsSymmCases
open AbcStatement NumberField Height MvPolynomial Module
open Arithmetic.V Arithmetic.V.w618655 Arithmetic.V.w618655.Field
open Fintype (card)

def w475467 : Prop := ∀ (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v v' : σ → σ ⊕ ν → F), v732650 ρ x v → v732650 ρ x v' → v = v'

def w755619 : Prop := ∀ (σ ν K F : Type) [Fintype σ] [Fintype ν] [DecidableEq ν] [Field K] [Field F]
  (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → K) (x : σ ⊕ ν → F), w440010 x' x →
  (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
    (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ i))).det ≠ 0

def w001057 : Prop := ∀ G : ℕ → ℕ, ValH G → CardAbs.ColumnAxioms G → ∀ (g : ℕ) (σ ν F : Type) [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F] (S : MvPIsLeft σ) (X : v386368) (c' : S.γ → X.K)
  (x' : σ ⊕ ν → X.K) (c : S.γ → F) (x : σ ⊕ ν → F), Sized (G g) X (S.v456095 c' (x' ∘ .inl)) c' x' →
  w440010 (Sum.elim c' x') (Sum.elim c x) → ¬ AlgebraicIndependent ℚ (x' ∘ .inl) → w536890 (G^[10] g) (x ∘ .inl)

def w249744 : Prop := ∀ G : ℕ → ℕ, ValH G → CardAbs.ColumnAxioms G → w659887 G → ∀ (g : ℕ) (σ ν : Type) [Fintype σ]
  [DecidableEq σ] [Fintype ν] [DecidableEq ν] (S : MvPIsLeft σ) (X : v386368) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K)
  (𝒢 : Finset X.K), Sized (G g) X (S.v456095 c' (x' ∘ .inl)) c' x' → w133511 (G^[30] g) (S.v456095 c' (x' ∘ .inl)) 𝒢 →
  ∀ (F : Type) [Field F] (c : S.γ → F) (x : σ ⊕ ν → F), w440010 (Sum.elim c' x') (Sum.elim c x) →
    w536890 (G^[60] g) (S.v456095 c (x ∘ .inl)) ∨ ∃ z : PtA X.K F, (∀ f ∈ 𝒢, f ∈ z.A) ∧
      (∀ j, c' j ∈ z.A ∧ z.val (c' j) = c j) ∧ ∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l

def w903927 : Prop := ∀ G : ℕ → ℕ, ValH G → CardAbs.ColumnAxioms G → w747220 G → ∀ (g : ℕ) (σ ν : Type)
  [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : MvPIsLeft σ)
  (X : v386368) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K), card (σ ⊕ ν) ≤ g → (∀ i, BddDegA g (ρ i)) →
  Sized (G g) X (S.v456095 c' (x' ∘ .inl)) c' x' → (∀ i, aeval x' (ρ i) = 0) →
  (Matrix.of fun i j => aeval x' (pderiv (.inr j) (ρ i))).det ≠ 0 →
    ∃ v' : σ → σ ⊕ ν → X.K, v732650 ρ x' v' ∧ (∀ s l, w854558 (G^[5] g) (S.v456095 c' (x' ∘ .inl)) (v' s l)) ∧
      ∀ I, w854558 (G^[5] g) (S.v456095 c' (x' ∘ .inl)) (w015344 x' v' I)

def w566937 : Prop := w475467 → ∀ (σ ν K F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Field K] [Field F] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (z : PtA K F) (x' : σ ⊕ ν → K)
  (v' : σ → σ ⊕ ν → K) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), v732650 ρ x' v' → v732650 ρ x v →
  (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) → (∀ s l, v' s l ∈ z.A) → ∀ s l, z.val (v' s l) = v s l

def w129259 : Prop := w475467 → w116457 → ∀ (σ ν K : Type) [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] [Field K] [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x' : σ ⊕ ν → K) (v' : σ → σ ⊕ ν → K),
  v732650 ρ x' v' → AlgebraicIndependent ℚ (x' ∘ .inl) →
    ∃ (K₀ : Type) (_ : Field K₀) (_ : CharZero K₀) (ι : K₀ →+* K)
      (evalEqPoly : Basis (Fin (card σ)) K₀ (Derivation ℚ K₀ K₀)) (x₀ : σ ⊕ ν → K₀) (e : Fin (card σ) ≃ σ),
      (⊤ : IntermediateField ℚ K₀).FG ∧ ι ∘ x₀ = x' ∧
      ∀ I : σ → σ ⊕ ν, ι (w693344 evalEqPoly (x₀ ∘ I ∘ e)) = w015344 x' v' I

def w854014 : Prop := ∀ G : ℕ → ℕ, ValH G → CardAbs.ColumnAxioms G → w395321 G →
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (S : MvPIsLeft σ) (X : v386368)
    (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (v' : σ → σ ⊕ ν → X.K) (w065508 : Fin X.s ≃ S.T)
    (K₀ : Type) [Field K₀] [CharZero K₀] (ι : K₀ →+* X.K) (evalEqPoly : Basis (Fin (card σ)) K₀ (Derivation ℚ K₀ K₀))
    (x₀ : σ ⊕ ν → K₀) (e : Fin (card σ) ≃ σ),
    card (σ ⊕ ν) ≤ g → (∀ i, X.T i = x' (.inl (w065508 i))) → Sized (G g) X (S.v456095 c' (x' ∘ .inl)) c' x' →
    (∀ s l, w854558 (G^[5] g) (S.v456095 c' (x' ∘ .inl)) (v' s l)) →
    (∀ I, w854558 (G^[5] g) (S.v456095 c' (x' ∘ .inl)) (w015344 x' v' I)) →
    (⊤ : IntermediateField ℚ K₀).FG → ι ∘ x₀ = x' →
    (∀ I : σ → σ ⊕ ν, ι (w693344 evalEqPoly (x₀ ∘ I ∘ e)) = w015344 x' v' I) →
    ∃ 𝒢 : Finset X.K, w133511 (G^[30] g) (S.v456095 c' (x' ∘ .inl)) 𝒢 ∧ (∀ s l, v' s l ∈ 𝒢) ∧
      ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
        ∀ (z : PtA X.K F) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), (∀ f ∈ 𝒢, f ∈ z.A) →
          (∀ l, x' l ∈ z.A ∧ z.val (x' l) = x l) → (∀ j, c' j ∈ z.A ∧ z.val (c' j) = c j) →
          (∀ s l, z.val (v' s l) = v s l) → w899219 g x v →
          G^[60] g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) →
          (∀ j, G^[60] g' * ht (c j) ≤ ∑ l, ht (x l)) →
          w739731 (G^[60] g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def w665151 : Prop := w475467 → w755619 → w001057 → w249744 → w903927 → w566937 →
  w129259 → w854014 → w247632

end Arithmetic.v262029.w374723.Field.MatIsSymmCases
end
end

/- P.M03396 -/
section
noncomputable section
namespace Arithmetic.V.MatrixLinearIndependentCondition.PosMatSubD
open AbcStatement NumberField MvPolynomial

variable (P : Pair) {m k N : ℕ} {f : Fin N → P.K} (C : v748001 P m k f) {F : Type} [Field F] [NumberField F]
  (z : PtA P.K F)

theorem w792380 (hx : ∀ b, P.x b ∈ z.A) (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (hf : ∀ i, f i ∈ z.A)
    (hJA : ∀ t a l, P.w965591 (C.u t a l) ∈ z.A) (hu : ∀ t a l i, C.u t a l i ∈ z.A)
    (hui : ∀ t a l i, (C.u t a l i)⁻¹ ∈ z.A) {i₀ : Fin N} (hy : z.val (f i₀) ≠ 0) {R : ℕ} (hR : C.den ∣ R)
    (w : FinitePlace F) :
    ∃ t a, (∀ l, P.w965591 (C.u t a l) ≠ 0) ∧
      (∀ i, w (R : F) * w (z.val (f i)) ≤
        (⨆ b, w (z.val (P.x b))) ^ k * ∏ l, w (z.val (P.w965591 (C.u t a l)))) ∧
      (w (R : F) = 1 → ¬ w621167 P (fun b => z.val (P.x b)) w → ∀ l i, w (z.val (C.u t a l i)) = 1) := by
  obtain ⟨q, rfl⟩ := hR
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun b => w (z.val (P.x b))) Finset.univ_nonempty
  have hxb : z.val (P.x b) ≠ 0 := (v122144 z (hx b) (hxi b) (P.x_ne b)).2
  have w420468 : 0 < w (z.val (P.x b)) := FinitePlace.pos_iff.2 hxb
  have w589881 : ∀ i, w (z.val (P.x i) / z.val (P.x b)) ≤ 1 := fun i => by
    rw [map_div₀]; exact div_le_one_of_le₀ (hb i (Finset.mem_univ _)) w420468.le
  have nonnegativeLeMax := w768791 P z C hx hxi b
  have hNeA : (Finset.univ.filter fun t => C.chartA t = b).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at nonnegativeLeMax
    exact (Nat.cast_ne_zero.2 C.den_pos.ne') nonnegativeLeMax.symm
  obtain ⟨t, ht, htmax⟩ := Finset.exists_max_image _
    (fun t => w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.s t))) hNeA
  have htbAux : C.chartA t = b := (Finset.mem_filter.1 ht).2
  have hden : w (C.den : F) ≤ w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.s t)) := by
    rw [← nonnegativeLeMax]
    refine w266678 w _ _ (apply_nonneg _ _) fun t' ht' => ?_
    rw [map_mul, map_mul]
    calc _ ≤ 1 * w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.s t)) :=
          mul_le_mul (w058067 w _ w589881 _) (htmax t' ht') (apply_nonneg _ _) zero_le_one
      _ = _ := one_mul _
  have w256512 : 0 < w (C.den : F) := FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 C.den_pos.ne')
  subst htbAux
  set ξ : Fin (P.M + 1) → F := fun i => z.val (P.x i) / z.val (P.x (C.chartA t))
  have hs0 : aeval ξ (C.s t) ≠ 0 := by
    intro h
    rw [h, map_zero] at hden
    linarith
  have hexpAux := w907692 P z C hx hxi hf hJA t
  obtain ⟨a, hga, ha⟩ := w090183 (⇑w) (map_zero w) (fun x hx => FinitePlace.pos_iff.2 hx)
    (fun a l => z.val (P.w965591 (C.u t a l))) (by
      have hl := mul_ne_zero hs0 (div_ne_zero hy (pow_ne_zero k hxb))
      rw [hexpAux i₀] at hl
      obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
      exact ⟨a, right_ne_zero_of_mul ha⟩)
  have w551013 : w ((C.den * q : ℕ) : F) ≤ w (C.den : F) := by
    rw [Nat.cast_mul, map_mul]
    exact mul_le_of_le_one_right (apply_nonneg _ _) (w479527 w q)
  refine ⟨t, a, fun l h => hga l (by rw [h, valEqZero2]), fun i => ?_, ?_⟩
  · have hsum : w (∑ a', aeval ξ (C.c t i a') * ∏ l, z.val (P.w965591 (C.u t a' l))) ≤
        ∏ l, w (z.val (P.w965591 (C.u t a l))) := by
      refine w266678 w _ _ (Finset.prod_nonneg fun l _ => apply_nonneg _ _) fun a' _ => ?_
      rw [map_mul, map_prod]
      calc _ ≤ 1 * ∏ l, w (z.val (P.w965591 (C.u t a' l))) :=
            mul_le_mul_of_nonneg_right (w058067 w _ w589881 _)
              (Finset.prod_nonneg fun l _ => apply_nonneg _ _)
        _ ≤ _ := by rw [one_mul]; exact ha a'
    have h : aeval ξ (C.s t) * z.val (f i) =
        z.val (P.x (C.chartA t)) ^ k * (aeval ξ (C.s t) * (z.val (f i) / z.val (P.x (C.chartA t)) ^ k)) := by
      field_simp
    rw [hexpAux i] at h
    have hle : w (z.val (P.x (C.chartA t))) ≤ ⨆ b, w (z.val (P.x b)) :=
      le_ciSup (f := fun b => w (z.val (P.x b))) (Finite.bddAbove_range _) (C.chartA t)
    have hsup : w (z.val (P.x (C.chartA t))) ^ k ≤ (⨆ b, w (z.val (P.x b))) ^ k :=
      pow_le_pow_left₀ (apply_nonneg w _) hle k
    calc w ((C.den * q : ℕ) : F) * w (z.val (f i)) ≤ w (aeval ξ (C.s t)) * w (z.val (f i)) :=
          mul_le_mul_of_nonneg_right (w551013.trans hden) (apply_nonneg _ _)
      _ = w (z.val (P.x (C.chartA t))) ^ k *
            w (∑ a', aeval ξ (C.c t i a') * ∏ l, z.val (P.w965591 (C.u t a' l))) := by
          rw [← map_mul, h, map_mul, map_pow]
      _ ≤ _ := mul_le_mul hsup hsum (apply_nonneg _ _)
          (pow_nonneg ((apply_nonneg w _).trans hle) _)
  · intro hR1 hM l i
    have w265318 : w (C.den : F) = 1 := le_antisymm (w479527 w _) (hR1 ▸ w551013)
    have hs1 : w (aeval ξ (C.s t)) = 1 := le_antisymm (w058067 w _ w589881 _) (w265318 ▸ hden)
    simp only [w621167, not_forall, not_exists, not_lt] at hM
    obtain ⟨j, hj⟩ := hM
    have hg : 1 ≤ w (aeval ξ (P.g j)) := by
      have e : ξ = fun i => (z.val (P.x (C.chartA t)))⁻¹ * z.val (P.x i) :=
        funext fun i => div_eq_inv_mul _ _
      rw [e, w306198 (P.homogeneous j), map_mul, map_pow, map_inv₀, inv_pow,
        ← div_eq_inv_mul, one_le_div (pow_pos w420468 _)]
      exact hj (C.chartA t)
    obtain ⟨hU0Aux, n, p, p', e1, e2⟩ := w737646 P z C hx hxi hu hui t a l i j
    have hp := w058067 w _ w589881 p
    have hp' := w058067 w _ w589881 p'
    rw [← e1, map_mul, map_mul, map_pow, hs1, one_mul] at hp
    rw [← e2, map_mul, map_mul, map_pow, hs1, one_mul, map_inv₀] at hp'
    have hU : 0 < w (z.val (C.u t a l i)) := FinitePlace.pos_iff.2 hU0Aux
    have hgn : 1 ≤ w (aeval ξ (P.g j)) ^ n := one_le_pow₀ hg
    have h1 : w (z.val (C.u t a l i)) ≤ 1 := le_trans (le_mul_of_one_le_left hU.le hgn) hp
    have h2 : (w (z.val (C.u t a l i)))⁻¹ ≤ 1 := le_trans (le_mul_of_one_le_left (inv_nonneg.2 hU.le) hgn) hp'
    exact le_antisymm h1 ((inv_le_one₀ hU).1 h2)

theorem w181948 (hx : ∀ b, P.x b ∈ z.A) (hxi : ∀ b, (P.x b)⁻¹ ∈ z.A) (hf : ∀ i, f i ∈ z.A)
    (hJA : ∀ t a l, P.w965591 (C.u t a l) ∈ z.A) {i₀ : Fin N} (hy : z.val (f i₀) ≠ 0) {Lr IsOpenIsConnected R : ℕ}
    (w : InfinitePlace F)
    (hLr : ∀ t (ξ : Fin (P.M + 1) → F), (∀ j, w (ξ j) ≤ 1) → w (aeval ξ (C.r t)) ≤ Lr)
    (hLc : ∀ t i a (ξ : Fin (P.M + 1) → F), (∀ j, w (ξ j) ≤ 1) → w (aeval ξ (C.c t i a)) ≤ IsOpenIsConnected)
    (hR : C.msLeVolume * C.algMapIff * Lr * IsOpenIsConnected ≤ R) :
    ∃ t a, (∀ l, P.w965591 (C.u t a l) ≠ 0) ∧ ∀ i, w (z.val (f i)) ≤
      R * (⨆ b, w (z.val (P.x b))) ^ k * ∏ l, w (z.val (P.w965591 (C.u t a l))) := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun b => w (z.val (P.x b))) Finset.univ_nonempty
  have hxb : z.val (P.x b) ≠ 0 := (v122144 z (hx b) (hxi b) (P.x_ne b)).2
  have w420468 : 0 < w (z.val (P.x b)) := InfinitePlace.pos_iff.2 hxb
  have w589881 : ∀ i, w (z.val (P.x i) / z.val (P.x b)) ≤ 1 := fun i => by
    rw [map_div₀]; exact div_le_one_of_le₀ (hb i (Finset.mem_univ _)) w420468.le
  have nonnegativeLeMax := w768791 P z C hx hxi b
  have hNeA : (Finset.univ.filter fun t => C.chartA t = b).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, Finset.sum_empty] at nonnegativeLeMax
    exact (Nat.cast_ne_zero.2 C.den_pos.ne') nonnegativeLeMax.symm
  obtain ⟨t, ht, htmax⟩ := Finset.exists_max_image _
    (fun t => w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.s t))) hNeA
  have htbAux : C.chartA t = b := (Finset.mem_filter.1 ht).2
  have hden : (C.den : ℝ) ≤ C.msLeVolume * (Lr * w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.s t))) := by
    calc (C.den : ℝ) = w (C.den : F) := (w646200 w _).symm
      _ = w (∑ t' with C.chartA t' = b, aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.r t' * C.s t')) := by
          rw [nonnegativeLeMax]
      _ ≤ ∑ t' with C.chartA t' = b, w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.r t' * C.s t')) :=
          w.1.sum_le _ _
      _ ≤ ∑ t' with C.chartA t' = b, Lr * w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.s t)) :=
          Finset.sum_le_sum fun t' ht' => by
            rw [map_mul, map_mul]
            exact mul_le_mul (hLr t' _ w589881) (htmax t' ht') (apply_nonneg _ _) (Nat.cast_nonneg _)
      _ ≤ ∑ _t' : Fin C.msLeVolume, Lr * w (aeval (fun i => z.val (P.x i) / z.val (P.x b)) (C.s t)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have w265318 : (1 : ℝ) ≤ C.den := Nat.one_le_cast.2 C.den_pos
  subst htbAux
  set ξ : Fin (P.M + 1) → F := fun i => z.val (P.x i) / z.val (P.x (C.chartA t))
  have hs0 : aeval ξ (C.s t) ≠ 0 := by
    intro h
    rw [h, map_zero, mul_zero, mul_zero] at hden
    linarith
  have hexpAux := w907692 P z C hx hxi hf hJA t
  obtain ⟨a, hga, ha⟩ := w090183 (⇑w) (map_zero w) (fun x hx => InfinitePlace.pos_iff.2 hx)
    (fun a l => z.val (P.w965591 (C.u t a l))) (by
      have hl := mul_ne_zero hs0 (div_ne_zero hy (pow_ne_zero k hxb))
      rw [hexpAux i₀] at hl
      obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
      exact ⟨a, right_ne_zero_of_mul ha⟩)
  refine ⟨t, a, fun l h => hga l (by rw [h, valEqZero2]), fun i => ?_⟩
  have pr32 : 0 ≤ ∏ l, w (z.val (P.w965591 (C.u t a l))) := Finset.prod_nonneg fun l _ => apply_nonneg _ _
  have hsum : w (∑ a', aeval ξ (C.c t i a') * ∏ l, z.val (P.w965591 (C.u t a' l))) ≤
      C.algMapIff * (IsOpenIsConnected * ∏ l, w (z.val (P.w965591 (C.u t a l)))) := by
    calc _ ≤ ∑ a', w (aeval ξ (C.c t i a') * ∏ l, z.val (P.w965591 (C.u t a' l))) := w.1.sum_le _ _
      _ ≤ ∑ _a' : Fin C.algMapIff, IsOpenIsConnected * ∏ l, w (z.val (P.w965591 (C.u t a l))) :=
          Finset.sum_le_sum fun a' _ => by
            rw [map_mul, map_prod]
            exact mul_le_mul (hLc t i a' _ w589881) (ha a') (Finset.prod_nonneg fun l _ => apply_nonneg _ _)
              (Nat.cast_nonneg _)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h : aeval ξ (C.s t) * z.val (f i) =
      z.val (P.x (C.chartA t)) ^ k * (aeval ξ (C.s t) * (z.val (f i) / z.val (P.x (C.chartA t)) ^ k)) := by
    field_simp
  rw [hexpAux i] at h
  have hE : w (aeval ξ (C.s t)) * w (z.val (f i)) = w (z.val (P.x (C.chartA t))) ^ k *
      w (∑ a', aeval ξ (C.c t i a') * ∏ l, z.val (P.w965591 (C.u t a' l))) := by
    rw [← map_mul, h, map_mul, map_pow]
  have hle : w (z.val (P.x (C.chartA t))) ≤ ⨆ b, w (z.val (P.x b)) :=
    le_ciSup (f := fun b => w (z.val (P.x b))) (Finite.bddAbove_range _) (C.chartA t)
  have hsup : w (z.val (P.x (C.chartA t))) ^ k ≤ (⨆ b, w (z.val (P.x b))) ^ k :=
    pow_le_pow_left₀ (apply_nonneg w _) hle k
  have hxk := pow_nonneg (apply_nonneg w (z.val (P.x (C.chartA t)))) k
  have hy0 := apply_nonneg w (z.val (f i))
  have sqrtCard_3 : ((C.msLeVolume * C.algMapIff * Lr * IsOpenIsConnected : ℕ) : ℝ) ≤ R := Nat.cast_le.2 hR
  calc w (z.val (f i)) ≤ C.den * w (z.val (f i)) := le_mul_of_one_le_left hy0 w265318
    _ ≤ C.msLeVolume * (Lr * w (aeval ξ (C.s t))) * w (z.val (f i)) := mul_le_mul_of_nonneg_right hden hy0
    _ = C.msLeVolume * Lr * (w (aeval ξ (C.s t)) * w (z.val (f i))) := by ring
    _ = C.msLeVolume * Lr * (w (z.val (P.x (C.chartA t))) ^ k *
          w (∑ a', aeval ξ (C.c t i a') * ∏ l, z.val (P.w965591 (C.u t a' l)))) := by rw [hE]
    _ ≤ C.msLeVolume * Lr * (w (z.val (P.x (C.chartA t))) ^ k *
          (C.algMapIff * (IsOpenIsConnected * ∏ l, w (z.val (P.w965591 (C.u t a l)))))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hxk) (by positivity)
    _ = ((C.msLeVolume * C.algMapIff * Lr * IsOpenIsConnected : ℕ) : ℝ) * w (z.val (P.x (C.chartA t))) ^ k *
          ∏ l, w (z.val (P.w965591 (C.u t a l))) := by push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul sqrtCard_3 hsup hxk (Nat.cast_nonneg _)) pr32

end Arithmetic.V.MatrixLinearIndependentCondition.PosMatSubD
end
end

/- P.M52837 -/
section
noncomputable section
namespace Arithmetic.V.v801307.w962366
open NumberField Module
open Arithmetic.modularCard (varLocalHeight logDiscr)

theorem w554632 : NumFieldFinrankCond_95 :=
  logDiscrZeroLeOne finrankEqSum isIntegralRingOfIntegers mvPolyDistinct_2 logDiscrMax

theorem valNonneg15 (n : ℤ) : 0 ≤ intHt n := Real.log_nonneg (le_max_left _ _)

theorem expBound_31 (n : ℤ) : |(n : ℝ)| ≤ Real.exp (intHt n) := by
  unfold intHt
  rw [Real.exp_log (lt_max_of_lt_left one_pos)]
  exact le_max_right _ _

theorem w089074 {m n : ℤ} (h : |(m : ℝ)| ≤ |(n : ℝ)|) : intHt m ≤ intHt n := by
  unfold intHt
  exact Real.log_le_log (lt_max_of_lt_left one_pos) (max_le_max le_rfl h)

theorem w850587 {n : ℤ} {B : ℝ} (hB : 1 ≤ B) (h : |(n : ℝ)| ≤ B) : intHt n ≤ Real.log B := by
  unfold intHt
  exact Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)

theorem arithmeticBound (m n : ℤ) : intHt (m * n) ≤ intHt m + intHt n := by
  unfold intHt
  rw [← Real.log_mul (lt_max_of_lt_left one_pos).ne' (lt_max_of_lt_left one_pos).ne']
  apply Real.log_le_log (lt_max_of_lt_left one_pos)
  push_cast
  rw [abs_mul]
  exact max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _))
    (mul_le_mul (le_max_right _ _) (le_max_right _ _) (abs_nonneg _) (zero_le_one.trans (le_max_left _ _)))

theorem w154764 {w : ℕ} (hw : 1 ≤ w) : intHt (w : ℤ) = Real.log w := by
  unfold intHt
  have : (1 : ℝ) ≤ w := by exact_mod_cast hw
  push_cast
  rw [abs_of_nonneg (by positivity), max_eq_right this]

section Laws
variable (bGt : w291650) {F : Type} [Field F] [NumberField F]
include bGt

theorem oneBound_5 : 1 ≤ logDiscr F := (bGt F).1

theorem w137327 (x y : 𝓞 F) : varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y := ((bGt F).2 x y).1

theorem w608365 (x y : 𝓞 F) : varLocalHeight (x + y) ≤ max (varLocalHeight x) (varLocalHeight y) + 1 := ((bGt F).2 x y).2.1

theorem houseCanonicalEmbeddingEq (x : 𝓞 F) : varLocalHeight (-x) = varLocalHeight x := ((bGt F).2 x x).2.2.1

theorem valueNonneg_7 (x : 𝓞 F) : 0 ≤ varLocalHeight x := ((bGt F).2 x x).2.2.2.1

theorem w249476 (x : 𝓞 F) {y : 𝓞 F} (hy : y ≠ 0) :
    varLocalHeight x ≤ varLocalHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * varLocalHeight y :=
  ((bGt F).2 x y).2.2.2.2.1 hy

theorem w763320 (x : 𝓞 F) {L : ℝ} (hL : 0 ≤ L) :
    varLocalHeight x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L :=
  ((bGt F).2 x x).2.2.2.2.2.2.2.2.1 L hL

theorem arithmeticEqLog (n : ℤ) : varLocalHeight (n : 𝓞 F) = intHt n := ((bGt F).2 0 0).2.2.2.2.2.2.2.2.2 n

theorem w214858 : varLocalHeight (0 : 𝓞 F) = 0 := by
  have h := arithmeticEqLog bGt (F := F) 0
  rw [Int.cast_zero] at h
  rw [h]
  simp [intHt]

theorem w915336 : varLocalHeight (1 : 𝓞 F) = 0 := by
  have h := arithmeticEqLog bGt (F := F) 1
  rw [Int.cast_one] at h
  rw [h]
  simp [intHt]

theorem w200685 (x : 𝓞 F) (n : ℕ) : varLocalHeight (x ^ n) ≤ n * varLocalHeight x := by
  induction n with
  | zero => simp [w915336 bGt]
  | succ n ih =>
    rw [pow_succ]
    push_cast
    linarith [w137327 bGt (x ^ n) x]

theorem w102211 (n : ℤ) (x : 𝓞 F) : varLocalHeight (n • x) ≤ intHt n + varLocalHeight x := by
  rw [zsmul_eq_mul, ← arithmeticEqLog bGt (F := F)]
  exact w137327 bGt _ _

theorem w119883 {ι : Type} (s : Finset ι) (g : ι → 𝓞 F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i ∈ s, varLocalHeight (g i) ≤ B) : varLocalHeight (∑ i ∈ s, g i) ≤ B + s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w214858 bGt (F := F), hB]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    have h3 := w608365 bGt (g a) (∑ i ∈ s, g i)
    have h4 : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
    have h5 : max (varLocalHeight (g a)) (varLocalHeight (∑ i ∈ s, g i)) ≤ B + s.card := max_le (by linarith) h2
    push_cast
    linarith

end Laws

theorem w687048 (bGt : w291650) : w210387 := by
  intro d
  refine ⟨2 * (d : ℝ) * (primitiveElementConstant d : ℝ) + d, ?_⟩
  intro F _ _ hd x m hm
  obtain ⟨θ, f, Δ, co, hT⟩ := w554632 F d hd
  have hD : 1 ≤ logDiscr F := oneBound_5 bGt
  have hK : varLocalHeight θ ≤ (primitiveElementConstant d : ℝ) * logDiscr F := hT.hθ
  have hΔ : intHt Δ ≤ (primitiveElementConstant d : ℝ) * logDiscr F := hT.hPrimitiveElementConstantBound
  have w892405 : Δ * m ≠ 0 := mul_ne_zero hT.ne hm
  set q : Fin d → ℤ := fun a => co x a / (Δ * m) with hq
  set y : 𝓞 F := x - (m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ) with hy
  refine ⟨y, ⟨∑ a : Fin d, q a • θ ^ (a : ℕ), by rw [hy]; ring⟩, ?_⟩
  have key : y * (Δ : 𝓞 F) = ∑ a : Fin d, (co x a  %  (Δ * m)) • θ ^ (a : ℕ) := by
    have e1 : ∑ a : Fin d, (co x a  %  (Δ * m)) • θ ^ (a : ℕ) =
        ∑ a : Fin d, co x a • θ ^ (a : ℕ) - ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [← sub_smul, Int.emod_def]
    have e2 : ∑ a : Fin d, (Δ * m * q a) • θ ^ (a : ℕ) =
        (Δ : 𝓞 F) * ((m : 𝓞 F) * ∑ a : Fin d, q a • θ ^ (a : ℕ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      simp only [zsmul_eq_mul]
      push_cast
      ring
    rw [e1, ← hT.coord x, e2, hy]
    ring
  have w647932 : (Δ : 𝓞 F) ≠ 0 := Int.cast_ne_zero.mpr hT.ne
  have h1 := w249476 bGt y w647932
  rw [hd, arithmeticEqLog bGt] at h1
  have htermA : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      varLocalHeight ((co x a  %  (Δ * m)) • θ ^ (a : ℕ)) ≤ intHt Δ + intHt m + d * varLocalHeight θ := by
    intro a _
    have r1 := w102211 bGt (co x a  %  (Δ * m)) (θ ^ (a : ℕ))
    have r2 : intHt (co x a  %  (Δ * m)) ≤ intHt (Δ * m) := by
      apply w089074
      have hn := Int.emod_nonneg (co x a) w892405
      have hl := Int.emod_lt (co x a) w892405
      have : |co x a  %  (Δ * m)| ≤ |Δ * m| := by rw [abs_of_nonneg hn, ← Int.natCast_natAbs]; exact hl.le
      exact_mod_cast this
    have addBound := arithmeticBound Δ m
    have zMod_4 := w200685 bGt θ a
    have hbdaryEq : (a : ℝ) * varLocalHeight θ ≤ d * varLocalHeight θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (valueNonneg_7 bGt θ)
    linarith
  have hB : 0 ≤ intHt Δ + intHt m + d * varLocalHeight θ := by
    have := valNonneg15 Δ; have := valNonneg15 m
    have := mul_nonneg (Nat.cast_nonneg d : (0 : ℝ) ≤ d) (valueNonneg_7 bGt θ)
    linarith
  have h2 := w119883 bGt Finset.univ _ hB htermA
  rw [← key, Finset.card_univ, Fintype.card_fin] at h2
  have hd1Aux : ((d : ℝ) - 1) * intHt Δ ≤ d * intHt Δ := by nlinarith [valNonneg15 Δ]
  have w041014 : (d : ℝ) * intHt Δ ≤ d * ((primitiveElementConstant d : ℝ) * logDiscr F) :=
    mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg d)
  have w644369 : (d : ℝ) * varLocalHeight θ ≤ d * ((primitiveElementConstant d : ℝ) * logDiscr F) :=
    mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg d)
  have w811978 : (d : ℝ) ≤ d * logDiscr F := le_mul_of_one_le_right (Nat.cast_nonneg d) hD
  nlinarith

end Arithmetic.V.v801307.w962366
end
end
