import Conjectures.Goldbach.AlreadFourTerm.Abc.IdealNorms
import Conjectures.Goldbach.AlreadFourTerm.Abc.WittCoordinates
import Conjectures.Goldbach.AlreadFourTerm.Higher.FieldDerivations
import Conjectures.Goldbach.AlreadFourTerm.Higher.GrowthCalculus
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

/- P.M98778 -/
namespace Arithmetic
def IntegerControl (B : ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → IntegerPrimeVanishingCriterion ι κ φ n s k (B k) (B k)
end Arithmetic

/- P.M74175 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.Core
open Arithmetic

def w166550 : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k →
    Fintype.card φ ≤ k → 0 < n → n ≤ k → s ≤ k → ∃ J₀ Q : ℕ, IntegerPrimeVanishingCriterion ι κ φ n s k J₀ Q

end Arithmetic.submoduleMatrix.Core
end
end

/- P.M98485 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.Core
open APF APF.PPM.WCP MvPolynomial NumberField IsDedekindDomain

abbrev PrA (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (𝓞 L)
section
variable {L : Type} [Field L] [NumberField L]
def valIdL (w : PrA L) (y : L) : ℤ := -WithZero.log (w.valuation L y)
def Over (w : PrA L) (q : ℕ) : Prop := q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal
def w628036 (w : PrA L) (q : ℕ) (y : L) : ℝ := (valIdL w y : ℝ) / (valIdL w (q : L) : ℝ)
def w827422 (w : PrA L) (g : L ≃ₐ[ℚ] L) : Prop := ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (g y - y) < 1
def w581013 (w : PrA L) (y : L) : Prop := ∀ g, w827422 w g → g y = y
end

def w294026 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g : S)) x)
def sub4 {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (w294026 c x) Θ
def w647678 {p : ℕ} {S : Type} (n : ℕ) (a b : WittVector p S) : Prop := ∀ j < n, a.coeff j = b.coeff j
def ValSMon {σ : Type} (κ m : ℕ) (J : ℝ) (t : σ → ℚ) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ CharZeroH κ m J H ∧ aeval t H = 0

def w049283 (p : ℕ) [Fact p.Prime] {σ ν ζ : Type} (n : ℕ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : ζ → MvPolynomial (σ ⊕ ν) ℤ) (i : ν)
    (Q₀ : psIdl (ResGeo.PFC p) fun _ : σ => n) (R : psIdl (ResGeo.PFC p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (ResGeo.PFC p) S] (x : Pt p (σ ⊕ ν) S) (y : Pt p ζ S),
    IsUnit ((aeval x D).coeff 0) → (∀ w, w647678 n (aeval x D * y w) (aeval x (b w))) →
    ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ = (x (.inr i)).coeff 0 ^ p ^ (n - 1) * ev (ResGeo.PFC p) _ y R
def w679151 (σ ν ζ φ : Type) (n k κ m J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (t : σ ⊕ ν → ℚ) (D : MvPolynomial (σ ⊕ ν) ℤ) (b : Option φ → ζ → MvPolynomial (σ ⊕ ν) ℤ) (bi : Option φ → ν)
    (cls : Nat.Primes → φ) (M : ℤ), J₀ ≤ J → (∀ l, Height.logHeight₁ (t l) ≤ k * J) → CharZeroH k Q J D → (∀ f w, CharZeroH k Q J (b f w)) →
    aeval t D ≠ 0 → (∀ f, t (.inr (bi f)) ≠ 0) →
    (∀ (q : Nat.Primes) w, 0 ≤ padicValRat q (aeval t (b (some (cls q)) w) / aeval t D)) →
    (∀ w, Q * Real.log (max 1 |((aeval t (b none w) / aeval t D : ℚ) : ℝ)|) ≤ J) →
    J / k ≤ (∑ᶠ q : Nat.Primes, (padicValRat q (t (.inr (bi (some (cls q))))) : ℝ) * Real.log (q : ℕ)) -
      Real.log |(t (.inr (bi none)) : ℝ)| →
    M ≠ 0 → intHt M ≤ k * J →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
      ∃ (Q₀ : psIdl (ResGeo.PFC p) fun _ : σ => n) (R : Option φ → psIdl (ResGeo.PFC p) fun _ : ζ => n), Q₀ ≠ 0 ∧
        Q₀ ∈ smDep p _ _ 1 k ∧ ∀ f, R f ∈ smDep p _ _ 1 k ∧ w049283 p n D (b f) (bi f) Q₀ (R f)) →
    ValSMon κ m J fun l => t (.inl l)
def w682469 : Prop :=
  ∀ (σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (n k : ℕ), 0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q, w679151 σ ν ζ φ n k κ m J₀ Q

structure AlgA (γ ι η ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  y : φ → η → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  be : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  polyMvP : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  idealMvPolynomial : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  zzA : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  w598983 : φ → Bool
  inf : φ
  monic : W.Monic ∧ ∀ f i, (idealMvPolynomial f i).Monic
namespace AlgA
variable {γ σ ν η ζ φ : Type} (𝒜 : AlgA γ (σ ⊕ ν) η ζ φ) (c : γ → ℤ)
def ValConj : Prop := ∀ (S : Type) [CommRing S] (x : σ ⊕ ν → S) (Θ : S), IsUnit (w294026 c x 𝒜.D) → sub4 c x Θ 𝒜.W = 0 →
  IsUnit (sub4 c x Θ (Polynomial.derivative 𝒜.W)) ∧ ∀ f i, sub4 c x (sub4 c x Θ (𝒜.polyMvP f i)) (𝒜.idealMvPolynomial f i) = 0
def FpDual (p : ℕ) [Fact p.Prime] (n : ℕ) (f : φ) (Q₀ : psIdl (ResGeo.PFC p) fun _ : σ => n)
    (R : psIdl (ResGeo.PFC p) fun _ : η ⊕ ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (ResGeo.PFC p) S] (x : Pt p (σ ⊕ ν) S) (Θ : WittVector p S) (Y : η → S)
    (Z : Pt p ζ S) (β : S), IsUnit ((w294026 c x 𝒜.D).coeff 0) → w647678 n (sub4 c x Θ 𝒜.W) 0 →
    (∀ i, (w294026 c x 𝒜.D).coeff 0 * Y i = (sub4 c x Θ (𝒜.y f i)).coeff 0) →
    (∀ i, w647678 n (w294026 c x 𝒜.D * Z i) (sub4 c x (sub4 c x Θ (𝒜.polyMvP f i)) (𝒜.zzA f i))) →
    (w294026 c x 𝒜.D).coeff 0 * β = (sub4 c x Θ (𝒜.be f)).coeff 0 →
    ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ =
      β ^ p ^ (n - 1) * ev (ResGeo.PFC p) _ (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) R
variable {L : Type} [Field L] [NumberField L] (t : σ ⊕ ν → ℚ) (ϑ : L)
def homCoords (t : σ ⊕ ν → ℚ) (L : Type) [Field L] [NumberField L] : σ ⊕ ν → L := fun l => (t l : L)
def eisensteinSeriesUpperHalfPlane (f : φ) (i : η) : L := sub4 c (homCoords t L) ϑ (𝒜.y f i) / w294026 c (homCoords t L) 𝒜.D
def v996149 (f : φ) : L := sub4 c (homCoords t L) ϑ (𝒜.be f) / w294026 c (homCoords t L) 𝒜.D
def nodeA (f : φ) (i : ζ) : L := sub4 c (homCoords t L) ϑ (𝒜.polyMvP f i)
def w011396 (f : φ) (i : ζ) : L := sub4 c (homCoords t L) (𝒜.nodeA c t ϑ f i) (𝒜.zzA f i) / w294026 c (homCoords t L) 𝒜.D
end AlgA
def w761190 : Prop :=
  ∀ (δ n : ℕ), 0 < n → ∃ C : ℕ, ∀ (γ σ ν η ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype η] [Fintype ζ] [Fintype φ]
    (𝒜 : AlgA γ (σ ⊕ ν) η ζ φ) (infPlace k : ℕ), 0 < k → 𝒜.W.natDegree ≤ δ → (∀ f i, (𝒜.idealMvPolynomial f i).natDegree ≤ δ) →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : σ ⊕ ν → ℚ) (M : ℤ), J₀ ≤ J → (∀ g, Q * intHt (c g) ≤ J) → 𝒜.ValConj c →
      (∀ l, Height.logHeight₁ (t l) ≤ k * J) → w294026 c t 𝒜.D ≠ 0 → (∀ f i, ((𝒜.idealMvPolynomial f i).map (w294026 c t)).Separable) →
      M ≠ 0 → intHt M ≤ k * J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (Ps : Finset Nat.Primes) (cls : Nat.Primes → φ)
        (w : Nat.Primes → PrA L) (τ : L →+* ℂ), Nat.card (L ≃ₐ[ℚ] L) ≤ δ → (𝒜.W.map (w294026 c (AlgA.homCoords t L))).Splits →
        (∀ f i, ((𝒜.idealMvPolynomial f i).map (w294026 c (AlgA.homCoords t L))).Splits) → sub4 c (AlgA.homCoords t L) ϑ 𝒜.W = 0 → (∀ f, 𝒜.v996149 c t ϑ f ≠ 0) →
        (∀ q ∉ Ps, ∀ l, 0 ≤ padicValRat (q : ℕ) (t (.inl l))) → ∑ q ∈ Ps, Real.log (q : ℕ) ≤ k * J →
        (∀ q ∈ Ps, Over (w q) q ∧ (∀ i, (w q).valuation L (𝒜.eisensteinSeriesUpperHalfPlane c t ϑ (cls q) i) ≤ 1) ∧
          (∀ i, (w q).valuation L (𝒜.w011396 c t ϑ (cls q) i) ≤ 1) ∧
          (𝒜.w598983 (cls q) = false → δ < (q : ℕ) ∧ ∀ i, w581013 (w q) (𝒜.nodeA c t ϑ (cls q) i))) →
        (∀ i, Q * Real.log (max 1 ‖τ (𝒜.eisensteinSeriesUpperHalfPlane c t ϑ 𝒜.inf i)‖) ≤ J) → (∀ i, Q * Real.log (max 1 ‖τ (𝒜.w011396 c t ϑ 𝒜.inf i)‖) ≤ J) →
        J / k ≤ (∑ q ∈ Ps, (w628036 (w q) q (𝒜.v996149 c t ϑ (cls q)) - 1 - if 𝒜.w598983 (cls q) then (C * (infPlace + 1) : ℝ) else 0) *
          Real.log (q : ℕ)) - Real.log ‖τ (𝒜.v996149 c t ϑ 𝒜.inf)‖ →
        (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M →
          ∃ (Q₀ : psIdl (ResGeo.PFC p) fun _ : σ => n) (R : φ → psIdl (ResGeo.PFC p) fun _ : η ⊕ ζ => n), Q₀ ≠ 0 ∧
            Q₀ ∈ smDep p _ _ 1 k ∧ ∀ f, R f ∈ smDep p _ _ 1 k ∧
              R f ∈ smDep p _ _ (Sum.elim 0 1) infPlace ∧ 𝒜.FpDual c p n f Q₀ (R f)) →
        ValSMon κ m J fun l => t (.inl l)

structure BinGauss (γ : Type) (s : ℕ) (Φ B : Type) where
  dl : MvPolynomial (γ ⊕ Fin s) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  el : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  mp : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  P : B → MvPolynomial (γ ⊕ Option (Fin s)) ℤ
  u : B → Φ
  u' : B → Φ
  primrecGtUnpair2 : B → Φ
  monic : W.Monic ∧ ∀ f, (mp f).Monic
  w768924 : ∀ β, rk β ≤ s
  w947049 : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
namespace BinGauss
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (c : γ → ℤ)
def arg {S : Type} (v : Φ → S) (β : B) : Option (Fin s) → S := fun o => o.elim (v (𝓜.fr (𝓜.par β) (𝓜.pos β))) fun i => v (𝓜.fr β i)
def ValConj : Prop := ∀ (S : Type) [CommRing S] (T : Fin s → S) (Θ : S) (v : Φ → S), IsUnit (w294026 c T 𝓜.dl) →
  sub4 c T Θ 𝓜.W = 0 → (∀ f, w294026 c T 𝓜.dl * v f = sub4 c T Θ (𝓜.el f)) →
  IsUnit (sub4 c T Θ (Polynomial.derivative 𝓜.W)) ∧
  (∀ f, v f * v (𝓜.inv f) = 1 ∧ sub4 c T (sub4 c T Θ (𝓜.el f)) (𝓜.mp f) = 0) ∧
  (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.primrecGtUnpair2 𝓜.root) = ∏ i, T i ∧
  ∀ β ≠ 𝓜.root, w294026 c (𝓜.arg v β) (𝓜.P β) = 0 ∧ v (𝓜.u β) * w294026 c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
    v (𝓜.u' β) * w294026 c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
    v (𝓜.primrecGtUnpair2 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) = -(v (𝓜.primrecGtUnpair2 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))
variable {L : Type} [Field L] [NumberField L]
def val (t : Fin s → ℚ) (ϑ : L) (f : Φ) : L :=
  sub4 c (fun i => (t i : L)) ϑ (𝓜.el f) / w294026 c (fun i => (t i : L)) 𝓜.dl
open Classical in
def inlEqOne (t : Fin s → ℚ) (ϑ : L) (w : PrA L) (β : B) : ℝ := if ∀ i, w.valuation L (𝓜.val c t ϑ (𝓜.fr β i)) = 1 then 0 else 1
end BinGauss
def w950512 : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B) (k : ℕ), 0 < s → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (c : γ → ℤ) (t : Fin s → ℚ) (E : ℤ), J₀ ≤ J → (∀ g, Q * intHt (c g) ≤ J) → 𝓜.ValConj c →
      (∀ i, Height.logHeight₁ (t i) ≤ k * J) → w294026 c t 𝓜.dl ≠ 0 → (∀ f, ((𝓜.mp f).map (w294026 c t)).Separable) →
      E ≠ 0 → Q * intHt E ≤ J →
      ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → PrA L) (β : Nat.Primes → B)
        (τ : L →+* ℂ) (βi : B), Nat.card (L ≃ₐ[ℚ] L) ≤ k → (𝓜.W.map (w294026 c fun i => (t i : L))).Splits →
        (∀ f, ((𝓜.mp f).map (w294026 c fun i => (t i : L))).Splits) → sub4 c (fun i => (t i : L)) ϑ 𝓜.W = 0 →
        (∀ q : Nat.Primes, Over (w q) q ∧ (¬ ((q : ℕ) : ℤ) ∣ E → ∀ i, w581013 (w q) (𝓜.val c t ϑ (𝓜.fr (β q) i)))) →
        J / k ≤ (∑ᶠ q : Nat.Primes, (w628036 (w q) q (𝓜.val c t ϑ (𝓜.primrecGtUnpair2 (β q))) - 𝓜.inlEqOne c t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
          Real.log ‖τ (𝓜.val c t ϑ (𝓜.primrecGtUnpair2 βi))‖ →
        ValSMon κ m J t

end Arithmetic.submoduleMatrix.Core
end
end

/- P.M34892 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.Core
open APF APF.PPM.WCP MvPolynomial

def w933915 (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ) : Prop :=
  ∀ (J : ℝ) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (g : ℕ → φ → ℕ) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (M : ℤ), J₀ ≤ J → (∀ l, intHt (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, CharZeroH k Q J (ρ i) ∧ eval z (ρ i) = 0) →
    (∀ j < s, (∀ f, CharZeroH k Q J (u j f) ∧ g j f ≤ k ∧ 0 < eval z (u j f) ∧
        intHt (eval z (u j f)) ≤ k * J) ∧ Pairwise (fun f f' => IsCoprime (eval z (u j f)) (eval z (u j f'))) ∧
      0 ≤ γ j ∧ γ j + 1 / k ≤ ∑ f, g j f * (intHt (eval z (u j f)) / J)) →
    M ≠ 0 → intHt M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      ∀ F ∈ null p (ResGeo.PFC p) n k (fun i => aeval (aevalId p (fun _ : ι => n) (ResGeo.PFC p)) (ρ i)) τ γ
        (fun j f => grpOver p _ _ (MvPolynomial.map (Int.castRingHom _) (u j f)) ^ g j f) s,
        ev (ResGeo.PFC p) (fun _ : ι => n) (wittVec2 p (ResGeo.PFC p) z) F = 0

theorem w744572 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ) {k k' : ℕ} (hk : k ≤ k')
    {c : ℝ} (hc : 0 < c) (r : Pt p κ (psIdl K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → psIdl K fun _ : ι => n)
    (j : ℕ) : null p K n k r τ γ U j ≤ null p K n k' r (fun l => τ l / c) (fun j => γ j / c) U j := by
  have one : ∀ {ν : Type}, smDep p (fun _ : ν => n) K 1 k ≤ smDep p (fun _ : ν => n) K 1 k' := by
    intro ν Q h
    exact depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans (Nat.cast_le.2 hk)
  have div : ∀ x : ℝ, smDep p (fun _ : ι => n) K τ x ≤ smDep p (fun _ : ι => n) K (fun l => τ l / c) (x / c) := by
    intro x Q h
    refine depIffSupp.2 fun a ha => ?_
    have e : idlEqP p (fun l => τ l / c) a = idlEqP p τ a / c := by
      simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e]
    exact div_le_div_of_nonneg_right (depIffSupp.1 h a ha) hc.le
  have rel : sm15 p K n k r ≤ sm15 p K n k' r := Submodule.map_mono (inf_le_inf_left _ one)
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact sup_le_sup ih (inf_le_inf (inf_le_inf one (div _))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup_left rel _) ih) one))

theorem w734837 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k J₀ Q : ℕ} (hk : 0 < k)
    (h : IntegerPrimeVanishingCriterion ι κ φ n s (4 * k ^ 2) J₀ Q) : w933915 ι κ φ n s k J₀ Q := by
  intro J z ρ u g τ γ M hJA hz hρ hu hM hMJ
  have k1A : (1 : ℝ) ≤ k := Nat.one_le_cast.2 hk
  have hc : (0 : ℝ) < 4 * k := by positivity
  have J0A : 0 ≤ J := (Nat.cast_nonneg J₀).trans hJA
  have hkkImpl : k ≤ 4 * k ^ 2 := by nlinarith
  have hJJ : J ≤ 4 * k * J := by nlinarith
  have castNonnegDivNonneg : ∀ {F : MvPolynomial ι ℤ}, CharZeroH k Q J F → CharZeroH (4 * k ^ 2) Q (4 * k * J) F := fun hF =>
    ⟨hF.1.trans hkkImpl, fun a => (hF.2 a).trans hJJ⟩
  obtain ⟨p, hp, hPDvdM, hkp, hF⟩ := h (4 * k * J) z ρ u g (fun l => τ l / (4 * k)) (fun j => γ j / (4 * k)) M
    (hJA.trans hJJ)
    (fun l => ⟨(hz l).1.trans_eq (by field_simp), by rw [div_le_iff₀ hc]; linarith [(hz l).2]⟩)
    (fun i => ⟨castNonnegDivNonneg (hρ i).1, (hρ i).2⟩)
    (fun j hj => by
      obtain ⟨h₁, h₂, h₃, h₄⟩ := hu j hj
      refine ⟨fun f => ⟨castNonnegDivNonneg (h₁ f).1, (h₁ f).2.1.trans hkkImpl, (h₁ f).2.2.1, by linarith [(h₁ f).2.2.2]⟩, h₂,
        div_nonneg h₃ hc.le, ?_⟩
      have e₁ : γ j / (4 * k) + 1 / ((4 * k ^ 2 : ℕ) : ℝ) = (γ j + 1 / k) / (4 * k) := by
        push_cast
        field_simp
      have e₂ : ∑ f, (g j f : ℝ) * (intHt (eval z (u j f)) / (4 * k * J)) =
          (∑ f, (g j f : ℝ) * (intHt (eval z (u j f)) / J)) / (4 * k) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun f _ => by rw [mul_comm (4 * (k : ℝ)) J, ← div_div, mul_div_assoc]
      rw [e₁, e₂]
      exact div_le_div_of_nonneg_right h₄ hc.le)
    hM (hMJ.trans (mul_le_mul (Nat.cast_le.2 hkkImpl) hJJ J0A (Nat.cast_nonneg _)))
  exact ⟨p, hp, hPDvdM, hkkImpl.trans_lt hkp, fun F hF' => hF F (w744572 p _ n hkkImpl hc _ τ γ _ s hF')⟩

end Arithmetic.submoduleMatrix.Core
end
end

/- P.M99312 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.v542217
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

abbrev MatCoeffCarrier (ι : Type) : Type := psIdl K fun _ : ι => n
def w092630 {S : Type} [CommRing S] [Algebra K S] (x : α → WittVector p S) :
    MvPolynomial α (WittVector p K) →+* WittVector p S := eval₂Hom (WittVector.map (algebraMap K S)) x
def pull {σ ι : Type} (e : σ → ι) : MatCoeffCarrier K n σ →ₐ[K] MatCoeffCarrier K n ι := ev K _ fun s => aevalId p _ K (e s)
variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
def rel : Pt p β (MatCoeffCarrier K n (α ⊕ β)) := fun l =>
  w092630 p K (fun a => aevalId p _ K (.inl a)) den * aevalId p _ K (.inr l) - w092630 p K (fun a => aevalId p _ K (.inl a)) (num l)
def w445050 : MatCoeffCarrier K n (α ⊕ β) := (w092630 p K (fun a => aevalId p _ K (.inl a)) den).coeff 0 ^ p ^ (n - 1)
def w138053 (A : MatCoeffCarrier K n (α ⊕ β)) : Prop := ∀ (S : Type) [Field S] [Algebra K S] (x : Pt p (α ⊕ β) S),
  (w092630 p K (x ∘ .inl) den).coeff 0 ≠ 0 →
  (∀ l, w092630 p K (x ∘ .inl) den * x (.inr l) = w092630 p K (x ∘ .inl) (num l)) → ev K _ x A = 0
def maxIdealId {ι κ : Type} (t : ℝ) (k : ℕ) (r : Pt p κ (MatCoeffCarrier K n ι)) : Submodule K (MatCoeffCarrier K n ι) :=
  (smDep3 p (fun _ : κ => n) K 1 t ⊓ smDep p (fun _ : κ => n) K 1 k).map (ev K (fun _ : κ => n) r).toLinearMap

def w103750 : Prop := ∀ {ι : Type} (c : ℕ) (w385141 : WittVector p (MatCoeffCarrier K n ι)), 0 < n → w385141.coeff 0 ≠ 0 →
  (∀ j < n, w385141.coeff j ∈ smDep p _ K 1 (c * (p : ℝ) ^ (j + 1) / p ^ n)) →
  ∀ E : WittVector p (FractionRing (MatCoeffCarrier K n ι)), WittVector.map (algebraMap _ _) w385141 * E = 1 → ∀ j < n,
    ∃ B ∈ smDep p (fun _ : ι => n) K 1 (n * c * (p : ℝ) ^ (j + 1) / p ^ n),
      algebraMap _ _ (w385141.coeff 0 ^ (n * p ^ j)) * E.coeff j = algebraMap _ _ B
def w111525 [Fintype α] [Fintype β] : Prop := ∀ c t : ℕ, 0 < n → 0 < t → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  w445050 p K n (β := β) den ≠ 0 → ∃ T : MatCoeffCarrier K n (α ⊕ β) →ₗ[K] MatCoeffCarrier K n (α ⊕ β),
    (∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A) ∧ T 1 = w445050 p K n den ^ (n * t) ∧
    (∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ smDep p _ K τ γ →
      T A ∈ smDep p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))) ∧
    ∀ (b : ℕ) A, t ≤ b → A ∈ smDep p _ K 1 b → w138053 p K n den num A →
      w445050 p K n den ^ (n * (b - t)) * T A ∈ maxIdealId p K n t b (rel p K n den num) * smDep p _ K 1 (b + n * c * b : ℕ)
def w332132 : Prop := ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ) (t b : ℝ)
  (I : ProjH fun _ : ι => n) (A : MatCoeffCarrier K n ι), (∀ i, (F i).totalDegree ≤ c) →
  A ∈ maxIdealId p K n t k (fun i => w092630 p K (aevalId p _ K) (F i)) * smDep p _ K 1 b →
  D p K I A ∈ maxIdealId p K n (t - idlEqP p 1 I) k (fun i => w092630 p K (aevalId p _ K) (F i)) * smDep p _ K 1 (b + c * k)
def w425830 : Prop := ∀ {ι : Type} [Fintype ι] (F : MvPolynomial ι (WittVector p K)) (c e : ℕ) (A : MatCoeffCarrier K n ι)
  (I : ProjH fun _ : ι => n), 0 < n → F.totalDegree ≤ c → idlEqP p 1 I < e →
  let g := (w092630 p K (aevalId p _ K) F).coeff 0 ^ p ^ (n - 1)
  g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', idlEqP p 1 I' ≤ idlEqP p 1 I ∧ x = D p K I' (g * A)} * smDep p _ K 1 (c * e : ℕ) ∧
  ∀ (a : ℕ) (b : ℝ), A ∈ smDep p _ K 1 b → D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * smDep p _ K 1 (b + c * e)
def w455595 : Prop := ∀ {σ ι : Type} [Fintype σ] [Fintype ι] (e : σ → ι), Function.Injective e →
  (∀ (τ : ι → ℝ) γ A, A ∈ smDep p _ K (τ ∘ e) γ → pull p K n e A ∈ smDep p _ K τ γ) ∧
  (∀ I, ∃ I', idlEqP p 1 I' = idlEqP p 1 I ∧ ∀ A, pull p K n e (D p K I A) = D p K I' (pull p K n e A)) ∧
  (∀ (S : Type) [CommRing S] [Algebra K S] (x : Pt p ι S) A, ev K _ x (pull p K n e A) = ev K _ (x ∘ e) A) ∧
  (∀ h, pull p K n e (grpOver p _ K h) = grpOver p _ K (rename e h)) ∧
  ∀ {κ κ' : Type} (e' : κ → κ') (r : Pt p κ (MatCoeffCarrier K n σ)) (r' : Pt p κ' (MatCoeffCarrier K n ι)) (k : ℕ), Function.Injective e' →
    (∀ i, w647678 n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) →
    (sm15 p K n k r).map (pull p K n e).toLinearMap ≤ sm15 p K n k r'
def v462320 : Prop := ∀ {ζ : Type} [Fintype ζ] (k : ℕ) (R : MatCoeffCarrier K n ζ), 0 < n → R ∈ smDep p _ K 1 k →
  ∃ R' : MatCoeffCarrier K n (Option ζ), R' ∈ smDep2 p _ K 1 (n * k : ℕ) ∧ (R ≠ 0 → R' ≠ 0) ∧
    ∀ (S : Type) [Field S] [Algebra K S] (x : Pt p (Option ζ) S) (y : Pt p ζ S), (x none).coeff 0 ≠ 0 →
      (∀ w, x (some w) = x none * y w) → ev K _ x R' = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R
def w397321 (a : α) : MatCoeffCarrier K n (α ⊕ β) := (aevalId p (fun _ : α ⊕ β => n) K (.inl a)).coeff 0 ^ p ^ (n - 1)
structure v734020 {σ φ : Type} (e : σ → α) (u : φ → α) (k : ℕ) (P : MatCoeffCarrier K n (α ⊕ β)) : Prop where
  deg : P ∈ smDep p _ K 1 k
  loc : ∀ f, ∃ R ∈ smDep p _ K 1 k, w138053 p K n den num (P - w397321 p K n (u f) * R)
  top : ∃ (Q : MatCoeffCarrier K n σ) (γ : ℝ) (A : MatCoeffCarrier K n α) (j : ℕ), j ≤ k ∧ Q ≠ 0 ∧ Q ∈ smDep2 p _ K 1 γ ∧ γ ≤ k ∧ A ∈ smDep p _ K 1 k ∧
    w138053 p K n den num (w445050 p K n den ^ j * pull p K n (fun s => .inl (e s)) Q - pull p K n .inl A * P)
structure w808508 {σ φ : Type} (e : σ → α) (u : φ → α) (a t κ E k' : ℕ) (P : MatCoeffCarrier K n (α ⊕ β))
    (𝒳 : Submodule K (MatCoeffCarrier K n (α ⊕ β))) : Prop where
  deg : 𝒳 ≤ smDep p _ K 1 k'
  tau : ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → 0 ≤ γ → P ∈ smDep p _ K τ γ → 𝒳 ≤ smDep p _ K τ (a * γ + t₀ * t)
  loc : ∀ f, ∀ X ∈ 𝒳, ∃ B ∈ smDep p _ K 1 k', w397321 p K n (u f) ^ a * B ∈ smDep p _ K 1 k' ∧
    w445050 p K n den ^ E * (X - w397321 p K n (u f) ^ a * B) ∈ sm15 p K n k' (rel p K n den num) * smDep p _ K 1 k'
  top : ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
    w445050 p K n den ^ E * grpOver p _ K (rename (fun s => Sum.inl (e s)) h) ∈
      (𝒳 ⊔ sm15 p K n k' (rel p K n den num)) * smDep p _ K 1 k'
end

def w008143 : Prop := ∀ s n k : ℕ, 0 < n → ∃ t : ℕ, ∀ a : ℕ, ∃ κ E k' : ℕ, ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Nonempty σ]
    (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : φ → α)
    (P : MatCoeffCarrier K n (α ⊕ β)), Fintype.card σ ≤ s → Function.Injective e → den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) →
    w445050 p K n (β := β) den ≠ 0 → v734020 p K n den num e u k P → ∃ 𝒳, w808508 p K n den num e u a t κ E k' P 𝒳

abbrev up (p : ℕ) [Fact p.Prime] {α : Type} (F : MvPolynomial α ℤ) : MvPolynomial α (WittVector p (ResGeo.PFC p)) :=
  MvPolynomial.map (Int.castRingHom _) F
def w249689 : Prop :=
  ∀ (α β σ φ : Type) [Fintype α] [Fintype β] [Fintype σ] [Fintype φ] [Nonempty σ] (n k : ℕ), 0 < n → 0 < k →
    ∃ κ, ∀ m, ∃ J₀ Q : ℕ, ∀ (J : ℝ) (z : α ⊕ β → ℤ) (den : MvPolynomial α ℤ) (num : β → MvPolynomial α ℤ) (e : σ → α)
      (u : φ → α) (τ : α ⊕ β → ℝ) (γ : ℝ) (M : ℤ), J₀ ≤ J → Function.Injective e →
      (∀ l, intHt (z l) ≤ τ l * J ∧ 0 ≤ τ l ∧ τ l ≤ k) → CharZeroH k Q J den → (∀ l, CharZeroH k Q J (num l)) →
      eval (z ∘ .inl) den ≠ 0 → (∀ l, eval (z ∘ .inl) den * z (.inr l) = eval (z ∘ .inl) (num l)) →
      (∀ f, 0 < z (.inl (u f))) → Pairwise (fun f f' => IsCoprime (z (.inl (u f))) (z (.inl (u f')))) →
      0 ≤ γ → γ + 1 / k ≤ ∑ f, intHt (z (.inl (u f))) / J → M ≠ 0 → intHt M ≤ k * J →
      (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∃ P ∈ smDep p _ (ResGeo.PFC p) τ γ,
        v734020 p (ResGeo.PFC p) n (up p den) (fun l => up p (num l)) e u k P) →
      ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ H.IsHomogeneous κ ∧ CharZeroH κ m J H ∧ eval (fun s => z (.inl (e s))) H = 0

def v483322 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
  (∀ (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)),
    w111525 p K n den num) ∧ w332132 p K n ∧ w425830 p K n ∧ w455595 p K n ∧ v462320 p K n
def w701079 : Prop := v483322 → w008143
def w808822 : Prop := w166550 → w528128 → v483322 → w008143 → w249689
def w705271 : Prop := v483322 → w249689 → w682469

end Arithmetic.submoduleMatrix.v542217
end
end

/- P.M67441 -/
section
noncomputable section
namespace Arithmetic.V
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement
open Arithmetic.submoduleMatrix.Core (BinGauss)

def w021680 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim c x)

def w930919 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S := a.eval₂ (w021680 c x) Θ

def w094771 {γ S : Type} [CommRing S] (I : Ideal (MvPolynomial γ ℤ)) (c : γ → S) : Prop := ∀ g ∈ I, aeval c g = 0

def w739731 {σ F : Type} [Field F] [NumberField F] (e : ℕ) (r : ℝ) (t : σ → F) : Prop :=
  ∃ H : MvPolynomial σ F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ r) ∧ eval t H = 0

def w136331 {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ) :
    ℝ := -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))))

structure v748001 (γ ι ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  z : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  β : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  monic : W.Monic

namespace v748001
variable {γ σ ν ζ φ : Type} (𝒜 : v748001 γ (σ ⊕ ν) ζ φ)

def v961944 (I : Ideal (MvPolynomial γ ℤ)) : Prop := ∀ (S : Type) [Field S] (c : γ → S) (x : σ ⊕ ν → S) (Θ : S),
  w094771 I c → w021680 c x 𝒜.D ≠ 0 → w930919 c x Θ 𝒜.W = 0 → w930919 c x Θ (Polynomial.derivative 𝒜.W) ≠ 0

def FpDual (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (ResGeo.PFC p)) (f : φ)
    (Q₀ : psIdl (ResGeo.PFC p) fun _ : σ => n) (R : psIdl (ResGeo.PFC p) fun _ : ζ => n) : Prop :=
  ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (ResGeo.PFC p) S] (x : Pt p (σ ⊕ ν) S) (Θ β : WittVector p S)
    (Z : Pt p ζ S), let c' := fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)
    (w021680 c' x 𝒜.D).coeff 0 ≠ 0 → w930919 c' x Θ 𝒜.W = 0 →
    (∀ i, w021680 c' x 𝒜.D * Z i = w930919 c' x Θ (𝒜.z f i)) → w021680 c' x 𝒜.D * β = w930919 c' x Θ (𝒜.β f) →
    ev (ResGeo.PFC p) _ (fun l => x (.inl l)) Q₀ = β.coeff 0 ^ p ^ (n - 1) * ev (ResGeo.PFC p) _ Z R

def w026080 (I : Ideal (MvPolynomial γ ℤ)) (n k e : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ c : γ → WittVector p (ResGeo.PFC p), w094771 I c →
    ∃ (m : ℕ) (Q A : Fin m → psIdl (ResGeo.PFC p) fun _ : σ => n) (R : Fin m → φ → psIdl (ResGeo.PFC p) fun _ : ζ => n)
      (h : MvPolynomial σ (ResGeo.PFC p)), h ≠ 0 ∧ h.totalDegree ≤ e ∧ grpOver p _ _ h = ∑ i, A i * Q i ∧
      ∀ i, A i ∈ smDep p _ _ 1 k ∧ ∀ f, R i f ∈ smDep p _ _ 1 k ∧ 𝒜.FpDual p n c f (Q i) (R i f)

def w150162 (I : Ideal (MvPolynomial γ ℤ)) (d e : ℕ) (δ C : ℝ) : Prop := ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (J : ℝ) (c : γ → F) (t : σ ⊕ ν → F) (ϑ : F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ),
      1 + Real.log |(discr F : ℝ)| ≤ ρ * J → w094771 I c → (∀ g, ht (c g) ≤ ρ * J) → (∀ l, ht (t l) ≤ C * J) →
      ht ϑ ≤ C * J → w021680 c t 𝒜.D ≠ 0 → w930919 c t ϑ 𝒜.W = 0 → (∀ f, w930919 c t ϑ (𝒜.β f) ≠ 0) →
      (∀ (w : FinitePlace F) i, w (w930919 c t ϑ (𝒜.z (b w) i) / w021680 c t 𝒜.D) ≤ 1) →
      (∀ (v : InfinitePlace F) i, v (w930919 c t ϑ (𝒜.z (a v) i) / w021680 c t 𝒜.D) ≤ 1) →
      δ * J ≤ w136331 (fun f => w930919 c t ϑ (𝒜.β f) / w021680 c t 𝒜.D) a b →
      w739731 e (r * J) fun l => t (.inl l)
end v748001

def v861628 (q : ℕ → Prop) : Prop :=
  ∀ (γ σ ν ζ φ : Type) [Fintype γ] [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ] (𝒜 : v748001 γ (σ ⊕ ν) ζ φ)
    (I : Ideal (MvPolynomial γ ℤ)) (n k e d : ℕ), q 𝒜.W.natDegree → 0 < n → 𝒜.v961944 I → 𝒜.w026080 I n k e →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, 𝒜.w150162 I d e δ C

def w072041 {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S), w094771 I c →
    IsUnit (w021680 c T 𝓜.dl) → w930919 c T Θ 𝓜.W = 0 → (∀ f, w021680 c T 𝓜.dl * v f = w930919 c T Θ (𝓜.el f)) →
    IsUnit (w930919 c T Θ (Polynomial.derivative 𝓜.W)) ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.primrecGtUnpair2 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, w021680 c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * w021680 c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * w021680 c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.primrecGtUnpair2 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.primrecGtUnpair2 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def w233324 {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)) : Prop :=
  ∃ a a' b e : Φ, ∀ (S : Type) [CommRing S] (c : γ → S) (T : Fin s → S) (Θ : S) (v : Φ → S), w094771 I c →
    IsUnit (w021680 c T 𝓜.dl) → w930919 c T Θ 𝓜.W = 0 → (∀ f, w021680 c T 𝓜.dl * v f = w930919 c T Θ (𝓜.el f)) →
    v a - v a' = Θ ∧ v b * w021680 c T 𝓜.dl = 1 ∧ v e * w930919 c T Θ (Polynomial.derivative 𝓜.W) = 1

def w429776 (𝒟 : Set ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
    0 < s → w072041 𝓜 I → w233324 𝓜 I →
    ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ e : ℕ, ∀ d ∈ 𝒟, ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          w094771 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
          w021680 c t 𝓜.dl ≠ 0 → w930919 c t ϑ 𝓜.W = 0 → (∀ f, w021680 c t 𝓜.dl * v f = w930919 c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤ w449595 (fun β => (v (𝓜.primrecGtUnpair2 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            w739731 e (r * J) t

def w935471 : Prop := w922935 → v861628 (· = 1)
def w727392 : Prop := v861628 (· = 1) → v861628 fun _ => True
def w266647 : Prop := (v861628 fun _ => True) → w429776 Set.univ
def w282951 : Prop := ∀ 𝒟, w429776 𝒟 → MatFld 𝒟

theorem w252787 (w129731 : w935471) (cover : w727392) (model : w266647) (field : w282951) :
    w386459 := fun w166170 => field _ (model (cover (w129731 w166170)))

theorem w236743 (h : w620450) : w477406 := fun P m k N f hf d ε hε =>
  let ⟨U, hU⟩ := h P m k N f hf ε hε
  let ⟨C, hC⟩ := hU d
  ⟨U, C, hC⟩

end Arithmetic.V
end
end

/- P.M93139 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.Core


def w405876 : Prop := w682469 → w761190

def w348845 : Prop :=
  (∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p], Arithmetic.submoduleMatrix.elim2.w286904 p K) → w761190 → w950512

def w651577 : Prop := w950512 → AbcStatement.w162257

end Arithmetic.submoduleMatrix.Core
end
end

/- P.M16869 -/
section
noncomputable section
namespace Arithmetic.V.v801307
open APF APF.PPM.WCP MvPolynomial NumberField Module AbcStatement Arithmetic.submoduleMatrix.v542217
open Arithmetic.modularCard (varLocalHeight logDiscr)

def specialize {γ α R : Type} [CommRing R] (c : γ → R) (f : MvPolynomial (γ ⊕ α) ℤ) : MvPolynomial α R :=
  aeval (Sum.elim (fun g => C (c g)) X) f

def w363468 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type} (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (a a' κ E k : ℕ) : Prop :=
  ∃ 𝒳 : Submodule K (MatCoeffCarrier K n (α ⊕ β)), 𝒳 ≤ smDep p _ K 1 k ∧ 𝒳 ≤ smDep p _ K τ γ ∧
    (∀ Q ∈ 𝒳, ∃ B ∈ smDep p (fun _ : α ⊕ β => n) K 1 k, w445050 p K n den ^ E * (Q - w397321 p K n u ^ a * B) ∈
      sm15 p K n k (rel p K n den num) * smDep p _ K 1 k) ∧
    ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
      w445050 p K n den ^ E * grpOver p _ K (rename (fun s => Sum.inl (e s)) h) ^ a' ∈
        (𝒳 ⊔ sm15 p K n k (rel p K n den num)) * smDep p _ K 1 k

def MvPDen (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {α β σ : Type} (den : MvPolynomial α (WittVector p K))
    (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ : ℝ) (κ k : ℕ) : Prop :=
  ∃ (m : ℕ) (P R : Fin m → MatCoeffCarrier K n (α ⊕ β)) (A : Fin m → MatCoeffCarrier K n α) (h : MvPolynomial σ K),
    (∀ i, P i ∈ smDep p _ K τ γ ∧ P i ∈ smDep p _ K 1 k ∧ R i ∈ smDep p _ K 1 k ∧ A i ∈ smDep p _ K 1 k ∧
      w138053 p K n den num (P i - w397321 p K n u * R i)) ∧ h ≠ 0 ∧ h.IsHomogeneous κ ∧
    w138053 p K n den num (w445050 p K n den * grpOver p _ K (rename (fun s => Sum.inl (e s)) h) -
      ∑ i, pull p K n .inl (A i) * P i)

def w556778 : Prop := ∀ n N : ℕ, 0 < n → ∃ t : ℕ, ∀ k κ a : ℕ, ∃ E k' : ℕ, ∀ (p : ℕ) [Fact p.Prime]
  (K α β σ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
  (num : β → MvPolynomial α (WittVector p K)) (e : σ → α) (u : α) (τ : α ⊕ β → ℝ) (γ t₀ : ℝ), den.totalDegree ≤ N →
  (∀ l, (num l).totalDegree ≤ N) → w445050 p K n (β := β) den ≠ 0 → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) →
  MvPDen p K n den num e u τ γ κ k → w363468 p K n den num e u τ (a * γ + t₀ * t) a a κ E k'

structure w980936 {γ α β F : Type} [Field F] [NumberField F] (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ) (k : ℕ) (ρ J : ℝ) (c : γ → 𝓞 F) (z : α ⊕ β → 𝓞 F) (τ : α ⊕ β → ℝ) (M : ℤ) :
    Prop where
  discr : logDiscr F ≤ ρ * J
  small : ∀ g, varLocalHeight (c g) ≤ ρ * J
  size : ∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ k
  w330723 : w021680 c (z ∘ .inl) den ≠ 0
  rel : ∀ l, w021680 c (z ∘ .inl) den * z (.inr l) = w021680 c (z ∘ .inl) (num l)
  modulus : M ≠ 0 ∧ intHt M ≤ k * J

def w094033 {σ F : Type} [Field F] [NumberField F] (κ : ℕ) (r : ℝ) (y : σ → 𝓞 F) : Prop :=
  ∃ H : MvPolynomial σ (𝓞 F), H ≠ 0 ∧ H.IsHomogeneous κ ∧ (∀ a, varLocalHeight (H.coeff a) ≤ r) ∧ eval y H = 0

def BirationalData : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ] (den : MvPolynomial (γ ⊕ α) ℤ)
  (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d a a' κ E : ℕ), 0 < n → ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    w980936 den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1) * J ≤ a * intHt (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ResGeo.PFC p),
      w445050 p _ n (β := β) (specialize (s ∘ c) den) ≠ 0 →
      w363468 p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' a a' κ E k) →
    w094033 κ (r * J) fun i => z (.inl (e i))

def w845276 : Prop := ∀ (γ α β σ : Type) [Fintype γ] [Fintype α] [Fintype β] [Fintype σ]
  (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ) (e : σ → α) (u : α) (n k d κ : ℕ), 0 < n → 0 < k →
  ∀ r > (0 : ℝ), ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (J γ' : ℝ) (c : γ → 𝓞 F) z τ M,
    w980936 den num k ρ J c z τ M → 0 ≤ γ' → (d * γ' + 1 / k) * J ≤ intHt (Algebra.norm ℤ (z (.inl u))) →
    (∀ (p : ℕ) [Fact p.Prime], k < p → ¬ (p : ℤ) ∣ M → ∀ s : 𝓞 F →+* WittVector p (ResGeo.PFC p),
      MvPDen p _ n (specialize (s ∘ c) den) (fun l => specialize (s ∘ c) (num l)) e u τ γ' κ k) →
    w094033 κ (r * J) fun i => z (.inl (e i))

def w244667 : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), 0 < n → 0 < k → ∃ ρ > (0 : ℝ),
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (J : ℝ) (z : ι → 𝓞 F) (r : κ → MvPolynomial ι (𝓞 F)) (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    logDiscr F ≤ ρ * J → (∀ l, varLocalHeight (z l) ≤ τ l * J ∧ τ l ≤ k) →
    (∀ i, (r i).totalDegree ≤ k ∧ (∀ a, varLocalHeight ((r i).coeff a) ≤ ρ * J) ∧ eval z (r i) = 0) →
    (∀ j < s, g j ≤ k ∧ 0 ≤ γ j ∧ γ j + 1 / k ≤ g j * (intHt (Algebra.norm ℤ (z (u j))) / J)) → M ≠ 0 → intHt M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime) (σ : Fin d → (𝓞 F →+* WittVector p (ResGeo.PFC p))), ¬ (p : ℤ) ∣ M ∧ k < p ∧
      (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (ResGeo.PFC p))) ∧
      ∀ G ∈ null (ι := ι × Fin d) (κ := κ × Fin d) (φ := Unit) p (ResGeo.PFC p) n k
        (fun q => eval₂ ((WittVector.map C).comp (σ q.2))
          (fun l => aevalId p (fun _ : ι × Fin d => n) (ResGeo.PFC p) (l, q.2)) (r q.1))
        (fun q => τ q.1) γ (fun j _ => (∏ i, grpOver p _ _ (X (u j, i))) ^ g j) s,
        ev (ResGeo.PFC p) (fun _ : ι × Fin d => n) (fun q => σ q.2 (z q.1)) G = 0

def w389789 : Prop := ∀ (d a c : ℕ) (G : Fin d → ℕ), ∃ k : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K ι : Type) [Field K] (n : ℕ)
  (I : Submodule K (MatCoeffCarrier K n ι)) (g : MatCoeffCarrier K n ι) (h ℓ t w v : Fin d → MatCoeffCarrier K n ι), g ∈ smDep p _ K 1 c →
  (∀ i, h i ∈ smDep p _ K 1 c ∧ ℓ i ∈ smDep p _ K 1 c ∧ t i ∈ smDep p _ K 1 c ∧ w i ∈ smDep p _ K 1 c ∧ v i ∈ smDep p _ K 1 c ∧
    ℓ i - (t i * h i + w i * v i) ∈ I) →
  let F : ℕ → MatCoeffCarrier K n ι := fun j => g * ∏ i : Fin d,
    if (i : ℕ) < j then ℓ i ^ (a + G i) * ∏ i' ∈ Finset.univ.erase i, w i' ^ G i else h i ^ a
  ∀ j : Fin d, F (j + 1) ∈ smDep p _ K 1 k ∧
    F (j + 1) ∈ (Submodule.span K {(∏ i, w i) ^ G j} ⊔ I ⊔ Submodule.span K {F j}) * smDep p _ K 1 k

def w650853 : Prop := ∀ (d : ℕ) (μ : Type) [Fintype μ] [DecidableEq μ], ∃ C : ℝ,
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (y : μ → 𝓞 F) (w : ℕ) (L Y : ℝ), 0 ≤ L →
  (∀ i, varLocalHeight (y i) ≤ Y) → L + Y + C * logDiscr F ≤ Real.log w →
  (∀ c : μ → 𝓞 F, (∀ i, varLocalHeight (c i) ≤ L) → ∑ i, c i * y i = 0 → c = 0) →
    ∃ (t : μ → 𝓞 F) (v : μ → μ → 𝓞 F), (Matrix.of fun b i => t b * y i + (w : 𝓞 F) * v b i).det ≠ 0 ∧ ∀ b i,
      varLocalHeight (t b * y i + (w : 𝓞 F) * v b i) ≤ Real.log w - L / 2 + C * logDiscr F ∧
      varLocalHeight (t b) ≤ 2 * Real.log w ∧ varLocalHeight (v b i) ≤ 2 * Real.log w

def w798085 : Prop := ∀ (γ α : Type) (f : MvPolynomial (γ ⊕ α) ℤ), ∃ N : ℕ,
  (∀ (R : Type) [CommRing R] (c : γ → R), (specialize c f).totalDegree ≤ N) ∧
  ∀ (F : Type) [Field F] [NumberField F] (c : γ → 𝓞 F) (L : ℝ), 1 ≤ L → (∀ g, varLocalHeight (c g) ≤ L) →
    (∀ a, varLocalHeight ((specialize c f).coeff a) ≤ N * L) ∧ ∀ x : α → 𝓞 F, (∀ l, varLocalHeight (x l) ≤ L) → varLocalHeight (w021680 c x f) ≤ N * L

def w041269 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, Real.log (Ideal.absNorm I) ≤ ∑ w : InfinitePlace F, w.mult * t w →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, |Real.log (w (u : F)) - t w| ≤ 2 * finrank ℚ F * logDiscr F

def w210387 : Prop := ∀ d : ℕ, ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
  ∀ (x : 𝓞 F) (m : ℤ), m ≠ 0 → ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ varLocalHeight y ≤ intHt m + C * logDiscr F

def w452771 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] (x : ι → F),
  ∃ (N : ℕ) (y : ι → 𝓞 F), 0 < N ∧ Real.log N ≤ finrank ℚ F * ∑ i, ht (x i) ∧
    ∀ i, (y i : F) = N * x i ∧ varLocalHeight (y i) ≤ 2 * finrank ℚ F * ∑ i, ht (x i)

def w291650 : Prop := ∀ (F : Type) [Field F] [NumberField F], 1 ≤ logDiscr F ∧ ∀ x y : 𝓞 F,
  varLocalHeight (x * y) ≤ varLocalHeight x + varLocalHeight y ∧ varLocalHeight (x + y) ≤ max (varLocalHeight x) (varLocalHeight y) + 1 ∧ varLocalHeight (-x) = varLocalHeight x ∧ 0 ≤ varLocalHeight x ∧
  (y ≠ 0 → varLocalHeight x ≤ varLocalHeight (x * y) + ((finrank ℚ F : ℝ) - 1) * varLocalHeight y) ∧ ht (x : F) ≤ varLocalHeight x ∧
  intHt (Algebra.norm ℤ x) ≤ finrank ℚ F * varLocalHeight x ∧
  (x ≠ 0 → intHt (Algebra.norm ℤ x) = ∑ w : InfinitePlace F, w.mult * Real.log (w (x : F))) ∧
  (∀ L : ℝ, 0 ≤ L → (varLocalHeight x ≤ L ↔ ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp L)) ∧ ∀ n : ℤ, varLocalHeight (n : 𝓞 F) = intHt n

def w802908 : Prop := ∀ (F : Type) [Field F] [NumberField F] (I : Ideal (𝓞 F)), I ≠ ⊥ →
  ∀ t : InfinitePlace F → ℝ, (∀ w, 0 < t w) → (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult →
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp (logDiscr F) * t w

abbrev v409706 (α β μ : Type) : Type := (α ⊕ β) ⊕ Fin 4 ⊕ μ ⊕ μ × μ × Bool

def w101214 {α β σ μ R : Type} [CommRing R] (den : MvPolynomial α R) (num : β → MvPolynomial α R) (e : σ → α)
    (u : α) (a E : ℕ) (mon : μ → σ →₀ ℕ) : β ⊕ Bool ⊕ μ × μ → MvPolynomial (v409706 α β μ) R
  | .inl l => rename (.inl ∘ .inl) den * X (.inl (.inr l)) - rename (.inl ∘ .inl) (num l)
  | .inr (.inl false) => X (.inr (.inl 1)) - X (.inr (.inl 0)) * rename (.inl ∘ .inl) den
  | .inr (.inl true) => X (.inr (.inl 2)) - X (.inl (.inl u)) ^ a * X (.inr (.inl 1)) ^ E
  | .inr (.inr (b, i)) => X (.inr (.inr (.inr (b, i, true)))) -
      (X (.inr (.inr (.inl b))) * rename (.inl ∘ .inl ∘ e) (monomial (mon i) 1) +
        X (.inr (.inl 3)) * X (.inr (.inr (.inr (b, i, false)))))

def w740849 : Prop := ∀ (d N n k a a' κ E : ℕ), 0 < n → ∃ c₀ : ℕ, ∀ G : ℕ → ℕ, ∃ k₀ : ℕ, ∀ k' ≥ k₀,
  ∀ (p : ℕ) [Fact p.Prime] (K α β σ μ : Type) [Field K] [CharP K p] [Fintype α] [Fintype β] [Fintype μ] [DecidableEq μ]
    (den : Fin d → MvPolynomial α (WittVector p K)) (num : Fin d → β → MvPolynomial α (WittVector p K)) (e : σ → α)
    (u : α) (mon : μ → σ →₀ ℕ) (τ : v409706 α β μ → ℝ) (γ' t s : ℝ) (γ : ℕ → ℝ),
    (∀ i, (den i).totalDegree ≤ N) → Function.Injective mon → (∀ b, Finsupp.degree b = κ → b ∈ Set.range mon) →
    (∀ l, 0 ≤ τ l ∧ τ l ≤ t) → (∀ b i, τ (.inr (.inr (.inr (b, i, true)))) ≤ s) →
    (∀ i, w363468 p K n (den i) (num i) e u (τ ∘ .inl) γ' a a' κ E k) →
    d * (γ' + E * τ (.inr (.inl 1))) ≤ γ 0 →
    (∀ j < d, c₀ * t + ∑ i ∈ Finset.range (j + 1), ((a' + G i) * s + G i * (d - 1) * τ (.inr (.inl 3))) ≤ γ (j + 1)) →
    ∀ x : Pt p (v409706 α β μ × Fin d) K,
      (∀ Q ∈ null (ι := v409706 α β μ × Fin d) (κ := (β ⊕ Bool ⊕ μ × μ) × Fin d) (φ := Unit) p K n k'
        (fun q => eval₂ (WittVector.map C) (fun l => aevalId p (fun _ : v409706 α β μ × Fin d => n) K (l, q.2))
          (w101214 (den q.2) (num q.2) e u a E mon q.1)) (fun q => τ q.1) γ
        (fun j _ => (∏ i, grpOver p _ K (X (.inr (.inl (if j = 0 then 2 else 3)), i))) ^ (if j = 0 then 1 else G (j - 1)))
        (d + 1), ev K _ x Q = 0) →
      ∃ i, (x (.inr (.inl 1), i) * eval (fun l => x (.inl (.inl l), i)) (den i) * x (.inr (.inl 3), i) *
        (Matrix.of fun b j => x (.inr (.inr (.inr (b, j, true))), i)).det).coeff 0 = 0

def NumRk10 : Prop := ∀ (ζ φ : Type) [Fintype ζ] [Fintype φ] (d A : ℕ) (C : ℝ), ∃ N : ℕ,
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

abbrev LeadInlCarrier (ι φ : Type) : Type := Option ι ⊕ φ × Fin 4 ⊕ Fin 2
abbrev v834387 (ζ φ : Type) : Type := Option (φ × Bool × ζ)
def LeadInlCarrier.v796865 {ι φ : Type} (f : φ) (s : Bool) : LeadInlCarrier ι φ := .inr (.inl (f, if s then 1 else 0))
def LeadInlCarrier.v412643 {σ ν φ : Type} (o : Option σ) : LeadInlCarrier (σ ⊕ ν) φ := .inl (o.map .inl)

open Classical in
def w604323 {ι φ R : Type} [Fintype φ] [CommRing R] (A : ℕ) (x : LeadInlCarrier ι φ → R) (D : R) (β : φ → R) (j : Fin 4)
    (s : Bool) : R :=
  ∑ f, x (.inr (.inl (f, j))) * x (LeadInlCarrier.v796865 f s) ^ A * D * ∏ f' ∈ Finset.univ.erase f, β f'

def w807485 {γ ι ζ φ : Type} [Fintype φ] (𝒜 : v748001 γ ι ζ φ) (A e : ℕ) (den cof : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ)
    (num : v834387 ζ φ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ) : Prop :=
  ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R),
    (IsUnit (w021680 c' x den) → IsUnit (c' none) ∧ IsUnit (x (.inl none))) ∧
    ∀ (c : γ → R) (t : ι → R) (Θ : R), (∀ g, c' (some g) = c' none * c g) →
      (∀ l, x (.inl (some l)) = x (.inl none) * t l) → w930919 c t Θ 𝒜.W = 0 →
      let D := w021680 c t 𝒜.D
      let β := fun f => w930919 c t Θ (𝒜.β f)
      (IsUnit (w021680 c' x den) ↔ IsUnit (c' none) ∧ IsUnit (x (.inl none)) ∧ IsUnit D ∧ (∀ f, IsUnit (β f)) ∧
        (∀ f s, IsUnit (x (LeadInlCarrier.v796865 f s))) ∧ (∀ j, IsUnit (x (.inr (.inr j)))) ∧
        IsUnit (w604323 A x D β 2 true)) ∧
      w021680 c' x den * x (.inl none) ^ e * ∏ f, β f =
        w021680 c' x cof * x (.inl none) ^ A * x (.inr (.inr 1)) * w604323 A x D β 2 true ∧
      (IsUnit (w021680 c' x den) → ∀ w : v834387 ζ φ → R, (∀ l, w021680 c' x den * w l = w021680 c' x (num l)) ↔
        (∀ f s i, D * w (some (f, s, i)) = x (LeadInlCarrier.v796865 f s) * w930919 c t Θ (𝒜.z f i)) ∧
        x (.inr (.inr 1)) * w604323 A x D β 2 true =
          x (.inr (.inr 0)) * (w604323 A x D β 3 false + w none * w604323 A x D β 2 true))

def w213646 : Prop := ∀ (γ ι ζ φ : Type) [Fintype ζ] [Fintype φ] (𝒜 : v748001 γ ι ζ φ) (A e : ℕ), 𝒜.W.natDegree = 1 →
  ∃ den cof num, w807485 𝒜 A e den cof num

def w914032 : Prop := ∀ (γ σ ν ζ φ : Type) [Fintype σ] [Fintype ν] [Fintype ζ] [Fintype φ]
  (𝒜 : v748001 γ (σ ⊕ ν) ζ φ) (n k e : ℕ) den cof num, 0 < n → 𝒜.W.natDegree = 1 → w807485 𝒜 (n * k) e den cof num →
  ∃ k' : ℕ, ∀ (p : ℕ) [Fact p.Prime] (c' : Option γ → WittVector p (ResGeo.PFC p))
    (c : γ → WittVector p (ResGeo.PFC p)), (∀ g, c' (some g) = c' none * c g) →
    ∀ (m : ℕ) (Q A : Fin m → MatCoeffCarrier (ResGeo.PFC p) n σ) (R : Fin m → φ → MatCoeffCarrier (ResGeo.PFC p) n ζ)
      (h : MvPolynomial σ (ResGeo.PFC p)), h ≠ 0 → h.totalDegree ≤ e → grpOver p _ _ h = ∑ i, A i * Q i →
    (∀ i, A i ∈ smDep p _ _ 1 k ∧ ∀ f, R i f ∈ smDep p _ _ 1 k ∧ 𝒜.FpDual p n c f (Q i) (R i f)) →
    ∀ (τ : LeadInlCarrier (σ ⊕ ν) φ ⊕ v834387 ζ φ → ℝ) (s s' : ℝ), 0 ≤ s → (∀ f, τ (.inl (LeadInlCarrier.v796865 f true)) ≤ s ∧
      τ (.inl (.inr (.inl (f, 2)))) ≤ s' ∧ ∀ i, τ (.inr (some (f, true, i))) ≤ s) →
    ∀ k'' ≥ k', MvPDen p _ n (specialize c' den) (fun l => specialize c' (num l)) LeadInlCarrier.v412643 (.inr (.inr 0)) τ
      (τ (.inl (.inr (.inr 1))) + s' + (n * k : ℕ) * s) e k''

def w020976 : Prop := w291650 → w922935 → w244667
def w236609 : Prop := v483322 → w389789 → w740849
def w627530 : Prop :=
  w291650 → w244667 → w740849 → w650853 → w798085 → w041269 → BirationalData
def w266674 : Prop := v483322 → w556778
def w246640 : Prop := w291650 → w556778 → w798085 → BirationalData → w845276
def w823393 : Prop := w291650 → w041269 → w210387 → w452771 → NumRk10
def w550979 : Prop := v483322 → w798085 → w914032
def w492471 : Prop := w291650 → w845276 → NumRk10 → w213646 → w914032 → w452771 →
  w798085 → v861628 (· = 1)
def w145351 : Prop := w291650 → (w802908 → w041269) ∧ w798085 ∧ w452771
def w504554 : Prop := w291650 → submoduleMatrix.Core.w198181 → w210387 ∧ w650853

theorem w184462 (hGGIndepHspanHsize : v483322) (main : w266674) (lattice : submoduleMatrix.Core.w198181) (bGt : w291650)
    (w226454 : w802908) (integers : w145351) (w171289 : w504554) (wide : w020976)
    (w691511 : w389789) (algebra : w236609) (filter2 : w627530) (w729032 : w246640) (merge : w823393)
    (w215121 : w213646) (input : w550979) (w119037 : w492471) : w935471 := fun w166170 =>
  let ⟨w392772, bound, denominator⟩ := integers bGt
  let ⟨residue, short⟩ := w171289 bGt lattice
  w119037 bGt (w729032 bGt (main hGGIndepHspanHsize) bound
      (filter2 bGt (wide bGt w166170) (algebra hGGIndepHspanHsize w691511) short bound (w392772 w226454)))
    (merge bGt (w392772 w226454) residue denominator) w215121 (input hGGIndepHspanHsize bound) denominator bound

end Arithmetic.V.v801307
end
end

/- P.M82343 -/
section
noncomputable section
namespace Arithmetic.V.w618655
open AbcStatement NumberField Height MvPolynomial Module

def v732650 {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) : Prop :=
  (∀ i, aeval x (ρ i) = 0) ∧ (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 ∧
    (∀ s t, v s (.inl t) = if s = t then 1 else 0) ∧ ∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0

def w015344 {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Field F] (x : ι → F) (v : σ → ι → F) (I : σ → ι) : F :=
  (Matrix.of fun s t => v s (I t) / x (I t)).det

def w811703 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, BddDegA g (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), v732650 ρ x v →
      w536890 (e g) (x ∘ .inl) ∨ ∀ (a : InfinitePlace F → σ → σ ⊕ ν) (b : FinitePlace F → σ → σ ⊕ ν),
        (∀ w, w015344 x v (a w) ≠ 0) → (∀ w, w015344 x v (b w) ≠ 0) →
        w449595 (w015344 x v) (fun I s => x (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w302033 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ (F : Type) [Field F] [NumberField F] (x : Fin n → F), w536890 (e g) x ∨
    logHeight (Fin.cons 1 x : Fin (n + 1) → F) ≤ (1 + 1 / (g + 1) : ℝ) *
      (∑ᶠ (w : FinitePlace F) (_ : w (1 + ∑ i, x i) ≠ 1 ∨ ∃ i, w (x i) ≠ 1), MatrixLinearIndependentCondition.logNorm w) +
      C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w015560 (e K : ℕ → ℕ) : Prop :=
  ∀ g n : ℕ, n ≤ g → ∀ a : Fin (n + 1) → ℤ, ∑ i, a i = 0 → Finset.univ.gcd a = 1 →
    (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ BddDegA (e g) H ∧ eval (Fin.init a) H = 0) ∨
      ∀ i, |(a i : ℝ)| ≤ K g * (naturalRadical (∏ j, a j).natAbs : ℝ) ^ (1 + 1 / (g + 1) : ℝ)

def w134627 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g n N : ℕ) (Φ : MvPolynomial (Option (Fin n)) ℤ), n + 1 < N → Φ.IsHomogeneous N → BddDegA g Φ →
    (∀ x : Option (Fin n) → AlgebraicClosure ℚ, (∀ i, aeval x (pderiv i Φ) = 0) → x = 0) →
    ∀ (F : Type) [Field F] [NumberField F] (x : Option (Fin n) → F), aeval x Φ = 0 → aeval x (pderiv none Φ) ≠ 0 →
      (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧ BddDegA (e g) H ∧ aeval (x ∘ some) H = 0) ∨
        logHeight x ≤ C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w260337 (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop :=
  P.M + P.r ≤ g ∧ AlgebraicIndependent ℚ (P.x ∘ T) ∧ (∀ b, w854558 g (P.x ∘ T) (P.x b)) ∧ ∀ j, BddDegA g (P.g j)

def w855163 (g : ℕ) {P : Pair} {m k N : ℕ} {f : Fin N → P.K} (𝒞 : MatrixLinearIndependentCondition.v748001 P m k f) : Prop :=
  m + k + N + 𝒞.msLeVolume + 𝒞.algMapIff + 𝒞.den ≤ g ∧ (∀ t, BddDegA g (𝒞.s t) ∧ BddDegA g (𝒞.r t)) ∧
    (∀ t i a, BddDegA g (𝒞.c t i a)) ∧ ∀ t a l i, w913216 g P.x (𝒞.u t a l i)

def w368785 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K) (𝒞 : MatrixLinearIndependentCondition.v748001 P m k f)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K), w260337 g P T → w855163 g 𝒞 →
    (∀ i, BddDegA g (p i)) → (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), w440010 P.x y → w536890 (e g) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.w372658 y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end Arithmetic.V.w618655
end
end

/- P.M51912 -/
section
noncomputable section
namespace Arithmetic.V.w618655
open AbcStatement NumberField Height MvPolynomial Module
open Arithmetic.submoduleMatrix.Core (BinGauss)

def w333841 (G : ℕ → ℕ) : Prop := ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k →
  Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k → WittEvaluationBound d ι κ n s k (G k) (G k)

def w674945 (g : ℕ) {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ} (𝓜 : BinGauss γ s Φ B) : Prop :=
  s + Fintype.card γ + Fintype.card Φ + Fintype.card B ≤ g ∧ BddDegA g 𝓜.dl ∧ w596923 g 𝓜.W ∧
    (∀ f, w596923 g (𝓜.el f)) ∧ ∀ β, BddDegA g (𝓜.P β)

def w731413 (G : ℕ → ℕ) : Prop :=
  ∀ (γ Φ B : Type) [Fintype γ] [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ))
    (g : ℕ) (δ C : ℝ), 0 < s → w072041 𝓜 I → w233324 𝓜 I → w674945 g 𝓜 → 1 ≤ g * δ → C ≤ g →
    ∃ e ≤ G g, ∀ (d g' : ℕ) (r : ℝ), g + d ≤ g' → 1 ≤ g' * r → ∃ ρ : ℝ, 1 ≤ G g' * ρ ∧
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
        ∀ (J : ℝ) (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F), 1 + Real.log |(discr F : ℝ)| ≤ ρ * J →
          w094771 I c → (∀ g, ht (c g) ≤ ρ * J) → ht ϑ ≤ C * J → (∀ f, ht (v f) ≤ C * J) →
          w021680 c t 𝓜.dl ≠ 0 → w930919 c t ϑ 𝓜.W = 0 → (∀ f, w021680 c t 𝓜.dl * v f = w930919 c t ϑ (𝓜.el f)) →
          ∀ a b, δ * d * J ≤ w449595 (fun β => (v (𝓜.primrecGtUnpair2 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b →
            w739731 e (r * J) t

structure MvPIsLeft (σ : Type) : Type 1 where
  γ : Type
  [fintype : Fintype γ]
  U : Finset γ
  H : γ → MvPolynomial γ ℤ
  T : Finset σ
  R : σ → MvPolynomial (γ ⊕ σ) ℤ

instance {σ : Type} (P : MvPIsLeft σ) : Fintype P.γ := P.fintype

def MvPIsLeft.CardAbs {σ : Type} (S : MvPIsLeft σ) (g : ℕ) : Prop :=
  Fintype.card S.γ ≤ g ∧ (∀ j, BddDegA g (S.H j)) ∧ ∀ i, BddDegA g (S.R i)

def MvPIsLeft.RelativeAt {σ F : Type} [Fintype σ] [Field F] (S : MvPIsLeft σ) (c : S.γ → F) (t : σ → F) : Prop :=
  w991101 S.U S.H c ∧ w991101 S.T (fun i => (aeval (Sum.elim (fun j => C (c j)) X) (S.R i) : MvPolynomial σ F)) t

def MvPIsLeft.v456095 {σ F : Type} (S : MvPIsLeft σ) (c : S.γ → F) (t : σ → F) : S.U ⊕ S.T → F :=
  Sum.elim (fun j => c j) fun i => t i

def w899219 (g : ℕ) {σ ι F : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Field F] [NumberField F] (x : ι → F)
    (v : σ → ι → F) : Prop := ∃ (a : InfinitePlace F → σ → ι) (b : FinitePlace F → σ → ι),
  (∀ w, w015344 x v (a w) ≠ 0) ∧ (∀ w, w015344 x v (b w) ≠ 0) ∧
    (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) < w449595 (w015344 x v) (fun I s => x (I s)) a b

def w349687 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ)
    (S : MvPIsLeft σ), Fintype.card (σ ⊕ ν) ≤ g → (∀ i, BddDegA g (ρ i)) → S.CardAbs g →
    ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ), g + finrank ℚ F ≤ g' → 1 ≤ g' * r →
      ∀ (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F), v732650 ρ x v → S.RelativeAt c (x ∘ .inl) → w899219 g x v →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → (∀ j, G g' * ht (c j) ≤ ∑ l, ht (x l)) →
        w536890 (G g) (x ∘ .inl) ∨ w536890 (G g) (S.v456095 c (x ∘ .inl)) ∨
          w739731 (G g) (r * ∑ l, ht (x l)) fun i : S.T => x (.inl i)

def w634614 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (σ F : Type) [Fintype σ] [Field F] [NumberField F] (S : MvPIsLeft σ)
  (c : S.γ → F) (t : σ → F), Fintype.card σ ≤ g → S.CardAbs g → S.RelativeAt c t →
  (w536890 g (S.v456095 c t) → ∃ (S' : MvPIsLeft σ) (c' : S'.γ → F), S'.CardAbs (G g) ∧ S'.RelativeAt c' t ∧ (∀ j', ∃ j, c' j' = c j) ∧
    (S'.T.card < S.T.card ∨ S'.T = S.T ∧ S'.U.card < S.U.card)) ∧
  ∀ r : ℝ, (w739731 g r fun i : S.T => t i) → ∃ (S' : MvPIsLeft σ) (c' : S'.γ → F), S'.CardAbs (G g) ∧ S'.RelativeAt c' t ∧
    (∀ j', (∃ j, c' j' = c j) ∨ ht (c' j') ≤ r) ∧ S'.T.card < S.T.card

def w050735 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ),
    Fintype.card (σ ⊕ ν) ≤ g → (∀ i, BddDegA g (ρ i)) → ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F)
      (v : σ → σ ⊕ ν → F), v732650 ρ x v → w899219 g x v →
      G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) ≤ ∑ l, ht (x l) → w536890 (G g) (x ∘ .inl)

def w332159 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (F ι : Type) [Field F] [NumberField F] [Fintype ι] (w : ι → F) (x : F),
  w913216 g w x → ht x ≤ G g * (1 + ∑ l, ht (w l))

def w747220 (G : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), Fintype.card (σ ⊕ ν) ≤ g →
    (∀ i, BddDegA g (ρ i)) → v732650 ρ x v → (∀ v', v732650 ρ x v' → v' = v) ∧ (∀ s l, w913216 (G g) x (v s l)) ∧
      ∀ I, w913216 (G g) x (w015344 x v I)

def w300917 (G : ℕ → ℕ) (g d : ℕ) : ℕ := G (g + d)

def w902747 (G : ℕ → ℕ) : Prop := w811703 G (w300917 G) ∧ w313156.w299671 G (w300917 G) ∧ w302033 G (w300917 G) ∧
  w015560 G G ∧ w134627 G (w300917 G) ∧ w368785 G (w300917 G)

def w347205 (B blockSize : ℕ → ℕ) (k : ℕ) : ℕ :=
  (k + 2) ^ (k + 2) + ∑ j ∈ Finset.range (k + 1), (B (blockSize j) + 1) * (blockSize j + 1)

def w235124 (B blockSize : ℕ → ℕ) : ℕ → ℕ := jump^[7] (w347205 B blockSize)

def w563477 : Prop := ∀ B blockSize : ℕ → ℕ, IntegerControl B → BlockSizeCardCond blockSize →
  ValH (w347205 B blockSize) ∧ w333841 (w347205 B blockSize)
def w003633 : Prop := ∀ G G', Lift G G' → w332159 G'
def w448835 : Prop := ∀ G G', Lift G G' → w747220 G'
def w789465 : Prop := ∀ G G', Lift G G' → w634614 G'
def w588281 : Prop := ∀ G G', v383889 3 G G' → CardAbs.ColumnAxioms G'
def w015205 : Prop := ∀ G G', v383889 3 G G' → w333841 G → w731413 G'
def w971860 : Prop := ∀ G G', v383889 1 G G' → ChainValid G CardAbs.ColumnAxioms → ChainValid G w731413 → w349687 G'
def w863452 : Prop := ∀ G G', v383889 2 G G' → w634614 G → w349687 G → w050735 G'
def w329741 : Prop := ∀ G G', v383889 1 G G' → ChainValid G CardAbs.ColumnAxioms → ChainValid G w050735 → w902747 G'

theorem w317659 (bGt : w648276) (base : w563477) (next : w789465) (size : w588281) (gate : w015205)
    (step : w971860) (w691511 : w863452) (szpiroCount : w329741) {B blockSize : ℕ → ℕ}
    (w166170 : IntegerControl B) (pass : BlockSizeCardCond blockSize) : w902747 (w235124 B blockSize) := by
  obtain ⟨h₀, hc⟩ := base B blockSize w166170 pass
  unfold w235124
  generalize w347205 B blockSize = G at h₀ hc
  have up : ∀ i j, v383889 i G (jump^[i + j] G) := (bGt _ h₀).2.2.2.2.2.2.2.2.2.1
  have good : ∀ i, ValH (jump^[i] G) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact (bGt _ ih).2.2.1
  have mid : ∀ i j, v383889 j (jump^[i] G) (jump^[j + i] G) := fun i j =>
    ⟨good i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : w349687 (jump^[4] G) :=
    step _ _ (mid 3 1) (fun _ h => size _ _ ⟨h₀, h⟩) fun _ h => gate _ _ ⟨h₀, h⟩ hc
  have hn : w634614 (jump^[4] G) := next _ _ ((bGt _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ (up 1 3)).1
  exact szpiroCount _ _ (mid 6 1) (fun _ h => size _ _ ⟨h₀, fun b => ((up 3 3).2 b).trans (h b)⟩)
    fun _ h => w691511 _ _ ⟨good 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

def w881497 : Prop := w011933 → ∀ B blockSize : ℕ → ℕ, Computable B → Computable blockSize →
  w902747 (w235124 B blockSize) → Computable (w235124 B blockSize) ∧ w313156.w547078

def w826507 : Prop := ∀ e C, w368785 e C → w620450
def w921648 : Prop := ∀ e K, w015560 e K → w586998

end Arithmetic.V.w618655
end
end

/- P.M33114 -/
section
noncomputable section
namespace Arithmetic.V.v801307.w220312
open NumberField Module AbcStatement Height

variable {F : Type} [Field F] [NumberField F]

theorem w006171 (v : InfinitePlace F) (x : F) : Real.log (v x) ≤ logHeight₁ x := by
  classical
  rw [NumberField.logHeight₁_eq]
  have h0 : Real.log (v x) ≤ Real.posLog (v x) := by
    rw [Real.posLog_apply]; exact le_max_right _ _
  have h1 : Real.posLog (v x) ≤ v.mult * Real.posLog (v x) :=
    le_mul_of_one_le_left Real.posLog_nonneg InfinitePlace.one_le_mult
  have h2 : (v.mult : ℝ) * Real.posLog (v x) ≤ ∑ v' : InfinitePlace F, v'.mult * Real.posLog (v' x) :=
    Finset.single_le_sum (f := fun v' : InfinitePlace F => (v'.mult : ℝ) * Real.posLog (v' x))
      (fun v' _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (Finset.mem_univ v)
  have h3 : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w x) := finsum_nonneg fun _ => Real.posLog_nonneg
  linarith

theorem w988072 (v : InfinitePlace F) (x : F) : v x ≤ Real.exp (finrank ℚ F * ht x) := by
  have hd : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := F)).ne'
  have he : (finrank ℚ F : ℝ) * ht x = logHeight₁ x := by
    unfold ht; field_simp
  rw [he]
  rcases (apply_nonneg v x).eq_or_lt with h | h
  · rw [← h]; exact (Real.exp_pos _).le
  · calc v x = Real.exp (Real.log (v x)) := (Real.exp_log h).symm
      _ ≤ _ := Real.exp_le_exp.mpr (w006171 v x)

theorem w031844 (v : InfinitePlace F) (x : F) : v x⁻¹ ≤ Real.exp (finrank ℚ F * ht x) := by
  have h : ht x⁻¹ = ht x := by unfold ht; rw [logHeight₁_inv]
  simpa [h] using w988072 v x⁻¹

theorem w581009 {ι : Type} [Finite ι] (x : ι → F) (hx : ∀ i, x i ≠ 0) :
    ∃ S : Finset (FinitePlace F), ∀ w ∉ S, ∀ i, w (x i) = 1 := by
  have hfin : (⋃ i, Function.mulSupport fun w : FinitePlace F => w (x i)).Finite :=
    Set.finite_iUnion fun i => FinitePlace.hasFiniteMulSupport (hx i)
  refine ⟨hfin.toFinset, fun w hw i => ?_⟩
  by_contra h
  exact hw (hfin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨i, h⟩))

theorem w641599 {x : F} (hx : x ≠ 0) (S : Finset (FinitePlace F)) (hS : ∀ w ∉ S, w x = 1) :
    ∑ v : InfinitePlace F, v.mult * Real.log (v x) + ∑ w ∈ S, Real.log (w x) = 0 := by
  have h := NumberField.prod_abs_eq_one hx
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) (fun w hw => by
      by_contra h'; exact hw (hS w h'))] at h
  have hpi : ∀ v : InfinitePlace F, 0 < v x := fun v => InfinitePlace.pos_iff.mpr hx
  have hpf : ∀ w : FinitePlace F, 0 < w x := fun w => FinitePlace.pos_iff.mpr hx
  have h' := congrArg Real.log h
  rw [Real.log_one, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun v _ => pow_ne_zero _ (hpi v).ne')
    (Finset.prod_ne_zero_iff.mpr fun w _ => (hpf w).ne'),
    Real.log_prod (fun v _ => pow_ne_zero _ (hpi v).ne'), Real.log_prod (fun w _ => (hpf w).ne')] at h'
  simpa [Real.log_pow] using h'

theorem w038942 (w : FinitePlace F) (x : 𝓞 F) : w (x : F) ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one (K := F) (v := FinitePlace.maximalIdeal w) x

theorem w757398 {ι : Type} [Finite ι] (x : ι → 𝓞 F) (i₀ : ι) (h₀ : x i₀ ≠ 0)
    (S : Finset (FinitePlace F)) (hS : ∀ w ∉ S, w (x i₀ : F) = 1) :
    Real.log (Ideal.absNorm (Ideal.span (Set.range x))) = - ∑ w ∈ S, Real.log (⨆ i, w (x i : F)) := by
  have : Nonempty ι := ⟨i₀⟩
  have hx : x ≠ 0 := fun h => h₀ (by simp [h])
  have h := NumberField.absNorm_mul_finprod_finitePlace_eq_one hx
  have w735537 : ∀ w : FinitePlace F, w (x i₀ : F) ≤ ⨆ i, w (x i : F) := fun w =>
    le_ciSup (f := fun i => w (x i : F)) (Set.finite_range fun i => w (x i : F)).bddAbove i₀
  have w872998 : ∀ w : FinitePlace F, (⨆ i, w (x i : F)) ≤ 1 := fun w =>
    ciSup_le fun i => w038942 w (x i)
  have w356853 : ∀ w : FinitePlace F, 0 < ⨆ i, w (x i : F) := fun w =>
    lt_of_lt_of_le (FinitePlace.pos_iff.mpr (by exact_mod_cast h₀)) (w735537 w)
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := S) (fun w hw => by
      by_contra h'
      have h1 := w735537 w
      rw [hS w h'] at h1
      exact hw (le_antisymm (w872998 w) h1))] at h
  have hN : (Ideal.absNorm (Ideal.span (Set.range x)) : ℝ) = (∏ w ∈ S, ⨆ i, w (x i : F))⁻¹ :=
    eq_inv_of_mul_eq_one_left h
  rw [hN, Real.log_inv, Real.log_prod (fun w _ => (w356853 w).ne')]

theorem w901879 {R ι : Type} [CommRing R] (a b : R) (u v : ι → R)
    (h : ∀ j, a * u j = b * v j) :
    Ideal.span {a} * Ideal.span (Set.range u) = Ideal.span {b} * Ideal.span (Set.range v) := by
  rw [Ideal.span_mul_span', Ideal.span_mul_span']
  congr 1
  ext r
  simp only [Set.mem_mul, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro ⟨_, rfl, _, ⟨j, rfl⟩, rfl⟩; exact ⟨b, rfl, v j, ⟨j, rfl⟩, (h j).symm⟩
  · rintro ⟨_, rfl, _, ⟨j, rfl⟩, rfl⟩; exact ⟨a, rfl, u j, ⟨j, rfl⟩, h j⟩

end Arithmetic.V.v801307.w220312
end
end

/- P.M18985 -/
section
noncomputable section
namespace Arithmetic.V.v756704
open APF APF.PPM.WCP NumberField Module AbcStatement Height
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Arithmetic.submoduleMatrix.SubgroupCoreConditionCondition (w875186)

structure v943885 (Φ B : Type) (s : ℕ) where
  frame : B
  top : Φ
  side : Bool
  e : Fin s → ℤ
  ε : ℕ
  N : ℕ

abbrev TowerConstsAux (Φ : Type) (s : ℕ) : Type := Option Φ ⊕ Option (Fin s) ⊕ Fin s

namespace v943885
variable {γ Φ B : Type} {s : ℕ} (𝓜 : BinGauss γ s Φ B) (κ : v943885 Φ B s)

def tower {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : TowerConstsAux Φ s → S :=
  Sum.elim (fun o => o.elim 1 v * v (𝓜.inv κ.top))
    (Sum.elim (fun o => o.elim (u κ.side : S) fun i => v (𝓜.fr κ.frame i) * (u κ.side ^ (-κ.e i) : Sˣ))
      fun i => v (𝓜.inv (𝓜.fr κ.frame i)) * (u κ.side ^ (κ.e i + κ.ε) : Sˣ))

def mvP4 (l D : ℕ) {S : Type} [CommRing S] (v : Φ → S) (u : Bool → Sˣ) : S :=
  v (𝓜.primrecGtUnpair2 κ.frame) ^ l * v κ.top ^ D * ((u κ.side)⁻¹ ^ κ.N : Sˣ)

def NatAbsMin (l c W A : ℕ) : Prop := (∀ i, (κ.e i).natAbs ≤ A) ∧
  ((κ.e = 0 ∧ κ.ε = 0 ∧ κ.N = 0) ∨ (κ.e ≠ 0 ∧ κ.ε = 0 ∧ κ.N = min (l + c + ∑ i, (κ.e i).natAbs) W) ∨
    (κ.ε = 1 ∧ κ.N = W))

def FpDual (l D : ℕ) (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (ResGeo.PFC p))
    (Q : psIdl (ResGeo.PFC p) fun _ : Fin s => n) (R : psIdl (ResGeo.PFC p) fun _ : TowerConstsAux Φ s => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (ResGeo.PFC p) S] (T : Pt p (Fin s) S) (Θ : WittVector p S) (v : Pt p Φ S)
    (u : Bool → (WittVector p S)ˣ), let c' := fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g)
    IsUnit (w021680 c' T 𝓜.dl) → w930919 c' T Θ 𝓜.W = 0 →
    (∀ f, w021680 c' T 𝓜.dl * v f = w930919 c' T Θ (𝓜.el f)) →
    ev (ResGeo.PFC p) _ T Q =
      (κ.mvP4 𝓜 l D v u).coeff 0 ^ p ^ (n - 1) * ev (ResGeo.PFC p) _ (κ.tower 𝓜 v u) R
end v943885

def w517946 {γ Φ B Λ 𝒜 : Type} {s g ρ : ℕ} [CommRing Λ] [CommRing 𝒜] [Algebra Λ 𝒜] (𝓜 : BinGauss γ s Φ B) (c : γ → Λ)
    (M : w875186 Λ 𝒜 s g ρ Φ B) : Prop :=
  M.fr = 𝓜.fr ∧ M.root = 𝓜.root ∧ (∀ β, M.exMatTr β = M.gen (𝓜.primrecGtUnpair2 β)) ∧
    ∀ (S : Type) [CommRing S] (τ : Λ →+* S) (T : Fin s → S) (Θ : S) (v : Φ → S),
      IsUnit (w021680 (τ ∘ c) T 𝓜.dl) → w930919 (τ ∘ c) T Θ 𝓜.W = 0 →
      (∀ f, w021680 (τ ∘ c) T 𝓜.dl * v f = w930919 (τ ∘ c) T Θ (𝓜.el f)) →
      ∃ χ : 𝒜 →+* S, (∀ a, χ (algebraMap Λ 𝒜 a) = τ a) ∧ ∀ f, χ (M.gen f) = v f

def w138618 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B),
  ∃ g ρ : ℕ, ∀ I : Ideal (MvPolynomial γ ℤ), w072041 𝓜 I → ∀ (Λ : Type) [CommRing Λ] (c : γ → Λ), w094771 I c →
    ∃ (𝒜 : Type) (_ : CommRing 𝒜) (_ : Algebra Λ 𝒜) (M : w875186 Λ 𝒜 s g ρ Φ B), w517946 𝓜 c M

def w664717 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] (s : ℕ) (𝓜 : BinGauss γ s Φ B) (I : Ideal (MvPolynomial γ ℤ)),
  w072041 𝓜 I → ∀ (p : ℕ) [Fact p.Prime] (c : γ → WittVector p (ResGeo.PFC p)), w094771 I c →
  ∀ (𝒜 : Type) [CommRing 𝒜] [Algebra (WittVector p (ResGeo.PFC p)) 𝒜] (g ρ : ℕ)
    (M : w875186 (WittVector p (ResGeo.PFC p)) 𝒜 s g ρ Φ B), w517946 𝓜 c M →
  ∀ (l m D k : ℕ) (Q : psIdl (ResGeo.PFC p) fun _ : Fin s => m + 1) (κ : v943885 Φ B s),
    M.w615009 p (ResGeo.PFC p) (RingHom.id _) l m (D * p ^ m) (k * p ^ m) Q κ.frame κ.e κ.ε (κ.N * p ^ m) →
    ∃ R, R ∈ smDep p _ _ 1 (D + k : ℕ) ∧ κ.FpDual 𝓜 l D p (m + 1) c Q R

def w641554 : Prop := ∀ (γ Φ B : Type) (s : ℕ) (𝓜 : BinGauss γ s Φ B) (φ : Type) [Fintype φ] (κ : φ → v943885 Φ B s)
  (l D : ℕ), ∃ 𝒜 : v748001 γ (Fin s ⊕ Bool) (TowerConstsAux Φ s) φ,
    (∀ I, w072041 𝓜 I → 𝒜.v961944 I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (ResGeo.PFC p)) (f : φ) Q R,
      (κ f).FpDual 𝓜 l D p n c Q R → 𝒜.FpDual p n c f Q R) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
      w021680 c t 𝓜.dl ≠ 0 → w930919 c t ϑ 𝓜.W = 0 → (∀ f, w021680 c t 𝓜.dl * v f = w930919 c t ϑ (𝓜.el f)) →
      let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
      w021680 c x 𝒜.D ≠ 0 ∧ w930919 c x ϑ 𝒜.W = 0 ∧
        (∀ f i, w930919 c x ϑ (𝒜.z f i) / w021680 c x 𝒜.D = (κ f).tower 𝓜 v u i) ∧
        ∀ f, w930919 c x ϑ (𝒜.β f) / w021680 c x 𝒜.D = (κ f).mvP4 𝓜 l D v u

def w711889 : Prop := ∀ (Φ B : Type) [Fintype Φ] [Fintype B] (s l c W A : ℕ),
  {κ : v943885 Φ B s | κ.NatAbsMin l c W A}.Finite

def w124178 : Prop := ∀ (F : Type) [Field F] [NumberField F] (Φ : Type) [Fintype Φ] (v : Φ → F)
  (a : InfinitePlace F → Φ) (b : FinitePlace F → Φ),
  (Function.support fun w : FinitePlace F => Real.posLog (w (v (b w)))).Finite ∧
    ∑ w : InfinitePlace F, w.mult * Real.posLog (w (v (a w))) + ∑ᶠ w : FinitePlace F, Real.posLog (w (v (b w))) ≤
      ∑ f, logHeight₁ (v f)

def w839990 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F),
  2 ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧
    ∀ x : F, x ≠ 0 → ∃ e : ℤ, w x = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ (-e)

def w182898 : Prop := ∀ (F : Type) [Field F] [NumberField F], ∃ q : FinitePlace F → ℕ,
  (∀ w, (q w).Prime ∧ q w ≤ Ideal.absNorm w.maximalIdeal.asIdeal ∧ w (q w : F) ≤ (q w : ℝ)⁻¹ ∧
    (∀ q' : ℕ, q'.Prime → q' ≠ q w → w (q' : F) = 1) ∧
    (¬ (q w : ℤ) ∣ discr F → w (q w : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹)) ∧
  ∀ (m : ℕ) (S : Finset (FinitePlace F)), m ≠ 0 → ∑ w ∈ S, -Real.log (w (m : F)) ≤ finrank ℚ F * Real.log m

def w970938 : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : FinitePlace F → ℝ) (A : ℕ), 0 < A →
  (Function.support n).Finite → (∀ w, n w = 0 ∨ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ n w) →
  ∃ (u : ℕ) (S : Finset (FinitePlace F)), u ≠ 0 ∧ Real.log u ≤ 2 * ∑ᶠ w, n w ∧
    (∀ w ∈ S, w (u : F) < 1 ∧ n w ≤ A * -Real.log (w (u : F))) ∧
    (∀ w ∉ S, n w = 0 ∨ w (u : F) = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹ ∧
      n w ≤ A * Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ∧
    ∑ w ∈ S, -Real.log (w (u : F)) ≤ finrank ℚ F * (2 * (∑ᶠ w, n w) / A + Real.log |(discr F : ℝ)|)

def w486023 : Prop := ∀ (γ Φ B : Type) (s : ℕ) (𝓜 : BinGauss γ s Φ B) (l D c W A : ℕ) (F : Type) [Field F]
  (w : AbsoluteValue F ℝ) (v : Φ → F) (u : Bool → Fˣ) (β : B) (f : Φ) (j : Bool), (∀ g, v g * v (𝓜.inv g) = 1) →
  (∀ g, w (v g) ≤ w (v f)) → w (u j : F) ≤ 1 →
  (w (u j : F) < 1 → Real.log (w (v f)) ≤ A * -Real.log (w (u j : F)) → ∃ κ : v943885 Φ B s, κ.NatAbsMin l c W A ∧
    (∀ i, w (κ.tower 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.mvP4 𝓜 l D v u)) ≤
      l * Real.log (w (v (𝓜.primrecGtUnpair2 β))) + D * Real.log (w (v f)) + W * -Real.log (w (u j : F))) ∧
  ((∀ i, w (v (𝓜.fr β i)) = 1) → ∃ κ : v943885 Φ B s, κ.NatAbsMin l c W A ∧ (∀ i, w (κ.tower 𝓜 v u i) ≤ 1) ∧
    Real.log (w (κ.mvP4 𝓜 l D v u)) = l * Real.log (w (v (𝓜.primrecGtUnpair2 β))) + D * Real.log (w (v f))) ∧
  (w (u j : F) < 1 → Real.log (w (v f)) ≤ A * -Real.log (w (u j : F)) →
    (∀ i, ∃ e : ℤ, w (v (𝓜.fr β i)) = w (u j : F) ^ e) → ∃ κ : v943885 Φ B s, κ.NatAbsMin l c W A ∧
    (∀ i, w (κ.tower 𝓜 v u i) ≤ 1) ∧ Real.log (w (κ.mvP4 𝓜 l D v u)) ≤
      l * (Real.log (w (v (𝓜.primrecGtUnpair2 β))) + -Real.log (w (u j : F))) + (D + c + s) * Real.log (w (v f)))

def w037438 : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ), m ≠ 0 →
  ht (m : F) ≤ Real.log m ∧ ht (m : F)⁻¹ ≤ Real.log m

def w915604 : Prop := ∀ (γ Φ B : Type) [Fintype Φ] [Fintype B] (s : ℕ) (𝓜 : BinGauss γ s Φ B) (l D c W A : ℕ), 0 < A →
  ∀ (F : Type) [Field F] [NumberField F] (v : Φ → F) (a : InfinitePlace F → B) (b : FinitePlace F → B),
    (∀ g, v g * v (𝓜.inv g) = 1) →
    ∃ (u : Bool → Fˣ) (a' : InfinitePlace F → v943885 Φ B s) (b' : FinitePlace F → v943885 Φ B s),
      (∀ j, ht (u j : F) ≤ 2 * ∑ f, logHeight₁ (v f) + 1) ∧
      (∀ w, (a' w).NatAbsMin l c W A ∧ ∀ i, w ((a' w).tower 𝓜 v u i) ≤ 1) ∧
      (∀ w, (b' w).NatAbsMin l c W A ∧ ∀ i, w ((b' w).tower 𝓜 v u i) ≤ 1) ∧
      l * w449595 (fun β => (v (𝓜.primrecGtUnpair2 β))⁻¹) (fun β i => v (𝓜.fr β i)) a b - (D + c + s) * ∑ f, logHeight₁ (v f) -
        W * finrank ℚ F * (3 * (∑ f, logHeight₁ (v f)) / A + (1 + Real.log |(discr F : ℝ)|)) ≤
        w136331 (fun κ : v943885 Φ B s => κ.mvP4 𝓜 l D v u) a' b'

def w391917 : Prop := w182898 → w970938

def w458346 : Prop :=
  w124178 → w839990 → w970938 → w486023 → w037438 → w915604

end Arithmetic.V.v756704
end
end

/- P.M77135 -/
section
noncomputable section
namespace Arithmetic.V.w972680
open MvPolynomial
open Arithmetic.submoduleMatrix.Core (BinGauss)

def v064536 {γ K : Type} [CommRing K] (c : γ → K) : Ideal (MvPolynomial γ ℤ) :=
  RingHom.ker (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] K)

def w159130 {γ ι Φ S : Type} (c : γ → S) (x : ι → S) (Θ : S) (v : Φ → S) : (γ ⊕ ι) ⊕ Option Φ → S :=
  Sum.elim (Sum.elim c x) fun o => o.elim Θ v

def v896987 {γ ι K : Type} [CommRing K] (c : γ → K) (x : ι → K) (ϑ : K)
    (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : Prop :=
  ∀ a, a.degree < W.degree → w930919 c x ϑ a = 0 → ∀ k, w021680 c x (a.coeff k) = 0

def v359278 {γ Φ B S : Type} [CommRing S] {s : ℕ} (𝓜 : BinGauss γ s Φ B) (e : Φ) (c : γ → S) (T : Fin s → S) (Θ : S)
    (v : Φ → S) : Prop :=
  v e * w930919 c T Θ (Polynomial.derivative 𝓜.W) = 1 ∧ (∀ f, v f * v (𝓜.inv f) = 1) ∧
    (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.primrecGtUnpair2 𝓜.root) = ∏ i, T i ∧
    ∀ β ≠ 𝓜.root, w021680 c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * w021680 c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
      v (𝓜.u' β) * w021680 c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
      v (𝓜.primrecGtUnpair2 β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.primrecGtUnpair2 (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))

def w374794 : Prop := ∀ (X : v386368) (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) →
    FiniteDimensional (IntermediateField.adjoin ℚ (Set.range (Sum.elim c X.T))) X.K

def w652816 : Prop := ∀ (K : Type) [Field K] [CharZero K] (γ ι : Type) (c : γ → K) (x : ι → K),
  FiniteDimensional (IntermediateField.adjoin ℚ (Set.range (Sum.elim c x))) K →
    ∃ (ϑ : K) (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), W.Monic ∧ w930919 c x ϑ W = 0 ∧
      w930919 c x ϑ (Polynomial.derivative W) ≠ 0 ∧ v896987 c x ϑ W ∧
      ∀ y : K, ∃ q a, w021680 c x q ≠ 0 ∧ w021680 c x q * y = w930919 c x ϑ a

def w556898 : Prop := ∀ (K : Type) [Field K] [CharZero K] (κ : IntermediateField ℚ K) (γ ι : Type) (c : γ → K)
  (x : ι → K), (∀ g, c g ∈ κ) → AlgebraicIndependent κ x → ∀ (S : Type) [CommRing S] (c' : γ → S) (x' : ι → S),
    w094771 (v064536 c) c' → ∀ f, w021680 c x f = 0 → w021680 c' x' f = 0

def w123252 : Prop := ∀ (K S γ ι Φ : Type) [CommRing K] [CommRing S] (dl : MvPolynomial (γ ⊕ ι) ℤ)
  (W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (el : Φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) (c : γ → K) (x : ι → K)
  (ϑ : K) (v : Φ → K) (c' : γ → S) (x' : ι → S) (Θ : S) (v' : Φ → S), W.Monic → v896987 c x ϑ W →
  w930919 c x ϑ W = 0 → (∀ f, w021680 c x dl * v f = w930919 c x ϑ (el f)) →
  (∀ f, w021680 c x f = 0 → w021680 c' x' f = 0) → IsUnit (w021680 c' x' dl) → w930919 c' x' Θ W = 0 →
  (∀ f, w021680 c' x' dl * v' f = w930919 c' x' Θ (el f)) →
    w094771 (v064536 (w159130 c x ϑ v)) (w159130 c' x' Θ v')

def w427214 : Prop := ∀ (K S γ Φ B : Type) [CommRing K] [CommRing S] (s : ℕ) (𝓜 : BinGauss γ s Φ B) (e : Φ)
  (c : γ → K) (T : Fin s → K) (ϑ : K) (v : Φ → K) (c' : γ → S) (T' : Fin s → S) (Θ : S) (v' : Φ → S),
  w094771 (v064536 (w159130 c T ϑ v)) (w159130 c' T' Θ v') → v359278 𝓜 e c T ϑ v →
    v359278 𝓜 e c' T' Θ v'

def w178122 : Prop := ∀ (κ K τ : Type) [Field κ] [CharZero κ] [Field K] [Algebra κ K] (x : τ → K),
  ¬ AlgebraicIndependent κ x → ∃ P : MvPolynomial τ κ, aeval x P = 0 ∧ ∃ i, aeval x (pderiv i P) ≠ 0

def w132100 : Prop := ∀ (K : Type) [Field K] [CharZero K] (γ τ : Type) (c : γ → K)
  (P : MvPolynomial τ (IntermediateField.adjoin ℚ (Set.range c))), ∃ (q : K) (P' : MvPolynomial (γ ⊕ τ) ℤ), q ≠ 0 ∧
    ∀ x : τ → K, w021680 c x P' = q * aeval x P ∧ ∀ i, w021680 c x (pderiv (.inr i) P') = q * aeval x (pderiv i P)

def w742051 : Prop := ∀ (X : v386368) (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → ∀ (η η' : Fin X.s → X.K) (i₀ : Fin X.s),
    w693344 X.D η ≠ 0 → w693344 X.D η' ≠ 0 → (∀ i ≠ i₀, η' i = η i) → ∃ P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ,
      w021680 c (fun o => o.elim (η' i₀) η) P = 0 ∧
      w021680 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) ≠ 0 ∧
      w021680 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P) ≠ 0 ∧
      w693344 X.D η' * η' i₀ * w021680 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) =
        -(w693344 X.D η * η i₀ * w021680 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P))

def w573061 : Prop := ∀ (K : Type) [Field K] (s : ℕ) (M N : Matrix (Fin s) (Fin s) K), M.det ≠ 0 → N.det ≠ 0 →
  ∃ π : Equiv.Perm (Fin s), ∀ k : ℕ, (Matrix.of fun a i : Fin s => if (i : ℕ) < k then M a (π i) else N a i).det ≠ 0

def w591980 : Prop := ∀ (X : v386368), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, w693344 X.D (ξ β) ≠ 0) → ∃ (B' : Type) (_ : Fintype B') (η : B' → Fin X.s → X.K) (root : B') (par : B' → B')
    (rk : B' → ℕ) (pos : B' → Fin X.s), η root = X.T ∧ w693344 X.D X.T * ∏ i, X.T i = 1 ∧
      (∀ β, w693344 X.D (η β) ≠ 0 ∧ (∀ i, η β i ≠ 0) ∧ rk β ≤ X.s) ∧ rk root = 0 ∧
      (∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, η (par β) i = η β i) ∧
      ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), η β' = ξ β ∘ π

def HasBinModel : Prop := ∀ (X : v386368), 0 < X.s → ∀ (γ : Type) (c : γ → X.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
    (∀ β, w693344 X.D (ξ β) ≠ 0) → ∃ (Φ B' : Type) (_ : Fintype Φ) (_ : Fintype B') (𝓜 : BinGauss γ X.s Φ B') (ϑ : X.K)
      (v : Φ → X.K), w072041 𝓜 (v064536 c) ∧ w233324 𝓜 (v064536 c) ∧
        w021680 c X.T 𝓜.dl ≠ 0 ∧ w930919 c X.T ϑ 𝓜.W = 0 ∧
        (∀ f, w021680 c X.T 𝓜.dl * v f = w930919 c X.T ϑ (𝓜.el f)) ∧
        (∀ β', v (𝓜.primrecGtUnpair2 β') * w693344 X.D (v ∘ 𝓜.fr β') = 1) ∧
        ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), v ∘ 𝓜.fr β' = ξ β ∘ π

def w660794 : Prop := w178122 → w132100 → w742051

def w027675 : Prop := w573061 → w591980

def w029952 : Prop := w374794 → w652816 → w556898 → w123252 →
  w427214 → w742051 → w591980 → HasBinModel

def w008195 : Prop := HasBinModel → w282951

theorem w099840 (finite : w374794) (generator : w652816) (free : w556898)
    (cover : w123252) (identities : w427214) (separable : w178122)
    (integral : w132100) (w046266 : w573061) (exchange : w660794) (tree : w027675)
    (model : w029952) (gate : w008195) : w282951 :=
  gate (model finite generator free cover identities (exchange separable integral) (tree w046266))

end Arithmetic.V.w972680
end
end

/- P.M41776 -/
section
noncomputable section
namespace Arithmetic.V.CharZeroH
open NumberField Height Module AbcStatement MvPolynomial

structure v249888 (P : Pair) : Type 1 where
  B : Type
  [fintype : Fintype B]
  u : B → Fin P.n → P.K
  ne_zero : ∀ β i, u β i ≠ 0
  w258796 : ∀ β, P.w965591 (u β) ≠ 0

instance {Q : Pair} (P : v249888 Q) : Fintype P.B := P.fintype

def evalIff (P : Pair) {F : Type} [Field F] [NumberField F] (z : PtA P.K F) : ℝ :=
  logHeight (fun i => z.val (P.x i)) / finrank ℚ F

def w793808 {γ σ L : Type} [CommRing L] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (h : MvPolynomial (γ ⊕ σ) ℤ)
    (c : γ → L) (v : σ → L) : Prop :=
  (∀ f ∈ I, aeval (Sum.elim c v) f = 0) ∧ aeval (Sum.elim c v) h ≠ 0

def w387040 {γ σ : Type} (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (h : MvPolynomial (γ ⊕ σ) ℤ) (s : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [CharZero L] (c : γ → L) (v : σ → L), w793808 I h c v →
    ∀ T : Fin s → σ, ¬ AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range c)) (v ∘ T)

def w685947 {γ σ K : Type} [CommRing K] (I : Ideal (MvPolynomial (γ ⊕ σ) ℤ)) (e : σ → K) : Prop :=
  ∀ f : MvPolynomial σ ℤ, rename Sum.inr f ∈ I ↔ aeval e f = 0

namespace v249888
variable {P : Pair} (𝒰 : v249888 P)

abbrev v185394 : Type := Fin (P.M + 1) ⊕ (𝒰.B × Fin P.n) ⊕ 𝒰.B

def gen : 𝒰.v185394 → P.K := Sum.elim P.x (Sum.elim (fun q => 𝒰.u q.1 q.2) fun β => P.w965591 (𝒰.u β))

def w899219 (ε ρ : ℝ) {F : Type} [Field F] [NumberField F] (z : PtA P.K F) : Prop :=
  1 + Real.log |(discr F : ℝ)| ≤ ρ * evalIff P z ∧ ∃ a b, ε * logHeight (fun i => z.val (P.x i)) <
    w449595 (fun β => z.val (P.w965591 (𝒰.u β))) (fun β i => z.val (𝒰.u β i)) a b

def w637907 (𝒟 : Set ℕ) (ε : ℝ) {γ : Type} (I : Ideal (MvPolynomial (γ ⊕ 𝒰.v185394) ℤ))
    (h : MvPolynomial (γ ⊕ 𝒰.v185394) ℤ) : Prop :=
  ∃ G : Finset P.K, ∀ d ∈ 𝒟, ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ (z : PtA P.K F) (c : γ → F), (∀ g ∈ G, g ∈ z.A) → (∀ j, ht (c j) ≤ ρ * evalIff P z) →
      w793808 I h c (fun i => z.val (𝒰.gen i)) → ¬ 𝒰.w899219 ε ρ z

def w456945 (𝒟 : Set ℕ) (ε : ℝ) (s : ℕ) : Prop :=
  ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.v185394) ℤ)) (h : MvPolynomial (γ ⊕ 𝒰.v185394) ℤ),
    w387040 I h s → 𝒰.w637907 𝒟 ε I h
end v249888

def w260402 : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ : Type) [Fintype τ] (y : τ → K) (E : Finset K),
  (∀ f ∈ E, f ∈ IntermediateField.adjoin ℚ (Set.range y)) → ∃ (G : Finset K) (C : ℝ), 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : PtA K F), (∀ g ∈ G, g ∈ z.A) →
      ∀ f ∈ E, ht (z.val f) ≤ C * (1 + ∑ i, ht (z.val (y i)))

def w402889 : Prop := ∀ (F : Type) [Field F] [NumberField F] (M : ℕ) (y : Fin (M + 1) → F), y 0 = 1 →
  ∀ i, logHeight₁ (y i) ≤ logHeight y

def w472291 : Prop := ∀ (F B τ : Type) [Field F] [NumberField F] [Fintype B] (j : B → F) (u : B → τ → F)
  (a : InfinitePlace F → B) (b : FinitePlace F → B), w449595 j u a b ≤ ∑ β, logHeight₁ (j β)

def w639977 : Prop := ∀ (F B B' τ τ' η : Type) [Field F] [NumberField F] [Finite B] [Finite B'] [Finite τ]
  [Fintype η] (j : B → F) (u : B → τ → F) (j' : B' → F) (u' : B' → τ' → F) (y : η → F) (ψ : F) (N : ℕ),
  ψ ≠ 0 → (∀ β, j β ≠ 0) → (∀ β i, u β i ≠ 0) →
  (∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ k, w (y k) ≤ μ) → ∀ β, ∃ β', (∀ i', ∃ i, u' β' i' = u β i) ∧
    w (ψ * j β) ≤ N * μ * w (j' β') ∧ (IsNonarchimedean w → w (ψ * j β) ≤ μ * w (j' β'))) →
  ∀ a b, ∃ a' b', w449595 j u a b ≤ w449595 j' u' a' b' + finrank ℚ F * (N + ∑ k, ht (y k))

def w543407 : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ : Type) (v : τ → K),
  IntermediateField.adjoin ℚ (Set.range v) = ⊤ → ∀ G : Finset K, ∃ h : MvPolynomial τ ℤ, aeval v h ≠ 0 ∧
    ∀ (F : Type) [Field F] (v' : τ → F), (∀ f : MvPolynomial τ ℤ, aeval v f = 0 → aeval v' f = 0) → aeval v' h ≠ 0 →
      ∃ z : PtA K F, (∀ g ∈ G, g ∈ z.A) ∧ ∀ i, z.val (v i) = v' i

def w164730 : Prop := ∀ (K : Type) [Field K] [CharZero K] (τ τ' : Type) [Finite τ] (v : τ → K) (T : τ' → τ),
  (∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (v ∘ T))) (v i)) →
    ∃ h : MvPolynomial τ ℤ, aeval v h ≠ 0 ∧ ∀ (L : Type) [Field L] [CharZero L] (v' : τ → L),
      (∀ f : MvPolynomial τ ℤ, aeval v f = 0 → aeval v' f = 0) → aeval v' h ≠ 0 →
        ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (v' ∘ T))) (v' i)

def w276880 : Prop := ∀ (κ L : Type) [Field κ] [Field L] [Algebra κ L] (s : ℕ) (t y : Fin s → L),
  ¬ AlgebraicIndependent κ t → (∀ i, IsAlgebraic (IntermediateField.adjoin κ (Set.range t)) (y i)) →
    ¬ AlgebraicIndependent κ y

def w700617 : Prop := ∀ (K₀ : Type) [Field K₀] [CharZero K₀] (γ σ : Type) [Finite γ] [Finite σ] (e : σ → K₀),
  IntermediateField.adjoin ℚ (Set.range e) = ⊤ → ∀ I : Ideal (MvPolynomial (γ ⊕ σ) ℤ), I.IsPrime → w685947 I e →
    ∃ (X : v386368) (c : γ → X.K) (ι : K₀ →+* X.K) (T : Fin X.s → σ),
      X.κ = IntermediateField.adjoin ℚ (Set.range c) ∧ X.T = ι ∘ e ∘ T ∧
      IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ e))) = ⊤ ∧
      ∀ f, aeval (Sum.elim c (ι ∘ e)) f = 0 ↔ f ∈ I

def w228603 (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (𝒰 : v249888 P), ∀ ε > (0 : ℝ), ∀ (γ : Type) [Fintype γ]
  (X : v386368) (c : γ → X.K) (ι : P.K →+* X.K) (T₀ : Fin X.s → P.K),
  X.κ = IntermediateField.adjoin ℚ (Set.range c) → X.T = ι ∘ T₀ →
  IntermediateField.adjoin ℚ (Set.range (Sum.elim c (ι ∘ 𝒰.gen))) = ⊤ →
    ∃ (G₀ : Finset P.K) (G : Finset X.K) (e : ℕ), ∀ d ∈ 𝒟, ∀ η > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ (z₀ : PtA P.K F) (z : PtA X.K F),
        (∀ g ∈ G₀, g ∈ z₀.A) → (∀ g ∈ G, g ∈ z.A) → (∀ i, z.val (ι (𝒰.gen i)) = z₀.val (𝒰.gen i)) →
        (∀ j, ht (z.val (c j)) ≤ ρ * evalIff P z₀) → 𝒰.w899219 ε ρ z₀ →
          ∃ H : MvPolynomial (Fin X.s) F, H ≠ 0 ∧ H.totalDegree ≤ e ∧ (∀ α, ht (H.coeff α) ≤ η * evalIff P z₀) ∧
            eval (fun i => z.val (X.T i)) H = 0

def w329123 (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (𝒰 : v249888 P), ∀ ε > (0 : ℝ), ∀ s : ℕ,
  𝒰.w456945 𝒟 ε s → ∀ (γ : Type) [Fintype γ] (I : Ideal (MvPolynomial (γ ⊕ 𝒰.v185394) ℤ))
    (h : MvPolynomial (γ ⊕ 𝒰.v185394) ℤ), I.IsPrime → w685947 I 𝒰.gen → h ∉ I → w387040 I h (s + 1) →
      ∃ h' ∉ I, 𝒰.w637907 𝒟 ε I h'

def w521228 (𝒟 : Set ℕ) : Prop := ∀ (P : Pair) (𝒰 : v249888 P), ∀ ε > (0 : ℝ), ∀ s : ℕ, 𝒰.w456945 𝒟 ε s

def w950249 : Prop := w866641 → w700617

def w598364 : Prop := w260402 → w402889 → w639977 → v910554 →
  ∀ 𝒟, MatFld 𝒟 → w228603 𝒟

def w338617 : Prop := w543407 → w164730 → w276880 → w700617 →
  ∀ 𝒟, w228603 𝒟 → w329123 𝒟

def w204316 : Prop := ∀ 𝒟, w329123 𝒟 → w521228 𝒟

def w452511 : Prop := w260402 → w402889 → w472291 →
  ∀ 𝒟, w521228 𝒟 → w389554 𝒟 fun C L => C * (1 + L)

theorem w525313 (w129731 : w260402) (coordinate : w402889) (le : w472291)
    (compare : w639977) (point : w543407) (w363672 : w164730)
    (exchange : w276880) (specIdentity : w950249) (relation : w598364)
    (part : w338617) (all : w204316) (final : w452511) : w631774 :=
  fun dual contraction 𝒟 gate => final w129731 coordinate le 𝒟 (all 𝒟
    (part point w363672 exchange (specIdentity dual) 𝒟 (relation w129731 coordinate compare contraction 𝒟 gate)))

end Arithmetic.V.CharZeroH
end
end

/- P.M25699 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.w930355
open Arithmetic Arithmetic.submoduleMatrix.Core MvPolynomial NumberField IsDedekindDomain

def w526300 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

def MatDer (X b : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ b ∧ w526300 P ≤ X ^ b

def w901085 (X b : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ b ∧ ∀ k, MatDer X b (q.coeff k)

def w158794 (X b : ℕ) {s : ℕ} {Φ B : Type} (𝓜 : BinGauss Empty s Φ B) : Prop :=
  MatDer X b 𝓜.dl ∧ w901085 X b 𝓜.W ∧ (∀ f, w901085 X b (𝓜.el f) ∧ w901085 X b (𝓜.mp f)) ∧ ∀ β, MatDer X b (𝓜.P β)

section Symbols
variable {L : Type} [Field L]

def w228258 : Fin 3 → L → L := ![fun x => x, fun x => 1 - x, fun x => x⁻¹]

def w172581 : Fin 3 → L → L := ![fun _ => 1, fun _ => -1, fun x => -(x ^ 2)⁻¹]

structure v719381 (d : ℕ) where
  perm : Equiv.Perm (Fin d)
  coord : Fin 3
  start : Fin d
  algMap17 : Fin d.factorial
  shift : Bool
deriving DecidableEq, Fintype

variable {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)

def v719381.w225876 (b : v719381 d) : Prop := b.shift = true → (b.algMap17 : ℕ) = 0

def v719381.algMap (b : v719381 d) : L :=
  (∑ j ∈ Finset.range d.factorial, ζ ^ (j * (b.algMap17 : ℕ)) * w228258 b.coord (x ((b.perm ^ j) b.start))) +
    if b.shift then 1 else 0

def v719381.val (b : v719381 d) : L := b.algMap ζ x ^ d.factorial

def v719381.w466165 (b : v719381 d) : Fin s → L :=
  ∑ j ∈ Finset.range d.factorial,
    (ζ ^ (j * (b.algMap17 : ℕ)) * w172581 b.coord (x ((b.perm ^ j) b.start))) • g ((b.perm ^ j) b.start)

def v882934 (H : Fin s → v719381 d) : L :=
  (Matrix.of fun a => ((d.factorial : L) / (H a).algMap ζ x) • (H a).w466165 ζ x g).det

structure FilterH : Prop where
  prim : IsPrimitiveRoot ζ d.factorial
  ne : ∀ i, x i ≠ 0 ∧ x i ≠ 1
  w118474 : ∀ b : v719381 d, b.w466165 ζ x g ≠ 0 → b.algMap ζ x ≠ 0

def w140551 [NumberField L] (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) : Prop := γ ζ = ζ ∧ ∀ i, γ (x i) = x (π i)

end Symbols

section primeAlgNumbers
variable {L : Type} [Field L] [NumberField L]

def w401505 {d s : ℕ} (ζ : L) (x : Fin d → L) (w : PrA L) (H : Fin s → v719381 d) : ℝ := by
  classical exact if ∀ a, w.valuation L ((H a).algMap ζ x) = 1 then 0 else 1

def w081247 (w : PrA L) (γ : L ≃ₐ[ℚ] L) : Prop := w827422 w γ ∧ ∀ h, w827422 w h → h ∈ Subgroup.zpowers γ

def w173320 (v : L → ℝ) (y : L) : ℝ := max (v y) 0 + max (v (1 - y)) 0 - max (-v y) 0

end primeAlgNumbers

def w551459 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d),
    Module.finrank ℚ F = d → FilterH ζ (fun i => σ i x₀) g → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ (w : Nat.Primes → PrA L) (H : Nat.Primes → Fin s → v719381 d) (τ : L →+* ℂ) (w573637 : Fin s → v719381 d),
      (∀ q : Nat.Primes, Over (w q) q ∧ v882934 ζ (fun i => σ i x₀) g (H q) ≠ 0 ∧ (∀ a, (H q a).w225876) ∧
        ((q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H q a).perm = 1) ∧
        (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, w081247 (w q) γ ∧ w140551 ζ (fun i => σ i x₀) γ π ∧ ∀ a, (H q a).perm = π)) ∧
      v882934 ζ (fun i => σ i x₀) g w573637 ≠ 0 ∧ (∀ a, (w573637 a).perm = 1 ∧ (w573637 a).w225876) ∧
      s * (AbcStatement.ht x₀ - AbcStatement.logarithmicRadical x₀ - Real.log |(discr F : ℝ)| / d) -
          4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 ≤
        (∑ᶠ q : Nat.Primes, (-w628036 (w q) q (v882934 ζ (fun i => σ i x₀) g (H q)) -
          w401505 ζ (fun i => σ i x₀) (w q) (H q)) * Real.log (q : ℕ)) +
          Real.log ‖τ (v882934 ζ (fun i => σ i x₀) g w573637)‖

def w331583 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d : ℕ} (ζ : L) (x : Fin d → L) (γ : L ≃ₐ[ℚ] L) (b : v719381 d),
    IsPrimitiveRoot ζ d.factorial → b.w225876 → w140551 ζ x γ b.perm → γ (b.val ζ x) = b.val ζ x

abbrev Frame (d s : ℕ) := Fin s → Option (v719381 d)

abbrev w747716 (d s : ℕ) (S : Finset (Frame d s)) : Type :=
  Bool × (Fin s ⊕ v719381 d ⊕ v719381 d ⊕ Fin d × Bool ⊕ Fin d × Fin s ⊕ Unit ⊕ S × Fin 3)

structure w191277 {s : ℕ} {Φ B : Type} (𝓜 : BinGauss Empty s Φ B) (b : ℕ) (t : Fin s → ℚ) (L : Type) [Field L]
    [NumberField L] (ϑ : L) : Prop where
  w765667 : 𝓜.ValConj Empty.elim
  ne : w294026 Empty.elim t 𝓜.dl ≠ 0
  sep : ∀ f, ((𝓜.mp f).map (w294026 Empty.elim t)).Separable
  card : Nat.card (L ≃ₐ[ℚ] L) ≤ b
  split : (𝓜.W.map (w294026 Empty.elim fun i => (t i : L))).Splits ∧
    ∀ f, ((𝓜.mp f).map (w294026 Empty.elim fun i => (t i : L))).Splits
  root : sub4 Empty.elim (fun i => (t i : L)) ϑ 𝓜.W = 0

def w811703 (d : ℕ) (zilberHeights : ℕ → ℕ) (rkBd3 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (S : Finset (Frame d s)) (𝓜 : BinGauss Empty s (w747716 d s S) S) (X b m : ℕ) (J : ℝ) (t : Fin s → ℚ)
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → PrA L) (β : Nat.Primes → S)
    (τ : L →+* ℂ) (βi : S),
    0 < s → s ≤ d → d ≤ b → 2 ≤ X → w158794 X b 𝓜 → rkBd3 b m * Real.log X ≤ J → w191277 𝓜 b t L ϑ →
    (∀ i, Height.logHeight₁ (t i) ≤ b * J) →
    (∀ q : Nat.Primes, Over (w q) q ∧ (b < (q : ℕ) → ∀ i, w581013 (w q) (𝓜.val Empty.elim t ϑ (𝓜.fr (β q) i)))) →
    J / b ≤ (∑ᶠ q : Nat.Primes, (w628036 (w q) q (𝓜.val Empty.elim t ϑ (𝓜.primrecGtUnpair2 (β q))) -
        𝓜.inlEqOne Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
      Real.log ‖τ (𝓜.val Empty.elim t ϑ (𝓜.primrecGtUnpair2 βi))‖ →
    ValSMon (zilberHeights b) m J t

def w796835 : Prop :=
  w950512 → ∀ d, ∃ (zilberHeights : ℕ → ℕ) (rkBd3 : ℕ → ℕ → ℕ), ∀ G : ℕ → ℕ, (∀ b, zilberHeights b ≤ G b) → w811703 d G rkBd3

def w913974 {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) : Fin d → ℚ :=
  fun i => (Algebra.lmul ℚ F x₀).charpoly.coeff i

def w739731 (X κ : ℕ) {s : ℕ} (t : Fin s → ℚ) : Prop :=
  ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ MatDer X κ H ∧ aeval t H = 0

structure MvPIsLeft (X b s r : ℕ) {d : ℕ} (a : Fin d → ℚ) where
  left : Matrix (Fin s ⊕ Fin r) (Fin d) ℤ
  right : Matrix (Fin d) (Fin s ⊕ Fin r) ℤ
  inv : left * right = 1 ∧ right * left = 1 ∧ (∀ i j, (left i j).natAbs ≤ X ^ b) ∧ ∀ i j, (right i j).natAbs ≤ X ^ b
  scale : ℤ
  w087159 : scale ≠ 0 ∧ scale.natAbs ≤ X ^ b
  eqn : Fin r → Polynomial (MvPolynomial (Fin s) ℤ)
  w211844 : ∀ i, (eqn i).Monic ∧ w901085 X b (eqn i) ∧
    (eqn i).eval₂ (aeval fun j => ∑ l, (left (.inl j) l : ℚ) * a l).toRingHom
      (scale * ∑ l, (left (.inr i) l : ℚ) * a l) = 0

def MvPIsLeft.v812463 {X b s r d : ℕ} {a : Fin d → ℚ} (S : MvPIsLeft X b s r a) : Fin s → ℚ :=
  fun j => ∑ l, (S.left (.inl j) l : ℚ) * a l

def w949550 (P : (ℕ → ℕ) → Prop) : Prop := ∃ G₀ : ℕ → ℕ, ∀ G : ℕ → ℕ, Monotone G → (∀ b, G₀ b ≤ G b) → P G

def w393822 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (a : Fin d → ℚ) (S : MvPIsLeft X b (s + 1) r a), s + 1 + r = d → 2 ≤ X → d ≤ b →
    w739731 X b S.v812463 → Nonempty (MvPIsLeft X (G b) s (r + 1) a)

def w558775 (G : ℕ → ℕ) : Prop :=
  ∀ (X b d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F), Module.finrank ℚ F = d → 2 ≤ X → d ≤ b →
    MvPIsLeft X b 0 d (w913974 d x₀) → AbcStatement.ht x₀ < G b * Real.log X

def w757616 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (S : MvPIsLeft X b s r (w913974 d x₀)),
    Module.finrank ℚ F = d → 2 ≤ X → d ≤ b → Real.log X ≤ AbcStatement.ht x₀ →
    ∀ i, Height.logHeight₁ (S.v812463 i) ≤ G b * AbcStatement.ht x₀

def w344966 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (S₀ : MvPIsLeft X b s r (w913974 d x₀)),
    Module.finrank ℚ F = d → s + r = d → x₀ ≠ 0 → x₀ ≠ 1 → 2 ≤ X → d ≤ b → 0 < s →
    w739731 X (G b) S₀.v812463 ∨
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (σ : Fin d ≃ (F →ₐ[ℚ] L)) (ζ ϑ : L)
      (g : Fin d → Fin s → L) (A : Fin s → Fin d) (S : Finset (Frame d s)) (𝓜 : BinGauss Empty s (w747716 d s S) S),
      w158794 X (G b) 𝓜 ∧ w191277 𝓜 (G b) S₀.v812463 L ϑ ∧ FilterH ζ (fun i => σ i x₀) g ∧
      (Matrix.of fun a => g (A a)).det ≠ 0 ∧
      ∀ H : Fin s → v719381 d, v882934 ζ (fun i => σ i x₀) g H ≠ 0 → ∃ (β : S) (π : Equiv.Perm (Fin s)),
        (∀ a, 𝓜.val Empty.elim S₀.v812463 ϑ (𝓜.fr β a) = (H (π a)).val ζ fun i => σ i x₀) ∧
        (𝓜.val Empty.elim S₀.v812463 ϑ (𝓜.primrecGtUnpair2 β) * v882934 ζ (fun i => σ i x₀) g H) ^ 2 = 1

def w413586 : Prop :=
  (∀ (X X' b b' s r d : ℕ) (a : Fin d → ℚ) (S : MvPIsLeft X b s r a), 2 ≤ X → X ≤ X' → b ≤ b' →
    ∃ S' : MvPIsLeft X' b' s r a, S'.v812463 = S.v812463) ∧
  ∀ (X X' κ κ' s : ℕ) (t : Fin s → ℚ), 2 ≤ X → X ≤ X' → κ ≤ κ' → w739731 X κ t → w739731 X' κ' t

def w821661 (G : ℕ → ℕ) (rkBd3 : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, b => G b
  | s + 1, b => rkBd3 (G b) (2 * w821661 G rkBd3 s (G^[4] b)) + 4 * w821661 G rkBd3 s (G^[4] b) +
      2 * G (G b)

def w704379 (G : ℕ → ℕ) (rkBd3 : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := w821661 G rkBd3 d (d + 2 * n + 5)

def w095991 : Prop :=
  ∀ (d : ℕ) (G : ℕ → ℕ) (rkBd3 : ℕ → ℕ → ℕ), Monotone G → (∀ b, 100 * (b + 1) ^ 5 ≤ G b) →
    w393822 G → w558775 G → w757616 G → w344966 G → w811703 d G rkBd3 → w551459 → w331583 → w413586 →
    ∀ n : ℕ, AbcStatement.w725609 d (1 / (n + 1)) (w704379 G rkBd3 d n)

end Arithmetic.submoduleMatrix.w930355
end
end

/- P.M66245 -/
section
noncomputable section
namespace Arithmetic.V.w618655.Field
open AbcStatement NumberField Height MvPolynomial Module Arithmetic.V.w972680
open Arithmetic.submoduleMatrix.Core (BinGauss)
open Fintype (card)

structure Sized (g : ℕ) (X : v386368) {τ γ ι : Type} [Fintype τ] [Fintype γ] [Fintype ι] (y : τ → X.K) (c : γ → X.K)
    (w : ι → X.K) : Prop where
  indep : AlgebraicIndependent ℚ y
  base : X.κ = gen c
  top : gen (Sum.elim c w) = ⊤
  card_le : card τ + card γ + card ι + X.s ≤ g
  size : (∀ j, w854558 g y (c j)) ∧ (∀ l, w854558 g y (w l)) ∧ ∀ i, w854558 g y (X.T i)

def w133511 (g : ℕ) {τ K : Type} [Field K] (y : τ → K) (S : Finset K) : Prop := S.card ≤ g ∧ ∀ x ∈ S, w854558 g y x

variable (G : ℕ → ℕ)

def w728494 : Prop := ∀ (ι F : Type) [Fintype ι] [Field F] [CharZero F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (x : ι → F), w991101 T ρ x → ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K), gen w = ⊤ ∧ w440010 w x ∧
    (∀ i ∉ T, aeval w (ρ i) = 0) ∧ AlgebraicIndependent ℚ fun t : T => w t

def w955944 : Prop := ∀ (ι K F : Type) [Fintype ι] [Field K] [Field F] (T : Finset ι) (ρ : ι → MvPolynomial ι ℤ)
  (w : ι → K) (x : ι → F), w440010 w x → (∀ i ∉ T, aeval w (ρ i) = 0) → w991101 T ρ x → w991101 T ρ w

def w115746 : Prop :=
  ∀ (g : ℕ) (σ ν F : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F] [CharZero F]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (S : MvPIsLeft σ) (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (c : S.γ → F),
    card (σ ⊕ ν) ≤ g → (∀ i, BddDegA g (ρ i)) → S.CardAbs g → v732650 ρ x v → S.RelativeAt c (x ∘ .inl) →
    ∃ (X : v386368) (c' : S.γ → X.K) (x' : σ ⊕ ν → X.K) (T : Fin X.s ≃ S.T), (∀ i, X.T i = x' (.inl (T i))) ∧
      Sized (G g) X (S.v456095 c' (x' ∘ .inl)) c' x' ∧ w440010 (Sum.elim c' x') (Sum.elim c x) ∧
      ∀ i, aeval x' (ρ i) = 0

def w116457 : Prop := ∀ (σ ν K : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field K]
  [CharZero K] (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (x : σ ⊕ ν → K), gen x = ⊤ → (∀ i, aeval x (ρ i) = 0) →
  (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 → AlgebraicIndependent ℚ (x ∘ .inl) →
    ∃ evalEqPoly : Basis σ K (Derivation ℚ K K), v732650 ρ x fun s l => evalEqPoly s (x l)

def w659887 : Prop := ∀ (E : w198150) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (𝒢 : Finset E.K), E.FamA g w →
  gen w = ⊤ → w133511 g E.y 𝒢 → ∃ h : MvPolynomial ι ℤ, BddDegA (G g) h ∧ aeval w h ≠ 0 ∧
    ∀ (F : Type) [Field F] (w' : ι → F), w440010 w w' → aeval w' h ≠ 0 →
      ∃ z : PtA E.K F, (∀ f ∈ 𝒢, f ∈ z.A) ∧ ∀ l, w l ∈ z.A ∧ z.val (w l) = w' l

def w632519 : Prop := ∀ (E : w198150) (g : ℕ) (ι : Type) [Fintype ι] (w : ι → E.K) (S : Finset E.K),
  E.FamA g w → w133511 g E.y S → (∀ f ∈ S, f ∈ gen w) → ∃ 𝒢 : Finset E.K, w133511 (G g) E.y 𝒢 ∧
    ∀ (F : Type) [Field F] [NumberField F] (z : PtA E.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
      ∀ f ∈ S, ht (z.val f) ≤ G g * (1 + ∑ l, ht (z.val (w l)))

def w617428 : Prop := ∀ (g : ℕ) (X : v386368) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι] (y : τ → X.K)
  (c : γ → X.K) (w : ι → X.K) (D : Derivation ℚ X.K X.K), Sized g X y c w → (∀ j, w854558 g y (D (c j))) →
  (∀ i, w854558 g y (D (X.T i))) → ∀ x, w854558 g y x → w854558 (G g) y (D x)

def w352047 : Prop := ∀ (g : ℕ) (X : v386368) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), Sized g X y c w →
    ∃ (ϑ : X.K) (W : Polynomial (MvPolynomial (γ ⊕ Fin X.s) ℤ)), w854558 (G g) y ϑ ∧ w596923 (G g) W ∧ W.Monic ∧
      w930919 c X.T ϑ W = 0 ∧ w930919 c X.T ϑ (Polynomial.derivative W) ≠ 0 ∧ v896987 c X.T ϑ W ∧
      ∀ g' ≥ g, ∀ x : X.K, w854558 g' y x → ∃ q a, BddDegA (G g') q ∧ w596923 (G g') a ∧ w021680 c X.T q ≠ 0 ∧
        w021680 c X.T q * x = w930919 c X.T ϑ a

def w640298 : Prop := ∀ (g : ℕ) (X : v386368) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), Sized g X y c w → ∀ (η η' : Fin X.s → X.K) (i₀ : Fin X.s),
    (∀ i, w854558 g y (η i) ∧ w854558 g y (η' i)) → w693344 X.D η ≠ 0 → w693344 X.D η' ≠ 0 →
    (∀ i ≠ i₀, η' i = η i) → ∃ P : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ, BddDegA (G g) P ∧
      w021680 c (fun o => o.elim (η' i₀) η) P = 0 ∧
      w021680 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) ≠ 0 ∧
      w021680 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P) ≠ 0 ∧
      w693344 X.D η' * η' i₀ * w021680 c (fun o => o.elim (η' i₀) η) (pderiv (.inr none) P) =
        -(w693344 X.D η * η i₀ * w021680 c (fun o => o.elim (η' i₀) η) (pderiv (.inr (some i₀)) P))

def w414302 : Prop := ∀ (X : v386368), 0 < X.s → ∀ (B : Type) [Fintype B] (ξ : B → Fin X.s → X.K),
  (∀ β, w693344 X.D (ξ β) ≠ 0) → ∃ (B' : Type) (_ : Fintype B') (η : B' → Fin X.s → X.K) (root : B') (par : B' → B')
    (rk : B' → ℕ) (pos : B' → Fin X.s), card B' ≤ 1 + (X.s + 1) * card B ∧
      (∀ β i, η β i = X.T i ∨ ∃ β' i', η β i = ξ β' i') ∧ η root = X.T ∧ w693344 X.D X.T * ∏ i, X.T i = 1 ∧
      (∀ β, w693344 X.D (η β) ≠ 0 ∧ (∀ i, η β i ≠ 0) ∧ rk β ≤ X.s) ∧ rk root = 0 ∧
      (∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, η (par β) i = η β i) ∧
      ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), η β' = ξ β ∘ π

def w065671 : Prop := ∀ (g : ℕ) (X : v386368) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), Sized g X y c w → 0 < X.s → ∀ (B : Type) [Fintype B]
  (ξ : B → Fin X.s → X.K), card B ≤ g → (∀ β i, w854558 g y (ξ β i)) → (∀ β, w693344 X.D (ξ β) ≠ 0) →
    ∃ (Φ B' : Type) (_ : Fintype Φ) (_ : Fintype B') (𝓜 : BinGauss γ X.s Φ B') (ϑ : X.K) (v : Φ → X.K),
      w674945 (G g) 𝓜 ∧ w854558 (G g) y ϑ ∧ (∀ f, w854558 (G g) y (v f)) ∧
      w072041 𝓜 (v064536 c) ∧ w233324 𝓜 (v064536 c) ∧
      w021680 c X.T 𝓜.dl ≠ 0 ∧ w930919 c X.T ϑ 𝓜.W = 0 ∧
      (∀ f, w021680 c X.T 𝓜.dl * v f = w930919 c X.T ϑ (𝓜.el f)) ∧
      (∀ β', v (𝓜.primrecGtUnpair2 β') * w693344 X.D (v ∘ 𝓜.fr β') = 1) ∧
      ∀ β, ∃ (β' : B') (π : Equiv.Perm (Fin X.s)), v ∘ 𝓜.fr β' = ξ β ∘ π

def w284779 : Prop := ∀ (g : ℕ) (X : v386368) (τ γ ι : Type) [Fintype τ] [Fintype γ] [Fintype ι]
  (y : τ → X.K) (c : γ → X.K) (w : ι → X.K), Sized g X y c w → 0 < X.s → ∀ (B : Type) [Fintype B]
  (ξ : B → Fin X.s → X.K), card B ≤ g → (∀ β i, w854558 g y (ξ β i)) → (∀ β, w693344 X.D (ξ β) ≠ 0) →
    ∃ 𝒢 : Finset X.K, w133511 (G g) y 𝒢 ∧ ∀ (g₁ : ℕ) (δ C : ℝ), g ≤ g₁ → 1 ≤ g₁ * δ → C ≤ g₁ →
      ∀ (F : Type) [Field F] [NumberField F] (g₂ : ℕ) (r : ℝ), g₁ + finrank ℚ F ≤ g₂ → 1 ≤ g₂ * r →
        ∀ (z : PtA X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) → G g₂ * (1 + Real.log |(discr F : ℝ)|) ≤ J →
          (∀ j, G g₂ * ht (z.val (c j)) ≤ J) → (∀ f ∈ 𝒢, ht (z.val f) ≤ C * J) → ∀ a b,
          δ * finrank ℚ F * J ≤ w449595 (fun β => z.val (w693344 X.D (ξ β))) (fun β i => z.val (ξ β i)) a b →
          w739731 (G g₁) (r * J) fun i => z.val (X.T i)

def w271638 : Prop := ∀ (X : v386368) (γ : Type) [Fintype γ] (c : γ → X.K), X.κ = gen c →
  ∀ (K₀ : Type) [Field K₀] [CharZero K₀], (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ)
  (evalEqPoly : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀)) (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ →
  ∃ (k m : ℕ) (e : Fin k ⊕ Fin X.s ≃ Fin n) (δ : Fin k → Derivation ℚ X.K X.K) (ψ : X.K) (j : Fin m → γ), ψ ≠ 0 ∧
    IsTranscendenceBasis ℚ (Sum.elim (c ∘ j) X.T) ∧ (∀ a, w850248.v901424 X.κ (δ a) ∧ (∀ i, δ a (X.T i) = 0) ∧
      ∀ b, δ a (c (j b)) = 0 ∨ δ a (c (j b)) = 1) ∧
    ∀ u : Fin n → K₀, w850248.w965591 (Sum.elim δ X.D) (ι ∘ u ∘ e) = ψ * ι (w850248.w965591 evalEqPoly u)

def w921464 : Prop := ∀ (E : w198150) (g : ℕ) (γ ι : Type) [Fintype γ] [Fintype ι] (c : γ → E.K) (y : ι → E.K)
  (ρ : E.K), E.FamA g c → E.FamA g y → w854558 g E.y ρ → IsIntegral (Algebra.adjoin (gen c) (Set.range y)) ρ →
  ∃ S : Finset E.K, w133511 (G g) E.y S ∧ (∀ a ∈ S, a ∈ gen c) ∧ ∀ (F : Type) [Field F] (z : PtA E.K F),
    (∀ a ∈ S, a ∈ z.A) → (∀ i, y i ∈ z.A) → ρ ∈ z.A → ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ →
    (∀ a ∈ S, w (z.val a) ≤ μ) → (∀ i, w (z.val (y i)) ≤ 1) →
      w (z.val ρ) ≤ G g * μ ∧ (IsNonarchimedean w → w (z.val ρ) ≤ μ)

def w364625 : Prop := ∀ (g : ℕ) (X : v386368) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
  (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), Sized g X y c w → ∀ (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (evalEqPoly : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
  (∀ a i, w854558 g y (ι (u a i))) → (∀ a, w693344 evalEqPoly (u a) ≠ 0 ∧ w854558 g y (ι (w693344 evalEqPoly (u a)))) →
    ∃ (ψ : X.K) (S 𝒢 : Finset X.K), w133511 (G g) y 𝒢 ∧ (∀ a ∈ S, a ∈ X.κ) ∧ S ⊆ 𝒢 ∧
      ∀ (F : Type) [Field F] (z : PtA X.K F), (∀ f ∈ 𝒢, f ∈ z.A) → z.val ψ ≠ 0 ∧
        ∀ (w : AbsoluteValue F ℝ) (m : ℝ), 1 ≤ m → (∀ a ∈ S, w (z.val a) ≤ m) → ∀ a, ∃ e : Fin X.s → Fin n,
          z.val (w693344 X.D (ι ∘ u a ∘ e)) ≠ 0 ∧
          w (z.val ψ * z.val (ι (w693344 evalEqPoly (u a)))) ≤ G g * m * w (z.val (w693344 X.D (ι ∘ u a ∘ e))) ∧
          (IsNonarchimedean w →
            w (z.val ψ * z.val (ι (w693344 evalEqPoly (u a)))) ≤ m * w (z.val (w693344 X.D (ι ∘ u a ∘ e))))

def w395321 : Prop := ∀ (g : ℕ) (X : v386368) (τ γ μ : Type) [Fintype τ] [Fintype γ] [Fintype μ]
  (y : τ → X.K) (c : γ → X.K) (w : μ → X.K), Sized g X y c w → ∀ (K₀ : Type) [Field K₀] [CharZero K₀],
  (⊤ : IntermediateField ℚ K₀).FG → ∀ (ι : K₀ →+* X.K) (n : ℕ) (evalEqPoly : Basis (Fin n) K₀ (Derivation ℚ K₀ K₀))
  (T₀ : Fin X.s → K₀), X.T = ι ∘ T₀ → ∀ (B : Type) [Fintype B] (u : B → Fin n → K₀), n + card B ≤ g →
  (∀ a i, w854558 g y (ι (u a i))) → (∀ a, w693344 evalEqPoly (u a) ≠ 0 ∧ w854558 g y (ι (w693344 evalEqPoly (u a)))) →
    ∃ 𝒢 : Finset X.K, w133511 (G g) y 𝒢 ∧ ∀ (F : Type) [Field F] [NumberField F] (g' : ℕ) (r : ℝ),
      g + finrank ℚ F ≤ g' → 1 ≤ g' * r → ∀ (z : PtA X.K F) (J : ℝ), (∀ f ∈ 𝒢, f ∈ z.A) →
        G g' * (1 + Real.log |(discr F : ℝ)|) ≤ J → (∀ j, G g' * ht (z.val (c j)) ≤ J) →
        (∀ l, ht (z.val (w l)) ≤ J) → ∀ a b, finrank ℚ F * J ≤ (g + 1) *
          w449595 (fun β => z.val (ι (w693344 evalEqPoly (u β)))) (fun β i => z.val (ι (u β i))) a b →
          w739731 (G g) (r * J) fun i => z.val (X.T i)

def w966245 : Prop := w866641 → w728494 → w955944 → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G →
  w115746 G'
def w826350 : Prop := w866641 → w850248.w469660 → w116457
def w975875 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → w659887 G'
def w907043 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → w332159 G → w632519 G'
def w387619 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → w617428 G'
def w050876 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → w352047 G'
def w701165 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → w640298 G'
def w355578 : Prop := w573061 → w414302
def w128635 : Prop := w556898 → w123252 → w427214 → w414302 →
  ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → w617428 G → w352047 G → w640298 G → w065671 G'
def w090488 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → w065671 G → w731413 G → w284779 G'
def w095271 : Prop := w850248.w248227 → w850248.w469660 → w271638
def w734786 : Prop := ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → w921464 G'
def w003817 : Prop := w271638 → w850248.w044463 → w850248.w608567 → w850248.w469660 →
  ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → w617428 G → w921464 G → w364625 G'
def w572251 : Prop := CharZeroH.w639977 → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → w632519 G →
  w364625 G → w284779 G → w395321 G'
def w247632 : Prop := w116457 → ∀ G G', Lift G G' → CardAbs.ColumnAxioms G → w747220 G → w115746 G →
  w659887 G → w395321 G → w349687 G'

end Arithmetic.V.w618655.Field
end
end

/- P.M34589 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.v542217

def w588920 {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) : WittVector p S :=
  ∑ k ∈ Finset.range n, (-1) ^ k * WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) *
    (D - WittVector.teichmuller p (D.coeff 0)) ^ k

def w724118 (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : ProjH dep) : ℕ := Finsupp.weight (fun v : inrE dep => p ^ v.1.2) I

def w078326 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (b : ℝ) : Finset (ProjH dep) :=
  (depBd4 (p := p) (dep := dep) b).toFinset

def w861882 (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (t : ℝ) : Finset (ProjH dep) :=
  (w078326 p dep t).filter fun I => idlEqP p 1 I < t

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def w082873 {ζ : Type} (k : ℕ) (R : MatCoeffCarrier K n ζ) : MatCoeffCarrier K n (Option ζ) :=
  ∑ a ∈ R.support, R.coeff a • ((aevalId p (fun _ : Option ζ => n) K none).coeff 0 ^ (n * (p ^ (n - 1) * k - w724118 p a)) *
    ev K _ (fun w => aevalId p (fun _ : Option ζ => n) K (some w) * w588920 n (aevalId p (fun _ : Option ζ => n) K none))
      (monomial a 1))

end

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def w313231 {ι : Type} (T : MatCoeffCarrier K n ι →ₗ[K] MatCoeffCarrier K n ι) (θ a : ℕ) (P : MatCoeffCarrier K n ι) : Submodule K (MatCoeffCarrier K n ι) :=
  Submodule.span K {x | ∃ I : ProjH fun _ : ι => n, idlEqP p 1 I ≤ (θ : ℝ) - 1 ∧ x = D p K I (T (P ^ (a + θ)))}

variable {α β : Type} (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

structure w580950 (T : MatCoeffCarrier K n (α ⊕ β) →ₗ[K] MatCoeffCarrier K n (α ⊕ β)) (c θ : ℕ) : Prop where
  pull : ∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A
  one : T 1 = w445050 p K n (β := β) den ^ (n * θ)
  deg : ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ smDep p _ K τ γ →
    T A ∈ smDep p _ K τ (γ + t₀ * ((n * c + c + 1) * θ : ℕ))
  maxIdealId : ∀ (b : ℕ) A, θ ≤ b → A ∈ smDep p _ K 1 b → w138053 p K n den num A →
    w445050 p K n (β := β) den ^ (n * (b - θ)) * T A ∈ maxIdealId p K n θ b (rel p K n den num) * smDep p _ K 1 (b + n * c * b : ℕ)
end

def w110723 (s n : ℕ) : ℕ := 2 * s * (n - 1) + 1

def w553117 (n k θ a : ℕ) : ℕ := n * ((a + θ) * (k + 1)) * θ

def w450973 (n k θ a : ℕ) : ℕ :=
  (k + 2) * ((a + θ) * (k + 1) * (n * k + 1)) + a + (a + θ) * k + (n * k + k + 2) * θ

def w771857 (n k θ a : ℕ) : ℕ := (n + 1) * ((a + θ) * (k * k + 2 * k + 1)) * θ

def w692957 (n k θ a : ℕ) : ℕ := (k + 2) * (2 * n * k + 2) * ((a + θ) * (k * k + 2 * k + 1))

def w500834 (n k θ a : ℕ) : ℕ := (a + θ) * k + (n * k + k + 1) * θ

def PrimeCharPCond_46 (S N₁ κ : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : psIdl K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ smDep2 p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ grpOver p dep K h ∈ idealDep p (2 * S) Q

end Arithmetic.submoduleMatrix.ConstSaturation
end
end

/- P.M36031 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.v542217

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

def w712334 {ι κ : Type} (w : ℝ) (r : Pt p κ (MatCoeffCarrier K n ι)) : Submodule K (MatCoeffCarrier K n ι) :=
  (smDep2 p (fun _ : κ => n) K 1 w).map (ev K (fun _ : κ => n) r).toLinearMap

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

def w649324 : WittVector p (MatCoeffCarrier K n (α ⊕ β)) := w092630 p K (fun a => aevalId p _ K (.inl a)) den

def v805014 : Pt p (α ⊕ β) (MatCoeffCarrier K n (α ⊕ β)) :=
  Sum.elim 0 fun l => rel p K n den num l * -w588920 n (w649324 p K n den)

def posBd [Finite α] [Finite β] (t : ℕ) : MatCoeffCarrier K n (α ⊕ β) →ₗ[K] MatCoeffCarrier K n (α ⊕ β) :=
  ∑ I ∈ w861882 p (fun _ : α ⊕ β => n) t,
    LinearMap.mulRight K ((w649324 p K n den).coeff 0 ^ (n * (p ^ (n - 1) * t - w724118 p I)) *
      ev K _ (v805014 p K n den num) (monomial I 1)) ∘ₗ D p K I

end

end Arithmetic.submoduleMatrix.ConstSaturation
end
end
