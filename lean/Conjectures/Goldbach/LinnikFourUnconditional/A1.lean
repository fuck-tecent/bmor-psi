import Conjectures.Cuts.Taskd7633dd858178f9bdbc49612
import Conjectures.Goldbach.LinnikFourUnconditional.FacetData
import Conjectures.Goldbach.LinnikFourUnconditional.A0

/-
Derived from goldbach-frontier. Copyright 2026 the authors.
Apache License, Version 2.0; see repository LICENSE.
Source: https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Revision: b9a1090c996159da138958e0939535a836e49d63
Files: lean/Goldbach/Linnik4Defs.lean; lean/Goldbach/Linnik4FacetData.lean; lean/Goldbach/Linnik4Model.lean; lean/Goldbach/Linnik4ModelAuxGap.lean; lean/Goldbach/Linnik4Region.lean; lean/Goldbach/Linnik4RegionAuxChain.lean; lean/Goldbach/Linnik4Selberg.lean; lean/Goldbach/Linnik4SelbergAuxUpper.lean
Modified by cjz97: module regrouping and supported command scopes; local compatibility spellings; local continuity witnesses where needed
-/


section
namespace Goldbach
open Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section
open Linnik Linnik5
namespace Linnik4
def evens (l : ℕ) : Finset ℕ := (Icc 1 l).filter (fun ν => Even ν)
def odds (l : ℕ) : Finset ℕ := (Icc 1 l).filter (fun ν => Odd ν)
def Ge (l : ℕ) (α : ℝ) : ℂ := ∑ ν ∈ evens l, e ((2 : ℝ)^ν * α)
def Go (l : ℕ) (α : ℝ) : ℂ := ∑ ν ∈ odds l, e ((2 : ℝ)^ν * α)
def uv (l : ℕ) (α : ℝ) : ℂ × ℂ := (Ge l α / (l : ℂ), Go l α / (l : ℂ))
structure Mono where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
def Mono.deg (m : Mono) : ℕ := m.a + m.b + m.c + m.d
def Mono.swap (m : Mono) : Mono := ⟨m.b, m.a, m.d, m.c⟩
def Mono.eval (m : Mono) (p : ℂ × ℂ) : ℂ :=
  p.1^m.a * p.2^m.b * (starRingEnd ℂ p.1)^m.c * (starRingEnd ℂ p.2)^m.d
abbrev Design := List (Mono × ℝ)
def symbol (D : Design) (p : ℂ × ℂ) : ℂ := (D.map fun mc => (mc.2 : ℂ) * mc.1.eval p).sum
def mirror (D : Design) : Design := D.map fun mc => (mc.1.swap, mc.2)
def designK4 : Design :=
  [(⟨0, 4, 0, 0⟩, 1), (⟨1, 3, 0, 0⟩, 529031/250000), (⟨2, 2, 0, 0⟩, 219937/50000),
   (⟨3, 1, 0, 0⟩, 191671/50000), (⟨4, 0, 0, 0⟩, 140199/200000),
   (⟨3, 0, 0, 0⟩, -(152351/1000000)), (⟨2, 1, 0, 0⟩, -(41547/100000)),
   (⟨1, 2, 0, 0⟩, -(5529/12500)), (⟨0, 3, 0, 0⟩, -(144383/1000000)),
   (⟨2, 0, 0, 0⟩, -(27197/1000000)), (⟨1, 1, 0, 0⟩, -(30407/1000000)),
   (⟨0, 2, 0, 0⟩, -(6171/1000000)), (⟨1, 0, 1, 0⟩, -(1571/500000)),
   (⟨1, 0, 0, 1⟩, -(5017/1000000)), (⟨0, 1, 0, 1⟩, -(103/50000))]
def majA : ℝ := 389 / 2500
def majB : ℝ := 5703 / 40000
def majorant (p : ℂ × ℂ) : ℝ :=
  majA * (‖p.1‖^2 + ‖p.2‖^2) + 2 * majB * (p.1 * starRingEnd ℂ p.2).re
def slack4 : ℝ := 1 / 100000
def dil : ℝ := 1 / 10000
structure HalfSpace where
  a1 : ℝ
  a2 : ℝ
  a3 : ℝ
  a4 : ℝ
  b : ℝ
def HalfSpace.eval (h : HalfSpace) (p : ℂ × ℂ) : ℝ :=
  h.a1 * p.1.re + h.a2 * p.1.im + h.a3 * p.2.re + h.a4 * p.2.im
def HalfSpace.swap (h : HalfSpace) : HalfSpace := ⟨h.a3, h.a4, h.a1, h.a2, h.b⟩
def region2 (F : List HalfSpace) (c : ℝ) : Set (ℂ × ℂ) := {p | ∀ h ∈ F, h.eval p ≤ c * h.b}
def tilt (a b x : ℝ) : ℝ :=
  Real.exp (a * Real.cos (2 * Real.pi * x) + b * Real.sin (2 * Real.pi * x))
def transfer (a b : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  (tilt a b (y / 2) * f (y / 2) + tilt a b (y / 2 + 1 / 2) * f (y / 2 + 1 / 2)) / 2
def CWCert (h : HalfSpace) : Prop :=
  ∃ (f₁ f₂ : ℝ → ℝ) (μ₁ μ₂ : ℝ), Continuous f₁ ∧ Continuous f₂ ∧
    Function.Periodic f₁ 1 ∧ Function.Periodic f₂ 1 ∧ (∀ x, 0 < f₁ x) ∧ (∀ x, 0 < f₂ x) ∧
    0 < μ₁ ∧ 0 < μ₂ ∧ (∀ y, transfer h.a1 h.a2 f₂ y ≤ μ₁ * f₁ y) ∧
    (∀ y, transfer h.a3 h.a4 f₁ y ≤ μ₂ * f₂ y) ∧
    Real.log (μ₁ * μ₂) / 2 + rate * Real.log 2 ≤ h.b
def block2 (par n : ℕ) (y : ℝ) : ℂ × ℂ :=
  (∑ k ∈ (range n).filter (fun k => Even (k + par)), e ((2 : ℝ)^k * y),
   ∑ k ∈ (range n).filter (fun k => Odd (k + par)), e ((2 : ℝ)^k * y))
def blocks2 (i j par : ℕ) (y : ℝ × ℝ) : ℂ × ℂ :=
  (((block2 1 i y.1).1 + (block2 par j y.2).1) / ((i + j : ℕ) : ℂ),
   ((block2 1 i y.1).2 + (block2 par j y.2).2) / ((i + j : ℕ) : ℂ))
def productBad2 (R : Set (ℂ × ℂ)) (i j par : ℕ) : Set (ℝ × ℝ) := {y | blocks2 i j par y ∉ R}
def bad2 (F : List HalfSpace) (c : ℝ) (N : ℕ) (θ : ℝ) : Set ℝ :=
  {α ∈ circle | uv (ell N) (α + θ) ∉ region2 F c}
def RowMajorant (V : ℕ → Set ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ Z : ℕ, side X Z →
    let l := ell (Y X)
    ∃ ρ : Coeff, (∀ α, (poly ρ α).im = 0) ∧ (∀ α, 0 ≤ (poly ρ α).re) ∧
      (∀ α ∈ V X, 1 ≤ (poly ρ α).re) ∧ supported ρ (4*2^l) ∧
      (Z : ℝ)*(ρ 0).re ≤ C*l*(Z : ℝ)^(-(3*rate-1)) ∧
      wiener ρ / Z ≤ C*l*(Z : ℝ)^(-(3*rate-1)/2)
def beta4 : ℝ := 4999 / 10000
def Q₂ (X : ℕ) : ℕ := ⌊x X ^ beta4⌋₊
def g₂ (X : ℕ) : ℕ → ℂ := model (Q₂ X)
def f₂ (X n : ℕ) : ℂ := vM n - g₂ X n
def wt (κ : ℝ) (n : ℕ) : ℝ := if n % 3 = 1 then 1 + κ else if n % 3 = 2 then 1 - κ else 0
def vMW (κ : ℝ) (n : ℕ) : ℂ := (wt κ n : ℂ) * vM n
def gW (κ : ℝ) (X n : ℕ) : ℂ := (wt κ n : ℂ) * g₂ X n
def fW (κ : ℝ) (X n : ℕ) : ℂ := (wt κ n : ℂ) * f₂ X n
def FW (κ : ℝ) (X : ℕ) : ℝ → ℂ := expSum (fW κ X) (Y X)
def kap : ℝ := 1 / 5
def kapOf (N : ℕ) : ℝ := if N % 3 = 2 then kap else -kap
def designOf (N : ℕ) : Design := if N % 3 = 1 then mirror designK4 else designK4
def powS {k : ℕ} {s : Finset ℕ} (t : Fin k → s) : ℕ := ∑ i, 2 ^ ((t i : ℕ))
def patCount (N : ℕ) (m : Mono) (v : ℕ → ℝ) : ℝ :=
  ∑ pe : Fin m.a → evens (ell N), ∑ po : Fin m.b → odds (ell N),
    ∑ qe : Fin m.c → evens (ell N), ∑ qo : Fin m.d → odds (ell N),
      v (N + powS qe + powS qo - (powS pe + powS po))
def signedPat (D : Design) (N : ℕ) (v : ℕ → ℝ) : ℝ :=
  (D.map fun mc => mc.2 * (ell N : ℝ)^(4 - mc.1.deg) * patCount N mc.1 v).sum
def pat (v w : ℕ → ℂ) (N n : ℕ) : ℝ := (addCount v w N n).re
def TW (N : ℕ) : ℝ := signedPat (designOf N) N (pat (vMW (kapOf N)) (vMW (kapOf N)) N)
def centeredIntegral4 (κ : ℝ) (D : Design) (X : ℕ) : ℂ :=
  ∫ α, FW κ X α ^ 2 * symbol D (uv (ell (Y X)) α) * e (-((Y X : ℕ) : ℝ)*α) ∂haar
def jtPairs3 (N h r : ℕ) : ℕ :=
  ((Icc 1 N).filter fun p => p % 3 = r ∧ p.Prime ∧ (p+h).Prime ∧ p+h ≤ N).card
def shiftFactor3 (h : ℕ) : ℝ :=
  ∏ p ∈ h.primeFactors.filter (3 < ·), ((p : ℝ)-1)/((p : ℝ)-2)
def sameEnergy (κ : ℝ) (X : ℕ) : ℝ :=
  ∫ α, ‖FW κ X α‖^2 * (‖(uv (ell (Y X)) α).1‖^2 + ‖(uv (ell (Y X)) α).2‖^2) ∂haar
def mixEnergy (κ : ℝ) (X : ℕ) : ℝ :=
  ∫ α, ‖FW κ X α‖^2 *
    (2 * ((uv (ell (Y X)) α).1 * starRingEnd ℂ (uv (ell (Y X)) α).2).re) ∂haar
def sigmaOdd : ℝ :=
  ∑' d : ℕ, if eligible d ∧ ¬ 3 ∣ d ∧ Odd (ord d) then hWeight d / (2 * (ord d : ℝ)) else 0
def sameConstant (κ : ℝ) : ℝ :=
  (1 + κ^2) * ((1 - beta4) * Real.log 2 + (selbergCs - 1) * 2 * C₂ * (sigma - sigmaOdd))
def mixConstant (κ : ℝ) : ℝ := (1 - κ^2) * ((selbergCs - 1) * 2 * C₂ * sigmaOdd)
def pairCost4 : ℝ := majA * sameConstant kap + majB * mixConstant kap
def lam3 (κ : ℝ) (n : ℕ) : ℝ :=
  if n % 3 = 0 then 2 * (1 - κ^2) else if n % 3 = 1 then (1 - κ)^2 else (1 + κ)^2
def localMass3 (n : ℕ) : ℝ := ∑ d ∈ n.divisors.filter (fun d => ¬ 3 ∣ d), hWeight d
def seriesW (κ : ℝ) (n : ℕ) : ℝ := lam3 κ n * localMass3 n
def signedMean4 (κ : ℝ) (D : Design) (N : ℕ) : ℝ :=
  (D.map fun mc => mc.2 * patCount N mc.1 (seriesW κ) / (ell N : ℝ)^mc.1.deg).sum
def cls (N : ℕ) : ℕ := if N % 3 = 0 then 0 else 2
def certMain (t : ℕ) : ℝ :=
  if t = 0 then 241300793487 / 250000000000 else 121262154483 / 125000000000
def tailCoef (t : ℕ) : ℝ := if t = 0 then 2671851 / 12500000 else 693987 / 3125000
def retained4 : ℝ := 964728963181 / 500000000000
def mainFloor4 (t : ℕ) : ℝ := certMain t - tailCoef t * (sigma - retained4)
def margin4 (t : ℕ) : ℝ := 2 * C₂ * mainFloor4 t - pairCost4
end Linnik4
open Linnik4
def PairBound3 (C : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ h r : ℕ, 0 < h → h < N → Even h →
    (r = 1 ∨ r = 2) → (r + h) % 3 ≠ 0 →
    (jtPairs3 N h r : ℝ) ≤ (C + ε) * C₂ * (N : ℝ) / (Real.log N)^2 * shiftFactor3 h
def lk4_cw (F : List HalfSpace) : Prop := ∀ h ∈ F, CWCert h
def lk4_majorant (F : List HalfSpace) : Prop :=
  ∀ p ∈ region2 F (1 + dil), ‖symbol designK4 p‖ ≤ (1 - slack4) * majorant p
def lk4_certificate : Prop :=
  ∃ F : List HalfSpace, (∀ h ∈ F, 0 < h.b) ∧ (∀ h ∈ F, h.swap ∈ F) ∧ lk4_cw F ∧ lk4_majorant F
def lk4_block_deviation (F : List HalfSpace) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ i j par : ℕ, 0 < i+j →
    haar₂.real (productBad2 (region2 F 1) i j par) ≤ C * (2 : ℝ)^(-rate*(i+j : ℕ))
def lk4_bad_measure (F : List HalfSpace) : Prop :=
  ∀ θ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    haar.real (bad2 F 1 (Y X) θ) ≤ x X ^ (-rate+ε)
def lk4_row_majorant (F : List HalfSpace) : Prop :=
  ∀ θ : ℝ, RowMajorant (fun X => bad2 F (1 + dil) (Y X) θ)
def lk4_mass_gen : Prop :=
  ∀ V : ℕ → Set ℝ, (∀ X, MeasurableSet (V X) ∧ V X ⊆ circle) →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, haar.real (V X) ≤ x X ^ (-rate+ε)) →
    RowMajorant V → DirichletLZerosOnLine →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, mass (V X) (F X) ≤ C*x X ^ (1-saving)
def lk4_model_gap : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ α : ℝ,
    ‖expSum (g₂ X) (Y X) α - expSum (g X) (Y X) α‖ ≤ x X ^ (2/3+ε)
def lk4_outside_mass (F : List HalfSpace) : Prop :=
  DirichletLZerosOnLine → ∀ κ : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    mass (bad2 F (1 + dil) (Y X) 0) (FW κ X) ≤ ε * x X
def lk4_pair_bound3 : Prop := DirichletLZerosOnLine → PairBound3 selbergC₁
def lk4_pair_energy : Prop :=
  DirichletLZerosOnLine → PairBound3 selbergC₁ → ∀ κ : ℝ, κ^2 ≤ 1 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ X : ℕ in atTop, sameEnergy κ X ≤ (sameConstant κ+ε)*Y X ∧
      mixEnergy κ X ≤ (mixConstant κ+ε)*Y X
def lk4_sigma_odd : Prop := 27/50 ≤ sigmaOdd
def lk4_signed_series : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N →
    mainFloor4 (cls N)-ε ≤ signedMean4 (kapOf N) (designOf N) N
def lk4_expansion : Prop :=
  ∀ (X : ℕ) (κ : ℝ) (D : Design), 0 < ell (Y X) → (∀ mc ∈ D, mc.1.deg ≤ 4) →
    let N := Y X
    signedPat D N (pat (vMW κ) (vMW κ) N) = signedPat D N (pat (gW κ X) (gW κ X) N) +
      2*signedPat D N (pat (fW κ X) (gW κ X) N) +
      (ell N : ℝ)^4*(centeredIntegral4 κ D X).re
def lk4_model_main : Prop :=
  ∀ (κ : ℝ) (D : Design), (∀ mc ∈ D, mc.1.deg ≤ 4) → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    let N := Y X
    |signedPat D N (pat (gW κ X) (gW κ X) N) - scale N * (2*C₂*signedMean4 κ D N)| ≤ ε*scale N
def lk4_mixed : Prop :=
  DirichletLZerosOnLine → ∀ (κ : ℝ) (D : Design), (∀ mc ∈ D, mc.1.deg ≤ 4) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    let N := Y X
    |signedPat D N (pat (fW κ X) (gW κ X) N)| ≤ ε*scale N
def lk4_centered_cost : Prop :=
  DirichletLZerosOnLine → ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
    let N := Y X
    |(centeredIntegral4 (kapOf N) (designOf N) X).re| ≤
      majA * sameEnergy (kapOf N) X + majB * mixEnergy (kapOf N) X + ε*N
def lk4_count_le : Prop :=
  ∀ N : ℕ, 0 < ell N → TW N ≤ (36/25) * mangoldtCount N 4
def lk4_margin : Prop := 1/100 < margin4 0 ∧ 1/100 < margin4 2
def lk4_quantitative : Prop :=
  DirichletLZerosOnLine →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, Even N → (margin4 (cls N)-ε)*scale N ≤ TW N) ∧
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → (5/1000 : ℝ)*scale N ≤ primeCount N 4
def lk4_target : Prop :=
  DirichletLZerosOnLine → ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N →
    ∃ p q ν₁ ν₂ ν₃ ν₄ : ℕ, p.Prime ∧ q.Prime ∧ 1 ≤ ν₁ ∧ 1 ≤ ν₂ ∧ 1 ≤ ν₃ ∧ 1 ≤ ν₄ ∧
      p + q + 2^ν₁ + 2^ν₂ + 2^ν₃ + 2^ν₄ = N
example : lk4_target → lk_target := fun h H _ => h H
example (h : lk4_quantitative) (H : DirichletLZerosOnLine) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → (5/1000)*scale N ≤ primeCount N 4 := (h H).2
example (l : ℕ) (α : ℝ) : (uv l α).1 + (uv l α).2 = zMean l α := by
  unfold uv zMean G Ge Go evens odds
  rw [← add_div]
  congr 1
  have h := Finset.sum_filter_add_sum_filter_not (Icc 1 l) (fun ν => Even ν)
    (fun ν => e ((2 : ℝ)^ν * α))
  simp only [Nat.not_even_iff_odd] at h
  exact h
example (N : ℕ) (v : ℕ → ℝ) : patCount N ⟨0, 0, 0, 0⟩ v = v N := by
  simp [patCount, powS, Nat.add_assoc]
example : mirror (mirror designK4) = designK4 := by
  simp [mirror, designK4, Mono.swap]
example : symbol designK4 (0, 0) = 0 := by
  simp [symbol, designK4, Mono.eval]
example : majorant (1, 1) = 2 * majA + 2 * majB := by
  simp [majorant]; ring
example : 0 < majB ∧ majB < majA := by
  constructor <;> norm_num [majA, majB]
example (κ : ℝ) : lam3 κ 0 = wt κ 1 * wt κ 2 + wt κ 2 * wt κ 1 ∧ lam3 κ 1 = wt κ 2 * wt κ 2 ∧
    lam3 κ 2 = wt κ 1 * wt κ 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [lam3, wt] <;> ring
example (c s o lg : ℝ) (hc : 6601/10000 < c) (hs : s < 1952/1000) (ho : 27/50 ≤ o)
    (hl : lg < 694/1000) (t : ℕ) :
    1/100 < 2 * c * (certMain t - tailCoef t * (s - retained4)) -
      (majA * ((1 + kap^2) * ((1 - beta4) * lg + (4 - 1) * 2 * c * (s - o))) +
        majB * ((1 - kap^2) * ((4 - 1) * 2 * c * o))) := by
  have key : ∀ (cm tc : ℝ), 241300793487/250000000000 ≤ cm → 0 ≤ tc → tc ≤ 693987/3125000 →
      1/100 < 2 * c * (cm - tc * (s - 964728963181/500000000000)) -
        (389/2500 * ((1 + (1/5 : ℝ)^2) * ((1 - 4999/10000) * lg + (4 - 1) * 2 * c * (s - o))) +
          5703/40000 * ((1 - (1/5 : ℝ)^2) * ((4 - 1) * 2 * c * o))) := by
    intro cm tc hcm htc0 htc
    set B : ℝ := cm - tc * (s - 964728963181/500000000000) - 3 * (389/2500) * (1 + (1/5 : ℝ)^2) * s +
      3 * (389/2500 * (1 + (1/5 : ℝ)^2) - 5703/40000 * (1 - (1/5 : ℝ)^2)) * o with hB
    have hB₁ : (241300793487/250000000000 : ℝ) -
        693987/3125000 * (1952/1000 - 964728963181/500000000000) -
        3 * (389/2500) * (1 + (1/5 : ℝ)^2) * (1952/1000) +
        3 * (389/2500 * (1 + (1/5 : ℝ)^2) - 5703/40000 * (1 - (1/5 : ℝ)^2)) * (27/50) < B := by
      rw [hB]
      nlinarith only [hs, ho, hcm, htc0, htc, mul_nonneg htc0 (sub_nonneg.mpr hs.le),
        mul_nonneg (sub_nonneg.mpr htc)
          (show (0 : ℝ) ≤ 1952/1000 - 964728963181/500000000000 by norm_num)]
    have hB₀ : (5/100 : ℝ) < (241300793487/250000000000 : ℝ) -
        693987/3125000 * (1952/1000 - 964728963181/500000000000) -
        3 * (389/2500) * (1 + (1/5 : ℝ)^2) * (1952/1000) +
        3 * (389/2500 * (1 + (1/5 : ℝ)^2) - 5703/40000 * (1 - (1/5 : ℝ)^2)) * (27/50) := by norm_num
    have hBpos : (5/100 : ℝ) < B := hB₀.trans hB₁
    have hprod : (6601/10000 : ℝ) * B < c * B :=
      mul_lt_mul_of_pos_right hc (by linarith)
    have hexp : 2 * c * (cm - tc * (s - 964728963181/500000000000)) -
        (389/2500 * ((1 + (1/5 : ℝ)^2) * ((1 - 4999/10000) * lg + (4 - 1) * 2 * c * (s - o))) +
          5703/40000 * ((1 - (1/5 : ℝ)^2) * ((4 - 1) * 2 * c * o))) =
        2 * (c * B) - 389/2500 * (1 + (1/5 : ℝ)^2) * (1 - 4999/10000) * lg := by
      rw [hB]; ring
    rw [hexp]
    nlinarith only [hprod, hB₁, hl]
  unfold certMain tailCoef retained4 majA majB kap beta4
  split_ifs with h0
  · exact key _ _ le_rfl (by norm_num) (by norm_num)
  · exact key _ _ (by norm_num) (by norm_num) le_rfl
end
end Goldbach
end

section
namespace Goldbach.Linnik4
open MCore
noncomputable def BaseFacet.toHS (f : BaseFacet) : HalfSpace :=
  ⟨f.a1.val / 1024, f.a2.val / 1024, f.a3.val / 1024, f.a4.val / 1024, (f.bn : ℝ) / 10 ^ 15⟩
noncomputable def facets : List HalfSpace := facetsB.map BaseFacet.toHS
def hconj (h : HalfSpace) : HalfSpace := ⟨h.a1, -h.a2, h.a3, -h.a4, h.b⟩
lemma mem_facetsB {g : BaseFacet} : g ∈ facetsB ↔ ∃ f ∈ baseFacets, g ∈ f.orbit := by
  simp [facetsB, List.mem_flatMap]
lemma baseFacets_pos : baseFacets.all (fun f => Nat.blt 0 f.bn) = true := by decide +kernel
theorem facets_pos : ∀ h ∈ facets, 0 < h.b := by
  intro h hh
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hh
  obtain ⟨f, hf, hgf⟩ := mem_facetsB.1 hg
  have h1 := List.all_eq_true.1 baseFacets_pos f hf
  have h2 : 0 < f.bn := by simpa [Nat.blt_eq] using h1
  have : g.bn = f.bn := by
    simp only [BaseFacet.orbit, List.mem_cons, List.not_mem_nil, or_false] at hgf
    rcases hgf with rfl | rfl | rfl | rfl <;> rfl
  simp only [BaseFacet.toHS, this]
  have : (0 : ℝ) < f.bn := by exact_mod_cast h2
  positivity
theorem facets_swap : ∀ h ∈ facets, h.swap ∈ facets := by
  intro h hh
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hh
  obtain ⟨f, hf, hgf⟩ := mem_facetsB.1 hg
  refine List.mem_map.2 ⟨g.swap, mem_facetsB.2 ⟨f, hf, ?_⟩, rfl⟩
  simp only [BaseFacet.orbit, List.mem_cons, List.not_mem_nil, or_false] at hgf ⊢
  rcases hgf with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
lemma toHS_conj (g : BaseFacet) : g.conj.toHS = hconj g.toHS := by
  unfold BaseFacet.toHS BaseFacet.conj hconj
  congr 1 <;> simp only [zneg, Z2.val] <;> ring
theorem facets_conj : ∀ h ∈ facets, hconj h ∈ facets := by
  intro h hh
  obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hh
  obtain ⟨f, hf, hgf⟩ := mem_facetsB.1 hg
  refine List.mem_map.2 ⟨g.conj, mem_facetsB.2 ⟨f, hf, ?_⟩, toHS_conj g⟩
  simp only [BaseFacet.orbit, List.mem_cons, List.not_mem_nil, or_false] at hgf ⊢
  rcases hgf with rfl | rfl | rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inr (Or.inr (Or.inl rfl))
lemma znorm_val (x : Z2) : (znorm x).val = x.val := by
  unfold znorm
  cases h : Nat.ble x.n x.p
  · have : x.p < x.n := by
      have : ¬ x.n ≤ x.p := fun hh => by simp [Nat.ble_eq_true_of_le hh] at h
      omega
    simp only [cond_false, Z2.val, Nat.cast_zero, nsub, Nat.cast_sub this.le]; ring
  · have : x.n ≤ x.p := by simpa using h
    simp only [cond_true, Z2.val, Nat.cast_zero, nsub, Nat.cast_sub this]; ring
lemma chk_eval (g : BaseFacet) (p : ℂ × ℂ) :
    g.chk.t0.val * (p.1 + p.2).re + g.chk.t1.val * (p.1 + p.2).im + g.chk.t2.val * (p.1 - p.2).re +
      g.chk.t3.val * (p.1 - p.2).im = 2048 * g.toHS.eval p := by
  simp only [BaseFacet.chk, znorm_val, zadd_val, zsub_val, BaseFacet.toHS, HalfSpace.eval,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring
lemma chk_b (g : BaseFacet) : 2048 * ((1 + dil) * g.toHS.b) ≤ (g.chk.b : ℝ) / 536870912 := by
  have key : g.bn * 10996215789387776 ≤
      10000000000000000000 * ((g.bn * 10996215789387776 + 9999999999999999999) / 10000000000000000000) := by
    have h1 := Nat.div_add_mod (g.bn * 10996215789387776 + 9999999999999999999) 10000000000000000000
    have h2 := Nat.mod_lt (g.bn * 10996215789387776 + 9999999999999999999)
      (show 10000000000000000000 > 0 by norm_num)
    omega
  have key' : ((g.bn : ℝ)) * 10996215789387776 ≤
      10000000000000000000 * (((g.bn * 10996215789387776 + 9999999999999999999) / 10000000000000000000 : ℕ) : ℝ) := by
    exact_mod_cast key
  simp only [BaseFacet.chk, BaseFacet.toHS, dil, nadd, nmul, ndiv]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 536870912)]
  linarith
end Goldbach.Linnik4
end

section
namespace Goldbach
open Finset Filter
open scoped Classical
noncomputable section
open Linnik Linnik4
namespace Linnik4Model
def cq (q : ℕ) : ℝ := ((ArithmeticFunction.moebius q : ℤ) : ℝ) / (Nat.totient q : ℝ)
lemma modelR_sub (R₁ R₂ m : ℕ) (h : R₁ ≤ R₂) :
    modelR R₂ m - modelR R₁ m =
      ∑ q ∈ (Icc 1 R₂).filter (fun q => ¬ q ≤ R₁), cq q * ModelCount.ram q m := by
  rw [dg_model_ramanujan_of R₂ m, dg_model_ramanujan_of R₁ m,
    ← sum_filter_add_sum_filter_not (Icc 1 R₂) (fun q => q ≤ R₁)]
  have hs : (Icc 1 R₂).filter (fun q => q ≤ R₁) = Icc 1 R₁ := by
    ext q
    simp only [mem_filter, mem_Icc]
    omega
  rw [hs]
  simp only [cq]
  ring
lemma expSum_model_sub (R₁ R₂ N : ℕ) (h : R₁ ≤ R₂) (α : ℝ) :
    expSum (model R₂) N α - expSum (model R₁) N α =
      ∑ q ∈ (Icc 1 R₂).filter (fun q => ¬ q ≤ R₁), (cq q : ℂ) *
        ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
          ∑ m ∈ Icc 1 N, e ((m : ℝ) * (α + (b : ℝ) / q)) := by
  unfold expSum
  rw [← sum_sub_distrib]
  have h1 : ∀ m ∈ Icc 1 N, model R₂ m * e (m * α) - model R₁ m * e (m * α) =
      ∑ q ∈ (Icc 1 R₂).filter (fun q => ¬ q ≤ R₁), (cq q : ℂ) *
        ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q), e ((m : ℝ) * (α + (b : ℝ) / q)) := by
    intro m _
    rw [← sub_mul]
    have hm : model R₂ m - model R₁ m = ((modelR R₂ m - modelR R₁ m : ℝ) : ℂ) := by
      simp [model]
    rw [hm, modelR_sub R₁ R₂ m h, Complex.ofReal_sum, sum_mul]
    refine sum_congr rfl fun q hq => ?_
    have hq0 : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
    rw [Complex.ofReal_mul, dg_kluyver_of q m hq0, mul_assoc, sum_mul]
    congr 1
    refine sum_congr rfl fun b _ => ?_
    rw [← Fourier.e_add]
    congr 1
    ring
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [← mul_sum, sum_comm]
private lemma sum_Icc_one' (f : ℕ → ℂ) (l : ℕ) :
    ∑ ν ∈ Icc 1 l, f ν = ∑ k ∈ range l, f (k + 1) := by
  induction l with
  | zero => simp
  | succ l ih => rw [sum_Icc_succ_top (by omega), ih, sum_range_succ]
lemma norm_sum_Icc_e_le (N : ℕ) (hN : 0 < N) (β : ℝ) :
    ‖∑ m ∈ Icc 1 N, e ((m : ℝ) * β)‖ ≤ (N : ℝ) * DigitsSieve.env N β := by
  have h : ∑ m ∈ Icc 1 N, e ((m : ℝ) * β) = e β * ∑ a ∈ range N, e ((a : ℝ) * β) := by
    rw [sum_Icc_one' (fun m => e ((m : ℝ) * β)), mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← Fourier.e_add]
    congr 1
    push_cast
    ring
  rw [h, norm_mul, ModelMajor.norm_e, one_mul]
  exact DigitsSieve.norm_dirichlet_le N hN β
lemma farey_sum (R N : ℕ) (hR : 1 ≤ R) (hRN : R ^ 2 ≤ N) (α : ℝ) :
    ∑ q ∈ Icc 1 R, ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
      DigitsSieve.env N (α + (b : ℝ) / q) ≤ 3 + Real.log ((R ^ 2 : ℕ) : ℝ) := by
  set s : Finset (ℕ × ℕ) := ((Icc 1 R) ×ˢ (range R)).filter
    (fun p => p.2 < p.1 ∧ Nat.Coprime p.2 p.1) with hs
  have hmem : ∀ p : ℕ × ℕ, p ∈ s ↔
      p.1 ∈ Icc 1 R ∧ p.2 ∈ (range p.1).filter (fun b => Nat.Coprime b p.1) := by
    intro p
    simp only [hs, mem_filter, mem_product, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, _⟩, h4, h5⟩
      exact ⟨⟨h1, h2⟩, h4, h5⟩
    · rintro ⟨⟨h1, h2⟩, h4, h5⟩
      exact ⟨⟨⟨h1, h2⟩, by omega⟩, h4, h5⟩
  rw [← sum_finset_product s _ _ hmem (f := fun p => DigitsSieve.env N (α + (p.2 : ℝ) / p.1))]
  have hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ n : ℤ,
      (1 : ℝ) / ((R ^ 2 : ℕ) : ℝ) ≤ |(i.2 : ℝ) / i.1 - (j.2 : ℝ) / j.1 - n| := by
    intro i hi j hj hij n
    obtain ⟨hi1, hi2⟩ := (hmem i).mp hi
    obtain ⟨hj1, hj2⟩ := (hmem j).mp hj
    obtain ⟨hi1a, hi1b⟩ := mem_Icc.mp hi1
    obtain ⟨hj1a, hj1b⟩ := mem_Icc.mp hj1
    obtain ⟨hi2a, hi2b⟩ := mem_filter.mp hi2
    obtain ⟨hj2a, hj2b⟩ := mem_filter.mp hj2
    refine DigitsSieve.farey_sep R i.1 i.2 j.1 j.2 hi1a hi1b (mem_range.mp hi2a) hi2b
      hj1a hj1b (mem_range.mp hj2a) hj2b ?_ n
    rwa [Prod.mk.eta, Prod.mk.eta]
  have hc := DigitsSieve.farey_count s (fun p => (p.2 : ℝ) / p.1) (R ^ 2)
    (Nat.one_le_pow _ _ hR) hsep (-α) N (by exact_mod_cast hRN)
  refine le_trans (le_of_eq (sum_congr rfl fun p _ => ?_)) hc
  congr 1
  ring
lemma le_card_divisors_mul_totient (q : ℕ) (hq : 0 < q) :
    q ≤ q.divisors.card * q.totient := by
  have key := Nat.totient_mul_prod_primeFactors q
  have hP : 0 < ∏ p ∈ q.primeFactors, (p - 1) := prod_pos fun p hp => by
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have h2 : ∏ p ∈ q.primeFactors, p ≤
      2 ^ q.primeFactors.card * ∏ p ∈ q.primeFactors, (p - 1) := by
    rw [← prod_const, ← prod_mul_distrib]
    exact Finset.prod_le_prod fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      omega
  have h3 : 2 ^ q.primeFactors.card ≤ q.divisors.card := by
    rw [Nat.card_divisors hq.ne', ← prod_const]
    exact Finset.prod_le_prod fun p hp => by
      have : q.factorization p ≠ 0 := by
        rw [← Finsupp.mem_support_iff, Nat.support_factorization]
        exact hp
      omega
  have h4 : q * ∏ p ∈ q.primeFactors, (p - 1) ≤
      (q.divisors.card * q.totient) * ∏ p ∈ q.primeFactors, (p - 1) := by
    rw [← key]
    calc q.totient * ∏ p ∈ q.primeFactors, p
        ≤ q.totient * (2 ^ q.primeFactors.card * ∏ p ∈ q.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ h2
      _ ≤ q.totient * (q.divisors.card * ∏ p ∈ q.primeFactors, (p - 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
      _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right h4 hP
lemma inv_totient_le (k : ℕ) (hk : 0 < k) : ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q →
    1 / (q.totient : ℝ) ≤ C * (q : ℝ) ^ ((1 : ℝ) / k - 1) := by
  obtain ⟨C, hC, hd⟩ := card_divisors_pow_le k
  refine ⟨C ^ ((1 : ℝ) / k), Real.rpow_pos_of_pos hC _, fun q hq => ?_⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hdiv : (q.divisors.card : ℝ) ≤ (C * q) ^ ((1 : ℝ) / k) := by
    have h1 := hd q hq.ne'
    calc (q.divisors.card : ℝ) = ((q.divisors.card : ℝ) ^ k) ^ ((k : ℝ)⁻¹) :=
          (Real.pow_rpow_inv_natCast (by positivity) hk.ne').symm
      _ ≤ (C * q) ^ ((k : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = _ := by rw [one_div]
  have hle : (q : ℝ) ≤ q.divisors.card * q.totient := by
    exact_mod_cast le_card_divisors_mul_totient q hq
  have h2 : 1 / (q.totient : ℝ) ≤ q.divisors.card / q := by
    rw [div_le_div_iff₀ hφ hq']
    linarith
  calc 1 / (q.totient : ℝ) ≤ q.divisors.card / q := h2
    _ ≤ (C * q) ^ ((1 : ℝ) / k) / q := div_le_div_of_nonneg_right hdiv hq'.le
    _ = C ^ ((1 : ℝ) / k) * (q : ℝ) ^ ((1 : ℝ) / k - 1) := by
      rw [Real.mul_rpow hC.le hq'.le, Real.rpow_sub hq', Real.rpow_one]
      ring
lemma gap_pointwise (R₁ R₂ N : ℕ) (hR : R₁ ≤ R₂) (hR2 : 1 ≤ R₂) (hRN : R₂ ^ 2 ≤ N)
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ q, R₁ < q → q ≤ R₂ → |cq q| ≤ B) (α : ℝ) :
    ‖expSum (model R₂) N α - expSum (model R₁) N α‖ ≤
      B * N * (3 + Real.log ((R₂ ^ 2 : ℕ) : ℝ)) := by
  have hN : 0 < N := lt_of_lt_of_le (Nat.one_le_pow _ _ hR2) hRN
  rw [expSum_model_sub R₁ R₂ N hR α]
  have step1 : ‖∑ q ∈ (Icc 1 R₂).filter (fun q => ¬ q ≤ R₁), (cq q : ℂ) *
        ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
          ∑ m ∈ Icc 1 N, e ((m : ℝ) * (α + (b : ℝ) / q))‖ ≤
      ∑ q ∈ (Icc 1 R₂).filter (fun q => ¬ q ≤ R₁), B *
        ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
          (N : ℝ) * DigitsSieve.env N (α + (b : ℝ) / q) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun q hq => ?_)
    have hq' := mem_filter.mp hq
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hB q (by omega) (mem_Icc.mp hq'.1).2)
      ((norm_sum_le _ _).trans (sum_le_sum fun b _ => norm_sum_Icc_e_le N hN _))
      (norm_nonneg _) hB0
  have step2 : ∑ q ∈ (Icc 1 R₂).filter (fun q => ¬ q ≤ R₁), B *
        ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
          (N : ℝ) * DigitsSieve.env N (α + (b : ℝ) / q) ≤
      ∑ q ∈ Icc 1 R₂, B *
        ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
          (N : ℝ) * DigitsSieve.env N (α + (b : ℝ) / q) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun q _ _ =>
      mul_nonneg hB0 (sum_nonneg fun b _ =>
        mul_nonneg (Nat.cast_nonneg _) (DigitsSieve.env_nonneg _ _))
  have step3 : ∑ q ∈ Icc 1 R₂, B *
        ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
          (N : ℝ) * DigitsSieve.env N (α + (b : ℝ) / q) =
      B * N * ∑ q ∈ Icc 1 R₂, ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
          DigitsSieve.env N (α + (b : ℝ) / q) := by
    rw [mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [← mul_sum]
    ring
  refine step1.trans (step2.trans (le_of_eq step3 |>.trans ?_))
  exact mul_le_mul_of_nonneg_left (farey_sum R₂ N hR2 hRN α) (by positivity)
end Linnik4Model
open Linnik4Model
theorem lk4_model_gap_of : lk4_model_gap := by
  intro ε hε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, 1 / ε < k := exists_nat_gt (1 / ε)
  have hk0' : (0 : ℝ) < k := lt_trans (by positivity) hk
  have hk0 : 0 < k := by exact_mod_cast hk0'
  have hkε : (1 : ℝ) / k < ε := by
    rw [div_lt_iff₀ hk0']
    rw [div_lt_iff₀ hε] at hk
    linarith
  obtain ⟨C, hC, hφ⟩ := inv_totient_le k hk0
  have hev := LinnikMass.eventually_log_le (8 * C) (ε / 2) 1 (by positivity)
  filter_upwards [hev, eventually_ge_atTop 1] with X hX hX1 α
  have hx1 : (1 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX1
  have hx0 : (0 : ℝ) < x X := lt_of_lt_of_le one_pos hx1
  have hβ : (1 / 3 : ℝ) ≤ beta4 := by norm_num [beta4]
  have hR : Q₀ X ≤ Q₂ X :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hx1 hβ)
  have hR2 : 1 ≤ Q₂ X := by
    apply Nat.le_floor
    rw [Nat.cast_one]
    exact Real.one_le_rpow hx1 (by norm_num [beta4])
  have hQ2le : (Q₂ X : ℝ) ≤ x X ^ beta4 := Nat.floor_le (by positivity)
  have hRN : Q₂ X ^ 2 ≤ Y X := by
    have h1 : ((Q₂ X : ℝ)) ^ 2 ≤ (x X ^ beta4) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hQ2le 2
    have h2 : (x X ^ beta4) ^ 2 ≤ x X := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
      calc x X ^ (beta4 * ((2 : ℕ) : ℝ)) ≤ x X ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num [beta4])
        _ = x X := Real.rpow_one _
    have h3 : ((Q₂ X ^ 2 : ℕ) : ℝ) ≤ ((Y X : ℕ) : ℝ) := by
      push_cast
      unfold Y
      push_cast
      have : x X = (X : ℝ) := rfl
      linarith
    exact_mod_cast h3
  set z : ℝ := (1 : ℝ) / k - 1 with hz
  have hz0 : z ≤ 0 := by
    have : (1 : ℝ) / k ≤ 1 := by
      rw [div_le_one hk0']
      exact_mod_cast hk0
    linarith
  set B : ℝ := C * (x X ^ (1 / 3 : ℝ)) ^ z with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hB : ∀ q, Q₀ X < q → q ≤ Q₂ X → |cq q| ≤ B := by
    intro q hq _
    have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le _) hq
    have hφpos : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq0
    have hμ : |((ArithmeticFunction.moebius q : ℤ) : ℝ)| ≤ 1 := by
      rw [← Int.cast_abs]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    have hxq : x X ^ (1 / 3 : ℝ) ≤ q :=
      ((Nat.floor_lt (by positivity)).mp hq).le
    calc |cq q| = |((ArithmeticFunction.moebius q : ℤ) : ℝ)| / (q.totient : ℝ) := by
          rw [cq, abs_div, abs_of_pos hφpos]
      _ ≤ 1 / (q.totient : ℝ) := div_le_div_of_nonneg_right hμ hφpos.le
      _ ≤ C * (q : ℝ) ^ z := hφ q hq0
      _ ≤ B := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) hxq hz0) hC.le
  have hgap := gap_pointwise (Q₀ X) (Q₂ X) (Y X) hR hR2 hRN B hB0 hB α
  have hYx : ((Y X : ℕ) : ℝ) = 2 * x X := by unfold Y; push_cast; rfl
  have hlog0 : 0 ≤ Real.log (2 * x X) := Real.log_nonneg (by linarith)
  have hlogR : Real.log ((Q₂ X ^ 2 : ℕ) : ℝ) ≤ Real.log (2 * x X) := by
    rw [← hYx]
    exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero (by positivity))
      (by exact_mod_cast hRN)
  have hT : 3 + Real.log ((Q₂ X ^ 2 : ℕ) : ℝ) ≤ 3 * L X := by
    unfold L
    linarith
  have hP : (x X ^ (1 / 3 : ℝ)) ^ z * x X ≤ x X ^ (2 / 3 + ε / 2) := by
    rw [← Real.rpow_mul hx0.le]
    calc x X ^ (1 / 3 * z) * x X = x X ^ (1 / 3 * z + 1) := by
          rw [Real.rpow_add hx0, Real.rpow_one]
      _ ≤ x X ^ (2 / 3 + ε / 2) := Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hz]; linarith)
  have hL : |8 * C| * L X ^ 1 = 8 * C * L X := by
    rw [abs_of_pos (by positivity), pow_one]
  rw [hL] at hX
  have hLpos : 0 ≤ L X := by unfold L; linarith
  calc ‖expSum (g₂ X) (Y X) α - expSum (g X) (Y X) α‖
      ≤ B * ((Y X : ℕ) : ℝ) * (3 + Real.log ((Q₂ X ^ 2 : ℕ) : ℝ)) := hgap
    _ = 2 * C * ((x X ^ (1 / 3 : ℝ)) ^ z * x X) * (3 + Real.log ((Q₂ X ^ 2 : ℕ) : ℝ)) := by
        rw [hYx, hBdef]; ring
    _ ≤ 2 * C * x X ^ (2 / 3 + ε / 2) * (3 * L X) := by
        have hlR0 : 0 ≤ Real.log ((Q₂ X ^ 2 : ℕ) : ℝ) :=
          Real.log_nonneg (by exact_mod_cast Nat.one_le_pow _ _ hR2)
        apply mul_le_mul _ hT (by linarith) (by positivity)
        exact mul_le_mul_of_nonneg_left hP (by positivity)
    _ ≤ (8 * C * L X) * x X ^ (2 / 3 + ε / 2) := by
        have : 0 ≤ C * L X * x X ^ (2 / 3 + ε / 2) := by positivity
        nlinarith
    _ ≤ x X ^ (ε / 2) * x X ^ (2 / 3 + ε / 2) :=
        mul_le_mul_of_nonneg_right hX (by positivity)
    _ = x X ^ (2 / 3 + ε) := by
        rw [← Real.rpow_add hx0]
        ring_nf
end
end Goldbach
end

section
namespace Goldbach
open Finset Filter MeasureTheory
open scoped Classical
noncomputable section
open Linnik Linnik4
namespace Linnik4Model
lemma continuous_uv (l : ℕ) : Continuous (uv l) := by
  unfold uv Ge Go
  (first | fun_prop | (have contAux0 := @Goldbach.LinnikMass.continuous_e; have contAux1 := @Goldbach.LinnikMass.continuous_expSum; fun_prop))
lemma uv_add_one (l : ℕ) (α : ℝ) : uv l (α + 1) = uv l α := by
  have h : ∀ ν : ℕ, e ((2 : ℝ) ^ ν * (α + 1)) = e ((2 : ℝ) ^ ν * α) := by
    intro ν
    have : (2 : ℝ) ^ ν * (α + 1) = (2 : ℝ) ^ ν * α + ((2 ^ ν : ℕ) : ℝ) := by
      push_cast
      ring
    rw [this, Linnik.Deviation.e_add_natCast]
  simp only [uv, Ge, Go, h]
lemma expSum_add_one (v : ℕ → ℂ) (N : ℕ) (α : ℝ) : expSum v N (α + 1) = expSum v N α := by
  unfold expSum
  refine sum_congr rfl fun m _ => ?_
  have : (m : ℝ) * (α + 1) = m * α + ((m : ℕ) : ℝ) := by ring
  rw [this, Linnik.Deviation.e_add_natCast]
lemma isClosed_region2 (F : List HalfSpace) (c : ℝ) : IsClosed (region2 F c) := by
  simp only [region2, Set.ofPred_forall]
  refine isClosed_iInter fun h => isClosed_iInter fun _ => isClosed_le ?_ continuous_const
  unfold HalfSpace.eval
  (first | fun_prop | (have contAux0 := @Goldbach.LinnikMass.continuous_e; have contAux1 := @Goldbach.LinnikMass.continuous_expSum; fun_prop))
lemma measurableSet_bad2 (F : List HalfSpace) (c : ℝ) (N : ℕ) (θ : ℝ) :
    MeasurableSet (bad2 F c N θ) := by
  have : bad2 F c N θ = circle ∩ (fun α => uv (ell N) (α + θ)) ⁻¹' (region2 F c)ᶜ := by
    ext α
    simp [bad2]
  rw [this]
  exact LinnikMass.measurableSet_circle.inter ((isClosed_region2 F c).measurableSet.compl.preimage
    ((continuous_uv _).comp (continuous_add_const θ)).measurable)
lemma mass_translate (F : List HalfSpace) (c : ℝ) (N : ℕ) (v : ℝ → ℂ)
    (hper : ∀ α, v (α + 1) = v α) (t : ℝ) :
    mass (bad2 F c N 0) (fun α => v (α + t)) = mass (bad2 F c N (-t)) v := by
  set S : ℝ → Set ℝ := fun θ => {α | uv (ell N) (α + θ) ∉ region2 F c} with hS
  have hred : ∀ (θ : ℝ) (w : ℝ → ℂ), mass (bad2 F c N θ) w =
      ∫ α, (S θ).indicator (fun α => ‖w α‖ ^ 2) α ∂haar := by
    intro θ w
    unfold mass
    rw [← integral_indicator (measurableSet_bad2 F c N θ)]
    refine integral_congr_ae ?_
    have : ∀ᵐ α ∂haar, α ∈ circle := ae_restrict_mem LinnikMass.measurableSet_circle
    filter_upwards [this] with α hα
    by_cases h : uv (ell N) (α + θ) ∈ region2 F c
    · have h1 : α ∉ bad2 F c N θ := fun hb => hb.2 h
      have h2 : α ∉ S θ := fun hb => hb h
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    · have h1 : α ∈ bad2 F c N θ := ⟨hα, h⟩
      have h2 : α ∈ S θ := h
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
  rw [hred, hred, Linnik.Deviation.integral_haar_eq, Linnik.Deviation.integral_haar_eq]
  set G : ℝ → ℝ := (S (-t)).indicator (fun β => ‖v β‖ ^ 2) with hG
  have hcomp : ∀ α, (S 0).indicator (fun α => ‖v (α + t)‖ ^ 2) α = G (α + t) := by
    intro α
    have hmem : α ∈ S 0 ↔ α + t ∈ S (-t) := by
      simp only [hS, Set.mem_ofPred_eq, add_zero, add_neg_cancel_right]
    by_cases h : α ∈ S 0
    · rw [Set.indicator_of_mem h, hG, Set.indicator_of_mem (hmem.mp h)]
    · rw [Set.indicator_of_notMem h, hG,
        Set.indicator_of_notMem (fun h' => h (hmem.mpr h'))]
  have hGper : Function.Periodic G 1 := by
    intro β
    have hmem : β + 1 ∈ S (-t) ↔ β ∈ S (-t) := by
      simp only [hS, Set.mem_ofPred_eq]
      rw [show β + 1 + -t = (β + -t) + 1 by ring, uv_add_one]
    by_cases h : β ∈ S (-t)
    · rw [hG, Set.indicator_of_mem h, Set.indicator_of_mem (hmem.mpr h), hper]
    · rw [hG, Set.indicator_of_notMem h,
        Set.indicator_of_notMem (fun h' => h (hmem.mp h'))]
  simp_rw [hcomp]
  rw [intervalIntegral.integral_comp_add_right G t, zero_add, add_comm 1 t,
    hGper.intervalIntegral_add_eq t 0, zero_add]
def E3 (r j : ℕ) : ℂ := e (-((r : ℝ) * j) / 3)
def cw (κ : ℝ) (j : ℕ) : ℂ := (((1 + κ : ℝ) : ℂ) * E3 1 j + ((1 - κ : ℝ) : ℂ) * E3 2 j) / 3
lemma sum_E3 (r n : ℕ) : ∑ j ∈ range 3, E3 r j * e ((j : ℝ) * n / 3) =
    if ((3 : ℕ) : ℤ) ∣ ((n : ℤ) - r) then ((3 : ℕ) : ℂ) else 0 := by
  rw [← Fourier.sum_e_range 3 (by norm_num) ((n : ℤ) - r)]
  refine sum_congr rfl fun j _ => ?_
  unfold E3
  rw [← Fourier.e_add]
  congr 1
  push_cast
  ring
lemma wt_eq (κ : ℝ) (n : ℕ) :
    ((wt κ n : ℝ) : ℂ) = ∑ j ∈ range 3, cw κ j * e ((j : ℝ) * n / 3) := by
  have h : ∑ j ∈ range 3, cw κ j * e ((j : ℝ) * n / 3) =
      (((1 + κ : ℝ) : ℂ) * ∑ j ∈ range 3, E3 1 j * e ((j : ℝ) * n / 3) +
        ((1 - κ : ℝ) : ℂ) * ∑ j ∈ range 3, E3 2 j * e ((j : ℝ) * n / 3)) / 3 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun j _ => ?_
    unfold cw
    ring
  rw [h, sum_E3, sum_E3]
  unfold wt
  have hn := Nat.mod_lt n (show 0 < 3 by norm_num)
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 <;> push_cast at * <;>
    first | (exfalso; omega) | ring
lemma FW_eq (κ : ℝ) (X : ℕ) (α : ℝ) :
    FW κ X α = ∑ j ∈ range 3,
      ((1 : ℝ) : ℂ) * (cw κ j * expSum (f₂ X) (Y X) (α + (j : ℝ) / 3)) := by
  have h1 : ∀ m ∈ Icc 1 (Y X), fW κ X m * e (m * α) =
      ∑ j ∈ range 3, cw κ j * (f₂ X m * e ((m : ℝ) * (α + (j : ℝ) / 3))) := by
    intro m _
    unfold fW
    rw [wt_eq κ m, sum_mul, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    have : e ((m : ℝ) * (α + (j : ℝ) / 3)) = e ((j : ℝ) * m / 3) * e (m * α) := by
      rw [← Fourier.e_add]
      congr 1
      ring
    rw [this]
    ring
  unfold FW expSum
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_one, one_mul, mul_sum]
lemma norm_cw_le (κ : ℝ) (j : ℕ) : ‖cw κ j‖ ≤ (|1 + κ| + |1 - κ|) / 3 := by
  unfold cw
  rw [norm_div]
  have h3 : ‖(3 : ℂ)‖ = 3 := by simp
  rw [h3]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc _ ≤ ‖((1 + κ : ℝ) : ℂ) * E3 1 j‖ + ‖((1 - κ : ℝ) : ℂ) * E3 2 j‖ := norm_add_le _ _
    _ = _ := by
      rw [norm_mul, norm_mul, E3, E3, ModelMajor.norm_e, ModelMajor.norm_e, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one]
lemma mass_const_mul (E : Set ℝ) (a : ℂ) (w : ℝ → ℂ) :
    mass E (fun α => a * w α) = ‖a‖ ^ 2 * mass E w := by
  unfold mass
  simp_rw [norm_mul, mul_pow]
  exact integral_const_mul _ _
lemma mass_nonneg (E : Set ℝ) (w : ℝ → ℂ) : 0 ≤ mass E w :=
  integral_nonneg fun _ => sq_nonneg _
lemma translate_mass_small {F : List HalfSpace} (hpos : ∀ h ∈ F, 0 < h.b)
    (hmass : lk4_mass_gen) (hbad : lk4_bad_measure F) (hrow : lk4_row_majorant F)
    (hgap : lk4_model_gap) (H : DirichletLZerosOnLine) (θ δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, mass (bad2 F (1 + dil) (Y X) θ) (expSum (f₂ X) (Y X)) ≤ δ * x X := by
  have hsub : ∀ X, bad2 F (1 + dil) (Y X) θ ⊆ bad2 F 1 (Y X) θ := by
    intro X α hα
    refine ⟨hα.1, fun hr => hα.2 fun h hh => ?_⟩
    have h1 := hr h hh
    have hb := hpos h hh
    have : (1 : ℝ) * h.b ≤ (1 + dil) * h.b := by
      unfold dil
      nlinarith
    linarith
  have hV : ∀ X, MeasurableSet (bad2 F (1 + dil) (Y X) θ) ∧
      bad2 F (1 + dil) (Y X) θ ⊆ circle :=
    fun X => ⟨measurableSet_bad2 _ _ _ _, fun α h => h.1⟩
  have hmeas : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      haar.real (bad2 F (1 + dil) (Y X) θ) ≤ x X ^ (-rate + ε) := by
    intro ε hε
    filter_upwards [hbad θ ε hε] with X hX
    exact (measureReal_mono (hsub X) (measure_ne_top _ _)).trans hX
  obtain ⟨C, hC, hev⟩ := hmass (fun X => bad2 F (1 + dil) (Y X) θ) hV hmeas (hrow θ) H
  have e1 := hgap (1 / 3600) (by norm_num)
  have e2 := hbad θ (1 / 3600) (by norm_num)
  have e3 := LinnikMass.eventually_const_le (4 * C / δ) saving (by norm_num [saving])
  have e4 := LinnikMass.eventually_const_le (4 / δ) (1 / 1200) (by norm_num)
  filter_upwards [hev, e1, e2, e3, e4, eventually_ge_atTop 1] with X h1 h2 h3 h4 h5 hX1
  have hx1 : (1 : ℝ) ≤ x X := by unfold x; exact_mod_cast hX1
  have hx0 : (0 : ℝ) < x X := lt_of_lt_of_le one_pos hx1
  set V := bad2 F (1 + dil) (Y X) θ with hVdef
  set M : ℝ → ℂ := fun α => expSum (g₂ X) (Y X) α - expSum (g X) (Y X) α with hM
  have hsplit : expSum (f₂ X) (Y X) = fun α => Goldbach.F X α + -M α := by
    funext α
    simp only [hM, Goldbach.F, expSum, Goldbach.f, f₂, sub_mul, sum_sub_distrib]
    ring
  have hMc : Continuous M := by rw [hM]; (first | fun_prop | (have contAux0 := @Goldbach.LinnikMass.continuous_e; have contAux1 := @Goldbach.LinnikMass.continuous_expSum; fun_prop))
  have hFF : mass V (expSum (f₂ X) (Y X)) ≤
      2 * (mass V (Goldbach.F X) + mass V (fun α => -M α)) := by
    rw [hsplit]
    exact LinnikMass.mass_add_le V _ _ (LinnikMass.continuous_F X) hMc.neg
  have hMM : mass V (fun α => -M α) ≤ (x X ^ (2 / 3 + 1 / 3600 : ℝ)) ^ 2 * haar.real V :=
    LinnikMass.mass_le_const (measurableSet_bad2 _ _ _ _) hMc.neg fun α _ => by
      rw [Pi.neg_apply, norm_neg]
      exact pow_le_pow_left₀ (norm_nonneg _) (h2 α) 2
  have hVle : haar.real V ≤ x X ^ (-rate + 1 / 3600) :=
    (measureReal_mono (hsub X) (measure_ne_top _ _)).trans h3
  have hpow : (x X ^ (2 / 3 + 1 / 3600 : ℝ)) ^ 2 * x X ^ (-rate + 1 / 3600) =
      x X ^ (1199 / 1200 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
    norm_num [rate]
  have hMM' : mass V (fun α => -M α) ≤ x X ^ (1199 / 1200 : ℝ) := by
    rw [← hpow]
    exact hMM.trans (mul_le_mul_of_nonneg_left hVle (by positivity))
  set A := x X ^ (1 - saving) with hA
  have hA0 : 0 ≤ A := by positivity
  have hAx : x X ^ saving * A = x X := by
    rw [hA, ← Real.rpow_add hx0]
    simp
  set P := x X ^ (1199 / 1200 : ℝ) with hP
  have hP0 : 0 ≤ P := by positivity
  have hPx : x X ^ (1 / 1200 : ℝ) * P = x X := by
    rw [hP, ← Real.rpow_add hx0]
    norm_num
  have k1 : 4 * C * A ≤ δ * x X := by
    have := mul_le_mul_of_nonneg_right h4 hA0
    rw [hAx] at this
    calc 4 * C * A = δ * (4 * C / δ * A) := by field_simp
      _ ≤ δ * x X := mul_le_mul_of_nonneg_left this hδ.le
  have k2 : 4 * P ≤ δ * x X := by
    have := mul_le_mul_of_nonneg_right h5 hP0
    rw [hPx] at this
    calc 4 * P = δ * (4 / δ * P) := by field_simp
      _ ≤ δ * x X := mul_le_mul_of_nonneg_left this hδ.le
  have h1' : mass V (Goldbach.F X) ≤ C * A := h1
  calc mass V (expSum (f₂ X) (Y X))
        ≤ 2 * (mass V (Goldbach.F X) + mass V (fun α => -M α)) := hFF
    _ ≤ 2 * (C * A + P) := by linarith
    _ ≤ δ * x X := by linarith
end Linnik4Model
open Linnik4Model
theorem lk4_outside_mass_of {F : List HalfSpace} (hpos : ∀ h ∈ F, 0 < h.b)
    (hmass : lk4_mass_gen) (hbad : lk4_bad_measure F) (hrow : lk4_row_majorant F)
    (hgap : lk4_model_gap) : lk4_outside_mass F := by
  intro H κ ε hε
  set b : ℝ := (|1 + κ| + |1 - κ|) / 3 with hb
  set δ : ℝ := ε / (9 * (b ^ 2 + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδe : δ * (9 * (b ^ 2 + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  have hall : ∀ j ∈ range 3, ∀ᶠ X : ℕ in atTop,
      mass (bad2 F (1 + dil) (Y X) (-((j : ℝ) / 3))) (expSum (f₂ X) (Y X)) ≤ δ * x X :=
    fun j _ => translate_mass_small hpos hmass hbad hrow hgap H _ δ hδ0
  filter_upwards [(eventually_all_finset _).2 hall] with X hX
  have hx0 : 0 ≤ x X := by unfold x; positivity
  have hcont : ∀ j : ℕ,
      Continuous (fun α => cw κ j * expSum (f₂ X) (Y X) (α + (j : ℝ) / 3)) := by
    intro j
    (first | fun_prop | (have contAux0 := @Goldbach.LinnikMass.continuous_e; have contAux1 := @Goldbach.LinnikMass.continuous_expSum; fun_prop))
  have hfun : FW κ X = fun α => ∑ j ∈ range 3,
      ((1 : ℝ) : ℂ) * (cw κ j * expSum (f₂ X) (Y X) (α + (j : ℝ) / 3)) :=
    funext (FW_eq κ X)
  rw [hfun]
  have hK : 0 ≤ b ^ 2 * (δ * x X) := by positivity
  have hterm : ∀ j ∈ range 3, mass (bad2 F (1 + dil) (Y X) 0)
      (fun α => cw κ j * expSum (f₂ X) (Y X) (α + (j : ℝ) / 3)) ≤ b ^ 2 * (δ * x X) := by
    intro j hj
    rw [mass_const_mul _ _ (fun α => expSum (f₂ X) (Y X) (α + (j : ℝ) / 3)),
      mass_translate F (1 + dil) (Y X) _ (expSum_add_one _ _) ((j : ℝ) / 3)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_cw_le κ j) 2) (hX j hj)
      (mass_nonneg _ _) (sq_nonneg b)
  have hstep : mass (bad2 F (1 + dil) (Y X) 0) (fun α => ∑ j ∈ range 3,
      ((1 : ℝ) : ℂ) * (cw κ j * expSum (f₂ X) (Y X) (α + (j : ℝ) / 3))) ≤
      3 ^ 2 * (b ^ 2 * (δ * x X)) :=
    LinnikMass.mass_weighted_sum_le (range 3) (fun _ => (1 : ℝ))
      (fun j α => cw κ j * expSum (f₂ X) (Y X) (α + (j : ℝ) / 3))
      (bad2 F (1 + dil) (Y X) 0) (fun _ _ => zero_le_one) hcont (by simp) hK hterm
  refine hstep.trans ?_
  have h9 : 9 * b ^ 2 * δ ≤ ε := by nlinarith
  calc (3 : ℝ) ^ 2 * (b ^ 2 * (δ * x X)) = (9 * b ^ 2 * δ) * x X := by ring
    _ ≤ ε * x X := mul_le_mul_of_nonneg_right h9 hx0
end
end Goldbach
end

section
namespace Goldbach.Linnik4.Region
open Finset MeasureTheory Linnik Linnik.Deviation
noncomputable section
def tiltAt (h : HalfSpace) (t : ℕ) (x : ℝ) : ℝ :=
  if Even t then tilt h.a1 h.a2 x else tilt h.a3 h.a4 x
def D (h : HalfSpace) (s n : ℕ) (y : ℝ) : ℝ :=
  ∏ k ∈ range n, tiltAt h (k + s) ((2 : ℝ) ^ k * y)
def trans (h : HalfSpace) (s : ℕ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  (tiltAt h s (y / 2) * g (y / 2) + tiltAt h s (y / 2 + 1 / 2) * g (y / 2 + 1 / 2)) / 2
lemma tilt_pos (a b x : ℝ) : 0 < tilt a b x := Real.exp_pos _
lemma tiltAt_pos (h : HalfSpace) (t : ℕ) (x : ℝ) : 0 < tiltAt h t x := by
  unfold tiltAt; split_ifs <;> exact tilt_pos _ _ _
lemma continuous_tilt (a b : ℝ) : Continuous (tilt a b) := by
  unfold tilt; fun_prop
lemma continuous_tiltAt (h : HalfSpace) (t : ℕ) : Continuous (tiltAt h t) := by
  unfold tiltAt; split_ifs <;> exact continuous_tilt _ _
lemma tilt_periodic (a b : ℝ) : Function.Periodic (tilt a b) 1 := by
  intro x
  unfold tilt
  have h1 : 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi := by ring
  rw [h1, Real.cos_add_two_pi, Real.sin_add_two_pi]
lemma tiltAt_periodic (h : HalfSpace) (t : ℕ) : Function.Periodic (tiltAt h t) 1 := by
  unfold tiltAt; split_ifs <;> exact tilt_periodic _ _
lemma continuous_D (h : HalfSpace) (s n : ℕ) : Continuous (D h s n) := by
  unfold D
  exact continuous_finsetProd _ (fun k _ =>
    (continuous_tiltAt h _).comp (continuous_const.mul continuous_id))
lemma D_pos (h : HalfSpace) (s n : ℕ) (y : ℝ) : 0 < D h s n y :=
  prod_pos (fun _ _ => tiltAt_pos _ _ _)
lemma D_periodic (h : HalfSpace) (s n : ℕ) : Function.Periodic (D h s n) 1 := by
  intro y
  unfold D
  refine prod_congr rfl (fun k _ => ?_)
  have : (2 : ℝ) ^ k * (y + 1) = (2 : ℝ) ^ k * y + ((2 ^ k : ℕ) : ℝ) * 1 := by
    push_cast; ring
  rw [this, ((tiltAt_periodic h _).nat_mul (2 ^ k)) ((2 : ℝ) ^ k * y)]
lemma D_zero (h : HalfSpace) (s : ℕ) (y : ℝ) : D h s 0 y = 1 := by
  simp [D]
lemma D_succ (h : HalfSpace) (s n : ℕ) (y : ℝ) :
    D h s (n + 1) y = tiltAt h s y * D h (s + 1) n (2 * y) := by
  unfold D
  rw [prod_range_succ', mul_comm]
  congr 1
  · simp
  · refine prod_congr rfl (fun k _ => ?_)
    rw [show k + 1 + s = k + (s + 1) by omega, pow_succ]
    ring_nf
lemma continuous_trans (h : HalfSpace) (s : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    Continuous (trans h s g) := by
  unfold trans
  have h1 : Continuous fun y : ℝ => y / 2 := continuous_id.div_const 2
  have h2 : Continuous fun y : ℝ => y / 2 + 1 / 2 := h1.add continuous_const
  exact ((((continuous_tiltAt h s).comp h1).mul (hg.comp h1)).add
    (((continuous_tiltAt h s).comp h2).mul (hg.comp h2))).div_const 2
lemma integral_mul_D_succ (h : HalfSpace) (s n : ℕ) {g : ℝ → ℝ} (hg : Continuous g) :
    ∫ y in (0 : ℝ)..1, g y * D h s (n + 1) y =
      ∫ y in (0 : ℝ)..1, trans h s g y * D h (s + 1) n y := by
  have hf : Continuous fun y => g y * tiltAt h s y := hg.mul (continuous_tiltAt h s)
  have step : (fun y => g y * D h s (n + 1) y) =
      fun y => (g y * tiltAt h s y) * D h (s + 1) n (2 * y) := by
    funext y
    rw [D_succ]
    ring
  rw [step, integral_doubling hf (continuous_D h (s + 1) n) (D_periodic h (s + 1) n)]
  congr 1
  funext y
  unfold trans
  rw [show (y + 1) / 2 = y / 2 + 1 / 2 by ring]
  ring
lemma trans_le (h : HalfSpace) (s : ℕ) {g f : ℝ → ℝ} {c : ℝ} (hgf : ∀ y, g y ≤ c * f y)
    (y : ℝ) : trans h s g y ≤ c * trans h s f y := by
  unfold trans
  have t1 := tiltAt_pos h s (y / 2)
  have t2 := tiltAt_pos h s (y / 2 + 1 / 2)
  have e1 := mul_le_mul_of_nonneg_left (hgf (y / 2)) t1.le
  have e2 := mul_le_mul_of_nonneg_left (hgf (y / 2 + 1 / 2)) t2.le
  nlinarith
lemma trans_even (h : HalfSpace) {s : ℕ} (hs : Even s) (g : ℝ → ℝ) :
    trans h s g = transfer h.a1 h.a2 g := by
  funext y; simp [trans, transfer, tiltAt, hs]
lemma trans_odd (h : HalfSpace) {s : ℕ} (hs : ¬ Even s) (g : ℝ → ℝ) :
    trans h s g = transfer h.a3 h.a4 g := by
  funext y; simp [trans, transfer, tiltAt, hs]
section Chain
variable (h : HalfSpace) (f₁ f₂ : ℝ → ℝ) (μ₁ μ₂ : ℝ)
def fin (s : ℕ) : ℝ → ℝ := if Even s then f₂ else f₁
def mu (s : ℕ) : ℝ := if Even s then μ₁ else μ₂
lemma continuous_fin (h₁ : Continuous f₁) (h₂ : Continuous f₂) (s : ℕ) :
    Continuous (fin f₁ f₂ s) := by
  unfold fin; split_ifs <;> assumption
lemma mu_mul_succ (t : ℕ) : mu μ₁ μ₂ t * mu μ₁ μ₂ (t + 1) = μ₁ * μ₂ := by
  unfold mu
  by_cases ht : Even t
  · have : ¬ Even (t + 1) := Nat.not_even_iff_odd.mpr ht.add_one
    simp [ht, this]
  · have : Even (t + 1) := (Nat.not_even_iff_odd.mp ht).add_one
    simp [ht, this, mul_comm]
lemma mu_pos (h₁ : 0 < μ₁) (h₂ : 0 < μ₂) (t : ℕ) : 0 < mu μ₁ μ₂ t := by
  unfold mu; split_ifs <;> assumption
lemma trans_fin (hT₁ : ∀ y, transfer h.a1 h.a2 f₂ y ≤ μ₁ * f₁ y)
    (hT₂ : ∀ y, transfer h.a3 h.a4 f₁ y ≤ μ₂ * f₂ y) (s : ℕ) (y : ℝ) :
    trans h s (fin f₁ f₂ s) y ≤ mu μ₁ μ₂ s * fin f₁ f₂ (s + 1) y := by
  by_cases hs : Even s
  · have hs1 : ¬ Even (s + 1) := Nat.not_even_iff_odd.mpr hs.add_one
    rw [trans_even h hs]
    simpa [fin, mu, hs, hs1] using hT₁ y
  · have hs1 : Even (s + 1) := (Nat.not_even_iff_odd.mp hs).add_one
    rw [trans_odd h hs]
    simpa [fin, mu, hs, hs1] using hT₂ y
lemma chain (h₁ : Continuous f₁) (h₂ : Continuous f₂)
    (hT₁ : ∀ y, transfer h.a1 h.a2 f₂ y ≤ μ₁ * f₁ y)
    (hT₂ : ∀ y, transfer h.a3 h.a4 f₁ y ≤ μ₂ * f₂ y) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    ∀ (n s : ℕ) (c : ℝ) (g : ℝ → ℝ), 0 ≤ c → Continuous g → (∀ y, g y ≤ c * fin f₁ f₂ s y) →
      ∫ y in (0 : ℝ)..1, g y * D h s n y ≤
        c * (∏ k ∈ range n, mu μ₁ μ₂ (s + k)) * ∫ y in (0 : ℝ)..1, fin f₁ f₂ (s + n) y := by
  intro n
  induction n with
  | zero =>
    intro s c g _ hg hgc
    simp only [D_zero, mul_one, range_zero, prod_empty, add_zero]
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on zero_le_one (hg.intervalIntegrable _ _)
      ((continuous_const.mul (continuous_fin f₁ f₂ h₁ h₂ s)).intervalIntegrable _ _)
      (fun y _ => hgc y)
  | succ n ih =>
    intro s c g hc hg hgc
    rw [integral_mul_D_succ h s n hg]
    have hle : ∀ y, trans h s g y ≤ (c * mu μ₁ μ₂ s) * fin f₁ f₂ (s + 1) y := by
      intro y
      have a := trans_le h s hgc y
      have b := trans_fin h f₁ f₂ μ₁ μ₂ hT₁ hT₂ s y
      have := mul_le_mul_of_nonneg_left b hc
      nlinarith
    have hrec := ih (s + 1) (c * mu μ₁ μ₂ s) (trans h s g)
      (mul_nonneg hc (mu_pos μ₁ μ₂ hμ₁ hμ₂ s).le) (continuous_trans h s hg) hle
    rw [show s + 1 + n = s + (n + 1) by omega] at hrec
    refine hrec.trans (le_of_eq ?_)
    rw [prod_range_succ']
    have : ∏ k ∈ range n, mu μ₁ μ₂ (s + 1 + k) = ∏ k ∈ range n, mu μ₁ μ₂ (s + (k + 1)) :=
      prod_congr rfl (fun k _ => by rw [show s + 1 + k = s + (k + 1) by omega])
    rw [this, add_zero]
    ring
lemma prod_mu_le (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (ρ : ℝ) (hρ : 0 < ρ) (hρ2 : ρ ^ 2 = μ₁ * μ₂)
    (s : ℕ) : ∀ n : ℕ,
      ∏ k ∈ range n, mu μ₁ μ₂ (s + k) ≤ (1 + μ₁ / ρ + μ₂ / ρ) * ρ ^ n := by
  have hq1 : 0 < μ₁ / ρ := div_pos hμ₁ hρ
  have hq2 : 0 < μ₂ / ρ := div_pos hμ₂ hρ
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp; linarith
    | 1, _ =>
      simp only [range_one, prod_singleton, add_zero, pow_one]
      have : mu μ₁ μ₂ s ≤ (μ₁ / ρ + μ₂ / ρ) * ρ := by
        rw [add_mul, div_mul_cancel₀ _ hρ.ne', div_mul_cancel₀ _ hρ.ne']
        unfold mu; split_ifs <;> linarith
      nlinarith
    | n + 2, ih =>
      rw [prod_range_succ, prod_range_succ, mul_assoc,
        show s + (n + 1) = s + n + 1 by omega, mu_mul_succ]
      have := ih n (by omega)
      rw [← hρ2, pow_add]
      have hρ2' : 0 ≤ ρ ^ 2 := by positivity
      nlinarith
end Chain
lemma exists_pos_lower {f : ℝ → ℝ} (hf : Continuous f) (hper : Function.Periodic f 1)
    (hpos : ∀ x, 0 < f x) : ∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ f x := by
  obtain ⟨x₀, _, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 (zero_le_one' ℝ))
    hf.continuousOn
  refine ⟨f x₀, hpos x₀, fun x => ?_⟩
  obtain ⟨y, hy, hfy⟩ := hper.exists_mem_Ico₀ one_pos x
  rw [hfy]
  exact hmin (Set.Ico_subset_Icc_self hy)
theorem cw_integral (h : HalfSpace) (hc : CWCert h) : ∃ K : ℝ, 0 < K ∧ ∀ s n : ℕ,
    ∫ y in (0 : ℝ)..1, D h s n y ≤ K * Real.exp (h.b - rate * Real.log 2) ^ n := by
  obtain ⟨f₁, f₂, μ₁, μ₂, hc₁, hc₂, hp₁, hp₂, hf₁, hf₂, hμ₁, hμ₂, hT₁, hT₂, hb⟩ := hc
  obtain ⟨δ₁, hδ₁, hl₁⟩ := exists_pos_lower hc₁ hp₁ hf₁
  obtain ⟨δ₂, hδ₂, hl₂⟩ := exists_pos_lower hc₂ hp₂ hf₂
  set δ := min δ₁ δ₂ with hδ
  have hδpos : 0 < δ := lt_min hδ₁ hδ₂
  set ρ := Real.exp (Real.log (μ₁ * μ₂) / 2) with hρ
  have hρpos : 0 < ρ := Real.exp_pos _
  have hρ2 : ρ ^ 2 = μ₁ * μ₂ := by
    rw [hρ, ← Real.exp_nat_mul]
    push_cast
    rw [show (2 : ℝ) * (Real.log (μ₁ * μ₂) / 2) = Real.log (μ₁ * μ₂) by ring,
      Real.exp_log (mul_pos hμ₁ hμ₂)]
  set lam := Real.exp (h.b - rate * Real.log 2) with hlam
  have hρlam : ρ ≤ lam := Real.exp_le_exp.mpr (by linarith)
  set I := (∫ y in (0 : ℝ)..1, f₁ y) + ∫ y in (0 : ℝ)..1, f₂ y with hI
  have hI₁ : 0 ≤ ∫ y in (0 : ℝ)..1, f₁ y :=
    intervalIntegral.integral_nonneg zero_le_one (fun y _ => (hf₁ y).le)
  have hI₂ : 0 ≤ ∫ y in (0 : ℝ)..1, f₂ y :=
    intervalIntegral.integral_nonneg zero_le_one (fun y _ => (hf₂ y).le)
  set Km := 1 + μ₁ / ρ + μ₂ / ρ with hKm
  have hKm : 0 < Km := by
    have := div_pos hμ₁ hρpos; have := div_pos hμ₂ hρpos; linarith
  refine ⟨δ⁻¹ * Km * (I + 1), by positivity, fun s n => ?_⟩
  have hstart : ∀ y, (fun _ : ℝ => (1 : ℝ)) y ≤ δ⁻¹ * fin f₁ f₂ s y := by
    intro y
    have hlow : δ ≤ fin f₁ f₂ s y := by
      unfold fin
      split_ifs
      · exact (min_le_right _ _).trans (hl₂ y)
      · exact (min_le_left _ _).trans (hl₁ y)
    rw [le_inv_mul_iff₀ hδpos]
    simpa using hlow
  have hch := chain h f₁ f₂ μ₁ μ₂ hc₁ hc₂ hT₁ hT₂ hμ₁ hμ₂ n s δ⁻¹ (fun _ => 1)
    (inv_nonneg.mpr hδpos.le) continuous_const hstart
  simp only [one_mul] at hch
  have hfin : ∫ y in (0 : ℝ)..1, fin f₁ f₂ (s + n) y ≤ I + 1 := by
    unfold fin; split_ifs <;> linarith
  have hfin0 : 0 ≤ ∫ y in (0 : ℝ)..1, fin f₁ f₂ (s + n) y := by
    unfold fin; split_ifs <;> assumption
  have hP := prod_mu_le μ₁ μ₂ hμ₁ hμ₂ ρ hρpos hρ2 s n
  have hP0 : 0 ≤ ∏ k ∈ range n, mu μ₁ μ₂ (s + k) :=
    prod_nonneg (fun k _ => (mu_pos μ₁ μ₂ hμ₁ hμ₂ _).le)
  have hρn : ρ ^ n ≤ lam ^ n := pow_le_pow_left₀ hρpos.le hρlam n
  have hδi : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδpos.le
  calc ∫ y in (0 : ℝ)..1, D h s n y
      ≤ δ⁻¹ * (∏ k ∈ range n, mu μ₁ μ₂ (s + k)) * ∫ y in (0 : ℝ)..1, fin f₁ f₂ (s + n) y := hch
    _ ≤ δ⁻¹ * (Km * lam ^ n) * (I + 1) := by
      apply mul_le_mul _ hfin hfin0 (by positivity)
      apply mul_le_mul_of_nonneg_left _ hδi
      exact hP.trans (mul_le_mul_of_nonneg_left hρn hKm.le)
    _ = δ⁻¹ * Km * (I + 1) * lam ^ n := by ring
end
end Goldbach.Linnik4.Region
end

section
namespace Goldbach
open Finset Filter MeasureTheory Topology
noncomputable section
namespace Linnik4.Region
open Linnik Linnik.Deviation
lemma re_e (y : ℝ) : (e y).re = Real.cos (2 * Real.pi * y) := by
  simpa only [e, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    Complex.exp_ofReal_mul_I_re (2 * Real.pi * y)
lemma im_e (y : ℝ) : (e y).im = Real.sin (2 * Real.pi * y) := by
  simpa only [e, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    Complex.exp_ofReal_mul_I_im (2 * Real.pi * y)
def lin (h : HalfSpace) (t : ℕ) (x : ℝ) : ℝ :=
  if Even t then h.a1 * Real.cos (2 * Real.pi * x) + h.a2 * Real.sin (2 * Real.pi * x)
  else h.a3 * Real.cos (2 * Real.pi * x) + h.a4 * Real.sin (2 * Real.pi * x)
def bsum (h : HalfSpace) (s n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ range n, lin h (k + s) ((2 : ℝ) ^ k * y)
lemma D_eq_exp (h : HalfSpace) (s n : ℕ) (y : ℝ) : D h s n y = Real.exp (bsum h s n y) := by
  unfold D bsum
  rw [Real.exp_sum]
  refine prod_congr rfl (fun k _ => ?_)
  unfold tiltAt lin tilt
  split_ifs <;> rfl
lemma bsum_zero (h : HalfSpace) (s : ℕ) (y : ℝ) : bsum h s 0 y = 0 := by
  simp [bsum]
lemma block2_eval (h : HalfSpace) (s n : ℕ) (y : ℝ) :
    h.a1 * (block2 s n y).1.re + h.a2 * (block2 s n y).1.im +
      h.a3 * (block2 s n y).2.re + h.a4 * (block2 s n y).2.im = bsum h s n y := by
  have hodd : (range n).filter (fun k => Odd (k + s)) =
      (range n).filter (fun k => ¬ Even (k + s)) :=
    Finset.filter_congr (fun k _ => Nat.not_even_iff_odd.symm)
  unfold block2 bsum lin
  rw [hodd]
  simp only [Complex.re_sum, Complex.im_sum, re_e, im_e, Finset.sum_ite, Finset.mul_sum,
    Finset.sum_add_distrib]
  ring
lemma eval_blocks2 (h : HalfSpace) {i j : ℕ} (par : ℕ) (hm : 0 < i + j) (y : ℝ × ℝ) :
    h.eval (blocks2 i j par y) * ((i + j : ℕ) : ℝ) = bsum h 1 i y.1 + bsum h par j y.2 := by
  rw [← block2_eval, ← block2_eval]
  have hm' : ((i + j : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [HalfSpace.eval, blocks2, Complex.div_natCast_re, Complex.div_natCast_im,
    Complex.add_re, Complex.add_im]
  field_simp
  ring
lemma half_block (h : HalfSpace) (hc : CWCert h) : ∃ K : ℝ, 0 < K ∧ ∀ i j par : ℕ, 0 < i + j →
    haar₂.real {y | ¬ h.eval (blocks2 i j par y) ≤ 1 * h.b} ≤
      K * (2 : ℝ) ^ (-rate * ((i + j : ℕ) : ℝ)) := by
  obtain ⟨K, hK, hint⟩ := cw_integral h hc
  refine ⟨K ^ 2, by positivity, fun i j par hm => ?_⟩
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, m = ((i + j : ℕ) : ℝ) := ⟨_, rfl⟩
  have hmpos : 0 < m := by rw [hmdef]; exact_mod_cast hm
  rw [← hmdef]
  set lam := Real.exp (h.b - rate * Real.log 2) with hlam
  set thr := Real.exp (m * h.b) with hthr
  have hthrpos : 0 < thr := Real.exp_pos _
  have hS : {y | ¬ h.eval (blocks2 i j par y) ≤ 1 * h.b} ⊆
      {y : ℝ × ℝ | thr ≤ D h 1 i y.1 * D h par j y.2} := by
    intro y hy
    simp only [Set.mem_ofPred_eq, one_mul, not_le] at hy ⊢
    have h1 : m * h.b < bsum h 1 i y.1 + bsum h par j y.2 := by
      rw [← eval_blocks2 h par hm y, ← hmdef]
      nlinarith
    rw [D_eq_exp, D_eq_exp, ← Real.exp_add]
    exact Real.exp_le_exp.mpr h1.le
  have hQi : Integrable (fun y : ℝ × ℝ => D h 1 i y.1 * D h par j y.2) haar₂ := by
    unfold haar₂
    exact (integrable_haar (continuous_D h 1 i)).mul_prod
      (integrable_haar (continuous_D h par j))
  have hQint : ∫ y, D h 1 i y.1 * D h par j y.2 ∂haar₂ ≤ K ^ 2 * lam ^ (i + j) := by
    unfold haar₂
    rw [integral_prod_mul (D h 1 i) (D h par j), integral_haar_eq, integral_haar_eq]
    have a := hint 1 i
    have b := hint par j
    have a0 : 0 ≤ ∫ y in (0 : ℝ)..1, D h 1 i y :=
      intervalIntegral.integral_nonneg zero_le_one (fun y _ => (D_pos _ _ _ _).le)
    calc (∫ y in (0 : ℝ)..1, D h 1 i y) * ∫ y in (0 : ℝ)..1, D h par j y
        ≤ (K * lam ^ i) * (K * lam ^ j) := mul_le_mul a b
          (intervalIntegral.integral_nonneg zero_le_one (fun y _ => (D_pos _ _ _ _).le))
          (by positivity)
      _ = K ^ 2 * lam ^ (i + j) := by ring
  have hnn : (0 : ℝ × ℝ → ℝ) ≤ᵐ[haar₂] fun y : ℝ × ℝ => D h 1 i y.1 * D h par j y.2 :=
    ae_of_all _ (fun y => (mul_pos (D_pos h 1 i y.1) (D_pos h par j y.2)).le)
  have hmk := mul_meas_ge_le_integral_of_nonneg hnn hQi thr
  have hlamm : lam ^ (i + j) = thr * (2 : ℝ) ^ (-rate * m) := by
    rw [hlam, ← Real.exp_nat_mul, Real.rpow_def_of_pos two_pos, hthr, ← Real.exp_add, hmdef]
    congr 1
    ring
  have hmono : haar₂.real {y | ¬ h.eval (blocks2 i j par y) ≤ 1 * h.b} ≤
      haar₂.real {y : ℝ × ℝ | thr ≤ D h 1 i y.1 * D h par j y.2} :=
    measureReal_mono hS (measure_ne_top _ _)
  have key : thr * haar₂.real {y : ℝ × ℝ | thr ≤ D h 1 i y.1 * D h par j y.2} ≤
      thr * (K ^ 2 * (2 : ℝ) ^ (-rate * m)) := by
    calc _ ≤ _ := hmk
      _ ≤ K ^ 2 * lam ^ (i + j) := hQint
      _ = thr * (K ^ 2 * (2 : ℝ) ^ (-rate * m)) := by rw [hlamm]; ring
  exact hmono.trans (le_of_mul_le_mul_left key hthrpos)
theorem block_dev : ∀ F : List HalfSpace, lk4_cw F → ∃ C : ℝ, 0 < C ∧ ∀ i j par : ℕ,
    0 < i + j → haar₂.real (productBad2 (region2 F 1) i j par) ≤
      C * (2 : ℝ) ^ (-rate * ((i + j : ℕ) : ℝ))
  | [], _ => ⟨1, one_pos, fun i j par _ => by
      have : productBad2 (region2 [] 1) i j par = ∅ := by
        ext y; simp [productBad2, region2]
      rw [this]
      simp only [measureReal_empty, one_mul]
      positivity⟩
  | h :: F, hcw => by
      obtain ⟨K, hK, hKb⟩ := half_block h (hcw h (by simp))
      obtain ⟨C, hC, hCb⟩ := block_dev F (fun h' hh' => hcw h' (List.mem_cons_of_mem _ hh'))
      refine ⟨K + C, by linarith, fun i j par hm => ?_⟩
      have hsub : productBad2 (region2 (h :: F) 1) i j par ⊆
          {y | ¬ h.eval (blocks2 i j par y) ≤ 1 * h.b} ∪ productBad2 (region2 F 1) i j par := by
        intro y hy
        by_contra hn
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not, productBad2,
          region2] at hn
        apply hy
        intro h' hh'
        rcases List.mem_cons.mp hh' with rfl | hh'
        · exact hn.1
        · exact hn.2 h' hh'
      calc haar₂.real (productBad2 (region2 (h :: F) 1) i j par)
          ≤ haar₂.real ({y | ¬ h.eval (blocks2 i j par y) ≤ 1 * h.b} ∪
              productBad2 (region2 F 1) i j par) := measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ haar₂.real {y | ¬ h.eval (blocks2 i j par y) ≤ 1 * h.b} +
              haar₂.real (productBad2 (region2 F 1) i j par) := measureReal_union_le _ _
        _ ≤ K * (2 : ℝ) ^ (-rate * ((i + j : ℕ) : ℝ)) +
              C * (2 : ℝ) ^ (-rate * ((i + j : ℕ) : ℝ)) := add_le_add (hKb i j par hm) (hCb i j par hm)
        _ = (K + C) * (2 : ℝ) ^ (-rate * ((i + j : ℕ) : ℝ)) := by ring
lemma Ge_eq (l : ℕ) (β : ℝ) : Ge l β = (block2 1 l (2 * β)).1 := by
  unfold Ge evens block2
  simp only
  rw [Finset.sum_filter, Finset.sum_filter, sum_Icc_one]
  refine sum_congr rfl (fun k _ => ?_)
  rw [pow_succ, mul_assoc]
lemma Go_eq (l : ℕ) (β : ℝ) : Go l β = (block2 1 l (2 * β)).2 := by
  unfold Go odds block2
  simp only
  rw [Finset.sum_filter, Finset.sum_filter, sum_Icc_one]
  refine sum_congr rfl (fun k _ => ?_)
  rw [pow_succ, mul_assoc]
lemma eval_uv (h : HalfSpace) {l : ℕ} (hl : 0 < l) (β : ℝ) :
    h.eval (uv l β) * (l : ℝ) = bsum h 1 l (2 * β) := by
  rw [← block2_eval]
  have hl' : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [HalfSpace.eval, uv, Ge_eq, Go_eq, Complex.div_natCast_re, Complex.div_natCast_im]
  field_simp
lemma integral_shift (h : HalfSpace) (s n : ℕ) (c : ℝ) :
    ∫ x in (0 : ℝ)..1, D h s n (2 * x + c) = ∫ x in (0 : ℝ)..1, D h s n x := by
  rw [intervalIntegral.integral_comp_mul_add (D h s n) two_ne_zero c]
  have hp := D_periodic h s n
  have hi : ∀ a b : ℝ, IntervalIntegrable (D h s n) volume a b :=
    fun a b => (continuous_D h s n).intervalIntegrable a b
  rw [show (2 : ℝ) * 0 + c = c by ring, show (2 : ℝ) * 1 + c = c + 1 + 1 by ring,
    ← intervalIntegral.integral_add_adjacent_intervals (hi c (c + 1)) (hi (c + 1) (c + 1 + 1)),
    hp.intervalIntegral_add_eq c 0, hp.intervalIntegral_add_eq (c + 1) 0, zero_add,
    smul_eq_mul]
  ring
lemma half_bad (h : HalfSpace) (hc : CWCert h) : ∃ K : ℝ, 0 < K ∧ ∀ l : ℕ, 0 < l → ∀ θ : ℝ,
    haar.real {α | α ∈ circle ∧ ¬ h.eval (uv l (α + θ)) ≤ 1 * h.b} ≤
      K * Real.exp (-(rate * Real.log 2 * l)) := by
  obtain ⟨K, hK, hint⟩ := cw_integral h hc
  refine ⟨K, hK, fun l hl θ => ?_⟩
  have hlpos : (0 : ℝ) < l := by exact_mod_cast hl
  set lam := Real.exp (h.b - rate * Real.log 2) with hlam
  set thr := Real.exp ((l : ℝ) * h.b) with hthr
  have hthrpos : 0 < thr := Real.exp_pos _
  have hS : {α | α ∈ circle ∧ ¬ h.eval (uv l (α + θ)) ≤ 1 * h.b} ⊆
      {α : ℝ | thr ≤ D h 1 l (2 * α + 2 * θ)} := by
    intro α hα
    simp only [Set.mem_ofPred_eq, one_mul, not_le] at hα ⊢
    have h1 : (l : ℝ) * h.b < bsum h 1 l (2 * α + 2 * θ) := by
      rw [show 2 * α + 2 * θ = 2 * (α + θ) by ring, ← eval_uv h hl (α + θ)]
      nlinarith [hα.2]
    rw [D_eq_exp]
    exact Real.exp_le_exp.mpr h1.le
  have hcont : Continuous fun α : ℝ => D h 1 l (2 * α + 2 * θ) :=
    (continuous_D h 1 l).comp ((continuous_const.mul continuous_id).add continuous_const)
  have hQint : ∫ α, D h 1 l (2 * α + 2 * θ) ∂haar ≤ K * lam ^ l := by
    rw [integral_haar_eq, integral_shift]
    exact hint 1 l
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (fun α => (D_pos h 1 l (2 * α + 2 * θ)).le)) (integrable_haar hcont) thr
  have hlaml : lam ^ l = thr * Real.exp (-(rate * Real.log 2 * l)) := by
    rw [hlam, ← Real.exp_nat_mul, hthr, ← Real.exp_add]
    congr 1
    ring
  have hmono : haar.real {α | α ∈ circle ∧ ¬ h.eval (uv l (α + θ)) ≤ 1 * h.b} ≤
      haar.real {α : ℝ | thr ≤ D h 1 l (2 * α + 2 * θ)} :=
    measureReal_mono hS (measure_ne_top _ _)
  have key : thr * haar.real {α : ℝ | thr ≤ D h 1 l (2 * α + 2 * θ)} ≤
      thr * (K * Real.exp (-(rate * Real.log 2 * l))) := by
    calc _ ≤ _ := hmk
      _ ≤ K * lam ^ l := hQint
      _ = thr * (K * Real.exp (-(rate * Real.log 2 * l))) := by rw [hlaml]; ring
  exact hmono.trans (le_of_mul_le_mul_left key hthrpos)
theorem bad_dev : ∀ F : List HalfSpace, lk4_cw F → ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < ell N →
    ∀ θ : ℝ, haar.real (bad2 F 1 N θ) ≤ C * Real.exp (-(rate * Real.log 2 * ell N))
  | [], _ => ⟨1, one_pos, fun N _ θ => by
      have : bad2 [] 1 N θ = ∅ := by
        ext α; simp [bad2, region2]
      rw [this]
      simp only [measureReal_empty, one_mul]
      positivity⟩
  | h :: F, hcw => by
      obtain ⟨K, hK, hKb⟩ := half_bad h (hcw h (by simp))
      obtain ⟨C, hC, hCb⟩ := bad_dev F (fun h' hh' => hcw h' (List.mem_cons_of_mem _ hh'))
      refine ⟨K + C, by linarith, fun N hN θ => ?_⟩
      have hsub : bad2 (h :: F) 1 N θ ⊆
          {α | α ∈ circle ∧ ¬ h.eval (uv (ell N) (α + θ)) ≤ 1 * h.b} ∪ bad2 F 1 N θ := by
        intro α hα
        obtain ⟨hαc, hy⟩ := hα
        by_contra hn
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, bad2, region2, not_and,
          not_not] at hn
        apply hy
        intro h' hh'
        rcases List.mem_cons.mp hh' with rfl | hh'
        · exact hn.1 hαc
        · exact hn.2 hαc h' hh'
      calc haar.real (bad2 (h :: F) 1 N θ)
          ≤ haar.real ({α | α ∈ circle ∧ ¬ h.eval (uv (ell N) (α + θ)) ≤ 1 * h.b} ∪
              bad2 F 1 N θ) := measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ haar.real {α | α ∈ circle ∧ ¬ h.eval (uv (ell N) (α + θ)) ≤ 1 * h.b} +
              haar.real (bad2 F 1 N θ) := measureReal_union_le _ _
        _ ≤ K * Real.exp (-(rate * Real.log 2 * ell N)) +
              C * Real.exp (-(rate * Real.log 2 * ell N)) := add_le_add (hKb (ell N) hN θ) (hCb N hN θ)
        _ = (K + C) * Real.exp (-(rate * Real.log 2 * ell N)) := by ring
lemma bad2_le (F : List HalfSpace) (hcw : lk4_cw F) : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ θ : ℝ,
    haar.real (bad2 F 1 N θ) ≤ C * Real.exp (-(rate * Real.log 2 * ell N)) := by
  obtain ⟨C, hC, hb⟩ := bad_dev F hcw
  refine ⟨C + 1, by linarith, fun N θ => ?_⟩
  rcases Nat.eq_zero_or_pos (ell N) with h0 | h0
  · rw [h0]
    simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one]
    calc haar.real (bad2 F 1 N θ) ≤ haar.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := haar_real_univ
      _ ≤ C + 1 := by linarith
  · refine (hb N h0 θ).trans ?_
    have := Real.exp_pos (-(rate * Real.log 2 * ell N))
    nlinarith
theorem bad_measure (F : List HalfSpace) (hcw : lk4_cw F) : lk4_bad_measure F := by
  obtain ⟨C, hC, hbound⟩ := bad2_le F hcw
  intro θ ε hε
  have hr : (0 : ℝ) < rate := by norm_num [rate]
  have hl2 := log2_pos
  set δ := ε / (4 * rate) with hδ
  have hδpos : 0 < δ := by positivity
  set K := (2 / ε) * (|Real.log C| + 4 * rate * Real.log 2 + ε * Real.log 2) with hK
  have hlogN : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [loglog_two_mul hδpos, eventually_ge_atTop 1, hlogN.eventually_ge_atTop K]
    with X hX hX1 hXK
  refine (hbound (Y X) θ).trans ?_
  have hX1' : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  have hXpos : (0 : ℝ) < X := by linarith
  have hlow := ell_two_mul_lower hX1
  unfold Y x
  set LL := Real.log (Real.log 2 + Real.log X)
  set l := ell (2 * X)
  rw [Real.rpow_def_of_pos hXpos, ← Real.exp_log hC, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h2 : rate * (Real.log X - 4 * Real.log 2 - 2 * LL) < rate * ((l : ℝ) * Real.log 2) :=
    mul_lt_mul_of_pos_left hlow hr
  have h3 : rate * LL ≤ rate * (δ * (Real.log 2 + Real.log X)) :=
    mul_le_mul_of_nonneg_left hX hr.le
  have h4 : rate * δ = ε / 4 := by
    rw [hδ]
    field_simp
  have h5 : (ε / 2) * K = |Real.log C| + 4 * rate * Real.log 2 + ε * Real.log 2 := by
    rw [hK]
    field_simp
  have h6 : (ε / 2) * K ≤ (ε / 2) * Real.log X := mul_le_mul_of_nonneg_left hXK (by positivity)
  have h7 := le_abs_self (Real.log C)
  have h8 : rate * (δ * (Real.log 2 + Real.log X)) = ε / 4 * (Real.log 2 + Real.log X) := by
    rw [← h4]
    ring
  nlinarith
end Linnik4.Region
open Linnik4 Linnik4.Region
theorem lk4_block_deviation_of {F : List HalfSpace} (hpos : ∀ h ∈ F, 0 < h.b)
    (hcw : lk4_cw F) : lk4_block_deviation F :=
  (fun _ => block_dev F hcw) hpos
theorem lk4_bad_measure_of {F : List HalfSpace} (hpos : ∀ h ∈ F, 0 < h.b)
    (hcw : lk4_cw F) : lk4_bad_measure F :=
  (fun _ => bad_measure F hcw) hpos
end
end Goldbach
end

section
namespace Goldbach.Linnik4Sel
open Finset Linnik Linnik5 Linnik4
open scoped Classical
noncomputable section
def siftedPairs3 (N h r z : ℕ) : ℝ :=
  ∑ k ∈ (Icc 1 (N - h)).filter (fun k => k % 3 = r ∧ (k + h).Prime ∧ z < k + h),
    ArithmeticFunction.vonMangoldt k
lemma sifted3_le_majorant {N h r z : ℕ} {ξ : ℕ → ℝ} (hz : 1 ≤ z) (hξ1 : ξ 1 = 1) :
    siftedPairs3 N h r z ≤ ∑ k ∈ (Icc 1 (N - h)).filter (fun k => k % 3 = r),
      ArithmeticFunction.vonMangoldt k *
        (∑ d ∈ sieveSupport (3 * h) z, if d ∣ k + h then ξ d else 0) ^ 2 := by
  unfold siftedPairs3
  rw [sum_filter, sum_filter]
  refine sum_le_sum fun k _ => ?_
  by_cases hk : k % 3 = r
  · by_cases hP : (k + h).Prime ∧ z < k + h
    · rw [if_pos ⟨hk, hP⟩, if_pos hk,
        Linnik5Sel.divisor_sum_prime (h := 3 * h) hz hP.1 hP.2 hξ1]
      simp
    · rw [if_neg (fun hh => hP ⟨hh.2.1, hh.2.2⟩), if_pos hk]
      exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)
  · rw [if_neg (fun hh => hk hh.1), if_neg hk]
lemma expand_general (S s : Finset ℕ) (w ξ : ℕ → ℝ) (c : ℕ) :
    ∑ k ∈ S, w k * (∑ d ∈ s, if d ∣ k + c then ξ d else 0) ^ 2 =
    ∑ d₁ ∈ s, ∑ d₂ ∈ s, ξ d₁ * ξ d₂ *
      ∑ k ∈ S, (if Nat.lcm d₁ d₂ ∣ k + c then w k else 0) := by
  have h1 : ∀ k ∈ S, w k * (∑ d ∈ s, if d ∣ k + c then ξ d else 0) ^ 2 =
      ∑ d₁ ∈ s, ∑ d₂ ∈ s, ξ d₁ * ξ d₂ *
        (if Nat.lcm d₁ d₂ ∣ k + c then w k else 0) := by
    intro k _
    rw [sq, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun d₁ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun d₂ _ => ?_
    by_cases hd₁ : d₁ ∣ k + c
    · by_cases hd₂ : d₂ ∣ k + c
      · rw [if_pos hd₁, if_pos hd₂, if_pos (Nat.lcm_dvd hd₁ hd₂)]
        ring
      · rw [if_pos hd₁, if_neg hd₂,
          if_neg (fun h' => hd₂ ((Nat.dvd_lcm_right d₁ d₂).trans h'))]
        ring
    · rw [if_neg hd₁, if_neg (fun h' => hd₁ ((Nat.dvd_lcm_left d₁ d₂).trans h'))]
      ring
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun d₁ _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d₂ _ => ?_
  rw [mul_sum]
lemma dvd_add_iff_modEq {l : ℕ} (h : ℕ) (hl : 1 ≤ l) (k : ℕ) :
    l ∣ k + h ↔ k ≡ (l - 1) * h [MOD l] := by
  have hah : (l - 1) * h + h = l * h := by
    have h1 : l - 1 + 1 = l := Nat.sub_add_cancel hl
    calc (l - 1) * h + h = (l - 1 + 1) * h := by ring
      _ = l * h := by rw [h1]
  have hlh : l * h ≡ 0 [MOD l] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right l h)
  constructor
  · intro hdvd
    apply Nat.ModEq.add_right_cancel' h
    rw [hah]
    exact (Nat.modEq_zero_iff_dvd.mpr hdvd).trans hlh.symm
  · intro hmod
    have h1 := Nat.ModEq.add_right h hmod
    rw [hah] at h1
    exact Nat.modEq_zero_iff_dvd.mp (h1.trans hlh)
lemma class_exists {l h r : ℕ} (hl : 1 ≤ l) (hcoph : Nat.Coprime l h) (hcop3 : Nat.Coprime l 3)
    (hr : r = 1 ∨ r = 2) :
    ∃ c : ℕ, Nat.Coprime c (l * 3) ∧ ∀ k : ℕ, (k % 3 = r ∧ l ∣ k + h) ↔ k ≡ c [MOD l * 3] := by
  obtain ⟨c, hc1, hc2⟩ := Nat.chineseRemainder hcop3 ((l - 1) * h) r
  have hcl : Nat.Coprime c l := by
    have hcop' : Nat.Coprime ((l - 1) * h) l :=
      Nat.Coprime.mul_left ((Nat.coprime_self_sub_left hl).mpr (Nat.coprime_one_left l))
        hcoph.symm
    have := hc1.gcd_eq
    unfold Nat.Coprime at hcop' ⊢
    rw [this]
    exact hcop'
  have hc3 : Nat.Coprime c 3 := by
    have := hc2.gcd_eq
    unfold Nat.Coprime
    rw [this]
    rcases hr with rfl | rfl <;> decide
  refine ⟨c, Nat.Coprime.mul_right hcl hc3, fun k => ?_⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop3]
  constructor
  · rintro ⟨hk3, hkl⟩
    refine ⟨((dvd_add_iff_modEq h hl k).mp hkl).trans hc1.symm, ?_⟩
    have hkr : k ≡ r [MOD 3] := by
      unfold Nat.ModEq
      rw [hk3]
      rcases hr with rfl | rfl <;> rfl
    exact hkr.trans hc2.symm
  · rintro ⟨hkl, hk3⟩
    refine ⟨?_, (dvd_add_iff_modEq h hl k).mpr (hkl.trans hc1)⟩
    have hkr := hk3.trans hc2
    unfold Nat.ModEq at hkr
    rcases hr with rfl | rfl <;> omega
lemma log_mul_three_le {N l u : ℕ} (hN : 3 ≤ N) (hl : 1 ≤ l) (hlN : l ≤ N) (hu : 1 ≤ u)
    (huN : u ≤ N) : Real.log (2 * ((l * 3 : ℕ) : ℝ) * (u : ℝ)) ≤ 4 * Real.log N := by
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hlr : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hur : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hlNr : (l : ℝ) ≤ N := by exact_mod_cast hlN
  have huNr : (u : ℝ) ≤ N := by exact_mod_cast huN
  have hprod : 2 * ((l * 3 : ℕ) : ℝ) * (u : ℝ) ≤ (N : ℝ) ^ 4 := by
    push_cast
    have h1 : (l : ℝ) * u ≤ N * N := mul_le_mul hlNr huNr (by linarith) (by linarith)
    have h2 : (6 : ℝ) ≤ N * N := by nlinarith
    have h3 : 0 ≤ (l : ℝ) * u := by positivity
    have h4 := mul_nonneg (sub_nonneg.mpr h2) h3
    have h5 := mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg (by linarith : (0 : ℝ) ≤ N)
      (by linarith : (0 : ℝ) ≤ N))
    nlinarith
  calc Real.log (2 * ((l * 3 : ℕ) : ℝ) * (u : ℝ)) ≤ Real.log ((N : ℝ) ^ 4) :=
        Real.log_le_log (by positivity) hprod
    _ = 4 * Real.log N := by rw [Real.log_pow]; norm_num
lemma pair_progression3 (hGRH : DirichletLZerosOnLine) :
    ∃ B : ℝ, 0 < B ∧ ∀ N h l r : ℕ, 3 ≤ N → h < N → 1 ≤ l → l ≤ N → Nat.Coprime l h →
      Nat.Coprime l 3 → (r = 1 ∨ r = 2) →
      |(∑ k ∈ (Icc 1 (N - h)).filter (fun k => k % 3 = r),
          if l ∣ k + h then ArithmeticFunction.vonMangoldt k else 0) -
        ((N - h : ℕ) : ℝ) / (2 * (l.totient : ℝ))| ≤ B * Real.sqrt N * Real.log N ^ 2 := by
  obtain ⟨K, hK, hprog⟩ := GoldbachBridge.GRHTransfer.vonMangoldt_progression_bound hGRH
  refine ⟨16 * K + 3, by positivity, ?_⟩
  intro N h l r hN hhN hl hlN hcoph hcop3 hr
  have hN2 : 2 ≤ N := by omega
  have : NeZero (l * 3) := ⟨by omega⟩
  have hbase := Linnik5Sel.one_le_three_sqrt_log_sq hN2
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hsq : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hφ : (1 : ℝ) ≤ (l.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
  obtain ⟨c, hcc, hclass⟩ := class_exists hl hcoph hcop3 hr
  have hφ3 : (((l * 3).totient : ℕ) : ℝ) = 2 * (l.totient : ℝ) := by
    rw [Nat.totient_mul hcop3, Nat.totient_prime Nat.prime_three]
    push_cast
    ring
  rcases Nat.lt_or_ge (N - h) 2 with hu | hu
  · have hu1 : N - h = 1 := by omega
    have hzero : (∑ k ∈ (Icc 1 (N - h)).filter (fun k => k % 3 = r),
        if l ∣ k + h then ArithmeticFunction.vonMangoldt k else 0) = 0 := by
      refine sum_eq_zero fun k hk => ?_
      have hk1 : k = 1 := by
        have := mem_Icc.mp (mem_filter.mp hk).1
        omega
      subst hk1
      simp
    rw [hzero, zero_sub, abs_neg, hu1, Nat.cast_one, abs_of_nonneg (by positivity)]
    calc (1 : ℝ) / (2 * l.totient) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      _ ≤ 3 * Real.sqrt N * Real.log N ^ 2 := hbase
      _ ≤ (16 * K + 3) * Real.sqrt N * Real.log N ^ 2 := by nlinarith
  · have hP := hprog (l * 3) c hcc ((N - h : ℕ) : ℝ) (by exact_mod_cast hu)
    rw [Nat.floor_natCast, sum_filter, hφ3] at hP
    have hsum : (∑ k ∈ (Icc 1 (N - h)).filter (fun k => k % 3 = r),
        if l ∣ k + h then ArithmeticFunction.vonMangoldt k else 0) =
        ∑ k ∈ Icc 1 (N - h), if k ≡ c [MOD l * 3] then ArithmeticFunction.vonMangoldt k else 0 := by
      rw [sum_filter]
      refine sum_congr rfl fun k _ => ?_
      by_cases hk : k ≡ c [MOD l * 3]
      · obtain ⟨h1, h2⟩ := (hclass k).mpr hk
        rw [if_pos hk, if_pos h1, if_pos h2]
      · rw [if_neg hk]
        by_cases h1 : k % 3 = r
        · rw [if_pos h1, if_neg (fun h2 => hk ((hclass k).mp ⟨h1, h2⟩))]
        · rw [if_neg h1]
    rw [hsum]
    refine hP.trans ?_
    have hsy : Real.sqrt ((N - h : ℕ) : ℝ) ≤ Real.sqrt N :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le N h)
    have hl3 := log_mul_three_le hN hl hlN (by omega : 1 ≤ N - h) (Nat.sub_le N h)
    have hl0 : 0 ≤ Real.log (2 * ((l * 3 : ℕ) : ℝ) * ((N - h : ℕ) : ℝ)) := by
      apply Real.log_nonneg
      have h1 : (1 : ℝ) ≤ ((l * 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ l * 3)
      have h2 : (1 : ℝ) ≤ ((N - h : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - h)
      nlinarith
    have hl2 : Real.log (2 * ((l * 3 : ℕ) : ℝ) * ((N - h : ℕ) : ℝ)) ^ 2 ≤
        16 * Real.log N ^ 2 := by
      have := pow_le_pow_left₀ hl0 hl3 2
      nlinarith
    calc K * Real.sqrt ((N - h : ℕ) : ℝ) *
          Real.log (2 * ((l * 3 : ℕ) : ℝ) * ((N - h : ℕ) : ℝ)) ^ 2
        ≤ K * Real.sqrt N * (16 * Real.log N ^ 2) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hsy hK.le) hl2 (sq_nonneg _)
          positivity
      _ ≤ (16 * K + 3) * Real.sqrt N * Real.log N ^ 2 := by nlinarith
lemma jtPairs3_mul_log_le (N h r z : ℕ) {y : ℝ} (hy : 1 < y) (hzy : (z : ℝ) ≤ y) :
    (jtPairs3 N h r : ℝ) * Real.log y ≤ y * Real.log y + siftedPairs3 N h r z := by
  have hly : 0 < Real.log y := Real.log_pos hy
  unfold jtPairs3
  set P := (Icc 1 N).filter
    (fun p => p % 3 = r ∧ p.Prime ∧ (p + h).Prime ∧ p + h ≤ N) with hP
  have hsplit := card_filter_add_card_filter_not (s := P) (fun p : ℕ => (p : ℝ) ≤ y)
  have hsmall : ((P.filter (fun p : ℕ => (p : ℝ) ≤ y)).card : ℝ) ≤ y := by
    have hsub : P.filter (fun p : ℕ => (p : ℝ) ≤ y) ⊆ Icc 1 ⌊y⌋₊ := by
      intro p hp
      obtain ⟨hpP, hpy⟩ := mem_filter.mp hp
      have hp1 : 1 ≤ p := (mem_Icc.mp (mem_filter.mp hpP).1).1
      exact mem_Icc.mpr ⟨hp1, Nat.le_floor hpy⟩
    calc ((P.filter (fun p : ℕ => (p : ℝ) ≤ y)).card : ℝ) ≤ ((Icc 1 ⌊y⌋₊).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ = (⌊y⌋₊ : ℝ) := by simp
      _ ≤ y := Nat.floor_le (by linarith)
  have hlarge : ((P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y)).card : ℝ) * Real.log y ≤
      siftedPairs3 N h r z := by
    calc ((P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y)).card : ℝ) * Real.log y
        = ∑ p ∈ P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y), Real.log y := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y), ArithmeticFunction.vonMangoldt p := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨hpP, hpy⟩ := mem_filter.mp hp
          have hpr : p.Prime := (mem_filter.mp hpP).2.2.1
          rw [ArithmeticFunction.vonMangoldt_apply_prime hpr]
          exact Real.log_le_log (by linarith) (le_of_lt (not_le.mp hpy))
      _ ≤ siftedPairs3 N h r z := by
          unfold siftedPairs3
          apply sum_le_sum_of_subset_of_nonneg
          · intro p hp
            obtain ⟨hpP, hpy⟩ := mem_filter.mp hp
            obtain ⟨hpI, hp3, _, hph, hphN⟩ := mem_filter.mp hpP
            have hp1 := (mem_Icc.mp hpI).1
            have hzp : (z : ℝ) < p := lt_of_le_of_lt hzy (not_le.mp hpy)
            have hzp' : z < p := by exact_mod_cast hzp
            exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp1, by omega⟩, hp3, hph, by omega⟩
          · intro k _ _
            exact ArithmeticFunction.vonMangoldt_nonneg
  have hcard : (P.card : ℝ) = ((P.filter (fun p : ℕ => (p : ℝ) ≤ y)).card : ℝ) +
      ((P.filter (fun p : ℕ => ¬ (p : ℝ) ≤ y)).card : ℝ) := by
    exact_mod_cast hsplit.symm
  rw [hcard, add_mul]
  have := mul_le_mul_of_nonneg_right hsmall hly.le
  linarith
theorem sieve_upper3_of (hGRH : DirichletLZerosOnLine) :
    ∃ K : ℝ, 0 < K ∧ ∀ (N h r z : ℕ) (ξ : ℕ → ℝ),
      0 < h → h < N → 3 ≤ N → (r = 1 ∨ r = 2) → 1 ≤ z → z ^ 2 ≤ N → ξ 1 = 1 →
      (∀ d, ξ d ≠ 0 → d ∈ sieveSupport (3 * h) z) → (∀ d, |ξ d| ≤ 1) →
      siftedPairs3 N h r z ≤ ((N - h : ℕ) : ℝ) / 2 * selbergForm (3 * h) z ξ +
        K * (z : ℝ) ^ 2 * Real.sqrt N * Real.log N ^ 2 := by
  obtain ⟨B, hB, hpair⟩ := pair_progression3 hGRH
  refine ⟨B, hB, ?_⟩
  intro N h r z ξ hh hhN hN hr hz hzN hξ1 _ hξabs
  have hE : 0 ≤ B * Real.sqrt N * Real.log N ^ 2 := by
    have := Real.log_natCast_nonneg N
    positivity
  have hterm : ∀ d₁ ∈ sieveSupport (3 * h) z, ∀ d₂ ∈ sieveSupport (3 * h) z,
      ξ d₁ * ξ d₂ * (∑ k ∈ (Icc 1 (N - h)).filter (fun k => k % 3 = r),
        if Nat.lcm d₁ d₂ ∣ k + h then ArithmeticFunction.vonMangoldt k else 0) ≤
      ((N - h : ℕ) : ℝ) / 2 * (ξ d₁ * ξ d₂ / ((Nat.lcm d₁ d₂).totient : ℝ)) +
        B * Real.sqrt N * Real.log N ^ 2 := by
    intro d₁ hd₁ d₂ hd₂
    have hp₁ := Linnik5Sel.pos_of_mem hd₁
    have hp₂ := Linnik5Sel.pos_of_mem hd₂
    have hl1 : 1 ≤ Nat.lcm d₁ d₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hp₁.ne' hp₂.ne')
    have hdvd : Nat.lcm d₁ d₂ ∣ d₁ * d₂ := Nat.lcm_dvd (dvd_mul_right d₁ d₂) (dvd_mul_left d₂ d₁)
    have hlN : Nat.lcm d₁ d₂ ≤ N := by
      have h1 : Nat.lcm d₁ d₂ ≤ d₁ * d₂ := Nat.le_of_dvd (Nat.mul_pos hp₁ hp₂) hdvd
      have h2 : d₁ * d₂ ≤ z * z :=
        Nat.mul_le_mul (Linnik5Sel.le_of_mem hd₁) (Linnik5Sel.le_of_mem hd₂)
      exact h1.trans (h2.trans (by rw [← sq]; exact hzN))
    have hcop : Nat.Coprime (Nat.lcm d₁ d₂) (3 * h) :=
      Nat.Coprime.coprime_dvd_left hdvd
        (Nat.Coprime.mul_left (Linnik5Sel.coprime_of_mem hd₁) (Linnik5Sel.coprime_of_mem hd₂))
    have hcoph : Nat.Coprime (Nat.lcm d₁ d₂) h := hcop.coprime_mul_left_right
    have hcop3 : Nat.Coprime (Nat.lcm d₁ d₂) 3 := hcop.coprime_mul_right_right
    have hP := hpair N h (Nat.lcm d₁ d₂) r hN hhN hl1 hlN hcoph hcop3 hr
    have hξξ : |ξ d₁ * ξ d₂| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (hξabs d₁) (abs_nonneg _) (hξabs d₂)
    set A := ∑ k ∈ (Icc 1 (N - h)).filter (fun k => k % 3 = r),
      if Nat.lcm d₁ d₂ ∣ k + h then ArithmeticFunction.vonMangoldt k else 0 with hA
    have hsplit : ξ d₁ * ξ d₂ * A =
        ((N - h : ℕ) : ℝ) / 2 * (ξ d₁ * ξ d₂ / ((Nat.lcm d₁ d₂).totient : ℝ)) +
        ξ d₁ * ξ d₂ * (A - ((N - h : ℕ) : ℝ) / (2 * ((Nat.lcm d₁ d₂).totient : ℝ))) := by
      ring
    have herr : ξ d₁ * ξ d₂ *
        (A - ((N - h : ℕ) : ℝ) / (2 * ((Nat.lcm d₁ d₂).totient : ℝ))) ≤
        B * Real.sqrt N * Real.log N ^ 2 := by
      calc _ ≤ |ξ d₁ * ξ d₂ *
            (A - ((N - h : ℕ) : ℝ) / (2 * ((Nat.lcm d₁ d₂).totient : ℝ)))| := le_abs_self _
        _ = |ξ d₁ * ξ d₂| *
            |A - ((N - h : ℕ) : ℝ) / (2 * ((Nat.lcm d₁ d₂).totient : ℝ))| := abs_mul _ _
        _ ≤ 1 * (B * Real.sqrt N * Real.log N ^ 2) :=
            mul_le_mul hξξ hP (abs_nonneg _) zero_le_one
        _ = B * Real.sqrt N * Real.log N ^ 2 := one_mul _
    rw [hsplit]
    linarith
  have hcard : ((sieveSupport (3 * h) z).card : ℝ) ≤ z := by
    exact_mod_cast Linnik5Sel.card_support_le (3 * h) z
  have hcard0 : (0 : ℝ) ≤ (sieveSupport (3 * h) z).card := Nat.cast_nonneg _
  calc siftedPairs3 N h r z
      ≤ ∑ k ∈ (Icc 1 (N - h)).filter (fun k => k % 3 = r), ArithmeticFunction.vonMangoldt k *
          (∑ d ∈ sieveSupport (3 * h) z, if d ∣ k + h then ξ d else 0) ^ 2 :=
        sifted3_le_majorant hz hξ1
    _ = ∑ d₁ ∈ sieveSupport (3 * h) z, ∑ d₂ ∈ sieveSupport (3 * h) z, ξ d₁ * ξ d₂ *
          ∑ k ∈ (Icc 1 (N - h)).filter (fun k => k % 3 = r),
            (if Nat.lcm d₁ d₂ ∣ k + h then ArithmeticFunction.vonMangoldt k else 0) :=
        expand_general _ _ _ _ _
    _ ≤ ∑ d₁ ∈ sieveSupport (3 * h) z, ∑ d₂ ∈ sieveSupport (3 * h) z,
          (((N - h : ℕ) : ℝ) / 2 * (ξ d₁ * ξ d₂ / ((Nat.lcm d₁ d₂).totient : ℝ)) +
            B * Real.sqrt N * Real.log N ^ 2) :=
        sum_le_sum fun d₁ hd₁ => sum_le_sum fun d₂ hd₂ => hterm d₁ hd₁ d₂ hd₂
    _ = ((N - h : ℕ) : ℝ) / 2 * selbergForm (3 * h) z ξ +
          ((sieveSupport (3 * h) z).card : ℝ) * (((sieveSupport (3 * h) z).card : ℝ) *
            (B * Real.sqrt N * Real.log N ^ 2)) := by
        unfold selbergForm
        simp_rw [mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ ((N - h : ℕ) : ℝ) / 2 * selbergForm (3 * h) z ξ +
          (z : ℝ) * ((z : ℝ) * (B * Real.sqrt N * Real.log N ^ 2)) := by
        gcongr
    _ = ((N - h : ℕ) : ℝ) / 2 * selbergForm (3 * h) z ξ +
          B * (z : ℝ) ^ 2 * Real.sqrt N * Real.log N ^ 2 := by ring
end
end Goldbach.Linnik4Sel
end

section
namespace Goldbach
open Filter Finset Linnik Linnik5 Linnik4
open scoped Classical Topology
noncomputable section
namespace Linnik4Sel
lemma shiftFactor_three_mul {h : ℕ} (hh : 0 < h) :
    shiftFactor (3 * h) = 2 * shiftFactor3 h := by
  unfold shiftFactor shiftFactor3
  have hset : (3 * h).primeFactors.filter (2 < ·) =
      insert 3 (h.primeFactors.filter (3 < ·)) := by
    ext p
    simp only [mem_filter, mem_insert, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, hdvd, _⟩, hp2⟩
      rcases (Nat.Prime.dvd_mul hp).mp hdvd with h3 | hh'
      · left
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3
      · by_cases hp3 : p = 3
        · left
          exact hp3
        · right
          exact ⟨⟨hp, hh', hh.ne'⟩, by omega⟩
    · rintro (rfl | ⟨⟨hp, hdvd, _⟩, hp3⟩)
      · exact ⟨⟨Nat.prime_three, dvd_mul_right 3 h, by omega⟩, by norm_num⟩
      · exact ⟨⟨hp, Dvd.dvd.mul_left hdvd 3, by omega⟩, by omega⟩
  rw [hset, prod_insert (by simp)]
  norm_num
end Linnik4Sel
theorem lk4_pair_bound3_of (hlow : lk5_mass_lower) (hsplit : lk5_mass_split)
    (hweights : lk5_selberg_weights) : lk4_pair_bound3 := by
  intro hGRH ε hε
  obtain ⟨K, hK, hup⟩ := Linnik4Sel.sieve_upper3_of hGRH
  have hC₂ : (6601 / 10000 : ℝ) < C₂ := lk_twin_of.2.1
  set δ : ℝ := min (1 / 100) (ε / 1000) with hδdef
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 100 := min_le_left _ _
  have hδε : δ ≤ ε / 1000 := min_le_right _ _
  have hc : (0 : ℝ) < 33 / 200 * ε := by positivity
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hlow δ hδ)
  have hθ : 0 < 1 / 4 - δ := by linarith
  have tS : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 4 - δ)) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  have tL : Tendsto (fun N : ℕ => Real.log N) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp ((eventually_ge_atTop 3).and
    ((tS.eventually_ge_atTop (max 2 (T₀ : ℝ))).and
      ((tL.eventually_ge_atTop (1 / δ)).and
        (tL.eventually_ge_atTop (256 * (1 + 2 * K) / (33 / 200 * ε * δ ^ 4))))))
  refine ⟨N₀, fun N hN h r hh hhN heven hr _hrh => ?_⟩
  obtain ⟨hN3, hs, hL1, hL2⟩ := hN₀ N hN
  have hN2 : 2 ≤ N := by omega
  obtain ⟨hz1, hzT, hzN, hzy, hy1, hly, hlz, herr⟩ :=
    Linnik5Sel.params_of hδ hδ1 hK hc hN2 hs hL1 hL2
  have h3h : 0 < 3 * h := by omega
  obtain ⟨ξ, hξ1, hξsupp, hξabs, hform⟩ :=
    hweights (3 * h) ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ h3h hz1
  have hsp := hup N h r ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ ξ hh hhN hN3 hr hz1 hzN hξ1 hξsupp hξabs
  have hHm := Linnik5Sel.sieveMass_pos (h := 3 * h) hz1
  have hsf := Linnik5Sel.shiftFactor_ge_one (3 * h)
  have hm1 := hT₀ ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ hzT
  have hm2 := hsplit (3 * h) ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ h3h (heven.mul_left 3)
  have hmass : (1 - δ) * Real.log ((⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ : ℕ) : ℝ) ≤
      (2 * C₂ * shiftFactor (3 * h)) * sieveMass (3 * h) ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ := by
    calc _ ≤ 2 * C₂ * ∑ d ∈ Icc 1 ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊, hWeight d := hm1
      _ ≤ 2 * C₂ * (shiftFactor (3 * h) * sieveMass (3 * h) ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊) :=
          mul_le_mul_of_nonneg_left hm2 (by linarith)
      _ = _ := by ring
  have hsp' : Linnik4Sel.siftedPairs3 N h r ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ ≤
      ((N : ℝ) / 2) * (1 / sieveMass (3 * h) ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊) +
        K * ((⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ : ℕ) : ℝ) ^ 2 * Real.sqrt N * Real.log N ^ 2 := by
    have h1 : ((N - h : ℕ) : ℝ) / 2 * selbergForm (3 * h) ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ ξ ≤
        ((N : ℝ) / 2) * (1 / sieveMass (3 * h) ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊) := by
      calc _ ≤ ((N - h : ℕ) : ℝ) / 2 * (1 / sieveMass (3 * h) ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊) :=
            mul_le_mul_of_nonneg_left hform (by positivity)
        _ ≤ _ := by
            apply mul_le_mul_of_nonneg_right _ (one_div_pos.mpr hHm).le
            have : ((N - h : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N h
            linarith
    linarith
  have hcount := Linnik4Sel.jtPairs3_mul_log_le N h r ⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ hy1 hzy
  have hA : (132 / 100 : ℝ) ≤ 2 * C₂ * shiftFactor (3 * h) := by
    have : C₂ ≤ C₂ * shiftFactor (3 * h) := le_mul_of_one_le_right (by linarith) hsf
    linarith
  have hL0 : 0 < Real.log N := by
    have : 0 < 1 / δ := by positivity
    linarith
  have hN0 : (0 : ℝ) < (N : ℝ) / 2 := by
    have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity
  have herr' : (N : ℝ) / (N : ℝ) ^ δ +
      K * ((⌊(N : ℝ) ^ (1 / 4 - δ)⌋₊ : ℕ) : ℝ) ^ 2 * Real.sqrt N * Real.log N ^ 2 /
        Real.log ((N : ℝ) / (N : ℝ) ^ δ) ≤ 33 / 100 * ε * ((N : ℝ) / 2) / Real.log N ^ 2 := by
    have e : 33 / 100 * ε * ((N : ℝ) / 2) / Real.log N ^ 2 =
        33 / 200 * ε * N / Real.log N ^ 2 := by ring
    rw [e]
    exact herr
  have hfin := Linnik5Sel.final_bound hε hδ hδ1 hδε hN0 hL0 hA hHm hcount hsp' hmass hlz hly herr'
  have hsf3 := Linnik4Sel.shiftFactor_three_mul hh
  calc (jtPairs3 N h r : ℝ)
      ≤ (4 + ε / 2) * (2 * C₂ * shiftFactor (3 * h)) * ((N : ℝ) / 2) / Real.log N ^ 2 := hfin
    _ = (selbergC₁ + ε) * C₂ * (N : ℝ) / (Real.log N) ^ 2 * shiftFactor3 h := by
        rw [hsf3]
        unfold selbergC₁
        ring
theorem lk4_pair_bound3_closed : lk4_pair_bound3 :=
  lk4_pair_bound3_of lk5_mass_lower_of lk5_mass_split_of lk5_selberg_weights_of
end
end Goldbach
end
