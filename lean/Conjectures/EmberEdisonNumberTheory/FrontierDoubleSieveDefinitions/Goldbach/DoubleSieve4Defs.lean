import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateSoundness.Goldbach.Ds4NumericDefinitions
import Conjectures.EmberEdisonNumberTheory.FrontierDoubleSieveDefinitions.Goldbach.DoubleSieveDefs
import Conjectures.EmberEdisonNumberTheory.FrontierDoubleSieveDefinitions.Goldbach.EnergyKDefs

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve4Defs (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset Filter
open scoped Classical Interval Topology

noncomputable section

def ds4Theta : ℝ := 83 / 641
def ds4Level : ℝ := 362 / 641

structure DS4Params where
  a : ℝ
  gap : ds4Theta < a
  a_le_third : a ≤ 1 / 3

def DS4Params.layoutProxy (p : DS4Params) : SRParams2 where
  t := 1 / 4
  a := 1 / 4 + min (p.a - ds4Theta) (1 / 15)
  threshold_lt := by norm_num [sr2T₀]
  t_lt_a := lt_add_of_pos_right _ (lt_min (sub_pos.mpr p.gap) (by norm_num))
  a_le_third := by linarith only [min_le_right (p.a - ds4Theta) (1 / 15 : ℝ)]

def DS4Params.primeSide (p : DS4Params) : SRParams := p.layoutProxy.primeSide

def ds4Cell (n q : ℕ) : ℕ := ⌊641 * Real.log q / Real.log n⌋₊

def ds4Coeff (τ : DSTable) (plus : Bool) (X n d : ℕ) : ℝ :=
  if n ≤ 1 ∨ d = 0 ∨ (∃ q ∈ d.primeFactors, q < sr2Z X ds4Theta) then 0
  else if d = 1 then 1
  else (if Squarefree d ∧ d ^ 641 ≤ n ^ 362 then
          (ds4Num τ (d.primeFactorsList.map (ds4Cell n)) : ℝ) / 100000000 else 0) +
       (if plus then 1 else -1) *
        ((if d.Prime ∧ dsRoot X d then 1024 else 0) +
         (if d.sqrt.Prime ∧ d.sqrt ^ 2 = d ∧ 2 * (ds4Cell n d.sqrt + 1) ≤ 362 then 1024 else 0))

def ds4W (τ : DSTable) (plus : Bool) (X n : ℕ) : ℝ :=
  if n ∈ dsIv plus X then Real.log (x X) * srPhi (sr2Z X ds4Theta) n *
    ∑ d ∈ n.divisors, ds4Coeff τ plus X n d else 0

def ds4CellX (X : ℕ) (t : ℝ) : ℕ := ⌊641 * Real.log t / Real.log (x X)⌋₊

def ds4Thin (X : ℕ) (t : ℝ) : Prop := x X ^ (((ds4CellX X t : ℝ) + 1) / 641) ≤ 4 * t

def ds4RMax : ℝ := 256

def ds4Psi (τ : DSTable) (X k : ℕ) (ts : List ℝ) : ℝ :=
  (ds4RNum τ k (ts.map (ds4CellX X)) : ℝ) / 100000000 +
    ds4RMax * ((ts.countP fun t => decide (ds4Thin X t) : ℕ) : ℝ)

def ds4Ord2 (τ : DSTable) (X n : ℕ) : ℝ :=
  ∑ p₁ ∈ n.primeFactors, ∑ p₂ ∈ n.primeFactors,
    if p₁ * p₂ = n ∧ sr2Z X ds4Theta ≤ min p₁ p₂ then ds4Psi τ X 2 [(p₁ : ℝ), (p₂ : ℝ)] else 0

def ds4Ord5 (τ : DSTable) (X n : ℕ) : ℝ :=
  ∑ p₁ ∈ n.primeFactors, ∑ p₂ ∈ n.primeFactors, ∑ p₃ ∈ n.primeFactors,
    ∑ p₄ ∈ n.primeFactors, ∑ p₅ ∈ n.primeFactors,
      if p₁ * p₂ * p₃ * p₄ * p₅ = n ∧
          sr2Z X ds4Theta ≤ min p₁ (min p₂ (min p₃ (min p₄ p₅))) then
        ds4Psi τ X 5 [(p₁ : ℝ), (p₂ : ℝ), (p₃ : ℝ), (p₄ : ℝ), (p₅ : ℝ)] else 0

def ds4R2 (τ : DSTable) (X n : ℕ) : ℝ := Real.log (x X) / 2 * dsRw X n * ds4Ord2 τ X n
def ds4R5 (τ : DSTable) (X n : ℕ) : ℝ := Real.log (x X) / 120 * dsRw X n * ds4Ord5 τ X n

def ds4R (τ : DSTable) (X n : ℕ) : ℝ := ds4R2 τ X n + ds4R5 τ X n

def ds4Cont2 (τ : DSTable) (X : ℕ) (y : ℝ) : ℝ :=
  ∫ t₁ in (sr2Z X ds4Theta : ℝ)..x X, ∫ t₂ in (sr2Z X ds4Theta : ℝ)..x X,
    if t₁ * t₂ ≤ y then ds4Psi τ X 2 [t₁, t₂] / (Real.log t₁ * Real.log t₂) else 0

def ds4Cont5 (τ : DSTable) (X : ℕ) (y : ℝ) : ℝ :=
  ∫ t₁ in (sr2Z X ds4Theta : ℝ)..x X, ∫ t₂ in (sr2Z X ds4Theta : ℝ)..x X,
    ∫ t₃ in (sr2Z X ds4Theta : ℝ)..x X, ∫ t₄ in (sr2Z X ds4Theta : ℝ)..x X,
      ∫ t₅ in (sr2Z X ds4Theta : ℝ)..x X,
        if t₁ * t₂ * t₃ * t₄ * t₅ ≤ y then
          ds4Psi τ X 5 [t₁, t₂, t₃, t₄, t₅] /
            (Real.log t₁ * Real.log t₂ * Real.log t₃ * Real.log t₄ * Real.log t₅) else 0

def ds4Rho2 (τ : DSTable) (X n : ℕ) : ℝ :=
  Real.log (x X) / 2 * dsRw X n * (ds4Cont2 τ X n - ds4Cont2 τ X ((n : ℝ) - 1))
def ds4Rho5 (τ : DSTable) (X n : ℕ) : ℝ :=
  Real.log (x X) / 120 * dsRw X n * (ds4Cont5 τ X n - ds4Cont5 τ X ((n : ℝ) - 1))
def ds4Rho (τ : DSTable) (X n : ℕ) : ℝ := ds4Rho2 τ X n + ds4Rho5 τ X n

def ds4fR (τ : DSTable) (X : ℕ) (p₀ : SRParams) (n : ℕ) : ℂ :=
  if n ∈ Icc 1 (Y X) then ((ds4R τ X n - ds4Rho τ X n * modelR (srR₀ X p₀) n : ℝ) : ℂ) else 0

def ds4FR (τ : DSTable) (X : ℕ) (p₀ : SRParams) : ℝ → ℂ := expSum (ds4fR τ X p₀) (Y X)

def ds4StepRk (R ρ : DSTable → ℕ → ℕ → ℝ) (τ : DSTable) (X d : ℕ) (α : ℝ) : ℂ :=
  expSum (fun n => ((R τ X n : ℝ) : ℂ) - ((ρ τ X n : ℝ) : ℂ) * unitDensity d n) (Y X) α
def ds4StepR (τ : DSTable) (X d : ℕ) (α : ℝ) : ℂ := ds4StepRk ds4R ds4Rho τ X d α

def ds4Targets (X : ℕ) (p : DS4Params) (A : Finset ℕ) : Prop :=
  A ⊆ dsTargetSet X ∧ A.card = ⌈x X ^ p.a⌉₊

abbrev DS4Whole := ℕ → DS4Params → ℝ → ℂ

def ds4PrimeWhole : DS4Whole := fun X p => srF₀ X p.primeSide
def ds4RWhole (τ : DSTable) : DS4Whole := fun X p => ds4FR τ X p.primeSide
def ds4RStep (τ : DSTable) : DSStep := fun X d => ds4StepR τ X d

def ds4WholeNorm (F : DS4Whole) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ p : DS4Params, sr2Eventually fun X =>
    gridMean (P X) (grid (P X)) (F X p) ≤ C * x X * L X ^ 2

def ds4WholeLow (F : DS4Whole) : Prop :=
  ∀ p : DS4Params, sr2Eventually fun X => ∀ A : Finset ℕ, ds4Targets X p A →
    gridMean (P X) ((srSpec X A).filter fun k => ¬ srBmin X p.primeSide ≤ B_k X k) (F X p) ≤
      x X ^ (1 - (1 / 200 : ℝ))

def ds4WholeEnv (F : DS4Whole) (St : DSStep) (e : DS4Params → ℝ) : Prop :=
  ∀ p : DS4Params, sr2Eventually fun X => ∀ k ∈ grid (P X), srBmin X p.primeSide ≤ B_k X k →
    ∀ d : ℕ, 1 ≤ d → d ≤ X →
      ‖F X p (α_k X k) - St X d (α_k X k)‖ ≤ x X ^ e p * (x X / B_k X k)

def ds4F (s : ℝ) : ℝ := dsOmega (s / ds4Theta) / ds4Theta

def ds4_rough_layers : Prop :=
  DirichletLZerosOnLine → ∀ b c s₀ : ℝ, 0 < b → b < c → c ≤ 1 → ds4Theta < s₀ → s₀ ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ s ∈ Set.Icc s₀ 1, ∀ j ∈ Icc 1 7,
      let y := x X ^ s
      |Real.log (x X) * sr2LengthCount X ds4Theta y b c j / ((c-b)*y) -
        sr2Layer j (s/ds4Theta) / ds4Theta| ≤ C / L X

def ds4_rough_count : Prop :=
  DirichletLZerosOnLine → ∀ b c s₀ : ℝ, 0 < b → b < c → c ≤ 1 → ds4Theta < s₀ → s₀ ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ s ∈ Set.Icc s₀ 1,
      let y := x X ^ s
      |Real.log (x X) * sr2RoughCount X ds4Theta y b c / ((c-b)*y) - ds4F s| ≤ C / L X

def ds4IntBox (g : ℝ → ℝ) : List ℕ → ℝ → ℝ
  | [], s => g s
  | b::bs, s => ∫ u in (b:ℝ)/641..((b:ℝ)+1)/641, ds4IntBox g bs (s-u) / u

def ds4Clip (s : ℝ) : ℝ := if 279 / 641 ≤ s then ds4F s else 0

def ds4BoxCoeff (τ : DSTable) (b : List ℕ) : ℝ := (ds4Num τ b : ℝ) / (100000000 * (dsSym b : ℝ))

def ds4Lin (τ : DSTable) : ℝ := (ds4MarkBoxes.map fun b => ds4BoxCoeff τ b * ds4IntBox ds4Clip b 1).sum
def ds4Limit (τ : DSTable) : ℝ := ds4F 1 + ds4Lin τ

def ds4_grid_error : Prop :=
  ds_delay → ∀ f : ℕ → ℕ, ds4GridOK f → ∀ i : ℕ, i ∈ Icc 10624 82048 →
    |ds4F ((i : ℝ) / 82048) - (ds4Gv f i : ℝ)| ≤ (ds4GridErr : ℝ)

def ds4_mean_lower : Prop :=
  ds_delay → ∀ (τ : DSTable) (f : ℕ → ℕ), ds4TableOK τ → ds4GridOK f → ds4MeanLB τ f ≤ ds4Lin τ

def ds4SignsMinus (τ : DSTable) : Prop :=
  sr2Eventually fun X => ∀ n : ℕ,
    (n ∉ dsIv false X → ds4W τ false X n = 0) ∧ |ds4W τ false X n| ≤ 16000 * Real.log (x X) ∧
    (n ∈ dsIv false X → n.Prime → ds4W τ false X n = Real.log (x X)) ∧
    (¬ n.Prime → ds4W τ false X n ≤ ds4R τ X n) ∧
    (ds4W τ false X n ≠ 0 → srPhi (sr2Z X ds4Theta) n = 1)

def ds4SignsPlus (τ : DSTable) : Prop :=
  sr2Eventually fun X => ∀ n : ℕ,
    (n ∉ dsIv true X → ds4W τ true X n = 0) ∧ 0 ≤ ds4W τ true X n ∧
    ds4W τ true X n ≤ 16000 * Real.log (x X) ∧
    (n ∈ dsIv true X → n.Prime → ds4W τ true X n = Real.log (x X)) ∧
    (ds4W τ true X n ≠ 0 → srPhi (sr2Z X ds4Theta) n = 1)

def ds4_signs_minus : Prop := ∀ τ : DSTable, ds4TableOK τ → ds4SignMinus τ → ds4SignsMinus τ
def ds4_signs_plus : Prop := ∀ τ : DSTable, ds4TableOK τ → ds4SignPlus τ → ds4SignsPlus τ

def ds4_R_basic : Prop :=
  ∀ τ : DSTable, ds4TableOK τ → sr2Eventually fun X => ∀ n : ℕ,
    0 ≤ ds4R2 τ X n ∧ 0 ≤ ds4R5 τ X n ∧ ds4R τ X n ≤ 2000 * Real.log (x X) ∧
    (ds4R τ X n ≠ 0 → X / 8 < n ∧ n ≤ X)

def ds4_classes : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, ds4TableOK τ → ∀ (plus : Bool) (p : DS4Params),
    sr2Eventually fun X => ∀ d b lo hi : ℕ, 1 ≤ d → d ≤ srR₀ X p.primeSide →
      dsLo plus X ≤ lo → lo ≤ hi → hi ≤ dsHi plus X →
      ‖classSum (dsWC (ds4W τ plus) X) lo hi d b -
          (dsMassIv (ds4W τ plus) X lo hi : ℂ) * dens d b‖ ≤
        x X ^ (1 - ds4Theta/2 + srEps p.primeSide)

def ds4PrimeBox (X : ℕ) (g : ℝ → ℝ) : List ℕ → List ℕ → ℝ → ℝ
  | [], _, s => g s
  | b::bs, seen, s =>
    ∑ q ∈ (Icc (sr2Z X ds4Theta) (Y X)).filter (fun q =>
      q.Prime ∧ q ∉ seen ∧ ds4Cell X q = b),
      ds4PrimeBox X g bs (q::seen) (s-Real.log q / Real.log (x X)) / q

def ds4_prime_harmonic : Prop :=
  (∀ b ∈ ds4MarkBoxes, ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc (2/5) 1) →
    Tendsto (fun X : ℕ => ds4PrimeBox X g b [] 1) atTop (𝓝 (ds4IntBox g b 1))) ∧
  ∀ u ∈ Set.Icc ds4Theta ds4Level, Tendsto (fun X : ℕ =>
    ∑ q ∈ (Icc 1 (Y X)).filter (fun (q : ℕ) => q.Prime ∧
      (x X / 4)^u ≤ (q:ℝ) ∧ (q:ℝ) ≤ (x X)^u), (q:ℝ)⁻¹) atTop (𝓝 0)

def ds4_marked_mean : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, ds4TableOK τ → ∀ (plus : Bool) (β γ : ℝ),
    (if plus then (1 / 2 : ℝ) else 1 / 4) ≤ β → β < γ → γ ≤ (if plus then (1 : ℝ) else 1 / 2) →
    Tendsto (fun X : ℕ =>
      dsMassIv (ds4W τ plus) X ⌊β * x X⌋₊ ⌊γ * x X⌋₊ / ((γ - β) * x X)) atTop (𝓝 (ds4Limit τ))

def ds4Small (X : ℕ) (p : DS4Params) (e : ℕ) : ℝ :=
  if sr2Smooth X ds4Theta e ∧ (e:ℝ) < srD X p.primeSide then srMu e else 0
def ds4Stop (X : ℕ) (p : DS4Params) (s : ℕ) : Prop :=
  sr2Smooth X ds4Theta s ∧ srD X p.primeSide ≤ (s:ℝ) ∧
    ((s / srLeast X s : ℕ) : ℝ) < srD X p.primeSide
def ds4Rects (plus : Bool) (X : ℕ) (p : DS4Params) : Finset (ℕ × ℕ) :=
  (srSides X ×ˢ srSides X).filter fun b =>
    ∃ v ∈ J_N b.1, ∃ s ∈ J_N b.2, ds4Stop X p s ∧ v*s ∈ dsIv plus X

abbrev DS4Type := ℕ → DS4Params → ℝ → ℂ
abbrev DS4Rectangle := ℕ → DS4Params → (ℕ × ℕ) → ℝ → ℂ

def ds4TypeICoeff (τ : DSTable) (plus : Bool) (X : ℕ) (p : DS4Params) (k u : ℕ) : ℝ :=
  Real.log (x X) * ∑ d ∈ k.divisors, ds4Coeff τ plus X (k*u) d * ds4Small X p (k/d)
def ds4TypeI (τ : DSTable) (plus : Bool) : DS4Type := fun X p α =>
  ∑ k ∈ Icc 1 (Y X), ∑ u ∈ Ioc (dsLo plus X / k) (dsHi plus X / k),
    (ds4TypeICoeff τ plus X p k u : ℂ) * e ((k:ℝ)*u*α)
def ds4Rect (τ : DSTable) (plus : Bool) : DS4Rectangle := fun X p b α =>
  ∑ v ∈ J_N b.1, ∑ s ∈ J_N b.2, if ds4Stop X p s ∧ v*s ∈ dsIv plus X then
    ((Real.log (x X) * srMu s * ∑ d ∈ v.divisors,
      ds4Coeff τ plus X (s*v) d * srPhi (srLeast X s) (v/d) : ℝ) : ℂ) * e ((v:ℝ)*s*α) else 0

def ds4_prefix_identity : Prop :=
  ∀ (X : ℕ) (p : DS4Params), 3 ≤ X → ∀ n ∈ Icc 1 (Y X),
    srPhi (sr2Z X ds4Theta) n = (∑ e ∈ n.divisors, ds4Small X p e) +
      ∑ s ∈ n.divisors.filter (ds4Stop X p), srMu s * srPhi (srLeast X s) (n/s)

def ds4RectSizes (plus : Bool) : Prop :=
  ∀ p : DS4Params, sr2Eventually fun X =>
    (ds4Rects plus X p).card ≤ dyadicLevels (Y X)^2 ∧ ∀ b ∈ ds4Rects plus X p,
    2 ≤ b.1 ∧ 1 ≤ b.2 ∧ b.1*b.2 ≤ Y X ∧
    srD X p.primeSide / 2 < (b.2:ℝ) ∧ (b.2:ℝ) < x X ^ (ds4Theta + srR p.primeSide)
def ds4_rect_sizes : Prop := ∀ plus : Bool, ds4RectSizes plus

def ds4_typeI_coeff : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ τ : DSTable, ds4TableOK τ → ∀ (plus : Bool) (p : DS4Params),
    sr2Eventually fun X => ∀ k ∈ Icc 1 (Y X),
    let U := Ioc (dsLo plus X / k) (dsHi plus X / k)
    (∀ u ∈ U, ds4TypeICoeff τ plus X p k u ≠ 0 → (k:ℝ) ≤ x X ^ (ds4Level + srR p.primeSide)) ∧
    ∃ parts : List ((ℕ × ℕ) × ℝ),
      (parts.map (fun v => |v.2|)).sum ≤ C * Real.log (x X) * (1+(k.divisors.card:ℝ))^3 ∧
      ∀ u ∈ U, ds4TypeICoeff τ plus X p k u =
        (parts.map (fun v => if v.1.1 < u ∧ u ≤ v.1.2 then v.2 else 0)).sum

def ds4Decomp (plus : Bool) (W : DSWeight) (T : DS4Type) (R : DS4Rectangle) : Prop :=
  ∀ p : DS4Params, sr2Eventually fun X => ∀ α : ℝ,
    dsWhat W X α = T X p α + ∑ b ∈ ds4Rects plus X p, R X p b α
def ds4_decomposition : Prop :=
  ∀ (τ : DSTable) (plus : Bool), ds4Decomp plus (ds4W τ plus) (ds4TypeI τ plus) (ds4Rect τ plus)

def ds4Modes (plus : Bool) (R : DS4Rectangle) : Prop :=
  ∀ p : DS4Params, sr2Eventually fun X => ∀ b ∈ ds4Rects plus X p,
    let E := x X ^ srEps p.primeSide
    ∃ T : ℕ → Piece,
      (∀ α : ℝ, R X p b α = ∑ h ∈ range (srCmpMod X), srCmpCoeff X h * (T h).val α) ∧
      (∀ h ∈ range (srCmpMod X), (T h).M = b.1 ∧ (T h).N = b.2 ∧
        ∀ j k : ℕ, ‖(T h).a j k‖ ≤ E ∧ ‖(T h).b j k‖ ≤ E) ∧
      (∑ h ∈ range (srCmpMod X), ‖srCmpCoeff X h‖) ≤ E ∧
      (∑ j ∈ range (U_N b.2), modeWeight b.2 j) ≤ E
def ds4_rect_modes : Prop :=
  ∀ τ : DSTable, ds4TableOK τ → ∀ plus : Bool, ds4Modes plus (ds4Rect τ plus)

def ds4_typeI_level : Prop :=
  ∀ τ : DSTable, ds4TableOK τ → ∀ (plus : Bool) (p : DS4Params),
    sr2Eventually fun X => ∀ k ∈ grid (P X),
    srBmin X p.primeSide ≤ B_k X k → ‖ds4TypeI τ plus X p (α_k X k)‖ ≤
      x X ^ srEps p.primeSide * (x X ^ (ds4Level + srR p.primeSide) + x X / B_k X k)

def ds4TypeMass (T : DS4Type) : Prop :=
  ∀ p : DS4Params, sr2Eventually fun X => ∀ A : Finset ℕ, A.Nonempty → A ⊆ Icc X (Y X) →
    gridMean (P X) (srUpper X A (srBmin X p.primeSide)) (T X p) ≤
      x X ^ (1 + 4*srEps p.primeSide) *
        (x X ^ (ds4Theta + 2*srR p.primeSide) / m A + 1 / srBmin X p.primeSide + 1 / m A)
def ds4_typeI_mass : Prop :=
  ∀ τ : DSTable, ds4TableOK τ → ∀ plus : Bool, ds4TypeMass (ds4TypeI τ plus)

def ds4BoxCount2 {q : ℕ} (χ : DirichletCharacter ℂ q) (lo hi : Fin 2 → ℝ) (n : ℕ) : ℂ :=
  ∑ p₁ ∈ n.primeFactors, ∑ p₂ ∈ n.primeFactors,
    if p₁ * p₂ = n ∧ (∀ i : Fin 2, lo i < (![(p₁ : ℝ), p₂] i) ∧ (![(p₁ : ℝ), p₂] i) ≤ hi i) then
      χ (n : ZMod q) else 0

def ds4BoxCont2 (lo hi : Fin 2 → ℝ) (y : ℝ) : ℝ :=
  ∫ t₁ in (lo 0)..(hi 0), ∫ t₂ in (lo 1)..(hi 1),
    if t₁ * t₂ ≤ y then 1 / (Real.log t₁ * Real.log t₂) else 0

def ds4_box_window2 : Prop :=
  DirichletLZerosOnLine → ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ (X d h : ℕ) [NeZero d]
    (χ : DirichletCharacter ℂ d) (lo hi : Fin 2 → ℝ), 3 ≤ X → d ≤ X → 1 ≤ h → h ≤ X →
    (∀ i, (sr2Z X ds4Theta : ℝ) ≤ lo i + 1 ∧ lo i ≤ hi i ∧ hi i ≤ x X) →
    (χ = 1 → ∀ i, 2 ≤ lo i) →
    (∑ s ∈ Icc (X / 8) (3 * X),
      ‖(∑ n ∈ Ioc s (s + h), ds4BoxCount2 χ lo hi n) -
        (if χ = 1 then ((ds4BoxCont2 lo hi (s + h) - ds4BoxCont2 lo hi s : ℝ) : ℂ) else 0)‖ ^ 2) ≤
      C * L X ^ K * (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (sr2Z X ds4Theta : ℝ) else 0))

def ds4_box_window5 : Prop :=
  DirichletLZerosOnLine → ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ (X d h : ℕ) [NeZero d]
    (χ : DirichletCharacter ℂ d) (lo hi : Fin 5 → ℝ), 3 ≤ X → d ≤ X → 1 ≤ h → h ≤ X →
    (∀ i, (sr2Z X ds4Theta : ℝ) ≤ lo i + 1 ∧ lo i ≤ hi i ∧ hi i ≤ x X) →
    (χ = 1 → ∀ i, 2 ≤ lo i) →
    (∑ s ∈ Icc (X / 8) (3 * X),
      ‖(∑ n ∈ Ioc s (s + h), dsBoxCount χ lo hi n) -
        (if χ = 1 then ((dsBoxCont lo hi (s + h) - dsBoxCont lo hi s : ℝ) : ℂ) else 0)‖ ^ 2) ≤
      C * L X ^ K * (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (sr2Z X ds4Theta : ℝ) else 0))

def ds4StepWindow (R ρ : DSTable → ℕ → ℕ → ℝ) : Prop :=
  DirichletLZerosOnLine → ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ τ : DSTable, ds4TableOK τ →
    ∀ X d length : ℕ, 3 ≤ X → 1 ≤ d → 1 ≤ length → d * length ≤ X →
    gridMean (P X) (grid (P X))
        (fun α => ds4StepRk R ρ τ X d α * negativeBlock length ((d : ℝ) * α)) ≤
      C * x X * L X ^ K * (length + (length : ℝ) ^ 2 / (sr2Z X ds4Theta : ℝ))

def ds4_step_window2 : Prop := ds4StepWindow ds4R2 ds4Rho2
def ds4_step_window5 : Prop := ds4StepWindow ds4R5 ds4Rho5

def ds4_step_window : Prop := ds4StepWindow ds4R ds4Rho

def ds4RhoRegular (ρ : DSTable → ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ τ : DSTable, ds4TableOK τ → sr2Eventually fun X =>
    (∀ n : ℕ, 0 ≤ ρ τ X n ∧ ρ τ X n ≤ C ∧ (ρ τ X n ≠ 0 → X / 8 < n ∧ n ≤ X)) ∧
    (∑ n ∈ Icc 1 (Y X), |ρ τ X (n + 1) - ρ τ X n|) ≤ C

def ds4_rho_regular2 : Prop := ds4RhoRegular ds4Rho2
def ds4_rho_regular5 : Prop := ds4RhoRegular ds4Rho5
def ds4_rho_regular : Prop := ds4RhoRegular ds4Rho

def ds4RhoMass (ρ : DSTable → ℕ → ℕ → ℝ) (k : ℕ) : Prop :=
  ∀ τ : DSTable, ds4TableOK τ → ∀ η : ℝ, 0 < η → sr2Eventually fun X =>
    (∑ n ∈ Icc 1 (Y X), ρ τ X n) ≤ (257 / 256 * ds4RMassK τ k + η) * (x X / 4)

def ds4_rho_mass2 : Prop := ds4RhoMass ds4Rho2 2
def ds4_rho_mass5 : Prop := ds4RhoMass ds4Rho5 5

def ds4_R_norm : Prop := ∀ τ : DSTable, ds4TableOK τ → ds4WholeNorm (ds4RWhole τ)
def ds4_R_low : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, ds4TableOK τ → ds4WholeLow (ds4RWhole τ)
def ds4_R_envelope : Prop :=
  ∀ τ : DSTable, ds4TableOK τ →
    ds4WholeEnv (ds4RWhole τ) (ds4RStep τ) (fun p => 2 * srEps p.primeSide)
def ds4_R_window : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, ds4TableOK τ → dsWholeWindow (ds4RStep τ)

def ds4_prime_whole : Prop :=
  DirichletLZerosOnLine →
    ds4WholeNorm ds4PrimeWhole ∧ ds4WholeLow ds4PrimeWhole ∧
    ds4WholeEnv ds4PrimeWhole dsPrimeStep (fun p => srEps p.primeSide) ∧
    dsWholeWindow dsPrimeStep

def ds4_pointwise : Prop :=
  ∀ τm τp : DSTable, ds4SignsMinus τm → ds4SignsPlus τp → ds4_R_basic →
    ds4TableOK τm → ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
      (addCount (dsWC (ds4W τm false) X) vM (Y X) n).re -
        (addCount (fun j => ((ds4R τm X j : ℝ) : ℂ)) (dsWC (ds4W τp true) X) (Y X) n).re ≤
        C * Real.sqrt (x X) * L X ^ 3

def ds4_model_minus : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, ds4TableOK τ → ds4SignsMinus τ →
    ∀ p : DS4Params, sr2Eventually fun X => ∀ n ∈ Icc X (Y X),
      let R := srR₀ X p.primeSide
      |(addCount (dsWC (ds4W τ false) X) (model R) (Y X) n).re -
          dsMassIv (ds4W τ false) X (X / 4) (X / 2) * singularTrunc R n| ≤
        x X ^ (1 - ds4Theta/2 + srNu p.primeSide + 2*srEps p.primeSide)

def ds4_model_plus : Prop :=
  DirichletLZerosOnLine → ∀ τm τp : DSTable, ds4TableOK τm → ds4TableOK τp → ds4SignsPlus τp →
    ∀ p : DS4Params, sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
      let R := srR₀ X p.primeSide
      |(addCount (fun j => ((ds4Rho τm X j * modelR R j : ℝ) : ℂ))
            (dsWC (ds4W τp true) X) (Y X) n).re -
          singularTrunc R n * ∑ j ∈ Icc 1 (Y X), ds4Rho τm X j * ds4W τp true X (n - j)| ≤
        x X ^ (1 - ds4Theta/2 + srNu p.primeSide + 3*srEps p.primeSide)

def ds4_profile_convolution : Prop :=
  DirichletLZerosOnLine → ∀ τm τp : DSTable, ds4TableOK τm → ds4TableOK τp → ds4SignsPlus τp →
    ∀ η : ℝ, 0 < η → sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
      (∑ j ∈ Icc 1 (Y X), ds4Rho τm X j * ds4W τp true X (n - j)) ≤
        ds4Limit τp * (∑ j ∈ Icc 1 (Y X), ds4Rho τm X j) + η * x X

def ds4Gap (τm τp : DSTable) (c : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ p : DS4Params, sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
    (addCount (dsWC (ds4W τm false) X) (srf₀ X p.primeSide) (Y X) n).re -
      (addCount (ds4fR τm X p.primeSide) (dsWC (ds4W τp true) X) (Y X) n).re ≤ -(c * x X)

def ds4_gap : Prop :=
  ∀ (τm τp : DSTable) (c : ℝ), 0 < c → ds4Certificate τm τp c → ds4Gap τm τp (c / 16)

def ds4Test (τm τp : DSTable) (c : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ p : DS4Params, sr2Eventually fun X => ∀ A : Finset ℕ,
    ds4Targets X p A → c * x X * m A ≤
      srAvg X (grid (P X)) (fun k => dsMixed (ds4PrimeWhole X p) (ds4W τm false) X k *
        ‖gridFourier (Aℤ A) (P X) k‖) +
      srAvg X (grid (P X)) (fun k => dsMixed (ds4RWhole τm X p) (ds4W τp true) X k *
        ‖gridFourier (Aℤ A) (P X) k‖)
def ds4_mixed_test : Prop := ∀ (τm τp : DSTable) (c : ℝ), ds4Gap τm τp c → ds4Test τm τp c

def ds4_weight_norm : Prop :=
  ∀ τ : DSTable, (ds4SignsMinus τ → dsNorm (ds4W τ false)) ∧ (ds4SignsPlus τ → dsNorm (ds4W τ true))

def ds4BranchDead (F : DS4Whole) (W : DSWeight) (c : ℝ) : Prop :=
  ∀ p : DS4Params, sr2Eventually fun X => ∀ A : Finset ℕ, ds4Targets X p A →
    srAvg X (grid (P X)) (fun k => dsMixed (F X p) W X k * ‖gridFourier (Aℤ A) (P X) k‖) <
      c * x X * m A

def ds4_branch : Prop :=
  ∀ (F : DS4Whole) (St : DSStep) (e : DS4Params → ℝ) (plus : Bool) (W : DSWeight) (T : DS4Type)
    (R : DS4Rectangle) (c : ℝ), 0 < c →
    (∀ p : DS4Params, srEps p.primeSide ≤ e p ∧ e p ≤ 2 * srEps p.primeSide) →
    ds4WholeNorm F → ds4WholeLow F → ds4WholeEnv F St e → dsWholeWindow St →
    ds4RectSizes plus → dsNorm W → ds4Decomp plus W T R → ds4Modes plus R → ds4TypeMass T →
    ds4BranchDead F W c

def ds4_no_subset : Prop :=
  ∀ (τm τp : DSTable) (c : ℝ), 0 < c → ds4Test τm τp c →
    ds4BranchDead ds4PrimeWhole (ds4W τm false) (c / 2) →
    ds4BranchDead (ds4RWhole τm) (ds4W τp true) (c / 2) →
    DirichletLZerosOnLine → ∀ p : DS4Params, sr2Eventually fun X =>
      ∀ A : Finset ℕ, ¬ ds4Targets X p A

def ds4_target : Prop :=
  DirichletLZerosOnLine → ∀ θ : ℝ, ds4Theta < θ → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
    ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ

def ds4_target_of_certificate : Prop :=
  ∀ (τm τp : DSTable) (c : ℝ), 0 < c → ds4Certificate τm τp c → ds4_target

def ds4_energy_target : Prop :=
  DirichletLZerosOnLine → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy k A : ℝ) ≥ (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-(ds4Theta + ε))

end

example : ds4Theta = (ds4L0 : ℝ) / ds4H := by norm_num [ds4Theta, ds4L0, ds4H]
example : ds4Level = (1 + ds4Theta) / 2 := by norm_num [ds4Level, ds4Theta]
example : ds4Level = (ds4U : ℝ) / ds4H := by norm_num [ds4Level, ds4U, ds4H]
example : (1 : ℝ) / 8 < ds4Theta ∧ ds4Theta < 1 / 7 ∧ ds4Theta < 2 / 15 := by norm_num [ds4Theta]

example : Nat.gcd 641 362 = 1 ∧ 641 / 1 = 641 ∧ 362 / 1 = 362 ∧ ¬ (362 ∣ 641) := by decide

example : 7 * ds4L0 < ds4H ∧ ds4H < 8 * ds4L0 ∧ 4 * ds4L0 ≤ ds4U - 1 := by decide

example : ∀ b : ℕ, b < 181 → 2 * (b + 1) ≤ ds4U := by
  unfold ds4U
  omega
example : ds4Eligible [83] = true ∧ ds4Eligible [361] = true ∧ ds4Eligible [362] = false := by decide
example : ds4Eligible [83, 83, 83, 112] = true ∧ ds4Eligible [83, 83, 83, 113] = false := by decide
example : ds4Eligible [83, 83, 83, 83, 83] = false ∧ ds4Eligible [82, 89] = false := by decide

example : 1 + 31 * 5 < 256 ∧ 1 + 127 * 5 < 1024 ∧ 1 + 127 * 5 + 14 * 1024 ≤ 16000 := by decide
example : (156 + 5 * 256) + (16 + 2 * 256) ≤ 2000 := by decide

example : 128 * 641 = 82048 ∧ 641 * 10624 = 83 * 82048 ∧ 82048 / (2 * 641) = 64 ∧
    82048 / (2 * 2564) = 16 := by decide
example : (1282 - 724 + 1) * 64 = 35776 ∧ (5128 - 2 * 1447 - 4) * 16 = 35680 ∧ 21249 ≤ 35680 - 10624 := by
  decide

example : (278 : ℚ) / 641 = 279 / 641 - 1 / 641 ∧ (3 : ℚ) * 83 / 641 < 278 / 641 := by norm_num

example : (dsBoxesBetween 1 ds4L0 0 (ds4U - 1)).length = 279 := by decide +kernel
example : (dsBoxesBetween 2 83 0 361).length = 9702 := by decide +kernel
example : (ds4Offsets 3).length = 64 ∧ (ds4Offsets 4).length = 256 := by decide +kernel
example : ds4VolC 2 1 = 1 / 2 ∧ ds4MomC 2 1 = 1 / 3 ∧ ds4VolC 3 1 = 1 / 6 ∧ ds4VolC 3 2 = 5 / 6 ∧
    ds4MomC 3 1 = 1 / 8 ∧ ds4VolC 4 2 = 1 / 2 := by decide +kernel
example : ds4Esym [2, 3, 4] 0 = 1 ∧ ds4Esym [2, 3, 4] 2 = 26 ∧ ds4Esym [2, 3, 4] 3 = 24 := by decide

example : ds4Poly (fun b => if b.length = 1 then -100000000 else 0) false [(83, 1), (557, 1)] = 0 := by
  decide +kernel
example : ds4RNum (fun _ => 0) 5 [128, 128, 128, 128, 128] = 100000000 ∧
    ds4RNum (fun _ => 0) 2 [557, 83] = 100000000 ∧ ds4RNum (fun _ => 0) 5 [129, 128, 128, 128, 128] = 0 := by
  decide +kernel

end Goldbach
