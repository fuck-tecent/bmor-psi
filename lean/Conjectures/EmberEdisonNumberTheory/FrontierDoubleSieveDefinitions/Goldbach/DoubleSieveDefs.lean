import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateSoundness.Goldbach.DoubleSieveNumericDefinitions
import Conjectures.EmberEdisonNumberTheory.FrontierDoubleSieveDefinitions.Goldbach.SieveRange4Defs

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieveDefs (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset Filter
open scoped Classical Interval Topology

def dsH : ℕ := 300

def dsL0 : ℕ := 40

def dsU : ℕ := 170

def dsQ : ℕ := 10000

def dsTabBound : ℕ := 40000

def dsEligible (b : List ℕ) : Bool :=
  (1 ≤ b.length && b.length ≤ 3) && b.all (dsL0 ≤ ·) && b.sum < dsU

def dsNum (τ : DSTable) (cells : List ℕ) : ℤ :=
  let b := sr3Sort cells
  if dsEligible b then τ b else 0

def dsMarkValue (τ : DSTable) (plus : Bool) (v S : List (ℕ × ℕ)) : ℤ :=
  let s : ℤ := ((v.map fun e => e.1 * e.2).sum : ℕ)
  let nf : ℤ := ((v.map Prod.snd).sum : ℕ)
  let bs : ℤ := ((S.map Prod.fst).sum : ℕ)
  let j : ℤ := (S.length : ℕ)
  let hi := min (bs + j) (dsH - s + bs)
  let lo := max bs (dsH - s + bs - (nf - j))
  let a := dsNum τ (S.map Prod.fst)
  if hi ≤ dsU then a else if (dsU : ℤ) ≤ lo then 0 else (if plus then min a 0 else max a 0)

def dsPoly (τ : DSTable) (plus : Bool) (v : List (ℕ × ℕ)) : ℤ :=
  dsQ + (v.sublists.map (dsMarkValue τ plus v)).sum

def dsValid (v : List (ℕ × ℕ)) : Prop :=
  (v.map Prod.fst).Pairwise (· ≤ ·) ∧ 2 ≤ v.length ∧ (v.map Prod.snd).sum ≤ 7 ∧
  (∀ e ∈ v, dsL0 ≤ e.1 ∧ 1 ≤ e.2 ∧ (1 < e.2 → dsU < 2 * (e.1 + 1))) ∧
  (v.map fun e => e.1 * e.2).sum < dsH ∧
  dsH < (v.map fun e => e.1 * e.2).sum + (v.map Prod.snd).sum

def dsFive (v : List (ℕ × ℕ)) : Prop := v.length = 5 ∧ ∀ e ∈ v, e.2 = 1

def dsTableOK (τ : DSTable) : Prop := ∀ b : List ℕ, |τ b| ≤ dsTabBound

def dsSignPlus (τ : DSTable) : Prop := ∀ v : List (ℕ × ℕ), dsValid v → 0 ≤ dsPoly τ true v

def dsSignMinus (τ : DSTable) : Prop :=
  ∀ v : List (ℕ × ℕ), dsValid v → ¬ dsFive v → dsPoly τ false v ≤ 0

def dsRNum (τ : DSTable) (cells : List ℕ) : ℤ :=
  let b := cells.insertionSort (· ≤ ·)
  if b.length = 5 ∧ b.sum < dsH ∧ dsH < b.sum + 5 then
    max (dsPoly τ false (b.map fun c => (c, 1))) 0 else 0

def dsMarkBoxes : List (List ℕ) := [1,2,3].flatMap fun k => dsBoxesBetween k dsL0 0 (dsU - 1)

def dsFiveBoxes : List (List ℕ) := dsBoxesBetween 5 dsL0 (dsH - 4) (dsH - 1)

noncomputable section

def dsTheta : ℝ := 2 / 15
def dsLevel : ℝ := 17 / 30

structure DSParams where
  a : ℝ
  gap : dsTheta < a
  a_le_third : a ≤ 1 / 3

def DSParams.layoutProxy (p : DSParams) : SRParams2 where
  t := 1 / 4
  a := 1 / 4 + min (p.a - dsTheta) (1 / 15)
  threshold_lt := by norm_num [sr2T₀]
  t_lt_a := lt_add_of_pos_right _ (lt_min (sub_pos.mpr p.gap) (by norm_num))
  a_le_third := by linarith only [min_le_right (p.a - dsTheta) (1 / 15 : ℝ)]

def DSParams.primeSide (p : DSParams) : SRParams := p.layoutProxy.primeSide

abbrev DSWeight := ℕ → ℕ → ℝ

def dsCell (n q : ℕ) : ℕ := ⌊300 * Real.log q / Real.log n⌋₊

def dsLo (plus : Bool) (X : ℕ) : ℕ := if plus then X / 2 else X / 4
def dsHi (plus : Bool) (X : ℕ) : ℕ := if plus then X else X / 2

def dsIv (plus : Bool) (X : ℕ) : Finset ℕ := Ioc (dsLo plus X) (dsHi plus X)

def dsRoot (X q : ℕ) : Prop := ∃ j ∈ Icc 2 7, q ^ j ∈ Ioc (X / 4) X

def dsCoeff (τ : DSTable) (plus : Bool) (X n d : ℕ) : ℝ :=
  if n ≤ 1 ∨ d = 0 ∨ (∃ q ∈ d.primeFactors, q < sr2Z X dsTheta) then 0
  else if d = 1 then 1
  else (if Squarefree d ∧ d ^ 30 ≤ n ^ 17 then
          (dsNum τ (d.primeFactorsList.map (dsCell n)) : ℝ) / 10000 else 0) +
       (if plus then 1 else -1) *
        ((if d.Prime ∧ dsRoot X d then 1024 else 0) +
         (if d.sqrt.Prime ∧ d.sqrt ^ 2 = d ∧ 2 * (dsCell n d.sqrt + 1) ≤ 170 then 1024 else 0))

def dsW (τ : DSTable) (plus : Bool) (X n : ℕ) : ℝ :=
  if n ∈ dsIv plus X then Real.log (x X) * srPhi (sr2Z X dsTheta) n *
    ∑ d ∈ n.divisors, dsCoeff τ plus X n d else 0

def dsWC (W : DSWeight) (X n : ℕ) : ℂ := W X n
def dsWhat (W : DSWeight) (X : ℕ) : ℝ → ℂ := expSum (dsWC W X) (Y X)
def dsMassIv (W : DSWeight) (X lo hi : ℕ) : ℝ := ∑ n ∈ Ioc lo hi, W X n

def dsCellX (X : ℕ) (t : ℝ) : ℕ := ⌊300 * Real.log t / Real.log (x X)⌋₊

def dsThin (X : ℕ) (t : ℝ) : Prop := x X ^ (((dsCellX X t : ℝ) + 1) / 300) ≤ 4 * t

def dsRMax : ℝ := 128

def dsPsi (τ : DSTable) (X : ℕ) (ts : List ℝ) : ℝ :=
  (dsRNum τ (ts.map (dsCellX X)) : ℝ) / 10000 +
    dsRMax * ((ts.countP fun t => decide (dsThin X t) : ℕ) : ℝ)

def dsRw (X : ℕ) (n : ℝ) : ℝ :=
  max 0 (min 1 (min ((n - (x X / 4 - x X / 1024)) / (x X / 1024))
    ((x X / 2 + x X / 1024 - n) / (x X / 1024))))

def dsOrd (τ : DSTable) (X n : ℕ) : ℝ :=
  ∑ p₁ ∈ n.primeFactors, ∑ p₂ ∈ n.primeFactors, ∑ p₃ ∈ n.primeFactors,
    ∑ p₄ ∈ n.primeFactors, ∑ p₅ ∈ n.primeFactors,
      if p₁ * p₂ * p₃ * p₄ * p₅ = n ∧
          sr2Z X dsTheta ≤ min p₁ (min p₂ (min p₃ (min p₄ p₅))) then
        dsPsi τ X [(p₁ : ℝ), (p₂ : ℝ), (p₃ : ℝ), (p₄ : ℝ), (p₅ : ℝ)] else 0

def dsR (τ : DSTable) (X n : ℕ) : ℝ := Real.log (x X) / 120 * dsRw X n * dsOrd τ X n

def dsCont (τ : DSTable) (X : ℕ) (y : ℝ) : ℝ :=
  ∫ t₁ in (sr2Z X dsTheta : ℝ)..x X, ∫ t₂ in (sr2Z X dsTheta : ℝ)..x X,
    ∫ t₃ in (sr2Z X dsTheta : ℝ)..x X, ∫ t₄ in (sr2Z X dsTheta : ℝ)..x X,
      ∫ t₅ in (sr2Z X dsTheta : ℝ)..x X,
        if t₁ * t₂ * t₃ * t₄ * t₅ ≤ y then
          dsPsi τ X [t₁, t₂, t₃, t₄, t₅] /
            (Real.log t₁ * Real.log t₂ * Real.log t₃ * Real.log t₄ * Real.log t₅) else 0

def dsRho (τ : DSTable) (X n : ℕ) : ℝ :=
  Real.log (x X) / 120 * dsRw X n * (dsCont τ X n - dsCont τ X ((n : ℝ) - 1))

def dsfR (τ : DSTable) (X : ℕ) (p₀ : SRParams) (n : ℕ) : ℂ :=
  if n ∈ Icc 1 (Y X) then ((dsR τ X n - dsRho τ X n * modelR (srR₀ X p₀) n : ℝ) : ℂ) else 0

def dsFR (τ : DSTable) (X : ℕ) (p₀ : SRParams) : ℝ → ℂ := expSum (dsfR τ X p₀) (Y X)

def dsStepR (τ : DSTable) (X d : ℕ) (α : ℝ) : ℂ :=
  expSum (fun n => ((dsR τ X n : ℝ) : ℂ) - ((dsRho τ X n : ℝ) : ℂ) * unitDensity d n) (Y X) α

def dsTargetSet (X : ℕ) : Finset ℕ := (sumFailures X).filter fun n => X < n ∧ n ≤ X + X / 4

def dsTargets (X : ℕ) (p : DSParams) (A : Finset ℕ) : Prop :=
  A ⊆ dsTargetSet X ∧ A.card = ⌈x X ^ p.a⌉₊

def dsUsable (F : ℝ → ℂ) (X : ℕ) (p₀ : SRParams) (e : ℝ) (A : Finset ℕ) : Finset ℕ :=
  (srUpper X A (srBmin X p₀)).filter fun k => 2 * (x X ^ e * (x X / B_k X k)) < ‖F (α_k X k)‖

def dsGood (F : ℝ → ℂ) (X : ℕ) (p₀ : SRParams) (e : ℝ) (A : Finset ℕ) (b : ℕ × ℕ) : Finset ℕ :=
  (dsUsable F X p₀ e A).filter fun k => srHeight X p₀ A b.2 ≤ srRow X A b k

def dsMixed (F : ℝ → ℂ) (W : DSWeight) (X k : ℕ) : ℝ :=
  ‖F (α_k X k)‖ * ‖dsWhat W X (α_k X k)‖

abbrev DSWhole := ℕ → DSParams → ℝ → ℂ

abbrev DSStep := ℕ → ℕ → ℝ → ℂ

def dsPrimeWhole : DSWhole := fun X p => srF₀ X p.primeSide
def dsPrimeStep : DSStep := fun X d => stepError X d
def dsRWhole (τ : DSTable) : DSWhole := fun X p => dsFR τ X p.primeSide
def dsRStep (τ : DSTable) : DSStep := fun X d => dsStepR τ X d

def dsWholeNorm (F : DSWhole) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ p : DSParams, sr2Eventually fun X =>
    gridMean (P X) (grid (P X)) (F X p) ≤ C * x X * L X ^ 2

def dsWholeLow (F : DSWhole) : Prop :=
  ∀ p : DSParams, sr2Eventually fun X => ∀ A : Finset ℕ, dsTargets X p A →
    gridMean (P X) ((srSpec X A).filter fun k => ¬ srBmin X p.primeSide ≤ B_k X k) (F X p) ≤
      x X ^ (1 - (1 / 200 : ℝ))

def dsWholeEnv (F : DSWhole) (St : DSStep) (e : DSParams → ℝ) : Prop :=
  ∀ p : DSParams, sr2Eventually fun X => ∀ k ∈ grid (P X), srBmin X p.primeSide ≤ B_k X k →
    ∀ d : ℕ, 1 ≤ d → d ≤ X →
      ‖F X p (α_k X k) - St X d (α_k X k)‖ ≤ x X ^ e p * (x X / B_k X k)

def dsWholeWindow (St : DSStep) : Prop :=
  ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ X d : ℕ, 3 ≤ X → 1 ≤ d → d ≤ X →
    ∀ (w : ℝ) (G : Finset ℕ) (Z : ℝ → ℂ), 0 ≤ w → w ≤ 1 / 2 → G ⊆ grid (P X) →
    (∀ k ∈ G, ‖Z (α_k X k)‖ ≤ 2 * ‖St X d (α_k X k)‖) →
    gridMean (P X) (srWitness X G d w) Z ≤
      C * x X * L X ^ K * (max w ((d : ℝ) / x X) + x X ^ (-(1 / 8 : ℝ)))

def dsOmega (u : ℝ) : ℝ := ∑ j ∈ Icc 1 7, sr2Layer j u
def dsF (s : ℝ) : ℝ := dsOmega (s / dsTheta) / dsTheta

def ds_delay : Prop :=
  ContinuousOn dsOmega (Set.Icc 1 8) ∧
  (∀ u ∈ Set.Icc (1 : ℝ) 2, dsOmega u = 1/u) ∧
  (∀ u ∈ Set.Icc (2 : ℝ) 8, u * dsOmega u = 1 + ∫ v in (1 : ℝ)..(u-1), dsOmega v) ∧
  ∀ u ∈ Set.Ioo (2 : ℝ) 8, HasDerivAt (fun v => v * dsOmega v) (dsOmega (u-1)) u

def ds_rough_layers : Prop :=
  DirichletLZerosOnLine → ∀ b c s₀ : ℝ, 0 < b → b < c → c ≤ 1 → dsTheta < s₀ → s₀ ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ s ∈ Set.Icc s₀ 1, ∀ j ∈ Icc 1 7,
      let y := x X ^ s
      |Real.log (x X) * sr2LengthCount X dsTheta y b c j / ((c-b)*y) -
        sr2Layer j (s/dsTheta) / dsTheta| ≤ C / L X

def ds_rough_count : Prop :=
  DirichletLZerosOnLine → ∀ b c s₀ : ℝ, 0 < b → b < c → c ≤ 1 → dsTheta < s₀ → s₀ ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ s ∈ Set.Icc s₀ 1,
      let y := x X ^ s
      |Real.log (x X) * sr2RoughCount X dsTheta y b c / ((c-b)*y) - dsF s| ≤ C / L X

def dsIntBox (g : ℝ → ℝ) : List ℕ → ℝ → ℝ
  | [], s => g s
  | b::bs, s => ∫ u in (b:ℝ)/300..((b:ℝ)+1)/300, dsIntBox g bs (s-u) / u

def dsClip (s : ℝ) : ℝ := if 13 / 30 ≤ s then dsF s else 0

def dsBoxCoeff (τ : DSTable) (b : List ℕ) : ℝ := (dsNum τ b : ℝ) / (10000 * (sr3Sym b : ℝ))

def dsLin (τ : DSTable) : ℝ := (dsMarkBoxes.map fun b => dsBoxCoeff τ b * dsIntBox dsClip b 1).sum

def dsLimit (τ : DSTable) : ℝ := dsF 1 + dsLin τ

def dsGridOK (f : ℕ → ℕ) : Prop :=
  (∀ i ∈ Icc 2560 5120, f i = 10^12) ∧
  ∀ i ∈ Icc 5121 19200, let j := i-2560
    f i = f (i-1) + (j*f (j-1) + (j-1)*f j) / (2*j*(j-1))

def dsCubeBox (b : List ℕ) : Bool :=
  b.sum + b.length ≤ dsU || (b.length == 3 && b.sum == dsU - 2)

def dsSimplexBox (b : List ℕ) : Bool := dsU < b.sum + b.length

def dsMidTerm (τ : DSTable) (f : ℕ → ℕ) (b : List ℕ) : ℤ :=
  let i := (600 - 2*b.sum - b.length)*32
  let den := 10000*i*sr3Sym b*(b.map fun v => 2*v+1).prod
  (dsNum τ b * (2:ℤ)^b.length * 19200 * (f i : ℤ)) / (den : ℤ)

def dsErrorTerm (τ : DSTable) (b : List ℕ) : ℕ :=
  let den := 10000 * sr3Sym b * b.prod
  (10^8 * b.length * (dsNum τ b).natAbs + den - 1) / den

def dsSimplexTerm (τ : DSTable) (f : ℕ → ℕ) (b : List ℕ) : ℤ :=
  let k := b.length
  let m := b.foldr min 300
  let low := b.sum = 169
  let ic := if low then (600 - 2*b.sum - 1)*32 else (600 - 2*b.sum - 5)*32
  let c : ℤ := if low then dsNum τ b else -dsNum τ b
  let base : ℤ := 19200 * (f ic : ℤ)
  let dev : ℤ := 30020000000 * (ic : ℤ)
  let pb := b.prod
  let pb1 := (b.map (· + 1)).prod
  let (nf, pn, pd) : ℤ × ℕ × ℕ :=
    if 0 ≤ c then
      (base - dev, if low then pb * (k*m+1)^k else pb1, if low then (k*m)^k else 1)
    else
      (base + dev, if low then pb else pb1 * m, if low then 1 else m + 1)
  (c * nf * (pd : ℤ)) / ((10000 * sr3Sym b * k.factorial * ic * pn : ℕ) : ℤ)

def dsBoxRemainder : ℝ := 1300 / (24 * 300^2)
def dsGridErr : ℝ := 2 / 10^5

def dsMeanLB (τ : DSTable) (f : ℕ → ℕ) : ℝ :=
  ((((dsMarkBoxes.filter dsCubeBox).map (dsMidTerm τ f)).sum : ℤ) : ℝ) / 10^12 -
    (dsBoxRemainder + dsGridErr) *
      ((((dsMarkBoxes.filter dsCubeBox).map (dsErrorTerm τ)).sum : ℕ) : ℝ) / 10^8 +
    ((((dsMarkBoxes.filter dsSimplexBox).map (dsSimplexTerm τ f)).sum : ℤ) : ℝ) / 10^12

def ds_grid_error : Prop :=
  ds_delay → ∀ f : ℕ → ℕ, dsGridOK f → ∀ i : ℕ, i ∈ Icc 2560 19200 →
    |dsF ((i:ℝ)/19200) - 19200 * (f i : ℝ) / (10^12 * (i:ℝ))| ≤ dsGridErr

def ds_mean_lower : Prop :=
  ds_delay → ∀ (τ : DSTable) (f : ℕ → ℕ), dsTableOK τ → dsGridOK f → dsMeanLB τ f ≤ dsLin τ

def dsRMass (τ : DSTable) : ℝ :=
  (dsFiveBoxes.map fun b => (dsRNum τ b : ℝ) / 10000 *
    (300 * dsIH5 (300 - b.sum)) / ((dsSym b : ℝ) * (b.prod : ℝ))).sum

def dsNet (τm τp : DSTable) (f : ℕ → ℕ) : ℝ :=
  ((f 19200 : ℝ) / 10^12 - dsGridErr + dsMeanLB τm f) -
    ((f 19200 : ℝ) / 10^12 + dsGridErr - dsMeanLB (dsNeg τp) f) * (129 / 128) * dsRMass τm

def dsCertificate (τm τp : DSTable) (c : ℝ) : Prop :=
  dsTableOK τm ∧ dsTableOK τp ∧ dsSignMinus τm ∧ dsSignPlus τp ∧
    ∃ f : ℕ → ℕ, dsGridOK f ∧ c ≤ dsNet τm τp f

def dsSignsMinus (τ : DSTable) : Prop :=
  sr2Eventually fun X => ∀ n : ℕ,
    (n ∉ dsIv false X → dsW τ false X n = 0) ∧ |dsW τ false X n| ≤ 16000 * Real.log (x X) ∧
    (n ∈ dsIv false X → n.Prime → dsW τ false X n = Real.log (x X)) ∧
    (¬ n.Prime → dsW τ false X n ≤ dsR τ X n) ∧
    (dsW τ false X n ≠ 0 → srPhi (sr2Z X dsTheta) n = 1)

def dsSignsPlus (τ : DSTable) : Prop :=
  sr2Eventually fun X => ∀ n : ℕ,
    (n ∉ dsIv true X → dsW τ true X n = 0) ∧ 0 ≤ dsW τ true X n ∧
    dsW τ true X n ≤ 16000 * Real.log (x X) ∧
    (n ∈ dsIv true X → n.Prime → dsW τ true X n = Real.log (x X)) ∧
    (dsW τ true X n ≠ 0 → srPhi (sr2Z X dsTheta) n = 1)

def ds_signs_minus : Prop := ∀ τ : DSTable, dsTableOK τ → dsSignMinus τ → dsSignsMinus τ
def ds_signs_plus : Prop := ∀ τ : DSTable, dsTableOK τ → dsSignPlus τ → dsSignsPlus τ

def ds_R_basic : Prop :=
  ∀ τ : DSTable, dsTableOK τ → sr2Eventually fun X => ∀ n : ℕ,
    0 ≤ dsR τ X n ∧ dsR τ X n ≤ 1000 * Real.log (x X) ∧ (dsR τ X n ≠ 0 → X / 8 < n ∧ n ≤ X)

def ds_classes : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, dsTableOK τ → ∀ (plus : Bool) (p : DSParams),
    sr2Eventually fun X => ∀ d b lo hi : ℕ, 1 ≤ d → d ≤ srR₀ X p.primeSide →
      dsLo plus X ≤ lo → lo ≤ hi → hi ≤ dsHi plus X →
      ‖classSum (dsWC (dsW τ plus) X) lo hi d b -
          (dsMassIv (dsW τ plus) X lo hi : ℂ) * dens d b‖ ≤
        x X ^ (1 - dsTheta/2 + srEps p.primeSide)

def dsPrimeBox (X : ℕ) (g : ℝ → ℝ) : List ℕ → List ℕ → ℝ → ℝ
  | [], _, s => g s
  | b::bs, seen, s =>
    ∑ q ∈ (Icc (sr2Z X dsTheta) (Y X)).filter (fun q =>
      q.Prime ∧ q ∉ seen ∧ dsCell X q = b),
      dsPrimeBox X g bs (q::seen) (s-Real.log q / Real.log (x X)) / q

def ds_prime_harmonic : Prop :=
  (∀ b ∈ dsMarkBoxes, ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc (2/5) 1) →
    Tendsto (fun X : ℕ => dsPrimeBox X g b [] 1) atTop (𝓝 (dsIntBox g b 1))) ∧
  ∀ u ∈ Set.Icc dsTheta dsLevel, Tendsto (fun X : ℕ =>
    ∑ q ∈ (Icc 1 (Y X)).filter (fun (q : ℕ) => q.Prime ∧
      (x X / 4)^u ≤ (q:ℝ) ∧ (q:ℝ) ≤ (x X)^u), (q:ℝ)⁻¹) atTop (𝓝 0)

def ds_marked_mean : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, dsTableOK τ → ∀ (plus : Bool) (β γ : ℝ),
    (if plus then (1 / 2 : ℝ) else 1 / 4) ≤ β → β < γ → γ ≤ (if plus then (1 : ℝ) else 1 / 2) →
    Tendsto (fun X : ℕ =>
      dsMassIv (dsW τ plus) X ⌊β * x X⌋₊ ⌊γ * x X⌋₊ / ((γ - β) * x X)) atTop (𝓝 (dsLimit τ))

def dsSmall (X : ℕ) (p : DSParams) (e : ℕ) : ℝ :=
  if sr2Smooth X dsTheta e ∧ (e:ℝ) < srD X p.primeSide then srMu e else 0
def dsStop (X : ℕ) (p : DSParams) (s : ℕ) : Prop :=
  sr2Smooth X dsTheta s ∧ srD X p.primeSide ≤ (s:ℝ) ∧
    ((s / srLeast X s : ℕ) : ℝ) < srD X p.primeSide
def dsRects (plus : Bool) (X : ℕ) (p : DSParams) : Finset (ℕ × ℕ) :=
  (srSides X ×ˢ srSides X).filter fun b =>
    ∃ v ∈ J_N b.1, ∃ s ∈ J_N b.2, dsStop X p s ∧ v*s ∈ dsIv plus X

abbrev DSType := ℕ → DSParams → ℝ → ℂ
abbrev DSRectangle := ℕ → DSParams → (ℕ × ℕ) → ℝ → ℂ

def dsTypeICoeff (τ : DSTable) (plus : Bool) (X : ℕ) (p : DSParams) (k u : ℕ) : ℝ :=
  Real.log (x X) * ∑ d ∈ k.divisors, dsCoeff τ plus X (k*u) d * dsSmall X p (k/d)
def dsTypeI (τ : DSTable) (plus : Bool) : DSType := fun X p α =>
  ∑ k ∈ Icc 1 (Y X), ∑ u ∈ Ioc (dsLo plus X / k) (dsHi plus X / k),
    (dsTypeICoeff τ plus X p k u : ℂ) * e ((k:ℝ)*u*α)
def dsRect (τ : DSTable) (plus : Bool) : DSRectangle := fun X p b α =>
  ∑ v ∈ J_N b.1, ∑ s ∈ J_N b.2, if dsStop X p s ∧ v*s ∈ dsIv plus X then
    ((Real.log (x X) * srMu s * ∑ d ∈ v.divisors,
      dsCoeff τ plus X (s*v) d * srPhi (srLeast X s) (v/d) : ℝ) : ℂ) * e ((v:ℝ)*s*α) else 0

def ds_prefix_identity : Prop :=
  ∀ (X : ℕ) (p : DSParams), 3 ≤ X → ∀ n ∈ Icc 1 (Y X),
    srPhi (sr2Z X dsTheta) n = (∑ e ∈ n.divisors, dsSmall X p e) +
      ∑ s ∈ n.divisors.filter (dsStop X p), srMu s * srPhi (srLeast X s) (n/s)

def dsRectSizes (plus : Bool) : Prop :=
  ∀ p : DSParams, sr2Eventually fun X =>
    (dsRects plus X p).card ≤ dyadicLevels (Y X)^2 ∧ ∀ b ∈ dsRects plus X p,
    2 ≤ b.1 ∧ 1 ≤ b.2 ∧ b.1*b.2 ≤ Y X ∧
    srD X p.primeSide / 2 < (b.2:ℝ) ∧ (b.2:ℝ) < x X ^ (dsTheta + srR p.primeSide)
def ds_rect_sizes : Prop := ∀ plus : Bool, dsRectSizes plus

def ds_typeI_coeff : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ τ : DSTable, dsTableOK τ → ∀ (plus : Bool) (p : DSParams),
    sr2Eventually fun X => ∀ k ∈ Icc 1 (Y X),
    let U := Ioc (dsLo plus X / k) (dsHi plus X / k)
    (∀ u ∈ U, dsTypeICoeff τ plus X p k u ≠ 0 → (k:ℝ) ≤ x X ^ (dsLevel + srR p.primeSide)) ∧
    ∃ parts : List ((ℕ × ℕ) × ℝ),
      (parts.map (fun v => |v.2|)).sum ≤ C * Real.log (x X) * (1+(k.divisors.card:ℝ))^3 ∧
      ∀ u ∈ U, dsTypeICoeff τ plus X p k u =
        (parts.map (fun v => if v.1.1 < u ∧ u ≤ v.1.2 then v.2 else 0)).sum

def dsDecomp (plus : Bool) (W : DSWeight) (T : DSType) (R : DSRectangle) : Prop :=
  ∀ p : DSParams, sr2Eventually fun X => ∀ α : ℝ,
    dsWhat W X α = T X p α + ∑ b ∈ dsRects plus X p, R X p b α
def ds_decomposition : Prop :=
  ∀ (τ : DSTable) (plus : Bool), dsDecomp plus (dsW τ plus) (dsTypeI τ plus) (dsRect τ plus)

def dsModes (plus : Bool) (R : DSRectangle) : Prop :=
  ∀ p : DSParams, sr2Eventually fun X => ∀ b ∈ dsRects plus X p,
    let E := x X ^ srEps p.primeSide
    ∃ T : ℕ → Piece,
      (∀ α : ℝ, R X p b α = ∑ h ∈ range (srCmpMod X), srCmpCoeff X h * (T h).val α) ∧
      (∀ h ∈ range (srCmpMod X), (T h).M = b.1 ∧ (T h).N = b.2 ∧
        ∀ j k : ℕ, ‖(T h).a j k‖ ≤ E ∧ ‖(T h).b j k‖ ≤ E) ∧
      (∑ h ∈ range (srCmpMod X), ‖srCmpCoeff X h‖) ≤ E ∧
      (∑ j ∈ range (U_N b.2), modeWeight b.2 j) ≤ E
def ds_rect_modes : Prop :=
  ∀ τ : DSTable, dsTableOK τ → ∀ plus : Bool, dsModes plus (dsRect τ plus)

def ds_typeI_level : Prop :=
  ∀ τ : DSTable, dsTableOK τ → ∀ (plus : Bool) (p : DSParams),
    sr2Eventually fun X => ∀ k ∈ grid (P X),
    srBmin X p.primeSide ≤ B_k X k → ‖dsTypeI τ plus X p (α_k X k)‖ ≤
      x X ^ srEps p.primeSide * (x X ^ (dsLevel + srR p.primeSide) + x X / B_k X k)

def dsTypeMass (T : DSType) : Prop :=
  ∀ p : DSParams, sr2Eventually fun X => ∀ A : Finset ℕ, A.Nonempty → A ⊆ Icc X (Y X) →
    gridMean (P X) (srUpper X A (srBmin X p.primeSide)) (T X p) ≤
      x X ^ (1 + 4*srEps p.primeSide) *
        (x X ^ (dsTheta + 2*srR p.primeSide) / m A + 1 / srBmin X p.primeSide + 1 / m A)
def ds_typeI_mass : Prop :=
  ∀ τ : DSTable, dsTableOK τ → ∀ plus : Bool, dsTypeMass (dsTypeI τ plus)

def ds_twisted_prefix : Prop :=
  DirichletLZerosOnLine → ∃ K : ℝ, 0 < K ∧ ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q)
    (τ u : ℝ), 2 ≤ u →
    ‖(∑ n ∈ Icc 1 ⌊u⌋₊, ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod q) *
          (n : ℂ) ^ (-(τ * Complex.I))) -
        (if χ = 1 then (u : ℂ) ^ (1 - τ * Complex.I) / (1 - τ * Complex.I) else 0)‖ ≤
      K * Real.sqrt u * Real.log (2 * q * u * (|τ| + 2)) ^ 2

def dsBoxCount {q : ℕ} (χ : DirichletCharacter ℂ q) (lo hi : Fin 5 → ℝ) (n : ℕ) : ℂ :=
  ∑ p₁ ∈ n.primeFactors, ∑ p₂ ∈ n.primeFactors, ∑ p₃ ∈ n.primeFactors,
    ∑ p₄ ∈ n.primeFactors, ∑ p₅ ∈ n.primeFactors,
      if p₁ * p₂ * p₃ * p₄ * p₅ = n ∧
          (∀ i : Fin 5, lo i < (![(p₁ : ℝ), p₂, p₃, p₄, p₅] i) ∧
            (![(p₁ : ℝ), p₂, p₃, p₄, p₅] i) ≤ hi i) then χ (n : ZMod q) else 0

def dsBoxCont (lo hi : Fin 5 → ℝ) (y : ℝ) : ℝ :=
  ∫ t₁ in (lo 0)..(hi 0), ∫ t₂ in (lo 1)..(hi 1), ∫ t₃ in (lo 2)..(hi 2),
    ∫ t₄ in (lo 3)..(hi 3), ∫ t₅ in (lo 4)..(hi 4),
      if t₁ * t₂ * t₃ * t₄ * t₅ ≤ y then
        1 / (Real.log t₁ * Real.log t₂ * Real.log t₃ * Real.log t₄ * Real.log t₅) else 0

def ds_box_window : Prop :=
  DirichletLZerosOnLine → ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ (X d h : ℕ) [NeZero d]
    (χ : DirichletCharacter ℂ d) (lo hi : Fin 5 → ℝ), 3 ≤ X → d ≤ X → 1 ≤ h → h ≤ X →
    (∀ i, (sr2Z X dsTheta : ℝ) ≤ lo i + 1 ∧ lo i ≤ hi i ∧ hi i ≤ x X) →
    (∑ s ∈ Icc (X / 8) (3 * X),
      ‖(∑ n ∈ Ioc s (s + h), dsBoxCount χ lo hi n) -
        (if χ = 1 then ((dsBoxCont lo hi (s + h) - dsBoxCont lo hi s : ℝ) : ℂ) else 0)‖ ^ 2) ≤
      C * L X ^ K * (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ) else 0))

def ds_step_window : Prop :=
  DirichletLZerosOnLine → ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ τ : DSTable, dsTableOK τ →
    ∀ X d length : ℕ, 3 ≤ X → 1 ≤ d → 1 ≤ length → d * length ≤ X →
    gridMean (P X) (grid (P X))
        (fun α => dsStepR τ X d α * negativeBlock length ((d : ℝ) * α)) ≤
      C * x X * L X ^ K * (length + (length : ℝ) ^ 2 / (sr2Z X dsTheta : ℝ))

def ds_rho_regular : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ τ : DSTable, dsTableOK τ → sr2Eventually fun X =>
    (∀ n : ℕ, 0 ≤ dsRho τ X n ∧ dsRho τ X n ≤ C ∧ (dsRho τ X n ≠ 0 → X / 8 < n ∧ n ≤ X)) ∧
    (∑ n ∈ Icc 1 (Y X), |dsRho τ X (n + 1) - dsRho τ X n|) ≤ C

def ds_rho_mass : Prop :=
  ∀ τ : DSTable, dsTableOK τ → ∀ η : ℝ, 0 < η → sr2Eventually fun X =>
    (∑ n ∈ Icc 1 (Y X), dsRho τ X n) ≤ (129 / 128 * dsRMass τ + η) * (x X / 4)

def ds_R_norm : Prop := ∀ τ : DSTable, dsTableOK τ → dsWholeNorm (dsRWhole τ)
def ds_R_low : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, dsTableOK τ → dsWholeLow (dsRWhole τ)
def ds_R_envelope : Prop :=
  ∀ τ : DSTable, dsTableOK τ →
    dsWholeEnv (dsRWhole τ) (dsRStep τ) (fun p => 2 * srEps p.primeSide)
def ds_R_window : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, dsTableOK τ → dsWholeWindow (dsRStep τ)

def ds_prime_whole : Prop :=
  DirichletLZerosOnLine →
    dsWholeNorm dsPrimeWhole ∧ dsWholeLow dsPrimeWhole ∧
    dsWholeEnv dsPrimeWhole dsPrimeStep (fun p => srEps p.primeSide) ∧
    dsWholeWindow dsPrimeStep

def ds_pointwise : Prop :=
  ∀ τm τp : DSTable, dsSignsMinus τm → dsSignsPlus τp → ds_R_basic →
    dsTableOK τm → ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
      (addCount (dsWC (dsW τm false) X) vM (Y X) n).re -
        (addCount (fun j => ((dsR τm X j : ℝ) : ℂ)) (dsWC (dsW τp true) X) (Y X) n).re ≤
        C * Real.sqrt (x X) * L X ^ 3

def ds_model_minus : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, dsTableOK τ → dsSignsMinus τ →
    ∀ p : DSParams, sr2Eventually fun X => ∀ n ∈ Icc X (Y X),
      let R := srR₀ X p.primeSide
      |(addCount (dsWC (dsW τ false) X) (model R) (Y X) n).re -
          dsMassIv (dsW τ false) X (X / 4) (X / 2) * singularTrunc R n| ≤
        x X ^ (1 - dsTheta/2 + srNu p.primeSide + 2*srEps p.primeSide)

def ds_model_plus : Prop :=
  DirichletLZerosOnLine → ∀ τm τp : DSTable, dsTableOK τm → dsTableOK τp → dsSignsPlus τp →
    ∀ p : DSParams, sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
      let R := srR₀ X p.primeSide
      |(addCount (fun j => ((dsRho τm X j * modelR R j : ℝ) : ℂ))
            (dsWC (dsW τp true) X) (Y X) n).re -
          singularTrunc R n * ∑ j ∈ Icc 1 (Y X), dsRho τm X j * dsW τp true X (n - j)| ≤
        x X ^ (1 - dsTheta/2 + srNu p.primeSide + 3*srEps p.primeSide)

def ds_profile_convolution : Prop :=
  DirichletLZerosOnLine → ∀ τm τp : DSTable, dsTableOK τm → dsTableOK τp → dsSignsPlus τp →
    ∀ η : ℝ, 0 < η → sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
      (∑ j ∈ Icc 1 (Y X), dsRho τm X j * dsW τp true X (n - j)) ≤
        dsLimit τp * (∑ j ∈ Icc 1 (Y X), dsRho τm X j) + η * x X

def dsGap (τm τp : DSTable) (c : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ p : DSParams, sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
    (addCount (dsWC (dsW τm false) X) (srf₀ X p.primeSide) (Y X) n).re -
      (addCount (dsfR τm X p.primeSide) (dsWC (dsW τp true) X) (Y X) n).re ≤ -(c * x X)

def ds_gap : Prop :=
  ∀ (τm τp : DSTable) (c : ℝ), 0 < c → dsCertificate τm τp c → dsGap τm τp (c / 16)

def dsTest (τm τp : DSTable) (c : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ p : DSParams, sr2Eventually fun X => ∀ A : Finset ℕ,
    dsTargets X p A → c * x X * m A ≤
      srAvg X (grid (P X)) (fun k => dsMixed (dsPrimeWhole X p) (dsW τm false) X k *
        ‖gridFourier (Aℤ A) (P X) k‖) +
      srAvg X (grid (P X)) (fun k => dsMixed (dsRWhole τm X p) (dsW τp true) X k *
        ‖gridFourier (Aℤ A) (P X) k‖)
def ds_mixed_test : Prop := ∀ (τm τp : DSTable) (c : ℝ), dsGap τm τp c → dsTest τm τp c

def dsNorm (W : DSWeight) : Prop :=
  ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X =>
    gridMean (P X) (grid (P X)) (dsWhat W X) ≤ C * x X * L X ^ 2
def ds_weight_norm : Prop :=
  ∀ τ : DSTable, (dsSignsMinus τ → dsNorm (dsW τ false)) ∧ (dsSignsPlus τ → dsNorm (dsW τ true))

def dsBranchDead (F : DSWhole) (W : DSWeight) (c : ℝ) : Prop :=
  ∀ p : DSParams, sr2Eventually fun X => ∀ A : Finset ℕ, dsTargets X p A →
    srAvg X (grid (P X)) (fun k => dsMixed (F X p) W X k * ‖gridFourier (Aℤ A) (P X) k‖) <
      c * x X * m A

def ds_branch : Prop :=
  ∀ (F : DSWhole) (St : DSStep) (e : DSParams → ℝ) (plus : Bool) (W : DSWeight) (T : DSType)
    (R : DSRectangle) (c : ℝ), 0 < c →
    (∀ p : DSParams, srEps p.primeSide ≤ e p ∧ e p ≤ 2 * srEps p.primeSide) →
    dsWholeNorm F → dsWholeLow F → dsWholeEnv F St e → dsWholeWindow St →
    dsRectSizes plus → dsNorm W → dsDecomp plus W T R → dsModes plus R → dsTypeMass T →
    dsBranchDead F W c

def ds_no_subset : Prop :=
  ∀ (τm τp : DSTable) (c : ℝ), 0 < c → dsTest τm τp c →
    dsBranchDead dsPrimeWhole (dsW τm false) (c / 2) →
    dsBranchDead (dsRWhole τm) (dsW τp true) (c / 2) →
    DirichletLZerosOnLine → ∀ p : DSParams, sr2Eventually fun X =>
      ∀ A : Finset ℕ, ¬ dsTargets X p A

def ds_cover : Prop :=
  ∀ (a : ℝ) (X₁ : ℕ), 0 ≤ a → (∀ X : ℕ, X₁ ≤ X → (dsTargetSet X).card < ⌈x X ^ a⌉₊) →
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X → ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ a

def ds_target : Prop :=
  DirichletLZerosOnLine → ∀ θ : ℝ, dsTheta < θ → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
    ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ

def ds_target_of_certificate : Prop :=
  ∀ (τm τp : DSTable) (c : ℝ), 0 < c → dsCertificate τm τp c → ds_target

end

example : dsTheta = (dsL0 : ℝ) / dsH := by norm_num [dsTheta, dsL0, dsH]
example : dsLevel = (1 + dsTheta) / 2 := by norm_num [dsLevel, dsTheta]
example : dsLevel = (dsU : ℝ) / dsH := by norm_num [dsLevel, dsU, dsH]
example : (1 : ℝ) / 8 < dsTheta ∧ dsTheta < 1 / 7 := by norm_num [dsTheta]

example : Nat.gcd 300 170 = 10 ∧ 300 / 10 = 30 ∧ 170 / 10 = 17 ∧ ¬ (17 ∣ 30) := by decide

example : 7 * dsL0 < dsH ∧ dsH < 8 * dsL0 ∧ 4 * dsL0 ≤ dsU - 1 := by decide

example : ∀ b : ℕ, b < 85 → 2 * (b + 1) ≤ dsU := by decide
example : dsEligible [40] = true ∧ dsEligible [169] = true ∧ dsEligible [170] = false := by decide
example : dsEligible [40, 40, 89] = true ∧ dsEligible [40, 40, 90] = false := by decide
example : dsEligible [40, 40, 40, 40] = false ∧ dsEligible [39, 50] = false := by decide
example : dsCubeBox [40, 129] = false ∧ dsSimplexBox [40, 129] = true ∧
    dsCubeBox [40, 128] = true ∧ dsSimplexBox [40, 128] = false := by decide
example : dsCubeBox [40, 40, 88] = true ∧ dsSimplexBox [40, 40, 88] = true ∧
    dsCubeBox [40, 40, 89] = false ∧ dsSimplexBox [40, 40, 89] = true := by decide

example : 64 * 300 = 19200 ∧ 15 * 2560 = 2 * 19200 ∧ 2 * (19200 - 2560) = 13 * 2560 := by decide
example : (600 - 2*169 - 1) * 32 = 8352 ∧ (600 - 2*168 - 5) * 32 = 8288 ∧ 2560 ≤ 8288 := by
  decide

example : (2 : ℚ) / 10^5 + 18 / 600 = 30020000000 / 10^12 := by norm_num

example : 1 + 63 * 4 < 1024 ∧ 1 + 63 * 4 + 14 * 1024 ≤ 16000 := by decide

example : (dsBoxesBetween 1 dsL0 0 (dsU - 1)).length = 130 := by decide +kernel
example : (dsBoxesBetween 2 40 0 169).length = 2070 := by decide +kernel

example : dsPoly (fun b => if b.length = 1 then -10000 else 0) false [(40, 1), (259, 1)] = 0 := by
  decide +kernel
example : dsRNum (fun _ => 0) [60, 59, 60, 59, 60] = 10000 := by decide +kernel
example : dsRNum (fun _ => 0) [60, 60, 60, 60, 60] = 0 := by decide +kernel
example : dsSym [40, 40, 41, 41, 41] = 12 := by decide +kernel
example : dsIH5 1 + dsIH5 2 + dsIH5 3 + dsIH5 4 = 1 := by norm_num [dsIH5]

end Goldbach
