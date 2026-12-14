import Conjectures.EmberEdisonNumberTheory.FrontierDoubleSieveDefinitions.Goldbach.DoubleSieveDefs
import Conjectures.EmberEdisonNumberTheory.FrontierDoubleSieveDefinitions.Goldbach.EnergyKDefs

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.DoubleSieve3Defs (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach

open Finset Filter
open scoped Classical Interval Topology

def ds3H : ℕ := 524

def ds3L0 : ℕ := 68

def ds3U : ℕ := 296

def ds3Q : ℕ := 100000000

def ds3TabBound : ℕ := 500000000

def ds3Eligible (b : List ℕ) : Bool :=
  (1 ≤ b.length && b.length ≤ 4) && b.all (ds3L0 ≤ ·) && b.sum < ds3U

def ds3Num (τ : DSTable) (cells : List ℕ) : ℤ :=
  let b := cells.insertionSort (· ≤ ·)
  if ds3Eligible b then τ b else 0

def ds3MarkValue (τ : DSTable) (plus : Bool) (v S : List (ℕ × ℕ)) : ℤ :=
  let s : ℤ := ((v.map fun e => e.1 * e.2).sum : ℕ)
  let nf : ℤ := ((v.map Prod.snd).sum : ℕ)
  let bs : ℤ := ((S.map Prod.fst).sum : ℕ)
  let j : ℤ := (S.length : ℕ)
  let hi := min (bs + j) (ds3H - s + bs)
  let lo := max bs (ds3H - s + bs - (nf - j))
  let a := ds3Num τ (S.map Prod.fst)
  if hi ≤ ds3U then a else if (ds3U : ℤ) ≤ lo then 0 else (if plus then min a 0 else max a 0)

def ds3Poly (τ : DSTable) (plus : Bool) (v : List (ℕ × ℕ)) : ℤ :=
  ds3Q + (v.sublists.map (ds3MarkValue τ plus v)).sum

def ds3Valid (v : List (ℕ × ℕ)) : Prop :=
  (v.map Prod.fst).Pairwise (· ≤ ·) ∧ 2 ≤ v.length ∧ (v.map Prod.snd).sum ≤ 7 ∧
  (∀ e ∈ v, ds3L0 ≤ e.1 ∧ 1 ≤ e.2 ∧ (1 < e.2 → ds3U < 2 * (e.1 + 1))) ∧
  (v.map fun e => e.1 * e.2).sum < ds3H ∧
  ds3H < (v.map fun e => e.1 * e.2).sum + (v.map Prod.snd).sum

def ds3Over (v : List (ℕ × ℕ)) : Prop := (v.length = 2 ∨ v.length = 5) ∧ ∀ e ∈ v, e.2 = 1

def ds3TableOK (τ : DSTable) : Prop := ∀ b : List ℕ, |τ b| ≤ ds3TabBound

def ds3SignPlus (τ : DSTable) : Prop := ∀ v : List (ℕ × ℕ), ds3Valid v → 0 ≤ ds3Poly τ true v

def ds3SignMinus (τ : DSTable) : Prop :=
  ∀ v : List (ℕ × ℕ), ds3Valid v → ¬ ds3Over v → ds3Poly τ false v ≤ 0

def ds3RNum (τ : DSTable) (k : ℕ) (cells : List ℕ) : ℤ :=
  let b := cells.insertionSort (· ≤ ·)
  if b.length = k ∧ b.sum < ds3H ∧ ds3H < b.sum + k then
    max (ds3Poly τ false (b.map fun c => (c, 1))) 0 else 0

def ds3MarkBoxes : List (List ℕ) := [1, 2, 3, 4].flatMap fun k => dsBoxesBetween k ds3L0 0 (ds3U - 1)

def ds3OverBoxes (k : ℕ) : List (List ℕ) := dsBoxesBetween k ds3L0 (ds3H + 1 - k) (ds3H - 1)

def ds3Esym : List ℕ → ℕ → ℕ
  | [], 0 => 1
  | [], _ + 1 => 0
  | _ :: _, 0 => 1
  | a :: l, j + 1 => ds3Esym l (j + 1) + a * ds3Esym l j

noncomputable def ds3IH (k σ : ℕ) : ℝ := if k = 2 then (if σ = 1 then 1 else 0) else dsIH5 σ

noncomputable def ds3ASym (k : ℕ) (b : List ℕ) : ℝ :=
  let c := b.map (· + 1)
  let σ : ℝ := ((ds3H - b.sum : ℕ) : ℝ)
  ((ds3Esym c k : ℝ) - σ / k * ds3Esym c (k - 1) + σ / k * ds3Esym c (k - 2)) /
    ((b.prod : ℝ) * (c.prod : ℝ))

noncomputable def ds3RMassK (τ : DSTable) (k : ℕ) : ℝ :=
  ((ds3OverBoxes k).map fun b => (ds3RNum τ k b : ℝ) / ds3Q *
    (ds3H * ds3IH k (ds3H - b.sum)) * ds3ASym k b / (dsSym b : ℝ)).sum

noncomputable def ds3RMass (τ : DSTable) : ℝ := ds3RMassK τ 2 + ds3RMassK τ 5

noncomputable section

def ds3Theta : ℝ := 17 / 131
def ds3Level : ℝ := 74 / 131

structure DS3Params where
  a : ℝ
  gap : ds3Theta < a
  a_le_third : a ≤ 1 / 3

def DS3Params.layoutProxy (p : DS3Params) : SRParams2 where
  t := 1 / 4
  a := 1 / 4 + min (p.a - ds3Theta) (1 / 15)
  threshold_lt := by norm_num [sr2T₀]
  t_lt_a := lt_add_of_pos_right _ (lt_min (sub_pos.mpr p.gap) (by norm_num))
  a_le_third := by linarith only [min_le_right (p.a - ds3Theta) (1 / 15 : ℝ)]

def DS3Params.primeSide (p : DS3Params) : SRParams := p.layoutProxy.primeSide

def ds3Cell (n q : ℕ) : ℕ := ⌊524 * Real.log q / Real.log n⌋₊

def ds3Coeff (τ : DSTable) (plus : Bool) (X n d : ℕ) : ℝ :=
  if n ≤ 1 ∨ d = 0 ∨ (∃ q ∈ d.primeFactors, q < sr2Z X ds3Theta) then 0
  else if d = 1 then 1
  else (if Squarefree d ∧ d ^ 131 ≤ n ^ 74 then
          (ds3Num τ (d.primeFactorsList.map (ds3Cell n)) : ℝ) / 100000000 else 0) +
       (if plus then 1 else -1) *
        ((if d.Prime ∧ dsRoot X d then 1024 else 0) +
         (if d.sqrt.Prime ∧ d.sqrt ^ 2 = d ∧ 2 * (ds3Cell n d.sqrt + 1) ≤ 296 then 1024 else 0))

def ds3W (τ : DSTable) (plus : Bool) (X n : ℕ) : ℝ :=
  if n ∈ dsIv plus X then Real.log (x X) * srPhi (sr2Z X ds3Theta) n *
    ∑ d ∈ n.divisors, ds3Coeff τ plus X n d else 0

def ds3CellX (X : ℕ) (t : ℝ) : ℕ := ⌊524 * Real.log t / Real.log (x X)⌋₊

def ds3Thin (X : ℕ) (t : ℝ) : Prop := x X ^ (((ds3CellX X t : ℝ) + 1) / 524) ≤ 4 * t

def ds3RMax : ℝ := 256

def ds3Psi (τ : DSTable) (X k : ℕ) (ts : List ℝ) : ℝ :=
  (ds3RNum τ k (ts.map (ds3CellX X)) : ℝ) / 100000000 +
    ds3RMax * ((ts.countP fun t => decide (ds3Thin X t) : ℕ) : ℝ)

def ds3Ord2 (τ : DSTable) (X n : ℕ) : ℝ :=
  ∑ p₁ ∈ n.primeFactors, ∑ p₂ ∈ n.primeFactors,
    if p₁ * p₂ = n ∧ sr2Z X ds3Theta ≤ min p₁ p₂ then ds3Psi τ X 2 [(p₁ : ℝ), (p₂ : ℝ)] else 0

def ds3Ord5 (τ : DSTable) (X n : ℕ) : ℝ :=
  ∑ p₁ ∈ n.primeFactors, ∑ p₂ ∈ n.primeFactors, ∑ p₃ ∈ n.primeFactors,
    ∑ p₄ ∈ n.primeFactors, ∑ p₅ ∈ n.primeFactors,
      if p₁ * p₂ * p₃ * p₄ * p₅ = n ∧
          sr2Z X ds3Theta ≤ min p₁ (min p₂ (min p₃ (min p₄ p₅))) then
        ds3Psi τ X 5 [(p₁ : ℝ), (p₂ : ℝ), (p₃ : ℝ), (p₄ : ℝ), (p₅ : ℝ)] else 0

def ds3R2 (τ : DSTable) (X n : ℕ) : ℝ := Real.log (x X) / 2 * dsRw X n * ds3Ord2 τ X n
def ds3R5 (τ : DSTable) (X n : ℕ) : ℝ := Real.log (x X) / 120 * dsRw X n * ds3Ord5 τ X n

def ds3R (τ : DSTable) (X n : ℕ) : ℝ := ds3R2 τ X n + ds3R5 τ X n

def ds3Cont2 (τ : DSTable) (X : ℕ) (y : ℝ) : ℝ :=
  ∫ t₁ in (sr2Z X ds3Theta : ℝ)..x X, ∫ t₂ in (sr2Z X ds3Theta : ℝ)..x X,
    if t₁ * t₂ ≤ y then ds3Psi τ X 2 [t₁, t₂] / (Real.log t₁ * Real.log t₂) else 0

def ds3Cont5 (τ : DSTable) (X : ℕ) (y : ℝ) : ℝ :=
  ∫ t₁ in (sr2Z X ds3Theta : ℝ)..x X, ∫ t₂ in (sr2Z X ds3Theta : ℝ)..x X,
    ∫ t₃ in (sr2Z X ds3Theta : ℝ)..x X, ∫ t₄ in (sr2Z X ds3Theta : ℝ)..x X,
      ∫ t₅ in (sr2Z X ds3Theta : ℝ)..x X,
        if t₁ * t₂ * t₃ * t₄ * t₅ ≤ y then
          ds3Psi τ X 5 [t₁, t₂, t₃, t₄, t₅] /
            (Real.log t₁ * Real.log t₂ * Real.log t₃ * Real.log t₄ * Real.log t₅) else 0

def ds3Rho2 (τ : DSTable) (X n : ℕ) : ℝ :=
  Real.log (x X) / 2 * dsRw X n * (ds3Cont2 τ X n - ds3Cont2 τ X ((n : ℝ) - 1))
def ds3Rho5 (τ : DSTable) (X n : ℕ) : ℝ :=
  Real.log (x X) / 120 * dsRw X n * (ds3Cont5 τ X n - ds3Cont5 τ X ((n : ℝ) - 1))
def ds3Rho (τ : DSTable) (X n : ℕ) : ℝ := ds3Rho2 τ X n + ds3Rho5 τ X n

def ds3fR (τ : DSTable) (X : ℕ) (p₀ : SRParams) (n : ℕ) : ℂ :=
  if n ∈ Icc 1 (Y X) then ((ds3R τ X n - ds3Rho τ X n * modelR (srR₀ X p₀) n : ℝ) : ℂ) else 0

def ds3FR (τ : DSTable) (X : ℕ) (p₀ : SRParams) : ℝ → ℂ := expSum (ds3fR τ X p₀) (Y X)

def ds3StepRk (R ρ : DSTable → ℕ → ℕ → ℝ) (τ : DSTable) (X d : ℕ) (α : ℝ) : ℂ :=
  expSum (fun n => ((R τ X n : ℝ) : ℂ) - ((ρ τ X n : ℝ) : ℂ) * unitDensity d n) (Y X) α
def ds3StepR (τ : DSTable) (X d : ℕ) (α : ℝ) : ℂ := ds3StepRk ds3R ds3Rho τ X d α

def ds3Targets (X : ℕ) (p : DS3Params) (A : Finset ℕ) : Prop :=
  A ⊆ dsTargetSet X ∧ A.card = ⌈x X ^ p.a⌉₊

abbrev DS3Whole := ℕ → DS3Params → ℝ → ℂ

def ds3PrimeWhole : DS3Whole := fun X p => srF₀ X p.primeSide
def ds3RWhole (τ : DSTable) : DS3Whole := fun X p => ds3FR τ X p.primeSide
def ds3RStep (τ : DSTable) : DSStep := fun X d => ds3StepR τ X d

def ds3WholeNorm (F : DS3Whole) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ p : DS3Params, sr2Eventually fun X =>
    gridMean (P X) (grid (P X)) (F X p) ≤ C * x X * L X ^ 2

def ds3WholeLow (F : DS3Whole) : Prop :=
  ∀ p : DS3Params, sr2Eventually fun X => ∀ A : Finset ℕ, ds3Targets X p A →
    gridMean (P X) ((srSpec X A).filter fun k => ¬ srBmin X p.primeSide ≤ B_k X k) (F X p) ≤
      x X ^ (1 - (1 / 200 : ℝ))

def ds3WholeEnv (F : DS3Whole) (St : DSStep) (e : DS3Params → ℝ) : Prop :=
  ∀ p : DS3Params, sr2Eventually fun X => ∀ k ∈ grid (P X), srBmin X p.primeSide ≤ B_k X k →
    ∀ d : ℕ, 1 ≤ d → d ≤ X →
      ‖F X p (α_k X k) - St X d (α_k X k)‖ ≤ x X ^ e p * (x X / B_k X k)

def ds3F (s : ℝ) : ℝ := dsOmega (s / ds3Theta) / ds3Theta

def ds3_rough_layers : Prop :=
  DirichletLZerosOnLine → ∀ b c s₀ : ℝ, 0 < b → b < c → c ≤ 1 → ds3Theta < s₀ → s₀ ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ s ∈ Set.Icc s₀ 1, ∀ j ∈ Icc 1 7,
      let y := x X ^ s
      |Real.log (x X) * sr2LengthCount X ds3Theta y b c j / ((c-b)*y) -
        sr2Layer j (s/ds3Theta) / ds3Theta| ≤ C / L X

def ds3_rough_count : Prop :=
  DirichletLZerosOnLine → ∀ b c s₀ : ℝ, 0 < b → b < c → c ≤ 1 → ds3Theta < s₀ → s₀ ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ s ∈ Set.Icc s₀ 1,
      let y := x X ^ s
      |Real.log (x X) * sr2RoughCount X ds3Theta y b c / ((c-b)*y) - ds3F s| ≤ C / L X

def ds3IntBox (g : ℝ → ℝ) : List ℕ → ℝ → ℝ
  | [], s => g s
  | b::bs, s => ∫ u in (b:ℝ)/524..((b:ℝ)+1)/524, ds3IntBox g bs (s-u) / u

def ds3Clip (s : ℝ) : ℝ := if 57 / 131 ≤ s then ds3F s else 0

def ds3BoxCoeff (τ : DSTable) (b : List ℕ) : ℝ := (ds3Num τ b : ℝ) / (100000000 * (dsSym b : ℝ))

def ds3Lin (τ : DSTable) : ℝ := (ds3MarkBoxes.map fun b => ds3BoxCoeff τ b * ds3IntBox ds3Clip b 1).sum
def ds3Limit (τ : DSTable) : ℝ := ds3F 1 + ds3Lin τ

def ds3GridOK (f : ℕ → ℕ) : Prop :=
  (∀ i ∈ Icc 8704 17408, f i = 10^24) ∧
  ∀ i ∈ Icc 17409 67072, let j := i - 8704
    f i = f (i-1) + (j*f (j-1) + (j-1)*f j) / (2*j*(j-1))

def ds3Gv (f : ℕ → ℕ) (i : ℕ) : ℚ := (67072 * f i : ℚ) / (10^24 * i)

def ds3GridErr : ℚ := 1 / 10^6
def ds3SupF : ℚ := 8
def ds3SupF1 : ℚ := 20
def ds3SupF2 : ℚ := 150

def ds3LogLo (m : ℕ) : ℚ := let y : ℚ := 1 / (2 * m + 1); 2 * y + 2 * y ^ 3 / 3
def ds3LogHi (m : ℕ) : ℚ := let y : ℚ := 1 / (2 * m + 1); 2 * y + 2 * y ^ 3 / 3 + 2 * y ^ 5 / (5 * (1 - y ^ 2))
def ds3XHi (m : ℕ) : ℚ := let y : ℚ := 1 / (2 * m + 1); y ^ 2 / 3 + y ^ 4 / (5 * (1 - y ^ 2))

def ds3Node (S : ℕ) (ms : List ℕ) : ℕ := (2 * S - 2 * ms.sum - ms.length) * (67072 / (2 * S))

def ds3Uncut (f : ℕ → ℕ) (S : ℕ) (ms : List ℕ) : ℚ × ℚ :=
  let k := ms.length
  let i := ds3Node S ms
  let fv := ds3Gv f i
  let fp := |ds3Gv f (i - 8704) - fv| * 67072 / i + 2 * ds3GridErr * 67072 / i
  let plo := (ms.map ds3LogLo).prod
  let phi := (ms.map ds3LogHi).prod
  let sx := phi * (ms.map fun m => ds3XHi m / (S * ds3LogHi m)).sum
  let rem := ds3SupF2 * k / (24 * S ^ 2 * (ms.prod : ℚ))
  ((fv - ds3GridErr) * plo - fp * sx - rem, (fv + ds3GridErr) * phi + fp * sx + rem)

def ds3VolC (k m : ℕ) : ℚ := ((List.range (k + 1)).map fun i =>
  if i < m then (-1 : ℚ) ^ i * k.choose i * ((m - i : ℕ) : ℚ) ^ k / k.factorial else 0).sum
def ds3MomC (k m : ℕ) : ℚ := ((List.range (k + 1)).map fun i =>
  if i < m then (-1 : ℚ) ^ i * k.choose i / (k - 1).factorial *
    (((m - i : ℕ) : ℚ) ^ (k + 1) / (k + 1) + i * ((m - i : ℕ) : ℚ) ^ k / k) else 0).sum

def ds3Cut (f : ℕ → ℕ) (S : ℕ) (ms : List ℕ) (m : ℕ) : ℚ × ℚ :=
  let k := ms.length
  let i := ds3Node S ms
  let fv := ds3Gv f i
  let fps := (ds3Gv f (i - 8704) - fv) * 67072 / i
  let efp := 2 * ds3GridErr * 67072 / i
  let V := ds3VolC k m
  let vol := V / (S : ℚ) ^ k
  let mom := (ds3MomC k m / k - V / 2) / (S : ℚ) ^ (k + 1)
  let P := (ms.map fun a => (2 * S : ℚ) / (2 * a + 1)).prod
  let sc := (ms.map fun a => (2 * S : ℚ) / (2 * a + 1)).sum
  let main := fv * P * vol - P * mom * (k * fps + fv * sc)
  let err := ds3GridErr * |P * vol - P * mom * sc| + efp * k * P * |mom|
  let pmax := (ms.map fun a => (S : ℚ) / a).prod
  let sa := (ms.map fun a => (S : ℚ) / a).sum
  let sa2 := (ms.map fun a => ((S : ℚ) / a) ^ 2).sum
  let rem := pmax / (8 * (S : ℚ) ^ 2) * vol *
    (k ^ 2 * ds3SupF2 + 2 * k * ds3SupF1 * sa + ds3SupF * (sa ^ 2 + sa2))
  (main - err - rem, main + err + rem)

def ds3Offsets : ℕ → List (List ℕ)
  | 0 => [([] : List ℕ)]
  | k + 1 => (List.range 4).flatMap fun j => (ds3Offsets k).map (j :: ·)

def ds3Sub (f : ℕ → ℕ) (b js : List ℕ) : ℚ × ℚ :=
  let ms := List.zipWith (fun c j => 4 * c + j) b js
  let m := 4 * ds3U - ms.sum
  if m = 0 then (0, 0) else if b.length ≤ m then ds3Uncut f 2096 ms else ds3Cut f 2096 ms m

def ds3BoxBounds (f : ℕ → ℕ) (b : List ℕ) : ℚ × ℚ :=
  if b.sum + b.length ≤ ds3U then ds3Uncut f 524 b
  else ((ds3Offsets b.length).map (ds3Sub f b)).foldr (fun p q => (p.1 + q.1, p.2 + q.2)) (0, 0)

def ds3BoxTerm (τ : DSTable) (f : ℕ → ℕ) (b : List ℕ) : ℚ :=
  let c : ℚ := (ds3Num τ b : ℚ) / (100000000 * dsSym b)
  if 0 ≤ c then c * (ds3BoxBounds f b).1 else c * (ds3BoxBounds f b).2

def ds3MeanLB (τ : DSTable) (f : ℕ → ℕ) : ℝ := (((ds3MarkBoxes.map (ds3BoxTerm τ f)).sum : ℚ) : ℝ)

def ds3_grid_error : Prop :=
  ds_delay → ∀ f : ℕ → ℕ, ds3GridOK f → ∀ i : ℕ, i ∈ Icc 8704 67072 →
    |ds3F ((i : ℝ) / 67072) - (ds3Gv f i : ℝ)| ≤ (ds3GridErr : ℝ)

def ds3_mean_lower : Prop :=
  ds_delay → ∀ (τ : DSTable) (f : ℕ → ℕ), ds3TableOK τ → ds3GridOK f → ds3MeanLB τ f ≤ ds3Lin τ

def ds3Net (τm τp : DSTable) (f : ℕ → ℕ) : ℝ :=
  (((ds3Gv f 67072 - ds3GridErr : ℚ) : ℝ) + ds3MeanLB τm f) -
    (((ds3Gv f 67072 + ds3GridErr : ℚ) : ℝ) - ds3MeanLB (dsNeg τp) f) * (129 / 128) * ds3RMass τm

def ds3Certificate (τm τp : DSTable) (c : ℝ) : Prop :=
  ds3TableOK τm ∧ ds3TableOK τp ∧ ds3SignMinus τm ∧ ds3SignPlus τp ∧
    ∃ f : ℕ → ℕ, ds3GridOK f ∧ c ≤ ds3Net τm τp f

def ds3SignsMinus (τ : DSTable) : Prop :=
  sr2Eventually fun X => ∀ n : ℕ,
    (n ∉ dsIv false X → ds3W τ false X n = 0) ∧ |ds3W τ false X n| ≤ 16000 * Real.log (x X) ∧
    (n ∈ dsIv false X → n.Prime → ds3W τ false X n = Real.log (x X)) ∧
    (¬ n.Prime → ds3W τ false X n ≤ ds3R τ X n) ∧
    (ds3W τ false X n ≠ 0 → srPhi (sr2Z X ds3Theta) n = 1)

def ds3SignsPlus (τ : DSTable) : Prop :=
  sr2Eventually fun X => ∀ n : ℕ,
    (n ∉ dsIv true X → ds3W τ true X n = 0) ∧ 0 ≤ ds3W τ true X n ∧
    ds3W τ true X n ≤ 16000 * Real.log (x X) ∧
    (n ∈ dsIv true X → n.Prime → ds3W τ true X n = Real.log (x X)) ∧
    (ds3W τ true X n ≠ 0 → srPhi (sr2Z X ds3Theta) n = 1)

def ds3_signs_minus : Prop := ∀ τ : DSTable, ds3TableOK τ → ds3SignMinus τ → ds3SignsMinus τ
def ds3_signs_plus : Prop := ∀ τ : DSTable, ds3TableOK τ → ds3SignPlus τ → ds3SignsPlus τ

def ds3_R_basic : Prop :=
  ∀ τ : DSTable, ds3TableOK τ → sr2Eventually fun X => ∀ n : ℕ,
    0 ≤ ds3R2 τ X n ∧ 0 ≤ ds3R5 τ X n ∧ ds3R τ X n ≤ 2000 * Real.log (x X) ∧
    (ds3R τ X n ≠ 0 → X / 8 < n ∧ n ≤ X)

def ds3_classes : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, ds3TableOK τ → ∀ (plus : Bool) (p : DS3Params),
    sr2Eventually fun X => ∀ d b lo hi : ℕ, 1 ≤ d → d ≤ srR₀ X p.primeSide →
      dsLo plus X ≤ lo → lo ≤ hi → hi ≤ dsHi plus X →
      ‖classSum (dsWC (ds3W τ plus) X) lo hi d b -
          (dsMassIv (ds3W τ plus) X lo hi : ℂ) * dens d b‖ ≤
        x X ^ (1 - ds3Theta/2 + srEps p.primeSide)

def ds3PrimeBox (X : ℕ) (g : ℝ → ℝ) : List ℕ → List ℕ → ℝ → ℝ
  | [], _, s => g s
  | b::bs, seen, s =>
    ∑ q ∈ (Icc (sr2Z X ds3Theta) (Y X)).filter (fun q =>
      q.Prime ∧ q ∉ seen ∧ ds3Cell X q = b),
      ds3PrimeBox X g bs (q::seen) (s-Real.log q / Real.log (x X)) / q

def ds3_prime_harmonic : Prop :=
  (∀ b ∈ ds3MarkBoxes, ∀ g : ℝ → ℝ, ContinuousOn g (Set.Icc (2/5) 1) →
    Tendsto (fun X : ℕ => ds3PrimeBox X g b [] 1) atTop (𝓝 (ds3IntBox g b 1))) ∧
  ∀ u ∈ Set.Icc ds3Theta ds3Level, Tendsto (fun X : ℕ =>
    ∑ q ∈ (Icc 1 (Y X)).filter (fun (q : ℕ) => q.Prime ∧
      (x X / 4)^u ≤ (q:ℝ) ∧ (q:ℝ) ≤ (x X)^u), (q:ℝ)⁻¹) atTop (𝓝 0)

def ds3_marked_mean : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, ds3TableOK τ → ∀ (plus : Bool) (β γ : ℝ),
    (if plus then (1 / 2 : ℝ) else 1 / 4) ≤ β → β < γ → γ ≤ (if plus then (1 : ℝ) else 1 / 2) →
    Tendsto (fun X : ℕ =>
      dsMassIv (ds3W τ plus) X ⌊β * x X⌋₊ ⌊γ * x X⌋₊ / ((γ - β) * x X)) atTop (𝓝 (ds3Limit τ))

def ds3Small (X : ℕ) (p : DS3Params) (e : ℕ) : ℝ :=
  if sr2Smooth X ds3Theta e ∧ (e:ℝ) < srD X p.primeSide then srMu e else 0
def ds3Stop (X : ℕ) (p : DS3Params) (s : ℕ) : Prop :=
  sr2Smooth X ds3Theta s ∧ srD X p.primeSide ≤ (s:ℝ) ∧
    ((s / srLeast X s : ℕ) : ℝ) < srD X p.primeSide
def ds3Rects (plus : Bool) (X : ℕ) (p : DS3Params) : Finset (ℕ × ℕ) :=
  (srSides X ×ˢ srSides X).filter fun b =>
    ∃ v ∈ J_N b.1, ∃ s ∈ J_N b.2, ds3Stop X p s ∧ v*s ∈ dsIv plus X

abbrev DS3Type := ℕ → DS3Params → ℝ → ℂ
abbrev DS3Rectangle := ℕ → DS3Params → (ℕ × ℕ) → ℝ → ℂ

def ds3TypeICoeff (τ : DSTable) (plus : Bool) (X : ℕ) (p : DS3Params) (k u : ℕ) : ℝ :=
  Real.log (x X) * ∑ d ∈ k.divisors, ds3Coeff τ plus X (k*u) d * ds3Small X p (k/d)
def ds3TypeI (τ : DSTable) (plus : Bool) : DS3Type := fun X p α =>
  ∑ k ∈ Icc 1 (Y X), ∑ u ∈ Ioc (dsLo plus X / k) (dsHi plus X / k),
    (ds3TypeICoeff τ plus X p k u : ℂ) * e ((k:ℝ)*u*α)
def ds3Rect (τ : DSTable) (plus : Bool) : DS3Rectangle := fun X p b α =>
  ∑ v ∈ J_N b.1, ∑ s ∈ J_N b.2, if ds3Stop X p s ∧ v*s ∈ dsIv plus X then
    ((Real.log (x X) * srMu s * ∑ d ∈ v.divisors,
      ds3Coeff τ plus X (s*v) d * srPhi (srLeast X s) (v/d) : ℝ) : ℂ) * e ((v:ℝ)*s*α) else 0

def ds3_prefix_identity : Prop :=
  ∀ (X : ℕ) (p : DS3Params), 3 ≤ X → ∀ n ∈ Icc 1 (Y X),
    srPhi (sr2Z X ds3Theta) n = (∑ e ∈ n.divisors, ds3Small X p e) +
      ∑ s ∈ n.divisors.filter (ds3Stop X p), srMu s * srPhi (srLeast X s) (n/s)

def ds3RectSizes (plus : Bool) : Prop :=
  ∀ p : DS3Params, sr2Eventually fun X =>
    (ds3Rects plus X p).card ≤ dyadicLevels (Y X)^2 ∧ ∀ b ∈ ds3Rects plus X p,
    2 ≤ b.1 ∧ 1 ≤ b.2 ∧ b.1*b.2 ≤ Y X ∧
    srD X p.primeSide / 2 < (b.2:ℝ) ∧ (b.2:ℝ) < x X ^ (ds3Theta + srR p.primeSide)
def ds3_rect_sizes : Prop := ∀ plus : Bool, ds3RectSizes plus

def ds3_typeI_coeff : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ τ : DSTable, ds3TableOK τ → ∀ (plus : Bool) (p : DS3Params),
    sr2Eventually fun X => ∀ k ∈ Icc 1 (Y X),
    let U := Ioc (dsLo plus X / k) (dsHi plus X / k)
    (∀ u ∈ U, ds3TypeICoeff τ plus X p k u ≠ 0 → (k:ℝ) ≤ x X ^ (ds3Level + srR p.primeSide)) ∧
    ∃ parts : List ((ℕ × ℕ) × ℝ),
      (parts.map (fun v => |v.2|)).sum ≤ C * Real.log (x X) * (1+(k.divisors.card:ℝ))^3 ∧
      ∀ u ∈ U, ds3TypeICoeff τ plus X p k u =
        (parts.map (fun v => if v.1.1 < u ∧ u ≤ v.1.2 then v.2 else 0)).sum

def ds3Decomp (plus : Bool) (W : DSWeight) (T : DS3Type) (R : DS3Rectangle) : Prop :=
  ∀ p : DS3Params, sr2Eventually fun X => ∀ α : ℝ,
    dsWhat W X α = T X p α + ∑ b ∈ ds3Rects plus X p, R X p b α
def ds3_decomposition : Prop :=
  ∀ (τ : DSTable) (plus : Bool), ds3Decomp plus (ds3W τ plus) (ds3TypeI τ plus) (ds3Rect τ plus)

def ds3Modes (plus : Bool) (R : DS3Rectangle) : Prop :=
  ∀ p : DS3Params, sr2Eventually fun X => ∀ b ∈ ds3Rects plus X p,
    let E := x X ^ srEps p.primeSide
    ∃ T : ℕ → Piece,
      (∀ α : ℝ, R X p b α = ∑ h ∈ range (srCmpMod X), srCmpCoeff X h * (T h).val α) ∧
      (∀ h ∈ range (srCmpMod X), (T h).M = b.1 ∧ (T h).N = b.2 ∧
        ∀ j k : ℕ, ‖(T h).a j k‖ ≤ E ∧ ‖(T h).b j k‖ ≤ E) ∧
      (∑ h ∈ range (srCmpMod X), ‖srCmpCoeff X h‖) ≤ E ∧
      (∑ j ∈ range (U_N b.2), modeWeight b.2 j) ≤ E
def ds3_rect_modes : Prop :=
  ∀ τ : DSTable, ds3TableOK τ → ∀ plus : Bool, ds3Modes plus (ds3Rect τ plus)

def ds3_typeI_level : Prop :=
  ∀ τ : DSTable, ds3TableOK τ → ∀ (plus : Bool) (p : DS3Params),
    sr2Eventually fun X => ∀ k ∈ grid (P X),
    srBmin X p.primeSide ≤ B_k X k → ‖ds3TypeI τ plus X p (α_k X k)‖ ≤
      x X ^ srEps p.primeSide * (x X ^ (ds3Level + srR p.primeSide) + x X / B_k X k)

def ds3TypeMass (T : DS3Type) : Prop :=
  ∀ p : DS3Params, sr2Eventually fun X => ∀ A : Finset ℕ, A.Nonempty → A ⊆ Icc X (Y X) →
    gridMean (P X) (srUpper X A (srBmin X p.primeSide)) (T X p) ≤
      x X ^ (1 + 4*srEps p.primeSide) *
        (x X ^ (ds3Theta + 2*srR p.primeSide) / m A + 1 / srBmin X p.primeSide + 1 / m A)
def ds3_typeI_mass : Prop :=
  ∀ τ : DSTable, ds3TableOK τ → ∀ plus : Bool, ds3TypeMass (ds3TypeI τ plus)

def ds3BoxCount2 {q : ℕ} (χ : DirichletCharacter ℂ q) (lo hi : Fin 2 → ℝ) (n : ℕ) : ℂ :=
  ∑ p₁ ∈ n.primeFactors, ∑ p₂ ∈ n.primeFactors,
    if p₁ * p₂ = n ∧ (∀ i : Fin 2, lo i < (![(p₁ : ℝ), p₂] i) ∧ (![(p₁ : ℝ), p₂] i) ≤ hi i) then
      χ (n : ZMod q) else 0

def ds3BoxCont2 (lo hi : Fin 2 → ℝ) (y : ℝ) : ℝ :=
  ∫ t₁ in (lo 0)..(hi 0), ∫ t₂ in (lo 1)..(hi 1),
    if t₁ * t₂ ≤ y then 1 / (Real.log t₁ * Real.log t₂) else 0

def ds3_box_window2 : Prop :=
  DirichletLZerosOnLine → ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ (X d h : ℕ) [NeZero d]
    (χ : DirichletCharacter ℂ d) (lo hi : Fin 2 → ℝ), 3 ≤ X → d ≤ X → 1 ≤ h → h ≤ X →
    (∀ i, (sr2Z X ds3Theta : ℝ) ≤ lo i + 1 ∧ lo i ≤ hi i ∧ hi i ≤ x X) →
    (χ = 1 → ∀ i, 2 ≤ lo i) →
    (∑ s ∈ Icc (X / 8) (3 * X),
      ‖(∑ n ∈ Ioc s (s + h), ds3BoxCount2 χ lo hi n) -
        (if χ = 1 then ((ds3BoxCont2 lo hi (s + h) - ds3BoxCont2 lo hi s : ℝ) : ℂ) else 0)‖ ^ 2) ≤
      C * L X ^ K * (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ) else 0))

def ds3_box_window5 : Prop :=
  DirichletLZerosOnLine → ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ (X d h : ℕ) [NeZero d]
    (χ : DirichletCharacter ℂ d) (lo hi : Fin 5 → ℝ), 3 ≤ X → d ≤ X → 1 ≤ h → h ≤ X →
    (∀ i, (sr2Z X ds3Theta : ℝ) ≤ lo i + 1 ∧ lo i ≤ hi i ∧ hi i ≤ x X) →
    (χ = 1 → ∀ i, 2 ≤ lo i) →
    (∑ s ∈ Icc (X / 8) (3 * X),
      ‖(∑ n ∈ Ioc s (s + h), dsBoxCount χ lo hi n) -
        (if χ = 1 then ((dsBoxCont lo hi (s + h) - dsBoxCont lo hi s : ℝ) : ℂ) else 0)‖ ^ 2) ≤
      C * L X ^ K * (x X * h + (if χ = 1 then x X * (h : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ) else 0))

def ds3StepWindow (R ρ : DSTable → ℕ → ℕ → ℝ) : Prop :=
  DirichletLZerosOnLine → ∃ (C : ℝ) (K : ℕ), 0 < C ∧ ∀ τ : DSTable, ds3TableOK τ →
    ∀ X d length : ℕ, 3 ≤ X → 1 ≤ d → 1 ≤ length → d * length ≤ X →
    gridMean (P X) (grid (P X))
        (fun α => ds3StepRk R ρ τ X d α * negativeBlock length ((d : ℝ) * α)) ≤
      C * x X * L X ^ K * (length + (length : ℝ) ^ 2 / (sr2Z X ds3Theta : ℝ))

def ds3_step_window2 : Prop := ds3StepWindow ds3R2 ds3Rho2
def ds3_step_window5 : Prop := ds3StepWindow ds3R5 ds3Rho5

def ds3_step_window : Prop := ds3StepWindow ds3R ds3Rho

def ds3RhoRegular (ρ : DSTable → ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ τ : DSTable, ds3TableOK τ → sr2Eventually fun X =>
    (∀ n : ℕ, 0 ≤ ρ τ X n ∧ ρ τ X n ≤ C ∧ (ρ τ X n ≠ 0 → X / 8 < n ∧ n ≤ X)) ∧
    (∑ n ∈ Icc 1 (Y X), |ρ τ X (n + 1) - ρ τ X n|) ≤ C

def ds3_rho_regular2 : Prop := ds3RhoRegular ds3Rho2
def ds3_rho_regular5 : Prop := ds3RhoRegular ds3Rho5
def ds3_rho_regular : Prop := ds3RhoRegular ds3Rho

def ds3RhoMass (ρ : DSTable → ℕ → ℕ → ℝ) (k : ℕ) : Prop :=
  ∀ τ : DSTable, ds3TableOK τ → ∀ η : ℝ, 0 < η → sr2Eventually fun X =>
    (∑ n ∈ Icc 1 (Y X), ρ τ X n) ≤ (129 / 128 * ds3RMassK τ k + η) * (x X / 4)

def ds3_rho_mass2 : Prop := ds3RhoMass ds3Rho2 2
def ds3_rho_mass5 : Prop := ds3RhoMass ds3Rho5 5

def ds3_R_norm : Prop := ∀ τ : DSTable, ds3TableOK τ → ds3WholeNorm (ds3RWhole τ)
def ds3_R_low : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, ds3TableOK τ → ds3WholeLow (ds3RWhole τ)
def ds3_R_envelope : Prop :=
  ∀ τ : DSTable, ds3TableOK τ →
    ds3WholeEnv (ds3RWhole τ) (ds3RStep τ) (fun p => 2 * srEps p.primeSide)
def ds3_R_window : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, ds3TableOK τ → dsWholeWindow (ds3RStep τ)

def ds3_prime_whole : Prop :=
  DirichletLZerosOnLine →
    ds3WholeNorm ds3PrimeWhole ∧ ds3WholeLow ds3PrimeWhole ∧
    ds3WholeEnv ds3PrimeWhole dsPrimeStep (fun p => srEps p.primeSide) ∧
    dsWholeWindow dsPrimeStep

def ds3_pointwise : Prop :=
  ∀ τm τp : DSTable, ds3SignsMinus τm → ds3SignsPlus τp → ds3_R_basic →
    ds3TableOK τm → ∃ C : ℝ, 0 < C ∧ sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
      (addCount (dsWC (ds3W τm false) X) vM (Y X) n).re -
        (addCount (fun j => ((ds3R τm X j : ℝ) : ℂ)) (dsWC (ds3W τp true) X) (Y X) n).re ≤
        C * Real.sqrt (x X) * L X ^ 3

def ds3_model_minus : Prop :=
  DirichletLZerosOnLine → ∀ τ : DSTable, ds3TableOK τ → ds3SignsMinus τ →
    ∀ p : DS3Params, sr2Eventually fun X => ∀ n ∈ Icc X (Y X),
      let R := srR₀ X p.primeSide
      |(addCount (dsWC (ds3W τ false) X) (model R) (Y X) n).re -
          dsMassIv (ds3W τ false) X (X / 4) (X / 2) * singularTrunc R n| ≤
        x X ^ (1 - ds3Theta/2 + srNu p.primeSide + 2*srEps p.primeSide)

def ds3_model_plus : Prop :=
  DirichletLZerosOnLine → ∀ τm τp : DSTable, ds3TableOK τm → ds3TableOK τp → ds3SignsPlus τp →
    ∀ p : DS3Params, sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
      let R := srR₀ X p.primeSide
      |(addCount (fun j => ((ds3Rho τm X j * modelR R j : ℝ) : ℂ))
            (dsWC (ds3W τp true) X) (Y X) n).re -
          singularTrunc R n * ∑ j ∈ Icc 1 (Y X), ds3Rho τm X j * ds3W τp true X (n - j)| ≤
        x X ^ (1 - ds3Theta/2 + srNu p.primeSide + 3*srEps p.primeSide)

def ds3_profile_convolution : Prop :=
  DirichletLZerosOnLine → ∀ τm τp : DSTable, ds3TableOK τm → ds3TableOK τp → ds3SignsPlus τp →
    ∀ η : ℝ, 0 < η → sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
      (∑ j ∈ Icc 1 (Y X), ds3Rho τm X j * ds3W τp true X (n - j)) ≤
        ds3Limit τp * (∑ j ∈ Icc 1 (Y X), ds3Rho τm X j) + η * x X

def ds3Gap (τm τp : DSTable) (c : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ p : DS3Params, sr2Eventually fun X => ∀ n ∈ dsTargetSet X,
    (addCount (dsWC (ds3W τm false) X) (srf₀ X p.primeSide) (Y X) n).re -
      (addCount (ds3fR τm X p.primeSide) (dsWC (ds3W τp true) X) (Y X) n).re ≤ -(c * x X)

def ds3_gap : Prop :=
  ∀ (τm τp : DSTable) (c : ℝ), 0 < c → ds3Certificate τm τp c → ds3Gap τm τp (c / 16)

def ds3Test (τm τp : DSTable) (c : ℝ) : Prop :=
  DirichletLZerosOnLine → ∀ p : DS3Params, sr2Eventually fun X => ∀ A : Finset ℕ,
    ds3Targets X p A → c * x X * m A ≤
      srAvg X (grid (P X)) (fun k => dsMixed (ds3PrimeWhole X p) (ds3W τm false) X k *
        ‖gridFourier (Aℤ A) (P X) k‖) +
      srAvg X (grid (P X)) (fun k => dsMixed (ds3RWhole τm X p) (ds3W τp true) X k *
        ‖gridFourier (Aℤ A) (P X) k‖)
def ds3_mixed_test : Prop := ∀ (τm τp : DSTable) (c : ℝ), ds3Gap τm τp c → ds3Test τm τp c

def ds3_weight_norm : Prop :=
  ∀ τ : DSTable, (ds3SignsMinus τ → dsNorm (ds3W τ false)) ∧ (ds3SignsPlus τ → dsNorm (ds3W τ true))

def ds3BranchDead (F : DS3Whole) (W : DSWeight) (c : ℝ) : Prop :=
  ∀ p : DS3Params, sr2Eventually fun X => ∀ A : Finset ℕ, ds3Targets X p A →
    srAvg X (grid (P X)) (fun k => dsMixed (F X p) W X k * ‖gridFourier (Aℤ A) (P X) k‖) <
      c * x X * m A

def ds3_branch : Prop :=
  ∀ (F : DS3Whole) (St : DSStep) (e : DS3Params → ℝ) (plus : Bool) (W : DSWeight) (T : DS3Type)
    (R : DS3Rectangle) (c : ℝ), 0 < c →
    (∀ p : DS3Params, srEps p.primeSide ≤ e p ∧ e p ≤ 2 * srEps p.primeSide) →
    ds3WholeNorm F → ds3WholeLow F → ds3WholeEnv F St e → dsWholeWindow St →
    ds3RectSizes plus → dsNorm W → ds3Decomp plus W T R → ds3Modes plus R → ds3TypeMass T →
    ds3BranchDead F W c

def ds3_no_subset : Prop :=
  ∀ (τm τp : DSTable) (c : ℝ), 0 < c → ds3Test τm τp c →
    ds3BranchDead ds3PrimeWhole (ds3W τm false) (c / 2) →
    ds3BranchDead (ds3RWhole τm) (ds3W τp true) (c / 2) →
    DirichletLZerosOnLine → ∀ p : DS3Params, sr2Eventually fun X =>
      ∀ A : Finset ℕ, ¬ ds3Targets X p A

def ds3_target : Prop :=
  DirichletLZerosOnLine → ∀ θ : ℝ, ds3Theta < θ → ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 3 ≤ X →
    ((sumFailures X).card : ℝ) ≤ C * (X : ℝ) ^ θ

def ds3_target_of_certificate : Prop :=
  ∀ (τm τp : DSTable) (c : ℝ), 0 < c → ds3Certificate τm τp c → ds3_target

def ds3_energy_target : Prop :=
  DirichletLZerosOnLine → ∀ k : ℕ, 1 ≤ k → ∀ ε : ℝ, 0 < ε →
    ∃ X₀ : ℕ, ∀ X ≥ X₀, ∀ A ⊆ sumFailures X,
      (energy k A : ℝ) ≥ (A.card : ℝ) ^ (2 * k) * (X : ℝ) ^ (-(ds3Theta + ε))

end

example : ds3Theta = (ds3L0 : ℝ) / ds3H := by norm_num [ds3Theta, ds3L0, ds3H]
example : ds3Level = (1 + ds3Theta) / 2 := by norm_num [ds3Level, ds3Theta]
example : ds3Level = (ds3U : ℝ) / ds3H := by norm_num [ds3Level, ds3U, ds3H]
example : (1 : ℝ) / 8 < ds3Theta ∧ ds3Theta < 1 / 7 ∧ ds3Theta < 2 / 15 := by norm_num [ds3Theta]

example : Nat.gcd 524 296 = 4 ∧ 524 / 4 = 131 ∧ 296 / 4 = 74 ∧ ¬ (74 ∣ 131) := by decide

example : 7 * ds3L0 < ds3H ∧ ds3H < 8 * ds3L0 ∧ 4 * ds3L0 ≤ ds3U - 1 := by decide

example : ∀ b : ℕ, b < 148 → 2 * (b + 1) ≤ ds3U := by decide
example : ds3Eligible [68] = true ∧ ds3Eligible [295] = true ∧ ds3Eligible [296] = false := by decide
example : ds3Eligible [68, 68, 68, 91] = true ∧ ds3Eligible [68, 68, 68, 92] = false := by decide
example : ds3Eligible [68, 68, 68, 68, 68] = false ∧ ds3Eligible [67, 74] = false := by decide

example : 1 + 31 * 5 < 256 ∧ 1 + 127 * 5 < 1024 ∧ 1 + 127 * 5 + 14 * 1024 ≤ 16000 := by decide
example : (156 + 5 * 256) + (16 + 2 * 256) ≤ 2000 := by decide

example : 128 * 524 = 67072 ∧ 131 * 8704 = 17 * 67072 ∧ 67072 / (2 * 524) = 64 ∧
    67072 / (2 * 2096) = 16 := by decide
example : (1048 - 592 + 1) * 64 = 29248 ∧ (4192 - 2 * 1183 - 4) * 16 = 29152 ∧ 17409 ≤ 29152 - 8704 := by
  decide

example : (227 : ℚ) / 524 = 57 / 131 - 1 / 524 ∧ (3 : ℚ) * 17 / 131 < 227 / 524 := by norm_num

example : (dsBoxesBetween 1 ds3L0 0 (ds3U - 1)).length = 228 := by decide +kernel
example : (dsBoxesBetween 2 68 0 295).length = 6480 := by decide +kernel
example : (ds3Offsets 3).length = 64 ∧ (ds3Offsets 4).length = 256 := by decide +kernel
example : ds3VolC 2 1 = 1 / 2 ∧ ds3MomC 2 1 = 1 / 3 ∧ ds3VolC 3 1 = 1 / 6 ∧ ds3VolC 3 2 = 5 / 6 ∧
    ds3MomC 3 1 = 1 / 8 ∧ ds3VolC 4 2 = 1 / 2 := by decide +kernel
example : ds3Esym [2, 3, 4] 0 = 1 ∧ ds3Esym [2, 3, 4] 2 = 26 ∧ ds3Esym [2, 3, 4] 3 = 24 := by decide

example : ds3Poly (fun b => if b.length = 1 then -100000000 else 0) false [(68, 1), (455, 1)] = 0 := by
  decide +kernel
example : ds3RNum (fun _ => 0) 5 [104, 104, 104, 104, 107] = 100000000 ∧
    ds3RNum (fun _ => 0) 2 [455, 68] = 100000000 ∧ ds3RNum (fun _ => 0) 5 [105, 104, 104, 104, 107] = 0 := by
  decide +kernel

end Goldbach
