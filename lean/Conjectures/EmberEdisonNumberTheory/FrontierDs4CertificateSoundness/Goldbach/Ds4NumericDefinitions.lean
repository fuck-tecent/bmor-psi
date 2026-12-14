import Conjectures.EmberEdisonNumberTheory.FrontierDs4CertificateSoundness.Goldbach.DoubleSieveNumericDefinitions

/-
SPDX-License-Identifier: Apache-2.0
Copyright 2026 the Goldbach Frontier authors.
https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier
Source Goldbach.Ds4NumericDefinitions (v0.2.0).
Adapted for Goldbach Proofs.
-/

namespace Goldbach
open Finset
def ds4H : ℕ := 641

def ds4L0 : ℕ := 83

def ds4U : ℕ := 362

def ds4Q : ℕ := 100000000

def ds4TabBound : ℕ := 500000000

def ds4Eligible (b : List ℕ) : Bool :=
  (1 ≤ b.length && b.length ≤ 4) && b.all (ds4L0 ≤ ·) && b.sum < ds4U

def ds4Num (τ : DSTable) (cells : List ℕ) : ℤ :=
  let b := cells.insertionSort (· ≤ ·)
  if ds4Eligible b then τ b else 0

def ds4MarkValue (τ : DSTable) (plus : Bool) (v S : List (ℕ × ℕ)) : ℤ :=
  let s : ℤ := ((v.map fun e => e.1 * e.2).sum : ℕ)
  let nf : ℤ := ((v.map Prod.snd).sum : ℕ)
  let bs : ℤ := ((S.map Prod.fst).sum : ℕ)
  let j : ℤ := (S.length : ℕ)
  let hi := min (bs + j) (ds4H - s + bs)
  let lo := max bs (ds4H - s + bs - (nf - j))
  let a := ds4Num τ (S.map Prod.fst)
  if hi ≤ ds4U then a else if (ds4U : ℤ) ≤ lo then 0 else (if plus then min a 0 else max a 0)

def ds4Poly (τ : DSTable) (plus : Bool) (v : List (ℕ × ℕ)) : ℤ :=
  ds4Q + (v.sublists.map (ds4MarkValue τ plus v)).sum

def ds4Valid (v : List (ℕ × ℕ)) : Prop :=
  (v.map Prod.fst).Pairwise (· ≤ ·) ∧ 2 ≤ v.length ∧ (v.map Prod.snd).sum ≤ 7 ∧
  (∀ e ∈ v, ds4L0 ≤ e.1 ∧ 1 ≤ e.2 ∧ (1 < e.2 → ds4U < 2 * (e.1 + 1))) ∧
  (v.map fun e => e.1 * e.2).sum < ds4H ∧
  ds4H < (v.map fun e => e.1 * e.2).sum + (v.map Prod.snd).sum

def ds4Over (v : List (ℕ × ℕ)) : Prop := (v.length = 2 ∨ v.length = 5) ∧ ∀ e ∈ v, e.2 = 1

def ds4TableOK (τ : DSTable) : Prop := ∀ b : List ℕ, |τ b| ≤ ds4TabBound

def ds4SignPlus (τ : DSTable) : Prop := ∀ v : List (ℕ × ℕ), ds4Valid v → 0 ≤ ds4Poly τ true v

def ds4SignMinus (τ : DSTable) : Prop :=
  ∀ v : List (ℕ × ℕ), ds4Valid v → ¬ ds4Over v → ds4Poly τ false v ≤ 0

def ds4RNum (τ : DSTable) (k : ℕ) (cells : List ℕ) : ℤ :=
  let b := cells.insertionSort (· ≤ ·)
  if b.length = k ∧ b.sum < ds4H ∧ ds4H < b.sum + k then
    max (ds4Poly τ false (b.map fun c => (c, 1))) 0 else 0

def ds4MarkBoxes : List (List ℕ) := [1, 2, 3, 4].flatMap fun k => dsBoxesBetween k ds4L0 0 (ds4U - 1)

def ds4OverBoxes (k : ℕ) : List (List ℕ) := dsBoxesBetween k ds4L0 (ds4H + 1 - k) (ds4H - 1)

def ds4Esym : List ℕ → ℕ → ℕ
  | [], 0 => 1
  | [], _ + 1 => 0
  | _ :: _, 0 => 1
  | a :: l, j + 1 => ds4Esym l (j + 1) + a * ds4Esym l j

noncomputable def ds4IH (k σ : ℕ) : ℝ := if k = 2 then (if σ = 1 then 1 else 0) else dsIH5 σ

noncomputable def ds4ASym (k : ℕ) (b : List ℕ) : ℝ :=
  let c := b.map (· + 1)
  let σ : ℝ := ((ds4H - b.sum : ℕ) : ℝ)
  ((ds4Esym c k : ℝ) - σ / k * ds4Esym c (k - 1) + σ / k * ds4Esym c (k - 2)) /
    ((b.prod : ℝ) * (c.prod : ℝ))

noncomputable def ds4RMassK (τ : DSTable) (k : ℕ) : ℝ :=
  ((ds4OverBoxes k).map fun b => (ds4RNum τ k b : ℝ) / ds4Q *
    (ds4H * ds4IH k (ds4H - b.sum)) * ds4ASym k b / (dsSym b : ℝ)).sum

noncomputable def ds4RMass (τ : DSTable) : ℝ := ds4RMassK τ 2 + ds4RMassK τ 5

noncomputable section
def ds4GridOK (f : ℕ → ℕ) : Prop :=
  (∀ i ∈ Icc 10624 21248, f i = 10^24) ∧
  ∀ i ∈ Icc 21249 82048, let j := i - 10624
    f i = f (i-1) + (j*f (j-1) + (j-1)*f j) / (2*j*(j-1))

def ds4Gv (f : ℕ → ℕ) (i : ℕ) : ℚ := (82048 * f i : ℚ) / (10^24 * i)

def ds4GridErr : ℚ := 1 / 10^6
def ds4SupF : ℚ := 8
def ds4SupF1 : ℚ := 20
def ds4SupF2 : ℚ := 150

def ds4LogLo (m : ℕ) : ℚ := let y : ℚ := 1 / (2 * m + 1); 2 * y + 2 * y ^ 3 / 3
def ds4LogHi (m : ℕ) : ℚ := let y : ℚ := 1 / (2 * m + 1); 2 * y + 2 * y ^ 3 / 3 + 2 * y ^ 5 / (5 * (1 - y ^ 2))
def ds4XHi (m : ℕ) : ℚ := let y : ℚ := 1 / (2 * m + 1); y ^ 2 / 3 + y ^ 4 / (5 * (1 - y ^ 2))

def ds4Node (S : ℕ) (ms : List ℕ) : ℕ := (2 * S - 2 * ms.sum - ms.length) * (82048 / (2 * S))

def ds4Uncut (f : ℕ → ℕ) (S : ℕ) (ms : List ℕ) : ℚ × ℚ :=
  let k := ms.length
  let i := ds4Node S ms
  let fv := ds4Gv f i
  let fp := |ds4Gv f (i - 10624) - fv| * 82048 / i + 2 * ds4GridErr * 82048 / i
  let plo := (ms.map ds4LogLo).prod
  let phi := (ms.map ds4LogHi).prod
  let sx := phi * (ms.map fun m => ds4XHi m / (S * ds4LogHi m)).sum
  let rem := ds4SupF2 * k / (24 * S ^ 2 * (ms.prod : ℚ))
  ((fv - ds4GridErr) * plo - fp * sx - rem, (fv + ds4GridErr) * phi + fp * sx + rem)

def ds4VolC (k m : ℕ) : ℚ := ((List.range (k + 1)).map fun i =>
  if i < m then (-1 : ℚ) ^ i * k.choose i * ((m - i : ℕ) : ℚ) ^ k / k.factorial else 0).sum
def ds4MomC (k m : ℕ) : ℚ := ((List.range (k + 1)).map fun i =>
  if i < m then (-1 : ℚ) ^ i * k.choose i / (k - 1).factorial *
    (((m - i : ℕ) : ℚ) ^ (k + 1) / (k + 1) + i * ((m - i : ℕ) : ℚ) ^ k / k) else 0).sum

def ds4Cut (f : ℕ → ℕ) (S : ℕ) (ms : List ℕ) (m : ℕ) : ℚ × ℚ :=
  let k := ms.length
  let i := ds4Node S ms
  let fv := ds4Gv f i
  let fps := (ds4Gv f (i - 10624) - fv) * 82048 / i
  let efp := 2 * ds4GridErr * 82048 / i
  let V := ds4VolC k m
  let vol := V / (S : ℚ) ^ k
  let mom := (ds4MomC k m / k - V / 2) / (S : ℚ) ^ (k + 1)
  let P := (ms.map fun a => (2 * S : ℚ) / (2 * a + 1)).prod
  let sc := (ms.map fun a => (2 * S : ℚ) / (2 * a + 1)).sum
  let main := fv * P * vol - P * mom * (k * fps + fv * sc)
  let err := ds4GridErr * |P * vol - P * mom * sc| + efp * k * P * |mom|
  let pmax := (ms.map fun a => (S : ℚ) / a).prod
  let sa := (ms.map fun a => (S : ℚ) / a).sum
  let sa2 := (ms.map fun a => ((S : ℚ) / a) ^ 2).sum
  let rem := pmax / (8 * (S : ℚ) ^ 2) * vol *
    (k ^ 2 * ds4SupF2 + 2 * k * ds4SupF1 * sa + ds4SupF * (sa ^ 2 + sa2))
  (main - err - rem, main + err + rem)

def ds4Offsets : ℕ → List (List ℕ)
  | 0 => [([] : List ℕ)]
  | k + 1 => (List.range 4).flatMap fun j => (ds4Offsets k).map (j :: ·)

def ds4Sub (f : ℕ → ℕ) (b js : List ℕ) : ℚ × ℚ :=
  let ms := List.zipWith (fun c j => 4 * c + j) b js
  let m := 4 * ds4U - ms.sum
  if m = 0 then (0, 0) else if b.length ≤ m then ds4Uncut f 2564 ms else ds4Cut f 2564 ms m

def ds4BoxBounds (f : ℕ → ℕ) (b : List ℕ) : ℚ × ℚ :=
  if b.sum + b.length ≤ ds4U then ds4Uncut f 641 b
  else ((ds4Offsets b.length).map (ds4Sub f b)).foldr (fun p q => (p.1 + q.1, p.2 + q.2)) (0, 0)

def ds4BoxTerm (τ : DSTable) (f : ℕ → ℕ) (b : List ℕ) : ℚ :=
  let c : ℚ := (ds4Num τ b : ℚ) / (100000000 * dsSym b)
  if 0 ≤ c then c * (ds4BoxBounds f b).1 else c * (ds4BoxBounds f b).2

def ds4MeanLB (τ : DSTable) (f : ℕ → ℕ) : ℝ := (((ds4MarkBoxes.map (ds4BoxTerm τ f)).sum : ℚ) : ℝ)

def ds4Net (τm τp : DSTable) (f : ℕ → ℕ) : ℝ :=
  (((ds4Gv f 82048 - ds4GridErr : ℚ) : ℝ) + ds4MeanLB τm f) -
    (((ds4Gv f 82048 + ds4GridErr : ℚ) : ℝ) - ds4MeanLB (dsNeg τp) f) * (257 / 256) * ds4RMass τm

def ds4Certificate (τm τp : DSTable) (c : ℝ) : Prop :=
  ds4TableOK τm ∧ ds4TableOK τp ∧ ds4SignMinus τm ∧ ds4SignPlus τp ∧
    ∃ f : ℕ → ℕ, ds4GridOK f ∧ c ≤ ds4Net τm τp f

end
end Goldbach
