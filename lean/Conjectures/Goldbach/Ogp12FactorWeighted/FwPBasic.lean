import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Divisors

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux
namespace PDisp
open Finset
noncomputable section

abbrev Point := ℤ × ℤ
abbrev V (q : ℕ) := ZMod q × ZMod q

def N {R : Type} [CommRing R] (z : R × R) := z.1 ^ 2 + z.2 ^ 2

def red (q : ℕ) (z : Point) : V q := (z.1, z.2)

def hit {q : ℕ} (a : ZMod q) (z y : V q) : ℂ :=
  (if N z * N (y - z) = a then 1 else 0) - (q : ℂ)⁻¹

def Spec (C : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a : ZMod p), 2 < p → a ≠ 0 →
    let K := fun (f : V p → ℂ) (x : V p) =>
      (∑ y : V p, if N x * N (y-x) = a then f y else 0) / (p : ℂ)
    let J := fun f : V p → ℂ => (∑ y, f y) / (p : ℂ)^2
    let L := fun f : V p → ℂ => Real.sqrt ((∑ x, ‖f x‖^2) / (p : ℝ)^2)
    ∀ f : V p → ℂ, L (fun x => K f x - J f) ≤ C * (p : ℝ)^(-(1:ℝ)/8) * L f

def Inter : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a : ZMod p), 2 < p → a ≠ 0 →
    let b := fun x : V p => a / N x
    let D := fun x z => 4*b x*b z - (N (x-z)-b x-b z)^2
    let χ := quadraticChar (ZMod p)
    let U := Finset.univ.filter (fun x : V p => N x ≠ 0)
    ∀ x ∈ U, ∀ z ∈ U,
      ((Finset.univ.filter (fun y : V p => N (y-x) = b x ∧ N (y-z) = b z)).card : ℤ) =
        if x = z then (p : ℤ) - χ (-1)
        else if N (x-z) = 0 then (if b x = b z then 0 else 1)
        else 1 + χ (D x z)

lemma cardV (q : ℕ) [NeZero q] : Fintype.card (V q) = q^2 := by
  simp [V, ZMod.card, sq]

lemma N_smul {R : Type} [CommRing R] (t : R) (w : R × R) :
    N (t • w) = t^2 * N w := by
  simp only [N, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma N_neg {R : Type} [CommRing R] (w : R × R) : N (-w) = N w := by
  simp [N]

end
end PDisp
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
