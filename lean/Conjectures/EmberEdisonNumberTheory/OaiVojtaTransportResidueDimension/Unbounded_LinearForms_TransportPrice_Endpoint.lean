import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part029SlotDefs
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part044HermiteLeakage
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part063RestoreDecoder

/-
SPDX-License-Identifier: Apache-2.0
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0: https://www.apache.org/licenses/LICENSE-2.0
-/

section
namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost

open NumberField Filter
open Fintype (card)
open Real (exp log)

 
structure Data (K : Type) [Field K] [NumberField K]
    (σ : Scale) extends ProbeData K σ where
   
  D : Type
   
  Minus : Type
   
  Plus : Type
  [finD : Fintype D]
  [decD : DecidableEq D]
  [inhD : Nonempty D]
  [finMinus : Fintype Minus]
  [decMinus : DecidableEq Minus]
  [inhMinus : Nonempty Minus]
  [finPlus : Fintype Plus]
  [decPlus : DecidableEq Plus]
  [inhPlus : Nonempty Plus]
  minus : D → Minus
  plus : D → Plus
  even_minus : Transport.EvenFibers minus
  even_plus : Transport.EvenFibers plus
  size_minus : log (card Minus) ≤ σ.B
  size_plus : log (card Plus) ≤ σ.cmask * σ.B
   
  R : Fin σ.N → Fin σ.n → Matrix D D (𝓞 K)
  det_ne (i j) : (R i j).det ≠ 0
  small (i j y x) (v : InfinitePlace K) : v (R i j y x) ≤ exp (σ.zeta * h i / (4 * σ.n))

namespace Data

variable {K : Type} [Field K] [NumberField K] {σ : Scale}

instance transportDataFind (d : Data K σ) : Fintype d.D := d.finD
instance transportDataDecd (d : Data K σ) : DecidableEq d.D := d.decD
instance transportDataInhd (d : Data K σ) : Nonempty d.D := d.inhD
instance transportDataFinminus (d : Data K σ) : Fintype d.Minus := d.finMinus
instance transportDataDecminus (d : Data K σ) : DecidableEq d.Minus := d.decMinus
instance transportDataInhminus (d : Data K σ) : Nonempty d.Minus := d.inhMinus
instance transportDataFinplus (d : Data K σ) : Fintype d.Plus := d.finPlus
instance transportDataDecplus (d : Data K σ) : DecidableEq d.Plus := d.decPlus
instance transportDataInhplus (d : Data K σ) : Nonempty d.Plus := d.inhPlus

 
structure Residue (d : Data K σ) (p : ℕ) [Fact p.Prime] where
  red : 𝓞 K →+* ZMod p
   
  V : Type
   
  B : Type
  [finV : Fintype V]
  [finB : Fintype B]
  [decV : DecidableEq V]
  [decB : DecidableEq B]
  [inhV : Nonempty V]
  [inhB : Nonempty B]
  aspect : log (card V) ≤ σ.S ^ 5 + log (card B)
  π : Matrix B V (ZMod p)
  Fminus : d.Minus → Matrix V B (ZMod p)
  Fplus : Fin σ.N → Fin σ.n → d.Plus → Matrix V B (ZMod p)
  proj_minus (a) : π * Fminus a = 1
  proj_plus (i j b) : π * Fplus i j b = 1
  split : HasSplit σ.lam σ.kappa σ.B (fun i j =>
    Transport.discrepancy (Fminus ∘ d.minus) (Fplus i j ∘ d.plus)
      ((d.R i j).map red))
  decode : Decoder.HasDecode σ.beta (fun i a => (d.probe i a).map red) d.first π Fplus

instance transportResidueFinv {d : Data K σ} {p : ℕ} [Fact p.Prime] (r : d.Residue p) : Fintype r.V := r.finV
instance transportResidueFinb {d : Data K σ} {p : ℕ} [Fact p.Prime] (r : d.Residue p) : Fintype r.B := r.finB
instance transportResidueDecv {d : Data K σ} {p : ℕ} [Fact p.Prime] (r : d.Residue p) : DecidableEq r.V := r.decV
instance transportResidueDecb {d : Data K σ} {p : ℕ} [Fact p.Prime] (r : d.Residue p) : DecidableEq r.B := r.decB
instance transportResidueInhv {d : Data K σ} {p : ℕ} [Fact p.Prime] (r : d.Residue p) : Nonempty r.V := r.inhV
instance transportResidueInhb {d : Data K σ} {p : ℕ} [Fact p.Prime] (r : d.Residue p) : Nonempty r.B := r.inhB

variable (d : Data K σ)

 
def Decodable : Prop :=
  ∃ e : ℕ, ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (r : d.Residue p), card r.V ≤ p ^ e

 
def Tall (h₀ : ℝ) : Prop :=
  ∀ i, h₀ * (1 + log (card d.Row) + log (card d.Col) + log (card d.D)) ≤ d.h i

end Data

 
def NoTransport : Prop :=
  ∀ σ, ∃ h₀ : ℝ, ∀ (K : Type) [Field K] [NumberField K]
    (d : Data K σ), d.Tall h₀ → ¬d.Decodable

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
