import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part029SlotDefs
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part044HermiteLeakage
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part063RestoreDecoder
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.FrameTypes
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part144NormalForm
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part151PolynomialTranslates
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part155ProbeIdentities
import Conjectures.Goldbach.AlpogeResearchHeightExceptionCount.Part158Decoding

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Existence
section

/-!
# Horizontal packets for unbounded-degree finite obstruction

Putting together orbit, interpolation and decoding.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

open Filter

/-- Strong packet families with robust decoding. -/
theorem robustPacketExistence : RobustPacketExistence := by
  intro d s _ _ B _ a ha ha'
  filter_upwards [eventually_ge_atTop (d^3)] with q hq
  have h (p : ℕ) [Fact p.Prime] :
      ∃ P : OAI.NumberTheory.ABC.Decoder.Packet (Reduct d s p) p, Supports B P a q ∧ Robust P a q := by
    obtain ⟨o⟩ := NormalForm.nonempty_orbit p B
    obtain ⟨fr, hfr⟩ := frame_realize o q a hq ha ha'
    exact ⟨_, hfr, fr.robust ha.le (ha'.trans (by norm_num))⟩
  exact ⟨fun p _ => (h p).choose, fun p _ => (h p).choose_spec.1, fun p _ => (h p).choose_spec.2⟩

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket

end

-- OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Endpoint
section

/-!
# Endpoint of transport, starting point of the price argument

Variant of the statement in `assembly:data`, `assembly:impossible`
of *Witt jets, the abc conjecture, and uniform heights on marked curves*.
Here:

* parameters are specialized to master-scale choices;
* arbitrary number fields are allowed (in universe 0 to match the price
  library; this suffices for abc);
* transport matrices are over the ring of integers of the probe field and we bound their archimedean
  entries in each channel;
* at arbitrarily large primes we require residue data, including a
  reduction homomorphism to the prime field (no unramified hypothesis);
* the robust decoder is expressed and used in a matrix identity form;
* split error ranks are expressed using vertical concatenation for the
  common-kernel requirement;
* needed probe rank is derived, not hypothesized;
* the initial-height condition (put here on every height, harmless since
  heights are increasing) uses a denominator also including log probe
  column dimension (bounded by log probe row dimension under full column rank).

The obstruction is stated separately as the proposition `NoTransport`.
It is this variant we use on the route to Theorems A-C here; we aren't claiming
to have derived `assembly:impossible` in full generality from it.
-/

section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Cost

open NumberField Filter
open Fintype (card)
open Real (exp log)

/-- Fixed characteristic-zero data. -/
structure Data (K : Type) [Field K] [NumberField K]
    (σ : Scale) extends ProbeData K σ where
  /-- Transport coordinates, row or column. -/
  D : Type
  /-- Input masks. -/
  Minus : Type
  /-- Output masks. -/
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
  /-- Transport on one channel at one label. -/
  R : Fin σ.N → Fin σ.n → Matrix D D (𝓞 K)
  det_ne (i j) : (R i j).det ≠ 0
  small (i j y x) (v : InfinitePlace K) : v (R i j y x) ≤ exp (σ.zeta * h i / (4 * σ.n))

namespace Data

instance fieldvojpack161p0 : OAI.linearFormFieldType (@finD) := @finD
instance fieldvojpack161p1 : OAI.linearFormFieldType (@decD) := @decD
instance fieldvojpack161p2 : OAI.linearFormFieldType (@inhD) := @inhD
instance fieldvojpack161p3 : OAI.linearFormFieldType (@finMinus) := @finMinus
instance fieldvojpack161p4 : OAI.linearFormFieldType (@decMinus) := @decMinus
instance fieldvojpack161p5 : OAI.linearFormFieldType (@inhMinus) := @inhMinus
instance fieldvojpack161p6 : OAI.linearFormFieldType (@finPlus) := @finPlus
instance fieldvojpack161p7 : OAI.linearFormFieldType (@decPlus) := @decPlus
instance fieldvojpack161p8 : OAI.linearFormFieldType (@inhPlus) := @inhPlus

variable {K : Type} [Field K] [NumberField K] {σ : Scale}

/-- Residue evidence at a single prime. -/
structure Residue (d : Data K σ) (p : ℕ) [Fact p.Prime] where
  red : 𝓞 K →+* ZMod p
  /-- Ambient space coordinates. -/
  V : Type
  /-- Packet coordinates. -/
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

instance fieldvojpack161p9 : OAI.linearFormFieldType (@Residue.finV) := @Residue.finV
instance fieldvojpack161p10 : OAI.linearFormFieldType (@Residue.finB) := @Residue.finB
instance fieldvojpack161p11 : OAI.linearFormFieldType (@Residue.decV) := @Residue.decV
instance fieldvojpack161p12 : OAI.linearFormFieldType (@Residue.decB) := @Residue.decB
instance fieldvojpack161p13 : OAI.linearFormFieldType (@Residue.inhV) := @Residue.inhV
instance fieldvojpack161p14 : OAI.linearFormFieldType (@Residue.inhB) := @Residue.inhB

variable (d : Data K σ)

/-- Residue evidence at arbitrarily large primes with polynomial growth. -/
def Decodable : Prop :=
  ∃ e : ℕ, ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (r : d.Residue p), card r.V ≤ p ^ e

/-- Heights sufficiently large relative to dimensions. -/
def Tall (h₀ : ℝ) : Prop :=
  ∀ i, h₀ * (1 + log (card d.Row) + log (card d.Col) + log (card d.D)) ≤ d.h i

end Data

/-- Proposition: incompatibility of transport and saving. -/
def NoTransport : Prop :=
  ∀ σ, ∃ h₀ : ℝ, ∀ (K : Type) [Field K] [NumberField K]
    (d : Data K σ), d.Tall h₀ → ¬d.Decodable

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice

end
end
