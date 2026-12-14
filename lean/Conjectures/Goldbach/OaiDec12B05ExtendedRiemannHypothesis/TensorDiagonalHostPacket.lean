import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorDiagonalHostCargo
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorDiagonal5

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostPacket.lean -/
section

/- # Packets and plans

We define a universal signed count for the diagonalizing host.

* A packet will, in a simulation, stand for a row of the simulated soup,
  or blank, or an exterior contribution (the use of an input bit in the soup).
  Accordingly it can carry a label, a weight, three special amounts and an
  array of contributions to the charges.
* A plan is one site's block of ordinary packets, with one additional exterior
  packet. In the count we sum over assignments of plans to sites. We ask
  that the distributed array of ordinary packets be sorted (thus summing
  effectively over multisets) and that the special and charge totals satisfy
  the constraints at their addresses.
* Additionally we require that each packet be **permitted**, according
  to the input bits (which will describe the soup). By the pair lifting
  identity this looks like:
   - The packet consists of the data listed above (the payload), and a script.
   - There is a list of requests depending on this packet and (if exterior)
     the actual site's input data. The requests ask that specific input bits
     be true. The packet is permitted if all its requests are honored.
   - For a given soup we will choose input bits such that the permitted
     packets are in bijection with the options in the simulation.
* Here we also show that all these checks on plans except the sorting amount
  to **one cargo check** on blocks of letters computed cheaply by the sites.
  To incorporate requests, use additive scores on input bits. -/

section
noncomputable section
private abbrev gradeIndexHostPacket0 : ℕ :=
    1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostPacket1 : ℕ :=
    10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostPacket2 : ℕ :=
    100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostPacket3 : ℕ :=
    1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostPacket4 : ℕ :=
    1000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostPacket5 : ℕ :=
    1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostPacket6 : ℕ :=
    100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostPacket7 : ℕ :=
    10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostPacket8 : ℕ :=
    10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000
private abbrev gradeIndexHostPacket9 : ℕ :=
    20000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostPacket10 : ℕ :=
    100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostPacket11 : ℕ :=
    9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostPacket12 : ℕ :=
    9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
private abbrev gradeIndexHostPacket13 : ℕ :=
    9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostPacket14 : ℕ :=
    9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
private abbrev gradeIndexHostPacket15 : ℕ :=
    9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334
private abbrev gradeIndexHostPacket16 : ℕ :=
    9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostPacket17 : ℕ :=
    1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

open Codec

variable (s : Scale)

/- Weight in -1, 0, 1. -/
abbrev Weight := Signed 0

theorem wt_abs (u : Weight) : |u.val| ≤ 1 := by
  have := u.property
  rw [abs_le]; omega

/- Fixed arity of charge contributions per packet. -/
abbrev arity := s.B (10^600)
abbrev Notes := Fin (arity s) → Box s × Amt s
abbrev notesCodec : Codec (Notes s) :=
  pi fun _ => (boxCodec s).prod (amtCodec s)

structure Payload where
  label : Label s
  wt : Weight
  special : Fin 3 → Amt s
  notes : Notes s

def payloadEquiv : Payload s ≃ Label s × Weight × (Fin 3 → Amt s) × Notes s where
  toFun a := (a.label, a.wt, a.special, a.notes)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev payloadCodec : Codec (Payload s) :=
  ((labelCodec s).prod ((signed 0).prod
    ((pi fun _ => amtCodec s).prod (notesCodec s)))).equiv (payloadEquiv s)

/- Data to be tested by permissions. -/
abbrev Data := Option s.Header × Payload s

abbrev dataCodec : Codec (Data s) :=
  s.headerCodec.option.prod (payloadCodec s)

/- Test cost (also length of script). -/
abbrev testBudget := s.B (10^700)

/- Width for the permission test. -/
abbrev arityGate := s.B 30000

abbrev Script := JointPairs.Script (testBudget s) (arityGate s)
abbrev scriptCodec : Codec (Script s) := JointPairs.scriptCodec _ _

structure Packet where
  body : Payload s
  script : Script s

def packetEquiv : Packet s ≃ Payload s × Script s where
  toFun u := (u.body, u.script)
  invFun t := ⟨t.1, t.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev packetCodec : Codec (Packet s) :=
  ((payloadCodec s).prod (scriptCodec s)).equiv (packetEquiv s)

instance : Finite (Packet s) := (packetCodec s).finite_dom
instance : LinearOrder (Packet s) := (packetCodec s).order

set_option maxRecDepth 10000 in
theorem fast_payload (w : ℕ) : (payloadCodec s).Fast w (s.B (10^615)) :=
  let hn := fast_pi_fin (arity s) ((fast_box s w).prod (fast_amt s w))
  let hh := (fast_label s w).prod ((fast_signed 0).prod ((fast_pi_fin 3 (fast_amt s w)).prod hn))
  (hh.equiv (payloadEquiv s)).mono (by exact (@Nat.le_trans (span s + (7 * 0 + 37 + (3 * (s.B (10 ^ 612) + 1) + arity s * (s.B
      (10 ^ 611) + s.B (10 ^ 612) + 1 + 1) + 1) + 1) + 1) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket4 0 10)) (s.B
      (10 ^ 615)) (@BoundCore.R_add s true (span s + (7 * 0 + 37 + (3 * (s.B (10 ^ 612) + 1) + arity s * (s.B (10 ^ 611) + s.B
      (10 ^ 612) + 1 + 1) + 1) + 1)) 1 (@BoundCore.G.mk 0 gradeIndexHostPacket4 0 9) 9 1
      (@BoundCore.R_add s true (span s) (7 * 0 + 37 + (3 * (s.B (10 ^ 612) + 1) + arity s * (s.B (10 ^ 611) + s.B
      (10 ^ 612) + 1 + 1) + 1) + 1) (@BoundCore.G.mk 0 gradeIndexHostPacket4 0 1) 1 8 (@BoundCore.R_trans true (span s)
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket1 0 1)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostPacket4 0 1)) (@BoundCore.R_of_eq true (s.B (10 ^ 610)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostPacket1 0 1)) (@BoundCore.v_B s gradeIndexHostPacket1)) (@Nat.le_of_lt (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostPacket1 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket4 0 1))
      (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostPacket1 0 1) (@BoundCore.G.mk 0 gradeIndexHostPacket4 0 1) rfl)))
      (@BoundCore.R_add s true (7 * 0 + 37 + (3 * (s.B (10 ^ 612) + 1) + arity s * (s.B (10 ^ 611) + s.B
      (10 ^ 612) + 1 + 1) + 1)) 1 (@BoundCore.G.mk 0 gradeIndexHostPacket4 0 7) 7 1
      (@BoundCore.R_add s true (7 * 0 + 37) (3 * (s.B (10 ^ 612) + 1) + arity s * (s.B (10 ^ 611) + s.B (10 ^ 612) + 1 + 1) + 1)
      (@BoundCore.G.mk 0 gradeIndexHostPacket4 0 1) 1 6 (@BoundCore.R_trans true (7 * 0 + 37) (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 37)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket4 0 1))
      (@BoundCore.R_add s true (7 * 0) 37 (@BoundCore.G.mk 0 0 0 0) 0 37 (@BoundCore.R_mul s true 7 0 (@BoundCore.G.mk 0 0 0 7)
      (@BoundCore.G.mk 0 0 0 0) (@BoundCore.R_of_eq true 7 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 7)) (@BoundCore.v_lit s 7))
      (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0))) (@BoundCore.R_of_eq true 37
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 37)) (@BoundCore.v_lit s 37))) (@Nat.le_of_lt (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 37)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket4 0 1)) (@BoundCore.lt_of_dom s
      (@BoundCore.G.mk 0 0 0 37) (@BoundCore.G.mk 0 gradeIndexHostPacket4 0 1) rfl)))
      (@BoundCore.R_add s true (3 * (s.B (10 ^ 612) + 1) + arity s * (s.B (10 ^ 611) + s.B (10 ^ 612) + 1 + 1)) 1
      (@BoundCore.G.mk 0 gradeIndexHostPacket4 0 5) 5 1 (@BoundCore.R_add s true (3 * (s.B (10 ^ 612) + 1)) (arity s * (s.B
      (10 ^ 611) + s.B (10 ^ 612) + 1 + 1)) (@BoundCore.G.mk 0 gradeIndexHostPacket4 0 1) 1 4
      (@BoundCore.R_trans true (3 * (s.B (10 ^ 612) + 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket3 0 6))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket4 0 1)) (@BoundCore.R_mul s true 3 (s.B (10 ^ 612) + 1)
      (@BoundCore.G.mk 0 0 0 3) (@BoundCore.G.mk 0 gradeIndexHostPacket3 0 2) (@BoundCore.R_of_eq true 3 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v_lit s 3)) (@BoundCore.R_add s true (s.B (10 ^ 612)) 1
      (@BoundCore.G.mk 0 gradeIndexHostPacket3 0 1) 1 1 (@BoundCore.R_of_eq true (s.B (10 ^ 612)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostPacket3 0 1)) (@BoundCore.v_B s gradeIndexHostPacket3)) (@BoundCore.R_trans true 1
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket3 0 1))
      (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket3 0 1))
      (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexHostPacket3 0 1) rfl))))) (@Nat.le_of_lt
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket3 0 6)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostPacket4 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostPacket3 0 6)
      (@BoundCore.G.mk 0 gradeIndexHostPacket4 0 1) rfl))) (@BoundCore.R_mul s true (arity s) (s.B (10 ^ 611) + s.B
      (10 ^ 612) + 1 + 1) (@BoundCore.G.mk 0 gradeIndexHostPacket0 0 1) (@BoundCore.G.mk 0 gradeIndexHostPacket3 0 4)
      (@BoundCore.R_of_eq true (s.B (10 ^ 600)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket0 0 1))
      (@BoundCore.v_B s gradeIndexHostPacket0)) (@BoundCore.R_add s true (s.B (10 ^ 611) + s.B (10 ^ 612) + 1) 1
      (@BoundCore.G.mk 0 gradeIndexHostPacket3 0 3) 3 1 (@BoundCore.R_add s true (s.B (10 ^ 611) + s.B (10 ^ 612)) 1
      (@BoundCore.G.mk 0 gradeIndexHostPacket3 0 2) 2 1 (@BoundCore.R_add s true (s.B (10 ^ 611)) (s.B (10 ^ 612))
      (@BoundCore.G.mk 0 gradeIndexHostPacket3 0 1) 1 1 (@BoundCore.R_trans true (s.B (10 ^ 611)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostPacket2 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket3 0 1))
      (@BoundCore.R_of_eq true (s.B (10 ^ 611)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket2 0 1))
      (@BoundCore.v_B s gradeIndexHostPacket2)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket2 0 1))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket3 0 1)) (@BoundCore.lt_of_dom s
      (@BoundCore.G.mk 0 gradeIndexHostPacket2 0 1) (@BoundCore.G.mk 0 gradeIndexHostPacket3 0 1) rfl)))
      (@BoundCore.R_of_eq true (s.B (10 ^ 612)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket3 0 1))
      (@BoundCore.v_B s gradeIndexHostPacket3))) (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket3 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket3 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
      (@BoundCore.G.mk 0 gradeIndexHostPacket3 0 1) rfl)))) (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket3 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket3 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
      (@BoundCore.G.mk 0 gradeIndexHostPacket3 0 1) rfl)))))) (@BoundCore.R_trans true 1 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket4 0 1)) (@BoundCore.R_of_eq true 1
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket4 0 1)) (@BoundCore.lt_of_dom s
      (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexHostPacket4 0 1) rfl))))) (@BoundCore.R_trans true 1 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket4 0 1)) (@BoundCore.R_of_eq true 1
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket4 0 1)) (@BoundCore.lt_of_dom s
      (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexHostPacket4 0 1) rfl))))) (@BoundCore.R_trans true 1 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket4 0 1)) (@BoundCore.R_of_eq true 1
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket4 0 1)) (@BoundCore.lt_of_dom s
      (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexHostPacket4 0 1) rfl)))) (@Nat.le_trans (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostPacket4 0 10)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket5 0 1)) (s.B
      (10 ^ 615)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket4 0 10)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostPacket5 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostPacket4 0 10)
      (@BoundCore.G.mk 0 gradeIndexHostPacket5 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 615)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostPacket5 0 1)) (@BoundCore.v_B s gradeIndexHostPacket5)))))

set_option maxRecDepth 10000 in
theorem fast_packet (w : ℕ) : (packetCodec s).Fast w (s.B (10^710)) :=
  let hs := fast_pi_fin (testBudget s) (fast_word_fin w (arityGate s))
  (((fast_payload s w).prod hs).equiv (packetEquiv s)).mono (by exact (@Nat.le_trans (s.B (10 ^ 615) + testBudget s *
      (arityGate s + 1) + 1) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket8 0 4)) (s.B (10 ^ 710))
      (@BoundCore.R_add s true (s.B (10 ^ 615) + testBudget s * (arityGate s + 1)) 1
      (@BoundCore.G.mk 0 gradeIndexHostPacket8 0 3) 3 1 (@BoundCore.R_add s true (s.B (10 ^ 615)) (testBudget s *
      (arityGate s + 1)) (@BoundCore.G.mk 0 gradeIndexHostPacket8 0 1) 1 2 (@BoundCore.R_trans true (s.B (10 ^ 615))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket5 0 1)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostPacket8 0 1)) (@BoundCore.R_of_eq true (s.B (10 ^ 615)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostPacket5 0 1)) (@BoundCore.v_B s gradeIndexHostPacket5)) (@Nat.le_of_lt (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostPacket5 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket8 0 1))
      (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostPacket5 0 1) (@BoundCore.G.mk 0 gradeIndexHostPacket8 0 1) rfl)))
      (@BoundCore.R_mul s true (testBudget s) (arityGate s + 1) (@BoundCore.G.mk 0 gradeIndexHostPacket7 0 1)
      (@BoundCore.G.mk 0 30000 0 2) (@BoundCore.R_of_eq true (s.B (10 ^ 700)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostPacket7 0 1)) (@BoundCore.v_B s gradeIndexHostPacket7))
      (@BoundCore.R_add s true (arityGate s) 1 (@BoundCore.G.mk 0 30000 0 1) 1 1 (@BoundCore.R_of_eq true (s.B 30000)
      (@BoundCore.v s (@BoundCore.G.mk 0 30000 0 1)) (@BoundCore.v_B s 30000)) (@BoundCore.R_trans true 1 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 30000 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
      (@BoundCore.v s (@BoundCore.G.mk 0 30000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
      (@BoundCore.G.mk 0 30000 0 1) rfl)))))) (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket8 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket8 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
      (@BoundCore.G.mk 0 gradeIndexHostPacket8 0 1) rfl)))) (@Nat.le_trans (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostPacket8 0 4)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket10 0 1)) (s.B
      (10 ^ 710)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket8 0 4)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostPacket10 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostPacket8 0 4)
      (@BoundCore.G.mk 0 gradeIndexHostPacket10 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 710)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostPacket10 0 1)) (@BoundCore.v_B s gradeIndexHostPacket10)))))

set_option maxRecDepth 10000 in
theorem fast_data (w : ℕ) : (dataCodec s).Fast w (s.B (10^620)) :=
  (s.fast_headerCodec.option.prod (fast_payload s w)).mono (by exact (@Nat.le_trans (3 * s.B (10 ^ 9) + 1 + s.B (10 ^ 615) + 1)
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket5 0 3)) (s.B (10 ^ 620))
      (@BoundCore.R_add s true (3 * s.B (10 ^ 9) + 1 + s.B (10 ^ 615)) 1 (@BoundCore.G.mk 0 gradeIndexHostPacket5 0 2) 2 1
      (@BoundCore.R_add s true (3 * s.B (10 ^ 9) + 1) (s.B (10 ^ 615)) (@BoundCore.G.mk 0 gradeIndexHostPacket5 0 1) 1 1
      (@BoundCore.R_trans true (3 * s.B (10 ^ 9) + 1) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 4)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostPacket5 0 1)) (@BoundCore.R_add s true (3 * s.B (10 ^ 9)) 1
      (@BoundCore.G.mk 0 1000000000 0 3) 3 1 (@BoundCore.R_mul s true 3 (s.B (10 ^ 9)) (@BoundCore.G.mk 0 0 0 3)
      (@BoundCore.G.mk 0 1000000000 0 1) (@BoundCore.R_of_eq true 3 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3))
      (@BoundCore.v_lit s 3)) (@BoundCore.R_of_eq true (s.B (10 ^ 9)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1))
      (@BoundCore.v_B s 1000000000))) (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
      (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
      (@BoundCore.G.mk 0 1000000000 0 1) rfl)))) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 4))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket5 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1000000000 0 4)
      (@BoundCore.G.mk 0 gradeIndexHostPacket5 0 1) rfl))) (@BoundCore.R_of_eq true (s.B (10 ^ 615)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostPacket5 0 1)) (@BoundCore.v_B s gradeIndexHostPacket5))) (@BoundCore.R_trans true 1
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket5 0 1))
      (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket5 0 1))
      (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexHostPacket5 0 1) rfl)))) (@Nat.le_trans
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket5 0 3)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostPacket6 0 1)) (s.B (10 ^ 620)) (@Nat.le_of_lt (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostPacket5 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket6 0 1))
      (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostPacket5 0 3) (@BoundCore.G.mk 0 gradeIndexHostPacket6 0 1) rfl))
      (@BoundCore.R_of_eq false (s.B (10 ^ 620)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket6 0 1))
      (@BoundCore.v_B s gradeIndexHostPacket6)))))

def requests := JointPairs.count (dataCodec s) (testBudget s)

set_option maxRecDepth 10000 in
theorem requests_le : requests s ≤ s.B (10^710) := by
  rw [requests, JointPairs.count_eq]
  exact (@Nat.le_trans (((dataCodec s).len + testBudget s) ^ 2) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostPacket9 0 4)) (s.B (10 ^ 710)) (@BoundCore.R_pow s true
      ((dataCodec s).len + testBudget s) 2 (@BoundCore.G.mk 0 gradeIndexHostPacket7 0 2)
      (@BoundCore.R_add s true ((dataCodec s).len) (testBudget s) (@BoundCore.G.mk 0 gradeIndexHostPacket7 0 1) 1 1
      (@BoundCore.R_trans true ((dataCodec s).len) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket6 0 1)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostPacket7 0 1)) (@BoundCore.R_trans true ((dataCodec s).len) (s.B (10 ^ 620))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket6 0 1)) ((fast_data s 0).len_le)
      (@BoundCore.R_of_eq true (s.B (10 ^ 620)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket6 0 1))
      (@BoundCore.v_B s gradeIndexHostPacket6))) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket6 0 1))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket7 0 1)) (@BoundCore.lt_of_dom s
      (@BoundCore.G.mk 0 gradeIndexHostPacket6 0 1) (@BoundCore.G.mk 0 gradeIndexHostPacket7 0 1) rfl)))
      (@BoundCore.R_of_eq true (s.B (10 ^ 700)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket7 0 1))
      (@BoundCore.v_B s gradeIndexHostPacket7)))) (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket9 0 4))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket10 0 1)) (s.B (10 ^ 710)) (@Nat.le_of_lt (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostPacket9 0 4)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket10 0 1))
      (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostPacket9 0 4) (@BoundCore.G.mk 0 gradeIndexHostPacket10 0 1) rfl))
      (@BoundCore.R_of_eq false (s.B (10 ^ 710)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket10 0 1))
      (@BoundCore.v_B s gradeIndexHostPacket10))))

set_option maxRecDepth 10000 in
theorem width_le : JointPairs.width (dataCodec s) (testBudget s) (arityGate s) ≤ s.L := by
  change Nat.clog 2 (requests s) + _ ≤ _
  have h : Nat.clog 2 (requests s) ≤ s.B 1 := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    exact (@Nat.le_trans (requests s) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexHostPacket10))) (2 ^ s.B 1)
        (@BoundCore.R_trans true (requests s) (s.B (10 ^ 710)) (@Nat.pow 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 1 gradeIndexHostPacket10))) (requests_le s) (@BoundCore.R_of_eq true (s.B (10 ^ 710)) (@Nat.pow 2
        (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexHostPacket10))) (@BoundCore.L_B s gradeIndexHostPacket10)))
        (@Nat.le_trans (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexHostPacket10))) (@Nat.pow 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 1 0 1))) (2 ^ s.B 1) (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 1 gradeIndexHostPacket10))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1 0 1)))
        (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexHostPacket10)) (@BoundCore.v s
        (@BoundCore.G.mk 0 1 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 1 gradeIndexHostPacket10)
        (@BoundCore.G.mk 0 1 0 1) rfl))) (@BoundCore.L_pow s false 2 (s.B 1) (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 1 0 1)
        (@BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_of_eq false (s.B 1) (@BoundCore.v s (@BoundCore.G.mk 0 1 0 1))
        (@BoundCore.v_B s 1)))))
  exact (@Nat.le_trans (Nat.clog 2 (requests s) + (arityGate s + arityGate s)) (@BoundCore.v s (@BoundCore.G.mk 0 30000 0 3)) s.L
      (@BoundCore.R_add s true (Nat.clog 2 (requests s)) (arityGate s + arityGate s) (@BoundCore.G.mk 0 30000 0 1) 1 2
      (@BoundCore.R_trans true (Nat.clog 2 (requests s)) (@BoundCore.v s (@BoundCore.G.mk 0 1 0 1)) (@BoundCore.v s
      (@BoundCore.G.mk 0 30000 0 1)) (@BoundCore.R_trans true (Nat.clog 2 (requests s)) (s.B 1) (@BoundCore.v s
      (@BoundCore.G.mk 0 1 0 1)) h (@BoundCore.R_of_eq true (s.B 1) (@BoundCore.v s (@BoundCore.G.mk 0 1 0 1))
      (@BoundCore.v_B s 1))) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 1 0 1)) (@BoundCore.v s
      (@BoundCore.G.mk 0 30000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1 0 1) (@BoundCore.G.mk 0 30000 0 1) rfl)))
      (@BoundCore.R_add s true (arityGate s) (arityGate s) (@BoundCore.G.mk 0 30000 0 1) 1 1 (@BoundCore.R_of_eq true (s.B 30000)
      (@BoundCore.v s (@BoundCore.G.mk 0 30000 0 1)) (@BoundCore.v_B s 30000)) (@BoundCore.R_of_eq true (s.B 30000)
      (@BoundCore.v s (@BoundCore.G.mk 0 30000 0 1)) (@BoundCore.v_B s 30000)))) (@Nat.le_trans (@BoundCore.v s
      (@BoundCore.G.mk 0 30000 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) s.L (@Nat.le_of_lt (@BoundCore.v s
      (@BoundCore.G.mk 0 30000 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s
      (@BoundCore.G.mk 0 30000 0 3) (@BoundCore.G.mk 0 1000000 0 1) rfl)) (@BoundCore.R_of_eq false (s.B 1000000) (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.v_B s 1000000))))

/- Log ordinary packets per site. -/
def qh := (peak-gap/10) * s.T

theorem pow_qh : 2 ^ qh s = s.B (peak-gap/10) := (s.B_eq _).symm

/- One exterior (+ many ordinary) slots per site. -/
abbrev Seat := Option (Pos (qh s))

theorem seat_card : Fintype.card (Seat s) = s.B (peak-gap/10) + 1 := by
  simp [Seat, Pos, pow_qh]

abbrev Plan := Seat s → Packet s

abbrev Plans := s.pid → Plan s

abbrev planCodec : Codec (Plan s) :=
  pi fun _ => packetCodec s

set_option maxRecDepth 10000 in
theorem fast_plan (w : ℕ) : (planCodec s).Fast w (s.B (peak-gap/15)) :=
  (Fast.pi fun _ => fast_packet s w).mono (by
    rw [Nat.card_eq_fintype_card, seat_card]
    exact (@Nat.le_trans ((s.B (peak - gap / 10) + 1) * (s.B (10 ^ 710) + 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostPacket13 0 4)) (s.B (peak - gap / 15))
        (@BoundCore.R_mul s true (s.B (peak - gap / 10) + 1) (s.B (10 ^ 710) + 1) (@BoundCore.G.mk 0 gradeIndexHostPacket11 0 2)
        (@BoundCore.G.mk 0 gradeIndexHostPacket10 0 2) (@BoundCore.R_add s true (s.B (peak - gap / 10)) 1
        (@BoundCore.G.mk 0 gradeIndexHostPacket11 0 1) 1 1 (@BoundCore.R_of_eq true (s.B (peak - gap / 10)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostPacket11 0 1)) (@BoundCore.v_B s gradeIndexHostPacket11)) (@BoundCore.R_trans true 1
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket11 0 1))
        (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket11 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexHostPacket11 0 1) rfl))))
        (@BoundCore.R_add s true (s.B (10 ^ 710)) 1 (@BoundCore.G.mk 0 gradeIndexHostPacket10 0 1) 1 1
        (@BoundCore.R_of_eq true (s.B (10 ^ 710)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket10 0 1))
        (@BoundCore.v_B s gradeIndexHostPacket10)) (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket10 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket10 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
        (@BoundCore.G.mk 0 gradeIndexHostPacket10 0 1) rfl))))) (@Nat.le_trans (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostPacket13 0 4)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket15 0 1)) (s.B
        (peak - gap / 15)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket13 0 4)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostPacket15 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostPacket13 0 4)
        (@BoundCore.G.mk 0 gradeIndexHostPacket15 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (peak - gap / 15)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostPacket15 0 1)) (@BoundCore.v_B s gradeIndexHostPacket15)))))

variable {s}

def request (h : Option s.Header) (u : Packet s) (i : Fin (requests s)) : s.pid :=
  JointPairs.request (width_le s) (h, u.body) u.script i

def Allowed (x : s.Input) (h : Option s.Header) (u : Packet s) : Prop :=
  ∀ i, x (request h u i) = true

def notesAmt (t : Notes s) (b : Box s) : ℤ :=
  ∑ j, postAt (t j).1 (t j).2.val b

def header (x : s.Input) (i : s.Pin) (p : s.pid) : s.Header :=
  (p, x p, i)

def tag (h : s.Header) : Seat s → Option s.Header
  | none => some h
  | some _ => none

/- The ordinary packets. -/
def ordinary (u : Plan s) : Block (qh s) (Packet s) :=
  fun j => u (some j)

def queue (v : Plans s) := flatten s _ (ordinary ∘ v)

def weight (u : Plan s) : ℤ :=
  ∏ a, (u a).body.wt.val

def weights (v : Plans s) : ℤ :=
  ∏ p, weight (v p)

def Permitted (x : s.Input) (i : s.Pin) (v : Plans s) : Prop :=
  ∀ p a, Allowed x (tag (header x i p) a) (v p a)

structure Admissible (x : s.Input) (i : s.Pin) (v : Plans s) : Prop where
  permitted : Permitted x i v
  sorted : Monotone (queue v)
  box (b) : ∑ p, ∑ a, notesAmt (v p a).body.notes b ≤ b.1.toNat
  special (j) : ∑ p, ∑ a, ((v p a).body.special j).val ≤ 0

/- Our universal signed count. -/
def score (x : s.Input) (i : s.Pin) : ℤ :=
  ∑ᶠ v : {v // Admissible x i v}, weights v.val

theorem weight_abs (u : Plan s) : |weight u| ≤ 1 := by
  unfold weight
  generalize (Finset.univ : Finset (Seat s)) = t
  induction t using Finset.induction_on with
  | empty => simp
  | insert _ _ hi ih =>
    rw [Finset.prod_insert hi, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (wt_abs _)).trans ih

/- ## Casting admissibility (except sorting) as cargo -/

def zeroAmt : Amt s := ⟨0, Nat.zero_le _⟩
def oneAmt : Amt s := ⟨1, Nat.one_le_two_pow⟩
def credit : Amt s := ⟨-((2 ^ span s : ℕ) : ℤ), by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩

abbrev Posts (s : Scale) :=
  Fin (arity s) ⊕ Fin 3 ⊕ Fin (requests s)

/- Notes, specials, requests. -/
def post (t : Option s.Header) (u : Packet s) : Posts s → Letter s
  | .inl j => ⟨.inl (u.body.notes j).1, (u.body.notes j).2⟩
  | .inr (.inl j) => ⟨.inr (.inl j), u.body.special j⟩
  | .inr (.inr j) => ⟨.inr (.inr (request t u j)), oneAmt⟩

/- If our input bit is true, credit it enough to pay for any requests. -/
def give (h : s.Header) : Letter s :=
  ⟨.inr (.inr h.1), if h.2.1 then credit else zeroAmt⟩

abbrev AllPosts (s : Scale) := Option (Seat s × Posts s)

def raw (h : s.Header) (u : Plan s) : AllPosts s → Letter s
  | none => give h
  | some (a, j) => post (tag h a) (u a) j

set_option maxRecDepth 10000 in
def allot (s : Scale) : AllPosts s ↪ Pos (ch s) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, Fintype.card_prod, seat_card,
      Fintype.card_sum, Fintype.card_sum]
    simp only [Pos, Fintype.card_fin, pow_ch]
    exact (@Nat.le_trans ((s.B (peak - gap / 10) + 1) * (arity s + (3 + requests s)) + 1) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostPacket13 0 7)) (s.B (peak - gap / 20))
        (@BoundCore.R_add s true ((s.B (peak - gap / 10) + 1) * (arity s + (3 + requests s))) 1
        (@BoundCore.G.mk 0 gradeIndexHostPacket13 0 6) 6 1 (@BoundCore.R_mul s true (s.B (peak - gap / 10) + 1) (arity s +
        (3 + requests s)) (@BoundCore.G.mk 0 gradeIndexHostPacket11 0 2) (@BoundCore.G.mk 0 gradeIndexHostPacket10 0 3)
        (@BoundCore.R_add s true (s.B (peak - gap / 10)) 1 (@BoundCore.G.mk 0 gradeIndexHostPacket11 0 1) 1 1
        (@BoundCore.R_of_eq true (s.B (peak - gap / 10)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket11 0 1))
        (@BoundCore.v_B s gradeIndexHostPacket11)) (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket11 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket11 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
        (@BoundCore.G.mk 0 gradeIndexHostPacket11 0 1) rfl)))) (@BoundCore.R_add s true (arity s) (3 + requests s)
        (@BoundCore.G.mk 0 gradeIndexHostPacket10 0 1) 1 2 (@BoundCore.R_trans true (arity s) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostPacket0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket10 0 1))
        (@BoundCore.R_of_eq true (s.B (10 ^ 600)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket0 0 1))
        (@BoundCore.v_B s gradeIndexHostPacket0)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket0 0 1))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket10 0 1)) (@BoundCore.lt_of_dom s
        (@BoundCore.G.mk 0 gradeIndexHostPacket0 0 1) (@BoundCore.G.mk 0 gradeIndexHostPacket10 0 1) rfl)))
        (@BoundCore.R_add s true 3 (requests s) (@BoundCore.G.mk 0 gradeIndexHostPacket10 0 1) 1 1 (@BoundCore.R_trans true 3
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket10 0 1))
        (@BoundCore.R_of_eq true 3 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v_lit s 3)) (@Nat.le_of_lt
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket10 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 3) (@BoundCore.G.mk 0 gradeIndexHostPacket10 0 1) rfl)))
        (@BoundCore.R_trans true (requests s) (s.B (10 ^ 710)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostPacket10 0 1)) (requests_le s) (@BoundCore.R_of_eq true (s.B (10 ^ 710)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostPacket10 0 1)) (@BoundCore.v_B s gradeIndexHostPacket10)))))) (@BoundCore.R_trans true 1
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket13 0 1))
        (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket13 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexHostPacket13 0 1) rfl)))) (@Nat.le_trans
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket13 0 7)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostPacket16 0 1)) (s.B (peak - gap / 20)) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostPacket13 0 7)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket16 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostPacket13 0 7)
        (@BoundCore.G.mk 0 gradeIndexHostPacket16 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (peak - gap / 20)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostPacket16 0 1)) (@BoundCore.v_B s gradeIndexHostPacket16))))))

/- The letters at one site. -/
def letters (h : s.Header) (u : Plan s) : Cargo.CargoBlock s :=
  Function.extend (allot s) (raw h u) (fun _ => ⟨.inr (.inl 0), zeroAmt⟩)

def cargo (x : s.Input) (i : s.Pin) (v : Plans s) (p : s.pid) :=
  letters (header x i p) (v p)

def balance (x : s.Input) (i : s.Pin) (v : Plans s) (d : Addr s) : ℤ :=
  ∑ p, ∑ k, charge (cargo x i v p k) d

theorem sum_letters (h : s.Header) (u : Plan s) (d : Addr s) :
    ∑ k, charge (letters h u k) d =
      charge (give h) d + ∑ a, ∑ j, charge (post (tag h a) (u a) j) d := by
  trans ∑ j, charge (raw h u j) d
  · symm
    apply Fintype.sum_of_injective (allot s) (allot s).injective
    · intro k hk
      rw [letters, Function.extend_apply' _ _ k hk]
      simp [charge, zeroAmt]
    · intro j
      rw [letters, (allot s).injective.extend_apply]
  · rw [Fintype.sum_option, Fintype.sum_prod_type]
    rfl

section

variable (x : s.Input) (i : s.Pin) (v : Plans s)

theorem balance_box (b) :
    balance x i v (.inl b) = ∑ p, ∑ a, notesAmt (v p a).body.notes b := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  simp [give, post, charge, postAt_apply, notesAmt, -Fintype.sum_option]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  split_ifs <;> rfl

theorem balance_special (j) :
    balance x i v (.inr (.inl j)) = ∑ p, ∑ a, ((v p a).body.special j).val := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  simp [give, post, charge, postAt_apply]

abbrev Reqs (s : Scale) := s.pid × Seat s × Fin (requests s)

def req (r : Reqs s) : s.pid :=
  request (tag (header x i r.1) r.2.1) (v r.1 r.2.1) r.2.2

def hits (q : s.pid) : Finset (Reqs s) :=
  Finset.univ.filter (fun r => q = req x i v r)

set_option maxRecDepth 10000 in
theorem balance_pid (q : s.pid) :
    balance x i v (.inr (.inr q)) =
      (if x q then -((2 ^ span s : ℕ) : ℤ) else 0) + (hits x i v q).card := by
  simp only [balance, cargo, sum_letters, Fintype.sum_sum_type]
  rw [Finset.sum_add_distrib]
  congr 1
  · simp [give, header, charge, postAt_apply]
    split_ifs with h <;> simp [h, credit, zeroAmt]
  · rw [show ((hits x i v q).card : ℤ) = ∑ _ ∈ hits x i v q, (1 : ℤ) by simp]
    rw [hits, Finset.sum_filter]
    simp [Fintype.sum_prod_type, post, charge, postAt_apply, oneAmt, -Fintype.sum_option, -Finset.sum_boole]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    apply Finset.sum_congr rfl
    intro c hc
    exact if_congr Iff.rfl rfl rfl

set_option maxRecDepth 10000 in
theorem reqs_card_le (s : Scale) : Fintype.card (Reqs s) ≤ 2 ^ span s := by
  have hp : Fintype.card s.pid = s.N := by simp [Scale.pid, Scale.N]
  rw [Fintype.card_prod, Fintype.card_prod, hp, seat_card, Fintype.card_fin]
  exact (@Nat.le_trans (s.N * ((s.B (peak - gap / 10) + 1) * requests s)) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000 0 2))) (2 ^ span s) (@BoundCore.L_mul s true s.N ((s.B (peak - gap / 10) + 1) * requests s)
      (@BoundCore.G.mk 0 1000000 0 1) 1 1 (@BoundCore.R_of_eq true s.N (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000 0 1))) (@BoundCore.L_N s)) (@BoundCore.R_trans true ((s.B (peak - gap / 10) + 1) * requests s)
      (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexHostPacket14))) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000 0 1))) (@BoundCore.L_mul s true (s.B (peak - gap / 10) + 1) (requests s)
      (@BoundCore.G.mk 0 0 1 gradeIndexHostPacket12) gradeIndexHostPacket12 gradeIndexHostPacket10
      (@BoundCore.R_trans true (s.B (peak - gap / 10) + 1) (@Nat.pow 2 (@Nat.add (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexHostPacket11)) 1)) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexHostPacket12))) (@BoundCore.L_add (s.B (peak - gap / 10)) 1 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexHostPacket11)) (@BoundCore.R_of_eq true (s.B (peak - gap / 10)) (@Nat.pow 2
      (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexHostPacket11))) (@BoundCore.L_B s gradeIndexHostPacket11))
      (@BoundCore.R_trans true 1 (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0))) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexHostPacket11))) (@BoundCore.L_lit_hi s 1 0 rfl) (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 0))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexHostPacket11))) (@BoundCore.two_lt
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexHostPacket11))
      (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 0) (@BoundCore.G.mk 0 0 1 gradeIndexHostPacket11) rfl)))))
      (@BoundCore.R_two true (@Nat.add (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexHostPacket11)) 1) (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexHostPacket12)) (@BoundCore.R_add s true (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexHostPacket11)) 1 (@BoundCore.G.mk 0 0 1 gradeIndexHostPacket11) gradeIndexHostPacket11 1
      (Nat.le_refl (BoundCore.v s { n := 0, b := 0, t := 1, c := gradeIndexHostPacket11 })) (@BoundCore.R_trans true 1
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 0 1 1)) (@BoundCore.R_of_eq true 1
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 0 1 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
      (@BoundCore.G.mk 0 0 1 1) rfl)))))) (@BoundCore.R_trans true (requests s) (s.B (10 ^ 710)) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexHostPacket10))) (requests_le s) (@BoundCore.R_of_eq true (s.B (10 ^ 710)) (@Nat.pow 2
      (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexHostPacket10))) (@BoundCore.L_B s gradeIndexHostPacket10))))
      (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexHostPacket14))) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000 0 1))) (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexHostPacket14))
      (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 1 gradeIndexHostPacket14)
      (@BoundCore.G.mk 0 1000000 0 1) rfl))))) (@Nat.le_trans (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2)))
      (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket1 0 1))) (2 ^ span s) (@Nat.le_of_lt (@Nat.pow 2
      (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2))) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostPacket1 0 1))) (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket1 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1000000 0 2)
      (@BoundCore.G.mk 0 gradeIndexHostPacket1 0 1) rfl))) (@BoundCore.L_pow s false 2 (span s) (@BoundCore.G.mk 0 0 0 1)
      (@BoundCore.G.mk 0 gradeIndexHostPacket1 0 1) (@BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_of_eq false (s.B (10 ^ 610))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket1 0 1)) (@BoundCore.v_B s gradeIndexHostPacket1)))))

theorem permitted_iff :
    Permitted x i v ↔ ∀ q, balance x i v (.inr (.inr q)) ≤ 0 := by
  constructor
  · intro h q
    rw [balance_pid]
    split
    · have := (hits x i v q).card_le_univ.trans (reqs_card_le s)
      omega
    · rename_i hx
      have : hits x i v q = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        rintro ⟨p, a, j⟩ he
        apply hx
        rw [(Finset.mem_filter.mp he).2]
        exact h p a j
      simp [this]
  · intro h p a j
    change x (req x i v (p, a, j)) = true
    specialize h (req x i v (p, a, j))
    by_contra hx
    rw [balance_pid, ite_eq_right hx] at h
    have : 0 < (hits x i v (req x i v (p, a, j))).card :=
      Finset.card_pos.mpr ⟨(p, a, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
    omega

theorem admissible_iff :
    Admissible x i v ↔ Monotone (queue v) ∧ Fits (cargo x i v) := by
  change _ ↔ _ ∧ ∀ d, balance x i v d ≤ limit d
  constructor
  · intro h
    refine ⟨h.sorted, ?_⟩
    rintro (b|j|q)
    · rw [balance_box]; exact h.box _
    · rw [balance_special]; exact h.special _
    · exact (permitted_iff ..).mp h.permitted q
  · rintro ⟨hs, hf⟩
    refine ⟨(permitted_iff ..).mpr fun q => hf _, hs, fun b => ?_, fun j => ?_⟩
    · rw [← balance_box x i]; exact hf _
    · rw [← balance_special x i]; exact hf _

end

/- ## Complexity -/

variable {σ : Type} {w k : ℕ} {S : Signals σ}

theorem easy_payload_iff {u : σ → Payload s} :
    (payloadCodec s).Easy w S k u ↔
      (labelCodec s).Easy w S k (fun a => (u a).label) ∧
      (signed 0).Easy w S k (fun a => (u a).wt) ∧
      (∀ j, (amtCodec s).Easy w S k (fun a => (u a).special j)) ∧
      (notesCodec s).Easy w S k (fun a => (u a).notes) := by
  rw [payloadCodec, easy_equiv_iff, easy_prod_iff, easy_prod_iff, easy_prod_iff,
    easy_pi_iff]
  rfl

theorem easy_packet_iff {u : σ → Packet s} :
    (packetCodec s).Easy w S k u ↔
      (payloadCodec s).Easy w S k (fun a => (u a).body) ∧
      (scriptCodec s).Easy w S k (fun a => (u a).script) :=
  easy_equiv_iff.trans easy_prod_iff

theorem easy_post {t : σ → Option s.Header} {u : σ → Packet s}
    (ht : s.headerCodec.option.Easy w S k t)
    (hu : (packetCodec s).Easy w S k u) (j) :
    (letterCodec s).Easy w S k (fun a => post (t a) (u a) j) := by
  obtain ⟨hb, hs⟩ := easy_packet_iff.mp hu
  obtain ⟨_, _, hm, hn⟩ := easy_payload_iff.mp hb
  rw [easy_letter_iff]
  rcases j with (j|j|j)
  · exact ⟨(hn.apply j).fst.inl, (hn.apply j).snd⟩
  · exact ⟨.const _, hm j⟩
  · exact ⟨(JointPairs.easy_request (width_le s) (ht.prod hb) hs j).inr.inr, .const _⟩

variable {h : σ → s.Header} {u : σ → Plan s}

theorem easy_raw (hh : s.headerCodec.Easy w S k h)
    (hu : (planCodec s).Easy w S k u) (j) :
    (letterCodec s).Easy w S (k+1) (fun a => raw (h a) (u a) j) := by
  rcases j with (_ | ⟨a, j⟩)
  · exact easy_letter_iff.mpr
      ⟨(hh.fst.mono (Nat.le_succ _)).inr.inr, Easy.ite (hh.snd.fst ()).test
        (.const (k := 0) credit) (.const (k := 0) zeroAmt)⟩
  · have ht : s.headerCodec.option.Easy w S k (fun x => tag (h x) a) := by
      cases a
      · exact hh.some
      · exact .const _
    exact (easy_post ht (hu.apply a) j).mono (Nat.le_succ _)

theorem easy_letters (hh : s.headerCodec.Easy w S k h)
    (hu : (planCodec s).Easy w S k u) :
    (blockCodec _ (letterCodec s)).Easy w S (k+1) (fun a => letters (h a) (u a)) := by
  refine easy_pi_iff.mpr fun i => ?_
  by_cases hi : i ∈ Set.range (allot s)
  · obtain ⟨j, rfl⟩ := hi
    simp only [letters, (allot s).injective.extend_apply]
    exact easy_raw hh hu j
  · simp only [letters, Function.extend_apply' _ _ i hi]
    exact .const _

theorem easy_ordinary (hu : (planCodec s).Easy w S k u) :
    (blockCodec _ (packetCodec s)).Easy w S k (fun a => ordinary (u a)) :=
  easy_pi_iff.mpr (fun j => hu.apply (some j))

set_option maxRecDepth 10000 in
theorem digits_weight (hu : (planCodec s).Easy w S 0 u) :
    Digits w S (s.B (10^1020)) (fun a => weight (u a)) := by
  have hw (j) := (easy_payload_iff.mp (easy_packet_iff.mp (hu.apply j)).1).2.1.signed_val
  exact (Digits.prod_sign Finset.univ (fun j _ => hw j)
    (fun j _ a => ((u a) j).body.wt.property)).mono (by
      rw [Finset.card_univ, seat_card]
      exact (@Nat.le_trans ((s.B (peak - gap / 10) + 1) * (2 * (0 + 6))) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostPacket11 0 24)) (s.B (10 ^ 1020))
          (@BoundCore.R_mul s true (s.B (peak - gap / 10) + 1) (2 * (0 + 6)) (@BoundCore.G.mk 0 gradeIndexHostPacket11 0 2)
          (@BoundCore.G.mk 0 0 0 12) (@BoundCore.R_add s true (s.B (peak - gap / 10)) 1
          (@BoundCore.G.mk 0 gradeIndexHostPacket11 0 1) 1 1 (@BoundCore.R_of_eq true (s.B (peak - gap / 10)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostPacket11 0 1)) (@BoundCore.v_B s gradeIndexHostPacket11)) (@BoundCore.R_trans true 1
          (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket11 0 1))
          (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
          (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket11 0 1))
          (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexHostPacket11 0 1) rfl))))
          (@BoundCore.R_mul s true 2 (0 + 6) (@BoundCore.G.mk 0 0 0 2) (@BoundCore.G.mk 0 0 0 6) (@BoundCore.R_of_eq true 2
          (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)) (@BoundCore.R_add s true 0 6
          (@BoundCore.G.mk 0 0 0 0) 0 6 (@BoundCore.R_of_eq true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0))
          (@BoundCore.v_lit s 0)) (@BoundCore.R_of_eq true 6 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 6))
          (@BoundCore.v_lit s 6))))) (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket11 0 24))
          (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket17 0 1)) (s.B (10 ^ 1020)) (@Nat.le_of_lt (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostPacket11 0 24)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostPacket17 0 1))
          (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostPacket11 0 24)
          (@BoundCore.G.mk 0 gradeIndexHostPacket17 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 1020)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostPacket17 0 1)) (@BoundCore.v_B s gradeIndexHostPacket17)))))

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

end
end

end

/- OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseASpeed.lean -/
section

/- # Local descriptions through mesoscopic certification

A fast loom with small vertex labels and a cheap local test gives a
locally describable soup. The only changes are the separator certificate,
the peer environment, and socket charges. This is a bit-level check of
the costs. -/

section
noncomputable section

private abbrev gradeIndexPhaseASpeed0 : ℕ := 100000000000000000000
private abbrev gradeIndexPhaseASpeed1 : ℕ :=
    10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseASpeed2 : ℕ :=
    100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Codec

abbrev Scale.loomBudget (s : Scale) := s.B (10^20)

namespace Loom

variable {s : Scale}

structure Fast (L : Loom s) (row : Codec L.R) : Prop where
  dim : Nat.card L.D ≤ s.B 1
  row_fast : row.Fast (s.mesoWidth) (s.loomBudget)
  test : Test (s.mesoWidth) row.env.src (s.loomBudget) L.test
  mark : Bit (s.mesoWidth) row.src (s.loomBudget) L.mark
  label : (Soup.inputCodec s).Easy (s.mesoWidth) row.src (s.loomBudget) L.label
  weight : Digits (s.mesoWidth) row.src (s.loomBudget) L.weight
  exp : Digits (s.mesoWidth) row.src (s.loomBudget) L.exp
  exp_small (r) : (L.exp r).natAbs ≤ 2^(s.loomBudget)
  charge (d) : Digits (s.mesoWidth) row.src (s.loomBudget) (fun r => L.charge r d)
  charge_small (r d) : (L.charge r d).natAbs ≤ 2^(s.loomBudget)

variable {L : Loom s} {row : Codec L.R}

set_option maxRecDepth 10000 in
private theorem row_fast (h : L.Fast row) (P : L.CutParams)
    (hn : ∀ {σ : Type} {S : Signals σ} {f : σ → L.R}, row.Easy (s.mesoWidth) S 0 f →
      ((Codec.fin s.mesoNames)).Easy (s.mesoWidth) S 0 (fun i => P.name (f i))) :
    (((row.prod P.sep.codec).env).subtype P.good).Fast (s.mesoWidth) (s.B (10^200)) := by
  let σ := Env P.Color
  let src := (row.prod P.sep.codec).env.src
  have self : (row.prod P.sep.codec).env.Easy (s.mesoWidth) src 0 id := .id _
  have first : row.env.Easy (s.mesoWidth) src 0 (fun e : σ => e.map Prod.fst) :=
    easy_env_iff.mpr ⟨self.self.fst, fun i => (self.nbr i).fst.fst.prod (self.nbr i).snd⟩
  have second : (((Codec.fin s.mesoNames)).prod P.sep.codec).env.Easy (s.mesoWidth) src 0
      (fun e : σ => e.map fun p => (P.name p.1,p.2)) :=
    easy_env_iff.mpr ⟨(hn self.self.fst).prod self.self.snd, fun i =>
      ((hn (self.nbr i).fst.fst).prod (self.nbr i).fst.snd).prod (self.nbr i).snd⟩
  have t := (h.test.comp first).and (P.sep.test_easy.comp second)
  exact (((h.row_fast.prod P.sep.fast).env).subtype t).mono (by
    simp only [Nat.mul_zero, Nat.zero_add]; exact (@Nat.le_trans (5 * (s.loomBudget + s.mesoBudget + 1) + 24 +
        (s.loomBudget + s.mesoBudget + 1) + 1) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 20)) (s.B (10 ^ 200))
        (@BoundCore.R_add s true (5 * (s.loomBudget + s.mesoBudget + 1) + 24 + (s.loomBudget + s.mesoBudget + 1)) 1
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 19) 19 1 (@BoundCore.R_add s true (5 * (s.loomBudget + s.mesoBudget + 1) + 24)
        (s.loomBudget + s.mesoBudget + 1) (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 16) 16 3
        (@BoundCore.R_add s true (5 * (s.loomBudget + s.mesoBudget + 1)) 24 (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 15) 15 1
        (@BoundCore.R_mul s true 5 (s.loomBudget + s.mesoBudget + 1) (@BoundCore.G.mk 0 0 0 5)
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 3) (@BoundCore.R_of_eq true 5 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 5))
        (@BoundCore.v_lit s 5)) (@BoundCore.R_add s true (s.loomBudget + s.mesoBudget) 1
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 2) 2 1 (@BoundCore.R_add s true s.loomBudget s.mesoBudget
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1) 1 1 (@BoundCore.R_trans true s.loomBudget (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1))
        (@BoundCore.R_of_eq true (s.B (10 ^ 20)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1))
        (@BoundCore.v_B s gradeIndexPhaseASpeed0)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.lt_of_dom s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1) rfl)))
        (@BoundCore.R_of_eq true (s.B (10 ^ 100)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1))
        (@BoundCore.v_B s gradeIndexPhaseASpeed1))) (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1) rfl))))) (@BoundCore.R_trans true 24 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 24)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.R_of_eq true 24
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 24)) (@BoundCore.v_lit s 24)) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 24)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.lt_of_dom s
        (@BoundCore.G.mk 0 0 0 24) (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1) rfl))))
        (@BoundCore.R_add s true (s.loomBudget + s.mesoBudget) 1 (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 2) 2 1
        (@BoundCore.R_add s true s.loomBudget s.mesoBudget (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1) 1 1
        (@BoundCore.R_trans true s.loomBudget (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.R_of_eq true (s.B (10 ^ 20)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) (@BoundCore.v_B s gradeIndexPhaseASpeed0)) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1) rfl))) (@BoundCore.R_of_eq true (s.B (10 ^ 100)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.v_B s gradeIndexPhaseASpeed1))) (@BoundCore.R_trans true 1
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1))
        (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1) rfl)))))
        (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1) rfl)))) (@Nat.le_trans (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 20)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed2 0 1)) (s.B
        (10 ^ 200)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 20)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed2 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 20)
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed2 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 200)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed2 0 1)) (@BoundCore.v_B s gradeIndexPhaseASpeed2)))))

private theorem ticket_easy {σ : Type} {S : Signals σ} {b : σ → Bool} {a : σ → s.pid × Bool}
    (hb : Bit (s.mesoWidth) S (s.loomBudget) b) (ha : (Soup.inputCodec s).Easy (s.mesoWidth) S (s.loomBudget) a)
    (v : Bool → ℤ) (hv : ∀ i, (v i).natAbs ≤ 1) :
    ((bool.prod (Soup.inputCodec s))).Emits (s.mesoWidth) S ((s.loomBudget)+1+((s.loomBudget)+1)) (fun x => ticket (v (b x))
        (a x)) := by
  have key (p : Bool) : ((bool.prod (Soup.inputCodec s))).Easy (s.mesoWidth) S ((s.loomBudget)+1) (fun x => (p,a x)) :=
    Easy.prod (.const _) (ha.mono (Nat.le_succ _))
  have bound (i) : (v i).natAbs ≤ 2^((s.loomBudget)+1) := (hv i).trans (Nat.one_le_pow _ _ (by decide))
  exact Emits.add
    (.single (key true) (fun i => hb.map (fun j => (v j).testBit i))
      (fun x => bound _) (Nat.zero_lt_succ _))
    (.single (key false) (fun i => hb.map (fun j => (-v j).testBit i))
      (fun x => by simpa using bound (b x)) (Nat.zero_lt_succ _))

set_option maxRecDepth 10000 in
private theorem tiny_fast (h : L.Fast row) : (tiny L.D).Fast (s.mesoWidth) (s.loomBudget) := by
  have len : (tiny L.D).len ≤ s.B 1 := by
    rw [len_tiny, Nat.clog_le_iff_le_pow (by decide)]
    exact h.dim.trans Nat.lt_two_pow_self.le
  exact (fast_short (len.trans ((show s.B 1 ≤ (s.mesoWidth) by exact (@Nat.le_trans (s.B 1) (@BoundCore.v s
      (@BoundCore.G.mk 0 1 0 1)) s.mesoWidth (@BoundCore.R_of_eq true (s.B 1) (@BoundCore.v s (@BoundCore.G.mk 0 1 0 1))
      (@BoundCore.v_B s 1)) (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 1 0 1)) (@BoundCore.v s
      (@BoundCore.G.mk 0 1000 0 1)) s.mesoWidth (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 1 0 1)) (@BoundCore.v s
      (@BoundCore.G.mk 0 1000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1 0 1) (@BoundCore.G.mk 0 1000 0 1) rfl))
      (@BoundCore.R_of_eq false (s.B 1000) (@BoundCore.v s (@BoundCore.G.mk 0 1000 0 1)) (@BoundCore.v_B s 1000))))).trans
    (le_max_right ..)))).mono (by exact (@Nat.le_trans ((tiny L.D).len + 1) (@BoundCore.v s
        (@BoundCore.G.mk 0 1 0 2)) s.loomBudget (@BoundCore.R_add s true ((tiny L.D).len) 1 (@BoundCore.G.mk 0 1 0 1) 1 1
        (@BoundCore.R_trans true ((tiny L.D).len) (s.B 1) (@BoundCore.v s (@BoundCore.G.mk 0 1 0 1)) len
        (@BoundCore.R_of_eq true (s.B 1) (@BoundCore.v s (@BoundCore.G.mk 0 1 0 1)) (@BoundCore.v_B s 1)))
        (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1 0 1))
        (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1 0 1)) (@BoundCore.lt_of_dom s
        (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 1 0 1) rfl)))) (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 1 0 2))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) s.loomBudget (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 1 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) (@BoundCore.lt_of_dom s
        (@BoundCore.G.mk 0 1 0 2) (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 20))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) (@BoundCore.v_B s gradeIndexPhaseASpeed0)))))

set_option maxRecDepth 10000 in
private theorem fastA (h : L.Fast row) (P : L.CutParams)
    (hn : ∀ {σ : Type} {S : Signals σ} {f : σ → L.R}, row.Easy (s.mesoWidth) S 0 f →
      ((Codec.fin s.mesoNames)).Easy (s.mesoWidth) S 0 (fun i => P.name (f i))) :
    P.soup.FastA := by
  let color := row.prod P.sep.codec
  let dart := color.prod port
  let rowC := color.env.subtype P.good
  let coord := ((bool.prod (Soup.inputCodec s))).sum ((tiny L.D).sum (dart.prod dart))
  have rk : row.len * 0 + (s.loomBudget) ≤ (s.loomBudget) := by rw [Nat.mul_zero, Nat.zero_add]
  have kc : (s.loomBudget) ≤ (s.B (10^200)) := by exact (@Nat.le_trans s.loomBudget (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) (s.B (10 ^ 200)) (@BoundCore.R_of_eq true (s.B (10 ^ 20)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) (@BoundCore.v_B s gradeIndexPhaseASpeed0)) (@Nat.le_trans (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed2 0 1)) (s.B
      (10 ^ 200)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseASpeed2 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)
      (@BoundCore.G.mk 0 gradeIndexPhaseASpeed2 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 200)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseASpeed2 0 1)) (@BoundCore.v_B s gradeIndexPhaseASpeed2))))
  have input : rowC.Easy (s.mesoWidth) rowC.src 0 id := .id _
  have self : color.env.Easy (s.mesoWidth) rowC.src 0 (fun r : P.Row => r.val) := input.val
  have base : row.Easy (s.mesoWidth) rowC.src 0 P.base := self.self.fst
  refine ⟨{
    row := rowC
    key := (Codec.fin s.mesoNames)
    coord := coord
    row_fast := row_fast h P hn
    key_fast := ?_
    coord_fast := ?_
    key_easy := (P.sep.key_easy.comp self.self.snd).mono (by
      rw [Nat.mul_zero, Nat.zero_add]; exact (@Nat.le_trans s.mesoBudget (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (s.B (10 ^ 200)) (@BoundCore.R_of_eq true (s.B (10 ^ 100))
          (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.v_B s gradeIndexPhaseASpeed1))
          (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexPhaseASpeed2 0 1)) (s.B (10 ^ 200)) (@Nat.le_of_lt (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed2 0 1))
          (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)
          (@BoundCore.G.mk 0 gradeIndexPhaseASpeed2 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 200)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexPhaseASpeed2 0 1)) (@BoundCore.v_B s gradeIndexPhaseASpeed2)))))
    threshold_easy := .const false
    weight_easy := (h.weight.comp base).mono (rk.trans kc)
    exp_small := fun r => (h.exp_small _).trans (Nat.pow_le_pow_right (by decide) kc)
    exp_easy := (h.exp.comp base).mono (rk.trans kc)
    charge_emits := ?_
    ext_emits := ?_
  }⟩
  · have clog : Nat.clog 2 s.mesoNames ≤ s.loomBudget :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr le_rfl
    exact (fast_fin _).mono (by exact (@Nat.le_trans ((Nat.clog 2 s.mesoNames + 3) * 3) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 6)) (s.B (10 ^ 200)) (@BoundCore.R_mul s true (Nat.clog 2 s.mesoNames + 3) 3
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 2) (@BoundCore.G.mk 0 0 0 3)
        (@BoundCore.R_add s true (Nat.clog 2 s.mesoNames) 3 (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1) 1 1
        (@BoundCore.R_trans true (Nat.clog 2 s.mesoNames) s.loomBudget (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) clog (@BoundCore.R_of_eq true (s.B (10 ^ 20)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) (@BoundCore.v_B s gradeIndexPhaseASpeed0))) (@BoundCore.R_trans true 3
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1))
        (@BoundCore.R_of_eq true 3 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v_lit s 3)) (@Nat.le_of_lt
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 3) (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1) rfl))))
        (@BoundCore.R_of_eq true 3 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v_lit s 3))) (@Nat.le_trans
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 6)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed2 0 1)) (s.B (10 ^ 200)) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 6)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed2 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 6)
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed2 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 200)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed2 0 1)) (@BoundCore.v_B s gradeIndexPhaseASpeed2)))))
  · have r : ((bool.prod (Soup.inputCodec s))).Fast (s.mesoWidth) (s.loomBudget) :=
      (fast_bool.prod ((fast_word _).prod fast_bool)).mono (by rw [Nat.card_fin]; exact (@Nat.le_trans (1 + (s.L + 1 + 1) + 1)
          (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 5)) s.loomBudget (@BoundCore.R_add s true (1 + (s.L + 1 + 1)) 1
          (@BoundCore.G.mk 0 1000000 0 4) 4 1 (@BoundCore.R_add s true 1 (s.L + 1 + 1) (@BoundCore.G.mk 0 1000000 0 1) 1 3
          (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1))
          (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
          (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s
          (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 1000000 0 1) rfl))) (@BoundCore.R_add s true (s.L + 1) 1
          (@BoundCore.G.mk 0 1000000 0 2) 2 1 (@BoundCore.R_add s true s.L 1 (@BoundCore.G.mk 0 1000000 0 1) 1 1
          (@BoundCore.R_of_eq true (s.B 1000000) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.v_B s 1000000))
          (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1))
          (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
          (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s
          (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 1000000 0 1) rfl)))) (@BoundCore.R_trans true 1 (@BoundCore.v s
          (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s
          (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
          (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
          (@BoundCore.G.mk 0 1000000 0 1) rfl))))) (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
          (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
          (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
          (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
          (@BoundCore.G.mk 0 1000000 0 1) rfl)))) (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 5)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) s.loomBudget (@Nat.le_of_lt (@BoundCore.v s
          (@BoundCore.G.mk 0 1000000 0 5)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1))
          (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1000000 0 5) (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1) rfl))
          (@BoundCore.R_of_eq false (s.B (10 ^ 20)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1))
          (@BoundCore.v_B s gradeIndexPhaseASpeed0)))))
    have d := (h.row_fast.prod P.sep.fast).prod fast_port
    exact (r.sum ((tiny_fast h).sum (d.prod d))).mono (by exact (@Nat.le_trans (3 * (s.loomBudget + (3 * (s.loomBudget +
        (s.loomBudget + s.mesoBudget + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1)) + 5)) + 5) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 115)) (s.B (10 ^ 200)) (@BoundCore.R_add s true (3 * (s.loomBudget + (3 *
        (s.loomBudget + (s.loomBudget + s.mesoBudget + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1)) + 5))) 5
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 114) 114 1 (@BoundCore.R_mul s true 3 (s.loomBudget + (3 * (s.loomBudget +
        (s.loomBudget + s.mesoBudget + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1)) + 5))
        (@BoundCore.G.mk 0 0 0 3) (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 38) (@BoundCore.R_of_eq true 3 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v_lit s 3)) (@BoundCore.R_add s true s.loomBudget (3 * (s.loomBudget +
        (s.loomBudget + s.mesoBudget + 1 + 3 + 1 + (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1)) + 5)
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1) 1 37 (@BoundCore.R_trans true s.loomBudget (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1))
        (@BoundCore.R_of_eq true (s.B (10 ^ 20)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1))
        (@BoundCore.v_B s gradeIndexPhaseASpeed0)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.lt_of_dom s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1) rfl)))
        (@BoundCore.R_add s true (3 * (s.loomBudget + (s.loomBudget + s.mesoBudget + 1 + 3 + 1 +
        (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1))) 5 (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 36) 36 1
        (@BoundCore.R_mul s true 3 (s.loomBudget + (s.loomBudget + s.mesoBudget + 1 + 3 + 1 +
        (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1)) (@BoundCore.G.mk 0 0 0 3) (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 12)
        (@BoundCore.R_of_eq true 3 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v_lit s 3))
        (@BoundCore.R_add s true s.loomBudget (s.loomBudget + s.mesoBudget + 1 + 3 + 1 +
        (s.loomBudget + s.mesoBudget + 1 + 3 + 1) + 1) (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1) 1 11
        (@BoundCore.R_trans true s.loomBudget (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.R_of_eq true (s.B (10 ^ 20)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) (@BoundCore.v_B s gradeIndexPhaseASpeed0)) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1) rfl))) (@BoundCore.R_add s true (s.loomBudget + s.mesoBudget + 1 + 3 + 1 +
        (s.loomBudget + s.mesoBudget + 1 + 3 + 1)) 1 (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 10) 10 1
        (@BoundCore.R_add s true (s.loomBudget + s.mesoBudget + 1 + 3 + 1) (s.loomBudget + s.mesoBudget + 1 + 3 + 1)
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 5) 5 5 (@BoundCore.R_add s true (s.loomBudget + s.mesoBudget + 1 + 3) 1
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 4) 4 1 (@BoundCore.R_add s true (s.loomBudget + s.mesoBudget + 1) 3
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 3) 3 1 (@BoundCore.R_add s true (s.loomBudget + s.mesoBudget) 1
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 2) 2 1 (@BoundCore.R_add s true s.loomBudget s.mesoBudget
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1) 1 1 (@BoundCore.R_trans true s.loomBudget (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1))
        (@BoundCore.R_of_eq true (s.B (10 ^ 20)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1))
        (@BoundCore.v_B s gradeIndexPhaseASpeed0)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.lt_of_dom s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1) rfl)))
        (@BoundCore.R_of_eq true (s.B (10 ^ 100)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1))
        (@BoundCore.v_B s gradeIndexPhaseASpeed1))) (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1) rfl)))) (@BoundCore.R_trans true 3 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.R_of_eq true 3
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v_lit s 3)) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.lt_of_dom s
        (@BoundCore.G.mk 0 0 0 3) (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1) rfl)))) (@BoundCore.R_trans true 1
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1))
        (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1) rfl))))
        (@BoundCore.R_add s true (s.loomBudget + s.mesoBudget + 1 + 3) 1 (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 4) 4 1
        (@BoundCore.R_add s true (s.loomBudget + s.mesoBudget + 1) 3 (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 3) 3 1
        (@BoundCore.R_add s true (s.loomBudget + s.mesoBudget) 1 (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 2) 2 1
        (@BoundCore.R_add s true s.loomBudget s.mesoBudget (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1) 1 1
        (@BoundCore.R_trans true s.loomBudget (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.R_of_eq true (s.B (10 ^ 20)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) (@BoundCore.v_B s gradeIndexPhaseASpeed0)) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1) rfl))) (@BoundCore.R_of_eq true (s.B (10 ^ 100)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.v_B s gradeIndexPhaseASpeed1))) (@BoundCore.R_trans true 1
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1))
        (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1) rfl))))
        (@BoundCore.R_trans true 3 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.R_of_eq true 3 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3))
        (@BoundCore.v_lit s 3)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 3)
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1) rfl)))) (@BoundCore.R_trans true 1 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.R_of_eq true 1
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.lt_of_dom s
        (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1) rfl))))) (@BoundCore.R_trans true 1
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1))
        (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1) rfl))))))
        (@BoundCore.R_trans true 5 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 5)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.R_of_eq true 5 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 5))
        (@BoundCore.v_lit s 5)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 5)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 5)
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1) rfl)))))) (@BoundCore.R_trans true 5 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 5)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.R_of_eq true 5
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 5)) (@BoundCore.v_lit s 5)) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 5)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1)) (@BoundCore.lt_of_dom s
        (@BoundCore.G.mk 0 0 0 5) (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 1) rfl)))) (@Nat.le_trans (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 115)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed2 0 1)) (s.B
        (10 ^ 200)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 115)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed2 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed1 0 115)
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed2 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 200)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed2 0 1)) (@BoundCore.v_B s gradeIndexPhaseASpeed2)))))
  · let := Fintype.ofFinite L.D
    have m := ticket_easy ((h.mark.comp base).mono rk) ((h.label.comp base).mono rk)
      (fun b => if b then 1 else 0) (by decide)
    have c : (tiny L.D).Emits (s.mesoWidth) rowC.src (s.loomBudget) (fun r => L.charge (P.base r)) :=
      Emits.dense (fun d => ((h.charge d).comp base).mono rk)
        (fun r d => h.charge_small _ _) (by rw [← Nat.card_eq_fintype_card]; exact (@Nat.le_trans (Nat.card L.D) (@BoundCore.v s
            (@BoundCore.G.mk 0 1 0 1)) s.loomBudget (@BoundCore.R_trans true (Nat.card L.D) (s.B 1) (@BoundCore.v s
            (@BoundCore.G.mk 0 1 0 1)) h.dim (@BoundCore.R_of_eq true (s.B 1) (@BoundCore.v s (@BoundCore.G.mk 0 1 0 1))
            (@BoundCore.v_B s 1))) (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 1 0 1)) (@BoundCore.v s
            (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) s.loomBudget (@Nat.le_of_lt (@BoundCore.v s
            (@BoundCore.G.mk 0 1 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) (@BoundCore.lt_of_dom s
            (@BoundCore.G.mk 0 1 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1) rfl))
            (@BoundCore.R_of_eq false (s.B (10 ^ 20)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1))
            (@BoundCore.v_B s gradeIndexPhaseASpeed0)))))
    have p (i) : (dart.prod dart).Easy (s.mesoWidth) rowC.src 1 (fun r => P.sock r i) :=
      ((self.self.prod (.const i)).prod (self.nbr i)).mono (by decide)
    exact (m.sumElim (c.sumElim (emits_socketCharge p le_rfl))).mono (by exact
        (@Nat.le_trans (s.loomBudget + 1 + (s.loomBudget + 1) + (s.loomBudget + 4 * (1 + 1))) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 6)) (s.B (10 ^ 200)) (@BoundCore.R_add s true (s.loomBudget + 1 +
        (s.loomBudget + 1)) (s.loomBudget + 4 * (1 + 1)) (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 4) 4 2
        (@BoundCore.R_add s true (s.loomBudget + 1) (s.loomBudget + 1) (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 2) 2 2
        (@BoundCore.R_add s true s.loomBudget 1 (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1) 1 1
        (@BoundCore.R_of_eq true (s.B (10 ^ 20)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1))
        (@BoundCore.v_B s gradeIndexPhaseASpeed0)) (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1) rfl)))) (@BoundCore.R_add s true s.loomBudget 1
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1) 1 1 (@BoundCore.R_of_eq true (s.B (10 ^ 20)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) (@BoundCore.v_B s gradeIndexPhaseASpeed0)) (@BoundCore.R_trans true 1
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1))
        (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1) rfl)))))
        (@BoundCore.R_add s true s.loomBudget (4 * (1 + 1)) (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1) 1 1
        (@BoundCore.R_of_eq true (s.B (10 ^ 20)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1))
        (@BoundCore.v_B s gradeIndexPhaseASpeed0)) (@BoundCore.R_trans true (4 * (1 + 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 8)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1))
        (@BoundCore.R_mul s true 4 (1 + 1) (@BoundCore.G.mk 0 0 0 4) (@BoundCore.G.mk 0 0 0 2) (@BoundCore.R_of_eq true 4
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 4)) (@BoundCore.v_lit s 4)) (@BoundCore.R_add s true 1 1
        (@BoundCore.G.mk 0 0 0 1) 1 1 (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v_lit s 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1))))
        (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 8)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 8) (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1) rfl))))) (@Nat.le_trans
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 6)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed2 0 1)) (s.B (10 ^ 200)) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 6)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed2 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 6)
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed2 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 200)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseASpeed2 0 1)) (@BoundCore.v_B s gradeIndexPhaseASpeed2)))))
  · exact ((ticket_easy (.const true) (.id _) (fun _ => -1) (by decide)).inl _).mono
      (by exact (@Nat.le_trans (s.loomBudget + 1 + (s.loomBudget + 1)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 4)) (s.B (10 ^ 200)) (@BoundCore.R_add s true (s.loomBudget + 1)
          (s.loomBudget + 1) (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 2) 2 2 (@BoundCore.R_add s true s.loomBudget 1
          (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1) 1 1 (@BoundCore.R_of_eq true (s.B (10 ^ 20)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) (@BoundCore.v_B s gradeIndexPhaseASpeed0)) (@BoundCore.R_trans true 1
          (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1))
          (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
          (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1))
          (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1) rfl))))
          (@BoundCore.R_add s true s.loomBudget 1 (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1) 1 1
          (@BoundCore.R_of_eq true (s.B (10 ^ 20)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1))
          (@BoundCore.v_B s gradeIndexPhaseASpeed0)) (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
          (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s
          (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
          (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
          (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 1) rfl))))) (@Nat.le_trans (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 4)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed2 0 1)) (s.B
          (10 ^ 200)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 4)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexPhaseASpeed2 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexPhaseASpeed0 0 4)
          (@BoundCore.G.mk 0 gradeIndexPhaseASpeed2 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 200)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexPhaseASpeed2 0 1)) (@BoundCore.v_B s gradeIndexPhaseASpeed2)))))

theorem exists_soup [HasMeso] (h : L.Fast row) (hr : L.Regular) :
    ∃ A : Soup s, A.SmallA ∧ A.FastA ∧ ∀ x, A.val x = L.val x := by
  have hm : 2^row.len ≤ s.mesoNames :=
    Nat.pow_le_pow_right (by decide) h.row_fast.len_le
  obtain ⟨sep⟩ := HasMeso.scheme s
  let P : L.CutParams := ⟨sep, row.embedFin hm⟩
  exact ⟨P.soup, P.smallA hr h.dim, fastA h P ((easy_embedFin_iff hm).mpr), P.soup_val hr⟩

end Loom

end OAI.NumberTheory.Transcendence.Tensor.Diagonal

end
end

end
