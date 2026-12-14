import Conjectures.Erdos.P943.Part032

-- Arithmetic work from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Adapted to 4.36.0, using parts of the port at goldbach-proofs 4c30c74f242f249bc362662202547678ec81e5d3.
-- Short intervals application by Peilin Liu with OpenAI Codex.
-- Apache License, Version 2.0. Full sources and credits appear in P943.

-- From the 4.36.0 mathematical port, Part103HostSimulateBase1.
section
/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
Diagonal bounds are expanded into arithmetic certificates.
-/

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostPacket
section

/-!
# Packets and plans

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
  To incorporate requests, use additive scores on input bits.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

open Codec

variable (s : Scale)

/-  Weight in -1, 0, 1. -/
abbrev Weight := Signed 0

theorem wt_abs (u : Weight) : |u.val| ≤ 1 := by
  have := u.property
  rw [abs_le]; omega

/-  Fixed arity of charge contributions per packet. -/
abbrev arity := s.B (((10^200)^3))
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

/-  Data to be tested by permissions. -/
abbrev Data := Option s.Header × Payload s

abbrev dataCodec : Codec (Data s) :=
  s.headerCodec.option.prod (payloadCodec s)

/-  Test cost (also length of script). -/
abbrev testBudget := s.B (((10^200)^3*10^100))

/-  Width for the permission test. -/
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

theorem fast_payload (w : ℕ) : (payloadCodec s).Fast w (s.B (((10^200)^3*10^15))) :=
  let hn := fast_pi_fin (arity s) ((fast_box s w).prod (fast_amt s w))
  let hh := (fast_label s w).prod ((fast_signed 0).prod ((fast_pi_fin 3 (fast_amt s w)).prod hn))
  (hh.equiv (payloadEquiv s)).mono (by exact (Nat.le_trans (BoundCore.R_add s true (span s + (7 * 0 + 37 + (3 * (s.B (((10^200)^3*10^12)) + 1)
      + arity s * (s.B (((10^200)^3*10^11)) + s.B (((10^200)^3*10^12)) + 1 + 1) + 1) + 1)) 1 ⟨0,(((10^200)^3*10^12)
      + ((10^200)^3)),0,9⟩ 9 1 (BoundCore.R_add s true (span s) (7 * 0 + 37 + (3 * (s.B (((10^200)^3*10^12))
      + 1) + arity s * (s.B (((10^200)^3*10^11)) + s.B (((10^200)^3*10^12)) + 1 + 1) + 1) + 1) ⟨0,(((10^200)^3*10^12)
      + ((10^200)^3)),0,1⟩ 1 8 (BoundCore.R_trans true (span s) (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩)
      (BoundCore.v s ⟨0,(((10^200)^3*10^12) + ((10^200)^3)),0,1⟩) (BoundCore.R_of_eq true (s.B (((10^200)^3*10^10)))
      (BoundCore.v s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^10)))) (Nat.le_of_lt
      (BoundCore.lt_of_dom s ⟨0,(((10^200)^3*10^10)),0,1⟩ ⟨0,(((10^200)^3*10^12) + ((10^200)^3)),0,1⟩
      (by decide +kernel)))) (BoundCore.R_add s true (7 * 0 + 37 + (3 * (s.B (((10^200)^3*10^12)) + 1)
      + arity s * (s.B (((10^200)^3*10^11)) + s.B (((10^200)^3*10^12)) + 1 + 1) + 1)) 1 ⟨0,(((10^200)^3*10^12)
      + ((10^200)^3)),0,7⟩ 7 1 (BoundCore.R_add s true (7 * 0 + 37) (3 * (s.B (((10^200)^3*10^12)) + 1)
      + arity s * (s.B (((10^200)^3*10^11)) + s.B (((10^200)^3*10^12)) + 1 + 1) + 1) ⟨0,(((10^200)^3*10^12)
      + ((10^200)^3)),0,1⟩ 1 6 (BoundCore.R_trans true (7 * 0 + 37) (BoundCore.v s ⟨0,0,0,37⟩) (BoundCore.v
      s ⟨0,(((10^200)^3*10^12) + ((10^200)^3)),0,1⟩) (BoundCore.R_add s true (7 * 0) 37 ⟨0,0,0,0⟩ 0 37
      (by
        exact BoundCore.R_mul s true 7 0 ⟨0,0,0,7⟩ ⟨0,0,0,0⟩ (BoundCore.R_of_eq true 7 (BoundCore.v s
          ⟨0,0,0,7⟩) (BoundCore.v_lit s 7)) (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit
          s 0))) (BoundCore.R_of_eq true 37 (BoundCore.v s ⟨0,0,0,37⟩) (BoundCore.v_lit s 37))) (Nat.le_of_lt
      (BoundCore.lt_of_dom s ⟨0,0,0,37⟩ ⟨0,(((10^200)^3*10^12) + ((10^200)^3)),0,1⟩ (by decide +kernel))))
      (BoundCore.R_add s true (3 * (s.B (((10^200)^3*10^12)) + 1) + arity s * (s.B (((10^200)^3*10^11))
      + s.B (((10^200)^3*10^12)) + 1 + 1)) 1 ⟨0,(((10^200)^3*10^12) + ((10^200)^3)),0,5⟩ 5 1 (BoundCore.R_add
      s true (3 * (s.B (((10^200)^3*10^12)) + 1)) (arity s * (s.B (((10^200)^3*10^11)) + s.B (((10^200)^3*10^12))
      + 1 + 1)) ⟨0,(((10^200)^3*10^12) + ((10^200)^3)),0,1⟩ 1 4 (BoundCore.R_trans true (3 * (s.B (((10^200)^3*10^12))
      + 1)) (BoundCore.v s ⟨0,(((10^200)^3*10^12)),0,6⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^12) + ((10^200)^3)),0,1⟩)
      (by
        exact BoundCore.R_mul s true 3 (s.B (((10^200)^3*10^12)) + 1) ⟨0,0,0,3⟩ ⟨0,(((10^200)^3*10^12)),0,2⟩
          (BoundCore.R_of_eq true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (BoundCore.R_add
          s true (s.B (((10^200)^3*10^12))) 1 ⟨0,(((10^200)^3*10^12)),0,1⟩ 1 1 (BoundCore.R_of_eq true
          (s.B (((10^200)^3*10^12))) (BoundCore.v s ⟨0,(((10^200)^3*10^12)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^12))))
          (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^12)),0,1⟩)
          (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
          s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^12)),0,1⟩ (by decide +kernel)))))) (Nat.le_of_lt (BoundCore.lt_of_dom
      s ⟨0,(((10^200)^3*10^12)),0,6⟩ ⟨0,(((10^200)^3*10^12) + ((10^200)^3)),0,1⟩ (by decide +kernel))))
      (by
        exact BoundCore.R_mul s true (arity s) (s.B (((10^200)^3*10^11)) + s.B (((10^200)^3*10^12)) +
          1 + 1) ⟨0,(((10^200)^3)),0,1⟩ ⟨0,(((10^200)^3*10^12)),0,4⟩ (BoundCore.R_of_eq true (s.B (((10^200)^3)))
          (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩) (BoundCore.v_B s (((10^200)^3)))) (BoundCore.R_add s
          true (s.B (((10^200)^3*10^11)) + s.B (((10^200)^3*10^12)) + 1) 1 ⟨0,(((10^200)^3*10^12)),0,3⟩
          3 1 (BoundCore.R_add s true (s.B (((10^200)^3*10^11)) + s.B (((10^200)^3*10^12))) 1 ⟨0,(((10^200)^3*10^12)),0,2⟩
          2 1 (BoundCore.R_add s true (s.B (((10^200)^3*10^11))) (s.B (((10^200)^3*10^12))) ⟨0,(((10^200)^3*10^12)),0,1⟩
          1 1 (BoundCore.R_trans true (s.B (((10^200)^3*10^11))) (BoundCore.v s ⟨0,(((10^200)^3*10^11)),0,1⟩)
          (BoundCore.v s ⟨0,(((10^200)^3*10^12)),0,1⟩) (BoundCore.R_of_eq true (s.B (((10^200)^3*10^11)))
          (BoundCore.v s ⟨0,(((10^200)^3*10^11)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^11)))) (Nat.le_of_lt
          (BoundCore.lt_of_dom s ⟨0,(((10^200)^3*10^11)),0,1⟩ ⟨0,(((10^200)^3*10^12)),0,1⟩ (by decide +kernel))))
          (BoundCore.R_of_eq true (s.B (((10^200)^3*10^12))) (BoundCore.v s ⟨0,(((10^200)^3*10^12)),0,1⟩)
          (BoundCore.v_B s (((10^200)^3*10^12))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
          (BoundCore.v s ⟨0,(((10^200)^3*10^12)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩)
          (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^12)),0,1⟩
          (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^12)),0,1⟩)
          (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
          s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^12)),0,1⟩ (by decide +kernel))))))) (BoundCore.R_trans true 1
      (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^12) + ((10^200)^3)),0,1⟩) (BoundCore.R_of_eq
      true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩
      ⟨0,(((10^200)^3*10^12) + ((10^200)^3)),0,1⟩ (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v
      s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^12) + ((10^200)^3)),0,1⟩) (BoundCore.R_of_eq true
      1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩
      ⟨0,(((10^200)^3*10^12) + ((10^200)^3)),0,1⟩ (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v
      s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^12) + ((10^200)^3)),0,1⟩) (BoundCore.R_of_eq true
      1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩
      ⟨0,(((10^200)^3*10^12) + ((10^200)^3)),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt
      (BoundCore.lt_of_dom s ⟨0,(((10^200)^3*10^12) + ((10^200)^3)),0,10⟩ ⟨0,(((10^200)^3*10^15)),0,1⟩
      (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^15))) (BoundCore.v s ⟨0,(((10^200)^3*10^15)),0,1⟩)
      (BoundCore.v_B s (((10^200)^3*10^15)))))))

theorem fast_packet (w : ℕ) : (packetCodec s).Fast w (s.B (((10^200)^3*10^110))) :=
  let hs := fast_pi_fin (testBudget s) (fast_word_fin w (arityGate s))
  (((fast_payload s w).prod hs).equiv (packetEquiv s)).mono (by exact (Nat.le_trans (BoundCore.R_add s true (s.B (((10^200)^3*10^15)) + testBudget s * (arityGate s +
      1)) 1 ⟨0,(((10^200)^3*10^100) + 30000),0,3⟩ 3 1 (BoundCore.R_add s true (s.B (((10^200)^3*10^15)))
      (testBudget s * (arityGate s + 1)) ⟨0,(((10^200)^3*10^100) + 30000),0,1⟩ 1 2 (BoundCore.R_trans
      true (s.B (((10^200)^3*10^15))) (BoundCore.v s ⟨0,(((10^200)^3*10^15)),0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^100)
      + 30000),0,1⟩) (BoundCore.R_of_eq true (s.B (((10^200)^3*10^15))) (BoundCore.v s ⟨0,(((10^200)^3*10^15)),0,1⟩)
      (BoundCore.v_B s (((10^200)^3*10^15)))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3*10^15)),0,1⟩
      ⟨0,(((10^200)^3*10^100) + 30000),0,1⟩ (by decide +kernel)))) (by
        exact BoundCore.R_mul s true (testBudget s) (arityGate s + 1) ⟨0,(((10^200)^3*10^100)),0,1⟩ ⟨0,30000,0,2⟩
          (BoundCore.R_of_eq true (s.B (((10^200)^3*10^100))) (BoundCore.v s ⟨0,(((10^200)^3*10^100)),0,1⟩)
          (BoundCore.v_B s (((10^200)^3*10^100)))) (BoundCore.R_add s true (arityGate s) 1 ⟨0,30000,0,1⟩
          1 1 (BoundCore.R_of_eq true (s.B 30000) (BoundCore.v s ⟨0,30000,0,1⟩) (BoundCore.v_B s 30000))
          (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,30000,0,1⟩) (BoundCore.R_of_eq
          true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s
          ⟨0,0,0,1⟩ ⟨0,30000,0,1⟩ (by decide +kernel))))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
      (BoundCore.v s ⟨0,(((10^200)^3*10^100) + 30000),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩)
      (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^100) +
      30000),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3*10^100)
      + 30000),0,4⟩ ⟨0,(((10^200)^3*10^110)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B
      (((10^200)^3*10^110))) (BoundCore.v s ⟨0,(((10^200)^3*10^110)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^110)))))))

theorem fast_data (w : ℕ) : (dataCodec s).Fast w (s.B (((10^200)^3*10^20))) :=
  (s.fast_headerCodec.option.prod (fast_payload s w)).mono (by exact (Nat.le_trans (BoundCore.R_add s true (3 * s.B (10 ^ 9) + 1 + s.B (((10^200)^3*10^15))) 1 ⟨0,(((10^200)^3*10^15)),0,2⟩
      2 1 (BoundCore.R_add s true (3 * s.B (10 ^ 9) + 1) (s.B (((10^200)^3*10^15))) ⟨0,(((10^200)^3*10^15)),0,1⟩
      1 1 (BoundCore.R_trans true (3 * s.B (10 ^ 9) + 1) (BoundCore.v s ⟨0,(10^9),0,4⟩) (BoundCore.v s
      ⟨0,(((10^200)^3*10^15)),0,1⟩) (BoundCore.R_add s true (3 * s.B (10 ^ 9)) 1 ⟨0,(10^9),0,3⟩ 3 1 (by
        exact BoundCore.R_mul s true 3 (s.B (10 ^ 9)) ⟨0,0,0,3⟩ ⟨0,(10^9),0,1⟩ (BoundCore.R_of_eq true
          3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (BoundCore.R_of_eq true (s.B (10 ^ 9)) (BoundCore.v
          s ⟨0,(10^9),0,1⟩) (BoundCore.v_B s (10^9)))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
      (BoundCore.v s ⟨0,(10^9),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
      s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^9),0,1⟩ (by decide +kernel))))) (Nat.le_of_lt
      (BoundCore.lt_of_dom s ⟨0,(10^9),0,4⟩ ⟨0,(((10^200)^3*10^15)),0,1⟩ (by decide +kernel)))) (BoundCore.R_of_eq
      true (s.B (((10^200)^3*10^15))) (BoundCore.v s ⟨0,(((10^200)^3*10^15)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^15)))))
      (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^15)),0,1⟩)
      (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
      s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^15)),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
      s ⟨0,(((10^200)^3*10^15)),0,3⟩ ⟨0,(((10^200)^3*10^20)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq
      false (s.B (((10^200)^3*10^20))) (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^20)))))))

def requests := JointPairs.count (dataCodec s) (testBudget s)

theorem requests_le : requests s ≤ s.B (((10^200)^3*10^110)) := by
  rw [requests, JointPairs.count_eq]
  exact (Nat.le_trans (by
        exact BoundCore.R_pow s true ((dataCodec s).len + testBudget s) 2 ⟨0,(((10^200)^3*10^100)),0,2⟩
          (BoundCore.R_add s true (dataCodec s).len (testBudget s) ⟨0,(((10^200)^3*10^100)),0,1⟩ 1 1 (BoundCore.R_trans
          true (dataCodec s).len (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^100)),0,1⟩)
          (BoundCore.R_trans true (dataCodec s).len (s.B (((10^200)^3*10^20))) (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩)
          (fast_data s 0).len_le (BoundCore.R_of_eq true (s.B (((10^200)^3*10^20))) (BoundCore.v s ⟨0,(((10^200)^3*10^20)),0,1⟩)
          (BoundCore.v_B s (((10^200)^3*10^20))))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3*10^20)),0,1⟩
          ⟨0,(((10^200)^3*10^100)),0,1⟩ (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (((10^200)^3*10^100)))
          (BoundCore.v s ⟨0,(((10^200)^3*10^100)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^100)))))) (Nat.le_trans
      (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(2*((10^200)^3*10^100)),0,4⟩ ⟨0,(((10^200)^3*10^110)),0,1⟩
      (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^110))) (BoundCore.v s ⟨0,(((10^200)^3*10^110)),0,1⟩)
      (BoundCore.v_B s (((10^200)^3*10^110))))))

theorem width_le : JointPairs.width (dataCodec s) (testBudget s) (arityGate s) ≤ s.L := by
  change Nat.clog 2 (requests s) + _ ≤ _
  have h : Nat.clog 2 (requests s) ≤ s.B 1 := by
    rw [Nat.clog_le_iff_le_pow (by decide)]
    exact (Nat.le_trans (BoundCore.R_trans true (requests s) (s.B (((10^200)^3*10^110))) (Nat.pow 2 (BoundCore.v
        s ⟨0,0,1,(((10^200)^3*10^110))⟩)) (requests_le s) (BoundCore.R_of_eq true (s.B (((10^200)^3*10^110)))
        (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(((10^200)^3*10^110))⟩)) (BoundCore.L_B s (((10^200)^3*10^110)))))
        (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,0,1,(((10^200)^3*10^110))⟩
        ⟨0,1,0,1⟩ (by decide +kernel)))) (by
          exact BoundCore.L_pow s false 2 (s.B 1) ⟨0,0,0,1⟩ ⟨0,1,0,1⟩ (BoundCore.L_lit_lo s 2 1 (by decide +kernel))
            (BoundCore.R_of_eq false (s.B 1) (BoundCore.v s ⟨0,1,0,1⟩) (BoundCore.v_B s 1)))))
  exact (Nat.le_trans (BoundCore.R_add s true (Nat.clog 2 (requests s)) (arityGate s + arityGate s) ⟨0,30000,0,1⟩
      1 2 (BoundCore.R_trans true (Nat.clog 2 (requests s)) (BoundCore.v s ⟨0,1,0,1⟩) (BoundCore.v s ⟨0,30000,0,1⟩)
      (BoundCore.R_trans true (Nat.clog 2 (requests s)) (s.B 1) (BoundCore.v s ⟨0,1,0,1⟩) h (BoundCore.R_of_eq
      true (s.B 1) (BoundCore.v s ⟨0,1,0,1⟩) (BoundCore.v_B s 1))) (Nat.le_of_lt (BoundCore.lt_of_dom
      s ⟨0,1,0,1⟩ ⟨0,30000,0,1⟩ (by decide +kernel)))) (BoundCore.R_add s true (arityGate s) (arityGate
      s) ⟨0,30000,0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B 30000) (BoundCore.v s ⟨0,30000,0,1⟩) (BoundCore.v_B
      s 30000)) (BoundCore.R_of_eq true (s.B 30000) (BoundCore.v s ⟨0,30000,0,1⟩) (BoundCore.v_B s 30000))))
      (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,30000,0,3⟩ ⟨0,1000000,0,1⟩ (by decide +kernel)))
      (BoundCore.R_of_eq false (s.B 1000000) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.v_B s 1000000))))

/-  Log ordinary packets per site. -/
def qh := (peak-gap/10) * s.T

theorem pow_qh : 2 ^ qh s = s.B (peak-gap/10) := (s.B_eq _).symm

/-  One exterior (+ many ordinary) slots per site. -/
abbrev Seat := Option (Pos (qh s))

theorem seat_card : Fintype.card (Seat s) = s.B (peak-gap/10) + 1 := by
  simp [Seat, Pos, pow_qh]

abbrev Plan := Seat s → Packet s

abbrev Plans := s.pid → Plan s

abbrev planCodec : Codec (Plan s) :=
  pi fun _ => packetCodec s

theorem fast_plan (w : ℕ) : (planCodec s).Fast w (s.B (peak-gap/15)) :=
  (Fast.pi fun _ => fast_packet s w).mono (by
    rw [Nat.card_eq_fintype_card, seat_card]
    exact (Nat.le_trans (by
          exact BoundCore.R_mul s true (s.B (peak - gap / 10) + 1) (s.B (((10^200)^3*10^110)) + 1) ⟨0,((10^101
            - 1)*((10^200)^4*10^99)),0,2⟩ ⟨0,(((10^200)^3*10^110)),0,2⟩ (BoundCore.R_add s true (s.B (peak
            - gap / 10)) 1 ⟨0,((10^101 - 1)*((10^200)^4*10^99)),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B
            (peak - gap / 10)) (BoundCore.v s ⟨0,((10^101 - 1)*((10^200)^4*10^99)),0,1⟩) (BoundCore.v_B
            s ((10^101 - 1)*((10^200)^4*10^99)))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
            (BoundCore.v s ⟨0,((10^101 - 1)*((10^200)^4*10^99)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
            s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,((10^101
            - 1)*((10^200)^4*10^99)),0,1⟩ (by decide +kernel))))) (BoundCore.R_add s true (s.B (((10^200)^3*10^110)))
            1 ⟨0,(((10^200)^3*10^110)),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B (((10^200)^3*10^110))) (BoundCore.v
            s ⟨0,(((10^200)^3*10^110)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^110)))) (BoundCore.R_trans
            true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^110)),0,1⟩) (BoundCore.R_of_eq
            true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
            s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^110)),0,1⟩ (by decide +kernel)))))) (Nat.le_trans (Nat.le_of_lt
        (BoundCore.lt_of_dom s ⟨0,((10^101 - 1)*((10^200)^4*10^99) + ((10^200)^3*10^110)),0,4⟩ ⟨0,9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334,0,1⟩
        (by decide +kernel))) (BoundCore.R_of_eq false (s.B (peak - gap / 15)) (BoundCore.v s ⟨0,9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334,0,1⟩)
        (BoundCore.v_B s 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334)))))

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

/-  The ordinary packets. -/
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

/-  Our universal signed count. -/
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

/-! ## Casting admissibility (except sorting) as cargo -/

def zeroAmt : Amt s := ⟨0, Nat.zero_le _⟩
def oneAmt : Amt s := ⟨1, Nat.one_le_two_pow⟩
def credit : Amt s := ⟨-((2 ^ span s : ℕ) : ℤ), by rw [Int.natAbs_neg, Int.natAbs_natCast]⟩

abbrev Posts (s : Scale) :=
  Fin (arity s) ⊕ Fin 3 ⊕ Fin (requests s)

/-  Notes, specials, requests. -/
def post (t : Option s.Header) (u : Packet s) : Posts s → Letter s
  | .inl j => ⟨.inl (u.body.notes j).1, (u.body.notes j).2⟩
  | .inr (.inl j) => ⟨.inr (.inl j), u.body.special j⟩
  | .inr (.inr j) => ⟨.inr (.inr (request t u j)), oneAmt⟩

/-  If our input bit is true, credit it enough to pay for any requests. -/
def give (h : s.Header) : Letter s :=
  ⟨.inr (.inr h.1), if h.2.1 then credit else zeroAmt⟩

abbrev AllPosts (s : Scale) := Option (Seat s × Posts s)

def raw (h : s.Header) (u : Plan s) : AllPosts s → Letter s
  | none => give h
  | some (a, j) => post (tag h a) (u a) j

def allot (s : Scale) : AllPosts s ↪ Pos (ch s) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_option, Fintype.card_prod, seat_card,
      Fintype.card_sum, Fintype.card_sum]
    simp only [Pos, Fintype.card_fin, pow_ch]
    exact (Nat.le_trans (BoundCore.R_add s true ((s.B (peak - gap / 10) + 1) * (arity s + (3 + requests s)))
        1 ⟨0,((10^101 - 1)*((10^200)^4*10^99) + ((10^200)^3*10^110)),0,6⟩ 6 1 (by
          exact BoundCore.R_mul s true (s.B (peak - gap / 10) + 1) (arity s + (3 + requests s)) ⟨0,((10^101
            - 1)*((10^200)^4*10^99)),0,2⟩ ⟨0,(((10^200)^3*10^110)),0,3⟩ (BoundCore.R_add s true (s.B (peak
            - gap / 10)) 1 ⟨0,((10^101 - 1)*((10^200)^4*10^99)),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B
            (peak - gap / 10)) (BoundCore.v s ⟨0,((10^101 - 1)*((10^200)^4*10^99)),0,1⟩) (BoundCore.v_B
            s ((10^101 - 1)*((10^200)^4*10^99)))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
            (BoundCore.v s ⟨0,((10^101 - 1)*((10^200)^4*10^99)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
            s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,((10^101
            - 1)*((10^200)^4*10^99)),0,1⟩ (by decide +kernel))))) (BoundCore.R_add s true (arity s) (3
            + requests s) ⟨0,(((10^200)^3*10^110)),0,1⟩ 1 2 (BoundCore.R_trans true (arity s) (BoundCore.v
            s ⟨0,(((10^200)^3)),0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^110)),0,1⟩) (BoundCore.R_of_eq
            true (s.B (((10^200)^3))) (BoundCore.v s ⟨0,(((10^200)^3)),0,1⟩) (BoundCore.v_B s (((10^200)^3))))
            (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^3)),0,1⟩ ⟨0,(((10^200)^3*10^110)),0,1⟩
            (by decide +kernel)))) (BoundCore.R_add s true 3 (requests s) ⟨0,(((10^200)^3*10^110)),0,1⟩
            1 1 (BoundCore.R_trans true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^110)),0,1⟩)
            (BoundCore.R_of_eq true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom
            s ⟨0,0,0,3⟩ ⟨0,(((10^200)^3*10^110)),0,1⟩ (by decide +kernel)))) (BoundCore.R_trans true (requests
            s) (s.B (((10^200)^3*10^110))) (BoundCore.v s ⟨0,(((10^200)^3*10^110)),0,1⟩) (requests_le
            s) (BoundCore.R_of_eq true (s.B (((10^200)^3*10^110))) (BoundCore.v s ⟨0,(((10^200)^3*10^110)),0,1⟩)
            (BoundCore.v_B s (((10^200)^3*10^110)))))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
        (BoundCore.v s ⟨0,((10^101 - 1)*((10^200)^4*10^99) + ((10^200)^3*10^110)),0,1⟩) (BoundCore.R_of_eq
        true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩
        ⟨0,((10^101 - 1)*((10^200)^4*10^99) + ((10^200)^3*10^110)),0,1⟩ (by decide +kernel))))) (Nat.le_trans
        (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,((10^101 - 1)*((10^200)^4*10^99) + ((10^200)^3*10^110)),0,7⟩
        ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)),0,1⟩
        (by decide +kernel))) (BoundCore.R_of_eq false (s.B (peak - gap / 20)) (BoundCore.v s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98)),0,1⟩)
        (BoundCore.v_B s (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^98))))))))

/-  The letters at one site. -/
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

set_option maxRecDepth 5000 in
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
    simp only [Fintype.sum_prod_type, post, charge, postAt_apply, oneAmt, req]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    simp; exact (Finset.sum_boole _ _).symm



theorem reqs_card_le (s : Scale) : Fintype.card (Reqs s) ≤ 2 ^ span s := by
  have hp : Fintype.card s.pid = s.N := by simp [Scale.pid, Scale.N]
  rw [Fintype.card_prod, Fintype.card_prod, hp, seat_card, Fintype.card_fin]
  exact (Nat.le_trans (by
        exact BoundCore.L_mul s true s.N ((s.B (peak - gap / 10) + 1) * requests s) ⟨0,1000000,0,1⟩ 1
          1 (BoundCore.R_of_eq true s.N (Nat.pow 2 (BoundCore.v s ⟨0,1000000,0,1⟩)) (BoundCore.L_N s))
          (BoundCore.R_trans true ((s.B (peak - gap / 10) + 1) * requests s) (Nat.pow 2 (BoundCore.v s
          ⟨0,0,1,((10^101 - 1)*((10^200)^4*10^99) + ((10^200)^3*10^110) + 1)⟩)) (Nat.pow 2 (BoundCore.v
          s ⟨0,1000000,0,1⟩)) (by
            exact BoundCore.L_mul s true (s.B (peak - gap / 10) + 1) (requests s) ⟨0,0,1,((10^101 - 1)*((10^200)^4*10^99)
              + 1)⟩ ((10^101 - 1)*((10^200)^4*10^99) + 1) (((10^200)^3*10^110)) (BoundCore.R_trans true
              (s.B (peak - gap / 10) + 1) (Nat.pow 2 ((BoundCore.v s ⟨0,0,1,((10^101 - 1)*((10^200)^4*10^99))⟩).add
              1)) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,((10^101 - 1)*((10^200)^4*10^99) + 1)⟩)) (BoundCore.L_add
              (s.B (peak - gap / 10)) 1 (BoundCore.v s ⟨0,0,1,((10^101 - 1)*((10^200)^4*10^99))⟩) (BoundCore.R_of_eq
              true (s.B (peak - gap / 10)) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,((10^101 - 1)*((10^200)^4*10^99))⟩))
              (BoundCore.L_B s ((10^101 - 1)*((10^200)^4*10^99)))) (BoundCore.R_trans true 1 (Nat.pow
              2 (BoundCore.v s ⟨0,0,0,0⟩)) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,((10^101 - 1)*((10^200)^4*10^99))⟩))
              (BoundCore.L_lit_hi s 1 0 (by decide +kernel)) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom
              s ⟨0,0,0,0⟩ ⟨0,0,1,((10^101 - 1)*((10^200)^4*10^99))⟩ (by decide +kernel)))))) (BoundCore.R_two
              true ((BoundCore.v s ⟨0,0,1,((10^101 - 1)*((10^200)^4*10^99))⟩).add 1) (BoundCore.v s ⟨0,0,1,((10^101
              - 1)*((10^200)^4*10^99) + 1)⟩) (BoundCore.R_add s true (BoundCore.v s ⟨0,0,1,((10^101 -
              1)*((10^200)^4*10^99))⟩) 1 ⟨0,0,1,((10^101 - 1)*((10^200)^4*10^99))⟩ ((10^101 - 1)*((10^200)^4*10^99))
              1 (Nat.le_refl (BoundCore.v s ⟨0,0,1,((10^101 - 1)*((10^200)^4*10^99))⟩)) (BoundCore.R_trans
              true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,0,1,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
              s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,0,1,1⟩
              (by decide +kernel))))))) (BoundCore.R_trans true (requests s) (s.B (((10^200)^3*10^110)))
              (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(((10^200)^3*10^110))⟩)) (requests_le s) (BoundCore.R_of_eq
              true (s.B (((10^200)^3*10^110))) (Nat.pow 2 (BoundCore.v s ⟨0,0,1,(((10^200)^3*10^110))⟩))
              (BoundCore.L_B s (((10^200)^3*10^110)))))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom
          s ⟨0,0,1,((10^101 - 1)*((10^200)^4*10^99) + ((10^200)^3*10^110) + 1)⟩ ⟨0,1000000,0,1⟩ (by decide +kernel))))))
      (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,1000000,0,2⟩ ⟨0,(((10^200)^3*10^10)),0,1⟩
      (by decide +kernel)))) (by
        exact BoundCore.L_pow s false 2 (span s) ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^10)),0,1⟩ (BoundCore.L_lit_lo
          s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (((10^200)^3*10^10))) (BoundCore.v
          s ⟨0,(((10^200)^3*10^10)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^10)))))))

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

/-! ## Complexity -/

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

theorem digits_weight (hu : (planCodec s).Easy w S 0 u) :
    Digits w S (s.B (((10^200)^5*10^20))) (fun a => weight (u a)) := by
  have hw (j) := (easy_payload_iff.mp (easy_packet_iff.mp (hu.apply j)).1).2.1.signed_val
  exact (Digits.prod_sign Finset.univ (fun j _ => hw j)
    (fun j _ a => ((u a) j).body.wt.property)).mono (by
      rw [Finset.card_univ, seat_card]
      exact (Nat.le_trans (by
            exact BoundCore.R_mul s true (s.B (peak - gap / 10) + 1) (2 * (0 + 6)) ⟨0,((10^101 - 1)*((10^200)^4*10^99)),0,2⟩
              ⟨0,0,0,12⟩ (BoundCore.R_add s true (s.B (peak - gap / 10)) 1 ⟨0,((10^101 - 1)*((10^200)^4*10^99)),0,1⟩
              1 1 (BoundCore.R_of_eq true (s.B (peak - gap / 10)) (BoundCore.v s ⟨0,((10^101 - 1)*((10^200)^4*10^99)),0,1⟩)
              (BoundCore.v_B s ((10^101 - 1)*((10^200)^4*10^99)))) (BoundCore.R_trans true 1 (BoundCore.v
              s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,((10^101 - 1)*((10^200)^4*10^99)),0,1⟩) (BoundCore.R_of_eq
              true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
              s ⟨0,0,0,1⟩ ⟨0,((10^101 - 1)*((10^200)^4*10^99)),0,1⟩ (by decide +kernel))))) (by
                exact BoundCore.R_mul s true 2 (0 + 6) ⟨0,0,0,2⟩ ⟨0,0,0,6⟩ (BoundCore.R_of_eq true 2 (BoundCore.v
                  s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (BoundCore.R_add s true 0 6 ⟨0,0,0,0⟩ 0 6 (BoundCore.R_of_eq
                  true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 6 (BoundCore.v
                  s ⟨0,0,0,6⟩) (BoundCore.v_lit s 6))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
          s ⟨0,((10^101 - 1)*((10^200)^4*10^99)),0,24⟩ ⟨0,(((10^200)^5*10^20)),0,1⟩ (by decide +kernel)))
          (BoundCore.R_of_eq false (s.B (((10^200)^5*10^20))) (BoundCore.v s ⟨0,(((10^200)^5*10^20)),0,1⟩)
          (BoundCore.v_B s (((10^200)^5*10^20)))))))

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

end
end
end
end

-- From the 4.36.0 mathematical port, Part103HostSimulateBase2.
section
/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
Diagonal bounds are expanded into arithmetic certificates.
-/

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.HostVerify
section

/-!
# A host for the score

We give one simple Host whose counts are the universal score (plus an
indicator). Certificate state at each site together with the neighboring
states can be packed onto cables. Thus our distributed local checks give
a local tensor; net signs of global states (sum of products of tensor outputs)
compute the score because of the uniqueness of trace certificates.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

open Codec

variable (s : Scale)

/-! ## Computing the score by a local check with state -/

abbrev queueNet := sorter (s.L + qh s) (Packet s)

abbrev State := Plan s × (queueNet s).Trace × Cargo.Cert s
abbrev stateCodec : Codec (State s) :=
  (planCodec s).prod (((queueNet s).traceCodec (packetCodec s)).prod (Cargo.certCodec s))

abbrev Star := Dir s → State s

abbrev Site := s.Header × Star s
abbrev siteCodec : Codec (Site s) :=
  s.headerCodec.prod (pi fun _ => stateCodec s)

variable {s}

/-  Site compatibility. -/
def Check (h : s.Header) (z : Star s) : Prop :=
  CheckSorted h.1 (ordinary (z none).1) (fun d => (z d).2.1) ∧
  Cargo.Check h.1 (letters h (z none).1) (fun d => (z d).2.2)

open Classical in
def sign (a : Site s) : ℤ :=
  if Check a.1 a.2 then weight (a.2 none).1 else 0

theorem sign_abs (a : Site s) : |sign a| ≤ 1 := by
  unfold sign
  split
  · exact weight_abs _
  · decide

abbrev States (s : Scale) := s.pid → State s

section
variable (x : s.Input) (i : s.Pin)

def stateTerm (z : States s) : ℤ :=
  ∏ p, sign (header x i p, star z p)

def Passed (z : States s) : Prop :=
  ∀ p, Check (header x i p) (star z p)

def certify (v : Plans s) : States s :=
  fun p => (v p, (queueNet s).trace (ordinary ∘ v) p, Cargo.cert (cargo x i v) p)

theorem passed_iff (z : States s) :
    Passed x i z ↔ Admissible x i (Prod.fst ∘ z) ∧ z = certify x i (Prod.fst ∘ z) := by
  let v := Prod.fst ∘ z
  rw [admissible_iff, Passed]
  simp only [Check, forall_and]
  change (∀ p, CheckSorted p ((ordinary ∘ v) p) (star (fun p => (z p).2.1) p)) ∧
    (∀ p, Cargo.Check p (cargo x i v p) (star (fun p => (z p).2.2) p)) ↔ _
  rw [checkSorted_iff, Cargo.check_iff]
  constructor
  · rintro ⟨⟨h₁, h⟩, h₂, h'⟩
    exact ⟨⟨h, h'⟩, funext fun p => Prod.ext rfl (Prod.ext (congrFun h₁ p) (congrFun h₂ p))⟩
  · rintro ⟨⟨h, h'⟩, e⟩
    exact ⟨⟨congrArg (fun t p => (t p).2.1) e, h⟩, congrArg (fun t p => (t p).2.2) e, h'⟩

theorem transport {α β : Type} [Finite α] [Finite β] {f : α → ℤ} {g : β → ℤ}
    (e : α → β) (hi : Function.Injective e) (he : ∀ a, g (e a) = f a)
    (hs : ∀ b, g b ≠ 0 → b ∈ Set.range e) :
    ∑ᶠ b, g b = ∑ᶠ a, f a := by
  let := Fintype.ofFinite α
  let := Fintype.ofFinite β
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact (Fintype.sum_of_injective e hi _ _ (fun b hb => not_not.mp (mt (hs b) hb))
    (fun a => (he a).symm)).symm

theorem state_count :
    ∑ᶠ z, stateTerm x i z = score x i := by
  unfold score
  refine transport (fun v => certify x i v.val) ?_ ?_ ?_
  · intro v v' e
    exact Subtype.ext (congrArg (Prod.fst ∘ ·) e)
  · intro v
    have h := (passed_iff x i (certify x i v.val)).mpr ⟨v.property, rfl⟩
    exact Finset.prod_congr rfl (fun p _ => ite_eq_left (h p))
  · intro z hz
    have h : Passed x i z := fun p => by
      by_contra hn
      apply hz
      exact Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right hn)
    obtain ⟨ha, he⟩ := (passed_iff ..).mp h
    exact ⟨⟨_, ha⟩, he.symm⟩

end

/-! ## Complexity of the local check -/

section
variable (s) (w : ℕ)

theorem queue_depth : (queueNet s).depth ≤ (s.L + qh s)^2 := sorter_depth ..

theorem fast_state : (stateCodec s).Fast w (s.B (peak-gap/40)) :=
  ((fast_plan s w).prod (((queueNet s).fast_trace (fast_packet s w)).prod
    (Cargo.fast_cert s w))).mono (by
      rw [pow_qh]
      exact (Nat.le_trans (BoundCore.R_add s true (s.B (peak - gap / 15) + (((queueNet s).depth + 1) * (s.B
          (peak - gap / 10) * (s.B (((10^200)^3*10^110)) + 1) + 1) + s.B (peak - gap / 30) + 1)) 1 ⟨0,9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667,0,4⟩
          4 1 (BoundCore.R_add s true (s.B (peak - gap / 15)) (((queueNet s).depth + 1) * (s.B (peak -
          gap / 10) * (s.B (((10^200)^3*10^110)) + 1) + 1) + s.B (peak - gap / 30) + 1) ⟨0,9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667,0,1⟩
          1 3 (BoundCore.R_trans true (s.B (peak - gap / 15)) (BoundCore.v s ⟨0,9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334,0,1⟩)
          (BoundCore.v s ⟨0,9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667,0,1⟩)
          (BoundCore.R_of_eq true (s.B (peak - gap / 15)) (BoundCore.v s ⟨0,9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334,0,1⟩)
          (BoundCore.v_B s 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334))
          (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999933333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333334,0,1⟩
          ⟨0,9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667,0,1⟩
          (by decide +kernel)))) (BoundCore.R_add s true (((queueNet s).depth + 1) * (s.B (peak - gap
          / 10) * (s.B (((10^200)^3*10^110)) + 1) + 1) + s.B (peak - gap / 30)) 1 ⟨0,9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667,0,2⟩
          2 1 (BoundCore.R_add s true (((queueNet s).depth + 1) * (s.B (peak - gap / 10) * (s.B (((10^200)^3*10^110))
          + 1) + 1)) (s.B (peak - gap / 30)) ⟨0,9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667,0,1⟩
          1 1 (BoundCore.R_trans true (((queueNet s).depth + 1) * (s.B (peak - gap / 10) * (s.B (((10^200)^3*10^110))
          + 1) + 1)) (BoundCore.v s ⟨0,((10^101 - 1)*((10^200)^4*10^99) + ((10^200)^3*10^110) + 2*10^6),0,15⟩)
          (BoundCore.v s ⟨0,9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667,0,1⟩)
          (by
            exact BoundCore.R_mul s true ((queueNet s).depth + 1) (s.B (peak - gap / 10) * (s.B (((10^200)^3*10^110))
              + 1) + 1) ⟨0,2000000,0,5⟩ ⟨0,((10^101 - 1)*((10^200)^4*10^99) + ((10^200)^3*10^110)),0,3⟩
              (BoundCore.R_add s true (queueNet s).depth 1 ⟨0,2000000,0,4⟩ 4 1 (BoundCore.R_trans true
              (queueNet s).depth ((s.L + qh s) ^ 2) (BoundCore.v s ⟨0,2000000,0,4⟩) (queue_depth s) (by
                exact BoundCore.R_pow s true (s.L + qh s) 2 ⟨0,1000000,0,2⟩ (BoundCore.R_add s true s.L
                  (qh s) ⟨0,1000000,0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s ⟨0,1000000,0,1⟩)
                  (BoundCore.v_B s 1000000)) (BoundCore.R_trans true (qh s) (BoundCore.v s ⟨0,0,1,((10^101
                  - 1)*((10^200)^4*10^99))⟩) (BoundCore.v s ⟨0,1000000,0,1⟩) (by
                    exact BoundCore.R_mul s true (peak - gap / 10) s.T ⟨0,0,0,((10^101 - 1)*((10^200)^4*10^99))⟩
                      ⟨0,0,1,1⟩ (BoundCore.R_of_eq true (peak - gap / 10) (BoundCore.v s ⟨0,0,0,((10^101
                      - 1)*((10^200)^4*10^99))⟩) (BoundCore.v_lit s ((10^101 - 1)*((10^200)^4*10^99))))
                      (BoundCore.R_of_eq true s.T (BoundCore.v s ⟨0,0,1,1⟩) (BoundCore.v_T s))) (Nat.le_of_lt
                  (BoundCore.lt_of_dom s ⟨0,0,1,((10^101 - 1)*((10^200)^4*10^99))⟩ ⟨0,1000000,0,1⟩ (by decide +kernel)))))))
              (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,2000000,0,1⟩) (BoundCore.R_of_eq
              true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
              s ⟨0,0,0,1⟩ ⟨0,2000000,0,1⟩ (by decide +kernel))))) (BoundCore.R_add s true (s.B (peak -
              gap / 10) * (s.B (((10^200)^3*10^110)) + 1)) 1 ⟨0,((10^101 - 1)*((10^200)^4*10^99) + ((10^200)^3*10^110)),0,2⟩
              2 1 (by
                exact BoundCore.R_mul s true (s.B (peak - gap / 10)) (s.B (((10^200)^3*10^110)) + 1) ⟨0,((10^101
                  - 1)*((10^200)^4*10^99)),0,1⟩ ⟨0,(((10^200)^3*10^110)),0,2⟩ (BoundCore.R_of_eq true
                  (s.B (peak - gap / 10)) (BoundCore.v s ⟨0,((10^101 - 1)*((10^200)^4*10^99)),0,1⟩) (BoundCore.v_B
                  s ((10^101 - 1)*((10^200)^4*10^99)))) (BoundCore.R_add s true (s.B (((10^200)^3*10^110)))
                  1 ⟨0,(((10^200)^3*10^110)),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B (((10^200)^3*10^110)))
                  (BoundCore.v s ⟨0,(((10^200)^3*10^110)),0,1⟩) (BoundCore.v_B s (((10^200)^3*10^110))))
                  (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^110)),0,1⟩)
                  (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt
                  (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^110)),0,1⟩ (by decide +kernel))))))
              (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,((10^101 - 1)*((10^200)^4*10^99)
              + ((10^200)^3*10^110)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
              s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,((10^101 - 1)*((10^200)^4*10^99)
              + ((10^200)^3*10^110)),0,1⟩ (by decide +kernel)))))) (Nat.le_of_lt (BoundCore.lt_of_dom
          s ⟨0,((10^101 - 1)*((10^200)^4*10^99) + ((10^200)^3*10^110) + 2*10^6),0,15⟩ ⟨0,9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667,0,1⟩
          (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (peak - gap / 30)) (BoundCore.v s ⟨0,9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667,0,1⟩)
          (BoundCore.v_B s 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667)))
          (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667,0,1⟩)
          (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
          s ⟨0,0,0,1⟩ ⟨0,9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667,0,1⟩
          (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s
          ⟨0,9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667,0,1⟩)
          (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
          s ⟨0,0,0,1⟩ ⟨0,9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667,0,1⟩
          (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999966666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666666667,0,5⟩
          ⟨0,(9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975*((10^200)^4*10^97)),0,1⟩
          (by decide +kernel))) (BoundCore.R_of_eq false (s.B (peak - gap / 40)) (BoundCore.v s ⟨0,(9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975*((10^200)^4*10^97)),0,1⟩)
          (BoundCore.v_B s (9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975*((10^200)^4*10^97)))))))

theorem fast_site : (siteCodec s).Fast w (s.B (peak-gap/50)) :=
  (s.fast_headerCodec.prod (Fast.pi fun _ => fast_state s w)).mono (by
    rw [show Nat.card (Dir s) = s.L + 1 by simp [Dir]]
    exact (Nat.le_trans (BoundCore.R_add s true (s.B (10 ^ 9) + (s.L + 1) * (s.B (peak - gap / 40) + 1)) 1
        ⟨0,(9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975*((10^200)^4*10^97)
        + 10^6),0,5⟩ 5 1 (BoundCore.R_add s true (s.B (10 ^ 9)) ((s.L + 1) * (s.B (peak - gap / 40) +
        1)) ⟨0,(9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975*((10^200)^4*10^97)
        + 10^6),0,1⟩ 1 4 (BoundCore.R_trans true (s.B (10 ^ 9)) (BoundCore.v s ⟨0,(10^9),0,1⟩) (BoundCore.v
        s ⟨0,(9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975*((10^200)^4*10^97)
        + 10^6),0,1⟩) (BoundCore.R_of_eq true (s.B (10 ^ 9)) (BoundCore.v s ⟨0,(10^9),0,1⟩) (BoundCore.v_B
        s (10^9))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^9),0,1⟩ ⟨0,(9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975*((10^200)^4*10^97)
        + 10^6),0,1⟩ (by decide +kernel)))) (by
          exact BoundCore.R_mul s true (s.L + 1) (s.B (peak - gap / 40) + 1) ⟨0,1000000,0,2⟩ ⟨0,(9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975*((10^200)^4*10^97)),0,2⟩
            (BoundCore.R_add s true s.L 1 ⟨0,1000000,0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v
            s ⟨0,1000000,0,1⟩) (BoundCore.v_B s 1000000)) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
            (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
            s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (by decide +kernel)))))
            (BoundCore.R_add s true (s.B (peak - gap / 40)) 1 ⟨0,(9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975*((10^200)^4*10^97)),0,1⟩
            1 1 (BoundCore.R_of_eq true (s.B (peak - gap / 40)) (BoundCore.v s ⟨0,(9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975*((10^200)^4*10^97)),0,1⟩)
            (BoundCore.v_B s (9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975*((10^200)^4*10^97))))
            (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975*((10^200)^4*10^97)),0,1⟩)
            (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
            s ⟨0,0,0,1⟩ ⟨0,(9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975*((10^200)^4*10^97)),0,1⟩
            (by decide +kernel))))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v
        s ⟨0,(9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975*((10^200)^4*10^97)
        + 10^6),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt
        (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975*((10^200)^4*10^97)
        + 10^6),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975*((10^200)^4*10^97)
        + 10^6),0,6⟩ ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998*((10^200)^4*10^98)),0,1⟩
        (by decide +kernel))) (BoundCore.R_of_eq false (s.B (peak - gap / 50)) (BoundCore.v s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998*((10^200)^4*10^98)),0,1⟩)
        (BoundCore.v_B s (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998*((10^200)^4*10^98)))))))

theorem length_ok : 2 * (stateCodec s).len < s.n := by
  exact (Nat.lt_of_le_of_lt (by
        exact BoundCore.R_mul s true 2 (stateCodec s).len ⟨0,0,0,2⟩ ⟨0,(9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975*((10^200)^4*10^97)),0,1⟩
          (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (BoundCore.R_trans
          true (stateCodec s).len (s.B (peak - gap / 40)) (BoundCore.v s ⟨0,(9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975*((10^200)^4*10^97)),0,1⟩)
          (fast_state s 0).len_le (BoundCore.R_of_eq true (s.B (peak - gap / 40)) (BoundCore.v s ⟨0,(9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975*((10^200)^4*10^97)),0,1⟩)
          (BoundCore.v_B s (9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975*((10^200)^4*10^97))))))
      (Nat.lt_of_lt_of_le (BoundCore.lt_of_dom s ⟨0,(9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999975*((10^200)^4*10^97)),0,2⟩
      ⟨0,(((10^200)^5)),0,1⟩ (by decide +kernel)) (BoundCore.R_of_eq false (s.B peak) (BoundCore.v s ⟨0,(((10^200)^5)),0,1⟩)
      (BoundCore.v_B s (((10^200)^5))))))

theorem test_pass :
    Test w (siteCodec s).src (s.B (((10^200)^5*10^30))) (fun a => Check a.1 a.2) := by
  have hu := Easy.id (siteCodec s) (w := w) (k := 0)
  have hp := hu.fst.fst
  have hv := (hu.snd.apply none).fst
  have hc := Cargo.test (v := fun (a : Site s) d => (a.2 d).2.2)
    (hp.mono (Nat.zero_le _)) (easy_letters hu.fst hv)
    (fun d => (hu.snd.apply d).snd.snd.mono (Nat.zero_le _))
  have hs := test_sorted (v := fun (a : Site s) d => (a.2 d).2.1)
    (sorter_quick (c := packetCodec s) hp (fun _ _ => Easy.order_le)) (easy_ordinary hv)
    (fun d => (hu.snd.apply d).snd.fst)
  exact (hs.and hc).mono (by
    unfold Net.testCost
    rw [pow_qh]
    exact (Nat.le_trans (BoundCore.R_add s true (s.B (peak - gap / 10) * ((packetCodec s).len * (0 + 0 + 2)
        + 1) + (sorter (s.L + qh s) (Packet s)).depth * (s.B (peak - gap / 10) * ((packetCodec s).len
        * (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1) + 1 + s.B (peak
        - gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1) + 1 + s.B (((10^200)^5*10^20))) 1 ⟨0,(((10^200)^5*10^20)),0,2⟩
        2 1 (BoundCore.R_add s true (s.B (peak - gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1) +
        (sorter (s.L + qh s) (Packet s)).depth * (s.B (peak - gap / 10) * ((packetCodec s).len * (0 +
        (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1) + 1 + s.B (peak - gap
        / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1) + 1) (s.B (((10^200)^5*10^20))) ⟨0,(((10^200)^5*10^20)),0,1⟩
        1 1 (BoundCore.R_trans true (s.B (peak - gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1) +
        (sorter (s.L + qh s) (Packet s)).depth * (s.B (peak - gap / 10) * ((packetCodec s).len * (0 +
        (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1) + 1 + s.B (peak - gap
        / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1) + 1) (BoundCore.v s ⟨0,((10^101 - 1)*((10^200)^4*10^99)
        + 2*((10^200)^3*10^110) + 2*10^6),0,48⟩) (BoundCore.v s ⟨0,(((10^200)^5*10^20)),0,1⟩) (BoundCore.R_add
        s true (s.B (peak - gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1) + (sorter (s.L + qh s)
        (Packet s)).depth * (s.B (peak - gap / 10) * ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec
        s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1) + 1 + s.B (peak - gap / 10) * ((packetCodec
        s).len * (0 + 0 + 2) + 1)) 1 ⟨0,((10^101 - 1)*((10^200)^4*10^99) + 2*((10^200)^3*10^110) + 2*10^6),0,47⟩
        47 1 (BoundCore.R_add s true (s.B (peak - gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1)
        + (sorter (s.L + qh s) (Packet s)).depth * (s.B (peak - gap / 10) * ((packetCodec s).len * (0
        + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1) + 1) (s.B (peak -
        gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1)) ⟨0,((10^101 - 1)*((10^200)^4*10^99) + 2*((10^200)^3*10^110)
        + 2*10^6),0,46⟩ 46 1 (BoundCore.R_add s true (s.B (peak - gap / 10) * ((packetCodec s).len * (0
        + 0 + 2) + 1) + (sorter (s.L + qh s) (Packet s)).depth * (s.B (peak - gap / 10) * ((packetCodec
        s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1) + 1)) 1 ⟨0,((10^101
        - 1)*((10^200)^4*10^99) + 2*((10^200)^3*10^110) + 2*10^6),0,45⟩ 45 1 (BoundCore.R_add s true (s.B
        (peak - gap / 10) * ((packetCodec s).len * (0 + 0 + 2) + 1)) ((sorter (s.L + qh s) (Packet s)).depth
        * (s.B (peak - gap / 10) * ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) * (0
        + 0 + 3) + 1) + 3) + 2) + 1) + 1)) ⟨0,((10^101 - 1)*((10^200)^4*10^99) + 2*((10^200)^3*10^110)
        + 2*10^6),0,1⟩ 1 44 (BoundCore.R_trans true (s.B (peak - gap / 10) * ((packetCodec s).len * (0
        + 0 + 2) + 1)) (BoundCore.v s ⟨0,((10^101 - 1)*((10^200)^4*10^99) + ((10^200)^3*10^110)),0,3⟩)
        (BoundCore.v s ⟨0,((10^101 - 1)*((10^200)^4*10^99) + 2*((10^200)^3*10^110) + 2*10^6),0,1⟩) (by
          exact BoundCore.R_mul s true (s.B (peak - gap / 10)) ((packetCodec s).len * (0 + 0 + 2) + 1)
            ⟨0,((10^101 - 1)*((10^200)^4*10^99)),0,1⟩ ⟨0,(((10^200)^3*10^110)),0,3⟩ (BoundCore.R_of_eq
            true (s.B (peak - gap / 10)) (BoundCore.v s ⟨0,((10^101 - 1)*((10^200)^4*10^99)),0,1⟩) (BoundCore.v_B
            s ((10^101 - 1)*((10^200)^4*10^99)))) (BoundCore.R_add s true ((packetCodec s).len * (0 +
            0 + 2)) 1 ⟨0,(((10^200)^3*10^110)),0,2⟩ 2 1 (by
              exact BoundCore.R_mul s true (packetCodec s).len (0 + 0 + 2) ⟨0,(((10^200)^3*10^110)),0,1⟩
                ⟨0,0,0,2⟩ (BoundCore.R_trans true (packetCodec s).len (s.B (((10^200)^3*10^110))) (BoundCore.v
                s ⟨0,(((10^200)^3*10^110)),0,1⟩) (fast_packet s w).len_le (BoundCore.R_of_eq true (s.B
                (((10^200)^3*10^110))) (BoundCore.v s ⟨0,(((10^200)^3*10^110)),0,1⟩) (BoundCore.v_B s
                (((10^200)^3*10^110))))) (BoundCore.R_add s true (0 + 0) 2 ⟨0,0,0,0⟩ 0 2 (BoundCore.R_add
                s true 0 0 ⟨0,0,0,0⟩ 0 0 (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit
                s 0)) (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0))) (BoundCore.R_of_eq
                true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)))) (BoundCore.R_trans true 1 (BoundCore.v
            s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^110)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
            s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^110)),0,1⟩
            (by decide +kernel)))))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,((10^101 - 1)*((10^200)^4*10^99)
        + ((10^200)^3*10^110)),0,3⟩ ⟨0,((10^101 - 1)*((10^200)^4*10^99) + 2*((10^200)^3*10^110) + 2*10^6),0,1⟩
        (by decide +kernel)))) (by
          exact BoundCore.R_mul s true (sorter (s.L + qh s) (Packet s)).depth (s.B (peak - gap / 10) *
            ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) +
            2) + 1) + 1) ⟨0,2000000,0,4⟩ ⟨0,((10^101 - 1)*((10^200)^4*10^99) + 2*((10^200)^3*10^110)),0,11⟩
            (BoundCore.R_trans true (sorter (s.L + qh s) (Packet s)).depth ((s.L + qh s) ^ 2) (BoundCore.v
            s ⟨0,2000000,0,4⟩) (sorter_depth (s.L + qh s) (Packet s)) (by
              exact BoundCore.R_pow s true (s.L + qh s) 2 ⟨0,1000000,0,2⟩ (BoundCore.R_add s true s.L
                (qh s) ⟨0,1000000,0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s ⟨0,1000000,0,1⟩)
                (BoundCore.v_B s 1000000)) (BoundCore.R_trans true (qh s) (BoundCore.v s ⟨0,0,1,((10^101
                - 1)*((10^200)^4*10^99))⟩) (BoundCore.v s ⟨0,1000000,0,1⟩) (by
                  exact BoundCore.R_mul s true (peak - gap / 10) s.T ⟨0,0,0,((10^101 - 1)*((10^200)^4*10^99))⟩
                    ⟨0,0,1,1⟩ (BoundCore.R_of_eq true (peak - gap / 10) (BoundCore.v s ⟨0,0,0,((10^101
                    - 1)*((10^200)^4*10^99))⟩) (BoundCore.v_lit s ((10^101 - 1)*((10^200)^4*10^99))))
                    (BoundCore.R_of_eq true s.T (BoundCore.v s ⟨0,0,1,1⟩) (BoundCore.v_T s))) (Nat.le_of_lt
                (BoundCore.lt_of_dom s ⟨0,0,1,((10^101 - 1)*((10^200)^4*10^99))⟩ ⟨0,1000000,0,1⟩ (by decide +kernel)))))))
            (BoundCore.R_add s true (s.B (peak - gap / 10) * ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec
            s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1)) 1 ⟨0,((10^101 - 1)*((10^200)^4*10^99) + 2*((10^200)^3*10^110)),0,10⟩
            10 1 (by
              exact BoundCore.R_mul s true (s.B (peak - gap / 10)) ((packetCodec s).len * (0 + (4 * 0
                + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) + 2) + 1) ⟨0,((10^101 - 1)*((10^200)^4*10^99)),0,1⟩
                ⟨0,(2*((10^200)^3*10^110)),0,10⟩ (BoundCore.R_of_eq true (s.B (peak - gap / 10)) (BoundCore.v
                s ⟨0,((10^101 - 1)*((10^200)^4*10^99)),0,1⟩) (BoundCore.v_B s ((10^101 - 1)*((10^200)^4*10^99))))
                (BoundCore.R_add s true ((packetCodec s).len * (0 + (4 * 0 + (((packetCodec s).len + 3)
                * (0 + 0 + 3) + 1) + 3) + 2)) 1 ⟨0,(2*((10^200)^3*10^110)),0,9⟩ 9 1 (by
                  exact BoundCore.R_mul s true (packetCodec s).len (0 + (4 * 0 + (((packetCodec s).len
                    + 3) * (0 + 0 + 3) + 1) + 3) + 2) ⟨0,(((10^200)^3*10^110)),0,1⟩ ⟨0,(((10^200)^3*10^110)),0,9⟩
                    (BoundCore.R_trans true (packetCodec s).len (s.B (((10^200)^3*10^110))) (BoundCore.v
                    s ⟨0,(((10^200)^3*10^110)),0,1⟩) (fast_packet s w).len_le (BoundCore.R_of_eq true
                    (s.B (((10^200)^3*10^110))) (BoundCore.v s ⟨0,(((10^200)^3*10^110)),0,1⟩) (BoundCore.v_B
                    s (((10^200)^3*10^110))))) (BoundCore.R_add s true (0 + (4 * 0 + (((packetCodec s).len
                    + 3) * (0 + 0 + 3) + 1) + 3)) 2 ⟨0,(((10^200)^3*10^110)),0,8⟩ 8 1 (BoundCore.R_add
                    s true 0 (4 * 0 + (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) + 3) ⟨0,(((10^200)^3*10^110)),0,0⟩
                    0 8 (BoundCore.R_trans true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^110)),0,0⟩)
                    (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros
                    s ⟨0,0,0,0⟩ ⟨0,(((10^200)^3*10^110)),0,0⟩)) (BoundCore.R_add s true (4 * 0 + (((packetCodec
                    s).len + 3) * (0 + 0 + 3) + 1)) 3 ⟨0,(((10^200)^3*10^110)),0,7⟩ 7 1 (BoundCore.R_add
                    s true (4 * 0) (((packetCodec s).len + 3) * (0 + 0 + 3) + 1) ⟨0,(((10^200)^3*10^110)),0,0⟩
                    0 7 (BoundCore.R_trans true (4 * 0) (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^110)),0,0⟩)
                    (by
                      exact BoundCore.R_mul s true 4 0 ⟨0,0,0,4⟩ ⟨0,0,0,0⟩ (BoundCore.R_of_eq true 4 (BoundCore.v
                        s ⟨0,0,0,4⟩) (BoundCore.v_lit s 4)) (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩)
                        (BoundCore.v_lit s 0))) (BoundCore.le_of_zeros s ⟨0,0,0,0⟩ ⟨0,(((10^200)^3*10^110)),0,0⟩))
                    (BoundCore.R_add s true (((packetCodec s).len + 3) * (0 + 0 + 3)) 1 ⟨0,(((10^200)^3*10^110)),0,6⟩
                    6 1 (by
                      exact BoundCore.R_mul s true ((packetCodec s).len + 3) (0 + 0 + 3) ⟨0,(((10^200)^3*10^110)),0,2⟩
                        ⟨0,0,0,3⟩ (BoundCore.R_add s true (packetCodec s).len 3 ⟨0,(((10^200)^3*10^110)),0,1⟩
                        1 1 (BoundCore.R_trans true (packetCodec s).len (s.B (((10^200)^3*10^110))) (BoundCore.v
                        s ⟨0,(((10^200)^3*10^110)),0,1⟩) (fast_packet s w).len_le (BoundCore.R_of_eq true
                        (s.B (((10^200)^3*10^110))) (BoundCore.v s ⟨0,(((10^200)^3*10^110)),0,1⟩) (BoundCore.v_B
                        s (((10^200)^3*10^110))))) (BoundCore.R_trans true 3 (BoundCore.v s ⟨0,0,0,3⟩)
                        (BoundCore.v s ⟨0,(((10^200)^3*10^110)),0,1⟩) (BoundCore.R_of_eq true 3 (BoundCore.v
                        s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,3⟩
                        ⟨0,(((10^200)^3*10^110)),0,1⟩ (by decide +kernel))))) (BoundCore.R_add s true
                        (0 + 0) 3 ⟨0,0,0,0⟩ 0 3 (BoundCore.R_add s true 0 0 ⟨0,0,0,0⟩ 0 0 (BoundCore.R_of_eq
                        true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true
                        0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0))) (BoundCore.R_of_eq true 3
                        (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)))) (BoundCore.R_trans true 1 (BoundCore.v
                    s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^110)),0,1⟩) (BoundCore.R_of_eq true
                    1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
                    s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^110)),0,1⟩ (by decide +kernel)))))) (BoundCore.R_trans
                    true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^110)),0,1⟩) (BoundCore.R_of_eq
                    true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom
                    s ⟨0,0,0,3⟩ ⟨0,(((10^200)^3*10^110)),0,1⟩ (by decide +kernel)))))) (BoundCore.R_trans
                    true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^110)),0,1⟩) (BoundCore.R_of_eq
                    true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom
                    s ⟨0,0,0,2⟩ ⟨0,(((10^200)^3*10^110)),0,1⟩ (by decide +kernel)))))) (BoundCore.R_trans
                true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(2*((10^200)^3*10^110)),0,1⟩) (BoundCore.R_of_eq
                true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
                s ⟨0,0,0,1⟩ ⟨0,(2*((10^200)^3*10^110)),0,1⟩ (by decide +kernel)))))) (BoundCore.R_trans
            true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,((10^101 - 1)*((10^200)^4*10^99) + 2*((10^200)^3*10^110)),0,1⟩)
            (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
            s ⟨0,0,0,1⟩ ⟨0,((10^101 - 1)*((10^200)^4*10^99) + 2*((10^200)^3*10^110)),0,1⟩ (by decide +kernel)))))))
        (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,((10^101 - 1)*((10^200)^4*10^99)
        + 2*((10^200)^3*10^110) + 2*10^6),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
        s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,((10^101 - 1)*((10^200)^4*10^99) + 2*((10^200)^3*10^110)
        + 2*10^6),0,1⟩ (by decide +kernel))))) (BoundCore.R_trans true (s.B (peak - gap / 10) * ((packetCodec
        s).len * (0 + 0 + 2) + 1)) (BoundCore.v s ⟨0,((10^101 - 1)*((10^200)^4*10^99) + ((10^200)^3*10^110)),0,3⟩)
        (BoundCore.v s ⟨0,((10^101 - 1)*((10^200)^4*10^99) + 2*((10^200)^3*10^110) + 2*10^6),0,1⟩) (by
          exact BoundCore.R_mul s true (s.B (peak - gap / 10)) ((packetCodec s).len * (0 + 0 + 2) + 1)
            ⟨0,((10^101 - 1)*((10^200)^4*10^99)),0,1⟩ ⟨0,(((10^200)^3*10^110)),0,3⟩ (BoundCore.R_of_eq
            true (s.B (peak - gap / 10)) (BoundCore.v s ⟨0,((10^101 - 1)*((10^200)^4*10^99)),0,1⟩) (BoundCore.v_B
            s ((10^101 - 1)*((10^200)^4*10^99)))) (BoundCore.R_add s true ((packetCodec s).len * (0 +
            0 + 2)) 1 ⟨0,(((10^200)^3*10^110)),0,2⟩ 2 1 (by
              exact BoundCore.R_mul s true (packetCodec s).len (0 + 0 + 2) ⟨0,(((10^200)^3*10^110)),0,1⟩
                ⟨0,0,0,2⟩ (BoundCore.R_trans true (packetCodec s).len (s.B (((10^200)^3*10^110))) (BoundCore.v
                s ⟨0,(((10^200)^3*10^110)),0,1⟩) (fast_packet s w).len_le (BoundCore.R_of_eq true (s.B
                (((10^200)^3*10^110))) (BoundCore.v s ⟨0,(((10^200)^3*10^110)),0,1⟩) (BoundCore.v_B s
                (((10^200)^3*10^110))))) (BoundCore.R_add s true (0 + 0) 2 ⟨0,0,0,0⟩ 0 2 (BoundCore.R_add
                s true 0 0 ⟨0,0,0,0⟩ 0 0 (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit
                s 0)) (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0))) (BoundCore.R_of_eq
                true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)))) (BoundCore.R_trans true 1 (BoundCore.v
            s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^3*10^110)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
            s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(((10^200)^3*10^110)),0,1⟩
            (by decide +kernel)))))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,((10^101 - 1)*((10^200)^4*10^99)
        + ((10^200)^3*10^110)),0,3⟩ ⟨0,((10^101 - 1)*((10^200)^4*10^99) + 2*((10^200)^3*10^110) + 2*10^6),0,1⟩
        (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,((10^101
        - 1)*((10^200)^4*10^99) + 2*((10^200)^3*10^110) + 2*10^6),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
        s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,((10^101
        - 1)*((10^200)^4*10^99) + 2*((10^200)^3*10^110) + 2*10^6),0,1⟩ (by decide +kernel))))) (Nat.le_of_lt
        (BoundCore.lt_of_dom s ⟨0,((10^101 - 1)*((10^200)^4*10^99) + 2*((10^200)^3*10^110) + 2*10^6),0,48⟩
        ⟨0,(((10^200)^5*10^20)),0,1⟩ (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (((10^200)^5*10^20)))
        (BoundCore.v s ⟨0,(((10^200)^5*10^20)),0,1⟩) (BoundCore.v_B s (((10^200)^5*10^20))))) (BoundCore.R_trans
        true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^5*10^20)),0,1⟩) (BoundCore.R_of_eq
        true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩
        ⟨0,(((10^200)^5*10^20)),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,(((10^200)^5*10^20)),0,3⟩ ⟨0,(((10^200)^5*10^30)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq
        false (s.B (((10^200)^5*10^30))) (BoundCore.v s ⟨0,(((10^200)^5*10^30)),0,1⟩) (BoundCore.v_B s
        (((10^200)^5*10^30)))))))

theorem digits_sign :
    Digits w (siteCodec s).src (s.B (((10^200)^5*10^100))) sign := by
  classical
  exact (Digits.ite (test_pass s w)
    (digits_weight (((Easy.id (siteCodec s)).snd.apply none).fst))
    (.const (k := 0) 0)).mono (by exact (Nat.le_trans (BoundCore.R_add s true (s.B (((10^200)^5*10^30)) + s.B (((10^200)^5*10^20)) + 0)
        1 ⟨0,(((10^200)^5*10^30)),0,2⟩ 2 1 (BoundCore.R_add s true (s.B (((10^200)^5*10^30)) + s.B (((10^200)^5*10^20)))
        0 ⟨0,(((10^200)^5*10^30)),0,2⟩ 2 0 (BoundCore.R_add s true (s.B (((10^200)^5*10^30))) (s.B (((10^200)^5*10^20)))
        ⟨0,(((10^200)^5*10^30)),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B (((10^200)^5*10^30))) (BoundCore.v
        s ⟨0,(((10^200)^5*10^30)),0,1⟩) (BoundCore.v_B s (((10^200)^5*10^30)))) (BoundCore.R_trans true
        (s.B (((10^200)^5*10^20))) (BoundCore.v s ⟨0,(((10^200)^5*10^20)),0,1⟩) (BoundCore.v s ⟨0,(((10^200)^5*10^30)),0,1⟩)
        (BoundCore.R_of_eq true (s.B (((10^200)^5*10^20))) (BoundCore.v s ⟨0,(((10^200)^5*10^20)),0,1⟩)
        (BoundCore.v_B s (((10^200)^5*10^20)))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^5*10^20)),0,1⟩
        ⟨0,(((10^200)^5*10^30)),0,1⟩ (by decide +kernel))))) (BoundCore.R_trans true 0 (BoundCore.v s
        ⟨0,0,0,0⟩) (BoundCore.v s ⟨0,(((10^200)^5*10^30)),0,0⟩) (BoundCore.R_of_eq true 0 (BoundCore.v
        s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s ⟨0,0,0,0⟩ ⟨0,(((10^200)^5*10^30)),0,0⟩)))
        (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^5*10^30)),0,1⟩)
        (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,0,0,1⟩ ⟨0,(((10^200)^5*10^30)),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,(((10^200)^5*10^30)),0,3⟩ ⟨0,(((10^200)^5*10^100)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq
        false (s.B (((10^200)^5*10^100))) (BoundCore.v s ⟨0,(((10^200)^5*10^100)),0,1⟩) (BoundCore.v_B
        s (((10^200)^5*10^100)))))))

end

/-! ## Cable packing

Each cable contains the owner's state, and from the other end the neighbor's
state. A normal local use encodes a whole star in this way. There is also
room reserved for a special case, when all bits are true, enabling a unit
contribution to the count.
-/

def pair (a b : State s) (j : Fin s.n) : Bool :=
  if hj : j.val < (stateCodec s).len then
    (stateCodec s).val a ((stateCodec s).pos.symm ⟨_, hj⟩)
  else if hj : j.rev.val < (stateCodec s).len then
    (stateCodec s).val b ((stateCodec s).pos.symm ⟨_, hj⟩)
  else false

theorem pair_rev (a b : State s) (j : Fin s.n) : pair a b j = pair b a j.rev := by
  simp only [pair, Fin.rev_rev]
  split_ifs <;> try rfl
  exfalso
  have := length_ok s
  have hr : j.rev.val = s.n - (j.val + 1) := rfl
  omega

def index (k : (stateCodec s).idx) : Fin s.n :=
  ⟨((stateCodec s).pos k).val, by have := length_ok s; omega⟩

theorem pair_index (a b : State s) (k) :
    pair a b (index k) = (stateCodec s).val a k := by
  simp only [pair, index, dite_eq_left (Fin.isLt _), Fin.eta, Equiv.symm_apply_apply]

theorem pair_rev_index (a b : State s) (k) :
    pair a b (index k).rev = (stateCodec s).val b k := by
  rw [← pair_rev, pair_index]

def middle (s : Scale) : Fin s.n :=
  ⟨(stateCodec s).len, by have := length_ok s; omega⟩

theorem pair_middle (a b : State s) : pair a b (middle s) = false := by
  rw [pair, dite_eq_right, dite_eq_right]
  · have := length_ok s
    change ¬ s.n - ((stateCodec s).len + 1) < _
    omega
  · exact lt_irrefl _

def pack (z : Star s) : s.Cables :=
  fun d => pair (z none) (z (some d))

def encode (a : Site s) : s.Invoc :=
  (a.1, pack a.2)

theorem easy_encode (s : Scale) (w : ℕ) :
    s.invocCodec.Easy w (siteCodec s).src 0 encode := by
  have ha := Easy.id (siteCodec s) (w := w) (k := 0)
  refine easy_prod_iff.mpr ⟨ha.fst, easy_pi_iff.mpr fun d j => ?_⟩
  change Fin s.n at j
  change Bit _ _ _ (fun a : Site s => pair (a.2 none) (a.2 (some d)) j)
  unfold pair
  split_ifs
  · exact ha.snd.apply none _
  · exact ha.snd.apply (some d) _
  · exact .const _

theorem easy_decode (s : Scale) (w : ℕ) :
    (siteCodec s).Easy w (s.invocCodec.ofFn encode) 0 id := by
  have ha := Easy.from_input s.invocCodec encode (w := w) (k := 0)
  refine easy_prod_iff.mpr ⟨ha.fst, easy_pi_iff.mpr ?_⟩
  rintro (_|d) k
  · exact (ha.snd.apply ⟨0, s.L_pos⟩ (index k)).congr fun _ => pair_index ..
  · exact (ha.snd.apply d (index k).rev).congr fun _ => pair_rev_index ..

def hot (s : Scale) : s.Cables := fun _ _ => true

theorem pack_ne_hot (z : Star s) : pack z ≠ hot s := by
  intro e
  have h := congrFun (congrFun e ⟨0, s.L_pos⟩) (middle s)
  rw [pack, pair_middle] at h
  exact Bool.false_ne_true h

open Classical in
def table (u : s.Invoc) : ℤ :=
  if u.2 = hot s then
    (if u.1.2.2.val = 0 then 1 else 0)
  else Function.extend encode sign (fun _ => 0) u

def verifier (s : Scale) : Host s :=
  fun p b i c => table ((p, b, i), c)

theorem table_pack (h : s.Header) (z : Star s) :
    table (h, pack z) = sign (h, z) := by
  rw [table, ite_eq_right (pack_ne_hot z)]
  exact (easy_decode s 0).injective.extend_apply sign _ (h, z)

theorem table_hot (h : s.Header) :
    table (h, hot s) = if h.2.2.val = 0 then 1 else 0 :=
  ite_eq_left rfl

theorem in_support (h : s.Header) (c : s.Cables) (hn : table (h, c) ≠ 0) :
    c = hot s ∨ ∃ z, pack z = c := by
  by_cases e : c = hot s
  · exact .inl e
  right
  by_contra hp
  apply hn
  rw [table, ite_eq_right e, Function.extend_apply']
  rintro ⟨a, ha⟩
  exact hp ⟨a.2, congrArg Prod.snd ha⟩

theorem table_abs (h : s.Header) (c : s.Cables) : |table (h, c)| ≤ 1 := by
  by_cases hn : table (h, c) = 0
  · simp [hn]
  rcases in_support _ _ hn with rfl|⟨z, rfl⟩
  · rw [table_hot]; split <;> decide
  · rw [table_pack]; exact sign_abs _

theorem verifier_fast (s : Scale) : (verifier s).Fast := by
  classical
  refine ⟨fun _ _ _ _ => table_abs _ _, ?_⟩
  have h := Easy.id s.invocCodec (w := s.B 50) (k := 0)
  have hp := (h.fst.snd.snd.eq_const 0).congr (fun _ => Fin.ext_iff)
  have hn := (fast_site s _).digits_extend (easy_encode s _) (easy_decode s _)
    (digits_sign s (s.B 50))
  exact (Digits.ite (h.snd.eq_const (hot s))
    (Digits.ite hp (.const (k := 0) 1) (.const (k := 0) 0)) hn).mono (by
      rw [Nat.mul_zero]
      exact (Nat.le_trans (BoundCore.R_add s true (s.cablesCodec.len * (0 + 2) + (s.pinCodec.len * (0 + 2) +
          0 + 0 + 1) + (0 + (s.B (peak - gap / 50) + s.B (((10^200)^5*10^100)) + s.invocCodec.len * (0
          + 2) + 2))) 1 ⟨0,(((10^200)^5*10^100)),0,5⟩ 5 1 (BoundCore.R_add s true (s.cablesCodec.len *
          (0 + 2) + (s.pinCodec.len * (0 + 2) + 0 + 0 + 1)) (0 + (s.B (peak - gap / 50) + s.B (((10^200)^5*10^100))
          + s.invocCodec.len * (0 + 2) + 2)) ⟨0,(((10^200)^5*10^100)),0,1⟩ 1 4 (BoundCore.R_trans true
          (s.cablesCodec.len * (0 + 2) + (s.pinCodec.len * (0 + 2) + 0 + 0 + 1)) (BoundCore.v s ⟨0,(((10^200)^5)
          + 10^6),0,3⟩) (BoundCore.v s ⟨0,(((10^200)^5*10^100)),0,1⟩) (BoundCore.R_add s true (s.cablesCodec.len
          * (0 + 2)) (s.pinCodec.len * (0 + 2) + 0 + 0 + 1) ⟨0,(((10^200)^5) + 10^6),0,2⟩ 2 1 (by
            exact BoundCore.R_mul s true s.cablesCodec.len (0 + 2) ⟨0,(((10^200)^5) + 10^6),0,1⟩ ⟨0,0,0,2⟩
              (BoundCore.R_trans true s.cablesCodec.len (s.L * s.n) (BoundCore.v s ⟨0,(((10^200)^5) +
              10^6),0,1⟩) (Eq.le (Scale.cables_len s)) (by
                exact BoundCore.R_mul s true s.L s.n ⟨0,1000000,0,1⟩ ⟨0,(((10^200)^5)),0,1⟩ (BoundCore.R_of_eq
                  true (s.B 1000000) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.v_B s 1000000)) (BoundCore.R_of_eq
                  true (s.B peak) (BoundCore.v s ⟨0,(((10^200)^5)),0,1⟩) (BoundCore.v_B s (((10^200)^5))))))
              (BoundCore.R_add s true 0 2 ⟨0,0,0,0⟩ 0 2 (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩)
              (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit
              s 2)))) (BoundCore.R_trans true (s.pinCodec.len * (0 + 2) + 0 + 0 + 1) (BoundCore.v s ⟨0,1000000,0,7⟩)
          (BoundCore.v s ⟨0,(((10^200)^5) + 10^6),0,1⟩) (BoundCore.R_add s true (s.pinCodec.len * (0 +
          2) + 0 + 0) 1 ⟨0,1000000,0,6⟩ 6 1 (BoundCore.R_add s true (s.pinCodec.len * (0 + 2) + 0) 0 ⟨0,1000000,0,6⟩
          6 0 (BoundCore.R_add s true (s.pinCodec.len * (0 + 2)) 0 ⟨0,1000000,0,6⟩ 6 0 (by
            exact BoundCore.R_mul s true s.pinCodec.len (0 + 2) ⟨0,1000000,0,3⟩ ⟨0,0,0,2⟩ (BoundCore.R_trans
              true s.pinCodec.len (2 * s.L + 1) (BoundCore.v s ⟨0,1000000,0,3⟩) (Scale.pin_len s) (BoundCore.R_add
              s true (2 * s.L) 1 ⟨0,1000000,0,2⟩ 2 1 (by
                exact BoundCore.R_mul s true 2 s.L ⟨0,0,0,2⟩ ⟨0,1000000,0,1⟩ (BoundCore.R_of_eq true 2
                  (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (BoundCore.R_of_eq true (s.B 1000000)
                  (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.v_B s 1000000))) (BoundCore.R_trans true
              1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
              s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩
              (by decide +kernel)))))) (BoundCore.R_add s true 0 2 ⟨0,0,0,0⟩ 0 2 (BoundCore.R_of_eq true
              0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 2 (BoundCore.v
              s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)))) (BoundCore.R_trans true 0 (BoundCore.v s ⟨0,0,0,0⟩)
          (BoundCore.v s ⟨0,1000000,0,0⟩) (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit
          s 0)) (BoundCore.le_of_zeros s ⟨0,0,0,0⟩ ⟨0,1000000,0,0⟩))) (BoundCore.R_trans true 0 (BoundCore.v
          s ⟨0,0,0,0⟩) (BoundCore.v s ⟨0,1000000,0,0⟩) (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩)
          (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s ⟨0,0,0,0⟩ ⟨0,1000000,0,0⟩))) (BoundCore.R_trans
          true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
          s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩
          (by decide +kernel))))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,1000000,0,7⟩ ⟨0,(((10^200)^5)
          + 10^6),0,1⟩ (by decide +kernel))))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^5) +
          10^6),0,3⟩ ⟨0,(((10^200)^5*10^100)),0,1⟩ (by decide +kernel)))) (BoundCore.R_add s true 0 (s.B
          (peak - gap / 50) + s.B (((10^200)^5*10^100)) + s.invocCodec.len * (0 + 2) + 2) ⟨0,(((10^200)^5*10^100)),0,0⟩
          0 4 (BoundCore.R_trans true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v s ⟨0,(((10^200)^5*10^100)),0,0⟩)
          (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros
          s ⟨0,0,0,0⟩ ⟨0,(((10^200)^5*10^100)),0,0⟩)) (BoundCore.R_add s true (s.B (peak - gap / 50) +
          s.B (((10^200)^5*10^100)) + s.invocCodec.len * (0 + 2)) 2 ⟨0,(((10^200)^5*10^100)),0,3⟩ 3 1
          (BoundCore.R_add s true (s.B (peak - gap / 50) + s.B (((10^200)^5*10^100))) (s.invocCodec.len
          * (0 + 2)) ⟨0,(((10^200)^5*10^100)),0,2⟩ 2 1 (BoundCore.R_add s true (s.B (peak - gap / 50))
          (s.B (((10^200)^5*10^100))) ⟨0,(((10^200)^5*10^100)),0,1⟩ 1 1 (BoundCore.R_trans true (s.B (peak
          - gap / 50)) (BoundCore.v s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998*((10^200)^4*10^98)),0,1⟩)
          (BoundCore.v s ⟨0,(((10^200)^5*10^100)),0,1⟩) (BoundCore.R_of_eq true (s.B (peak - gap / 50))
          (BoundCore.v s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998*((10^200)^4*10^98)),0,1⟩)
          (BoundCore.v_B s (999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998*((10^200)^4*10^98))))
          (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999998*((10^200)^4*10^98)),0,1⟩
          ⟨0,(((10^200)^5*10^100)),0,1⟩ (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (((10^200)^5*10^100)))
          (BoundCore.v s ⟨0,(((10^200)^5*10^100)),0,1⟩) (BoundCore.v_B s (((10^200)^5*10^100))))) (BoundCore.R_trans
          true (s.invocCodec.len * (0 + 2)) (BoundCore.v s ⟨0,(((10^200)^5) + 10^9),0,2⟩) (BoundCore.v
          s ⟨0,(((10^200)^5*10^100)),0,1⟩) (by
            exact BoundCore.R_mul s true s.invocCodec.len (0 + 2) ⟨0,(((10^200)^5) + 10^9),0,1⟩ ⟨0,0,0,2⟩
              (BoundCore.R_trans true s.invocCodec.len (s.B (peak + 10 ^ 9)) (BoundCore.v s ⟨0,(((10^200)^5)
              + 10^9),0,1⟩) (Scale.fast_invocCodec s (w := 0)).len_le (BoundCore.R_of_eq true (s.B (peak
              + 10 ^ 9)) (BoundCore.v s ⟨0,(((10^200)^5) + 10^9),0,1⟩) (BoundCore.v_B s (((10^200)^5)
              + 10^9)))) (BoundCore.R_add s true 0 2 ⟨0,0,0,0⟩ 0 2 (BoundCore.R_of_eq true 0 (BoundCore.v
              s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩)
              (BoundCore.v_lit s 2)))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^5) + 10^9),0,2⟩
          ⟨0,(((10^200)^5*10^100)),0,1⟩ (by decide +kernel))))) (BoundCore.R_trans true 2 (BoundCore.v
          s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,(((10^200)^5*10^100)),0,1⟩) (BoundCore.R_of_eq true 2 (BoundCore.v
          s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,(((10^200)^5*10^100)),0,1⟩
          (by decide +kernel))))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s
          ⟨0,(((10^200)^5*10^100)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
          s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(((10^200)^5*10^100)),0,1⟩ (by decide +kernel)))))
          (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^5*10^100)),0,6⟩ ⟨0,(((10^200)^6)),0,1⟩
          (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200
          * 10 ^ 200 * 10 ^ 200)) (BoundCore.v s ⟨0,(((10^200)^6)),0,1⟩) (BoundCore.v_B s (((10^200)^6)))))))

/-! ## Global cable compatibility -/

def hotWire (s : Scale) : s.Wiring :=
  ⟨fun _ => hot s, fun _ _ _ => rfl⟩

def wire (z : States s) : s.Wiring := ⟨fun p => pack (star z p), by
  intro p d j
  change pair (z p) (z (s.neighbor p d)) j =
    pair (z (s.neighbor p d)) (z (s.neighbor (s.neighbor p d) d)) j.rev
  rw [s.neighbor_neighbor]
  exact pair_rev ..⟩

theorem wire_ne (z : States s) : wire z ≠ hotWire s :=
  fun e => pack_ne_hot _ (congrFun (congrArg Subtype.val e) (fun _ => false))

theorem wire_injective : Function.Injective (wire (s := s)) := by
  intro z z' e
  funext p
  apply (stateCodec s).inj
  funext k
  have h := congrFun (congrFun (congrFun (congrArg Subtype.val e) p)
    ⟨0, s.L_pos⟩) (index k)
  simp only [wire, pack, pair_index] at h
  exact h

/-  Any locally supported wiring is hot or consistently encodes states. -/
theorem wire_cases (c : s.Wiring)
    (hc : ∀ p, c.val p = hot s ∨ ∃ z, pack z = c.val p) :
    c = hotWire s ∨ ∃ z, wire z = c := by
  by_cases hex : ∃ p, c.val p = hot s
  · left
    obtain ⟨p, hp⟩ := hex
    apply Subtype.ext
    refine funext (s.neighbor_induct (P := fun q => c.val q = hot s) p hp ?_)
    intro q d hq
    refine (hc _).resolve_right ?_
    rintro ⟨z, ez⟩
    have h := c.property q d (middle s).rev
    rw [hq, ← ez, Fin.rev_rev, pack, pair_middle] at h
    exact Bool.false_ne_true h.symm
  · right
    choose y ey using fun p => (hc p).resolve_left (not_exists.mp hex p)
    let z : States s := fun p => y p none
    refine ⟨z, Subtype.ext (funext fun p => ?_)⟩
    change pack (star z p) = _
    rw [← ey]
    apply congrArg pack
    funext r
    cases r with
    | none => rfl
    | some d =>
      apply (stateCodec s).inj
      funext k
      have h := c.property p d (index k).rev
      rw [Fin.rev_rev, ← ey, ← ey, pack, pack, pair_rev_index, pair_index] at h
      exact h.symm

private def wireCases : Option (States s) → s.Wiring
  | none => hotWire s
  | some z => wire z

private theorem wireCases_injective : Function.Injective (wireCases (s := s)) := by
  rintro (_|z) (_|z') e
  · rfl
  · exact (wire_ne _ e.symm).elim
  · exact (wire_ne _ e).elim
  · exact congrArg some (wire_injective e)

theorem verifier_count (x : s.Input) (i : s.Pin) :
    (verifier s).pinCounts x i = (if i.val = 0 then 1 else 0) + score x i := by
  let g (c : s.Wiring) := ∏ p, table (header x i p, c.val p)
  change (∑ᶠ c, g c) = _
  have he z : g (wireCases (some z)) = stateTerm x i z :=
    Finset.prod_congr rfl fun _ _ => table_pack ..
  have hh : g (wireCases none) = (if i.val = 0 then 1 else 0) := by
    trans ∏ _ : s.pid, (if i.val = 0 then (1:ℤ) else 0)
    · exact Finset.prod_congr rfl fun p _ => table_hot (header x i p)
    · split <;> simp
  trans ∑ᶠ o, g (wireCases o)
  · refine transport wireCases wireCases_injective (fun _ => rfl) (fun c hc => ?_)
    rcases wire_cases c (fun p => in_support _ _
      (Finset.prod_ne_zero_iff.mp hc p (Finset.mem_univ _))) with rfl|⟨z, rfl⟩
    · exact ⟨none, rfl⟩
    · exact ⟨some z, rfl⟩
  · rw [finsum_option (Set.toFinite _), hh]
    simp only [he, state_count]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

end
end
end
end

