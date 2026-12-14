import Conjectures.Erdos.P943.Part035

-- Arithmetic work from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Adapted to 4.36.0, using parts of the port at goldbach-proofs 4c30c74f242f249bc362662202547678ec81e5d3.
-- Short intervals application by Peilin Liu with OpenAI Codex.
-- Apache License, Version 2.0. Full sources and credits appear in P943.

-- From the 4.36.0 mathematical port, Part097PhaseBRows.
section
/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
Diagonal bounds are expanded into arithmetic certificates.
-/

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBSlabs
section

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

variable {s : Scale}

namespace Starter

variable (A : Starter s)

/-! ## Slab inputs -/

abbrev Field (n : Index s) := A.Key × (Slots n → A.Packet)
abbrev Guess (n : Index s) := A.Field n × A.Vec

variable (n : Index s)

abbrev codec : Codec (A.Guess n) :=
  (A.data.key.prod (.pi fun _ => A.packetCodec)).prod (.pi fun _ => A.data.row.option)

def job (g : A.Guess n) : A.Job := ⟨g.1.1, n, g.1.2⟩

def lab (g : A.Guess n) : Terminals n → Bool :=
  A.bits (A.job n g)

def wt (g : A.Guess n) : ℤ :=
  if A.Pass (A.job n g) g.2 then A.weights (contents g.2) else 0

private theorem slots_card : Nat.card (Slots n) ≤ packetLimit s := by
  rw [Nat.card_fin]; exact n.isLt

private theorem codec_fast : (A.codec n).Fast (width s) (s.B (((10^200)^5*10^100))) := by
  refine ((A.data.key_fast.prod (.pi fun _ => A.packet_fast)).prod
    (.pi fun _ => A.data.row_fast.option)).mono ?_
  rw [Nat.card_fin (block s)]
  exact (Nat.le_trans (BoundCore.R_add s true (fuel s + Nat.card (Slots n) * (s.B (10 ^ 225) + 1) + 1 +
      block s * (3 * fuel s + 1 + 1)) 1 ⟨0,(((10^200)^4*10^160) + 10^225),0,5⟩ 5 1 (BoundCore.R_add s
      true (fuel s + Nat.card (Slots n) * (s.B (10 ^ 225) + 1) + 1) (block s * (3 * fuel s + 1 + 1)) ⟨0,(((10^200)^4*10^160)
      + 10^225),0,4⟩ 4 1 (BoundCore.R_add s true (fuel s + Nat.card (Slots n) * (s.B (10 ^ 225) + 1))
      1 ⟨0,(((10^200)^4*10^160) + 10^225),0,3⟩ 3 1 (BoundCore.R_add s true (fuel s) (Nat.card (Slots n)
      * (s.B (10 ^ 225) + 1)) ⟨0,(((10^200)^4*10^160) + 10^225),0,1⟩ 1 2 (BoundCore.R_trans true (fuel
      s) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.v s ⟨0,(((10^200)^4*10^160) + 10^225),0,1⟩) (BoundCore.R_of_eq
      true (s.B (10 ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.v_B s (10^200))) (Nat.le_of_lt
      (BoundCore.lt_of_dom s ⟨0,(10^200),0,1⟩ ⟨0,(((10^200)^4*10^160) + 10^225),0,1⟩ (by decide +kernel))))
      (by
        exact BoundCore.R_mul s true (Nat.card (Slots n)) (s.B (10 ^ 225) + 1) ⟨0,(((10^200)^4*10^160)),0,1⟩
          ⟨0,(10^225),0,2⟩ (BoundCore.R_trans true (Nat.card (Slots n)) (packetLimit s) (BoundCore.v s
          ⟨0,(((10^200)^4*10^160)),0,1⟩) (slots_card n) (BoundCore.R_of_eq true (s.B (((10^200)^4*10^160)))
          (BoundCore.v s ⟨0,(((10^200)^4*10^160)),0,1⟩) (BoundCore.v_B s (((10^200)^4*10^160))))) (BoundCore.R_add
          s true (s.B (10 ^ 225)) 1 ⟨0,(10^225),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 225)) (BoundCore.v
          s ⟨0,(10^225),0,1⟩) (BoundCore.v_B s (10^225))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
          (BoundCore.v s ⟨0,(10^225),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
          s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^225),0,1⟩ (by decide +kernel)))))))
      (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^4*10^160) + 10^225),0,1⟩)
      (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
      s ⟨0,0,0,1⟩ ⟨0,(((10^200)^4*10^160) + 10^225),0,1⟩ (by decide +kernel))))) (BoundCore.R_trans true
      (block s * (3 * fuel s + 1 + 1)) (BoundCore.v s ⟨0,(((10^200)^4*10^150) + 10^200),0,5⟩) (BoundCore.v
      s ⟨0,(((10^200)^4*10^160) + 10^225),0,1⟩) (by
        exact BoundCore.R_mul s true (block s) (3 * fuel s + 1 + 1) ⟨0,(((10^200)^4*10^150)),0,1⟩ ⟨0,(10^200),0,5⟩
          (BoundCore.R_of_eq true (s.B (((10^200)^4*10^150))) (BoundCore.v s ⟨0,(((10^200)^4*10^150)),0,1⟩)
          (BoundCore.v_B s (((10^200)^4*10^150)))) (BoundCore.R_add s true (3 * fuel s + 1) 1 ⟨0,(10^200),0,4⟩
          4 1 (BoundCore.R_add s true (3 * fuel s) 1 ⟨0,(10^200),0,3⟩ 3 1 (by
            exact BoundCore.R_mul s true 3 (fuel s) ⟨0,0,0,3⟩ ⟨0,(10^200),0,1⟩ (BoundCore.R_of_eq true
              3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (BoundCore.R_of_eq true (s.B (10 ^ 200))
              (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.v_B s (10^200)))) (BoundCore.R_trans true 1
          (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
          s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^200),0,1⟩
          (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^200),0,1⟩)
          (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
          s ⟨0,0,0,1⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel)))))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^4*10^150)
      + 10^200),0,5⟩ ⟨0,(((10^200)^4*10^160) + 10^225),0,1⟩ (by decide +kernel))))) (BoundCore.R_trans
      true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^4*10^160) + 10^225),0,1⟩) (BoundCore.R_of_eq
      true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩
      ⟨0,(((10^200)^4*10^160) + 10^225),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
      s ⟨0,(((10^200)^4*10^160) + 10^225),0,6⟩ ⟨0,(((10^200)^5*10^100)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq
      false (s.B (((10^200)^5*10^100))) (BoundCore.v s ⟨0,(((10^200)^5*10^100)),0,1⟩) (BoundCore.v_B s
      (((10^200)^5*10^100))))))

private theorem guess_key :
    A.data.key.Easy (width s) (A.codec n).src 0 (fun g => g.1.1) :=
  (Codec.Easy.id (A.codec n)).fst.fst

private theorem guess_packet (i : Slots n) :
    A.packetCodec.Easy (width s) (A.codec n).src 0 (fun g => g.1.2 i) :=
  (Codec.Easy.id (A.codec n)).fst.snd.apply i

private theorem guess_row (i : Fin (block s)) :
    A.data.row.option.Easy (width s) (A.codec n).src 0 (fun g => g.2 i) :=
  (Codec.Easy.id (A.codec n)).snd.apply i

private theorem lab_easy :
    (Codec.word (Terminals n)).Easy (width s) (A.codec n).src 0 (A.lab n) :=
  fun t => A.word_easy (A.guess_key n) (A.guess_packet n ((terminal n).symm t).1)
    ((terminal n).symm t).2

/-! ## Canonical formatting -/

private theorem test_sorted :
    Test (width s) (A.codec n).src (s.B (((10^200)^4*10^180)))
      (fun g => A.Sorted (A.job n g)) := by
  let z : Signed (amountFuel s) := ⟨0, Nat.zero_le _⟩
  have nonzero := Test.all fun i => ((A.guess_packet n i).snd.eq_const z).not
  have inc := Test.all fun i => Test.all fun j =>
    (Test.const (k := 0) (i < j)).imp
      ((A.guess_packet n i).fst.order_lt (A.guess_packet n j).fst)
  refine ((nonzero.and inc).mono ?_).congr fun g => ?_
  · rw [Codec.len_signed]
    exact (Nat.le_trans (BoundCore.R_add s true (Nat.card (Slots n) * ((amountFuel s + 2) * (0 + 2) + 1 +
        1) + Nat.card (Slots n) * (Nat.card (Slots n) * (0 + (A.publicCodec.len + 3) * (0 + 0 + 3) + 1
        + 1) + 1)) 1 ⟨0,(2*((10^200)^4*10^160) + 10^210),0,10⟩ 10 1 (BoundCore.R_add s true (Nat.card
        (Slots n) * ((amountFuel s + 2) * (0 + 2) + 1 + 1)) (Nat.card (Slots n) * (Nat.card (Slots n)
        * (0 + (A.publicCodec.len + 3) * (0 + 0 + 3) + 1 + 1) + 1)) ⟨0,(2*((10^200)^4*10^160) + 10^210),0,1⟩
        1 9 (BoundCore.R_trans true (Nat.card (Slots n) * ((amountFuel s + 2) * (0 + 2) + 1 + 1)) (BoundCore.v
        s ⟨0,(((10^200)^4*10^160) + 10^220),0,6⟩) (BoundCore.v s ⟨0,(2*((10^200)^4*10^160) + 10^210),0,1⟩)
        (by
          exact BoundCore.R_mul s true (Nat.card (Slots n)) ((amountFuel s + 2) * (0 + 2) + 1 + 1) ⟨0,(((10^200)^4*10^160)),0,1⟩
            ⟨0,(10^220),0,6⟩ (BoundCore.R_trans true (Nat.card (Slots n)) (packetLimit s) (BoundCore.v
            s ⟨0,(((10^200)^4*10^160)),0,1⟩) (slots_card n) (BoundCore.R_of_eq true (s.B (((10^200)^4*10^160)))
            (BoundCore.v s ⟨0,(((10^200)^4*10^160)),0,1⟩) (BoundCore.v_B s (((10^200)^4*10^160))))) (BoundCore.R_add
            s true ((amountFuel s + 2) * (0 + 2) + 1) 1 ⟨0,(10^220),0,5⟩ 5 1 (BoundCore.R_add s true ((amountFuel
            s + 2) * (0 + 2)) 1 ⟨0,(10^220),0,4⟩ 4 1 (by
              exact BoundCore.R_mul s true (amountFuel s + 2) (0 + 2) ⟨0,(10^220),0,2⟩ ⟨0,0,0,2⟩ (BoundCore.R_add
                s true (amountFuel s) 2 ⟨0,(10^220),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 220))
                (BoundCore.v s ⟨0,(10^220),0,1⟩) (BoundCore.v_B s (10^220))) (BoundCore.R_trans true 2
                (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,(10^220),0,1⟩) (BoundCore.R_of_eq true 2 (BoundCore.v
                s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,(10^220),0,1⟩
                (by decide +kernel))))) (BoundCore.R_add s true 0 2 ⟨0,0,0,0⟩ 0 2 (BoundCore.R_of_eq true
                0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 2 (BoundCore.v
                s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
            (BoundCore.v s ⟨0,(10^220),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
            s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^220),0,1⟩ (by decide +kernel)))))
            (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^220),0,1⟩) (BoundCore.R_of_eq
            true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
            s ⟨0,0,0,1⟩ ⟨0,(10^220),0,1⟩ (by decide +kernel)))))) (Nat.le_of_lt (BoundCore.lt_of_dom s
        ⟨0,(((10^200)^4*10^160) + 10^220),0,6⟩ ⟨0,(2*((10^200)^4*10^160) + 10^210),0,1⟩ (by decide +kernel))))
        (by
          exact BoundCore.R_mul s true (Nat.card (Slots n)) (Nat.card (Slots n) * (0 + (A.publicCodec.len
            + 3) * (0 + 0 + 3) + 1 + 1) + 1) ⟨0,(((10^200)^4*10^160)),0,1⟩ ⟨0,(((10^200)^4*10^160) + 10^210),0,9⟩
            (BoundCore.R_trans true (Nat.card (Slots n)) (packetLimit s) (BoundCore.v s ⟨0,(((10^200)^4*10^160)),0,1⟩)
            (slots_card n) (BoundCore.R_of_eq true (s.B (((10^200)^4*10^160))) (BoundCore.v s ⟨0,(((10^200)^4*10^160)),0,1⟩)
            (BoundCore.v_B s (((10^200)^4*10^160))))) (BoundCore.R_add s true (Nat.card (Slots n) * (0
            + (A.publicCodec.len + 3) * (0 + 0 + 3) + 1 + 1)) 1 ⟨0,(((10^200)^4*10^160) + 10^210),0,8⟩
            8 1 (by
              exact BoundCore.R_mul s true (Nat.card (Slots n)) (0 + (A.publicCodec.len + 3) * (0 + 0
                + 3) + 1 + 1) ⟨0,(((10^200)^4*10^160)),0,1⟩ ⟨0,(10^210),0,8⟩ (BoundCore.R_trans true (Nat.card
                (Slots n)) (packetLimit s) (BoundCore.v s ⟨0,(((10^200)^4*10^160)),0,1⟩) (slots_card n)
                (BoundCore.R_of_eq true (s.B (((10^200)^4*10^160))) (BoundCore.v s ⟨0,(((10^200)^4*10^160)),0,1⟩)
                (BoundCore.v_B s (((10^200)^4*10^160))))) (BoundCore.R_add s true (0 + (A.publicCodec.len
                + 3) * (0 + 0 + 3) + 1) 1 ⟨0,(10^210),0,7⟩ 7 1 (BoundCore.R_add s true (0 + (A.publicCodec.len
                + 3) * (0 + 0 + 3)) 1 ⟨0,(10^210),0,6⟩ 6 1 (BoundCore.R_add s true 0 ((A.publicCodec.len
                + 3) * (0 + 0 + 3)) ⟨0,(10^210),0,0⟩ 0 6 (BoundCore.R_trans true 0 (BoundCore.v s ⟨0,0,0,0⟩)
                (BoundCore.v s ⟨0,(10^210),0,0⟩) (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit
                s 0)) (BoundCore.le_of_zeros s ⟨0,0,0,0⟩ ⟨0,(10^210),0,0⟩)) (by
                  exact BoundCore.R_mul s true (A.publicCodec.len + 3) (0 + 0 + 3) ⟨0,(10^210),0,2⟩ ⟨0,0,0,3⟩
                    (BoundCore.R_add s true A.publicCodec.len 3 ⟨0,(10^210),0,1⟩ 1 1 (BoundCore.R_trans
                    true A.publicCodec.len (s.B (10 ^ 210)) (BoundCore.v s ⟨0,(10^210),0,1⟩) (public_fast
                    A).len_le (BoundCore.R_of_eq true (s.B (10 ^ 210)) (BoundCore.v s ⟨0,(10^210),0,1⟩)
                    (BoundCore.v_B s (10^210)))) (BoundCore.R_trans true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v
                    s ⟨0,(10^210),0,1⟩) (BoundCore.R_of_eq true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit
                    s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,3⟩ ⟨0,(10^210),0,1⟩ (by decide +kernel)))))
                    (BoundCore.R_add s true (0 + 0) 3 ⟨0,0,0,0⟩ 0 3 (BoundCore.R_add s true 0 0 ⟨0,0,0,0⟩
                    0 0 (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq
                    true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0))) (BoundCore.R_of_eq true 3
                    (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3))))) (BoundCore.R_trans true 1 (BoundCore.v
                s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^210),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s
                ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^210),0,1⟩
                (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v
                s ⟨0,(10^210),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
                s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^210),0,1⟩ (by decide +kernel))))))
            (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^4*10^160)
            + 10^210),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1))
            (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(((10^200)^4*10^160) + 10^210),0,1⟩ (by decide +kernel)))))))
        (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(2*((10^200)^4*10^160) +
        10^210),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt
        (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(2*((10^200)^4*10^160) + 10^210),0,1⟩ (by decide +kernel)))))
        (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(2*((10^200)^4*10^160) + 10^210),0,11⟩ ⟨0,(((10^200)^4*10^180)),0,1⟩
        (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^4*10^180))) (BoundCore.v s ⟨0,(((10^200)^4*10^180)),0,1⟩)
        (BoundCore.v_B s (((10^200)^4*10^180))))))
  · simp only [z, Subtype.ext_iff]; rfl

private theorem test_ordered :
    Test (width s) (A.codec n).src (s.B (((10^200)^4*10^180))) (fun g => A.Ordered g.2) := by
  refine (Test.all fun i => Test.all fun j =>
    (Test.const (k := 0) (i ≤ j)).imp
      ((A.guess_row n i).order_le (A.guess_row n j))).mono ?_
  rw [Nat.card_fin, Codec.len_option]
  exact (Nat.le_trans (by
        exact BoundCore.R_mul s true (block s) (block s * (0 + ((1 + A.data.row.len + 3) * (0 + 0 + 3)
          + 1) + 1 + 1) + 1) ⟨0,(((10^200)^4*10^150)),0,1⟩ ⟨0,(((10^200)^4*10^150) + 10^200),0,13⟩ (BoundCore.R_of_eq
          true (s.B (((10^200)^4*10^150))) (BoundCore.v s ⟨0,(((10^200)^4*10^150)),0,1⟩) (BoundCore.v_B
          s (((10^200)^4*10^150)))) (BoundCore.R_add s true (block s * (0 + ((1 + A.data.row.len + 3)
          * (0 + 0 + 3) + 1) + 1 + 1)) 1 ⟨0,(((10^200)^4*10^150) + 10^200),0,12⟩ 12 1 (by
            exact BoundCore.R_mul s true (block s) (0 + ((1 + A.data.row.len + 3) * (0 + 0 + 3) + 1) +
              1 + 1) ⟨0,(((10^200)^4*10^150)),0,1⟩ ⟨0,(10^200),0,12⟩ (BoundCore.R_of_eq true (s.B (((10^200)^4*10^150)))
              (BoundCore.v s ⟨0,(((10^200)^4*10^150)),0,1⟩) (BoundCore.v_B s (((10^200)^4*10^150)))) (BoundCore.R_add
              s true (0 + ((1 + A.data.row.len + 3) * (0 + 0 + 3) + 1) + 1) 1 ⟨0,(10^200),0,11⟩ 11 1 (BoundCore.R_add
              s true (0 + ((1 + A.data.row.len + 3) * (0 + 0 + 3) + 1)) 1 ⟨0,(10^200),0,10⟩ 10 1 (BoundCore.R_add
              s true 0 ((1 + A.data.row.len + 3) * (0 + 0 + 3) + 1) ⟨0,(10^200),0,0⟩ 0 10 (BoundCore.R_trans
              true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v s ⟨0,(10^200),0,0⟩) (BoundCore.R_of_eq true
              0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s ⟨0,0,0,0⟩ ⟨0,(10^200),0,0⟩))
              (BoundCore.R_add s true ((1 + A.data.row.len + 3) * (0 + 0 + 3)) 1 ⟨0,(10^200),0,9⟩ 9 1
              (by
                exact BoundCore.R_mul s true (1 + A.data.row.len + 3) (0 + 0 + 3) ⟨0,(10^200),0,3⟩ ⟨0,0,0,3⟩
                  (BoundCore.R_add s true (1 + A.data.row.len) 3 ⟨0,(10^200),0,2⟩ 2 1 (BoundCore.R_add
                  s true 1 A.data.row.len ⟨0,(10^200),0,1⟩ 1 1 (BoundCore.R_trans true 1 (BoundCore.v
                  s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
                  s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^200),0,1⟩
                  (by decide +kernel)))) (BoundCore.R_trans true A.data.row.len (fuel s) (BoundCore.v
                  s ⟨0,(10^200),0,1⟩) A.data.row_fast.len_le (BoundCore.R_of_eq true (s.B (10 ^ 200))
                  (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.v_B s (10^200))))) (BoundCore.R_trans true
                  3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.R_of_eq true
                  3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom
                  s ⟨0,0,0,3⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel))))) (BoundCore.R_add s true (0 + 0)
                  3 ⟨0,0,0,0⟩ 0 3 (BoundCore.R_add s true 0 0 ⟨0,0,0,0⟩ 0 0 (BoundCore.R_of_eq true 0
                  (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 0 (BoundCore.v
                  s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0))) (BoundCore.R_of_eq true 3 (BoundCore.v s ⟨0,0,0,3⟩)
                  (BoundCore.v_lit s 3)))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v
              s ⟨0,(10^200),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
              s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel))))))
              (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.R_of_eq
              true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
              s ⟨0,0,0,1⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v
              s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩)
              (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel))))))
          (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^4*10^150) +
          10^200),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt
          (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(((10^200)^4*10^150) + 10^200),0,1⟩ (by decide +kernel))))))
      (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(2*((10^200)^4*10^150) + 10^200),0,13⟩ ⟨0,(((10^200)^4*10^180)),0,1⟩
      (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^4*10^180))) (BoundCore.v s ⟨0,(((10^200)^4*10^180)),0,1⟩)
      (BoundCore.v_B s (((10^200)^4*10^180))))))

private theorem test_pure :
    Test (width s) (A.codec n).src (s.B (((10^200)^4*10^180))) (fun g => A.Pure g.1.1 g.2) := by
  refine ((Test.all fun i =>
    (A.guess_row n i).isSome.test.imp
      ((A.data.key_easy.optionMap.comp (A.guess_row n i)).eq
        (A.guess_key n).some)).mono ?_).congr fun g => ?_
  · simp only [Nat.card_fin, Codec.len_option]
    exact (Nat.le_trans (by
          exact BoundCore.R_mul s true (block s) (0 + (1 + A.data.key.len) * ((1 + A.data.row.len) * 0
            + (fuel s + 1) + 0 + 2) + 1 + 1) ⟨0,(((10^200)^4*10^150)),0,1⟩ ⟨0,(2*10^200),0,8⟩ (BoundCore.R_of_eq
            true (s.B (((10^200)^4*10^150))) (BoundCore.v s ⟨0,(((10^200)^4*10^150)),0,1⟩) (BoundCore.v_B
            s (((10^200)^4*10^150)))) (BoundCore.R_add s true (0 + (1 + A.data.key.len) * ((1 + A.data.row.len)
            * 0 + (fuel s + 1) + 0 + 2) + 1) 1 ⟨0,(2*10^200),0,7⟩ 7 1 (BoundCore.R_add s true (0 + (1
            + A.data.key.len) * ((1 + A.data.row.len) * 0 + (fuel s + 1) + 0 + 2)) 1 ⟨0,(2*10^200),0,6⟩
            6 1 (BoundCore.R_add s true 0 ((1 + A.data.key.len) * ((1 + A.data.row.len) * 0 + (fuel s
            + 1) + 0 + 2)) ⟨0,(2*10^200),0,0⟩ 0 6 (BoundCore.R_trans true 0 (BoundCore.v s ⟨0,0,0,0⟩)
            (BoundCore.v s ⟨0,(2*10^200),0,0⟩) (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit
            s 0)) (BoundCore.le_of_zeros s ⟨0,0,0,0⟩ ⟨0,(2*10^200),0,0⟩)) (by
              exact BoundCore.R_mul s true (1 + A.data.key.len) ((1 + A.data.row.len) * 0 + (fuel s +
                1) + 0 + 2) ⟨0,(10^200),0,2⟩ ⟨0,(10^200),0,3⟩ (BoundCore.R_add s true 1 A.data.key.len
                ⟨0,(10^200),0,1⟩ 1 1 (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v
                s ⟨0,(10^200),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
                s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel))))
                (BoundCore.R_trans true A.data.key.len (fuel s) (BoundCore.v s ⟨0,(10^200),0,1⟩) A.data.key_fast.len_le
                (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.v_B
                s (10^200))))) (BoundCore.R_add s true ((1 + A.data.row.len) * 0 + (fuel s + 1) + 0) 2
                ⟨0,(10^200),0,2⟩ 2 1 (BoundCore.R_add s true ((1 + A.data.row.len) * 0 + (fuel s + 1))
                0 ⟨0,(10^200),0,2⟩ 2 0 (BoundCore.R_add s true ((1 + A.data.row.len) * 0) (fuel s + 1)
                ⟨0,(10^200),0,0⟩ 0 2 (by
                  exact BoundCore.R_mul s true (1 + A.data.row.len) 0 ⟨0,(10^200),0,2⟩ ⟨0,0,0,0⟩ (BoundCore.R_add
                    s true 1 A.data.row.len ⟨0,(10^200),0,1⟩ 1 1 (BoundCore.R_trans true 1 (BoundCore.v
                    s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
                    s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩
                    ⟨0,(10^200),0,1⟩ (by decide +kernel)))) (BoundCore.R_trans true A.data.row.len (fuel
                    s) (BoundCore.v s ⟨0,(10^200),0,1⟩) A.data.row_fast.len_le (BoundCore.R_of_eq true
                    (s.B (10 ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.v_B s (10^200))))) (BoundCore.R_of_eq
                    true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0))) (BoundCore.R_add s true (fuel
                s) 1 ⟨0,(10^200),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩)
                (BoundCore.v_B s (10^200))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v
                s ⟨0,(10^200),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
                s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel))))))
                (BoundCore.R_trans true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v s ⟨0,(10^200),0,0⟩) (BoundCore.R_of_eq
                true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s ⟨0,0,0,0⟩
                ⟨0,(10^200),0,0⟩))) (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s
                ⟨0,(10^200),0,1⟩) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit
                s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel)))))))
            (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(2*10^200),0,1⟩) (BoundCore.R_of_eq
            true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
            s ⟨0,0,0,1⟩ ⟨0,(2*10^200),0,1⟩ (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v
            s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(2*10^200),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩)
            (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(2*10^200),0,1⟩ (by decide +kernel))))))
        (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^4*10^150) + 2*10^200),0,8⟩ ⟨0,(((10^200)^4*10^180)),0,1⟩
        (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^4*10^180))) (BoundCore.v s ⟨0,(((10^200)^4*10^180)),0,1⟩)
        (BoundCore.v_B s (((10^200)^4*10^180))))))
  · constructor
    · intro h r hr
      obtain ⟨i, hi⟩ := (mem_contents ..).mp hr
      simpa [hi] using h i
    · intro h i
      cases hi : g.2 i with
      | none => simp
      | some r => simpa using h r ((mem_contents ..).mpr ⟨i, hi⟩)

/-! ## Summary check

A zero test on one big collection of sparse emissions:
those from all rows minus those from all packets.
-/

private theorem emissions_row :
    A.publicCodec.Emits (width s) A.data.row.src (s.B (((10^200)^1*10^60))) A.publicRow := by
  have hextra : Codec.bool.option.Emits (width s) A.data.row.src (s.B (10^250))
      (fun r => extra 1 (A.exp r) (-A.exp r)) := by
    refine .dense ?_ ?_ ?_
    · rintro (_ | (_ | _))
      · exact .const _
      · exact (A.data.exp_easy.neg _ A.data.exp_small).mono (by exact (Nat.le_trans (by
            exact BoundCore.R_mul s true (fuel s + 2) (fuel s + 3) ⟨0,(10^200),0,2⟩ ⟨0,(10^200),0,2⟩ (BoundCore.R_add
              s true (fuel s) 2 ⟨0,(10^200),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v
              s ⟨0,(10^200),0,1⟩) (BoundCore.v_B s (10^200))) (BoundCore.R_trans true 2 (BoundCore.v s
              ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩)
              (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel)))))
              (BoundCore.R_add s true (fuel s) 3 ⟨0,(10^200),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B (10
              ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.v_B s (10^200))) (BoundCore.R_trans
              true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.R_of_eq true
              3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s
              ⟨0,0,0,3⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
          s ⟨0,(2*10^200),0,4⟩ ⟨0,(10^250),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10
          ^ 250)) (BoundCore.v s ⟨0,(10^250),0,1⟩) (BoundCore.v_B s (10^250))))))
      · exact A.data.exp_easy.mono (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.v_B
          s (10^200))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^200),0,1⟩ ⟨0,(10^250),0,1⟩
          (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 250)) (BoundCore.v s ⟨0,(10^250),0,1⟩)
          (BoundCore.v_B s (10^250))))))
    · rintro r (_ | (_ | _))
      · exact Nat.one_le_pow _ _ (by decide)
      · rw [extra, Int.natAbs_neg]; exact (Nat.le_trans (BoundCore.R_trans true (A.exp r).natAbs (2 ^ fuel s) (Nat.pow 2 (BoundCore.v s ⟨0,(10^200),0,1⟩))
          (A.data.exp_small r) (by
            exact BoundCore.L_pow s true 2 (fuel s) ⟨0,0,0,1⟩ ⟨0,(10^200),0,1⟩ (BoundCore.L_lit_hi s 2
              1 (by decide +kernel)) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩)
              (BoundCore.v_B s (10^200))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom
          s ⟨0,(10^200),0,1⟩ ⟨0,(10^250),0,1⟩ (by decide +kernel)))) (by
            exact BoundCore.L_pow s false 2 (s.B (10 ^ 250)) ⟨0,0,0,1⟩ ⟨0,(10^250),0,1⟩ (BoundCore.L_lit_lo
              s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (10 ^ 250)) (BoundCore.v s ⟨0,(10^250),0,1⟩)
              (BoundCore.v_B s (10^250))))))
      · rw [extra]; exact (Nat.le_trans (BoundCore.R_trans true (A.exp r).natAbs (2 ^ fuel s) (Nat.pow 2 (BoundCore.v s ⟨0,(10^200),0,1⟩))
          (A.data.exp_small r) (by
            exact BoundCore.L_pow s true 2 (fuel s) ⟨0,0,0,1⟩ ⟨0,(10^200),0,1⟩ (BoundCore.L_lit_hi s 2
              1 (by decide +kernel)) (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩)
              (BoundCore.v_B s (10^200))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom
          s ⟨0,(10^200),0,1⟩ ⟨0,(10^250),0,1⟩ (by decide +kernel)))) (by
            exact BoundCore.L_pow s false 2 (s.B (10 ^ 250)) ⟨0,0,0,1⟩ ⟨0,(10^250),0,1⟩ (BoundCore.L_lit_lo
              s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (10 ^ 250)) (BoundCore.v s ⟨0,(10^250),0,1⟩)
              (BoundCore.v_B s (10^250))))))
    · rw [Fintype.card_option, Fintype.card_bool]
      exact (Nat.le_trans (BoundCore.R_add s true 2 1 ⟨0,0,0,2⟩ 2 1 (BoundCore.R_of_eq true 2 (BoundCore.v s
          ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
          s 1))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,3⟩ ⟨0,(10^250),0,1⟩ (by decide +kernel)))
          (BoundCore.R_of_eq false (s.B (10 ^ 250)) (BoundCore.v s ⟨0,(10^250),0,1⟩) (BoundCore.v_B s
          (10^250)))))
  exact (A.data.charge_emits.sumElim hextra).mono (by exact (Nat.le_trans (BoundCore.R_add s true (fuel s) (s.B (10 ^ 250)) ⟨0,(10^250),0,1⟩ 1 1 (BoundCore.R_trans
      true (fuel s) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.v s ⟨0,(10^250),0,1⟩) (BoundCore.R_of_eq
      true (s.B (10 ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.v_B s (10^200))) (Nat.le_of_lt
      (BoundCore.lt_of_dom s ⟨0,(10^200),0,1⟩ ⟨0,(10^250),0,1⟩ (by decide +kernel)))) (BoundCore.R_of_eq
      true (s.B (10 ^ 250)) (BoundCore.v s ⟨0,(10^250),0,1⟩) (BoundCore.v_B s (10^250)))) (Nat.le_trans
      (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^250),0,2⟩ ⟨0,(((10^200)^1*10^60)),0,1⟩ (by decide +kernel)))
      (BoundCore.R_of_eq false (s.B (((10^200)^1*10^60))) (BoundCore.v s ⟨0,(((10^200)^1*10^60)),0,1⟩)
      (BoundCore.v_B s (((10^200)^1*10^60)))))))

private theorem emissions_guessed :
    A.publicCodec.Emits (width s) (A.codec n).src (s.B (((10^200)^4*10^180)))
      (fun g => A.publicSum (contents g.2)) := by
  simp_rw [publicSum, total_contents]
  refine (Codec.Emits.sum fun i => A.emissions_row.optionElim.comp (A.guess_row n i)).mono ?_
  rw [Fintype.card_fin, Nat.mul_zero]
  exact (Nat.le_trans (by
        exact BoundCore.R_mul s true (block s) (0 + (s.B (((10^200)^1*10^60)) + 1)) ⟨0,(((10^200)^4*10^150)),0,1⟩
          ⟨0,(((10^200)^1*10^60)),0,2⟩ (BoundCore.R_of_eq true (s.B (((10^200)^4*10^150))) (BoundCore.v
          s ⟨0,(((10^200)^4*10^150)),0,1⟩) (BoundCore.v_B s (((10^200)^4*10^150)))) (BoundCore.R_add s
          true 0 (s.B (((10^200)^1*10^60)) + 1) ⟨0,(((10^200)^1*10^60)),0,0⟩ 0 2 (BoundCore.R_trans true
          0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v s ⟨0,(((10^200)^1*10^60)),0,0⟩) (BoundCore.R_of_eq
          true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s ⟨0,0,0,0⟩ ⟨0,(((10^200)^1*10^60)),0,0⟩))
          (BoundCore.R_add s true (s.B (((10^200)^1*10^60))) 1 ⟨0,(((10^200)^1*10^60)),0,1⟩ 1 1 (BoundCore.R_of_eq
          true (s.B (((10^200)^1*10^60))) (BoundCore.v s ⟨0,(((10^200)^1*10^60)),0,1⟩) (BoundCore.v_B
          s (((10^200)^1*10^60)))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s
          ⟨0,(((10^200)^1*10^60)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
          s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(((10^200)^1*10^60)),0,1⟩ (by decide +kernel)))))))
      (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^4*10^150) + ((10^200)^1*10^60)),0,2⟩
      ⟨0,(((10^200)^4*10^180)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^4*10^180)))
      (BoundCore.v s ⟨0,(((10^200)^4*10^180)),0,1⟩) (BoundCore.v_B s (((10^200)^4*10^180))))))

theorem posting {σ : Type} {w : ℕ} {S : Signals σ} {p : σ → A.Packet}
    (hp : A.packetCodec.Easy w S (amountFuel s) p) :
    A.publicCodec.Emits w S (amountFuel s)
      (fun x => postAt (p x).1 (p x).2.val) :=
  .single hp.fst hp.snd.signed_val (fun _ => (p _).2.property) (s.B_pos _)

private theorem emissions_summary :
    A.publicCodec.Emits (width s) (A.codec n).src (s.B (((10^200)^4*10^180)))
      (fun g => A.summary (A.job n g)) := by
  refine (Codec.Emits.sum fun i => A.posting
    ((A.guess_packet n i).mono (Nat.zero_le _))).mono ?_
  rw [← Nat.card_eq_fintype_card]
  exact (Nat.le_trans (by
        exact BoundCore.R_mul s true (Nat.card (Slots n)) (amountFuel s) ⟨0,(((10^200)^4*10^160)),0,1⟩
          ⟨0,(10^220),0,1⟩ (BoundCore.R_trans true (Nat.card (Slots n)) (packetLimit s) (BoundCore.v s
          ⟨0,(((10^200)^4*10^160)),0,1⟩) (slots_card n) (BoundCore.R_of_eq true (s.B (((10^200)^4*10^160)))
          (BoundCore.v s ⟨0,(((10^200)^4*10^160)),0,1⟩) (BoundCore.v_B s (((10^200)^4*10^160))))) (BoundCore.R_of_eq
          true (s.B (10 ^ 220)) (BoundCore.v s ⟨0,(10^220),0,1⟩) (BoundCore.v_B s (10^220)))) (Nat.le_trans
      (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^4*10^160) + 10^220),0,1⟩ ⟨0,(((10^200)^4*10^180)),0,1⟩
      (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^4*10^180))) (BoundCore.v s ⟨0,(((10^200)^4*10^180)),0,1⟩)
      (BoundCore.v_B s (((10^200)^4*10^180))))))

private theorem test_pass :
    Test (width s) (A.codec n).src (s.B (((10^200)^5)))
      (fun g => A.Pass (A.job n g) g.2) := by
  have emissions := ((A.emissions_guessed n).add (A.emissions_summary n).neg).mono
    (k' := s.B (((10^200)^4*10^190))) (by exact (Nat.le_trans (BoundCore.R_add s true (s.B (((10^200)^4*10^180))) ((s.B (((10^200)^4*10^180)) +
        2) * (s.B (((10^200)^4*10^180)) + 3)) ⟨0,(2*((10^200)^4*10^180)),0,1⟩ 1 4 (BoundCore.R_trans true
        (s.B (((10^200)^4*10^180))) (BoundCore.v s ⟨0,(((10^200)^4*10^180)),0,1⟩) (BoundCore.v s ⟨0,(2*((10^200)^4*10^180)),0,1⟩)
        (BoundCore.R_of_eq true (s.B (((10^200)^4*10^180))) (BoundCore.v s ⟨0,(((10^200)^4*10^180)),0,1⟩)
        (BoundCore.v_B s (((10^200)^4*10^180)))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^4*10^180)),0,1⟩
        ⟨0,(2*((10^200)^4*10^180)),0,1⟩ (by decide +kernel)))) (by
          exact BoundCore.R_mul s true (s.B (((10^200)^4*10^180)) + 2) (s.B (((10^200)^4*10^180)) + 3)
            ⟨0,(((10^200)^4*10^180)),0,2⟩ ⟨0,(((10^200)^4*10^180)),0,2⟩ (BoundCore.R_add s true (s.B (((10^200)^4*10^180)))
            2 ⟨0,(((10^200)^4*10^180)),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B (((10^200)^4*10^180))) (BoundCore.v
            s ⟨0,(((10^200)^4*10^180)),0,1⟩) (BoundCore.v_B s (((10^200)^4*10^180)))) (BoundCore.R_trans
            true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,(((10^200)^4*10^180)),0,1⟩) (BoundCore.R_of_eq
            true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom
            s ⟨0,0,0,2⟩ ⟨0,(((10^200)^4*10^180)),0,1⟩ (by decide +kernel))))) (BoundCore.R_add s true
            (s.B (((10^200)^4*10^180))) 3 ⟨0,(((10^200)^4*10^180)),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B
            (((10^200)^4*10^180))) (BoundCore.v s ⟨0,(((10^200)^4*10^180)),0,1⟩) (BoundCore.v_B s (((10^200)^4*10^180))))
            (BoundCore.R_trans true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v s ⟨0,(((10^200)^4*10^180)),0,1⟩)
            (BoundCore.R_of_eq true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom
            s ⟨0,0,0,3⟩ ⟨0,(((10^200)^4*10^180)),0,1⟩ (by decide +kernel))))))) (Nat.le_trans (Nat.le_of_lt
        (BoundCore.lt_of_dom s ⟨0,(2*((10^200)^4*10^180)),0,5⟩ ⟨0,(((10^200)^4*10^190)),0,1⟩ (by decide +kernel)))
        (BoundCore.R_of_eq false (s.B (((10^200)^4*10^190))) (BoundCore.v s ⟨0,(((10^200)^4*10^190)),0,1⟩)
        (BoundCore.v_B s (((10^200)^4*10^190)))))))
  refine ((A.test_sorted n).and ((A.test_ordered n).and ((A.test_pure n).and
    (emissions.test_zero.congr fun _ => sub_eq_zero)))).mono ?_
  exact (Nat.le_trans (BoundCore.R_add s true (s.B (((10^200)^4*10^180)) + (s.B (((10^200)^4*10^180)) +
      (s.B (((10^200)^4*10^180)) + Codec.Emits.zeroCost A.publicCodec.len (s.B (((10^200)^4*10^190)))
      + 1) + 1)) 1 ⟨0,(5*((10^200)^4*10^190) + 10^210),0,54⟩ 54 1 (BoundCore.R_add s true (s.B (((10^200)^4*10^180)))
      (s.B (((10^200)^4*10^180)) + (s.B (((10^200)^4*10^180)) + Codec.Emits.zeroCost A.publicCodec.len
      (s.B (((10^200)^4*10^190))) + 1) + 1) ⟨0,(5*((10^200)^4*10^190) + 10^210),0,1⟩ 1 53 (BoundCore.R_trans
      true (s.B (((10^200)^4*10^180))) (BoundCore.v s ⟨0,(((10^200)^4*10^180)),0,1⟩) (BoundCore.v s ⟨0,(5*((10^200)^4*10^190)
      + 10^210),0,1⟩) (BoundCore.R_of_eq true (s.B (((10^200)^4*10^180))) (BoundCore.v s ⟨0,(((10^200)^4*10^180)),0,1⟩)
      (BoundCore.v_B s (((10^200)^4*10^180)))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^4*10^180)),0,1⟩
      ⟨0,(5*((10^200)^4*10^190) + 10^210),0,1⟩ (by decide +kernel)))) (BoundCore.R_add s true (s.B (((10^200)^4*10^180))
      + (s.B (((10^200)^4*10^180)) + Codec.Emits.zeroCost A.publicCodec.len (s.B (((10^200)^4*10^190)))
      + 1)) 1 ⟨0,(5*((10^200)^4*10^190) + 10^210),0,52⟩ 52 1 (BoundCore.R_add s true (s.B (((10^200)^4*10^180)))
      (s.B (((10^200)^4*10^180)) + Codec.Emits.zeroCost A.publicCodec.len (s.B (((10^200)^4*10^190)))
      + 1) ⟨0,(5*((10^200)^4*10^190) + 10^210),0,1⟩ 1 51 (BoundCore.R_trans true (s.B (((10^200)^4*10^180)))
      (BoundCore.v s ⟨0,(((10^200)^4*10^180)),0,1⟩) (BoundCore.v s ⟨0,(5*((10^200)^4*10^190) + 10^210),0,1⟩)
      (BoundCore.R_of_eq true (s.B (((10^200)^4*10^180))) (BoundCore.v s ⟨0,(((10^200)^4*10^180)),0,1⟩)
      (BoundCore.v_B s (((10^200)^4*10^180)))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^4*10^180)),0,1⟩
      ⟨0,(5*((10^200)^4*10^190) + 10^210),0,1⟩ (by decide +kernel)))) (BoundCore.R_add s true (s.B (((10^200)^4*10^180))
      + Codec.Emits.zeroCost A.publicCodec.len (s.B (((10^200)^4*10^190)))) 1 ⟨0,(5*((10^200)^4*10^190)
      + 10^210),0,50⟩ 50 1 (BoundCore.R_add s true (s.B (((10^200)^4*10^180))) (Codec.Emits.zeroCost A.publicCodec.len
      (s.B (((10^200)^4*10^190)))) ⟨0,(5*((10^200)^4*10^190) + 10^210),0,1⟩ 1 49 (BoundCore.R_trans true
      (s.B (((10^200)^4*10^180))) (BoundCore.v s ⟨0,(((10^200)^4*10^180)),0,1⟩) (BoundCore.v s ⟨0,(5*((10^200)^4*10^190)
      + 10^210),0,1⟩) (BoundCore.R_of_eq true (s.B (((10^200)^4*10^180))) (BoundCore.v s ⟨0,(((10^200)^4*10^180)),0,1⟩)
      (BoundCore.v_B s (((10^200)^4*10^180)))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^4*10^180)),0,1⟩
      ⟨0,(5*((10^200)^4*10^190) + 10^210),0,1⟩ (by decide +kernel)))) (by
        exact BoundCore.R_mul s true (s.B (((10^200)^4*10^190))) ((s.B (((10^200)^4*10^190)) + s.B (((10^200)^4*10^190))
          + 2) * (Codec.Emits.evalCost A.publicCodec.len (s.B (((10^200)^4*10^190))) (s.B (((10^200)^4*10^190)))
          + 2) + 1) ⟨0,(((10^200)^4*10^190)),0,1⟩ ⟨0,(4*((10^200)^4*10^190) + 10^210),0,49⟩ (BoundCore.R_of_eq
          true (s.B (((10^200)^4*10^190))) (BoundCore.v s ⟨0,(((10^200)^4*10^190)),0,1⟩) (BoundCore.v_B
          s (((10^200)^4*10^190)))) (BoundCore.R_add s true ((s.B (((10^200)^4*10^190)) + s.B (((10^200)^4*10^190))
          + 2) * (Codec.Emits.evalCost A.publicCodec.len (s.B (((10^200)^4*10^190))) (s.B (((10^200)^4*10^190)))
          + 2)) 1 ⟨0,(4*((10^200)^4*10^190) + 10^210),0,48⟩ 48 1 (by
            exact BoundCore.R_mul s true (s.B (((10^200)^4*10^190)) + s.B (((10^200)^4*10^190)) + 2) (Codec.Emits.evalCost
              A.publicCodec.len (s.B (((10^200)^4*10^190))) (s.B (((10^200)^4*10^190))) + 2) ⟨0,(((10^200)^4*10^190)),0,3⟩
              ⟨0,(3*((10^200)^4*10^190) + 10^210),0,16⟩ (BoundCore.R_add s true (s.B (((10^200)^4*10^190))
              + s.B (((10^200)^4*10^190))) 2 ⟨0,(((10^200)^4*10^190)),0,2⟩ 2 1 (BoundCore.R_add s true
              (s.B (((10^200)^4*10^190))) (s.B (((10^200)^4*10^190))) ⟨0,(((10^200)^4*10^190)),0,1⟩ 1
              1 (BoundCore.R_of_eq true (s.B (((10^200)^4*10^190))) (BoundCore.v s ⟨0,(((10^200)^4*10^190)),0,1⟩)
              (BoundCore.v_B s (((10^200)^4*10^190)))) (BoundCore.R_of_eq true (s.B (((10^200)^4*10^190)))
              (BoundCore.v s ⟨0,(((10^200)^4*10^190)),0,1⟩) (BoundCore.v_B s (((10^200)^4*10^190)))))
              (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,(((10^200)^4*10^190)),0,1⟩)
              (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt
              (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,(((10^200)^4*10^190)),0,1⟩ (by decide +kernel))))) (BoundCore.R_add
              s true (Codec.Emits.evalCost A.publicCodec.len (s.B (((10^200)^4*10^190))) (s.B (((10^200)^4*10^190))))
              2 ⟨0,(3*((10^200)^4*10^190) + 10^210),0,15⟩ 15 1 (by
                exact BoundCore.R_mul s true (s.B (((10^200)^4*10^190))) ((s.B (((10^200)^4*10^190)) +
                  s.B (((10^200)^4*10^190)) + 2) * (A.publicCodec.len * (s.B (((10^200)^4*10^190)) + s.B
                  (((10^200)^4*10^190)) + 2) + s.B (((10^200)^4*10^190)) + 3)) ⟨0,(((10^200)^4*10^190)),0,1⟩
                  ⟨0,(2*((10^200)^4*10^190) + 10^210),0,15⟩ (BoundCore.R_of_eq true (s.B (((10^200)^4*10^190)))
                  (BoundCore.v s ⟨0,(((10^200)^4*10^190)),0,1⟩) (BoundCore.v_B s (((10^200)^4*10^190))))
                  (by
                    exact BoundCore.R_mul s true (s.B (((10^200)^4*10^190)) + s.B (((10^200)^4*10^190))
                      + 2) (A.publicCodec.len * (s.B (((10^200)^4*10^190)) + s.B (((10^200)^4*10^190))
                      + 2) + s.B (((10^200)^4*10^190)) + 3) ⟨0,(((10^200)^4*10^190)),0,3⟩ ⟨0,(((10^200)^4*10^190)
                      + 10^210),0,5⟩ (BoundCore.R_add s true (s.B (((10^200)^4*10^190)) + s.B (((10^200)^4*10^190)))
                      2 ⟨0,(((10^200)^4*10^190)),0,2⟩ 2 1 (BoundCore.R_add s true (s.B (((10^200)^4*10^190)))
                      (s.B (((10^200)^4*10^190))) ⟨0,(((10^200)^4*10^190)),0,1⟩ 1 1 (BoundCore.R_of_eq
                      true (s.B (((10^200)^4*10^190))) (BoundCore.v s ⟨0,(((10^200)^4*10^190)),0,1⟩) (BoundCore.v_B
                      s (((10^200)^4*10^190)))) (BoundCore.R_of_eq true (s.B (((10^200)^4*10^190))) (BoundCore.v
                      s ⟨0,(((10^200)^4*10^190)),0,1⟩) (BoundCore.v_B s (((10^200)^4*10^190))))) (BoundCore.R_trans
                      true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,(((10^200)^4*10^190)),0,1⟩) (BoundCore.R_of_eq
                      true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom
                      s ⟨0,0,0,2⟩ ⟨0,(((10^200)^4*10^190)),0,1⟩ (by decide +kernel))))) (BoundCore.R_add
                      s true (A.publicCodec.len * (s.B (((10^200)^4*10^190)) + s.B (((10^200)^4*10^190))
                      + 2) + s.B (((10^200)^4*10^190))) 3 ⟨0,(((10^200)^4*10^190) + 10^210),0,4⟩ 4 1 (BoundCore.R_add
                      s true (A.publicCodec.len * (s.B (((10^200)^4*10^190)) + s.B (((10^200)^4*10^190))
                      + 2)) (s.B (((10^200)^4*10^190))) ⟨0,(((10^200)^4*10^190) + 10^210),0,3⟩ 3 1 (by
                        exact BoundCore.R_mul s true A.publicCodec.len (s.B (((10^200)^4*10^190)) + s.B
                          (((10^200)^4*10^190)) + 2) ⟨0,(10^210),0,1⟩ ⟨0,(((10^200)^4*10^190)),0,3⟩ (BoundCore.R_trans
                          true A.publicCodec.len (s.B (10 ^ 210)) (BoundCore.v s ⟨0,(10^210),0,1⟩) (public_fast
                          A).len_le (BoundCore.R_of_eq true (s.B (10 ^ 210)) (BoundCore.v s ⟨0,(10^210),0,1⟩)
                          (BoundCore.v_B s (10^210)))) (BoundCore.R_add s true (s.B (((10^200)^4*10^190))
                          + s.B (((10^200)^4*10^190))) 2 ⟨0,(((10^200)^4*10^190)),0,2⟩ 2 1 (BoundCore.R_add
                          s true (s.B (((10^200)^4*10^190))) (s.B (((10^200)^4*10^190))) ⟨0,(((10^200)^4*10^190)),0,1⟩
                          1 1 (BoundCore.R_of_eq true (s.B (((10^200)^4*10^190))) (BoundCore.v s ⟨0,(((10^200)^4*10^190)),0,1⟩)
                          (BoundCore.v_B s (((10^200)^4*10^190)))) (BoundCore.R_of_eq true (s.B (((10^200)^4*10^190)))
                          (BoundCore.v s ⟨0,(((10^200)^4*10^190)),0,1⟩) (BoundCore.v_B s (((10^200)^4*10^190)))))
                          (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,(((10^200)^4*10^190)),0,1⟩)
                          (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt
                          (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,(((10^200)^4*10^190)),0,1⟩ (by decide +kernel))))))
                      (BoundCore.R_trans true (s.B (((10^200)^4*10^190))) (BoundCore.v s ⟨0,(((10^200)^4*10^190)),0,1⟩)
                      (BoundCore.v s ⟨0,(((10^200)^4*10^190) + 10^210),0,1⟩) (BoundCore.R_of_eq true (s.B
                      (((10^200)^4*10^190))) (BoundCore.v s ⟨0,(((10^200)^4*10^190)),0,1⟩) (BoundCore.v_B
                      s (((10^200)^4*10^190)))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^4*10^190)),0,1⟩
                      ⟨0,(((10^200)^4*10^190) + 10^210),0,1⟩ (by decide +kernel))))) (BoundCore.R_trans
                      true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v s ⟨0,(((10^200)^4*10^190) + 10^210),0,1⟩)
                      (BoundCore.R_of_eq true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (Nat.le_of_lt
                      (BoundCore.lt_of_dom s ⟨0,0,0,3⟩ ⟨0,(((10^200)^4*10^190) + 10^210),0,1⟩ (by decide +kernel)))))))
              (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,(3*((10^200)^4*10^190)
              + 10^210),0,1⟩) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2))
              (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,(3*((10^200)^4*10^190) + 10^210),0,1⟩
              (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v
          s ⟨0,(4*((10^200)^4*10^190) + 10^210),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩)
          (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(4*((10^200)^4*10^190)
          + 10^210),0,1⟩ (by decide +kernel))))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
      (BoundCore.v s ⟨0,(5*((10^200)^4*10^190) + 10^210),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
      s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(5*((10^200)^4*10^190)
      + 10^210),0,1⟩ (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v
      s ⟨0,(5*((10^200)^4*10^190) + 10^210),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩)
      (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(5*((10^200)^4*10^190)
      + 10^210),0,1⟩ (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v
      s ⟨0,(5*((10^200)^4*10^190) + 10^210),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩)
      (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(5*((10^200)^4*10^190)
      + 10^210),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(5*((10^200)^4*10^190)
      + 10^210),0,55⟩ ⟨0,(((10^200)^5)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (((10^200)^5)))
      (BoundCore.v s ⟨0,(((10^200)^5)),0,1⟩) (BoundCore.v_B s (((10^200)^5))))))

/-! ## Grid compilation -/

private theorem wt_easy :
    Digits (width s) (A.codec n).src (s.B (((10^200)^5*10^100))) (A.wt n) := by
  unfold wt
  simp only [Soup.weights, prod_contents]
  refine (Digits.ite (A.test_pass n)
    (Digits.prod_sign _ (fun i _ => (A.data.weight_easy.optionElim 1).comp (A.guess_row n i)) ?_)
    (Digits.const (k := 0) 0)).mono ?_
  · intro i _ g
    cases g.2 i with
    | none => exact Nat.le_refl _
    | some r =>
      have := A.weight_bound r
      simpa [← Int.ofNat_le, Int.natCast_natAbs] using this
  · rw [Finset.card_univ, Fintype.card_fin, Nat.mul_zero]
    exact (Nat.le_trans (BoundCore.R_add s true (s.B (((10^200)^5)) + block s * (2 * (0 + (fuel s + 1) + 6))
        + 0) 1 ⟨0,(((10^200)^5)),0,2⟩ 2 1 (BoundCore.R_add s true (s.B (((10^200)^5)) + block s * (2 *
        (0 + (fuel s + 1) + 6))) 0 ⟨0,(((10^200)^5)),0,2⟩ 2 0 (BoundCore.R_add s true (s.B (((10^200)^5)))
        (block s * (2 * (0 + (fuel s + 1) + 6))) ⟨0,(((10^200)^5)),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B
        (((10^200)^5))) (BoundCore.v s ⟨0,(((10^200)^5)),0,1⟩) (BoundCore.v_B s (((10^200)^5)))) (BoundCore.R_trans
        true (block s * (2 * (0 + (fuel s + 1) + 6))) (BoundCore.v s ⟨0,(((10^200)^4*10^150) + 10^200),0,6⟩)
        (BoundCore.v s ⟨0,(((10^200)^5)),0,1⟩) (by
          exact BoundCore.R_mul s true (block s) (2 * (0 + (fuel s + 1) + 6)) ⟨0,(((10^200)^4*10^150)),0,1⟩
            ⟨0,(10^200),0,6⟩ (BoundCore.R_of_eq true (s.B (((10^200)^4*10^150))) (BoundCore.v s ⟨0,(((10^200)^4*10^150)),0,1⟩)
            (BoundCore.v_B s (((10^200)^4*10^150)))) (by
              exact BoundCore.R_mul s true 2 (0 + (fuel s + 1) + 6) ⟨0,0,0,2⟩ ⟨0,(10^200),0,3⟩ (BoundCore.R_of_eq
                true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (BoundCore.R_add s true (0 + (fuel
                s + 1)) 6 ⟨0,(10^200),0,2⟩ 2 1 (BoundCore.R_add s true 0 (fuel s + 1) ⟨0,(10^200),0,0⟩
                0 2 (BoundCore.R_trans true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v s ⟨0,(10^200),0,0⟩)
                (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros
                s ⟨0,0,0,0⟩ ⟨0,(10^200),0,0⟩)) (BoundCore.R_add s true (fuel s) 1 ⟨0,(10^200),0,1⟩ 1 1
                (BoundCore.R_of_eq true (s.B (10 ^ 200)) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.v_B
                s (10^200))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^200),0,1⟩)
                (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt
                (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel)))))) (BoundCore.R_trans
                true 6 (BoundCore.v s ⟨0,0,0,6⟩) (BoundCore.v s ⟨0,(10^200),0,1⟩) (BoundCore.R_of_eq true
                6 (BoundCore.v s ⟨0,0,0,6⟩) (BoundCore.v_lit s 6)) (Nat.le_of_lt (BoundCore.lt_of_dom
                s ⟨0,0,0,6⟩ ⟨0,(10^200),0,1⟩ (by decide +kernel))))))) (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,(((10^200)^4*10^150) + 10^200),0,6⟩ ⟨0,(((10^200)^5)),0,1⟩ (by decide +kernel))))) (BoundCore.R_trans
        true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v s ⟨0,(((10^200)^5)),0,0⟩) (BoundCore.R_of_eq true
        0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s ⟨0,0,0,0⟩ ⟨0,(((10^200)^5)),0,0⟩)))
        (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(((10^200)^5)),0,1⟩) (BoundCore.R_of_eq
        true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩
        ⟨0,(((10^200)^5)),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,(((10^200)^5)),0,3⟩ ⟨0,(((10^200)^5*10^100)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq
        false (s.B (((10^200)^5*10^100))) (BoundCore.v s ⟨0,(((10^200)^5*10^100)),0,1⟩) (BoundCore.v_B
        s (((10^200)^5*10^100))))))

private theorem wt_bound (g : A.Guess n) : |A.wt n g| ≤ 1 := by
  have small (m : Multiset A.Row) : |A.weights m| ≤ 1 := by
    induction m using Multiset.induction_on with
    | empty => simp [Soup.weights]
    | cons r m ih =>
      rw [Soup.weights, Multiset.map_cons, Multiset.prod_cons, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (A.weight_bound r)).trans ih
  unfold wt
  split
  · exact small _
  · simp

theorem sum_mask {I M : Type} [Fintype I] [AddCommMonoid M]
    (p : I → Prop) [DecidablePred p] (f : I → M) :
    ∑ i, (if p i then f i else 0) = ∑ᶠ i : {i // p i}, f i.val := by
  rw [finsum_eq_sum_of_fintype, ← Fintype.sum_subtype_add_sum_subtype p]
  rw [Finset.sum_eq_zero (fun i (_ : i ∈ (Finset.univ : Finset {i // ¬p i})) => ite_eq_right i.property), add_zero]
  exact Finset.sum_congr rfl fun i _ => ite_eq_left i.property

private theorem compiled_sum (j : A.Job) :
    (∑ᶠ g, if A.lab j.index g = A.bits j then A.wt j.index g else 0) =
      A.factor j := by
  let := Fintype.ofFinite (A.Field j.index)
  let := Fintype.ofFinite A.Vec
  rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type,
    Finset.sum_eq_single_of_mem (j.key, j.packets) (Finset.mem_univ _)]
  · simp only [lab, job, wt, ite_true]
    exact sum_mask (A.Pass j) _
  · rintro ⟨k, f⟩ _ h
    refine Finset.sum_eq_zero fun v _ => ite_eq_right ?_
    intro e
    obtain ⟨h₁, h₂⟩ := A.bits_inj _ (k := k) (f := f)
      (k' := j.key) (f' := j.packets) e
    exact h (Prod.ext h₁ h₂)

theorem slabs :
    ∃ S : (n : Index s) → Slab (terminals n),
      (∀ n, (S n).Small (s.B (((10^200)^7))) (s.B 10000)) ∧
      (∀ j : A.Job, (S j.index).value (A.bits j) = A.factor j) := by
  choose S small value using fun n => (A.codec_fast n).slab
    ((A.lab_easy n).mono (Nat.zero_le _)) (A.wt_easy n) (A.wt_bound n)
  refine ⟨S, fun n => (small n).mono ?_ (by exact (Nat.le_trans (BoundCore.R_add s true (width s) 10 ⟨0,1000,0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B
      1000) (BoundCore.v s ⟨0,1000,0,1⟩) (BoundCore.v_B s 1000)) (BoundCore.R_trans true 10 (BoundCore.v
      s ⟨0,0,0,10⟩) (BoundCore.v s ⟨0,1000,0,1⟩) (BoundCore.R_of_eq true 10 (BoundCore.v s ⟨0,0,0,10⟩)
      (BoundCore.v_lit s 10)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,10⟩ ⟨0,1000,0,1⟩ (by decide +kernel)))))
      (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,1000,0,2⟩ ⟨0,10000,0,1⟩ (by decide +kernel)))
      (BoundCore.R_of_eq false (s.B 10000) (BoundCore.v s ⟨0,10000,0,1⟩) (BoundCore.v_B s 10000))))),
    fun j => (value _ _).trans (A.compiled_sum j)⟩
  exact (Nat.le_trans (by
        exact BoundCore.R_pow s true (terminals n + s.B (((10^200)^5*10^100)) + 6) 4 ⟨0,(((10^200)^5*10^100)),0,3⟩
          (BoundCore.R_add s true (terminals n + s.B (((10^200)^5*10^100))) 6 ⟨0,(((10^200)^5*10^100)),0,2⟩
          2 1 (BoundCore.R_add s true (terminals n) (s.B (((10^200)^5*10^100))) ⟨0,(((10^200)^5*10^100)),0,1⟩
          1 1 (BoundCore.R_trans true (terminals n) (BoundCore.v s ⟨0,(((10^200)^4*10^160) + 10^230),0,2⟩)
          (BoundCore.v s ⟨0,(((10^200)^5*10^100)),0,1⟩) (by
            exact BoundCore.R_mul s true (↑n + 1) (tape s) ⟨0,(((10^200)^4*10^160)),0,2⟩ ⟨0,(10^230),0,1⟩
              (BoundCore.R_add s true (↑n) 1 ⟨0,(((10^200)^4*10^160)),0,1⟩ 1 1 (BoundCore.R_trans true
              (↑n) (packetLimit s) (BoundCore.v s ⟨0,(((10^200)^4*10^160)),0,1⟩) (Nat.le_of_lt n.isLt)
              (BoundCore.R_of_eq true (s.B (((10^200)^4*10^160))) (BoundCore.v s ⟨0,(((10^200)^4*10^160)),0,1⟩)
              (BoundCore.v_B s (((10^200)^4*10^160))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
              (BoundCore.v s ⟨0,(((10^200)^4*10^160)),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩)
              (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(((10^200)^4*10^160)),0,1⟩
              (by decide +kernel))))) (BoundCore.R_of_eq true (s.B (10 ^ 230)) (BoundCore.v s ⟨0,(10^230),0,1⟩)
              (BoundCore.v_B s (10^230)))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^4*10^160)
          + 10^230),0,2⟩ ⟨0,(((10^200)^5*10^100)),0,1⟩ (by decide +kernel)))) (BoundCore.R_of_eq true
          (s.B (((10^200)^5*10^100))) (BoundCore.v s ⟨0,(((10^200)^5*10^100)),0,1⟩) (BoundCore.v_B s (((10^200)^5*10^100)))))
          (BoundCore.R_trans true 6 (BoundCore.v s ⟨0,0,0,6⟩) (BoundCore.v s ⟨0,(((10^200)^5*10^100)),0,1⟩)
          (BoundCore.R_of_eq true 6 (BoundCore.v s ⟨0,0,0,6⟩) (BoundCore.v_lit s 6)) (Nat.le_of_lt (BoundCore.lt_of_dom
          s ⟨0,0,0,6⟩ ⟨0,(((10^200)^5*10^100)),0,1⟩ (by decide +kernel)))))) (Nat.le_trans (Nat.le_of_lt
      (BoundCore.lt_of_dom s ⟨0,(4*((10^200)^5*10^100)),0,81⟩ ⟨0,(((10^200)^7)),0,1⟩ (by decide +kernel)))
      (BoundCore.R_of_eq false (s.B (((10^200)^7))) (BoundCore.v s ⟨0,(((10^200)^7)),0,1⟩) (BoundCore.v_B
      s (((10^200)^7))))))

end Starter

/-! ## The compressed stage -/

structure Stage (A : Starter s) where
  S : (n : Index s) → Slab (terminals n)
  spec (j : A.Job) : (S j.index).value (A.bits j) = A.factor j
  C : Grammar.Compression s recutIndex 10000 S

namespace Stage

theorem obtain_stage (h : HasCompression) :
    ∃ T, ∀ (s : Scale), T ≤ s.T → ∀ A : Starter s, Nonempty (Stage A) := by
  obtain ⟨T, hT⟩ := h (((10^200)^7)) recutIndex 10000 (by decide)
  refine ⟨T, fun s hs A => ?_⟩
  obtain ⟨S, small, spec⟩ := A.slabs
  obtain ⟨C⟩ := hT s hs S terminals_pos small
  exact ⟨⟨S, spec, C⟩⟩

variable {A : Starter s} (E : Stage A)

abbrev kit (n : Index s) := E.C.kit n
abbrev gate := E.C.costGate

def bundle (p : A.Profile) : ℝ :=
  bundleValue (fun j : p => E.kit j.val.index) E.gate
    (fun j => A.bits j.val) (A.temperature p)

def value (x : s.Input) : ℝ :=
  ∑ᶠ p : {p // A.Allowed x p}, E.bundle p.val

/-  The compressed kits approximate at each profile, including the
global temperature factor. -/
theorem bundle_near (x : s.Input) (p : A.Profile) (h : A.Allowed x p) :
    Near (err (volume s * s.B 1))
      ((2:ℝ) ^ A.temperature p * ((∏ j : p, A.factor j.val : ℤ) : ℝ))
      (E.bundle p) := by
  simp_rw [← E.spec]
  exact E.C.near _ (A.sum_terminals h) _ _ (A.temperature_le h)

theorem value_near (x : s.Input) :
    Near (1/4) (A.val x) (E.value x) := by
  let := Fintype.ofFinite A.Job
  rw [show (1:ℝ)/4 = err 2 by norm_num [err], A.val_eq, value,
    finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  exact Near.sum_budget (fun p _ => E.bundle_near x _ p.property)
    (by rw [Finset.card_univ, ← Nat.card_eq_fintype_card]; exact A.profile_card x)
    (by exact (Nat.le_trans (BoundCore.R_add s true (volume s) 2 ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)),0,1⟩
        1 1 (by
          exact BoundCore.R_mul s true s.N (s.B recutIndex) ⟨1,0,0,1⟩ ⟨0,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)),0,1⟩
            (BoundCore.R_of_eq true s.N (BoundCore.v s ⟨1,0,0,1⟩) (BoundCore.v_N s)) (BoundCore.R_of_eq
            true (s.B recutIndex) (BoundCore.v s ⟨0,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)),0,1⟩)
            (BoundCore.v_B s (99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)))))
        (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)),0,1⟩)
        (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,0,0,2⟩ ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)),0,1⟩
        (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)),0,2⟩
        ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)
        + 1),0,1⟩ (by decide +kernel))) (by
          exact BoundCore.R_mul s false (volume s) (s.B 1) ⟨1,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)),0,1⟩
            ⟨0,1,0,1⟩ (by
              exact BoundCore.R_mul s false s.N (s.B recutIndex) ⟨1,0,0,1⟩ ⟨0,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)),0,1⟩
                (BoundCore.R_of_eq false s.N (BoundCore.v s ⟨1,0,0,1⟩) (BoundCore.v_N s)) (BoundCore.R_of_eq
                false (s.B recutIndex) (BoundCore.v s ⟨0,(99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)),0,1⟩)
                (BoundCore.v_B s (99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999995*((10^200)^4*10^99)))))
            (BoundCore.R_of_eq false (s.B 1) (BoundCore.v s ⟨0,1,0,1⟩) (BoundCore.v_B s 1))))))

/-! ## Exposing the grammar executions inward of bundle value -/

abbrev State (j : A.Job) := (E.kit j.index).Cfg (A.bits j)

def cost (p : A.Profile) (v : Jobs.Choices E.State p) :=
  ∑ j : p, (E.kit j.val.index).cost (v j).rows

def Accept (p : A.Profile) (v : Jobs.Choices E.State p) :=
  E.gate.Accept (A.temperature p) (E.cost p v)

def exponent (p : A.Profile) (v : Jobs.Choices E.State p) :=
  E.gate.exponent (A.temperature p) (E.cost p v)

def term (p : A.Profile) (v : Jobs.Choices E.State p) : ℝ :=
  (2:ℝ) ^ E.exponent p v *
    ((∏ j : p, (E.kit j.val.index).weight (v j).rows : ℤ) : ℝ)

theorem bounds {x : s.Input} {p : A.Profile} (h : A.Allowed x p)
    {v : Jobs.Choices E.State p} (hv : E.Accept p v) :
    (∑ j : p, (v j).rows.card ≤ volume s * s.B 1) ∧
    -(s.D : ℤ) ≤ E.exponent p v ∧ E.exponent p v ≤ 0 :=
  E.C.bounds _ (A.sum_terminals h) _ _ (A.temperature_le h) v hv

theorem bundle_eq (p : A.Profile) :
    E.bundle p = ∑ᶠ v : {v // E.Accept p v}, E.term p v.val := by
  let : DecidableEq p := fun _ _ => propDecidable _
  simp only [bundle, bundleValue]
  rw [Starter.sum_mask]
  rfl

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseBRows
section

/-!
# Encoding a compressed job execution by a multiset of rows

At a worker (given by the key and capsule length), we have a kit.
Rows are kit records, with one extra packet field. On a successful
kit execution, packets decorate designated terminal records, one
per slot (all other packet fields are blank). Each of these terminals
also acts as an **anchor**, enforcing consistency of *all* exposed
bits in its slot with the encoding of its key and packet.

Here we give additive charges for verifying an individual worker,
and prove faithful encoding and decoding (`Stage.emit`,
`Stage.faithful`, `Stage.decode`).

We keep the row structure flat so that the eventual variable-length
libraries, with a huge number of workers, will still have fast
*per-row* descriptions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

variable {s : Scale}

/-  Anchor position in every slot. -/
def first (s : Scale) : Fin (tape s) := ⟨0, s.B_pos _⟩

namespace Starter

variable (A : Starter s)

abbrev Worker := A.Key × Index s
def worker (j : A.Job) : A.Worker := (j.key, j.index)

def blank : A.Packet := (A.hot, ⟨0, Nat.zero_le _⟩)

end Starter

namespace Stage

variable {A : Starter s} (E : Stage A)

abbrev Tile := Σ n, (E.kit n).R
abbrev Color := Σ n, (E.kit n).K

def tileBit (t : E.Tile) := (E.kit t.1).bit t.2

def label (t : E.Tile) :=
  ((E.kit t.1).terminal t.2).map (terminal _).symm

def slot (t : E.Tile) : Slots t.1 := (E.label t).elim 0 Prod.fst

def position (t : E.Tile) := (E.label t).map Prod.snd

theorem slot_position (t : E.Tile) (i : Slots t.1) (b : Fin (tape s)) :
    E.slot t = i ∧ E.position t = some b ↔
      (E.kit t.1).terminal t.2 = some (terminal _ (i, b)) := by
  obtain ht | ⟨a, ht⟩ := Option.eq_none_or_eq_some ((E.kit t.1).terminal t.2)
  · simp [slot, position, label, ht]
  · obtain ⟨⟨_, _⟩, rfl⟩ := (terminal _).surjective a
    simp [slot, position, label, ht]

def Anchor (t : E.Tile) := E.position t = some (first s)

/-  Flattened row codec domain, before checking decoration off anchor. -/
abbrev Raw := (A.Key × E.Tile) × A.Packet
def Allowed (r : E.Raw) := ¬ E.Anchor r.1.2 → r.2 = A.blank

abbrev Row := {r // E.Allowed r}

def key (r : E.Row) := r.val.1.1
def tile (r : E.Row) := r.val.1.2
def packet (r : E.Row) := r.val.2
def tag (r : E.Row) : A.Worker := (E.key r, (E.tile r).1)

def decorate (j : A.Job) (r : (E.kit j.index).R) : E.Row :=
  let t : E.Tile := ⟨j.index, r⟩
  ⟨((j.key, t), if E.Anchor t then j.packets (E.slot t) else A.blank), fun h => ite_eq_right h⟩

def emit (j : A.Job) (v : E.State j) : Multiset E.Row :=
  v.rows.map (E.decorate j)

theorem emit_tagged (j : A.Job) (v : E.State j) :
    ∀ r ∈ E.emit j v, E.tag r = A.worker j := by
  intro r hr
  obtain ⟨_, _, rfl⟩ := Multiset.mem_map.mp hr
  rfl

theorem emit_ne (j : A.Job) (v : E.State j) : E.emit j v ≠ 0 := by
  intro e
  have := v.valid.roots
  simp [emit] at e
  simp [Knit.roots, e] at this

private theorem tile_inj (n : Index s) :
    Function.Injective (fun r => (⟨n, r⟩:E.Tile)) := by
  intro x y h; cases h; rfl

theorem faithful : Jobs.Faithful A.worker E.tag E.emit where
  tagged := E.emit_tagged
  ne := E.emit_ne
  separates i j v w e := by
    obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero (E.emit_ne i v)
    have hj : r ∈ E.emit j w := e ▸ hr
    have he := (E.emit_tagged i v r hr).symm.trans (E.emit_tagged j w r hj)
    rcases i with ⟨k, n, f⟩
    rcases j with ⟨k', m, g⟩
    cases he
    have hm := congrArg (Multiset.map E.tile) e
    rw [emit, emit, Multiset.map_map, Multiset.map_map] at hm
    have hrows : v.rows = w.rows := Multiset.map_injective (E.tile_inj n) hm
    have hn : v.rows ≠ 0 := by
      intro h
      have := E.emit_ne _ v
      simp [emit, h] at this
    have hb : A.bits ⟨k, n, f⟩ = A.bits ⟨k, n, g⟩ :=
      (Knit.existsUnique_valid v.valid.bal v.valid.roots.le hn).unique v.valid (by
        rw [hrows]; exact w.valid)
    exact congrArg _ (A.bits_inj n hb).2
  inj j v w e := by
    exact Knit.Cfg.ext (Multiset.map_injective (f := E.decorate j)
      (fun _ _ he => E.tile_inj j.index (congrArg E.tile he)) e)

/-! ## Reading fields off terminal records -/

variable {n : Index s}

private theorem each {x : Terminals n → Bool} {V : Type} [Finite V]
    (f : V → (E.kit n).R)
    (h : (E.kit n).Valid x (Multiset.tab f)) (i : Slots n) (b : Fin (tape s)) :
    ∃! a : V, E.slot ⟨n, f a⟩ = i ∧ E.position ⟨n, f a⟩ = some b := by
  obtain ⟨G, hm⟩ := h.exists_match rfl
  simp_rw [E.slot_position]
  exact (h.sound rfl hm).2.each _

/-  Sum restricted to one position, e.g. to anchors. -/
theorem position_sum {x : Terminals n → Bool} {m : Multiset (E.kit n).R}
    (h : (E.kit n).Valid x m) {M : Type} [AddCommMonoid M]
    (b : Fin (tape s)) (q : Slots n → Bool → M) :
    (m.map fun r =>
      if E.position ⟨n, r⟩ = some b then
        q (E.slot ⟨n, r⟩) ((E.kit n).bit r) else 0).sum =
      ∑ i, q i (x (terminal n (i, b))) := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  rw [Multiset.map_tab, Multiset.sum_tab]
  calc
    _ = ∑ a, ∑ i : Slots n, if E.slot ⟨n, f a⟩ = i ∧ E.position ⟨n, f a⟩ = some b then
          q i ((E.kit n).bit (f a)) else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single_of_mem (E.slot ⟨n, f a⟩) (Finset.mem_univ _)]
        · simp
        · exact fun i _ hi => ite_eq_right fun e => hi e.1.symm
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        obtain ⟨a, ha, hu⟩ := E.each f h i b
        rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _), ite_eq_left ha]
        · rw [Knit.exposes_tab.mp h.exposes a _ ((E.slot_position ..).mp ha)]
        · exact fun c _ hc => ite_eq_right fun e => hc (hu c e)

/-  Read sums of anchor quantities, e.g., number of slots, hot exponent,
or net charge at any coordinate. -/
theorem anchor_sum (j : A.Job) (v : E.State j)
    {M : Type} [AddCommMonoid M] (g : A.Packet → M) :
    Jobs.total (fun r => if E.Anchor (E.tile r) then g (E.packet r) else 0) (E.emit j v) =
      ∑ i, g (j.packets i) := by
  refine Eq.trans ?_ (E.position_sum v.valid (first s) (fun i _ => g (j.packets i)))
  change ((v.rows.map (E.decorate j)).map _).sum = _
  rw [Multiset.map_map]
  congr 2
  funext r
  simp only [Function.comp_apply, packet, tile, decorate, Anchor]
  split <;> simp_all

/-! ## Token check

A token coordinate asks for a slot, position and bit value.
Charge +1 at the terminal for that position if exposing that bit;
subtract 1 at the slot's anchor if that is the expected bit.
After knitting, this enforces equality of all exposed and expected bits.
-/

abbrev Query (s : Scale) := Fin (tape s) × Bool
abbrev Token (s : Scale) := Index s × Query s

def addressEmb (n : Index s) : Slots n ↪ Index s := Fin.castLEEmb n.isLt

def address (t : E.Tile) := addressEmb _ (E.slot t)

def vote (z a : Bool) : ℤ := if z = a then 1 else 0

def ballot (r : E.Row) (q : Query s) : ℤ :=
  (if E.position (E.tile r) = some q.1 then vote q.2 (E.tileBit (E.tile r)) else 0) -
  (if E.Anchor (E.tile r) then vote q.2 (A.word (E.key r) (E.packet r) q.1) else 0)

def token (r : E.Row) (q : Token s) : ℤ :=
  if q.1 = E.address (E.tile r) then E.ballot r q.2 else 0

private theorem token_jobs (j : A.Job)
    {x : Terminals j.index → Bool} {m : Multiset (E.kit j.index).R}
    (h : (E.kit j.index).Valid x m)
    (k : Index s) (b : Fin (tape s)) (z : Bool) :
    Jobs.total (fun r => E.token r (k, b, z)) (m.map (E.decorate j)) =
    ∑ i : Slots j.index, if k = addressEmb _ i then
      vote z (x (terminal _ (i, b))) -
      vote z (A.bits j (terminal _ (i, b))) else 0 := by
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  have ho := E.position_sum h b fun i z' => if k = addressEmb _ i then vote z z' else 0
  have he := E.position_sum h (first s) fun i _ =>
    if k = addressEmb _ i then vote z (A.bits j (terminal _ (i, b))) else 0
  simp only [Multiset.map_tab, Multiset.sum_tab] at ho he
  refine Eq.trans ?_ ((congrArg₂ (· - ·) ho he).trans ?_)
  · rw [← Finset.sum_sub_distrib]
    simp only [Jobs.total_apply,
      Multiset.map_tab, Multiset.sum_tab]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [token, ballot, decorate, packet, tile, key, tileBit, Anchor, A.bits_terminal]
    simp only [address]
    by_cases ha : k = addressEmb j.index (E.slot ⟨j.index, f a⟩)
    · by_cases hh : E.position ⟨j.index, f a⟩ = some (first s) <;> simp [ha, hh]; rfl
    · simp [ha]
  · rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split <;> simp

def TokensPass (m : Multiset E.Row) :=
  ∀ q, Jobs.total (fun r => E.token r q) m ≤ 0

theorem tokens_iff (j : A.Job)
    {x : Terminals j.index → Bool} {m : Multiset (E.kit j.index).R}
    (h : (E.kit j.index).Valid x m) :
    E.TokensPass (m.map (E.decorate j)) ↔ x = A.bits j := by
  constructor
  · intro hpass
    funext t
    obtain ⟨⟨i, b⟩, rfl⟩ := (terminal _).surjective t
    have := hpass (addressEmb _ i, b, x (terminal _ (i, b)))
    rw [E.token_jobs j h] at this
    simp only [EmbeddingLike.apply_eq_iff_eq] at this
    by_contra hn
    simp [vote, hn] at this
  · intro e
    rintro ⟨k, b, z⟩
    rw [E.token_jobs j h, e]
    simp

/-! ## Checking the knitting, on padded colors -/

def tint (n : Index s) (o : Socket (E.kit n).K) : Socket E.Color :=
  (⟨n, o.1⟩, ⟨n, o.2⟩)

def socket (t : E.Tile) (p : Port) :=
  E.tint _ ((E.kit t.1).sock t.2 p)

def root (t : E.Tile) : ℤ :=
  if (E.kit t.1).terminal t.2 = some ⟨0, (E.kit t.1).pos⟩ then 1 else 0

theorem root_nonneg (t : E.Tile) : 0 ≤ E.root t := by
  unfold root; split <;> decide

abbrev roots := Jobs.total (fun r => E.root (E.tile r))

abbrev Balanced := Bal (E.socket ∘ E.tile)

variable {V : Type} [Fintype V]

theorem bal_iff (g : V → E.Row) (f : V → (E.kit n).R)
    (he : ∀ a, E.tile (g a) = ⟨n, f a⟩) :
    E.Balanced (Multiset.tab g) ↔ Bal (E.kit n).sock (Multiset.tab f) := by
  rw [Balanced, Bal, Bal, sockets_tab, sockets_tab,
      ← inBal_map (s := Multiset.tab (onPorts (E.kit n).sock f)) (E.tint n) (fun _ => rfl) ?_,
      Multiset.map_tab]
  · unfold onPorts
    simp only [Function.comp_apply, he]
    rfl
  · rintro ⟨_, _⟩ ⟨_, _⟩ e; cases e; rfl

theorem roots_eq (g : V → E.Row) (f : V → (E.kit n).R)
    (he : ∀ a, E.tile (g a) = ⟨n, f a⟩) :
    E.roots (Multiset.tab g) = (E.kit n).roots (Multiset.tab f) := by
  rw [Knit.roots, Multiset.map_tab, Multiset.count_tab,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  change ((Multiset.tab g).map _).sum = _
  rw [Multiset.map_tab, Multiset.sum_tab]
  simp only [he]
  simp only [root, ← Finset.sum_filter]
  simp

theorem balanced_emit (j : A.Job) (v : E.State j) : E.Balanced (E.emit j v) := by
  rcases v with ⟨m, h⟩
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [emit, Multiset.map_tab]
  exact (E.bal_iff _ f (fun _ => rfl)).mpr h.bal

theorem roots_emit (j : A.Job) (v : E.State j) : E.roots (E.emit j v) = 1 := by
  rcases v with ⟨m, h⟩
  obtain ⟨V, _, f, rfl⟩ := Multiset.exists_tab m
  simp only [emit, Multiset.map_tab]
  rw [E.roots_eq _ f (fun _ => rfl), h.roots, Int.ofNat_one]

/-! ## Combining local checks -/

abbrev Local := Socket E.Color ⊕ Token s

def check (r : E.Row) : E.Local → ℤ :=
  Sum.elim (socketCharge (E.socket ∘ E.tile) r) (E.token r)

def Good (m : Multiset E.Row) :=
  ∀ c : E.Local, Jobs.total (fun r => E.check r c) m ≤ 0

theorem good_iff (m : Multiset E.Row) : E.Good m ↔ E.Balanced m ∧ E.TokensPass m := by
  rw [Balanced, ← socketCharge_le_iff]
  obtain ⟨V, _, g, rfl⟩ := Multiset.exists_tab m
  simp only [Good, Sum.forall, check, Sum.elim_inl, Sum.elim_inr, TokensPass, Jobs.total_apply, Multiset.map_tab, Multiset.sum_tab,
    Finset.sum_apply]

theorem good_emit (j : A.Job) (v : E.State j) : E.Good (E.emit j v) :=
  (E.good_iff _).mpr ⟨E.balanced_emit _ _, (E.tokens_iff j v.valid).mpr rfl⟩

/-  Decoding from the decorated rows.

1. Read the worker's records and use root count and socket balance to get a kit execution.
2. Each terminal is present once, so read a unique packet per slot.
3. The exposed bits agree with the packet encoding by the token inequalities.
-/
theorem decode (w : A.Worker) (m : Multiset E.Row) (hne : m ≠ 0)
    (hp : ∀ r ∈ m, E.tag r = w) (hr : E.roots m ≤ 1) (hg : E.Good m) :
    ∃ j, A.worker j = w ∧ ∃ v, E.emit j v = m := by
  rcases w with ⟨k, n⟩
  obtain ⟨V, _, g, rfl⟩ := Multiset.exists_tab m
  obtain ⟨hb, ht⟩ := (E.good_iff _).mp hg
  have htag (a) := hp (g a) (Multiset.mem_tab.mpr ⟨a, rfl⟩)
  choose f hf using show ∀ a, ∃ r, E.tile (g a) = ⟨n, r⟩ from by
    intro a
    have he : (E.tile (g a)).1 = n := congrArg Prod.snd (htag a)
    subst n; exact ⟨_, rfl⟩
  rw [E.roots_eq g f hf] at hr
  obtain ⟨x, hx⟩ := (Knit.existsUnique_valid ((E.bal_iff g f hf).mp hb)
    (by omega) (by simpa [← Multiset.card_eq_zero] using hne)).exists
  choose pick _ hpick using fun i => E.each f hx i (first s)
  let j : A.Job := ⟨k, n, fun i => E.packet (g (pick i))⟩
  have decorated : (Multiset.tab f).map (E.decorate j) = Multiset.tab g := by
    rw [Multiset.map_tab]
    refine congrArg Multiset.tab (funext fun a => Subtype.ext
      (Prod.ext (Prod.ext (congrArg Prod.fst (htag a)).symm (hf a).symm) ?_))
    let t : E.Tile := ⟨n, f a⟩
    change (if E.Anchor t then E.packet (g (pick (E.slot t))) else A.blank) = E.packet (g a)
    split
    · rename_i ha; rw [← hpick (E.slot t) a ⟨rfl, ha⟩]
    · rename_i ha
      refine ((g a).property ?_).symm
      change ¬ E.Anchor (E.tile (g a))
      rw [hf]; exact ha
  have bits := (E.tokens_iff j hx).mp (by rw [decorated]; exact ht)
  subst x
  exact ⟨j, rfl, ⟨_, hx⟩, decorated⟩

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

end
end
end
end

-- From the 4.36.0 mathematical port, Part055SeparatorTree.
section
/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.SeparatorTree
section

/-!
# Local parent trees and aggregation

Certify a directed tree by breadth-first distances with port-number
tie-breaking. Certify sums with subtree totals. Tools for local separator labels.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Function

variable {I V : Type}
/-  Unique solution of a triangular recursion. -/
theorem triangular {I A : Type} [Nonempty A] {r : I → I → Prop} (h : WellFounded r)
    (Φ : (I → A) → I → A)
    (tri : ∀ i f g, (∀ j, r j i → f j = g j) → Φ f i = Φ g i) :
    ∃! f, ∀ i, f i = Φ f i := by
  classical
  let Ψ : ∀ i, (∀ j, r j i → A) → A :=
    fun i g => Φ (fun j => if hj : r j i then g j hj else Classical.ofNonempty) i
  let f := h.fix (C := fun _ => A) Ψ
  have hf : ∀ i, f i = Φ f i := by
    intro i
    refine (h.fix_eq Ψ i).trans ?_
    exact tri _ _ _ fun j hj => dite_eq_left hj
  refine ⟨f, hf, fun g hg => funext fun i => ?_⟩
  induction i using h.induction with
  | h i ih => exact (hg i).trans ((tri i g f ih).trans (hf i).symm)

namespace Parent

variable {M : ℕ}

/-  Distance and uphill port. -/
abbrev Label (M : ℕ) := Fin M × Port

def depth (c : Label M) : ℕ := c.1.val

def Test (e : Env (Label M)) (root : Bool) : Prop :=
  (∀ i, depth e.self ≤ depth (e.nbr i).1 + 1) ∧
  (root = true → depth e.self = 0 ∧ e.self.2 = 0) ∧
  (root = false → depth e.self = depth (e.nbr e.self.2).1 + 1 ∧
    ∀ i, depth e.self = depth (e.nbr i).1 + 1 → e.self.2 ≤ i)

def Valid (G : Map V) (root : V → Bool) (p : V → Label M) :=
  ∀ v, Test (G.env p v) (root v)

variable {G : Map V} {root : V → Bool} {p : V → Label M}

inductive Path (G : Map V) (root : V → Bool) : V → ℕ → Prop
  | nil (x : V) : root x = true → Path G root x 0
  | step {x y : V} {n : ℕ} : G.Adj x y → Path G root y n → Path G root x (n+1)

theorem Valid.root_iff (h : Valid G root p) (v : V) : root v = true ↔ depth (p v) = 0 := by
  refine ⟨fun e => ((h v).2.1 e).1, fun e => ?_⟩
  cases hr : root v
  · have he := ((h v).2.2 hr).1
    simp [e] at he
  · rfl

theorem Valid.path (h : Valid G root p) (v : V) : Path G root v (depth (p v)) := by
  induction v using (measure (fun v => depth (p v))).wf.induction with
  | h v ih =>
    cases e : root v
    · have step : depth (p v) = depth (p (G.flip (v, (p v).2)).1) + 1 := ((h v).2.2 e).1
      rw [step]
      exact .step (G.adj_flip (v, (p v).2)) (ih _ (Nat.lt_of_succ_le step.symm.le))
    · rw [(h.root_iff v).mp e]
      exact .nil _ e

theorem Path.reached {v : V} {n : ℕ} (hp : Path G root v n) :
    ∃ x, root x = true ∧ G.Reach v x := by
  induction hp with
  | nil x e => exact ⟨x, e, .refl _⟩
  | step a _ ih =>
    obtain ⟨x, e, hx⟩ := ih
    exact ⟨x, e, a.reach.trans hx⟩

theorem Valid.preconn (h : Valid G root p) (hr : ∃! x, root x = true) : G.Preconn := by
  intro x y
  obtain ⟨_, e, hx⟩ := (h.path x).reached
  obtain ⟨_, e', hy⟩ := (h.path y).reached
  obtain rfl := hr.unique e e'
  exact hx.trans hy.symm

theorem Valid.depth_le (h : Valid G root p) {v : V} {n : ℕ} (hp : Path G root v n) :
    depth (p v) ≤ n := by
  induction hp with
  | nil x e => exact ((h.root_iff x).mp e).le
  | step a _ ih =>
    obtain ⟨i, rfl⟩ := a
    exact le_trans ((h _).1 i) (Nat.succ_le_succ ih)

theorem Valid.le (h : Valid G root p) {q : V → Label M} (hq : Valid G root q) :
    p ≤ q := by
  have d (x) := h.depth_le (hq.path x)
  intro v
  refine ⟨d v, ?_⟩
  cases e : root v
  · apply ((h v).2.2 e).2
    simp only [Map.env_self, Map.env_nbr]
    rw [le_antisymm (d _) (hq.depth_le (h.path _)), le_antisymm (d _) (hq.depth_le (h.path _))]
    exact ((hq v).2.2 e).1
  · exact le_of_eq (((h v).2.1 e).2.trans ((hq v).2.1 e).2.symm)

theorem Valid.unique (h : Valid G root p) {q : V → Label M} (hq : Valid G root q) :
    p = q := le_antisymm (h.le hq) (hq.le h)

theorem exists_valid [Finite V] (hm : Nat.card V ≤ M) (hg : G.Preconn)
    (hr : ∃! x, root x = true) : ∃ p : V → Label M, Valid G root p := by
  classical
  obtain ⟨r, er, _⟩ := hr
  have hex (v) : ∃ n, Path G root v n := by
    refine (hg r v).induct (P := fun v => ∃ n, Path G root v n) ⟨_, .nil _ er⟩ ?_
    rintro x i ⟨n, h⟩
    exact ⟨_, .step (G.adj_flip (x, i)).symm h⟩
  let d (v) := Nat.find (hex v)
  have path (v) : Path G root v (d v) := Nat.find_spec (hex v)
  have zero (v) (e : root v = true) : d v = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' _ (.nil _ e))

  have lip (v) (i) : d v ≤ d (G.flip (v, i)).1 + 1 :=
    Nat.find_min' _ (.step (G.adj_flip (v, i)) (path _))
  have down (v) (e : root v = false) : ∃ i, d v = d (G.flip (v, i)).1 + 1 := by
    have h := path v
    generalize hv : d v = n at h ⊢
    cases h with
    | nil _ ee => simp [e] at ee
    | step a h =>
      obtain ⟨i, rfl⟩ := a
      exact ⟨i, le_antisymm (hv ▸ lip v i) (Nat.succ_le_succ (Nat.find_min' _ h))⟩
  have bound (v) : d v < M := by
    have surj (k) (z) (hk : k ≤ d z) : ∃ x, d x = k := by
      induction z using (measure d).wf.induction with
      | h z ih =>
        rcases hk.eq_or_lt with he | h
        · exact ⟨z, he.symm⟩
        have e : root z = false := Bool.eq_false_iff.mpr fun t => by have := zero z t; omega
        obtain ⟨i, hi⟩ := down z e
        exact ih _ (Nat.lt_of_succ_le hi.symm.le) (by omega)
    choose f hf using fun k : Fin (d v + 1) => surj k v (Nat.le_of_lt_succ k.isLt)
    have h := Nat.card_le_card_of_injective f
      (fun i j e => Fin.ext ((hf i).symm.trans ((congrArg d e).trans (hf j))))
    rw [Nat.card_fin] at h
    exact lt_of_lt_of_le h hm
  have slot (v) : ∃ i : Port,
      (root v = true → i = 0) ∧
      (root v = false → d v = d (G.flip (v, i)).1 + 1 ∧
        ∀ j, d v = d (G.flip (v, j)).1 + 1 → i ≤ j) := by
    cases e : root v
    · let s := Finset.univ.filter fun i => d v = d (G.flip (v, i)).1 + 1
      have h : s.Nonempty := by simpa [s, Finset.Nonempty] using down v e
      refine ⟨s.min' h, by simp, fun _ => ⟨?_, fun j hj => ?_⟩⟩
      · exact (Finset.mem_filter.mp (s.min'_mem h)).2
      · exact s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    · exact ⟨0, by simp⟩
  choose slot hs using slot
  exact ⟨fun v => (⟨d v, bound v⟩, slot v), fun v =>
    ⟨lip v, fun e => ⟨zero v e, (hs v).1 e⟩, (hs v).2⟩⟩

/-  Uphill along port `i`. -/
abbrev sends (p : Label M) (i : Port) := depth p ≠ 0 ∧ i = p.2

def child (G : Map V) (p : V → Label M) (v : V) (i : Port) :=
  sends (p (G.flip (v, i)).1) (G.flip (v, i)).2

instance {v : V} {i : Port} : Decidable (child G p v i) := by unfold child; infer_instance

theorem child_flip (G : Map V) (p : V → Label M) (d : Dart V) :
    child G p (G.flip d).1 (G.flip d).2 ↔ sends (p d.1) d.2 := by simp [child]

theorem Valid.send_lt (h : Valid G root p) (d : Dart V) (hs : sends (p d.1) d.2) :
    depth (p (G.flip d).1) < depth (p d.1) := by
  rcases d with ⟨v, i⟩
  change sends (p v) i at hs
  obtain ⟨hn, rfl : i = _⟩ := hs
  exact Nat.lt_of_succ_le (((h v).2.2 (Bool.eq_false_iff.mpr (mt (h.root_iff v).mp hn))).1.symm.le)

theorem Valid.child_lt (h : Valid G root p) (v : V) (i : Port) (hc : child G p v i) :
    depth (p v) < depth (p (G.flip (v, i)).1) := by
  simpa using h.send_lt (G.flip (v, i)) hc

/-  Induct from root(s) toward leaves. -/
theorem Valid.topDown (h : Valid G root p) {P : V → Prop}
    (base : ∀ v, root v = true → P v)
    (step : ∀ v i, child G p v i → P v → P (G.flip (v, i)).1) (v : V) :
    P v := by

  induction v using (measure (fun v => depth (p v))).wf.induction with
  | h v ih =>
    by_cases hr : root v = true
    · exact base v hr
    let d := (v, (p v).2)
    have hs : sends (p d.1) d.2 := ⟨mt (h.root_iff v).mpr hr, rfl⟩
    simpa using step (G.flip d).1 (G.flip d).2 ((child_flip ..).mpr hs) (ih _ (h.send_lt d hs))

def subpay (G : Map V) (p : V → Label M) (s : V → ℕ) (v : V) (i : Port) : ℕ :=
  if child G p v i then s (G.flip (v, i)).1 else 0

def Totals (G : Map V) (p : V → Label M) (wt s : V → ℕ) : Prop :=
  ∀ v, s v = wt v + ∑ i, subpay G p s v i

variable {s wt : V → ℕ}

theorem totals (h : Valid G root p) (wt : V → ℕ) :
    ∃! s, Totals G p wt s := by
  apply triangular (measure (fun v => M - depth (p v))).wf
    (fun f v => wt v + ∑ i, subpay G p f v i)
  intro v a b hab
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold subpay
  split
  · next hc =>
      have lt := h.child_lt v i hc
      have bound : depth (p (G.flip (v, i)).1) < M := (p _).1.isLt
      apply hab
      change M - depth _ < M - depth _
      omega
  · rfl

theorem Totals.root_val [Fintype V] (ht : Totals G p wt s) (hp : Valid G root p)
    (hr : ∃! x, root x = true) (r : V) (er : root r = true) :
    s r = ∑ v, wt v := by
  classical
  have eq : ∑ v, ∑ i, subpay G p s v i = ∑ v, if v = r then 0 else s v := calc
    _ = ∑ d : Dart V, subpay G p s d.1 d.2 := (Fintype.sum_prod_type ..).symm
    _ = ∑ d : Dart V, if sends (p d.1) d.2 then s d.1 else 0 :=
      Fintype.sum_equiv G.involutive.toPerm _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v = r
      · subst v
        simp [sends, (hp.root_iff r).mp er]
      · have hd : depth (p v) ≠ 0 := fun h => hv (hr.unique ((hp.root_iff v).mpr h) er)
        simp [sends, hd, hv]
  have full : ∑ v, s v = _ := Finset.sum_congr rfl (fun v _ => ht v)
  rw [Finset.sum_add_distrib, eq] at full
  refine Nat.add_right_cancel (m := ∑ v, if v = r then 0 else s v) ?_
  rw [←full]
  conv_lhs => lhs; rw [show s r = ∑ v, if v = r then s v else 0 by simp]
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun v _ => by split <;> simp)

theorem Totals.child_le (ht : Totals G p wt s) (v : V) (i : Port) (hc : child G p v i) :
    s (G.flip (v, i)).1 ≤ s v := by
  have single : subpay G p s v i ≤ ∑ j, subpay G p s v j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [ht v]
  rw [subpay, ite_eq_left hc] at single
  exact single.trans (Nat.le_add_left ..)

theorem Totals.bound [Fintype V] (ht : Totals G p wt s) (hp : Valid G root p)
    (hr : ∃! x, root x = true) (v : V) : s v ≤ ∑ u, wt u :=
  hp.topDown (P := fun v => s v ≤ ∑ u, wt u)
    (fun v e => (ht.root_val hp hr v e).le)
    (fun v i hc ih => (ht.child_le v i hc).trans ih) v

/-! ## Names by intervals -/

def start (G : Map V) (p : V → Label M) (s : V → ℕ) (v : V) (i : Port) : ℕ :=
  1 + ∑ j, if j < i then subpay G p s v j else 0

def Prefix (G : Map V) (root : V → Bool) (p : V → Label M) (s n : V → ℕ) : Prop :=
  ∀ v, (root v = true → n v = 0) ∧
    ∀ i, child G p v i → n (G.flip (v, i)).1 = n v + start G p s v i

theorem prefix_exists (hp : Valid G root p) (s : V → ℕ) :
    ∃ n, Prefix G root p s n := by
  let up (v) := G.flip (v, (p v).2)
  let Φ (n : V → ℕ) (v) := if root v then 0 else n (up v).1 + start G p s (up v).1 (up v).2
  obtain ⟨n, hn, _⟩ := triangular (measure (fun v => depth (p v))).wf Φ (by
    intro v a b hab
    dsimp only [Φ]
    split
    · rfl
    · next hr => rw [hab _ (hp.send_lt (v, (p v).2) ⟨mt (hp.root_iff v).mpr hr, rfl⟩)]
  )
  refine ⟨n, fun v => ⟨fun e => (hn v).trans (ite_eq_left e), fun i hc => ?_⟩⟩
  have hr : ¬root (G.flip (v, i)).1 = true := mt (hp.root_iff _).mp hc.1
  have he : up (G.flip (v, i)).1 = (v, i) := by
    simp [up, ← hc.2]
  exact hn _ |>.trans (by simp [Φ, hr, he])

variable {n : V → ℕ}

theorem Prefix.unique (hn : Prefix G root p s n) (hp : Valid G root p)
    {n' : V → ℕ} (hn' : Prefix G root p s n') : n = n' := by
  funext v
  refine hp.topDown (P := fun v => n v = n' v)
    (fun v e => by rw [(hn v).1 e, (hn' v).1 e])
    (fun v i hc ih => by rw [(hn v).2 i hc, (hn' v).2 i hc, ih]) v

theorem four (a : ℕ) (f : Port → ℕ) (x : ℕ)
    (lo : a < x) (hi : x < a + (1 + ∑ j, f j)) :
    ∃ i : Port, (let b := a + (1 + ∑ j, if j < i then f j else 0)
      b ≤ x ∧ x < b + f i) := by
  by_contra hn
  have h (i) := not_exists.mp hn i
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [Fin.sum_univ_four] at hi h0 h1 h2 h3
  simp +decide only [↓reduceIte] at h0 h1 h2 h3
  omega

theorem Prefix.window (hn : Prefix G root p s n) (ht : Totals G p (fun _ => 1) s)
    (x) (v : V) (lo : n v ≤ x) (hi : x < n v + s v) :
    ∃ y, n y = x := by
  induction v using (measure (fun v => x - n v)).wf.induction with
  | h v ih =>
    rcases lo.eq_or_lt with e | h
    · exact ⟨v, e⟩
    rw [ht v] at hi
    obtain ⟨i, lo', hi'⟩ := four (n v) (subpay G p s v) x h hi
    change n v + start G p s v i ≤ x at lo'
    change x < n v + start G p s v i + subpay G p s v i at hi'
    have hc : child G p v i := by
      by_contra hc
      rw [subpay, ite_eq_right hc] at hi'
      omega
    rw [←(hn v).2 i hc] at lo' hi'
    rw [subpay, ite_eq_left hc] at hi'
    refine ih _ ?_ lo' hi'
    change x - n _ < x - n v
    rw [(hn v).2 i hc, start]
    omega

theorem Prefix.numbering [Fintype V] (hn : Prefix G root p s n)
    (hp : Valid G root p) (ht : Totals G p (fun _ => 1) s)
    (hr : ∃! x, root x = true) :
    Injective n ∧ ∀ v, n v < Nat.card V := by
  obtain ⟨r, er, _⟩ := id hr
  have lower := (hn r).1 er
  have upper : s r = Nat.card V := by simpa [Nat.card_eq_fintype_card] using ht.root_val hp hr r er

  choose f hf using fun i : Fin (Nat.card V) =>
    hn.window ht i.val r (by simp [lower]) (by simpa [lower, upper] using i.isLt)
  have inj : Injective f :=
    fun i j e => Fin.ext ((hf i).symm.trans ((congrArg n e).trans (hf j)))
  have sur : Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨inj, by simp [Nat.card_eq_fintype_card]⟩).2
  constructor
  · intro v w e
    obtain ⟨i, rfl⟩ := sur v
    obtain ⟨j, rfl⟩ := sur w
    rw [hf, hf] at e
    rw [Fin.ext e]
  · intro v
    obtain ⟨i, rfl⟩ := sur v
    rw [hf]
    exact i.isLt

/-! ## Packaging the local certificates -/

abbrev Row (M t u : ℕ) := Label M × Fin (t+1) × Fin u

theorem row_card (M t u X : ℕ) (hX : 2 ≤ X) (h : M ≤ X)
    (ht : t + 1 ≤ X^2) (hu : u ≤ X^2) :
    Nat.card (Row M t u) ≤ X^10 := by
  simp only [Row, Label, Port, Nat.card_prod, Nat.card_fin]
  have b : 4 ≤ X^2 := Nat.pow_le_pow_left hX 2
  calc
    _ ≤ X * X^2 * (X^2 * X^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul h b) (Nat.mul_le_mul ht hu)
    _ = X^7 := by simp only [← pow_add]; rw [show X * X^2 = X^(2+1) by rw [pow_succ X 2, mul_comm], ←pow_add]
    _ ≤ X^10 := Nat.pow_le_pow_right (by omega) (by decide)

variable {t u : ℕ}

def read (e : Env (Row M t u)) (i : Port) : ℕ :=
  if sends (e.nbr i).1.1 (e.nbr i).2 then (e.nbr i).1.2.1.val else 0

def Check (e : Env (Row M t u)) (r : Bool) (w : ℕ) : Prop :=
  Test (e.map Prod.fst) r ∧ e.self.2.1.val = w + ∑ i, read e i

def CountCheck (e : Env (Row M t u)) (r : Bool) (w : ℕ) : Prop :=
  Check e r w ∧
  (r = true → e.self.2.2.val = e.self.2.1.val) ∧
  ∀ i, e.self.2.2 = (e.nbr i).1.2.2

def NameCheck (e : Env (Row M t u)) (r : Bool) : Prop :=
  Check e r 1 ∧
  (r = true → e.self.2.2.val = 0) ∧
  ∀ i, sends (e.nbr i).1.1 (e.nbr i).2 →
    (e.nbr i).1.2.2.val = e.self.2.2.val + (1 + ∑ j, if j < i then read e j else 0)

theorem checked (c : V → Row M t u)
    (h : ∀ v, Check (G.env c v) (root v) (wt v)) :
    Valid G root (fun v => (c v).1) ∧
    Totals G (fun v => (c v).1) wt (fun v => (c v).2.1.val) :=
  ⟨fun v => (h v).1, fun v => (h v).2⟩

theorem checkedPrefix (c : V → Row M t u)
    (h : ∀ v, NameCheck (G.env c v) (root v)) :
    Prefix G root (fun v => (c v).1) (fun v => (c v).2.1.val) (fun v => (c v).2.2.val) :=
  fun v => (h v).2

theorem count [Fintype V] (c : V → Row M t u)
    (hr : ∃! x, root x = true)
    (h : ∀ v, CountCheck (G.env c v) (root v) (wt v)) (v : V) :
    (c v).2.2.val = ∑ u, wt u := by
  obtain ⟨hp, ht⟩ := checked (wt := wt) c fun v => (h v).1
  obtain ⟨r, er, _⟩ := id hr
  have const := (hp.preconn hr v r).const (fun x => (c x).2.2)
    (fun d => (h d.1).2.2 d.2)

  exact (congrArg Fin.val const).trans (((h r).2.1 er).trans (ht.root_val hp hr r er))

/-  Local certificate for sums. -/
def sumScheme (M B : ℕ) : SumScheme M B where
  alphabet := Row M (M*B) (M*B+1)
  finite := inferInstance
  card := by
    have ht : M*B + 1 ≤ (M+B+2)^2 := by rw [pow_two, mul_add, mul_add, add_mul, add_mul, add_mul, add_mul]; omega
    exact row_card _ _ _ _ (by omega) (by omega) ht ht
  test := CountCheck
  total r := r.2.2.val
  valid {V} _ G root hm hr hg wt hw := by
    let := Fintype.ofFinite V
    have hb : ∑ u, wt u ≤ M*B := calc
      _ ≤ ∑ _u : V, B := Finset.sum_le_sum fun u _ => hw u
      _ ≤ _ := by simpa [Nat.card_eq_fintype_card] using Nat.mul_le_mul_right B hm
    obtain ⟨p, hp⟩ := exists_valid hm hg hr
    obtain ⟨s, ht, uniq⟩ := totals hp wt
    let c (v : V) : Row M (M*B) (M*B+1) :=
      (p v, ⟨s v, Nat.lt_succ_of_le ((ht.bound hp hr v).trans hb)⟩, ⟨_, Nat.lt_succ_of_le hb⟩)
    refine ⟨c, fun v => ⟨⟨hp v, ht v⟩, fun e => (ht.root_val hp hr v e).symm, fun _ => rfl⟩, ?_⟩
    intro b hb'
    obtain ⟨hp', ht'⟩ := checked (wt := wt) b fun v => (hb' v).1
    have p_eq := hp'.unique hp

    rw [p_eq] at ht'
    exact funext fun v => Prod.ext (congrFun p_eq v)
      (Prod.ext (Fin.ext (congrFun (uniq _ ht') v)) (Fin.ext (count b hr hb' v)))
  sound _ _ hr _ b hb' v := count b hr hb' v

/-  Number-and-connect certificate. -/
def nameScheme (M : ℕ) : NameScheme M where
  alphabet := Row M M M
  finite := inferInstance
  card := by
    have ht : M+1 ≤ (M+2)^2 := by rw [pow_two, mul_add]; omega
    exact row_card _ _ _ _ (by omega) (by omega) ht (by omega)
  test := NameCheck
  name r := r.2.2
  valid {V} _ G root hm hr hg := by
    let := Fintype.ofFinite V
    obtain ⟨p, hp⟩ := exists_valid hm hg hr
    obtain ⟨s, ht, uniq⟩ := totals hp (fun _ => 1)
    obtain ⟨n, hn⟩ := prefix_exists hp s
    have rangeS (v) : s v < M+1 := by
      have hs := ht.bound hp hr v
      simpa [Nat.card_eq_fintype_card] using Nat.lt_succ_of_le
        ((show s v ≤ Nat.card V by simpa [Nat.card_eq_fintype_card] using hs).trans hm)
    let c (v) : Row M M M := (p v, ⟨s v, rangeS v⟩,
      ⟨n v, lt_of_lt_of_le ((hn.numbering hp ht hr).2 v) hm⟩)
    refine ⟨c, fun v => ⟨⟨hp v, ht v⟩, hn v⟩, ?_⟩
    intro b hb
    obtain ⟨hp', ht'⟩ := checked (wt := fun _ => 1) b fun v => (hb v).1
    have p_eq := hp'.unique hp
    rw [p_eq] at ht'
    have s_eq := uniq _ ht'
    have hn' := checkedPrefix b hb
    rw [p_eq, s_eq] at hn'

    exact funext fun v => Prod.ext (congrFun p_eq v)
      (Prod.ext (Fin.ext (congrFun s_eq v)) (Fin.ext (congrFun (hn'.unique hp hn) v)))
  sound {V} _ G root hr c hc := by
    let := Fintype.ofFinite V
    obtain ⟨hp, ht⟩ := checked (wt := fun _ => 1) c fun v => (hc v).1
    have hn := checkedPrefix c hc
    have inj : Injective (fun v => (c v).2.2) :=
      fun _ _ e => (hn.numbering hp ht hr).1 (congrArg Fin.val e)
    exact ⟨hp.preconn hr, inj, by simpa using Nat.card_le_card_of_injective _ inj⟩
  rooted G root c hc v := by
    obtain ⟨hp, ht⟩ := checked (wt := fun _ => 1) c fun v => (hc v).1
    obtain ⟨r, er, _⟩ := (hp.path v).reached
    exact ⟨r, er⟩

end Parent
end Separator

theorem HasNames.assemblyStep : HasNames :=
  ⟨fun M => ⟨Separator.Parent.nameScheme M⟩, fun M B => ⟨Separator.Parent.sumScheme M B⟩⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal

end
end
end
end

