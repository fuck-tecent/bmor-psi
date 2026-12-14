import Mathlib.Tactic.NormNum
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part017MesoSpec
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part026SoupCalculus
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part037DSLGrid
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part038PhaseBProfile

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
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

/-- The compressed kits approximate at each profile, including the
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
