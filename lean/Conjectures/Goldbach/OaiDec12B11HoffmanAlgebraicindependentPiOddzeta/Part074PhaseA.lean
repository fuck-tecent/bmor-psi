import Mathlib.Tactic.NormNum
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part007DSLLogic
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part017MesoSpec
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part026SoupCalculus
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part037DSLGrid
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part057PhaseBRows
import Conjectures.Goldbach.OaiDec12B11HoffmanAlgebraicindependentPiOddzeta.Part066SeparatorNumeric

/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances and arithmetic certificates explicit, and updating proofs.
Source module names appear below.
-/

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseALoomHost
section

/-!
# Local descriptions after wiring the kits

Small kits give fast looms (no knowledge of the internal construction
of the kits needed). We check local operations on bits:

* Any function of O(1) tile records can be done by table lookup.
* Headers are longer; the preamble test is a conjunction over positions.
* For linkage across a cable we also check the correct neighboring pid.
  It's fine to try all *axes*, not all *slots*. The raw slot index doesn't
  actually have to be extracted.
* Arithmetic on clipping parameters only needs modest bit budgets.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Bus

variable {s : Scale}

/-- The required Kit size bounds. -/
structure Small (B : Bus s) : Prop where
  dim : Nat.card B.D ≤ s.B 1
  rows : Nat.card B.kit.R ≤ 2^(s.B 200)
  charge (r : B.kit.R) (d : B.D) : |B.kit.charge r d| ≤ 2^(s.B 1)
  slope (d : B.D) : |B.gate.slope d| ≤ 1
  limit (d : B.D) : |B.gate.limit d| ≤ s.D

variable {B : Bus s}

open Codec

abbrev recordCodec (B : Bus s) : Codec B.Record :=
  s.headerCodec.prod (tiny _)

namespace Small

theorem tile_len (h : B.Small) : (tiny B.kit.R).len ≤ s.B 200 := by
  rw [len_tiny, Nat.clog_le_iff_le_pow (by decide)]
  exact h.rows

theorem narrow (h : B.Small) : (tiny B.kit.R).len ≤ max 4 (s.mesoWidth) :=
  le_trans (by exact (Nat.le_trans (BoundCore.R_trans true (tiny B.kit.R).len (s.B 200) (BoundCore.v s ⟨0,200,0,1⟩) (tile_len
      h) (BoundCore.R_of_eq true (s.B 200) (BoundCore.v s ⟨0,200,0,1⟩) (BoundCore.v_B s 200))) (Nat.le_trans
      (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,200,0,1⟩ ⟨0,1000,0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq
      false (s.B 1000) (BoundCore.v s ⟨0,1000,0,1⟩) (BoundCore.v_B s 1000))))) (le_max_right _ (s.mesoWidth))

variable {σ : Type} {S : Signals σ}

theorem preamble (h : B.Small) {r : σ → B.Record} (hr : B.recordCodec.Easy (s.mesoWidth) S 0 r) :
    Test (s.mesoWidth) S (s.B (10^9)) (fun x => B.Preamble (r x)) := by
  have first (a) : Bit (s.mesoWidth) S 0 (fun x => s.headerBit (r x).1 a) := hr.fst _
  let check (a) := (hr.snd.gate_test h.narrow (fun t => B.kit.terminal t = some (s.early a))).imp
    ((hr.snd.gate h.narrow B.kit.bit).eq (first a))
  have hl : s.headerLen ≤ 3*s.L+2 := s.header_len
  exact (Test.all check).mono (by
    rw [Nat.card_fin, Nat.mul_zero]
    exact (Nat.le_trans (by
          exact BoundCore.R_mul s true s.headerLen (0 + 1 + (0 + 1 + 0 + 1) + 1 + 1) ⟨0,1000000,0,4⟩ ⟨0,0,0,5⟩
            (BoundCore.R_trans true s.headerLen (3 * s.L + 2) (BoundCore.v s ⟨0,1000000,0,4⟩) hl (BoundCore.R_add
            s true (3 * s.L) 2 ⟨0,1000000,0,3⟩ 3 1 (by
              exact BoundCore.R_mul s true 3 s.L ⟨0,0,0,3⟩ ⟨0,1000000,0,1⟩ (BoundCore.R_of_eq true 3 (BoundCore.v
                s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v
                s ⟨0,1000000,0,1⟩) (BoundCore.v_B s 1000000))) (BoundCore.R_trans true 2 (BoundCore.v
            s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩)
            (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000,0,1⟩ (by decide +kernel))))))
            (BoundCore.R_add s true (0 + 1 + (0 + 1 + 0 + 1) + 1) 1 ⟨0,0,0,4⟩ 4 1 (BoundCore.R_add s true
            (0 + 1 + (0 + 1 + 0 + 1)) 1 ⟨0,0,0,3⟩ 3 1 (BoundCore.R_add s true (0 + 1) (0 + 1 + 0 + 1)
            ⟨0,0,0,1⟩ 1 2 (BoundCore.R_add s true 0 1 ⟨0,0,0,0⟩ 0 1 (BoundCore.R_of_eq true 0 (BoundCore.v
            s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
            s 1))) (BoundCore.R_add s true (0 + 1 + 0) 1 ⟨0,0,0,1⟩ 1 1 (BoundCore.R_add s true (0 + 1)
            0 ⟨0,0,0,1⟩ 1 0 (BoundCore.R_add s true 0 1 ⟨0,0,0,0⟩ 0 1 (BoundCore.R_of_eq true 0 (BoundCore.v
            s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
            s 1))) (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0))) (BoundCore.R_of_eq
            true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)))) (BoundCore.R_of_eq true 1 (BoundCore.v
            s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1))) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
            s 1)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,1000000,0,20⟩ ⟨0,(10^9),0,1⟩
        (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 9)) (BoundCore.v s ⟨0,(10^9),0,1⟩) (BoundCore.v_B
        s (10^9))))))

theorem link (h : B.Small) {d d' : σ → Dart B.Record}
    (hd : (B.recordCodec.prod port).Easy (s.mesoWidth) S 0 d)
    (hd' : (B.recordCodec.prod port).Easy (s.mesoWidth) S 0 d') :
    Test (s.mesoWidth) S (s.B (10^10)) (fun x => B.Linked (d x) (d' x)) := by
  have tiles := (hd.fst.snd.prod hd.snd).prod (hd'.fst.snd.prod hd'.snd)
  have hr := hd.fst.fst
  have hr' := hd'.fst.fst
  have gate (p : Dart B.kit.R × Dart B.kit.R → Prop) :
      Test (s.mesoWidth) S 1 (fun x => p (B.forget (d x), B.forget (d' x))) :=
    (tiles.gate_test (by
      apply le_trans _ (le_max_right _ _)
      simp only [len_prod, len_port]
      change (tiny B.kit.R).len + 2 + ((tiny B.kit.R).len + 2) ≤ (s.mesoWidth)
      exact (Nat.le_trans (BoundCore.R_add s true ((tiny B.kit.R).len + 2) ((tiny B.kit.R).len + 2) ⟨0,200,0,2⟩
          2 2 (BoundCore.R_add s true (tiny B.kit.R).len 2 ⟨0,200,0,1⟩ 1 1 (BoundCore.R_trans true (tiny
          B.kit.R).len (s.B 200) (BoundCore.v s ⟨0,200,0,1⟩) (tile_len h) (BoundCore.R_of_eq true (s.B
          200) (BoundCore.v s ⟨0,200,0,1⟩) (BoundCore.v_B s 200))) (BoundCore.R_trans true 2 (BoundCore.v
          s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,200,0,1⟩) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩)
          (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,200,0,1⟩ (by decide +kernel)))))
          (BoundCore.R_add s true (tiny B.kit.R).len 2 ⟨0,200,0,1⟩ 1 1 (BoundCore.R_trans true (tiny B.kit.R).len
          (s.B 200) (BoundCore.v s ⟨0,200,0,1⟩) (tile_len h) (BoundCore.R_of_eq true (s.B 200) (BoundCore.v
          s ⟨0,200,0,1⟩) (BoundCore.v_B s 200))) (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v
          s ⟨0,200,0,1⟩) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt
          (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,200,0,1⟩ (by decide +kernel)))))) (Nat.le_trans (Nat.le_of_lt
          (BoundCore.lt_of_dom s ⟨0,200,0,4⟩ ⟨0,1000,0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false
          (s.B 1000) (BoundCore.v s ⟨0,1000,0,1⟩) (BoundCore.v_B s 1000))))) p).mono (by simp)
  have outer (i) :=
    (gate (fun a => B.Bridge a.1 a.2 i)).and
      ((hr'.fst.eq (s.easy_neighbor hr.fst i)).and (hr'.snd.snd.eq hr.snd.snd))
  have inner := (gate (fun a => B.Internal a.1 a.2)).and (hr'.eq hr)
  exact (inner.or (Test.ex outer)).mono (by
    rw [Nat.card_fin]
    exact (Nat.le_trans (BoundCore.R_add s true (1 + s.headerCodec.len * (0 + 0 + 2) + 1 + s.L * (1 + (s.pidCodec.len
        * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2) + 1) + 1 + 1)) 1 ⟨0,2000000,0,14⟩ 14 1 (BoundCore.R_add
        s true (1 + s.headerCodec.len * (0 + 0 + 2) + 1) (s.L * (1 + (s.pidCodec.len * (0 + (0 + 1) +
        2) + s.pinCodec.len * (0 + 0 + 2) + 1) + 1 + 1)) ⟨0,2000000,0,1⟩ 1 13 (BoundCore.R_trans true
        (1 + s.headerCodec.len * (0 + 0 + 2) + 1) (BoundCore.v s ⟨0,1000000,0,10⟩) (BoundCore.v s ⟨0,2000000,0,1⟩)
        (BoundCore.R_add s true (1 + s.headerCodec.len * (0 + 0 + 2)) 1 ⟨0,1000000,0,9⟩ 9 1 (BoundCore.R_add
        s true 1 (s.headerCodec.len * (0 + 0 + 2)) ⟨0,1000000,0,1⟩ 1 8 (BoundCore.R_trans true 1 (BoundCore.v
        s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩)
        (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (by decide +kernel))))
        (by
          exact BoundCore.R_mul s true s.headerCodec.len (0 + 0 + 2) ⟨0,1000000,0,4⟩ ⟨0,0,0,2⟩ (BoundCore.R_trans
            true s.headerCodec.len (3 * s.L + 2) (BoundCore.v s ⟨0,1000000,0,4⟩) (Scale.header_len s)
            (BoundCore.R_add s true (3 * s.L) 2 ⟨0,1000000,0,3⟩ 3 1 (by
              exact BoundCore.R_mul s true 3 s.L ⟨0,0,0,3⟩ ⟨0,1000000,0,1⟩ (BoundCore.R_of_eq true 3 (BoundCore.v
                s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v
                s ⟨0,1000000,0,1⟩) (BoundCore.v_B s 1000000))) (BoundCore.R_trans true 2 (BoundCore.v
            s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩)
            (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000,0,1⟩ (by decide +kernel))))))
            (BoundCore.R_add s true (0 + 0) 2 ⟨0,0,0,0⟩ 0 2 (BoundCore.R_add s true 0 0 ⟨0,0,0,0⟩ 0 0
            (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq
            true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0))) (BoundCore.R_of_eq true 2 (BoundCore.v
            s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
        (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
        s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (by decide +kernel))))) (Nat.le_of_lt
        (BoundCore.lt_of_dom s ⟨0,1000000,0,10⟩ ⟨0,2000000,0,1⟩ (by decide +kernel)))) (by
          exact BoundCore.R_mul s true s.L (1 + (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len *
            (0 + 0 + 2) + 1) + 1 + 1) ⟨0,1000000,0,1⟩ ⟨0,1000000,0,13⟩ (BoundCore.R_of_eq true (s.B 1000000)
            (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.v_B s 1000000)) (BoundCore.R_add s true (1 + (s.pidCodec.len
            * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2) + 1) + 1) 1 ⟨0,1000000,0,12⟩ 12 1 (BoundCore.R_add
            s true (1 + (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2) + 1)) 1 ⟨0,1000000,0,11⟩
            11 1 (BoundCore.R_add s true 1 (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 +
            0 + 2) + 1) ⟨0,1000000,0,1⟩ 1 10 (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v
            s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s
            1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (by decide +kernel))))
            (BoundCore.R_add s true (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2))
            1 ⟨0,1000000,0,9⟩ 9 1 (BoundCore.R_add s true (s.pidCodec.len * (0 + (0 + 1) + 2)) (s.pinCodec.len
            * (0 + 0 + 2)) ⟨0,1000000,0,3⟩ 3 6 (by
              exact BoundCore.R_mul s true s.pidCodec.len (0 + (0 + 1) + 2) ⟨0,1000000,0,1⟩ ⟨0,0,0,3⟩
                (BoundCore.R_trans true s.pidCodec.len s.L (BoundCore.v s ⟨0,1000000,0,1⟩) (Eq.le (Scale.pid_len
                s)) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.v_B
                s 1000000))) (BoundCore.R_add s true (0 + (0 + 1)) 2 ⟨0,0,0,1⟩ 1 2 (BoundCore.R_add s
                true 0 (0 + 1) ⟨0,0,0,0⟩ 0 1 (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit
                s 0)) (BoundCore.R_add s true 0 1 ⟨0,0,0,0⟩ 0 1 (BoundCore.R_of_eq true 0 (BoundCore.v
                s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩)
                (BoundCore.v_lit s 1)))) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit
                s 2)))) (by
              exact BoundCore.R_mul s true s.pinCodec.len (0 + 0 + 2) ⟨0,1000000,0,3⟩ ⟨0,0,0,2⟩ (BoundCore.R_trans
                true s.pinCodec.len (2 * s.L + 1) (BoundCore.v s ⟨0,1000000,0,3⟩) (Scale.pin_len s) (BoundCore.R_add
                s true (2 * s.L) 1 ⟨0,1000000,0,2⟩ 2 1 (by
                  exact BoundCore.R_mul s true 2 s.L ⟨0,0,0,2⟩ ⟨0,1000000,0,1⟩ (BoundCore.R_of_eq true
                    2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (BoundCore.R_of_eq true (s.B 1000000)
                    (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.v_B s 1000000))) (BoundCore.R_trans true
                1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq true 1
                (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s
                ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (by decide +kernel)))))) (BoundCore.R_add s true (0 + 0) 2 ⟨0,0,0,0⟩
                0 2 (BoundCore.R_add s true 0 0 ⟨0,0,0,0⟩ 0 0 (BoundCore.R_of_eq true 0 (BoundCore.v s
                ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩)
                (BoundCore.v_lit s 0))) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit
                s 2))))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,1000000,0,1⟩)
            (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
            s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (by decide +kernel)))))) (BoundCore.R_trans true 1 (BoundCore.v
            s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩)
            (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (by decide +kernel)))))
            (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq
            true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
            s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (by decide +kernel))))))) (BoundCore.R_trans true 1 (BoundCore.v
        s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,2000000,0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩)
        (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,2000000,0,1⟩ (by decide +kernel)))))
        (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,2000000,0,15⟩ ⟨0,(10^10),0,1⟩ (by decide +kernel)))
        (BoundCore.R_of_eq false (s.B (10 ^ 10)) (BoundCore.v s ⟨0,(10^10),0,1⟩) (BoundCore.v_B s (10^10))))))

theorem test (h : B.Small) :
    Test (s.mesoWidth) B.recordCodec.env.src (s.loomBudget) B.loom.test := by
  have hr : B.recordCodec.env.Easy (s.mesoWidth) B.recordCodec.env.src 0 id := .id _
  exact ((h.preamble hr.self).and
    (Test.all fun i => h.link (hr.self.prod (.const i)) (hr.nbr i))).mono (by
      rw [Nat.card_fin]; exact (Nat.le_trans (BoundCore.R_add s true (s.B (10 ^ 9) + 4 * (s.B (10 ^ 10) + 1)) 1 ⟨0,(10^10),0,9⟩
          9 1 (BoundCore.R_add s true (s.B (10 ^ 9)) (4 * (s.B (10 ^ 10) + 1)) ⟨0,(10^10),0,1⟩ 1 8 (BoundCore.R_trans
          true (s.B (10 ^ 9)) (BoundCore.v s ⟨0,(10^9),0,1⟩) (BoundCore.v s ⟨0,(10^10),0,1⟩) (BoundCore.R_of_eq
          true (s.B (10 ^ 9)) (BoundCore.v s ⟨0,(10^9),0,1⟩) (BoundCore.v_B s (10^9))) (Nat.le_of_lt (BoundCore.lt_of_dom
          s ⟨0,(10^9),0,1⟩ ⟨0,(10^10),0,1⟩ (by decide +kernel)))) (by
            exact BoundCore.R_mul s true 4 (s.B (10 ^ 10) + 1) ⟨0,0,0,4⟩ ⟨0,(10^10),0,2⟩ (BoundCore.R_of_eq
              true 4 (BoundCore.v s ⟨0,0,0,4⟩) (BoundCore.v_lit s 4)) (BoundCore.R_add s true (s.B (10
              ^ 10)) 1 ⟨0,(10^10),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 10)) (BoundCore.v s ⟨0,(10^10),0,1⟩)
              (BoundCore.v_B s (10^10))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v
              s ⟨0,(10^10),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
              s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^10),0,1⟩ (by decide +kernel)))))))
          (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^10),0,1⟩) (BoundCore.R_of_eq
          true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s
          ⟨0,0,0,1⟩ ⟨0,(10^10),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
          s ⟨0,(10^10),0,10⟩ ⟨0,(10^20),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^
          20)) (BoundCore.v s ⟨0,(10^20),0,1⟩) (BoundCore.v_B s (10^20))))))

theorem pin_bound (i : s.Pin) : (i.val : ℤ).natAbs ≤ s.D := by
  simpa using Nat.le_of_lt_succ i.isLt

theorem step_bound (h : B.Small) (i : s.Pin) (d : B.D) :
    (B.gate.slope d * s.shift i).natAbs ≤ s.D := by
  rw [Int.natAbs_mul, Scale.shift, Int.natAbs_neg]
  have h₁ : (B.gate.slope d).natAbs ≤ 1 := by
    apply Int.ofNat_le.mp; simpa using h.slope d
  exact (Nat.mul_le_mul h₁ (pin_bound i)).trans_eq (Nat.one_mul _)

theorem offset_bound (h : B.Small) (i : s.Pin) (d : B.D) :
    (B.offset i d).natAbs ≤ s.D + s.D := by
  have h₂ : (B.gate.limit d).natAbs ≤ s.D := by
    apply Int.ofNat_le.mp; simpa using h.limit d
  exact (Int.natAbs_sub_le ..).trans (Nat.add_le_add (h.step_bound i d) h₂)

theorem charge_tile (h : B.Small) (t : B.kit.R) (d : B.D) :
    (B.kit.charge t d).natAbs ≤ 2^(s.B 1) := by
  have : ((B.kit.charge t d).natAbs : ℤ) ≤ ((2^(s.B 1) : ℕ) : ℤ) := by
    simpa using h.charge t d
  exact Int.ofNat_le.mp this

theorem exp_bound (h : B.Small) (r : B.Record) :
    (B.loom.exp r).natAbs ≤ 2^(s.B (10^9)) := by
  have hs : (B.bonus s.shift r).natAbs ≤ s.D := by
    rw [bonus]
    split
    · rw [Scale.shift, Int.natAbs_neg]
      exact pin_bound _
    · exact Nat.zero_le _
  exact (Int.natAbs_add_le ..).trans
    ((Nat.add_le_add hs (h.charge_tile ..)).trans (by exact (Nat.le_trans (BoundCore.R_trans true (s.D + 2 ^ s.B 1) (Nat.pow 2 ((BoundCore.v s ⟨0,1000000,0,2⟩).add
        1)) (Nat.pow 2 (BoundCore.v s ⟨0,1000000,0,3⟩)) (BoundCore.L_add s.D (2 ^ s.B 1) (BoundCore.v
        s ⟨0,1000000,0,2⟩) (by
          exact BoundCore.L_pow s true s.N 2 ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (BoundCore.R_of_eq true s.N (Nat.pow
            2 (BoundCore.v s ⟨0,1000000,0,1⟩)) (BoundCore.L_N s)) (BoundCore.R_of_eq true 2 (BoundCore.v
            s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2))) (BoundCore.R_trans true (2 ^ s.B 1) (Nat.pow 2 (BoundCore.v
        s ⟨0,1,0,1⟩)) (Nat.pow 2 (BoundCore.v s ⟨0,1000000,0,2⟩)) (by
          exact BoundCore.L_pow s true 2 (s.B 1) ⟨0,0,0,1⟩ ⟨0,1,0,1⟩ (BoundCore.L_lit_hi s 2 1 (by decide +kernel))
            (BoundCore.R_of_eq true (s.B 1) (BoundCore.v s ⟨0,1,0,1⟩) (BoundCore.v_B s 1))) (Nat.le_of_lt
        (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,1,0,1⟩ ⟨0,1000000,0,2⟩ (by decide +kernel)))))) (BoundCore.R_two
        true ((BoundCore.v s ⟨0,1000000,0,2⟩).add 1) (BoundCore.v s ⟨0,1000000,0,3⟩) (BoundCore.R_add
        s true (BoundCore.v s ⟨0,1000000,0,2⟩) 1 ⟨0,1000000,0,2⟩ 2 1 (Nat.le_refl (BoundCore.v s ⟨0,1000000,0,2⟩))
        (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq
        true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩
        ⟨0,1000000,0,1⟩ (by decide +kernel))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom
        s ⟨0,1000000,0,3⟩ ⟨0,(10^9),0,1⟩ (by decide +kernel)))) (by
          exact BoundCore.L_pow s false 2 (s.B (10 ^ 9)) ⟨0,0,0,1⟩ ⟨0,(10^9),0,1⟩ (BoundCore.L_lit_lo
            s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (10 ^ 9)) (BoundCore.v s ⟨0,(10^9),0,1⟩)
            (BoundCore.v_B s (10^9))))))))

theorem charge_bound (h : B.Small) (r : B.Record) (d : B.D) :
    (B.loom.charge r d).natAbs ≤ 2^(s.B (10^9)) := by
  have hs : (B.bonus B.offset r d).natAbs ≤ s.D+s.D := by
    rw [bonus]
    split
    · exact h.offset_bound ..
    · exact Nat.zero_le _
  exact (Int.natAbs_add_le ..).trans
    ((Nat.add_le_add (h.charge_tile ..) hs).trans (by exact (Nat.le_trans (BoundCore.R_trans true (2 ^ s.B 1 + (s.D + s.D)) (Nat.pow 2 ((BoundCore.v s ⟨0,1000000,0,3⟩).add
        1)) (Nat.pow 2 (BoundCore.v s ⟨0,1000000,0,4⟩)) (BoundCore.L_add (2 ^ s.B 1) (s.D + s.D) (BoundCore.v
        s ⟨0,1000000,0,3⟩) (BoundCore.R_trans true (2 ^ s.B 1) (Nat.pow 2 (BoundCore.v s ⟨0,1,0,1⟩)) (Nat.pow
        2 (BoundCore.v s ⟨0,1000000,0,3⟩)) (by
          exact BoundCore.L_pow s true 2 (s.B 1) ⟨0,0,0,1⟩ ⟨0,1,0,1⟩ (BoundCore.L_lit_hi s 2 1 (by decide +kernel))
            (BoundCore.R_of_eq true (s.B 1) (BoundCore.v s ⟨0,1,0,1⟩) (BoundCore.v_B s 1))) (Nat.le_of_lt
        (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,1,0,1⟩ ⟨0,1000000,0,3⟩ (by decide +kernel))))) (BoundCore.R_trans
        true (s.D + s.D) (Nat.pow 2 ((BoundCore.v s ⟨0,1000000,0,2⟩).add 1)) (Nat.pow 2 (BoundCore.v s
        ⟨0,1000000,0,3⟩)) (BoundCore.L_add s.D s.D (BoundCore.v s ⟨0,1000000,0,2⟩) (by
          exact BoundCore.L_pow s true s.N 2 ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (BoundCore.R_of_eq true s.N (Nat.pow
            2 (BoundCore.v s ⟨0,1000000,0,1⟩)) (BoundCore.L_N s)) (BoundCore.R_of_eq true 2 (BoundCore.v
            s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2))) (by
          exact BoundCore.L_pow s true s.N 2 ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (BoundCore.R_of_eq true s.N (Nat.pow
            2 (BoundCore.v s ⟨0,1000000,0,1⟩)) (BoundCore.L_N s)) (BoundCore.R_of_eq true 2 (BoundCore.v
            s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)))) (BoundCore.R_two true ((BoundCore.v s ⟨0,1000000,0,2⟩).add
        1) (BoundCore.v s ⟨0,1000000,0,3⟩) (BoundCore.R_add s true (BoundCore.v s ⟨0,1000000,0,2⟩) 1 ⟨0,1000000,0,2⟩
        2 1 (Nat.le_refl (BoundCore.v s ⟨0,1000000,0,2⟩)) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
        (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
        s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (by decide +kernel))))))))
        (BoundCore.R_two true ((BoundCore.v s ⟨0,1000000,0,3⟩).add 1) (BoundCore.v s ⟨0,1000000,0,4⟩)
        (BoundCore.R_add s true (BoundCore.v s ⟨0,1000000,0,3⟩) 1 ⟨0,1000000,0,3⟩ 3 1 (Nat.le_refl (BoundCore.v
        s ⟨0,1000000,0,3⟩)) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,1000000,0,1⟩)
        (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (by decide +kernel))))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt
        (BoundCore.lt_of_dom s ⟨0,1000000,0,4⟩ ⟨0,(10^9),0,1⟩ (by decide +kernel)))) (by
          exact BoundCore.L_pow s false 2 (s.B (10 ^ 9)) ⟨0,0,0,1⟩ ⟨0,(10^9),0,1⟩ (BoundCore.L_lit_lo
            s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (10 ^ 9)) (BoundCore.v s ⟨0,(10^9),0,1⟩)
            (BoundCore.v_B s (10^9))))))))

theorem fast (h : B.Small) : B.loom.Fast B.recordCodec := by
  let src := B.recordCodec.src
  have r : B.recordCodec.Easy (s.mesoWidth) src 0 id := .id _
  have mark : Bit (s.mesoWidth) src 1 (fun t => B.marked t.2) :=
    (r.snd.gate h.narrow B.marked).mono (by rw [Nat.mul_zero])
  have anchor : Test (s.mesoWidth) src (s.B (10^9)) (fun t => B.marked t.2 ∧ t.1.1 = s.origin) :=
    (mark.test.and (r.fst.fst.eq_const s.origin)).mono (by
      rw [s.pid_len]
      exact (Nat.le_trans (BoundCore.R_add s true (1 + s.L * (0 + 2)) 1 ⟨0,1000000,0,3⟩ 3 1 (BoundCore.R_add
          s true 1 (s.L * (0 + 2)) ⟨0,1000000,0,1⟩ 1 2 (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
          (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
          s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (by decide +kernel))))
          (by
            exact BoundCore.R_mul s true s.L (0 + 2) ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (BoundCore.R_of_eq true
              (s.B 1000000) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.v_B s 1000000)) (BoundCore.R_add
              s true 0 2 ⟨0,0,0,0⟩ 0 2 (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit
              s 0)) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2))))) (BoundCore.R_trans
          true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v
          s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩
          (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,1000000,0,4⟩ ⟨0,(10^9),0,1⟩
          (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 9)) (BoundCore.v s ⟨0,(10^9),0,1⟩)
          (BoundCore.v_B s (10^9))))))
  have shift : Digits (s.mesoWidth) src (s.B (10^10)) (fun t => s.shift t.1.2.2) :=
    (r.fst.snd.snd.fin_val.cast.neg (s.B (10^9))
      (fun _ => (pin_bound _).trans (by exact (Nat.le_trans (by
            exact BoundCore.L_pow s true s.N 2 ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (BoundCore.R_of_eq true s.N (Nat.pow
              2 (BoundCore.v s ⟨0,1000000,0,1⟩)) (BoundCore.L_N s)) (BoundCore.R_of_eq true 2 (BoundCore.v
              s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom
          s ⟨0,1000000,0,2⟩ ⟨0,(10^9),0,1⟩ (by decide +kernel)))) (by
            exact BoundCore.L_pow s false 2 (s.B (10 ^ 9)) ⟨0,0,0,1⟩ ⟨0,(10^9),0,1⟩ (BoundCore.L_lit_lo
              s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (10 ^ 9)) (BoundCore.v s ⟨0,(10^9),0,1⟩)
              (BoundCore.v_B s (10^9))))))))).mono (by exact (Nat.le_trans (by
            exact BoundCore.R_mul s true (s.B (10 ^ 9) + 2) (0 + 3) ⟨0,(10^9),0,2⟩ ⟨0,0,0,3⟩ (BoundCore.R_add
              s true (s.B (10 ^ 9)) 2 ⟨0,(10^9),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 9)) (BoundCore.v
              s ⟨0,(10^9),0,1⟩) (BoundCore.v_B s (10^9))) (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩)
              (BoundCore.v s ⟨0,(10^9),0,1⟩) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit
              s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,(10^9),0,1⟩ (by decide +kernel)))))
              (BoundCore.R_add s true 0 3 ⟨0,0,0,0⟩ 0 3 (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩)
              (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit
              s 3)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^9),0,6⟩ ⟨0,(10^10),0,1⟩
          (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 10)) (BoundCore.v s ⟨0,(10^10),0,1⟩)
          (BoundCore.v_B s (10^10))))))
  have offset (d : B.D) : Digits (s.mesoWidth) src (s.B (10^12)) (fun t => B.offset t.1.2.2 d) := by
    have a : Digits (s.mesoWidth) src 0 (fun _ => B.gate.slope d) := .const _
    have b : Digits (s.mesoWidth) src 0 (fun _ => B.gate.limit d) := .const _
    have c := a.mul shift (s.B (10^9)) (fun _ => (h.step_bound _ d).trans (by exact (Nat.le_trans (by
          exact BoundCore.L_pow s true s.N 2 ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (BoundCore.R_of_eq true s.N (Nat.pow
            2 (BoundCore.v s ⟨0,1000000,0,1⟩)) (BoundCore.L_N s)) (BoundCore.R_of_eq true 2 (BoundCore.v
            s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom
        s ⟨0,1000000,0,2⟩ ⟨0,(10^9),0,1⟩ (by decide +kernel)))) (by
          exact BoundCore.L_pow s false 2 (s.B (10 ^ 9)) ⟨0,0,0,1⟩ ⟨0,(10^9),0,1⟩ (BoundCore.L_lit_lo
            s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (10 ^ 9)) (BoundCore.v s ⟨0,(10^9),0,1⟩)
            (BoundCore.v_B s (10^9))))))))
    exact (c.sub b (s.B (10^9)) (fun _ => (h.offset_bound _ d).trans (by exact (Nat.le_trans (BoundCore.R_trans true (s.D + s.D) (Nat.pow 2 ((BoundCore.v s ⟨0,1000000,0,2⟩).add
        1)) (Nat.pow 2 (BoundCore.v s ⟨0,1000000,0,3⟩)) (BoundCore.L_add s.D s.D (BoundCore.v s ⟨0,1000000,0,2⟩)
        (by
          exact BoundCore.L_pow s true s.N 2 ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (BoundCore.R_of_eq true s.N (Nat.pow
            2 (BoundCore.v s ⟨0,1000000,0,1⟩)) (BoundCore.L_N s)) (BoundCore.R_of_eq true 2 (BoundCore.v
            s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2))) (by
          exact BoundCore.L_pow s true s.N 2 ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (BoundCore.R_of_eq true s.N (Nat.pow
            2 (BoundCore.v s ⟨0,1000000,0,1⟩)) (BoundCore.L_N s)) (BoundCore.R_of_eq true 2 (BoundCore.v
            s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)))) (BoundCore.R_two true ((BoundCore.v s ⟨0,1000000,0,2⟩).add
        1) (BoundCore.v s ⟨0,1000000,0,3⟩) (BoundCore.R_add s true (BoundCore.v s ⟨0,1000000,0,2⟩) 1 ⟨0,1000000,0,2⟩
        2 1 (Nat.le_refl (BoundCore.v s ⟨0,1000000,0,2⟩)) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩)
        (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
        s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (by decide +kernel)))))))
        (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,1000000,0,3⟩ ⟨0,(10^9),0,1⟩
        (by decide +kernel)))) (by
          exact BoundCore.L_pow s false 2 (s.B (10 ^ 9)) ⟨0,0,0,1⟩ ⟨0,(10^9),0,1⟩ (BoundCore.L_lit_lo
            s 2 1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (10 ^ 9)) (BoundCore.v s ⟨0,(10^9),0,1⟩)
            (BoundCore.v_B s (10^9))))))))).mono
      (by exact (Nat.le_trans (by
            exact BoundCore.R_mul s true (s.B (10 ^ 9) + 2) ((s.B (10 ^ 9) + 2) * (0 + s.B (10 ^ 10) +
              3 * (s.B (10 ^ 9) + 2)) + 0 + 3) ⟨0,(10^9),0,2⟩ ⟨0,(11*10^9),0,5⟩ (BoundCore.R_add s true
              (s.B (10 ^ 9)) 2 ⟨0,(10^9),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 9)) (BoundCore.v
              s ⟨0,(10^9),0,1⟩) (BoundCore.v_B s (10^9))) (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩)
              (BoundCore.v s ⟨0,(10^9),0,1⟩) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit
              s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,(10^9),0,1⟩ (by decide +kernel)))))
              (BoundCore.R_add s true ((s.B (10 ^ 9) + 2) * (0 + s.B (10 ^ 10) + 3 * (s.B (10 ^ 9) + 2))
              + 0) 3 ⟨0,(11*10^9),0,4⟩ 4 1 (BoundCore.R_add s true ((s.B (10 ^ 9) + 2) * (0 + s.B (10
              ^ 10) + 3 * (s.B (10 ^ 9) + 2))) 0 ⟨0,(11*10^9),0,4⟩ 4 0 (by
                exact BoundCore.R_mul s true (s.B (10 ^ 9) + 2) (0 + s.B (10 ^ 10) + 3 * (s.B (10 ^ 9)
                  + 2)) ⟨0,(10^9),0,2⟩ ⟨0,(10^10),0,2⟩ (BoundCore.R_add s true (s.B (10 ^ 9)) 2 ⟨0,(10^9),0,1⟩
                  1 1 (BoundCore.R_of_eq true (s.B (10 ^ 9)) (BoundCore.v s ⟨0,(10^9),0,1⟩) (BoundCore.v_B
                  s (10^9))) (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,(10^9),0,1⟩)
                  (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt
                  (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,(10^9),0,1⟩ (by decide +kernel))))) (BoundCore.R_add
                  s true (0 + s.B (10 ^ 10)) (3 * (s.B (10 ^ 9) + 2)) ⟨0,(10^10),0,1⟩ 1 1 (BoundCore.R_add
                  s true 0 (s.B (10 ^ 10)) ⟨0,(10^10),0,0⟩ 0 1 (BoundCore.R_trans true 0 (BoundCore.v
                  s ⟨0,0,0,0⟩) (BoundCore.v s ⟨0,(10^10),0,0⟩) (BoundCore.R_of_eq true 0 (BoundCore.v
                  s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s ⟨0,0,0,0⟩ ⟨0,(10^10),0,0⟩))
                  (BoundCore.R_of_eq true (s.B (10 ^ 10)) (BoundCore.v s ⟨0,(10^10),0,1⟩) (BoundCore.v_B
                  s (10^10)))) (BoundCore.R_trans true (3 * (s.B (10 ^ 9) + 2)) (BoundCore.v s ⟨0,(10^9),0,6⟩)
                  (BoundCore.v s ⟨0,(10^10),0,1⟩) (by
                    exact BoundCore.R_mul s true 3 (s.B (10 ^ 9) + 2) ⟨0,0,0,3⟩ ⟨0,(10^9),0,2⟩ (BoundCore.R_of_eq
                      true 3 (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (BoundCore.R_add s true
                      (s.B (10 ^ 9)) 2 ⟨0,(10^9),0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B (10 ^ 9)) (BoundCore.v
                      s ⟨0,(10^9),0,1⟩) (BoundCore.v_B s (10^9))) (BoundCore.R_trans true 2 (BoundCore.v
                      s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,(10^9),0,1⟩) (BoundCore.R_of_eq true 2 (BoundCore.v
                      s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,2⟩
                      ⟨0,(10^9),0,1⟩ (by decide +kernel)))))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^9),0,6⟩
                  ⟨0,(10^10),0,1⟩ (by decide +kernel)))))) (BoundCore.R_trans true 0 (BoundCore.v s ⟨0,0,0,0⟩)
              (BoundCore.v s ⟨0,(11*10^9),0,0⟩) (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit
              s 0)) (BoundCore.le_of_zeros s ⟨0,0,0,0⟩ ⟨0,(11*10^9),0,0⟩))) (BoundCore.R_trans true 3
              (BoundCore.v s ⟨0,0,0,3⟩) (BoundCore.v s ⟨0,(11*10^9),0,1⟩) (BoundCore.R_of_eq true 3 (BoundCore.v
              s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,3⟩ ⟨0,(11*10^9),0,1⟩
              (by decide +kernel)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(12*10^9),0,10⟩
          ⟨0,(10^12),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 12)) (BoundCore.v
          s ⟨0,(10^12),0,1⟩) (BoundCore.v_B s (10^12))))))
  have zero : Digits (s.mesoWidth) src 0 (fun _ => 0) := .const _
  have tile (d : B.D) : Digits (s.mesoWidth) src 1 (fun t => B.kit.charge t.2 d) :=
    (r.snd.gate_digits h.narrow (fun v => B.kit.charge v d)).mono (by rw [Nat.mul_zero])
  have le : 2^(s.B (10^9)) ≤ 2^(s.loomBudget) := by exact (Nat.le_trans (by
        exact BoundCore.L_pow s true 2 (s.B (10 ^ 9)) ⟨0,0,0,1⟩ ⟨0,(10^9),0,1⟩ (BoundCore.L_lit_hi s 2
          1 (by decide +kernel)) (BoundCore.R_of_eq true (s.B (10 ^ 9)) (BoundCore.v s ⟨0,(10^9),0,1⟩)
          (BoundCore.v_B s (10^9)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom
      s ⟨0,(10^9),0,1⟩ ⟨0,(10^20),0,1⟩ (by decide +kernel)))) (by
        exact BoundCore.L_pow s false 2 s.loomBudget ⟨0,0,0,1⟩ ⟨0,(10^20),0,1⟩ (BoundCore.L_lit_lo s 2
          1 (by decide +kernel)) (BoundCore.R_of_eq false (s.B (10 ^ 20)) (BoundCore.v s ⟨0,(10^20),0,1⟩)
          (BoundCore.v_B s (10^20))))))
  refine {
    dim := h.dim
    row_fast := (s.fast_headerCodec.prod (fast_short h.narrow)).mono
      (by exact (Nat.le_trans (BoundCore.R_add s true (s.B (10 ^ 9) + ((tiny B.kit.R).len + 1)) 1 ⟨0,(10^9),0,2⟩
          2 1 (BoundCore.R_add s true (s.B (10 ^ 9)) ((tiny B.kit.R).len + 1) ⟨0,(10^9),0,1⟩ 1 1 (BoundCore.R_of_eq
          true (s.B (10 ^ 9)) (BoundCore.v s ⟨0,(10^9),0,1⟩) (BoundCore.v_B s (10^9))) (BoundCore.R_trans
          true ((tiny B.kit.R).len + 1) (BoundCore.v s ⟨0,200,0,2⟩) (BoundCore.v s ⟨0,(10^9),0,1⟩) (BoundCore.R_add
          s true (tiny B.kit.R).len 1 ⟨0,200,0,1⟩ 1 1 (BoundCore.R_trans true (tiny B.kit.R).len (s.B
          200) (BoundCore.v s ⟨0,200,0,1⟩) (tile_len h) (BoundCore.R_of_eq true (s.B 200) (BoundCore.v
          s ⟨0,200,0,1⟩) (BoundCore.v_B s 200))) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v
          s ⟨0,200,0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt
          (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,200,0,1⟩ (by decide +kernel))))) (Nat.le_of_lt (BoundCore.lt_of_dom
          s ⟨0,200,0,2⟩ ⟨0,(10^9),0,1⟩ (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v
          s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^9),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩)
          (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^9),0,1⟩ (by decide +kernel)))))
          (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^9),0,3⟩ ⟨0,(10^20),0,1⟩ (by decide +kernel)))
          (BoundCore.R_of_eq false (s.B (10 ^ 20)) (BoundCore.v s ⟨0,(10^20),0,1⟩) (BoundCore.v_B s (10^20))))))
    test := h.test
    mark := mark.mono (s.B_pos _)
    label := (r.fst.fst.prod r.fst.snd.fst).mono (Nat.zero_le _)
    weight := (r.snd.gate_digits h.narrow B.kit.wt).mono (by rw [Nat.mul_zero]; exact (Nat.le_trans (BoundCore.R_add s true 0 1 ⟨0,0,0,0⟩ 0 1 (BoundCore.R_of_eq true 0 (BoundCore.v s
        ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit
        s 1))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^20),0,1⟩ (by decide +kernel)))
        (BoundCore.R_of_eq false (s.B (10 ^ 20)) (BoundCore.v s ⟨0,(10^20),0,1⟩) (BoundCore.v_B s (10^20))))))
    exp := ((Digits.ite anchor shift zero).add (tile B.gate.τ) (s.B (10^9)) h.exp_bound).mono (by exact (Nat.le_trans (by
          exact BoundCore.R_mul s true (s.B (10 ^ 9) + 2) (s.B (10 ^ 9) + s.B (10 ^ 10) + 0 + 1 + 1 +
            2) ⟨0,(10^9),0,2⟩ ⟨0,(10^10),0,5⟩ (BoundCore.R_add s true (s.B (10 ^ 9)) 2 ⟨0,(10^9),0,1⟩
            1 1 (BoundCore.R_of_eq true (s.B (10 ^ 9)) (BoundCore.v s ⟨0,(10^9),0,1⟩) (BoundCore.v_B s
            (10^9))) (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,(10^9),0,1⟩)
            (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom
            s ⟨0,0,0,2⟩ ⟨0,(10^9),0,1⟩ (by decide +kernel))))) (BoundCore.R_add s true (s.B (10 ^ 9) +
            s.B (10 ^ 10) + 0 + 1 + 1) 2 ⟨0,(10^10),0,4⟩ 4 1 (BoundCore.R_add s true (s.B (10 ^ 9) + s.B
            (10 ^ 10) + 0 + 1) 1 ⟨0,(10^10),0,3⟩ 3 1 (BoundCore.R_add s true (s.B (10 ^ 9) + s.B (10 ^
            10) + 0) 1 ⟨0,(10^10),0,2⟩ 2 1 (BoundCore.R_add s true (s.B (10 ^ 9) + s.B (10 ^ 10)) 0 ⟨0,(10^10),0,2⟩
            2 0 (BoundCore.R_add s true (s.B (10 ^ 9)) (s.B (10 ^ 10)) ⟨0,(10^10),0,1⟩ 1 1 (BoundCore.R_trans
            true (s.B (10 ^ 9)) (BoundCore.v s ⟨0,(10^9),0,1⟩) (BoundCore.v s ⟨0,(10^10),0,1⟩) (BoundCore.R_of_eq
            true (s.B (10 ^ 9)) (BoundCore.v s ⟨0,(10^9),0,1⟩) (BoundCore.v_B s (10^9))) (Nat.le_of_lt
            (BoundCore.lt_of_dom s ⟨0,(10^9),0,1⟩ ⟨0,(10^10),0,1⟩ (by decide +kernel)))) (BoundCore.R_of_eq
            true (s.B (10 ^ 10)) (BoundCore.v s ⟨0,(10^10),0,1⟩) (BoundCore.v_B s (10^10)))) (BoundCore.R_trans
            true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v s ⟨0,(10^10),0,0⟩) (BoundCore.R_of_eq true 0
            (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0)) (BoundCore.le_of_zeros s ⟨0,0,0,0⟩ ⟨0,(10^10),0,0⟩)))
            (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^10),0,1⟩) (BoundCore.R_of_eq
            true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
            s ⟨0,0,0,1⟩ ⟨0,(10^10),0,1⟩ (by decide +kernel))))) (BoundCore.R_trans true 1 (BoundCore.v
            s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^10),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩)
            (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^10),0,1⟩ (by decide +kernel)))))
            (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,(10^10),0,1⟩) (BoundCore.R_of_eq
            true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom
            s ⟨0,0,0,2⟩ ⟨0,(10^10),0,1⟩ (by decide +kernel)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨0,(11*10^9),0,10⟩ ⟨0,(10^20),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^
        20)) (BoundCore.v s ⟨0,(10^20),0,1⟩) (BoundCore.v_B s (10^20))))))
    exp_small := fun t => (h.exp_bound t).trans le
    charge := fun d => ?_
    charge_small := fun t d => (h.charge_bound t d).trans le
  }
  have bonus : Digits (s.mesoWidth) src ((s.B (10^9))+(s.B (10^12))+0+1) (fun t => B.bonus B.offset t d) :=
    (Digits.ite anchor (offset d) zero).congr (by intro t; rw [Bus.bonus]; split <;> rfl)
  exact ((tile d).add bonus (s.B (10^9)) (fun t => h.charge_bound t d)).mono (by exact (Nat.le_trans (by
        exact BoundCore.R_mul s true (s.B (10 ^ 9) + 2) (1 + (s.B (10 ^ 9) + s.B (10 ^ 12) + 0 + 1) +
          2) ⟨0,(10^9),0,2⟩ ⟨0,(10^12),0,5⟩ (BoundCore.R_add s true (s.B (10 ^ 9)) 2 ⟨0,(10^9),0,1⟩ 1
          1 (BoundCore.R_of_eq true (s.B (10 ^ 9)) (BoundCore.v s ⟨0,(10^9),0,1⟩) (BoundCore.v_B s (10^9)))
          (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,(10^9),0,1⟩) (BoundCore.R_of_eq
          true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s
          ⟨0,0,0,2⟩ ⟨0,(10^9),0,1⟩ (by decide +kernel))))) (BoundCore.R_add s true (1 + (s.B (10 ^ 9)
          + s.B (10 ^ 12) + 0 + 1)) 2 ⟨0,(10^12),0,4⟩ 4 1 (BoundCore.R_add s true 1 (s.B (10 ^ 9) + s.B
          (10 ^ 12) + 0 + 1) ⟨0,(10^12),0,1⟩ 1 3 (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v
          s ⟨0,(10^12),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1))
          (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^12),0,1⟩ (by decide +kernel)))) (BoundCore.R_add
          s true (s.B (10 ^ 9) + s.B (10 ^ 12) + 0) 1 ⟨0,(10^12),0,2⟩ 2 1 (BoundCore.R_add s true (s.B
          (10 ^ 9) + s.B (10 ^ 12)) 0 ⟨0,(10^12),0,2⟩ 2 0 (BoundCore.R_add s true (s.B (10 ^ 9)) (s.B
          (10 ^ 12)) ⟨0,(10^12),0,1⟩ 1 1 (BoundCore.R_trans true (s.B (10 ^ 9)) (BoundCore.v s ⟨0,(10^9),0,1⟩)
          (BoundCore.v s ⟨0,(10^12),0,1⟩) (BoundCore.R_of_eq true (s.B (10 ^ 9)) (BoundCore.v s ⟨0,(10^9),0,1⟩)
          (BoundCore.v_B s (10^9))) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(10^9),0,1⟩ ⟨0,(10^12),0,1⟩
          (by decide +kernel)))) (BoundCore.R_of_eq true (s.B (10 ^ 12)) (BoundCore.v s ⟨0,(10^12),0,1⟩)
          (BoundCore.v_B s (10^12)))) (BoundCore.R_trans true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v
          s ⟨0,(10^12),0,0⟩) (BoundCore.R_of_eq true 0 (BoundCore.v s ⟨0,0,0,0⟩) (BoundCore.v_lit s 0))
          (BoundCore.le_of_zeros s ⟨0,0,0,0⟩ ⟨0,(10^12),0,0⟩))) (BoundCore.R_trans true 1 (BoundCore.v
          s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,(10^12),0,1⟩) (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩)
          (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,1⟩ ⟨0,(10^12),0,1⟩ (by decide +kernel))))))
          (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s ⟨0,(10^12),0,1⟩) (BoundCore.R_of_eq
          true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s
          ⟨0,0,0,2⟩ ⟨0,(10^12),0,1⟩ (by decide +kernel)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
      s ⟨0,(1001*10^9),0,10⟩ ⟨0,(10^20),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^
      20)) (BoundCore.v s ⟨0,(10^20),0,1⟩) (BoundCore.v_B s (10^20))))))

end Small
end Bus

end OAI.NumberTheory.Transcendence.Tensor.Diagonal

end
end
end

-- OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseA
section

/-!
# First compression on the host

Combine the constructions of this folder to compress the local host
tensors, wire the kits at the specified inputs/cables/pins, and produce
a soup with mesoscopic grouping sparsity.

-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace PhaseA

open Classical

variable {s : Scale}

abbrev p := (10:ℕ)^1300
abbrev z := peak + 10^10

theorem arity_pos (s : Scale) : 0 < s.arity :=
  (Nat.mul_pos s.L_pos s.n_pos).trans_le (Nat.le_add_left ..)

theorem arity_bound (s : Scale) : s.arity ≤ s.B z := by
  exact (Nat.le_trans (BoundCore.R_add s true s.headerLen (s.L * s.n) ⟨0,(((10^200)^5) + 10^6),0,1⟩ 1 1
      (BoundCore.R_trans true s.headerLen (BoundCore.v s ⟨0,1000000,0,4⟩) (BoundCore.v s ⟨0,(((10^200)^5)
      + 10^6),0,1⟩) (BoundCore.R_trans true s.headerCodec.len (3 * s.L + 2) (BoundCore.v s ⟨0,1000000,0,4⟩)
      (Scale.header_len s) (BoundCore.R_add s true (3 * s.L) 2 ⟨0,1000000,0,3⟩ 3 1 (by
        exact BoundCore.R_mul s true 3 s.L ⟨0,0,0,3⟩ ⟨0,1000000,0,1⟩ (BoundCore.R_of_eq true 3 (BoundCore.v
          s ⟨0,0,0,3⟩) (BoundCore.v_lit s 3)) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v s ⟨0,1000000,0,1⟩)
          (BoundCore.v_B s 1000000))) (BoundCore.R_trans true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v
      s ⟨0,1000000,0,1⟩) (BoundCore.R_of_eq true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt
      (BoundCore.lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000,0,1⟩ (by decide +kernel)))))) (Nat.le_of_lt (BoundCore.lt_of_dom
      s ⟨0,1000000,0,4⟩ ⟨0,(((10^200)^5) + 10^6),0,1⟩ (by decide +kernel)))) (by
        exact BoundCore.R_mul s true s.L s.n ⟨0,1000000,0,1⟩ ⟨0,(((10^200)^5)),0,1⟩ (BoundCore.R_of_eq
          true (s.B 1000000) (BoundCore.v s ⟨0,1000000,0,1⟩) (BoundCore.v_B s 1000000)) (BoundCore.R_of_eq
          true (s.B peak) (BoundCore.v s ⟨0,(((10^200)^5)),0,1⟩) (BoundCore.v_B s (((10^200)^5)))))) (Nat.le_trans
      (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^5) + 10^6),0,2⟩ ⟨0,(((10^200)^5) + 10^10),0,1⟩
      (by decide +kernel))) (BoundCore.R_of_eq false (s.B z) (BoundCore.v s ⟨0,(((10^200)^5) + 10^10),0,1⟩)
      (BoundCore.v_B s (((10^200)^5) + 10^10)))))

theorem total (s : Scale) : ∑ _ : s.pid, s.arity ≤ s.N * s.B z := by
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
    show Fintype.card s.pid = s.N by simp [Scale.pid, Scale.N]]
  exact Nat.mul_le_mul_left _ (arity_bound s)

theorem calls (s : Scale) : Fintype.card s.Call ≤ 2^(s.N * s.B z) := by
  have h : Fintype.card s.Wiring ≤ Fintype.card (s.pid → s.Cables) :=
    Fintype.card_le_of_injective _ Subtype.val_injective
  simp only [Scale.pid, Scale.Cables, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  rw [Fintype.card_prod, Fintype.card_fin]
  refine (Nat.mul_le_mul_left _ h).trans ?_
  change (s.D+1)*(((2^s.n)^s.L)^s.N) ≤ _
  exact (Nat.le_trans (by
        exact BoundCore.L_mul s true (s.D + 1) (((2 ^ s.n) ^ s.L) ^ s.N) ⟨1,(((10^200)^5) + 10^6),0,1⟩
          1 1 (BoundCore.R_trans true (s.D + 1) (Nat.pow 2 (BoundCore.v s ⟨0,1000000,0,3⟩)) (Nat.pow 2
          (BoundCore.v s ⟨1,(((10^200)^5) + 10^6),0,1⟩)) (BoundCore.R_trans true (s.D + 1) (Nat.pow 2
          ((BoundCore.v s ⟨0,1000000,0,2⟩).add 1)) (Nat.pow 2 (BoundCore.v s ⟨0,1000000,0,3⟩)) (BoundCore.L_add
          s.D 1 (BoundCore.v s ⟨0,1000000,0,2⟩) (by
            exact BoundCore.L_pow s true s.N 2 ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (BoundCore.R_of_eq true s.N (Nat.pow
              2 (BoundCore.v s ⟨0,1000000,0,1⟩)) (BoundCore.L_N s)) (BoundCore.R_of_eq true 2 (BoundCore.v
              s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2))) (BoundCore.R_trans true 1 (Nat.pow 2 (BoundCore.v s
          ⟨0,0,0,0⟩)) (Nat.pow 2 (BoundCore.v s ⟨0,1000000,0,2⟩)) (BoundCore.L_lit_hi s 1 0 (by decide +kernel))
          (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom s ⟨0,0,0,0⟩ ⟨0,1000000,0,2⟩ (by decide +kernel))))))
          (BoundCore.R_two true ((BoundCore.v s ⟨0,1000000,0,2⟩).add 1) (BoundCore.v s ⟨0,1000000,0,3⟩)
          (BoundCore.R_add s true (BoundCore.v s ⟨0,1000000,0,2⟩) 1 ⟨0,1000000,0,2⟩ 2 1 (Nat.le_refl (BoundCore.v
          s ⟨0,1000000,0,2⟩)) (BoundCore.R_trans true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,1000000,0,1⟩)
          (BoundCore.R_of_eq true 1 (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v_lit s 1)) (Nat.le_of_lt (BoundCore.lt_of_dom
          s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (by decide +kernel))))))) (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom
          s ⟨0,1000000,0,3⟩ ⟨1,(((10^200)^5) + 10^6),0,1⟩ (by decide +kernel))))) (by
            exact BoundCore.L_pow s true ((2 ^ s.n) ^ s.L) s.N ⟨0,(((10^200)^5) + 10^6),0,1⟩ ⟨1,0,0,1⟩
              (by
                exact BoundCore.L_pow s true (2 ^ s.n) s.L ⟨0,(((10^200)^5)),0,1⟩ ⟨0,1000000,0,1⟩ (by
                    exact BoundCore.L_pow s true 2 s.n ⟨0,0,0,1⟩ ⟨0,(((10^200)^5)),0,1⟩ (BoundCore.L_lit_hi
                      s 2 1 (by decide +kernel)) (BoundCore.R_of_eq true (s.B peak) (BoundCore.v s ⟨0,(((10^200)^5)),0,1⟩)
                      (BoundCore.v_B s (((10^200)^5))))) (BoundCore.R_of_eq true (s.B 1000000) (BoundCore.v
                  s ⟨0,1000000,0,1⟩) (BoundCore.v_B s 1000000))) (BoundCore.R_of_eq true s.N (BoundCore.v
              s ⟨1,0,0,1⟩) (BoundCore.v_N s)))) (Nat.le_trans (Nat.le_of_lt (BoundCore.two_lt (BoundCore.lt_of_dom
      s ⟨1,(((10^200)^5) + 10^6),0,2⟩ ⟨1,(((10^200)^5) + 10^10),0,1⟩ (by decide +kernel)))) (by
        exact BoundCore.L_pow s false 2 (s.N * s.B z) ⟨0,0,0,1⟩ ⟨1,(((10^200)^5) + 10^10),0,1⟩ (BoundCore.L_lit_lo
          s 2 1 (by decide +kernel)) (by
            exact BoundCore.R_mul s false s.N (s.B z) ⟨1,0,0,1⟩ ⟨0,(((10^200)^5) + 10^10),0,1⟩ (BoundCore.R_of_eq
              false s.N (BoundCore.v s ⟨1,0,0,1⟩) (BoundCore.v_N s)) (BoundCore.R_of_eq false (s.B z)
              (BoundCore.v s ⟨0,(((10^200)^5) + 10^10),0,1⟩) (BoundCore.v_B s (((10^200)^5) + 10^10)))))))

abbrev Comp (slab : Slab s.arity) :=
  Grammar.Compression s z 100 (fun _ : Unit => slab)

variable {slab : Slab s.arity} (c : Comp slab)

abbrev bus : Bus s where
  D := c.D
  kit := c.kit ()
  gate := c.costGate

theorem small : (bus c).Small where
  dim := c.dim
  rows := (c.tiny _).records
  charge := (c.tiny _).charge
  slope := c.slope
  limit := c.limit

theorem bounded : (bus c).Bounded := by
  intro x t ht
  obtain ⟨size,lo,hi⟩ :=
    c.bounds _ (total s) _ _ (s.shift_nonpos t.1.1) t.2 ht
  exact ⟨size.trans (by exact (Nat.le_trans (by
        exact BoundCore.R_mul s true (s.N * s.B z) (s.B 1) ⟨1,(((10^200)^5) + 10^10),0,1⟩ ⟨0,1,0,1⟩ (by
            exact BoundCore.R_mul s true s.N (s.B z) ⟨1,0,0,1⟩ ⟨0,(((10^200)^5) + 10^10),0,1⟩ (BoundCore.R_of_eq
              true s.N (BoundCore.v s ⟨1,0,0,1⟩) (BoundCore.v_N s)) (BoundCore.R_of_eq true (s.B z) (BoundCore.v
              s ⟨0,(((10^200)^5) + 10^10),0,1⟩) (BoundCore.v_B s (((10^200)^5) + 10^10)))) (BoundCore.R_of_eq
          true (s.B 1) (BoundCore.v s ⟨0,1,0,1⟩) (BoundCore.v_B s 1))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
      s ⟨1,(((10^200)^5) + 10^10 + 1),0,1⟩ ⟨1,(((10^200)^5) + 10^20),0,1⟩ (by decide +kernel))) (by
        exact BoundCore.R_mul s false s.N (s.B (peak + 10 ^ 20)) ⟨1,0,0,1⟩ ⟨0,(((10^200)^5) + 10^20),0,1⟩
          (BoundCore.R_of_eq false s.N (BoundCore.v s ⟨1,0,0,1⟩) (BoundCore.v_N s)) (BoundCore.R_of_eq
          false (s.B (peak + 10 ^ 20)) (BoundCore.v s ⟨0,(((10^200)^5) + 10^20),0,1⟩) (BoundCore.v_B s
          (((10^200)^5) + 10^20))))))), lo, hi⟩

def Works (slab : Slab s.arity) (F : Host s) : Prop :=
  ∀ u, slab.value (s.ask u) = F.run u

theorem sum_host {F : Host s} (h : Works slab F) (x : s.Input) :
    F.val x = ∑ a : s.Call, (2 : ℝ) ^ s.shift a.1 *
      ((∏ p, slab.value (s.query x a p) : ℤ) : ℝ) := by
  unfold Works at h
  rw [Fintype.sum_prod_type]
  simp only [Host.val, Host.pinCounts, finsum_eq_sum_of_fintype, Int.cast_sum, Finset.mul_sum,
    Scale.query, h]
  rfl

theorem near [SparseGenus] {F : Host s} (h : Works slab F) (x : s.Input) :
    Near (1/4) (F.val x) ((bus c).loom.val x) := by
  rw [sum_host h x, (bus c).loom_val (bounded c) (bus c).correct,
    show (1/4 : ℝ) = err 2 by norm_num [err]]
  exact Near.sum_budget
    (fun a _ => c.near _ (total s) (s.query x a) _ (s.shift_nonpos a.1))
    (by rw [Finset.card_univ]; exact calls s)
    (by exact (Nat.le_trans (BoundCore.R_add s true (s.N * s.B z) 2 ⟨1,(((10^200)^5) + 10^10),0,1⟩ 1 1 (by
          exact BoundCore.R_mul s true s.N (s.B z) ⟨1,0,0,1⟩ ⟨0,(((10^200)^5) + 10^10),0,1⟩ (BoundCore.R_of_eq
            true s.N (BoundCore.v s ⟨1,0,0,1⟩) (BoundCore.v_N s)) (BoundCore.R_of_eq true (s.B z) (BoundCore.v
            s ⟨0,(((10^200)^5) + 10^10),0,1⟩) (BoundCore.v_B s (((10^200)^5) + 10^10)))) (BoundCore.R_trans
        true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v s ⟨1,(((10^200)^5) + 10^10),0,1⟩) (BoundCore.R_of_eq
        true 2 (BoundCore.v s ⟨0,0,0,2⟩) (BoundCore.v_lit s 2)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,2⟩
        ⟨1,(((10^200)^5) + 10^10),0,1⟩ (by decide +kernel))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom
        s ⟨1,(((10^200)^5) + 10^10),0,2⟩ ⟨1,(((10^200)^5) + 10^10 + 1),0,1⟩ (by decide +kernel))) (by
          exact BoundCore.R_mul s false (s.N * s.B z) (s.B 1) ⟨1,(((10^200)^5) + 10^10),0,1⟩ ⟨0,1,0,1⟩
            (by
              exact BoundCore.R_mul s false s.N (s.B z) ⟨1,0,0,1⟩ ⟨0,(((10^200)^5) + 10^10),0,1⟩ (BoundCore.R_of_eq
                false s.N (BoundCore.v s ⟨1,0,0,1⟩) (BoundCore.v_N s)) (BoundCore.R_of_eq false (s.B z)
                (BoundCore.v s ⟨0,(((10^200)^5) + 10^10),0,1⟩) (BoundCore.v_B s (((10^200)^5) + 10^10))))
            (BoundCore.R_of_eq false (s.B 1) (BoundCore.v s ⟨0,1,0,1⟩) (BoundCore.v_B s 1))))))

theorem ask_easy (w k : ℕ) :
    (Codec.word (Fin s.arity)).Easy w s.invocCodec.src k s.ask := by
  have hr : s.invocCodec.Easy w s.invocCodec.src k id := .id _
  intro t
  change Bit _ _ _ (fun u => s.ask u t)
  rcases s.terminal_cases t with ⟨a,rfl⟩ | ⟨i,j,rfl⟩
  · simp_rw [s.ask_early]
    exact hr.fst _
  · simp_rw [s.ask_cable]
    exact hr.snd.apply i j

theorem ask_sum (F : Host s) (u : s.Invoc) :
    (∑ v : s.Invoc, if s.ask v = s.ask u then F.run v else 0) = F.run u := by
  simp [s.ask_inj.eq_iff]

set_option maxRecDepth 5000 in
theorem host_slab {F : Host s} (h : F.Fast) :
    ∃ a : Slab s.arity, a.Small (s.B p) (s.B 100) ∧ Works a F := by
  obtain ⟨a,hs,hv⟩ := (s.fast_invocCodec.mono (by exact (Nat.le_trans (BoundCore.R_of_eq true (s.B (peak + 10 ^ 9)) (BoundCore.v s ⟨0,(((10^200)^5) + 10^9),0,1⟩)
      (BoundCore.v_B s (((10^200)^5) + 10^9))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(((10^200)^5)
      + 10^9),0,1⟩ ⟨0,(((10^200)^6)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B (10 ^ 200
      * 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200)) (BoundCore.v s ⟨0,(((10^200)^6)),0,1⟩)
      (BoundCore.v_B s (((10^200)^6)))))))).slab
    (ask_easy _ _) h.digits (fun _ => h.bound ..)
  refine ⟨a, hs.mono (by exact (Nat.le_trans (by
        exact BoundCore.R_pow s true (s.arity + s.B (10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^
          200 * 10 ^ 200) + 6) 4 ⟨0,(((10^200)^6)),0,3⟩ (BoundCore.R_add s true (s.arity + s.B (10 ^ 200
          * 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200)) 6 ⟨0,(((10^200)^6)),0,2⟩ 2 1 (BoundCore.R_add
          s true s.arity (s.B (10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200)) ⟨0,(((10^200)^6)),0,1⟩
          1 1 (BoundCore.R_trans true s.arity (BoundCore.v s ⟨0,(((10^200)^5) + 10^10),0,1⟩) (BoundCore.v
          s ⟨0,(((10^200)^6)),0,1⟩) (BoundCore.R_trans true s.arity (s.B z) (BoundCore.v s ⟨0,(((10^200)^5)
          + 10^10),0,1⟩) (arity_bound s) (BoundCore.R_of_eq true (s.B z) (BoundCore.v s ⟨0,(((10^200)^5)
          + 10^10),0,1⟩) (BoundCore.v_B s (((10^200)^5) + 10^10)))) (Nat.le_of_lt (BoundCore.lt_of_dom
          s ⟨0,(((10^200)^5) + 10^10),0,1⟩ ⟨0,(((10^200)^6)),0,1⟩ (by decide +kernel)))) (BoundCore.R_of_eq
          true (s.B (10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200 * 10 ^ 200)) (BoundCore.v s
          ⟨0,(((10^200)^6)),0,1⟩) (BoundCore.v_B s (((10^200)^6))))) (BoundCore.R_trans true 6 (BoundCore.v
          s ⟨0,0,0,6⟩) (BoundCore.v s ⟨0,(((10^200)^6)),0,1⟩) (BoundCore.R_of_eq true 6 (BoundCore.v s
          ⟨0,0,0,6⟩) (BoundCore.v_lit s 6)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,6⟩ ⟨0,(((10^200)^6)),0,1⟩
          (by decide +kernel)))))) (Nat.le_trans (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,(4*((10^200)^6)),0,81⟩
      ⟨0,(((10^200)^6*10^100)),0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq false (s.B p) (BoundCore.v
      s ⟨0,(((10^200)^6*10^100)),0,1⟩) (BoundCore.v_B s (((10^200)^6*10^100))))))) (by exact (Nat.le_trans (BoundCore.R_add s true (s.B 50) 10 ⟨0,50,0,1⟩ 1 1 (BoundCore.R_of_eq true (s.B 50)
      (BoundCore.v s ⟨0,50,0,1⟩) (BoundCore.v_B s 50)) (BoundCore.R_trans true 10 (BoundCore.v s ⟨0,0,0,10⟩)
      (BoundCore.v s ⟨0,50,0,1⟩) (BoundCore.R_of_eq true 10 (BoundCore.v s ⟨0,0,0,10⟩) (BoundCore.v_lit
      s 10)) (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,0,0,10⟩ ⟨0,50,0,1⟩ (by decide +kernel))))) (Nat.le_trans
      (Nat.le_of_lt (BoundCore.lt_of_dom s ⟨0,50,0,2⟩ ⟨0,100,0,1⟩ (by decide +kernel))) (BoundCore.R_of_eq
      false (s.B 100) (BoundCore.v s ⟨0,100,0,1⟩) (BoundCore.v_B s 100))))), fun u => ?_⟩
  rw [hv, finsum_eq_sum_of_fintype]
  exact ask_sum F u

theorem final [SparseGenus] [HasMeso] : CompressionImpliesPhaseA := by
  intro compress
  obtain ⟨T,h⟩ := compress p z 100 le_rfl
  use T
  intro s hs F hf
  obtain ⟨a,small_a,ha⟩ := host_slab hf
  obtain ⟨c⟩ : Nonempty (Comp a) :=
    h s hs _ (fun _ => arity_pos s) (fun _ => small_a)
  obtain ⟨A,sa,fa,v⟩ := Loom.exists_soup ((small c).fast) ((bus c).regular (bus c).correct)
  exact ⟨A,sa,fa,fun x => by rw [v]; exact near c ha x⟩

end PhaseA

theorem CompressionImpliesPhaseA.assemblyStep [SparseGenus] [HasMeso] :
    CompressionImpliesPhaseA := PhaseA.final

end OAI.NumberTheory.Transcendence.Tensor.Diagonal

end
end
