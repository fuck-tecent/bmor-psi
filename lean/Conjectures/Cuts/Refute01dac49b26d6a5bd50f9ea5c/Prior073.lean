import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior052
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior059
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior062
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior071
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior072

open OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore

-- Adaptation of OpenAI math commit 0a7d702ba75db81ba09de7600adeefcd637588c1, Apache-2.0.

-- OpenAI math · OAI.NumberTheory.Transcendence.Tensor.Diagonal.PhaseALoomHost
section
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Bus

variable {s : Scale}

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

set_option maxRecDepth 5200 in
set_option maxHeartbeats 2000000 in
theorem narrow (h : B.Small) : (tiny B.kit.R).len ≤ max 4 (s.mesoWidth) :=
  le_trans (by exact Nat.le_trans (R_trans true (tiny B.kit.R).len (s.B 200) (v s ⟨0,200,0,1⟩) (tile_len h) (R_of_eq true (s.B 200) (v s ⟨0,200,0,1⟩) (v_B s 200))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,200,0,1⟩ ⟨0,1000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B 1000) (v s ⟨0,1000,0,1⟩) (v_B s 1000)))) (le_max_right _ (s.mesoWidth))

variable {σ : Type} {S : Signals σ}

set_option maxRecDepth 5200 in
set_option maxHeartbeats 2000000 in
theorem preamble (h : B.Small) {r : σ → B.Record} (hr : B.recordCodec.Easy (s.mesoWidth) S 0 r) :
    Test (s.mesoWidth) S (s.B (10^9)) (fun x => B.Preamble (r x)) := by
  have first (a) : Bit (s.mesoWidth) S 0 (fun x => s.headerBit (r x).1 a) := hr.fst _
  let check (a) := (hr.snd.gate_test h.narrow (fun t => B.kit.terminal t = some (s.early a))).imp
    ((hr.snd.gate h.narrow B.kit.bit).eq (first a))
  have hl : s.headerLen ≤ 3*s.L+2 := s.header_len
  exact (Test.all check).mono (by
    rw [Nat.card_fin, Nat.mul_zero]
    exact Nat.le_trans (BoundCore.R_mul s true s.headerLen (0 + 1 + (0 + 1 + 0 + 1) + 1 + 1) ⟨0,1000000,0,4⟩ ⟨0,0,0,5⟩ (R_trans true s.headerLen (3 * s.L + 2) (v s ⟨0,1000000,0,4⟩) hl (R_add s true (3 * s.L) 2 ⟨0,1000000,0,3⟩ 3 1 (BoundCore.R_mul s true 3 s.L ⟨0,0,0,3⟩ ⟨0,1000000,0,1⟩ (R_of_eq true 3 (v s ⟨0,0,0,3⟩) (v_lit s 3)) (R_of_eq true (s.B 1000000) (v s ⟨0,1000000,0,1⟩) (v_B s 1000000))) (R_trans true 2 (v s ⟨0,0,0,2⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000,0,1⟩ (Eq.refl true)))))) (R_add s true (0 + 1 + (0 + 1 + 0 + 1) + 1) 1 ⟨0,0,0,4⟩ 4 1 (R_add s true (0 + 1 + (0 + 1 + 0 + 1)) 1 ⟨0,0,0,3⟩ 3 1 (R_add s true (0 + 1) (0 + 1 + 0 + 1) ⟨0,0,0,1⟩ 1 2 (R_add s true 0 1 ⟨0,0,0,0⟩ 0 1 (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1))) (R_add s true (0 + 1 + 0) 1 ⟨0,0,0,1⟩ 1 1 (R_add s true (0 + 1) 0 ⟨0,0,0,1⟩ 1 0 (R_add s true 0 1 ⟨0,0,0,0⟩ 0 1 (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1))) (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0))) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)))) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1))) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,1000000,0,20⟩ ⟨0,1000000000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000))))

set_option maxRecDepth 5200 in
set_option maxHeartbeats 2000000 in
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
      exact Nat.le_trans (R_add s true ((tiny B.kit.R).len + 2) ((tiny B.kit.R).len + 2) ⟨0,200,0,2⟩ 2 2 (R_add s true (tiny B.kit.R).len 2 ⟨0,200,0,1⟩ 1 1 (R_trans true (tiny B.kit.R).len (s.B 200) (v s ⟨0,200,0,1⟩) (tile_len h) (R_of_eq true (s.B 200) (v s ⟨0,200,0,1⟩) (v_B s 200))) (R_trans true 2 (v s ⟨0,0,0,2⟩) (v s ⟨0,200,0,1⟩) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,200,0,1⟩ (Eq.refl true))))) (R_add s true (tiny B.kit.R).len 2 ⟨0,200,0,1⟩ 1 1 (R_trans true (tiny B.kit.R).len (s.B 200) (v s ⟨0,200,0,1⟩) (tile_len h) (R_of_eq true (s.B 200) (v s ⟨0,200,0,1⟩) (v_B s 200))) (R_trans true 2 (v s ⟨0,0,0,2⟩) (v s ⟨0,200,0,1⟩) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,200,0,1⟩ (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,200,0,4⟩ ⟨0,1000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B 1000) (v s ⟨0,1000,0,1⟩) (v_B s 1000)))) p).mono (by simp)
  have outer (i) :=
    (gate (fun a => B.Bridge a.1 a.2 i)).and
      ((hr'.fst.eq (s.easy_neighbor hr.fst i)).and (hr'.snd.snd.eq hr.snd.snd))
  have inner := (gate (fun a => B.Internal a.1 a.2)).and (hr'.eq hr)
  exact (inner.or (Test.ex outer)).mono (by
    rw [Nat.card_fin]
    exact Nat.le_trans (R_add s true (1 + s.headerCodec.len * (0 + 0 + 2) + 1 + s.L * (1 + (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2) + 1) + 1 + 1)) 1 ⟨0,2000000,0,14⟩ 14 1 (R_add s true (1 + s.headerCodec.len * (0 + 0 + 2) + 1) (s.L * (1 + (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2) + 1) + 1 + 1)) ⟨0,2000000,0,1⟩ 1 13 (R_trans true (1 + s.headerCodec.len * (0 + 0 + 2) + 1) (v s ⟨0,1000000,0,10⟩) (v s ⟨0,2000000,0,1⟩) (R_add s true (1 + s.headerCodec.len * (0 + 0 + 2)) 1 ⟨0,1000000,0,9⟩ 9 1 (R_add s true 1 (s.headerCodec.len * (0 + 0 + 2)) ⟨0,1000000,0,1⟩ 1 8 (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (Eq.refl true)))) (BoundCore.R_mul s true s.headerCodec.len (0 + 0 + 2) ⟨0,1000000,0,4⟩ ⟨0,0,0,2⟩ (R_trans true s.headerCodec.len (3 * s.L + 2) (v s ⟨0,1000000,0,4⟩) (Scale.header_len s) (R_add s true (3 * s.L) 2 ⟨0,1000000,0,3⟩ 3 1 (BoundCore.R_mul s true 3 s.L ⟨0,0,0,3⟩ ⟨0,1000000,0,1⟩ (R_of_eq true 3 (v s ⟨0,0,0,3⟩) (v_lit s 3)) (R_of_eq true (s.B 1000000) (v s ⟨0,1000000,0,1⟩) (v_B s 1000000))) (R_trans true 2 (v s ⟨0,0,0,2⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000,0,1⟩ (Eq.refl true)))))) (R_add s true (0 + 0) 2 ⟨0,0,0,0⟩ 0 2 (R_add s true 0 0 ⟨0,0,0,0⟩ 0 0 (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0))) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2))))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (Eq.refl true))))) (Nat.le_of_lt (lt_of_dom s ⟨0,1000000,0,10⟩ ⟨0,2000000,0,1⟩ (Eq.refl true)))) (BoundCore.R_mul s true s.L (1 + (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2) + 1) + 1 + 1) ⟨0,1000000,0,1⟩ ⟨0,1000000,0,13⟩ (R_of_eq true (s.B 1000000) (v s ⟨0,1000000,0,1⟩) (v_B s 1000000)) (R_add s true (1 + (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2) + 1) + 1) 1 ⟨0,1000000,0,12⟩ 12 1 (R_add s true (1 + (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2) + 1)) 1 ⟨0,1000000,0,11⟩ 11 1 (R_add s true 1 (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2) + 1) ⟨0,1000000,0,1⟩ 1 10 (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (Eq.refl true)))) (R_add s true (s.pidCodec.len * (0 + (0 + 1) + 2) + s.pinCodec.len * (0 + 0 + 2)) 1 ⟨0,1000000,0,9⟩ 9 1 (R_add s true (s.pidCodec.len * (0 + (0 + 1) + 2)) (s.pinCodec.len * (0 + 0 + 2)) ⟨0,1000000,0,3⟩ 3 6 (BoundCore.R_mul s true s.pidCodec.len (0 + (0 + 1) + 2) ⟨0,1000000,0,1⟩ ⟨0,0,0,3⟩ (R_trans true s.pidCodec.len s.L (v s ⟨0,1000000,0,1⟩) (Eq.le (Scale.pid_len s)) (R_of_eq true (s.B 1000000) (v s ⟨0,1000000,0,1⟩) (v_B s 1000000))) (R_add s true (0 + (0 + 1)) 2 ⟨0,0,0,1⟩ 1 2 (R_add s true 0 (0 + 1) ⟨0,0,0,0⟩ 0 1 (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (R_add s true 0 1 ⟨0,0,0,0⟩ 0 1 (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)))) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)))) (BoundCore.R_mul s true s.pinCodec.len (0 + 0 + 2) ⟨0,1000000,0,3⟩ ⟨0,0,0,2⟩ (R_trans true s.pinCodec.len (2 * s.L + 1) (v s ⟨0,1000000,0,3⟩) (Scale.pin_len s) (R_add s true (2 * s.L) 1 ⟨0,1000000,0,2⟩ 2 1 (BoundCore.R_mul s true 2 s.L ⟨0,0,0,2⟩ ⟨0,1000000,0,1⟩ (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) (R_of_eq true (s.B 1000000) (v s ⟨0,1000000,0,1⟩) (v_B s 1000000))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (Eq.refl true)))))) (R_add s true (0 + 0) 2 ⟨0,0,0,0⟩ 0 2 (R_add s true 0 0 ⟨0,0,0,0⟩ 0 0 (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0))) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2))))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (Eq.refl true)))))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (Eq.refl true))))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (Eq.refl true))))))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,2000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,2000000,0,1⟩ (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,2000000,0,15⟩ ⟨0,10000000000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 10)) (v s ⟨0,10000000000,0,1⟩) (v_B s 10000000000))))

set_option maxRecDepth 5200 in
set_option maxHeartbeats 2000000 in
theorem test (h : B.Small) :
    Test (s.mesoWidth) B.recordCodec.env.src (s.loomBudget) B.loom.test := by
  have hr : B.recordCodec.env.Easy (s.mesoWidth) B.recordCodec.env.src 0 id := .id _
  exact ((h.preamble hr.self).and
    (Test.all fun i => h.link (hr.self.prod (.const i)) (hr.nbr i))).mono (by
      rw [Nat.card_fin]; exact Nat.le_trans (R_add s true (s.B (10 ^ 9) + 4 * (s.B (10 ^ 10) + 1)) 1 ⟨0,10000000000,0,9⟩ 9 1 (R_add s true (s.B (10 ^ 9)) (4 * (s.B (10 ^ 10) + 1)) ⟨0,10000000000,0,1⟩ 1 8 (R_trans true (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v s ⟨0,10000000000,0,1⟩) (R_of_eq true (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000)) (Nat.le_of_lt (lt_of_dom s ⟨0,1000000000,0,1⟩ ⟨0,10000000000,0,1⟩ (Eq.refl true)))) (BoundCore.R_mul s true 4 (s.B (10 ^ 10) + 1) ⟨0,0,0,4⟩ ⟨0,10000000000,0,2⟩ (R_of_eq true 4 (v s ⟨0,0,0,4⟩) (v_lit s 4)) (R_add s true (s.B (10 ^ 10)) 1 ⟨0,10000000000,0,1⟩ 1 1 (R_of_eq true (s.B (10 ^ 10)) (v s ⟨0,10000000000,0,1⟩) (v_B s 10000000000)) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,10000000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,10000000000,0,1⟩ (Eq.refl true))))))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,10000000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,10000000000,0,1⟩ (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,10000000000,0,10⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000))))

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

set_option maxRecDepth 5200 in
set_option maxHeartbeats 2000000 in
theorem exp_bound (h : B.Small) (r : B.Record) :
    (B.loom.exp r).natAbs ≤ 2^(s.B (10^9)) := by
  have hs : (B.bonus s.shift r).natAbs ≤ s.D := by
    rw [bonus]
    split
    · rw [Scale.shift, Int.natAbs_neg]
      exact pin_bound _
    · exact Nat.zero_le _
  exact (Int.natAbs_add_le ..).trans
    ((Nat.add_le_add hs (h.charge_tile ..)).trans (by exact Nat.le_trans (R_trans true (s.D + 2 ^ s.B 1) (Nat.pow 2 ((v s ⟨0,1000000,0,2⟩).add 1)) (Nat.pow 2 (v s ⟨0,1000000,0,3⟩)) (L_add s.D (2 ^ s.B 1) (v s ⟨0,1000000,0,2⟩) (L_pow s true s.N 2 ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true s.N (Nat.pow 2 (v s ⟨0,1000000,0,1⟩)) (L_N s)) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2))) (R_trans true (2 ^ s.B 1) (Nat.pow 2 (v s ⟨0,1,0,1⟩)) (Nat.pow 2 (v s ⟨0,1000000,0,2⟩)) (L_pow s true 2 (s.B 1) ⟨0,0,0,1⟩ ⟨0,1,0,1⟩ (L_lit_hi s 2 1 (Eq.refl true)) (R_of_eq true (s.B 1) (v s ⟨0,1,0,1⟩) (v_B s 1))) (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,1,0,1⟩ ⟨0,1000000,0,2⟩ (Eq.refl true)))))) (R_two true ((v s ⟨0,1000000,0,2⟩).add 1) (v s ⟨0,1000000,0,3⟩) (R_add s true (v s ⟨0,1000000,0,2⟩) 1 ⟨0,1000000,0,2⟩ 2 1 (Nat.le_refl (v s ⟨0,1000000,0,2⟩)) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (Eq.refl true))))))) (Nat.le_trans (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,1000000,0,3⟩ ⟨0,1000000000,0,1⟩ (Eq.refl true)))) (L_pow s false 2 (s.B (10 ^ 9)) ⟨0,0,0,1⟩ ⟨0,1000000000,0,1⟩ (L_lit_lo s 2 1 (Eq.refl true)) (R_of_eq false (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000))))))

set_option maxRecDepth 5200 in
set_option maxHeartbeats 2000000 in
theorem charge_bound (h : B.Small) (r : B.Record) (d : B.D) :
    (B.loom.charge r d).natAbs ≤ 2^(s.B (10^9)) := by
  have hs : (B.bonus B.offset r d).natAbs ≤ s.D+s.D := by
    rw [bonus]
    split
    · exact h.offset_bound ..
    · exact Nat.zero_le _
  exact (Int.natAbs_add_le ..).trans
    ((Nat.add_le_add (h.charge_tile ..) hs).trans (by exact Nat.le_trans (R_trans true (2 ^ s.B 1 + (s.D + s.D)) (Nat.pow 2 ((v s ⟨0,1000000,0,3⟩).add 1)) (Nat.pow 2 (v s ⟨0,1000000,0,4⟩)) (L_add (2 ^ s.B 1) (s.D + s.D) (v s ⟨0,1000000,0,3⟩) (R_trans true (2 ^ s.B 1) (Nat.pow 2 (v s ⟨0,1,0,1⟩)) (Nat.pow 2 (v s ⟨0,1000000,0,3⟩)) (L_pow s true 2 (s.B 1) ⟨0,0,0,1⟩ ⟨0,1,0,1⟩ (L_lit_hi s 2 1 (Eq.refl true)) (R_of_eq true (s.B 1) (v s ⟨0,1,0,1⟩) (v_B s 1))) (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,1,0,1⟩ ⟨0,1000000,0,3⟩ (Eq.refl true))))) (R_trans true (s.D + s.D) (Nat.pow 2 ((v s ⟨0,1000000,0,2⟩).add 1)) (Nat.pow 2 (v s ⟨0,1000000,0,3⟩)) (L_add s.D s.D (v s ⟨0,1000000,0,2⟩) (L_pow s true s.N 2 ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true s.N (Nat.pow 2 (v s ⟨0,1000000,0,1⟩)) (L_N s)) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2))) (L_pow s true s.N 2 ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true s.N (Nat.pow 2 (v s ⟨0,1000000,0,1⟩)) (L_N s)) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)))) (R_two true ((v s ⟨0,1000000,0,2⟩).add 1) (v s ⟨0,1000000,0,3⟩) (R_add s true (v s ⟨0,1000000,0,2⟩) 1 ⟨0,1000000,0,2⟩ 2 1 (Nat.le_refl (v s ⟨0,1000000,0,2⟩)) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (Eq.refl true)))))))) (R_two true ((v s ⟨0,1000000,0,3⟩).add 1) (v s ⟨0,1000000,0,4⟩) (R_add s true (v s ⟨0,1000000,0,3⟩) 1 ⟨0,1000000,0,3⟩ 3 1 (Nat.le_refl (v s ⟨0,1000000,0,3⟩)) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (Eq.refl true))))))) (Nat.le_trans (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,1000000,0,4⟩ ⟨0,1000000000,0,1⟩ (Eq.refl true)))) (L_pow s false 2 (s.B (10 ^ 9)) ⟨0,0,0,1⟩ ⟨0,1000000000,0,1⟩ (L_lit_lo s 2 1 (Eq.refl true)) (R_of_eq false (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000))))))

set_option maxRecDepth 5200 in
set_option maxHeartbeats 2000000 in
theorem fast (h : B.Small) : B.loom.Fast B.recordCodec := by
  let src := B.recordCodec.src
  have r : B.recordCodec.Easy (s.mesoWidth) src 0 id := .id _
  have mark : Bit (s.mesoWidth) src 1 (fun t => B.marked t.2) :=
    (r.snd.gate h.narrow B.marked).mono (by rw [Nat.mul_zero])
  have anchor : Test (s.mesoWidth) src (s.B (10^9)) (fun t => B.marked t.2 ∧ t.1.1 = s.origin) :=
    (mark.test.and (r.fst.fst.eq_const s.origin)).mono (by
      rw [s.pid_len]
      exact Nat.le_trans (R_add s true (1 + s.L * (0 + 2)) 1 ⟨0,1000000,0,3⟩ 3 1 (R_add s true 1 (s.L * (0 + 2)) ⟨0,1000000,0,1⟩ 1 2 (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (Eq.refl true)))) (BoundCore.R_mul s true s.L (0 + 2) ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true (s.B 1000000) (v s ⟨0,1000000,0,1⟩) (v_B s 1000000)) (R_add s true 0 2 ⟨0,0,0,0⟩ 0 2 (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2))))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,1000000,0,4⟩ ⟨0,1000000000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000))))
  have shift : Digits (s.mesoWidth) src (s.B (10^10)) (fun t => s.shift t.1.2.2) :=
    (r.fst.snd.snd.fin_val.cast.neg (s.B (10^9))
      (fun _ => (pin_bound _).trans (by exact Nat.le_trans (L_pow s true s.N 2 ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true s.N (Nat.pow 2 (v s ⟨0,1000000,0,1⟩)) (L_N s)) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2))) (Nat.le_trans (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,1000000,0,2⟩ ⟨0,1000000000,0,1⟩ (Eq.refl true)))) (L_pow s false 2 (s.B (10 ^ 9)) ⟨0,0,0,1⟩ ⟨0,1000000000,0,1⟩ (L_lit_lo s 2 1 (Eq.refl true)) (R_of_eq false (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000))))))).mono (by exact Nat.le_trans (BoundCore.R_mul s true (s.B (10 ^ 9) + 2) (0 + 3) ⟨0,1000000000,0,2⟩ ⟨0,0,0,3⟩ (R_add s true (s.B (10 ^ 9)) 2 ⟨0,1000000000,0,1⟩ 1 1 (R_of_eq true (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000)) (R_trans true 2 (v s ⟨0,0,0,2⟩) (v s ⟨0,1000000000,0,1⟩) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000000,0,1⟩ (Eq.refl true))))) (R_add s true 0 3 ⟨0,0,0,0⟩ 0 3 (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (R_of_eq true 3 (v s ⟨0,0,0,3⟩) (v_lit s 3)))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,1000000000,0,6⟩ ⟨0,10000000000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 10)) (v s ⟨0,10000000000,0,1⟩) (v_B s 10000000000))))
  have offset (d : B.D) : Digits (s.mesoWidth) src (s.B (10^12)) (fun t => B.offset t.1.2.2 d) := by
    have a : Digits (s.mesoWidth) src 0 (fun _ => B.gate.slope d) := .const _
    have b : Digits (s.mesoWidth) src 0 (fun _ => B.gate.limit d) := .const _
    have c := a.mul shift (s.B (10^9)) (fun _ => (h.step_bound _ d).trans (by exact Nat.le_trans (L_pow s true s.N 2 ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true s.N (Nat.pow 2 (v s ⟨0,1000000,0,1⟩)) (L_N s)) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2))) (Nat.le_trans (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,1000000,0,2⟩ ⟨0,1000000000,0,1⟩ (Eq.refl true)))) (L_pow s false 2 (s.B (10 ^ 9)) ⟨0,0,0,1⟩ ⟨0,1000000000,0,1⟩ (L_lit_lo s 2 1 (Eq.refl true)) (R_of_eq false (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000))))))
    exact (c.sub b (s.B (10^9)) (fun _ => (h.offset_bound _ d).trans (by exact Nat.le_trans (R_trans true (s.D + s.D) (Nat.pow 2 ((v s ⟨0,1000000,0,2⟩).add 1)) (Nat.pow 2 (v s ⟨0,1000000,0,3⟩)) (L_add s.D s.D (v s ⟨0,1000000,0,2⟩) (L_pow s true s.N 2 ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true s.N (Nat.pow 2 (v s ⟨0,1000000,0,1⟩)) (L_N s)) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2))) (L_pow s true s.N 2 ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true s.N (Nat.pow 2 (v s ⟨0,1000000,0,1⟩)) (L_N s)) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)))) (R_two true ((v s ⟨0,1000000,0,2⟩).add 1) (v s ⟨0,1000000,0,3⟩) (R_add s true (v s ⟨0,1000000,0,2⟩) 1 ⟨0,1000000,0,2⟩ 2 1 (Nat.le_refl (v s ⟨0,1000000,0,2⟩)) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ (Eq.refl true))))))) (Nat.le_trans (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,1000000,0,3⟩ ⟨0,1000000000,0,1⟩ (Eq.refl true)))) (L_pow s false 2 (s.B (10 ^ 9)) ⟨0,0,0,1⟩ ⟨0,1000000000,0,1⟩ (L_lit_lo s 2 1 (Eq.refl true)) (R_of_eq false (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000))))))).mono
      (by exact Nat.le_trans (BoundCore.R_mul s true (s.B (10 ^ 9) + 2) ((s.B (10 ^ 9) + 2) * (0 + s.B (10 ^ 10) + 3 * (s.B (10 ^ 9) + 2)) + 0 + 3) ⟨0,1000000000,0,2⟩ ⟨0,11000000000,0,5⟩ (R_add s true (s.B (10 ^ 9)) 2 ⟨0,1000000000,0,1⟩ 1 1 (R_of_eq true (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000)) (R_trans true 2 (v s ⟨0,0,0,2⟩) (v s ⟨0,1000000000,0,1⟩) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000000,0,1⟩ (Eq.refl true))))) (R_add s true ((s.B (10 ^ 9) + 2) * (0 + s.B (10 ^ 10) + 3 * (s.B (10 ^ 9) + 2)) + 0) 3 ⟨0,11000000000,0,4⟩ 4 1 (R_add s true ((s.B (10 ^ 9) + 2) * (0 + s.B (10 ^ 10) + 3 * (s.B (10 ^ 9) + 2))) 0 ⟨0,11000000000,0,4⟩ 4 0 (BoundCore.R_mul s true (s.B (10 ^ 9) + 2) (0 + s.B (10 ^ 10) + 3 * (s.B (10 ^ 9) + 2)) ⟨0,1000000000,0,2⟩ ⟨0,10000000000,0,2⟩ (R_add s true (s.B (10 ^ 9)) 2 ⟨0,1000000000,0,1⟩ 1 1 (R_of_eq true (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000)) (R_trans true 2 (v s ⟨0,0,0,2⟩) (v s ⟨0,1000000000,0,1⟩) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000000,0,1⟩ (Eq.refl true))))) (R_add s true (0 + s.B (10 ^ 10)) (3 * (s.B (10 ^ 9) + 2)) ⟨0,10000000000,0,1⟩ 1 1 (R_add s true 0 (s.B (10 ^ 10)) ⟨0,10000000000,0,0⟩ 0 1 (R_trans true 0 (v s ⟨0,0,0,0⟩) (v s ⟨0,10000000000,0,0⟩) (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,10000000000,0,0⟩)) (R_of_eq true (s.B (10 ^ 10)) (v s ⟨0,10000000000,0,1⟩) (v_B s 10000000000))) (R_trans true (3 * (s.B (10 ^ 9) + 2)) (v s ⟨0,1000000000,0,6⟩) (v s ⟨0,10000000000,0,1⟩) (BoundCore.R_mul s true 3 (s.B (10 ^ 9) + 2) ⟨0,0,0,3⟩ ⟨0,1000000000,0,2⟩ (R_of_eq true 3 (v s ⟨0,0,0,3⟩) (v_lit s 3)) (R_add s true (s.B (10 ^ 9)) 2 ⟨0,1000000000,0,1⟩ 1 1 (R_of_eq true (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000)) (R_trans true 2 (v s ⟨0,0,0,2⟩) (v s ⟨0,1000000000,0,1⟩) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000000,0,1⟩ (Eq.refl true)))))) (Nat.le_of_lt (lt_of_dom s ⟨0,1000000000,0,6⟩ ⟨0,10000000000,0,1⟩ (Eq.refl true)))))) (R_trans true 0 (v s ⟨0,0,0,0⟩) (v s ⟨0,11000000000,0,0⟩) (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,11000000000,0,0⟩))) (R_trans true 3 (v s ⟨0,0,0,3⟩) (v s ⟨0,11000000000,0,1⟩) (R_of_eq true 3 (v s ⟨0,0,0,3⟩) (v_lit s 3)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,11000000000,0,1⟩ (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,12000000000,0,10⟩ ⟨0,1000000000000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 12)) (v s ⟨0,1000000000000,0,1⟩) (v_B s 1000000000000))))
  have zero : Digits (s.mesoWidth) src 0 (fun _ => 0) := .const _
  have tile (d : B.D) : Digits (s.mesoWidth) src 1 (fun t => B.kit.charge t.2 d) :=
    (r.snd.gate_digits h.narrow (fun v => B.kit.charge v d)).mono (by rw [Nat.mul_zero])
  have le : 2^(s.B (10^9)) ≤ 2^(s.loomBudget) := by exact Nat.le_trans (L_pow s true 2 (s.B (10 ^ 9)) ⟨0,0,0,1⟩ ⟨0,1000000000,0,1⟩ (L_lit_hi s 2 1 (Eq.refl true)) (R_of_eq true (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000))) (Nat.le_trans (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,1000000000,0,1⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true)))) (L_pow s false 2 s.loomBudget ⟨0,0,0,1⟩ ⟨0,100000000000000000000,0,1⟩ (L_lit_lo s 2 1 (Eq.refl true)) (R_of_eq false (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000))))
  refine {
    dim := h.dim
    row_fast := (s.fast_headerCodec.prod (fast_short h.narrow)).mono
      (by exact Nat.le_trans (R_add s true (s.B (10 ^ 9) + ((tiny B.kit.R).len + 1)) 1 ⟨0,1000000000,0,2⟩ 2 1 (R_add s true (s.B (10 ^ 9)) ((tiny B.kit.R).len + 1) ⟨0,1000000000,0,1⟩ 1 1 (R_of_eq true (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000)) (R_trans true ((tiny B.kit.R).len + 1) (v s ⟨0,200,0,2⟩) (v s ⟨0,1000000000,0,1⟩) (R_add s true (tiny B.kit.R).len 1 ⟨0,200,0,1⟩ 1 1 (R_trans true (tiny B.kit.R).len (s.B 200) (v s ⟨0,200,0,1⟩) (tile_len h) (R_of_eq true (s.B 200) (v s ⟨0,200,0,1⟩) (v_B s 200))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,200,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,200,0,1⟩ (Eq.refl true))))) (Nat.le_of_lt (lt_of_dom s ⟨0,200,0,2⟩ ⟨0,1000000000,0,1⟩ (Eq.refl true))))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000000,0,1⟩ (Eq.refl true))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,1000000000,0,3⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000))))
    test := h.test
    mark := mark.mono (s.B_pos _)
    label := (r.fst.fst.prod r.fst.snd.fst).mono (Nat.zero_le _)
    weight := (r.snd.gate_digits h.narrow B.kit.wt).mono (by rw [Nat.mul_zero]; exact Nat.le_trans (R_add s true 0 1 ⟨0,0,0,0⟩ 0 1 (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000))))
    exp := ((Digits.ite anchor shift zero).add (tile B.gate.τ) (s.B (10^9)) h.exp_bound).mono (by exact Nat.le_trans (BoundCore.R_mul s true (s.B (10 ^ 9) + 2) (s.B (10 ^ 9) + s.B (10 ^ 10) + 0 + 1 + 1 + 2) ⟨0,1000000000,0,2⟩ ⟨0,10000000000,0,5⟩ (R_add s true (s.B (10 ^ 9)) 2 ⟨0,1000000000,0,1⟩ 1 1 (R_of_eq true (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000)) (R_trans true 2 (v s ⟨0,0,0,2⟩) (v s ⟨0,1000000000,0,1⟩) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000000,0,1⟩ (Eq.refl true))))) (R_add s true (s.B (10 ^ 9) + s.B (10 ^ 10) + 0 + 1 + 1) 2 ⟨0,10000000000,0,4⟩ 4 1 (R_add s true (s.B (10 ^ 9) + s.B (10 ^ 10) + 0 + 1) 1 ⟨0,10000000000,0,3⟩ 3 1 (R_add s true (s.B (10 ^ 9) + s.B (10 ^ 10) + 0) 1 ⟨0,10000000000,0,2⟩ 2 1 (R_add s true (s.B (10 ^ 9) + s.B (10 ^ 10)) 0 ⟨0,10000000000,0,2⟩ 2 0 (R_add s true (s.B (10 ^ 9)) (s.B (10 ^ 10)) ⟨0,10000000000,0,1⟩ 1 1 (R_trans true (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v s ⟨0,10000000000,0,1⟩) (R_of_eq true (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000)) (Nat.le_of_lt (lt_of_dom s ⟨0,1000000000,0,1⟩ ⟨0,10000000000,0,1⟩ (Eq.refl true)))) (R_of_eq true (s.B (10 ^ 10)) (v s ⟨0,10000000000,0,1⟩) (v_B s 10000000000))) (R_trans true 0 (v s ⟨0,0,0,0⟩) (v s ⟨0,10000000000,0,0⟩) (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,10000000000,0,0⟩))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,10000000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,10000000000,0,1⟩ (Eq.refl true))))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,10000000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,10000000000,0,1⟩ (Eq.refl true))))) (R_trans true 2 (v s ⟨0,0,0,2⟩) (v s ⟨0,10000000000,0,1⟩) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,10000000000,0,1⟩ (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,11000000000,0,10⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000))))
    exp_small := fun t => (h.exp_bound t).trans le
    charge := fun d => ?_
    charge_small := fun t d => (h.charge_bound t d).trans le
  }
  have bonus : Digits (s.mesoWidth) src ((s.B (10^9))+(s.B (10^12))+0+1) (fun t => B.bonus B.offset t d) :=
    (Digits.ite anchor (offset d) zero).congr (by intro t; rw [Bus.bonus]; split <;> rfl)
  exact ((tile d).add bonus (s.B (10^9)) (fun t => h.charge_bound t d)).mono (by exact Nat.le_trans (BoundCore.R_mul s true (s.B (10 ^ 9) + 2) (1 + (s.B (10 ^ 9) + s.B (10 ^ 12) + 0 + 1) + 2) ⟨0,1000000000,0,2⟩ ⟨0,1000000000000,0,5⟩ (R_add s true (s.B (10 ^ 9)) 2 ⟨0,1000000000,0,1⟩ 1 1 (R_of_eq true (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000)) (R_trans true 2 (v s ⟨0,0,0,2⟩) (v s ⟨0,1000000000,0,1⟩) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000000,0,1⟩ (Eq.refl true))))) (R_add s true (1 + (s.B (10 ^ 9) + s.B (10 ^ 12) + 0 + 1)) 2 ⟨0,1000000000000,0,4⟩ 4 1 (R_add s true 1 (s.B (10 ^ 9) + s.B (10 ^ 12) + 0 + 1) ⟨0,1000000000000,0,1⟩ 1 3 (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000000000,0,1⟩ (Eq.refl true)))) (R_add s true (s.B (10 ^ 9) + s.B (10 ^ 12) + 0) 1 ⟨0,1000000000000,0,2⟩ 2 1 (R_add s true (s.B (10 ^ 9) + s.B (10 ^ 12)) 0 ⟨0,1000000000000,0,2⟩ 2 0 (R_add s true (s.B (10 ^ 9)) (s.B (10 ^ 12)) ⟨0,1000000000000,0,1⟩ 1 1 (R_trans true (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v s ⟨0,1000000000000,0,1⟩) (R_of_eq true (s.B (10 ^ 9)) (v s ⟨0,1000000000,0,1⟩) (v_B s 1000000000)) (Nat.le_of_lt (lt_of_dom s ⟨0,1000000000,0,1⟩ ⟨0,1000000000000,0,1⟩ (Eq.refl true)))) (R_of_eq true (s.B (10 ^ 12)) (v s ⟨0,1000000000000,0,1⟩) (v_B s 1000000000000))) (R_trans true 0 (v s ⟨0,0,0,0⟩) (v s ⟨0,1000000000000,0,0⟩) (R_of_eq true 0 (v s ⟨0,0,0,0⟩) (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,1000000000000,0,0⟩))) (R_trans true 1 (v s ⟨0,0,0,1⟩) (v s ⟨0,1000000000000,0,1⟩) (R_of_eq true 1 (v s ⟨0,0,0,1⟩) (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000000000,0,1⟩ (Eq.refl true)))))) (R_trans true 2 (v s ⟨0,0,0,2⟩) (v s ⟨0,1000000000000,0,1⟩) (R_of_eq true 2 (v s ⟨0,0,0,2⟩) (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000000000,0,1⟩ (Eq.refl true)))))) (Nat.le_trans (Nat.le_of_lt (lt_of_dom s ⟨0,1001000000000,0,10⟩ ⟨0,100000000000000000000,0,1⟩ (Eq.refl true))) (R_of_eq false (s.B (10 ^ 20)) (v s ⟨0,100000000000000000000,0,1⟩) (v_B s 100000000000000000000))))

end Small
end Bus

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end
