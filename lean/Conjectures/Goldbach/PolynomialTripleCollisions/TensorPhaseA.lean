import Conjectures.Goldbach.PolynomialTripleCollisions.TensorCargo
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorCore
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorLoom
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorScript
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorSeparator
import Conjectures.Goldbach.PolynomialTripleCollisions.TensorSoup
import Mathlib.Tactic.NormNum

/-
SPDX-License-Identifier: Apache-2.0
Source: OpenAI math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changed for the platform: combined the files identified below, made instance
and proof arguments explicit and expanded local abbreviations.
-/

-- Adapted from lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseALoomHost.lean
section TensorSourceDiagonalPhaseALoomHost
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
private def gradePhaseALoomHost0 : ℕ := 1000000000000
private def gradePhaseALoomHost1 : ℕ := 1001000000000
private def gradePhaseALoomHost2 : ℕ := (10^20)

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

theorem narrow (h : B.Small) : (tiny B.kit.R).len ≤ max 4 (s.mesoWidth) :=
  le_trans (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,200,0,1⟩) _ (R_trans true _ _ _ (h.tile_len) (R_of_eq true _ _ (v_B s 200)))
              (@Nat.le_trans (BoundCore.v s ⟨0,200,0,1⟩) (BoundCore.v s ⟨0,1000,0,1⟩) _ (Nat.le_of_lt (lt_of_dom s ⟨0,200,0,1⟩ ⟨0,1000,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s 1000))))) (le_max_right _ (s.mesoWidth))

variable {σ : Type} {S : Signals σ}

theorem preamble (h : B.Small) {r : σ → B.Record} (hr : B.recordCodec.Easy (s.mesoWidth) S 0 r) :
    Test (s.mesoWidth) S (s.B (10^9)) (fun x => B.Preamble (r x)) := by
  have first (a) : Bit (s.mesoWidth) S 0 (fun x => s.headerBit (r x).1 a) := hr.fst _
  let check (a) := (hr.snd.gate_test h.narrow (fun t => B.kit.terminal t = some (s.early a))).imp
    ((hr.snd.gate h.narrow B.kit.bit).eq (first a))
  have hl : s.headerLen ≤ 3*s.L+2 := s.header_len
  exact (Test.all check).mono (by
    rw [Nat.card_fin, Nat.mul_zero]
    exact (@Nat.le_trans _ (BoundCore.v s ⟨0,1000000,0,20⟩) _
        (R_mul s true _ _ ⟨0,1000000,0,4⟩ ⟨0,0,0,5⟩
          (R_trans true _ _ _ (hl)
            (R_add s true _ _ ⟨0,1000000,0,3⟩ 3 1
              (R_mul s true _ _ ⟨0,0,0,3⟩ ⟨0,1000000,0,1⟩ (R_of_eq true _ _ (v_lit s 3)) (R_of_eq true _ _ (v_B s 1000000)))
              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000,0,1⟩ rfl)))))
          (R_add s true _ _ ⟨0,0,0,4⟩ 4 1
            (R_add s true _ _ ⟨0,0,0,3⟩ 3 1
              (R_add s true _ _ ⟨0,0,0,1⟩ 1 2
                (R_add s true _ _ ⟨0,0,0,0⟩ 0 1 (R_of_eq true _ _ (v_lit s 0)) (R_of_eq true _ _ (v_lit s 1)))
                (R_add s true _ _ ⟨0,0,0,1⟩ 1 1
                  (R_add s true _ _ ⟨0,0,0,1⟩ 1 0
                    (R_add s true _ _ ⟨0,0,0,0⟩ 0 1 (R_of_eq true _ _ (v_lit s 0)) (R_of_eq true _ _ (v_lit s 1))) (R_of_eq true _ _ (v_lit s 0))) (R_of_eq true _ _ (v_lit s 1)))) (R_of_eq true _ _ (v_lit s 1))) (R_of_eq true _ _ (v_lit s 1))))
        (@Nat.le_trans (BoundCore.v s ⟨0,1000000,0,20⟩) (BoundCore.v s ⟨0,1000000000,0,1⟩) _
          (Nat.le_of_lt (lt_of_dom s ⟨0,1000000,0,20⟩ ⟨0,1000000000,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s 1000000000)))))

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
      exact (@Nat.le_trans _ (BoundCore.v s ⟨0,200,0,4⟩) _
          (R_add s true _ _ ⟨0,200,0,2⟩ 2 2
            (R_add s true _ _ ⟨0,200,0,1⟩ 1 1 (R_trans true _ _ _ (h.tile_len) (R_of_eq true _ _ (v_B s 200)))
              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,200,0,1⟩ rfl))))
            (R_add s true _ _ ⟨0,200,0,1⟩ 1 1 (R_trans true _ _ _ (h.tile_len) (R_of_eq true _ _ (v_B s 200)))
              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,200,0,1⟩ rfl)))))
          (@Nat.le_trans (BoundCore.v s ⟨0,200,0,4⟩) (BoundCore.v s ⟨0,1000,0,1⟩) _ (Nat.le_of_lt (lt_of_dom s ⟨0,200,0,4⟩ ⟨0,1000,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s 1000))))) p).mono (by simp)
  have outer (i) :=
    (gate (fun a => B.Bridge a.1 a.2 i)).and
      ((hr'.fst.eq (s.easy_neighbor hr.fst i)).and (hr'.snd.snd.eq hr.snd.snd))
  have inner := (gate (fun a => B.Internal a.1 a.2)).and (hr'.eq hr)
  exact (inner.or (Test.ex outer)).mono (by
    rw [Nat.card_fin]
    exact (@Nat.le_trans _ (BoundCore.v s ⟨0,2000000,0,15⟩) _
        (R_add s true _ _ ⟨0,2000000,0,14⟩ 14 1
          (R_add s true _ _ ⟨0,2000000,0,1⟩ 1 13
            (R_trans true _ _ _
              (R_add s true _ _ ⟨0,1000000,0,9⟩ 9 1
                (R_add s true _ _ ⟨0,1000000,0,1⟩ 1 8
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ rfl)))
                  (R_mul s true _ _ ⟨0,1000000,0,4⟩ ⟨0,0,0,2⟩
                    (R_trans true _ _ _ (s.header_len)
                      (R_add s true _ _ ⟨0,1000000,0,3⟩ 3 1
                        (R_mul s true _ _ ⟨0,0,0,3⟩ ⟨0,1000000,0,1⟩ (R_of_eq true _ _ (v_lit s 3)) (R_of_eq true _ _ (v_B s 1000000)))
                        (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000,0,1⟩ rfl)))))
                    (R_add s true _ _ ⟨0,0,0,0⟩ 0 2
                      (R_add s true _ _ ⟨0,0,0,0⟩ 0 0 (R_of_eq true _ _ (v_lit s 0)) (R_of_eq true _ _ (v_lit s 0))) (R_of_eq true _ _ (v_lit s 2)))))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ rfl)))) (Nat.le_of_lt (lt_of_dom s ⟨0,1000000,0,10⟩ ⟨0,2000000,0,1⟩ rfl)))
            (R_mul s true _ _ ⟨0,1000000,0,1⟩ ⟨0,1000000,0,13⟩ (R_of_eq true _ _ (v_B s 1000000))
              (R_add s true _ _ ⟨0,1000000,0,12⟩ 12 1
                (R_add s true _ _ ⟨0,1000000,0,11⟩ 11 1
                  (R_add s true _ _ ⟨0,1000000,0,1⟩ 1 10
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ rfl)))
                    (R_add s true _ _ ⟨0,1000000,0,9⟩ 9 1
                      (R_add s true _ _ ⟨0,1000000,0,3⟩ 3 6
                        (R_mul s true _ _ ⟨0,1000000,0,1⟩ ⟨0,0,0,3⟩
                          (R_trans true _ _ _ (s.pid_len.le) (R_of_eq true _ _ (v_B s 1000000)))
                          (R_add s true _ _ ⟨0,0,0,1⟩ 1 2
                            (R_add s true _ _ ⟨0,0,0,0⟩ 0 1 (R_of_eq true _ _ (v_lit s 0))
                              (R_add s true _ _ ⟨0,0,0,0⟩ 0 1 (R_of_eq true _ _ (v_lit s 0)) (R_of_eq true _ _ (v_lit s 1)))) (R_of_eq true _ _ (v_lit s 2))))
                        (R_mul s true _ _ ⟨0,1000000,0,3⟩ ⟨0,0,0,2⟩
                          (R_trans true _ _ _ (s.pin_len)
                            (R_add s true _ _ ⟨0,1000000,0,2⟩ 2 1
                              (R_mul s true _ _ ⟨0,0,0,2⟩ ⟨0,1000000,0,1⟩ (R_of_eq true _ _ (v_lit s 2)) (R_of_eq true _ _ (v_B s 1000000)))
                              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ rfl)))))
                          (R_add s true _ _ ⟨0,0,0,0⟩ 0 2
                            (R_add s true _ _ ⟨0,0,0,0⟩ 0 0 (R_of_eq true _ _ (v_lit s 0)) (R_of_eq true _ _ (v_lit s 0))) (R_of_eq true _ _ (v_lit s 2)))))
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ rfl)))))
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ rfl))))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ rfl))))))
          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,2000000,0,1⟩ rfl))))
        (@Nat.le_trans (BoundCore.v s ⟨0,2000000,0,15⟩) (BoundCore.v s ⟨0,10000000000,0,1⟩) _
          (Nat.le_of_lt (lt_of_dom s ⟨0,2000000,0,15⟩ ⟨0,10000000000,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s 10000000000)))))

theorem test (h : B.Small) :
    Test (s.mesoWidth) B.recordCodec.env.src (s.loomBudget) B.loom.test := by
  have hr : B.recordCodec.env.Easy (s.mesoWidth) B.recordCodec.env.src 0 id := .id _
  exact ((h.preamble hr.self).and
    (Test.all fun i => h.link (hr.self.prod (.const i)) (hr.nbr i))).mono (by
      rw [Nat.card_fin]; exact (@Nat.le_trans _ (BoundCore.v s ⟨0,10000000000,0,10⟩) _
              (R_add s true _ _ ⟨0,10000000000,0,9⟩ 9 1
                (R_add s true _ _ ⟨0,10000000000,0,1⟩ 1 8
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_B s 1000000000))
                    (Nat.le_of_lt (lt_of_dom s ⟨0,1000000000,0,1⟩ ⟨0,10000000000,0,1⟩ rfl)))
                  (R_mul s true _ _ ⟨0,0,0,4⟩ ⟨0,10000000000,0,2⟩ (R_of_eq true _ _ (v_lit s 4))
                    (R_add s true _ _ ⟨0,10000000000,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s 10000000000))
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,10000000000,0,1⟩ rfl))))))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,10000000000,0,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,10000000000,0,10⟩) (BoundCore.v s ⟨0,gradePhaseALoomHost2,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,10000000000,0,10⟩ ⟨0,gradePhaseALoomHost2,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseALoomHost2)))))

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
    ((Nat.add_le_add hs (h.charge_tile ..)).trans (by exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,1000000,0,3⟩)) _
              (R_trans true _ _ _
                (L_add _ _ (BoundCore.v s ⟨0,1000000,0,2⟩)
                  (L_pow s true _ _ ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true _ _ (L_N s)) (R_of_eq true _ _ (v_lit s 2)))
                  (R_trans true _ _ _
                    (L_pow s true _ _ ⟨0,0,0,1⟩ ⟨0,1,0,1⟩ (L_lit_hi s 2 1 rfl) (R_of_eq true _ _ (v_B s 1)))
                    (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,1,0,1⟩ ⟨0,1000000,0,2⟩ rfl)))))
                (R_two true ((BoundCore.v s ⟨0,1000000,0,2⟩) + 1) (BoundCore.v s ⟨0,1000000,0,3⟩)
                  (R_add s true (BoundCore.v s ⟨0,1000000,0,2⟩) 1 ⟨0,1000000,0,2⟩ 2 1 (@Nat.le_refl (BoundCore.v s ⟨0,1000000,0,2⟩))
                    (R_trans true 1 _ _ (R_of_eq true 1 _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ rfl))))))
              (@Nat.le_trans (2^(BoundCore.v s ⟨0,1000000,0,3⟩)) (2^(BoundCore.v s ⟨0,1000000000,0,1⟩)) _
                (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,1000000,0,3⟩ ⟨0,1000000000,0,1⟩ rfl)))
                (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,1000000000,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s 1000000000)))))))

theorem charge_bound (h : B.Small) (r : B.Record) (d : B.D) :
    (B.loom.charge r d).natAbs ≤ 2^(s.B (10^9)) := by
  have hs : (B.bonus B.offset r d).natAbs ≤ s.D+s.D := by
    rw [bonus]
    split
    · exact h.offset_bound ..
    · exact Nat.zero_le _
  exact (Int.natAbs_add_le ..).trans
    ((Nat.add_le_add (h.charge_tile ..) hs).trans (by exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,1000000,0,4⟩)) _
              (R_trans true _ _ _
                (L_add _ _ (BoundCore.v s ⟨0,1000000,0,3⟩)
                  (R_trans true _ _ _
                    (L_pow s true _ _ ⟨0,0,0,1⟩ ⟨0,1,0,1⟩ (L_lit_hi s 2 1 rfl) (R_of_eq true _ _ (v_B s 1)))
                    (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,1,0,1⟩ ⟨0,1000000,0,3⟩ rfl))))
                  (R_trans true _ _ _
                    (L_add _ _ (BoundCore.v s ⟨0,1000000,0,2⟩)
                      (L_pow s true _ _ ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true _ _ (L_N s)) (R_of_eq true _ _ (v_lit s 2)))
                      (L_pow s true _ _ ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true _ _ (L_N s)) (R_of_eq true _ _ (v_lit s 2))))
                    (R_two true ((BoundCore.v s ⟨0,1000000,0,2⟩) + 1) (BoundCore.v s ⟨0,1000000,0,3⟩)
                      (R_add s true (BoundCore.v s ⟨0,1000000,0,2⟩) 1 ⟨0,1000000,0,2⟩ 2 1 (@Nat.le_refl (BoundCore.v s ⟨0,1000000,0,2⟩))
                        (R_trans true 1 _ _ (R_of_eq true 1 _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ rfl)))))))
                (R_two true ((BoundCore.v s ⟨0,1000000,0,3⟩) + 1) (BoundCore.v s ⟨0,1000000,0,4⟩)
                  (R_add s true (BoundCore.v s ⟨0,1000000,0,3⟩) 1 ⟨0,1000000,0,3⟩ 3 1 (@Nat.le_refl (BoundCore.v s ⟨0,1000000,0,3⟩))
                    (R_trans true 1 _ _ (R_of_eq true 1 _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ rfl))))))
              (@Nat.le_trans (2^(BoundCore.v s ⟨0,1000000,0,4⟩)) (2^(BoundCore.v s ⟨0,1000000000,0,1⟩)) _
                (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,1000000,0,4⟩ ⟨0,1000000000,0,1⟩ rfl)))
                (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,1000000000,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s 1000000000)))))))

theorem fast (h : B.Small) : B.loom.Fast B.recordCodec := by
  let src := B.recordCodec.src
  have r : B.recordCodec.Easy (s.mesoWidth) src 0 id := .id _
  have mark : Bit (s.mesoWidth) src 1 (fun t => B.marked t.2) :=
    (r.snd.gate h.narrow B.marked).mono (by rw [Nat.mul_zero])
  have anchor : Test (s.mesoWidth) src (s.B (10^9)) (fun t => B.marked t.2 ∧ t.1.1 = s.origin) :=
    (mark.test.and (r.fst.fst.eq_const s.origin)).mono (by
      rw [s.pid_len]
      exact (@Nat.le_trans _ (BoundCore.v s ⟨0,1000000,0,4⟩) _
          (R_add s true _ _ ⟨0,1000000,0,3⟩ 3 1
            (R_add s true _ _ ⟨0,1000000,0,1⟩ 1 2
              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ rfl)))
              (R_mul s true _ _ ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true _ _ (v_B s 1000000))
                (R_add s true _ _ ⟨0,0,0,0⟩ 0 2 (R_of_eq true _ _ (v_lit s 0)) (R_of_eq true _ _ (v_lit s 2)))))
            (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ rfl))))
          (@Nat.le_trans (BoundCore.v s ⟨0,1000000,0,4⟩) (BoundCore.v s ⟨0,1000000000,0,1⟩) _
            (Nat.le_of_lt (lt_of_dom s ⟨0,1000000,0,4⟩ ⟨0,1000000000,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s 1000000000)))))
  have shift : Digits (s.mesoWidth) src (s.B (10^10)) (fun t => s.shift t.1.2.2) :=
    (r.fst.snd.snd.fin_val.cast.neg (s.B (10^9))
      (fun _ => (pin_bound _).trans (by exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,1000000,0,2⟩)) _
              (L_pow s true _ _ ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true _ _ (L_N s)) (R_of_eq true _ _ (v_lit s 2)))
              (@Nat.le_trans (2^(BoundCore.v s ⟨0,1000000,0,2⟩)) (2^(BoundCore.v s ⟨0,1000000000,0,1⟩)) _
                (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,1000000,0,2⟩ ⟨0,1000000000,0,1⟩ rfl)))
                (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,1000000000,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s 1000000000)))))))).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,1000000000,0,6⟩) _
              (R_mul s true _ _ ⟨0,1000000000,0,2⟩ ⟨0,0,0,3⟩
                (R_add s true _ _ ⟨0,1000000000,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s 1000000000))
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000000,0,1⟩ rfl))))
                (R_add s true _ _ ⟨0,0,0,0⟩ 0 3 (R_of_eq true _ _ (v_lit s 0)) (R_of_eq true _ _ (v_lit s 3))))
              (@Nat.le_trans (BoundCore.v s ⟨0,1000000000,0,6⟩) (BoundCore.v s ⟨0,10000000000,0,1⟩) _
                (Nat.le_of_lt (lt_of_dom s ⟨0,1000000000,0,6⟩ ⟨0,10000000000,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s 10000000000)))))
  have offset (d : B.D) : Digits (s.mesoWidth) src (s.B (10^12)) (fun t => B.offset t.1.2.2 d) := by
    have a : Digits (s.mesoWidth) src 0 (fun _ => B.gate.slope d) := .const _
    have b : Digits (s.mesoWidth) src 0 (fun _ => B.gate.limit d) := .const _
    have c := a.mul shift (s.B (10^9)) (fun _ => (h.step_bound _ d).trans (by exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,1000000,0,2⟩)) _
              (L_pow s true _ _ ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true _ _ (L_N s)) (R_of_eq true _ _ (v_lit s 2)))
              (@Nat.le_trans (2^(BoundCore.v s ⟨0,1000000,0,2⟩)) (2^(BoundCore.v s ⟨0,1000000000,0,1⟩)) _
                (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,1000000,0,2⟩ ⟨0,1000000000,0,1⟩ rfl)))
                (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,1000000000,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s 1000000000)))))))
    exact (c.sub b (s.B (10^9)) (fun _ => (h.offset_bound _ d).trans (by exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,1000000,0,3⟩)) _
              (R_trans true _ _ _
                (L_add _ _ (BoundCore.v s ⟨0,1000000,0,2⟩)
                  (L_pow s true _ _ ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true _ _ (L_N s)) (R_of_eq true _ _ (v_lit s 2)))
                  (L_pow s true _ _ ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true _ _ (L_N s)) (R_of_eq true _ _ (v_lit s 2))))
                (R_two true ((BoundCore.v s ⟨0,1000000,0,2⟩) + 1) (BoundCore.v s ⟨0,1000000,0,3⟩)
                  (R_add s true (BoundCore.v s ⟨0,1000000,0,2⟩) 1 ⟨0,1000000,0,2⟩ 2 1 (@Nat.le_refl (BoundCore.v s ⟨0,1000000,0,2⟩))
                    (R_trans true 1 _ _ (R_of_eq true 1 _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ rfl))))))
              (@Nat.le_trans (2^(BoundCore.v s ⟨0,1000000,0,3⟩)) (2^(BoundCore.v s ⟨0,1000000000,0,1⟩)) _
                (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,1000000,0,3⟩ ⟨0,1000000000,0,1⟩ rfl)))
                (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,1000000000,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s 1000000000)))))))).mono
      (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,12000000000,0,10⟩) _
              (R_mul s true _ _ ⟨0,1000000000,0,2⟩ ⟨0,11000000000,0,5⟩
                (R_add s true _ _ ⟨0,1000000000,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s 1000000000))
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000000,0,1⟩ rfl))))
                (R_add s true _ _ ⟨0,11000000000,0,4⟩ 4 1
                  (R_add s true _ _ ⟨0,11000000000,0,4⟩ 4 0
                    (R_mul s true _ _ ⟨0,1000000000,0,2⟩ ⟨0,10000000000,0,2⟩
                      (R_add s true _ _ ⟨0,1000000000,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s 1000000000))
                        (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000000,0,1⟩ rfl))))
                      (R_add s true _ _ ⟨0,10000000000,0,1⟩ 1 1
                        (R_add s true _ _ ⟨0,10000000000,0,0⟩ 0 1
                          (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,10000000000,0,0⟩)) (R_of_eq true _ _ (v_B s 10000000000)))
                        (R_trans true _ _ _
                          (R_mul s true _ _ ⟨0,0,0,3⟩ ⟨0,1000000000,0,2⟩ (R_of_eq true _ _ (v_lit s 3))
                            (R_add s true _ _ ⟨0,1000000000,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s 1000000000))
                              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000000,0,1⟩ rfl)))))
                          (Nat.le_of_lt (lt_of_dom s ⟨0,1000000000,0,6⟩ ⟨0,10000000000,0,1⟩ rfl)))))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,11000000000,0,0⟩)))
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 3)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,3⟩ ⟨0,11000000000,0,1⟩ rfl)))))
              (@Nat.le_trans (BoundCore.v s ⟨0,12000000000,0,10⟩) (BoundCore.v s ⟨0,gradePhaseALoomHost0,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,12000000000,0,10⟩ ⟨0,gradePhaseALoomHost0,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseALoomHost0)))))
  have zero : Digits (s.mesoWidth) src 0 (fun _ => 0) := .const _
  have tile (d : B.D) : Digits (s.mesoWidth) src 1 (fun t => B.kit.charge t.2 d) :=
    (r.snd.gate_digits h.narrow (fun v => B.kit.charge v d)).mono (by rw [Nat.mul_zero])
  have le : 2^(s.B (10^9)) ≤ 2^(s.loomBudget) := by exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,1000000000,0,1⟩)) _
              (L_pow s true _ _ ⟨0,0,0,1⟩ ⟨0,1000000000,0,1⟩ (L_lit_hi s 2 1 rfl) (R_of_eq true _ _ (v_B s 1000000000)))
              (@Nat.le_trans (2^(BoundCore.v s ⟨0,1000000000,0,1⟩)) (2^(BoundCore.v s ⟨0,gradePhaseALoomHost2,0,1⟩)) _
                (Nat.le_of_lt
                  (two_lt (lt_of_dom s ⟨0,1000000000,0,1⟩ ⟨0,gradePhaseALoomHost2,0,1⟩ rfl)))
                (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,gradePhaseALoomHost2,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s gradePhaseALoomHost2)))))
  refine {
    dim := h.dim
    row_fast := (s.fast_headerCodec.prod (fast_short h.narrow)).mono
      (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,1000000000,0,3⟩) _
              (R_add s true _ _ ⟨0,1000000000,0,2⟩ 2 1
                (R_add s true _ _ ⟨0,1000000000,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s 1000000000))
                  (R_trans true _ _ _
                    (R_add s true _ _ ⟨0,200,0,1⟩ 1 1 (R_trans true _ _ _ (h.tile_len) (R_of_eq true _ _ (v_B s 200)))
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,200,0,1⟩ rfl)))) (Nat.le_of_lt (lt_of_dom s ⟨0,200,0,2⟩ ⟨0,1000000000,0,1⟩ rfl))))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000000,0,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,1000000000,0,3⟩) (BoundCore.v s ⟨0,gradePhaseALoomHost2,0,1⟩) _
                (Nat.le_of_lt (lt_of_dom s ⟨0,1000000000,0,3⟩ ⟨0,gradePhaseALoomHost2,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseALoomHost2)))))
    test := h.test
    mark := mark.mono (s.B_pos _)
    label := (r.fst.fst.prod r.fst.snd.fst).mono (Nat.zero_le _)
    weight := (r.snd.gate_digits h.narrow B.kit.wt).mono (by rw [Nat.mul_zero]; exact (@Nat.le_trans _ (BoundCore.v s ⟨0,0,0,1⟩) _
              (R_add s true _ _ ⟨0,0,0,0⟩ 0 1 (R_of_eq true _ _ (v_lit s 0)) (R_of_eq true _ _ (v_lit s 1)))
              (@Nat.le_trans (BoundCore.v s ⟨0,0,0,1⟩) (BoundCore.v s ⟨0,gradePhaseALoomHost2,0,1⟩) _
                (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseALoomHost2,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseALoomHost2)))))
    exp := ((Digits.ite anchor shift zero).add (tile B.gate.τ) (s.B (10^9)) h.exp_bound).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,11000000000,0,10⟩) _
              (R_mul s true _ _ ⟨0,1000000000,0,2⟩ ⟨0,10000000000,0,5⟩
                (R_add s true _ _ ⟨0,1000000000,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s 1000000000))
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000000,0,1⟩ rfl))))
                (R_add s true _ _ ⟨0,10000000000,0,4⟩ 4 1
                  (R_add s true _ _ ⟨0,10000000000,0,3⟩ 3 1
                    (R_add s true _ _ ⟨0,10000000000,0,2⟩ 2 1
                      (R_add s true _ _ ⟨0,10000000000,0,2⟩ 2 0
                        (R_add s true _ _ ⟨0,10000000000,0,1⟩ 1 1
                          (R_trans true _ _ _ (R_of_eq true _ _ (v_B s 1000000000))
                            (Nat.le_of_lt (lt_of_dom s ⟨0,1000000000,0,1⟩ ⟨0,10000000000,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s 10000000000)))
                        (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,10000000000,0,0⟩)))
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,10000000000,0,1⟩ rfl))))
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,10000000000,0,1⟩ rfl))))
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,10000000000,0,1⟩ rfl)))))
              (@Nat.le_trans (BoundCore.v s ⟨0,11000000000,0,10⟩) (BoundCore.v s ⟨0,gradePhaseALoomHost2,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,11000000000,0,10⟩ ⟨0,gradePhaseALoomHost2,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseALoomHost2)))))
    exp_small := fun t => (h.exp_bound t).trans le
    charge := fun d => ?_
    charge_small := fun t d => (h.charge_bound t d).trans le
  }
  have bonus : Digits (s.mesoWidth) src ((s.B (10^9))+(s.B (10^12))+0+1) (fun t => B.bonus B.offset t d) :=
    (Digits.ite anchor (offset d) zero).congr (by intro t; rw [Bus.bonus]; split <;> rfl)
  exact ((tile d).add bonus (s.B (10^9)) (fun t => h.charge_bound t d)).mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseALoomHost1,0,10⟩) _
              (R_mul s true _ _ ⟨0,1000000000,0,2⟩ ⟨0,gradePhaseALoomHost0,0,5⟩
                (R_add s true _ _ ⟨0,1000000000,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s 1000000000))
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000000,0,1⟩ rfl))))
                (R_add s true _ _ ⟨0,gradePhaseALoomHost0,0,4⟩ 4 1
                  (R_add s true _ _ ⟨0,gradePhaseALoomHost0,0,1⟩ 1 3
                    (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseALoomHost0,0,1⟩ rfl)))
                    (R_add s true _ _ ⟨0,gradePhaseALoomHost0,0,2⟩ 2 1
                      (R_add s true _ _ ⟨0,gradePhaseALoomHost0,0,2⟩ 2 0
                        (R_add s true _ _ ⟨0,gradePhaseALoomHost0,0,1⟩ 1 1
                          (R_trans true _ _ _ (R_of_eq true _ _ (v_B s 1000000000))
                            (Nat.le_of_lt (lt_of_dom s ⟨0,1000000000,0,1⟩ ⟨0,gradePhaseALoomHost0,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradePhaseALoomHost0)))
                        (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 0)) (le_of_zeros s ⟨0,0,0,0⟩ ⟨0,gradePhaseALoomHost0,0,0⟩)))
                      (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1))
                        (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradePhaseALoomHost0,0,1⟩ rfl)))))
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2))
                    (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradePhaseALoomHost0,0,1⟩ rfl)))))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseALoomHost1,0,10⟩) (BoundCore.v s ⟨0,gradePhaseALoomHost2,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradePhaseALoomHost1,0,10⟩ ⟨0,gradePhaseALoomHost2,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseALoomHost2)))))

end Small
end Bus

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end TensorSourceDiagonalPhaseALoomHost

-- Adapted from lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseAWeave.lean
section TensorSourceDiagonalPhaseAWeave
section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Bus

variable {s : Scale} {B : Bus s}

theorem linked {V : Type} {G : Map V} {f : V → B.Record}
    (h : B.loom.Woven G f) (d : Dart V) :
    B.Linked (onDart f d) (onDart f (G.flip d)) :=
  (h d.1).2 d.2

theorem Linked.slot {d d' : Dart B.Record}
    (h : B.Linked d d') {i j} (hd : B.Slot (B.forget d) i j) :
    d'.1.1.1 = s.neighbor d.1.1.1 i ∧
    B.Slot (B.forget d') i j.rev ∧
    d'.1.1.2.2 = d.1.1.2.2 ∧ B.kit.bit d.1.2 = B.kit.bit d'.1.2 := by
  rcases h with h | ⟨i', ⟨⟨j', h₁,h₂⟩,hbit,_⟩,hpid,hpin⟩
  · exact (h.1.1 ⟨i,j,hd⟩).elim
  · have : (i,j) = (i',j') :=
      s.cableTerm_injective s.headerLen (Option.some.inj (hd.1.symm.trans h₁.1))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj this
    exact ⟨hpid,h₂,hpin,hbit⟩

structure Snapshot (B : Bus s) (x : s.Input) where
  V : Type
  [finite : Finite V]
  G : Map V
  f : V → B.Record
  woven : B.loom.Woven G f
  inputs : B.loom.Inputs x (Multiset.tab f)

namespace Snapshot

instance tensorSnapshotfinite {s : Scale} {B : Bus s} {y : s.Input} (x : Snapshot B y) : Finite x.V := x.finite

variable {x : s.Input} (S : Snapshot B x) (p : s.pid)

abbrev Local := {v : S.V // (S.f v).1.1 = p}
abbrev head (v : S.Local p) := (S.f v).1
abbrev tile (v : S.Local p) := (S.f v).2
def inner : Map (S.Local p) := S.G.induce _
abbrev terminal (v : S.Local p) := B.kit.terminal (S.tile p v)

theorem inner_flip (d : Dart (S.Local p)) :
    let d' := (S.inner p).flip d
    S.head p d'.1 = S.head p d.1 ∧ B.Fits (onDart (S.tile p) d) (onDart (S.tile p) d') := by
  dsimp only
  let a : Dart S.V := (d.1, d.2)
  have h : B.Linked (S.f d.1, d.2) (S.f (S.G.flip a).1, (S.G.flip a).2) := linked S.woven a
  unfold inner
  rcases h with ⟨hfit,hh⟩ | ⟨i,hbridge,hpid,_⟩
  · have hp : (S.f (S.G.flip a).1).1.1 = p := (congrArg Prod.fst hh).trans d.1.property
    rw [S.G.induce_flip_of_pos _ d hp]
    exact ⟨hh,hfit.2⟩
  · have hp : (S.f (S.G.flip a).1).1.1 ≠ p := by
      rw [show _ = s.neighbor ((S.f d.1).1.1) i from hpid, d.1.property]
      intro h
      simpa [Scale.neighbor] using congrFun h i
    rw [S.G.induce_flip_of_neg _ d hp]
    exact ⟨rfl,hbridge.2.2⟩

theorem inner_match :
    (S.inner p).Match (onPorts B.kit.sock (S.tile p)) :=
  fun d => (S.inner_flip p d).2

abbrev Rooted (v : S.Local p) := S.terminal p v = some B.root

theorem rooted :
    ∃ v : S.Local p, S.Rooted p v ∧ (S.head p v).2.1 = x p ∧
      ∀ w, S.Rooted p w → w = v := by
  let R := {v : S.V // B.marked (S.f v).2}
  have he :
      Multiset.tab (fun v : R => ((S.f v).1.1, (S.f v).1.2.1)) =
        Multiset.tab (fun q => (q, x q)) := by
    have := S.inputs
    rw [Loom.Inputs, Multiset.filter_tab, Multiset.map_tab] at this
    exact this
  obtain ⟨e,he⟩ := Multiset.tab_eq_iff.mp he
  let u := e.symm p
  have hu : e u = p := e.apply_symm_apply p
  have hu' := he u
  rw [hu] at hu'
  refine ⟨⟨u, congrArg Prod.fst hu'⟩, (B.marked_iff _).mp u.property, congrArg Prod.snd hu', ?_⟩
  intro w hw
  let v : R := ⟨w,(B.marked_iff _).mpr hw⟩
  have hv : e v = p := (congrArg Prod.fst (he v)).symm.trans w.property
  exact Subtype.ext (congrArg (fun w : R => w.val) (e.injective (hv.trans hu.symm)))

theorem roots : B.kit.roots (Multiset.tab (S.tile p)) = 1 := by
  rw [Knit.roots, Multiset.map_tab, Multiset.count_tab, Nat.card_eq_one_iff_unique]
  obtain ⟨v,hv,_,h⟩ := S.rooted p
  exact ⟨⟨fun a b => Subtype.ext ((h _ a.2).trans (h _ b.2).symm)⟩, ⟨⟨v,hv⟩⟩⟩

theorem panel : (S.inner p).Panel (S.terminal p) := by
  obtain ⟨v,_⟩ := S.rooted p
  exact (B.kit.toKnit.sound ⟨v⟩ _ _ (S.inner_match p) (S.roots p).le).2

def pin := (S.head p ((S.panel p).root B.root)).2.2

theorem head_eq (v : S.Local p) : S.head p v = (p, x p, S.pin p) := by
  have hc (w : S.Local p) : S.head p v = S.head p w :=
    ((S.panel p).preconn v w).const _ (fun d => (S.inner_flip p d).1.symm)
  obtain ⟨w,_,hb,_⟩ := S.rooted p
  exact Prod.ext v.property (Prod.ext
    (show (S.head p v).2.1 = x p from hc w ▸ hb)
    (congrArg (fun h => h.2.2) (hc _)))

def line : s.Cables :=
  fun i j => B.kit.bit (S.tile p ((S.panel p).root (s.cable i j)))

theorem pair (i : Fin s.L) (j : Fin s.n) :
    S.line p i j = S.line (s.neighbor p i) i j.rev ∧ S.pin (s.neighbor p i) = S.pin p := by
  let v := (S.panel p).root (s.cable i j)
  let a : Dart S.V := (v, 0)
  obtain ⟨hq,hs,hpin,hbit⟩ :=
    (linked S.woven a).slot ⟨(S.panel p).terminal_root (s.cable i j), rfl⟩
  change (S.f (S.G.flip a).1).1.1 = s.neighbor (S.f v).1.1 i at hq
  rw [v.property] at hq
  let w : S.Local (s.neighbor p i) := ⟨_,hq⟩
  have hw : w = (S.panel _).root (s.cable i j.rev) := (S.panel _).eq_root hs.1
  constructor
  · unfold line
    rw [← hw]
    exact hbit
  · change (S.head _ w).2.2 = (S.head _ v).2.2 at hpin
    rw [S.head_eq, S.head_eq] at hpin
    exact hpin

def call : s.Call :=
  ⟨S.pin s.origin, S.line, fun p i j => (S.pair p i j).1⟩

theorem head_call (v : S.Local p) : S.head p v = s.header x S.call p := by
  have e := s.neighbor_const S.pin (fun p i => (S.pair p i ⟨0,s.n_pos⟩).2) p s.origin
  rw [S.head_eq, e]
  rfl

theorem valid : B.kit.Valid (s.query x S.call p) (Multiset.tab (S.tile p)) := by
  refine ⟨bal_tab.mpr ⟨_,S.inner_match p⟩, S.roots p, Knit.exposes_tab.mpr ?_⟩
  intro v t hv
  unfold Scale.query
  rcases s.terminal_cases t with ⟨a,rfl⟩ | ⟨i,j,rfl⟩
  · rw [s.ask_early, Scale.invoke, ← S.head_call p v]
    exact (S.woven v).1 a hv
  · rw [s.ask_cable, (S.panel p).eq_root hv]
    rfl

def deal : B.Deal x := ⟨S.call, fun p => ⟨_, S.valid p⟩⟩

theorem deal_records : B.records S.deal = Multiset.tab S.f := by
  let e : Sigma S.Local ≃ S.V := Equiv.sigmaFiberEquiv _
  rw [← Multiset.tab_reindex e S.f, Multiset.tab_sigma, Multiset.sum_tab, records]
  apply Finset.sum_congr rfl
  intro p _
  change (Multiset.tab (S.tile p)).map (Prod.mk (s.header x S.call p)) =
    Multiset.tab (fun v : S.Local p => S.f v)
  rw [Multiset.map_tab]
  apply congrArg
  funext v
  rw [← S.head_call p v]

end Snapshot

theorem extract (x : s.Input) (m : Multiset B.Record)
    (hm : B.loom.Valid x m) : ∃ t : B.Deal x, B.records t = m := by
  obtain ⟨V,_,f,G,rfl,h⟩ := hm.weavable
  let S : Snapshot B x := ⟨V,G,f,h,hm.inputs⟩
  exact ⟨S.deal, S.deal_records⟩

variable {x : s.Input}

structure Run (t : B.Deal x) where
  V : s.pid → Type
  [finite (p : s.pid) : Finite (V p)]
  tile (p : s.pid) : V p → B.kit.R
  G (p : s.pid) : Map (V p)
  fits (p : s.pid) : (G p).Match (onPorts B.kit.sock (tile p))
  tab (p : s.pid) : Multiset.tab (tile p) = (t.2 p).rows

namespace Run

instance tensorRunfinite {s : Scale} {B : Bus s} {y : s.Input} {t : B.Deal y} (x : Run t) (p : s.pid) : Finite (x.V p) := x.finite p

theorem exists_run (t : B.Deal x) : Nonempty (Run t) := by
  choose V _ f hf using (fun p => Multiset.exists_tab (t.2 p).rows)
  choose G hG using (fun p => (t.2 p).valid.exists_match (hf p))
  exact ⟨⟨V,f,G,hG,hf⟩⟩

open Map

variable {t : B.Deal x} (r : Run t) (p : s.pid)

def f (v : Sigma r.V) : B.Record :=
  (s.header x t.1 v.1, r.tile v.1 v.2)

theorem tab_f : Multiset.tab r.f = B.records t := by
  rw [Multiset.tab_sigma, Multiset.sum_tab, records]
  simp_rw [← r.tab, Multiset.map_tab]
  rfl

theorem inj : Function.Injective r.f := by
  rintro ⟨p,v⟩ ⟨q,w⟩ h
  have : p = q := congrArg (fun x => x.1.1) h
  subst q
  exact congrArg _ ((t.2 p).valid.inj (r.tab p) (congrArg Prod.snd h))

theorem panel : (r.G p).Panel (B.kit.terminal ∘ r.tile p) :=
  ((t.2 p).valid.sound (r.tab p) (r.fits p)).2

abbrev map : Map (Sigma r.V) := s.joinCables r.panel

theorem bit {v : r.V p} {a} (hv : B.kit.terminal (r.tile p v) = some a) :
    B.kit.bit (r.tile p v) = s.ask (s.invoke x t.1 p) a := by
  apply (t.2 p).valid.exposes _ _ a hv
  rw [← r.tab]
  exact Multiset.mem_tab.mpr ⟨v,rfl⟩

theorem preamble (v : Sigma r.V) : B.Preamble (r.f v) := by
  intro a hv
  exact (r.bit _ hv).trans (s.ask_early ..)

abbrev plug (d : Dart (r.V p)) := onDart r.f (embedDart p d)

abbrev stub := s.cableStub r.panel p

theorem slot (i j) :
    B.Slot (B.forget (r.plug p (r.stub p (i,j)))) i j :=
  ⟨(r.panel p).terminal_root _, rfl⟩

theorem eq_stub {d : Dart (r.V p)} {i j}
    (hs : B.Slot (B.forget (r.plug p d)) i j) :
    d = r.stub p (i,j) :=
  Prod.ext ((r.panel p).eq_root hs.1) hs.2

theorem bit_stub (i j) :
    B.kit.bit (r.plug p (r.stub p (i,j))).1.2 = t.1.2.val p i j :=
  (r.bit _ (r.slot p i j).1).trans (s.ask_cable ..)

theorem link_forward (d : Dart (r.V p)) :
    B.Linked (r.plug p d) (onDart r.f (r.map.flip (embedDart p d))) := by
  by_cases hd : d ∈ Set.range (r.stub p)
  · obtain ⟨⟨i,j⟩,rfl⟩ := hd
    rw [s.joinCables_flip_stub]
    let q := s.neighbor p i
    refine .inr ⟨i, ⟨⟨j,r.slot p i j,r.slot q i _⟩, ?_, ?_⟩, rfl,rfl⟩
    · exact (r.bit_stub p i j).trans ((t.1.2.property p i j).trans (r.bit_stub q i _).symm)
    · have h := r.fits p (r.stub p (i,j))
      rw [show (r.G p).flip (r.stub p (i,j)) = _ from (r.panel p).flip_root _] at h
      exact h
  · rw [s.joinCables_flip_other r.panel p d hd]
    refine .inl ⟨⟨?_, r.fits p d⟩,rfl⟩
    rintro ⟨i,j,h⟩
    exact hd ⟨_, (r.eq_stub p h).symm⟩

theorem link_back {d : Dart (r.V p)} (q : s.pid) {d' : Dart (r.V q)}
    (h : B.Linked (r.plug p d) (r.plug q d')) :
    embedDart q d' = r.map.flip (embedDart p d) := by
  rcases h with ⟨⟨hn,hf⟩,hh⟩ | ⟨i,⟨⟨j,hs,hs'⟩,_⟩,hq,_⟩
  · have : q = p := congrArg Prod.fst hh
    subst q
    have hn' : d ∉ Set.range (r.stub p) := by
      rintro ⟨⟨i,j⟩,rfl⟩
      exact hn ⟨i,j,r.slot p i j⟩
    rw [s.joinCables_flip_other r.panel p d hn']
    apply congrArg
    exact (t.2 p).valid.sock_inj (r.tab p) (Eq.trans hf (r.fits p d).symm)
  · change q = s.neighbor p i at hq
    subst q
    rw [r.eq_stub _ hs, r.eq_stub _ hs', s.joinCables_flip_stub]

theorem woven : B.loom.Woven r.map r.f := by
  rintro ⟨p,v⟩
  exact ⟨r.preamble _, fun u => r.link_forward p (v,u)⟩

theorem unique (H : Map (Sigma r.V)) (h : B.loom.Woven H r.f) : H = r.map := by
  apply Map.ext
  funext d
  have h := linked h d
  generalize H.flip d = e at *
  rcases d with ⟨⟨p,v⟩,i⟩
  rcases e with ⟨⟨q,w⟩,j⟩
  exact r.link_back p (d := (v,i)) q (d' := (w,j)) h

theorem neat [SparseGenus] : B.loom.Neat r.map r.f where
  woven := r.woven
  inj := r.inj
  unique := r.unique
  preconn := s.joinCables_preconn _
  sparse := SparseGenus.sparse (s.joinCables_limited _)

end Run

theorem correct [SparseGenus] (B : Bus s) : B.Correct where
  neat x t := by
    obtain ⟨r⟩ := Run.exists_run t
    exact ⟨_, _, _, _, r.tab_f, r.neat⟩
  extract := extract

end Bus

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end TensorSourceDiagonalPhaseAWeave

-- Adapted from lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseA.lean
section TensorSourceDiagonalPhaseA
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
private def gradePhaseA0 : ℕ := (((10^100)^10))
private def gradePhaseA1 : ℕ := (((10^100)^10) + 1000000)
private def gradePhaseA2 : ℕ := (((10^100)^10) + 1000000000)
private def gradePhaseA3 : ℕ := (((10^100)^10) + 10000000000)
private def gradePhaseA4 : ℕ := (((10^100)^10) + 10000000001)
private def gradePhaseA5 : ℕ := (((10^100)^10) + (10^20))
private def gradePhaseA6 : ℕ := (((10^120)^10))
private def gradePhaseA7 : ℕ := (4*((10^120)^10))
private def gradePhaseA8 : ℕ := (((10^130)^10))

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
  exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseA1,0,2⟩) _
      (R_add s true _ _ ⟨0,gradePhaseA1,0,1⟩ 1 1
        (R_trans true _ _ _
          (R_trans true _ _ _ (s.header_len)
            (R_add s true _ _ ⟨0,1000000,0,3⟩ 3 1
              (R_mul s true _ _ ⟨0,0,0,3⟩ ⟨0,1000000,0,1⟩ (R_of_eq true _ _ (v_lit s 3)) (R_of_eq true _ _ (v_B s 1000000)))
              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,1000000,0,1⟩ rfl)))))
          (Nat.le_of_lt (lt_of_dom s ⟨0,1000000,0,4⟩ ⟨0,gradePhaseA1,0,1⟩ rfl)))
        (R_mul s true _ _ ⟨0,1000000,0,1⟩ ⟨0,gradePhaseA0,0,1⟩ (R_of_eq true _ _ (v_B s 1000000)) (R_of_eq true _ _ (v_B s gradePhaseA0))))
      (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseA1,0,2⟩) (BoundCore.v s ⟨0,gradePhaseA3,0,1⟩) _
        (Nat.le_of_lt (lt_of_dom s ⟨0,gradePhaseA1,0,2⟩ ⟨0,gradePhaseA3,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseA3))))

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
  exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨1,gradePhaseA1,0,2⟩)) _
      (L_mul s true _ _ ⟨1,gradePhaseA1,0,1⟩ 1 1
        (R_trans true _ _ _
          (R_trans true _ _ _
            (L_add _ _ (BoundCore.v s ⟨0,1000000,0,2⟩)
              (L_pow s true _ _ ⟨0,1000000,0,1⟩ ⟨0,0,0,2⟩ (R_of_eq true _ _ (L_N s)) (R_of_eq true _ _ (v_lit s 2)))
              (R_trans true _ _ _ (L_lit_hi s 1 0 rfl)
                (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,0,0,0⟩ ⟨0,1000000,0,2⟩ rfl)))))
            (R_two true ((BoundCore.v s ⟨0,1000000,0,2⟩) + 1) (BoundCore.v s ⟨0,1000000,0,3⟩)
              (R_add s true (BoundCore.v s ⟨0,1000000,0,2⟩) 1 ⟨0,1000000,0,2⟩ 2 1 (@Nat.le_refl (BoundCore.v s ⟨0,1000000,0,2⟩))
                (R_trans true 1 _ _ (R_of_eq true 1 _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,1000000,0,1⟩ rfl))))))
          (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,1000000,0,3⟩ ⟨1,gradePhaseA1,0,1⟩ rfl))))
        (L_pow s true _ _ ⟨0,gradePhaseA1,0,1⟩ ⟨1,0,0,1⟩
          (L_pow s true _ _ ⟨0,gradePhaseA0,0,1⟩ ⟨0,1000000,0,1⟩
            (L_pow s true _ _ ⟨0,0,0,1⟩ ⟨0,gradePhaseA0,0,1⟩ (L_lit_hi s 2 1 rfl) (R_of_eq true _ _ (v_B s gradePhaseA0))) (R_of_eq true _ _ (v_B s 1000000))) (R_of_eq true _ _ (v_N s))))
      (@Nat.le_trans (2^(BoundCore.v s ⟨1,gradePhaseA1,0,2⟩)) (2^(BoundCore.v s ⟨1,gradePhaseA3,0,1⟩)) _
        (Nat.le_of_lt
          (two_lt (lt_of_dom s ⟨1,gradePhaseA1,0,2⟩ ⟨1,gradePhaseA3,0,1⟩ rfl)))
        (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨1,gradePhaseA3,0,1⟩ (L_lit_lo s 2 1 rfl)
          (R_mul s false _ _ ⟨1,0,0,1⟩ ⟨0,gradePhaseA3,0,1⟩ (R_of_eq false _ _ (v_N s)) (R_of_eq false _ _ (v_B s gradePhaseA3))))))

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
  exact ⟨size.trans (by exact (@Nat.le_trans _ (BoundCore.v s ⟨1,gradePhaseA4,0,1⟩) _
              (R_mul s true _ _ ⟨1,gradePhaseA3,0,1⟩ ⟨0,1,0,1⟩
                (R_mul s true _ _ ⟨1,0,0,1⟩ ⟨0,gradePhaseA3,0,1⟩ (R_of_eq true _ _ (v_N s)) (R_of_eq true _ _ (v_B s gradePhaseA3))) (R_of_eq true _ _ (v_B s 1)))
              (@Nat.le_trans (BoundCore.v s ⟨1,gradePhaseA4,0,1⟩) (BoundCore.v s ⟨1,gradePhaseA5,0,1⟩) _
                (Nat.le_of_lt (lt_of_dom s ⟨1,gradePhaseA4,0,1⟩ ⟨1,gradePhaseA5,0,1⟩ rfl))
                (R_mul s false _ _ ⟨1,0,0,1⟩ ⟨0,gradePhaseA5,0,1⟩ (R_of_eq false _ _ (v_N s)) (R_of_eq false _ _ (v_B s gradePhaseA5)))))), lo, hi⟩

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
    (by exact (@Nat.le_trans _ (BoundCore.v s ⟨1,gradePhaseA3,0,2⟩) _
            (R_add s true _ _ ⟨1,gradePhaseA3,0,1⟩ 1 1
              (R_mul s true _ _ ⟨1,0,0,1⟩ ⟨0,gradePhaseA3,0,1⟩ (R_of_eq true _ _ (v_N s)) (R_of_eq true _ _ (v_B s gradePhaseA3)))
              (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 2)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨1,gradePhaseA3,0,1⟩ rfl))))
            (@Nat.le_trans (BoundCore.v s ⟨1,gradePhaseA3,0,2⟩) (BoundCore.v s ⟨1,gradePhaseA4,0,1⟩) _
              (Nat.le_of_lt (lt_of_dom s ⟨1,gradePhaseA3,0,2⟩ ⟨1,gradePhaseA4,0,1⟩ rfl))
              (R_mul s false _ _ ⟨1,gradePhaseA3,0,1⟩ ⟨0,1,0,1⟩
                (R_mul s false _ _ ⟨1,0,0,1⟩ ⟨0,gradePhaseA3,0,1⟩ (R_of_eq false _ _ (v_N s)) (R_of_eq false _ _ (v_B s gradePhaseA3))) (R_of_eq false _ _ (v_B s 1))))))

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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem host_slab {F : Host s} (h : F.Fast) :
    ∃ a : Slab s.arity, a.Small (s.B p) (s.B 100) ∧ Works a F := by
  obtain ⟨a,hs,hv⟩ := (s.fast_invocCodec.mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseA2,0,1⟩) _ (R_of_eq true _ _ (v_B s gradePhaseA2))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseA2,0,1⟩) (BoundCore.v s ⟨0,gradePhaseA6,0,1⟩) _
                (Nat.le_of_lt (lt_of_dom s ⟨0,gradePhaseA2,0,1⟩ ⟨0,gradePhaseA6,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseA6)))))).slab
    (ask_easy _ _) h.digits (fun _ => h.bound ..)
  refine ⟨a, hs.mono (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradePhaseA7,0,81⟩) _
              (R_pow s true _ 4 ⟨0,gradePhaseA6,0,3⟩
                (R_add s true _ _ ⟨0,gradePhaseA6,0,2⟩ 2 1
                  (R_add s true _ _ ⟨0,gradePhaseA6,0,1⟩ 1 1
                    (R_trans true _ _ _
                      (R_trans true _ _ _ (arity_bound s) (R_of_eq true _ _ (v_B s gradePhaseA3)))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,gradePhaseA3,0,1⟩ ⟨0,gradePhaseA6,0,1⟩ rfl))) (R_of_eq true _ _ (v_B s gradePhaseA6)))
                  (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 6)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,6⟩ ⟨0,gradePhaseA6,0,1⟩ rfl)))))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradePhaseA7,0,81⟩) (BoundCore.v s ⟨0,gradePhaseA8,0,1⟩) _
                (Nat.le_of_lt (lt_of_dom s ⟨0,gradePhaseA7,0,81⟩ ⟨0,gradePhaseA8,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradePhaseA8))))) (by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,50,0,2⟩) _
              (R_add s true _ _ ⟨0,50,0,1⟩ 1 1 (R_of_eq true _ _ (v_B s 50))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 10)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,10⟩ ⟨0,50,0,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,50,0,2⟩) (BoundCore.v s ⟨0,100,0,1⟩) _ (Nat.le_of_lt (lt_of_dom s ⟨0,50,0,2⟩ ⟨0,100,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s 100))))), fun u => ?_⟩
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
end TensorSourceDiagonalPhaseA

-- Adapted from lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorMeso.lean
section TensorSourceDiagonalSeparatorMeso
open OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
private def gradeSeparatorMeso0 : ℕ := (10^20)
private def gradeSeparatorMeso1 : ℕ := (10^24)
private def gradeSeparatorMeso2 : ℕ := (1496577676626844588240573268701473812127674924007424*10^24)
private def gradeSeparatorMeso3 : ℕ := (10^100)
private def gradeSeparatorMeso4 : ℕ := (2*((10^90)^10))
private def gradeSeparatorMeso5 : ℕ := (((10^90)^10 * 10^2))
private def gradeSeparatorMeso6 : ℕ := (((10^90)^10 * 10^2) + 1)
private def gradeSeparatorMeso7 : ℕ := (((10^90)^10 * 10^2) + 2)
private def gradeSeparatorMeso8 : ℕ := (((10^90)^10 * 10^5))
private def gradeSeparatorMeso9 : ℕ := (4096*((10^90)^10 * 10^5))
private def gradeSeparatorMeso10 : ℕ := (4096*((10^90)^10 * 10^5) + 1)
private def gradeSeparatorMeso11 : ℕ := (45056*((10^90)^10 * 10^5))
private def gradeSeparatorMeso12 : ℕ := (45056001*((10^90)^10 * 10^2) + 2)
private def gradeSeparatorMeso13 : ℕ := (((10^95)^10))

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Graded

namespace Separator.Fast
variable [Numeric]

theorem cheap {M Q t : ℕ} (b : Budget)
    (room : 4*M+1 ≤ 2 ^ b.fuel 0)
    (room' : 1024*Q ≤ 2 ^ b.fuel 0)
    (time : t+1 ≤ b.fuel 0) (k) (fuel : b.fuel 34 ≤ k) :
    (alphabet M t).Fast b.w k ∧
    (Codec.fin M).Easy b.w (alphabet M t).src k key ∧
    Diagonal.Test b.w (input M t).env.src k (Separator.Test Q) := by
  have abc := recognize room time
  refine ⟨abc.fast.mono ((b.mono (by decide)).trans fuel), ?_, ?_⟩
  · exact (Codec.Easy.id (alphabet M t)).fst.apply (Fin.last t)
  · let src := (input M t).env.src
    have easy : (input M t).env.Easy b.w src (b.fuel 9) id := .id _

    have recInput := (Numeric.fin b M (by omega)).prod abc
    have len := recInput.fast.len_le
    have short := ((Numeric.fin b 4 four).mono (by decide : 1 ≤ 9)).fast.len_le
    have info : Info ⟨b, src⟩ 9 (input M t) id :=
      ⟨⟨len, easy.self⟩, fun i => ⟨len, (easy.nbr i).fst⟩, fun i => ⟨short, (easy.nbr i).snd⟩⟩
    exact (test info room' (Nat.le_of_lt time)).test.mono fuel

variable (s : Scale)

abbrev base := (10:ℕ)^24

def budget : Budget where
  w := s.mesoWidth
  fuel n := s.B (base * 32^n)
  big n := by
    have : base ≤ base * 32^n :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    exact (show 4096 ≤ s.B base by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,0,0,4096⟩) _ (R_of_eq true _ _ (v_lit s 4096))
              (@Nat.le_trans (BoundCore.v s ⟨0,0,0,4096⟩) (BoundCore.v s ⟨0,gradeSeparatorMeso1,0,1⟩) _
                (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,4096⟩ ⟨0,gradeSeparatorMeso1,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeSeparatorMeso1))))).trans (s.B_mono this)
  pow n := by rw [pow_succ (32:ℕ), ←s.B_mul, mul_assoc]

omit [Numeric] in
theorem fuel_low : (budget s).fuel 0 = s.B base := by
  change s.B (base * 32^0) = _
  rw [pow_zero, mul_one]

abbrev Q := s.B (((10^90)^10 * 10^2))
abbrev depth := (((10^90)^10 * 10^5)) * s.T

theorem meso : Nonempty (MesoScheme s) := by
  have ha : 2*s.mesoShrink ≤ Q s := by exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeSeparatorMeso4,0,2⟩) _
              (R_mul s true _ _ ⟨0,0,0,2⟩ ⟨0,gradeSeparatorMeso4,0,1⟩ (R_of_eq true _ _ (v_lit s 2)) (R_of_eq true _ _ (v_B s gradeSeparatorMeso4)))
              (@Nat.le_trans (BoundCore.v s ⟨0,gradeSeparatorMeso4,0,2⟩) (BoundCore.v s ⟨0,gradeSeparatorMeso5,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,gradeSeparatorMeso4,0,2⟩ ⟨0,gradeSeparatorMeso5,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeSeparatorMeso5))))
  have hb : 4 * Q s ≤ 2 ^ depth s := by exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,0,1,gradeSeparatorMeso6⟩)) _
              (L_mul s true _ _ ⟨0,0,1,1⟩ 1 gradeSeparatorMeso5
                (R_trans true _ _ _ (L_lit_hi s 4 2 rfl) (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,0,1,1⟩ rfl)))) (R_of_eq true _ _ (L_B s gradeSeparatorMeso5)))
              (@Nat.le_trans (2^(BoundCore.v s ⟨0,0,1,gradeSeparatorMeso6⟩)) (2^(BoundCore.v s ⟨0,0,1,gradeSeparatorMeso8⟩)) _
                (Nat.le_of_lt
                  (two_lt
                    (lt_of_dom s ⟨0,0,1,gradeSeparatorMeso6⟩ ⟨0,0,1,gradeSeparatorMeso8⟩ rfl)))
                (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,0,1,gradeSeparatorMeso8⟩ (L_lit_lo s 2 1 rfl)
                  (R_mul s false _ _ ⟨0,0,0,gradeSeparatorMeso8⟩ ⟨0,0,1,1⟩ (R_of_eq false _ _ (v_lit s gradeSeparatorMeso8)) (R_of_eq false _ _ (v_T s))))))
  have hK : 1025 ^ (4096 * depth s) * (Q s * 4 + 1) ≤ s.mesoSize := by exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,0,1,gradeSeparatorMeso12⟩)) _
              (L_mul s true _ _ ⟨0,0,1,gradeSeparatorMeso11⟩ gradeSeparatorMeso11 gradeSeparatorMeso7
                (L_pow s true _ _ ⟨0,0,0,11⟩ ⟨0,0,1,gradeSeparatorMeso9⟩ (L_lit_hi s 1025 11 rfl)
                  (R_mul s true _ _ ⟨0,0,0,4096⟩ ⟨0,0,1,gradeSeparatorMeso8⟩ (R_of_eq true _ _ (v_lit s 4096))
                    (R_mul s true _ _ ⟨0,0,0,gradeSeparatorMeso8⟩ ⟨0,0,1,1⟩ (R_of_eq true _ _ (v_lit s gradeSeparatorMeso8)) (R_of_eq true _ _ (v_T s)))))
                (R_trans true _ _ _
                  (L_add _ _ (BoundCore.v s ⟨0,0,1,gradeSeparatorMeso6⟩)
                    (L_mul s true _ _ ⟨0,0,1,gradeSeparatorMeso5⟩ gradeSeparatorMeso5 1 (R_of_eq true _ _ (L_B s gradeSeparatorMeso5))
                      (R_trans true _ _ _ (L_lit_hi s 4 2 rfl) (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,0,1,1⟩ rfl)))))
                    (R_trans true _ _ _ (L_lit_hi s 1 0 rfl)
                      (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,0,0,0⟩ ⟨0,0,1,gradeSeparatorMeso6⟩ rfl)))))
                  (R_two true ((BoundCore.v s ⟨0,0,1,gradeSeparatorMeso6⟩) + 1) (BoundCore.v s ⟨0,0,1,gradeSeparatorMeso7⟩)
                    (R_add s true (BoundCore.v s ⟨0,0,1,gradeSeparatorMeso6⟩) 1 ⟨0,0,1,gradeSeparatorMeso6⟩ gradeSeparatorMeso6 1 (@Nat.le_refl (BoundCore.v s ⟨0,0,1,gradeSeparatorMeso6⟩))
                      (R_trans true 1 _ _ (R_of_eq true 1 _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,0,1,1⟩ rfl)))))))
              (@Nat.le_trans (2^(BoundCore.v s ⟨0,0,1,gradeSeparatorMeso12⟩)) (2^(BoundCore.v s ⟨0,0,1,gradeSeparatorMeso13⟩)) _
                (Nat.le_of_lt
                  (two_lt
                    (lt_of_dom s ⟨0,0,1,gradeSeparatorMeso12⟩ ⟨0,0,1,gradeSeparatorMeso13⟩ rfl))) (R_of_eq false _ _ (L_B s gradeSeparatorMeso13))))
  have fuel : (budget s).fuel 34 ≤ s.mesoBudget := by
    change s.B (base * 32^34) ≤ _
    exact (@Nat.le_trans _ (BoundCore.v s ⟨0,gradeSeparatorMeso2,0,1⟩) _ (R_of_eq true _ _ (v_B s gradeSeparatorMeso2))
        (@Nat.le_trans (BoundCore.v s ⟨0,gradeSeparatorMeso2,0,1⟩) (BoundCore.v s ⟨0,gradeSeparatorMeso3,0,1⟩) _
          (Nat.le_of_lt
            (lt_of_dom s ⟨0,gradeSeparatorMeso2,0,1⟩ ⟨0,gradeSeparatorMeso3,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeSeparatorMeso3))))
  have room : 4*s.mesoNames+1 ≤ 2 ^ (budget s).fuel 0 := by rw [fuel_low]; exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,gradeSeparatorMeso0,0,3⟩)) _
              (R_trans true _ _ _
                (L_add _ _ (BoundCore.v s ⟨0,gradeSeparatorMeso0,0,2⟩)
                  (L_mul s true _ _ ⟨0,gradeSeparatorMeso0,0,1⟩ 1 1
                    (R_trans true _ _ _ (L_lit_hi s 4 2 rfl)
                      (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,0,0,2⟩ ⟨0,gradeSeparatorMeso0,0,1⟩ rfl))))
                    (L_pow s true _ _ ⟨0,0,0,1⟩ ⟨0,gradeSeparatorMeso0,0,1⟩ (L_lit_hi s 2 1 rfl) (R_of_eq true _ _ (v_B s gradeSeparatorMeso0))))
                  (R_trans true _ _ _ (L_lit_hi s 1 0 rfl)
                    (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,0,0,0⟩ ⟨0,gradeSeparatorMeso0,0,2⟩ rfl)))))
                (R_two true ((BoundCore.v s ⟨0,gradeSeparatorMeso0,0,2⟩) + 1) (BoundCore.v s ⟨0,gradeSeparatorMeso0,0,3⟩)
                  (R_add s true (BoundCore.v s ⟨0,gradeSeparatorMeso0,0,2⟩) 1 ⟨0,gradeSeparatorMeso0,0,2⟩ 2 1 (@Nat.le_refl (BoundCore.v s ⟨0,gradeSeparatorMeso0,0,2⟩))
                    (R_trans true 1 _ _ (R_of_eq true 1 _ (v_lit s 1))
                      (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,gradeSeparatorMeso0,0,1⟩ rfl))))))
              (@Nat.le_trans (2^(BoundCore.v s ⟨0,gradeSeparatorMeso0,0,3⟩)) (2^(BoundCore.v s ⟨0,gradeSeparatorMeso1,0,1⟩)) _
                (Nat.le_of_lt
                  (two_lt
                    (lt_of_dom s ⟨0,gradeSeparatorMeso0,0,3⟩ ⟨0,gradeSeparatorMeso1,0,1⟩ rfl)))
                (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,gradeSeparatorMeso1,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s gradeSeparatorMeso1)))))
  have room' : 1024 * Q s ≤ 2 ^ (budget s).fuel 0 := by rw [fuel_low]; exact (@Nat.le_trans _ (2^(BoundCore.v s ⟨0,0,1,gradeSeparatorMeso6⟩)) _
              (L_mul s true _ _ ⟨0,0,1,1⟩ 1 gradeSeparatorMeso5
                (R_trans true _ _ _ (L_lit_hi s 1024 10 rfl) (Nat.le_of_lt (two_lt (lt_of_dom s ⟨0,0,0,10⟩ ⟨0,0,1,1⟩ rfl)))) (R_of_eq true _ _ (L_B s gradeSeparatorMeso5)))
              (@Nat.le_trans (2^(BoundCore.v s ⟨0,0,1,gradeSeparatorMeso6⟩)) (2^(BoundCore.v s ⟨0,gradeSeparatorMeso1,0,1⟩)) _
                (Nat.le_of_lt
                  (two_lt
                    (lt_of_dom s ⟨0,0,1,gradeSeparatorMeso6⟩ ⟨0,gradeSeparatorMeso1,0,1⟩ rfl)))
                (L_pow s false _ _ ⟨0,0,0,1⟩ ⟨0,gradeSeparatorMeso1,0,1⟩ (L_lit_lo s 2 1 rfl) (R_of_eq false _ _ (v_B s gradeSeparatorMeso1)))))
  have time : 4096 * depth s + 1 ≤ (budget s).fuel 0 := by rw [fuel_low]; exact (@Nat.le_trans _ (BoundCore.v s ⟨0,0,1,gradeSeparatorMeso10⟩) _
              (R_add s true _ _ ⟨0,0,1,gradeSeparatorMeso9⟩ gradeSeparatorMeso9 1
                (R_mul s true _ _ ⟨0,0,0,4096⟩ ⟨0,0,1,gradeSeparatorMeso8⟩ (R_of_eq true _ _ (v_lit s 4096))
                  (R_mul s true _ _ ⟨0,0,0,gradeSeparatorMeso8⟩ ⟨0,0,1,1⟩ (R_of_eq true _ _ (v_lit s gradeSeparatorMeso8)) (R_of_eq true _ _ (v_T s))))
                (R_trans true _ _ _ (R_of_eq true _ _ (v_lit s 1)) (Nat.le_of_lt (lt_of_dom s ⟨0,0,0,1⟩ ⟨0,0,1,1⟩ rfl))))
              (@Nat.le_trans (BoundCore.v s ⟨0,0,1,gradeSeparatorMeso10⟩) (BoundCore.v s ⟨0,gradeSeparatorMeso1,0,1⟩) _
                (Nat.le_of_lt
                  (lt_of_dom s ⟨0,0,1,gradeSeparatorMeso10⟩ ⟨0,gradeSeparatorMeso1,0,1⟩ rfl)) (R_of_eq false _ _ (v_B s gradeSeparatorMeso1))))
  obtain ⟨fast, key, test⟩ := cheap _ room room' time _ fuel
  exact ⟨⟨scheme s.mesoNames _ _ ha hb hK, alphabet _ _, fast, key, test⟩⟩

end Separator.Fast

theorem HasMeso.assemblyStep [Numeric] : HasMeso := ⟨Separator.Fast.meso⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end TensorSourceDiagonalSeparatorMeso
