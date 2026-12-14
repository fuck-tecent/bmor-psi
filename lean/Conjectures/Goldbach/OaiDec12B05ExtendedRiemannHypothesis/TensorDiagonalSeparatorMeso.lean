import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorDiagonal8

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/Transcendence/Tensor/Diagonal/SeparatorMeso.lean -/
section

/- # Mesoscopic separator

Apply the local separator scheme at an intermediate scale, with a cheap
test. Combined with the bounded-scale scheme this supports two-stage
diagonalization. -/

noncomputable section
private abbrev gradeIndexSeparatorMeso0 : ℕ := 100000000000000000000
private abbrev gradeIndexSeparatorMeso1 : ℕ := 1000000000000000000000000
private abbrev gradeIndexSeparatorMeso2 : ℕ := 1496577676626844588240573268701473812127674924007424000000000000000000000000
private abbrev gradeIndexSeparatorMeso3 : ℕ :=
    10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexSeparatorMeso4 : ℕ :=
    2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexSeparatorMeso5 : ℕ :=
    100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexSeparatorMeso6 : ℕ :=
    100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
private abbrev gradeIndexSeparatorMeso7 : ℕ :=
    100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002
private abbrev gradeIndexSeparatorMeso8 : ℕ :=
    100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexSeparatorMeso9 : ℕ :=
    409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexSeparatorMeso10 : ℕ :=
    409600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001
private abbrev gradeIndexSeparatorMeso11 : ℕ :=
    4505600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexSeparatorMeso12 : ℕ :=
    4505600100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002
private abbrev gradeIndexSeparatorMeso13 : ℕ :=
    100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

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

set_option maxRecDepth 10000 in
def budget : Budget where
  w := s.mesoWidth
  fuel n := s.B (base * 32^n)
  big n := by
    have : base ≤ base * 32^n :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    exact (show 4096 ≤ s.B base by exact (@Nat.le_trans 4096 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 4096)) (s.B base)
        (@BoundCore.R_of_eq true 4096 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 4096)) (@BoundCore.v_lit s 4096)) (@Nat.le_trans
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 4096)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexSeparatorMeso1 0 1)) (s.B base)
        (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 4096)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexSeparatorMeso1 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 4096)
        (@BoundCore.G.mk 0 gradeIndexSeparatorMeso1 0 1) rfl)) (@BoundCore.R_of_eq false (s.B base) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexSeparatorMeso1 0 1)) (@BoundCore.v_B s gradeIndexSeparatorMeso1))))).trans (s.B_mono this)
  pow n := by rw [pow_succ (32:ℕ), ←s.B_mul, mul_assoc]

omit [Numeric] in
theorem fuel_low : (budget s).fuel 0 = s.B base := by
  change s.B (base * 32^0) = _
  rw [pow_zero, mul_one]

abbrev Q := s.B (10^902)
abbrev depth := (10^905) * s.T

set_option maxRecDepth 10000 in
theorem meso : Nonempty (MesoScheme s) := by
  have ha : 2*s.mesoShrink ≤ Q s := by exact (@Nat.le_trans (2 * s.mesoShrink) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso4 0 2)) (Q s) (@BoundCore.R_mul s true 2 s.mesoShrink (@BoundCore.G.mk 0 0 0 2)
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso4 0 1) (@BoundCore.R_of_eq true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2))
      (@BoundCore.v_lit s 2)) (@BoundCore.R_of_eq true (s.B (2 * gap)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso4 0 1)) (@BoundCore.v_B s gradeIndexSeparatorMeso4))) (@Nat.le_trans
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexSeparatorMeso4 0 2)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso5 0 1)) (Q s) (@Nat.le_of_lt (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso4 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexSeparatorMeso5 0 1))
      (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexSeparatorMeso4 0 2)
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso5 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 902)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso5 0 1)) (@BoundCore.v_B s gradeIndexSeparatorMeso5))))
  have hb : 4 * Q s ≤ 2 ^ depth s := by exact (@Nat.le_trans (4 * Q s) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso6))) (2 ^ depth s) (@BoundCore.L_mul s true 4 (Q s)
      (@BoundCore.G.mk 0 0 1 1) 1 gradeIndexSeparatorMeso5 (@BoundCore.R_trans true 4 (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 2))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1 1))) (@BoundCore.L_lit_hi s 4 2 rfl)
      (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2))) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 1))) (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 2) (@BoundCore.G.mk 0 0 1 1) rfl))))
      (@BoundCore.R_of_eq true (s.B (10 ^ 902)) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso5)))
      (@BoundCore.L_B s gradeIndexSeparatorMeso5))) (@Nat.le_trans (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso6))) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso8))) (2 ^ depth s) (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso6))) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso8))) (@BoundCore.two_lt (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso6)) (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso8))
      (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso6)
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso8) rfl))) (@BoundCore.L_pow s false 2 (depth s) (@BoundCore.G.mk 0 0 0 1)
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso8) (@BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_mul s false (10 ^ 905) s.T
      (@BoundCore.G.mk 0 0 0 gradeIndexSeparatorMeso8) (@BoundCore.G.mk 0 0 1 1) (@BoundCore.R_pow s false 10 905
      (@BoundCore.G.mk 0 0 0 10) (@BoundCore.R_of_eq false 10 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 10))
      (@BoundCore.v_lit s 10))) (@BoundCore.R_of_eq false s.T (@BoundCore.v s (@BoundCore.G.mk 0 0 1 1)) (@BoundCore.v_T s))))))
  have hK : 1025 ^ (4096 * depth s) * (Q s * 4 + 1) ≤ s.mesoSize := by exact
      (@Nat.le_trans (1025 ^ (4096 * depth s) * (Q s * 4 + 1)) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso12))) s.mesoSize (@BoundCore.L_mul s true (1025 ^ (4096 * depth s))
      (Q s * 4 + 1) (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso11) gradeIndexSeparatorMeso11 gradeIndexSeparatorMeso7
      (@BoundCore.L_pow s true 1025 (4096 * depth s) (@BoundCore.G.mk 0 0 0 11) (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso9)
      (@BoundCore.L_lit_hi s 1025 11 rfl) (@BoundCore.R_mul s true 4096 (depth s) (@BoundCore.G.mk 0 0 0 4096)
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso8) (@BoundCore.R_of_eq true 4096 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 4096)) (@BoundCore.v_lit s 4096)) (@BoundCore.R_mul s true (10 ^ 905) s.T
      (@BoundCore.G.mk 0 0 0 gradeIndexSeparatorMeso8) (@BoundCore.G.mk 0 0 1 1) (@BoundCore.R_pow s true 10 905
      (@BoundCore.G.mk 0 0 0 10) (@BoundCore.R_of_eq true 10 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 10))
      (@BoundCore.v_lit s 10))) (@BoundCore.R_of_eq true s.T (@BoundCore.v s (@BoundCore.G.mk 0 0 1 1)) (@BoundCore.v_T s)))))
      (@BoundCore.R_trans true (Q s * 4 + 1) (@Nat.pow 2 (@Nat.add (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso6)) 1)) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso7))) (@BoundCore.L_add (Q s * 4) 1 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso6)) (@BoundCore.L_mul s true (Q s) 4
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso5) gradeIndexSeparatorMeso5 1 (@BoundCore.R_of_eq true (s.B (10 ^ 902))
      (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso5))) (@BoundCore.L_B s gradeIndexSeparatorMeso5))
      (@BoundCore.R_trans true 4 (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2))) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 1))) (@BoundCore.L_lit_hi s 4 2 rfl) (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 2))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1 1))) (@BoundCore.two_lt (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 0 1 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 2)
      (@BoundCore.G.mk 0 0 1 1) rfl))))) (@BoundCore.R_trans true 1 (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)))
      (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso6))) (@BoundCore.L_lit_hi s 1 0 rfl)
      (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0))) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso6))) (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0))
      (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso6)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 0)
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso6) rfl))))) (@BoundCore.R_two true (@Nat.add (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso6)) 1) (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso7))
      (@BoundCore.R_add s true (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso6)) 1
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso6) gradeIndexSeparatorMeso6 1 (Nat.le_refl
      (BoundCore.v s { n := 0, b := 0, t := 1, c := gradeIndexSeparatorMeso6 })) (@BoundCore.R_trans true 1 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 0 1 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
      (@BoundCore.v s (@BoundCore.G.mk 0 0 1 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
      (@BoundCore.G.mk 0 0 1 1) rfl))))))) (@Nat.le_trans (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso12))) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso13))) s.mesoSize (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso12))) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso13))) (@BoundCore.two_lt (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso12)) (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso13))
      (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso12)
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso13) rfl))) (@BoundCore.R_of_eq false (s.B (10 ^ 950)) (@Nat.pow 2
      (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso13))) (@BoundCore.L_B s gradeIndexSeparatorMeso13))))
  have fuel : (budget s).fuel 34 ≤ s.mesoBudget := by
    change s.B (base * 32^34) ≤ _
    exact (@Nat.le_trans (s.B (base * 32 ^ 34)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexSeparatorMeso2 0 1)) s.mesoBudget
        (@BoundCore.R_of_eq true (s.B (base * 32 ^ 34)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexSeparatorMeso2 0 1))
        (@BoundCore.v_B s gradeIndexSeparatorMeso2)) (@Nat.le_trans (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexSeparatorMeso2 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexSeparatorMeso3 0 1))
        s.mesoBudget (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexSeparatorMeso2 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexSeparatorMeso3 0 1)) (@BoundCore.lt_of_dom s
        (@BoundCore.G.mk 0 gradeIndexSeparatorMeso2 0 1) (@BoundCore.G.mk 0 gradeIndexSeparatorMeso3 0 1) rfl))
        (@BoundCore.R_of_eq false (s.B (10 ^ 100)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexSeparatorMeso3 0 1))
        (@BoundCore.v_B s gradeIndexSeparatorMeso3))))
  have room : 4*s.mesoNames+1 ≤ 2 ^ (budget s).fuel 0 := by rw [fuel_low]; exact (@Nat.le_trans (4 * s.mesoNames + 1) (@Nat.pow 2
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexSeparatorMeso0 0 3))) (2 ^ s.B base)
      (@BoundCore.R_trans true (4 * s.mesoNames + 1) (@Nat.pow 2 (@Nat.add (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso0 0 2)) 1)) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso0 0 3))) (@BoundCore.L_add (4 * s.mesoNames) 1 (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso0 0 2)) (@BoundCore.L_mul s true 4 s.mesoNames
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso0 0 1) 1 1 (@BoundCore.R_trans true 4 (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 2))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexSeparatorMeso0 0 1)))
      (@BoundCore.L_lit_hi s 4 2 rfl) (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2))) (@Nat.pow 2
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexSeparatorMeso0 0 1))) (@BoundCore.two_lt (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexSeparatorMeso0 0 1)) (@BoundCore.lt_of_dom s
      (@BoundCore.G.mk 0 0 0 2) (@BoundCore.G.mk 0 gradeIndexSeparatorMeso0 0 1) rfl))))
      (@BoundCore.L_pow s true 2 (s.B (10 ^ 20)) (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexSeparatorMeso0 0 1)
      (@BoundCore.L_lit_hi s 2 1 rfl) (@BoundCore.R_of_eq true (s.B (10 ^ 20)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso0 0 1)) (@BoundCore.v_B s gradeIndexSeparatorMeso0)))) (@BoundCore.R_trans true 1
      (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0))) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso0 0 2))) (@BoundCore.L_lit_hi s 1 0 rfl) (@Nat.le_of_lt (@Nat.pow 2
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexSeparatorMeso0 0 2)))
      (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso0 0 2)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 0)
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso0 0 2) rfl))))) (@BoundCore.R_two true (@Nat.add (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso0 0 2)) 1) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexSeparatorMeso0 0 3))
      (@BoundCore.R_add s true (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexSeparatorMeso0 0 2)) 1
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso0 0 2) 2 1 (Nat.le_refl (BoundCore.v s
      { n := 0, b := gradeIndexSeparatorMeso0, t := 0, c := 2 })) (@BoundCore.R_trans true 1 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexSeparatorMeso0 0 1)) (@BoundCore.R_of_eq true 1
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexSeparatorMeso0 0 1)) (@BoundCore.lt_of_dom s
      (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexSeparatorMeso0 0 1) rfl)))))) (@Nat.le_trans (@Nat.pow 2
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexSeparatorMeso0 0 3))) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso1 0 1))) (2 ^ s.B base) (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso0 0 3))) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso1 0 1))) (@BoundCore.two_lt (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso0 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexSeparatorMeso1 0 1))
      (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexSeparatorMeso0 0 3)
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso1 0 1) rfl))) (@BoundCore.L_pow s false 2 (s.B base) (@BoundCore.G.mk 0 0 0 1)
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso1 0 1) (@BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_of_eq false (s.B base)
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexSeparatorMeso1 0 1)) (@BoundCore.v_B s gradeIndexSeparatorMeso1)))))
  have room' : 1024 * Q s ≤ 2 ^ (budget s).fuel 0 := by rw [fuel_low]; exact (@Nat.le_trans (1024 * Q s) (@Nat.pow 2
      (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso6))) (2 ^ s.B base) (@BoundCore.L_mul s true 1024 (Q s)
      (@BoundCore.G.mk 0 0 1 1) 1 gradeIndexSeparatorMeso5 (@BoundCore.R_trans true 1024 (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 10))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1 1))) (@BoundCore.L_lit_hi s 1024 10 rfl)
      (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 10))) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 1))) (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 10)) (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 10) (@BoundCore.G.mk 0 0 1 1) rfl))))
      (@BoundCore.R_of_eq true (s.B (10 ^ 902)) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso5)))
      (@BoundCore.L_B s gradeIndexSeparatorMeso5))) (@Nat.le_trans (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso6))) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso1 0 1))) (2 ^ s.B base) (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso6))) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso1 0 1))) (@BoundCore.two_lt (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso6)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexSeparatorMeso1 0 1))
      (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso6)
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso1 0 1) rfl))) (@BoundCore.L_pow s false 2 (s.B base) (@BoundCore.G.mk 0 0 0 1)
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso1 0 1) (@BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_of_eq false (s.B base)
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexSeparatorMeso1 0 1)) (@BoundCore.v_B s gradeIndexSeparatorMeso1)))))
  have time : 4096 * depth s + 1 ≤ (budget s).fuel 0 := by rw [fuel_low]; exact (@Nat.le_trans (4096 * depth s + 1)
      (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso10)) (s.B base) (@BoundCore.R_add s true (4096 * depth s) 1
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso9) gradeIndexSeparatorMeso9 1 (@BoundCore.R_mul s true 4096 (depth s)
      (@BoundCore.G.mk 0 0 0 4096) (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso8) (@BoundCore.R_of_eq true 4096 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 4096)) (@BoundCore.v_lit s 4096)) (@BoundCore.R_mul s true (10 ^ 905) s.T
      (@BoundCore.G.mk 0 0 0 gradeIndexSeparatorMeso8) (@BoundCore.G.mk 0 0 1 1) (@BoundCore.R_pow s true 10 905
      (@BoundCore.G.mk 0 0 0 10) (@BoundCore.R_of_eq true 10 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 10))
      (@BoundCore.v_lit s 10))) (@BoundCore.R_of_eq true s.T (@BoundCore.v s (@BoundCore.G.mk 0 0 1 1)) (@BoundCore.v_T s))))
      (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 0 1 1))
      (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 0 1 1)) (@BoundCore.lt_of_dom s
      (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 0 1 1) rfl)))) (@Nat.le_trans (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso10)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexSeparatorMeso1 0 1))
      (s.B base) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso10)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso1 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 1 gradeIndexSeparatorMeso10)
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso1 0 1) rfl)) (@BoundCore.R_of_eq false (s.B base) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexSeparatorMeso1 0 1)) (@BoundCore.v_B s gradeIndexSeparatorMeso1))))
  obtain ⟨fast, key, test⟩ := cheap _ room room' time _ fuel
  exact ⟨⟨scheme s.mesoNames _ _ ha hb hK, alphabet _ _, fast, key, test⟩⟩

end Separator.Fast

theorem HasMeso.assemblyStep [Numeric] : HasMeso := ⟨Separator.Fast.meso⟩
end OAI.NumberTheory.Transcendence.Tensor.Diagonal

end

end
