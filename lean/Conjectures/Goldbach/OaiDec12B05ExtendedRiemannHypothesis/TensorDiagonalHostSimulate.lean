import Mathlib.Tactic.NormNum
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorDiagonal7
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorDiagonalHostVerify

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostSimulate.lean -/
section

/- # Simulating a soup

It remains to show the score universal. Fix a small, simple soup to simulate.

* Define legal payloads, ordinary (blank or soup row) and exterior (according
  to the site header: identifier, input bit, pin). These have the charges
  of the corresponding soup contribution and also handle three special
  addresses: one checks the configuration size bound, two check that the
  exponent agrees with the pin.
* The local format of the soup lets us test payload legality. By pair lifting
  there is an input which will enforce legality via the packet permissions,
  including unique associated script. We take this input for our simulation.
* There is no circularity: legality is defined for **all** headers, including
  both values of the input bit. It will then work in particular at the bits
  of this very input.
* Thus the score on this input counts ordered arrays of legal ordinary packets,
  with exterior packets forced, subject to address thresholds. Check this
  counts exactly the multisets in the corresponding soup pin count on the
  same input. -/

section
noncomputable section
private abbrev gradeIndexHostSimulate0 : ℕ :=
    1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostSimulate1 : ℕ :=
    2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostSimulate2 : ℕ :=
    10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostSimulate3 : ℕ :=
    10000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostSimulate4 : ℕ :=
    100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostSimulate5 : ℕ :=
    200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostSimulate6 : ℕ :=
    1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostSimulate7 : ℕ :=
    1000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostSimulate8 : ℕ :=
    10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexHostSimulate9 : ℕ :=
    9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

open Codec

variable {s : Scale}

/- The soup satisfies the simulation budgets. -/
structure Sim (A : Soup s) where
  small : A.SmallB
  data : A.FastData (arityGate s) (arity s)

namespace Sim
variable {A : Soup s} (S : Sim A)

/- ## Soup charges in notes -/

set_option maxRecDepth 10000 in
def box (c : A.Coord) : Box s :=
  (A.threshold c,
   S.data.coord.patch (S.data.coord.intoFin
    (S.data.coord_fast.len_le.trans (by exact (@Nat.le_trans (arity s) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (span s) (@BoundCore.R_of_eq true (s.B (10 ^ 600)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate0)) (@Nat.le_trans
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (span s) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)
        (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 610)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate2))))))) c)

theorem box_injective : Function.Injective S.box :=
  fun _ _ h => patch_injective _ (congrArg Prod.snd h)

section

variable {σ : Type} {D : Signals σ} {q : σ → A.Coord → ℤ}
  (r : S.data.coord.Emissions (arityGate s) D (arity s) q (Fin (arity s)))

set_option maxRecDepth 10000 in
def notes (a : σ) : Notes s :=
  fun j => (S.box (r.dst j a), ⟨r.amount j a, (r.small j a).trans
    (Nat.pow_le_pow_right (by decide) (by exact (@Nat.le_trans (arity s) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (span s) (@BoundCore.R_of_eq true (s.B (10 ^ 600)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate0)) (@Nat.le_trans
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (span s) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)
        (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 610)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate2))))))⟩)

theorem notes_box (a : σ) (c : A.Coord) :
    notesAmt (S.notes r a) (S.box c) = q a c := by
  rw [r.apply]
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact @if_congr _ _ _ (Classical.propDecidable _) (Classical.propDecidable _) _ _ _ _
    S.box_injective.eq_iff rfl rfl

theorem notes_outside (a : σ) {b} (hb : b ∉ Set.range S.box) :
    notesAmt (S.notes r a) b = 0 :=
  Finset.sum_eq_zero fun _ _ => ite_eq_right (fun h => hb ⟨_, h.symm⟩)

set_option maxRecDepth 10000 in
theorem easy_notes :
    (notesCodec s).Easy (arityGate s) D (s.B (10^610)) (S.notes r) := by
  refine easy_pi_iff.mpr fun j => easy_prod_iff.mpr ⟨?_, easy_signed_iff.mpr ?_⟩
  · refine easy_prod_iff.mpr ⟨easy_bool_iff.mpr ?_, ?_⟩
    · exact (S.data.threshold_easy.comp (r.dst_easy j)).mono (by
        exact (@Nat.le_trans (S.data.coord.len * arity s + arity s) (@BoundCore.v s
            (@BoundCore.G.mk 0 gradeIndexHostSimulate1 0 2)) (s.B (10 ^ 610))
            (@BoundCore.R_add s true (S.data.coord.len * arity s) (arity s) (@BoundCore.G.mk 0 gradeIndexHostSimulate1 0 1) 1 1
            (@BoundCore.R_mul s true S.data.coord.len (arity s) (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)
            (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1) (@BoundCore.R_trans true S.data.coord.len (arity s) (@BoundCore.v s
            (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) S.data.coord_fast.len_le (@BoundCore.R_of_eq true (s.B (10 ^ 600))
            (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate0)))
            (@BoundCore.R_of_eq true (s.B (10 ^ 600)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1))
            (@BoundCore.v_B s gradeIndexHostSimulate0))) (@BoundCore.R_trans true (arity s) (@BoundCore.v s
            (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate1 0 1))
            (@BoundCore.R_of_eq true (s.B (10 ^ 600)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1))
            (@BoundCore.v_B s gradeIndexHostSimulate0)) (@Nat.le_of_lt (@BoundCore.v s
            (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate1 0 1))
            (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)
            (@BoundCore.G.mk 0 gradeIndexHostSimulate1 0 1) rfl)))) (@Nat.le_trans (@BoundCore.v s
            (@BoundCore.G.mk 0 gradeIndexHostSimulate1 0 2)) (@BoundCore.v s
            (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (s.B (10 ^ 610)) (@Nat.le_of_lt (@BoundCore.v s
            (@BoundCore.G.mk 0 gradeIndexHostSimulate1 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1))
            (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostSimulate1 0 2)
            (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 610)) (@BoundCore.v s
            (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate2)))))
    · exact ((r.dst_easy j).patch _).mono (by exact (@Nat.le_trans (arity s) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (s.B (10 ^ 610)) (@BoundCore.R_of_eq true (s.B (10 ^ 600))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate0))
        (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (s.B (10 ^ 610)) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)
        (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 610)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate2)))))
  · exact (r.amount_easy j).mono (by exact (@Nat.le_trans (arity s) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (s.B (10 ^ 610)) (@BoundCore.R_of_eq true (s.B (10 ^ 600)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate0)) (@Nat.le_trans (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (s.B
      (10 ^ 610)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)
      (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 610)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate2)))))

end

def rowEm := Classical.choice S.data.charge_emits.pad
def extEm := Classical.choice S.data.ext_emits.pad

/- ## Legal payloads -/

def unit : Weight := ⟨1, le_rfl⟩

def blank (s : Scale) : Payload s where
  label _ := false
  wt := unit
  special _ := zeroAmt
  notes _ := ((false, fun _ => false), zeroAmt)

theorem blank_notes (b : Box s) : notesAmt (blank s).notes b = 0 := by
  simp [notesAmt, blank, zeroAmt]

def opposite (u : Amt s) : Amt s :=
  ⟨-u.val, by rw [Int.natAbs_neg]; exact u.property⟩

def three (u v : Amt s) (j : Fin 3) : Amt s :=
  if j = 0 then u else if j = 1 then v else opposite v

set_option maxRecDepth 10000 in
def exponent (r : A.Row) : Amt s :=
  ⟨A.exp r, (S.data.exp_small r).trans (Nat.pow_le_pow_right (by decide) (by exact (@Nat.le_trans (arity s) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (span s) (@BoundCore.R_of_eq true (s.B (10 ^ 600)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate0)) (@Nat.le_trans (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (span s)
      (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)
      (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 610)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate2))))))⟩

set_option maxRecDepth 10000 in
def row (r : A.Row) : Payload s where
  label := S.data.row.patch (S.data.row.intoFin
    (S.data.row_fast.len_le.trans (by exact (@Nat.le_trans (arity s) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (span s) (@BoundCore.R_of_eq true (s.B (10 ^ 600)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate0)) (@Nat.le_trans
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (span s) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)
        (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 610)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate2))))))) r
  wt := ⟨A.weight r, by have := abs_le.mp (A.weight_bound r); omega⟩
  special := three oneAmt (S.exponent r)
  notes := S.notes S.rowEm r

def padded (a : Option A.Row) : Payload s :=
  a.elim (blank s) S.row

theorem row_ne (r) : S.row r ≠ blank s := by
  intro h
  have e : (1 : ℤ) = 0 := congrArg (fun a => (a.special 0).val) h
  exact one_ne_zero e

theorem padded_injective : Function.Injective S.padded := by
  rintro (_|r) (_|r') h
  · rfl
  · exact (S.row_ne _ h.symm).elim
  · exact (S.row_ne _ h).elim
  · have e : (S.row r).label = (S.row r').label := congrArg Payload.label h
    exact congrArg some (patch_injective _ e)

def base (s : Scale) : s.pid := fun _ => false

set_option maxRecDepth 10000 in
def cap : Amt s := ⟨-(A.cap : ℤ), by
  rw [Int.natAbs_neg, Int.natAbs_natCast]
  exact le_trans S.small (by exact (@Nat.le_trans (s.N * s.B (peak - gap / 10)) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000 0 2))) (2 ^ span s) (@BoundCore.L_mul s true s.N (s.B (peak - gap / 10))
      (@BoundCore.G.mk 0 1000000 0 1) 1 1 (@BoundCore.R_of_eq true s.N (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000 0 1))) (@BoundCore.L_N s)) (@BoundCore.R_trans true (s.B (peak - gap / 10)) (@Nat.pow 2
      (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexHostSimulate9))) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000 0 1))) (@BoundCore.R_of_eq true (s.B (peak - gap / 10)) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 1 gradeIndexHostSimulate9))) (@BoundCore.L_B s gradeIndexHostSimulate9)) (@Nat.le_of_lt (@Nat.pow 2
      (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexHostSimulate9))) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000 0 1))) (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 1 gradeIndexHostSimulate9))
      (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 1 gradeIndexHostSimulate9)
      (@BoundCore.G.mk 0 1000000 0 1) rfl))))) (@Nat.le_trans (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2)))
      (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1))) (2 ^ span s) (@Nat.le_of_lt (@Nat.pow 2
      (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2))) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1))) (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1000000 0 2)
      (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1) rfl))) (@BoundCore.L_pow s false 2 (span s) (@BoundCore.G.mk 0 0 0 1)
      (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1) (@BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_of_eq false (s.B (10 ^ 610))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate2))))))⟩

set_option maxRecDepth 10000 in
def pin (i : s.Pin) : Amt s := ⟨i.val, by
  rw [Int.natAbs_natCast]
  exact i.isLt.le.trans (by exact (@Nat.le_trans (s.D + 1) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000 0 3))) (2 ^ span s) (@BoundCore.R_trans true (s.D + 1) (@Nat.pow 2 (@Nat.add (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000 0 2)) 1)) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 3))) (@BoundCore.L_add s.D 1
      (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2)) (@BoundCore.L_pow s true s.N 2 (@BoundCore.G.mk 0 1000000 0 1)
      (@BoundCore.G.mk 0 0 0 2) (@BoundCore.R_of_eq true s.N (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)))
      (@BoundCore.L_N s)) (@BoundCore.R_of_eq true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)))
      (@BoundCore.R_trans true 1 (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0))) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000 0 2))) (@BoundCore.L_lit_hi s 1 0 rfl) (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 0))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2))) (@BoundCore.two_lt
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2)) (@BoundCore.lt_of_dom s
      (@BoundCore.G.mk 0 0 0 0) (@BoundCore.G.mk 0 1000000 0 2) rfl))))) (@BoundCore.R_two true (@Nat.add (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000 0 2)) 1) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 3)) (@BoundCore.R_add s true
      (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2)) 1 (@BoundCore.G.mk 0 1000000 0 2) 2 1 (Nat.le_refl
      (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 })) (@BoundCore.R_trans true 1 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
      (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
      (@BoundCore.G.mk 0 1000000 0 1) rfl)))))) (@Nat.le_trans (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 3)))
      (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1))) (2 ^ span s) (@Nat.le_of_lt (@Nat.pow 2
      (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 3))) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1))) (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 3))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1000000 0 3)
      (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1) rfl))) (@BoundCore.L_pow s false 2 (span s) (@BoundCore.G.mk 0 0 0 1)
      (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1) (@BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_of_eq false (s.B (10 ^ 610))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate2))))))⟩

def exterior (h : s.Header) : Payload s where
  label _ := false
  wt := unit
  special j := if h.1 = base s then three S.cap (pin h.2.2) j else zeroAmt
  notes := S.notes S.extEm (h.1, h.2.1)

def Legal : Data s → Prop
  | (none, b) => b ∈ Set.range S.padded
  | (some h, b) => S.exterior h = b

/- ## Complexity -/

set_option maxRecDepth 10000 in
private theorem easy_three {σ : Type} {D : Signals σ} (u : Amt s) {v : σ → Amt s}
    (hv : Digits (arityGate s) D (arity s) (fun a => (v a).val)) (j) :
    (amtCodec s).Easy (arityGate s) D (s.B (10^620)) (fun a => three u (v a) j) := by
  unfold three
  split
  · exact .const _
  split
  · exact easy_signed_iff.mpr (hv.mono (by exact (@Nat.le_trans (arity s) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (s.B (10 ^ 620)) (@BoundCore.R_of_eq true (s.B (10 ^ 600)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate0)) (@Nat.le_trans (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1)) (s.B
      (10 ^ 620)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)
      (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 620)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate4))))))
  · exact easy_signed_iff.mpr ((hv.neg (span s) (fun a => (v a).property)).mono (by exact
      (@Nat.le_trans ((span s + 2) * (arity s + 3)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate3 0 4)) (s.B
      (10 ^ 620)) (@BoundCore.R_mul s true (span s + 2) (arity s + 3) (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 2)
      (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 2) (@BoundCore.R_add s true (span s) 2
      (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1) 1 1 (@BoundCore.R_of_eq true (s.B (10 ^ 610)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate2)) (@BoundCore.R_trans true 2
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1))
      (@BoundCore.R_of_eq true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)) (@Nat.le_of_lt
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1))
      (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 2) (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1) rfl))))
      (@BoundCore.R_add s true (arity s) 3 (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1) 1 1
      (@BoundCore.R_of_eq true (s.B (10 ^ 600)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1))
      (@BoundCore.v_B s gradeIndexHostSimulate0)) (@BoundCore.R_trans true 3 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.R_of_eq true 3 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 3)) (@BoundCore.v_lit s 3)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 3)
      (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1) rfl))))) (@Nat.le_trans (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostSimulate3 0 4)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1)) (s.B
      (10 ^ 620)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate3 0 4)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostSimulate3 0 4)
      (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 620)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate4))))))

set_option maxRecDepth 10000 in
theorem easy_row : (payloadCodec s).Easy (arityGate s) S.data.row.src (s.B (10^620)) S.row :=
  easy_payload_iff.mpr ⟨(Easy.id S.data.row).patch _,
    easy_signed_iff.mpr (S.data.weight_easy.mono (by exact (@Nat.le_trans (arity s) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (s.B (10 ^ 620)) (@BoundCore.R_of_eq true (s.B (10 ^ 600))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate0))
        (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1)) (s.B (10 ^ 620)) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)
        (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 620)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate4)))))),
    easy_three oneAmt (v := S.exponent) S.data.exp_easy,
    (S.easy_notes S.rowEm).mono (by exact (@Nat.le_trans (s.B (10 ^ 610)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (s.B (10 ^ 620)) (@BoundCore.R_of_eq true (s.B (10 ^ 610))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate2))
        (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1)) (s.B (10 ^ 620)) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)
        (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 620)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate4)))))⟩

set_option maxRecDepth 10000 in
theorem easy_exterior :
    (payloadCodec s).Easy (arityGate s) s.headerCodec.src (s.B (10^630)) S.exterior := by
  have hh := Easy.id s.headerCodec (w := arityGate s) (k := 0)
  refine easy_payload_iff.mpr ⟨.const _, .const _, fun j => ?_, ?_⟩
  · have hv := easy_three S.cap (v := fun h : s.Header => pin h.2.2)
      (hh.snd.snd.fin_val.cast.mono (Nat.zero_le _)) j
    exact (Easy.ite (hh.fst.eq_const (base s)) hv (.const (k := 0) zeroAmt)).mono (by
      exact (@Nat.le_trans (s.pidCodec.len * (0 + 2) + s.B (10 ^ 620) + 0 + 1) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 3)) (s.B (10 ^ 630))
          (@BoundCore.R_add s true (s.pidCodec.len * (0 + 2) + s.B (10 ^ 620) + 0) 1
          (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 2) 2 1 (@BoundCore.R_add s true (s.pidCodec.len * (0 + 2) + s.B
          (10 ^ 620)) 0 (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 2) 2 0
          (@BoundCore.R_add s true (s.pidCodec.len * (0 + 2)) (s.B (10 ^ 620))
          (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1) 1 1 (@BoundCore.R_trans true (s.pidCodec.len * (0 + 2)) (@BoundCore.v s
          (@BoundCore.G.mk 0 1000000 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1))
          (@BoundCore.R_mul s true s.pidCodec.len (0 + 2) (@BoundCore.G.mk 0 1000000 0 1) (@BoundCore.G.mk 0 0 0 2)
          (@BoundCore.R_trans true s.pidCodec.len s.L (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (Eq.le (Scale.pid_len s))
          (@BoundCore.R_of_eq true (s.B 1000000) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.v_B s 1000000)))
          (@BoundCore.R_add s true 0 2 (@BoundCore.G.mk 0 0 0 0) 0 2 (@BoundCore.R_of_eq true 0 (@BoundCore.v s
          (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)) (@BoundCore.R_of_eq true 2 (@BoundCore.v s
          (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)))) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2))
          (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1)) (@BoundCore.lt_of_dom s
          (@BoundCore.G.mk 0 1000000 0 2) (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1) rfl)))
          (@BoundCore.R_of_eq true (s.B (10 ^ 620)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1))
          (@BoundCore.v_B s gradeIndexHostSimulate4))) (@BoundCore.R_trans true 0 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0))
          (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 0)) (@BoundCore.R_of_eq true 0 (@BoundCore.v s
          (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)) (@BoundCore.le_of_zeros s (@BoundCore.G.mk 0 0 0 0)
          (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 0)))) (@BoundCore.R_trans true 1 (@BoundCore.v s
          (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1)) (@BoundCore.R_of_eq true 1
          (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s
          (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1)) (@BoundCore.lt_of_dom s
          (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1) rfl)))) (@Nat.le_trans (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 3)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate6 0 1)) (s.B
          (10 ^ 630)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 3)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostSimulate6 0 1)) (@BoundCore.lt_of_dom s
          (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 3) (@BoundCore.G.mk 0 gradeIndexHostSimulate6 0 1) rfl))
          (@BoundCore.R_of_eq false (s.B (10 ^ 630)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate6 0 1))
          (@BoundCore.v_B s gradeIndexHostSimulate6)))))
  · exact ((S.easy_notes S.extEm).comp (c := Soup.inputCodec s)
      (hh.fst.prod hh.snd.fst)).mono (by rw [Nat.mul_zero]; exact (@Nat.le_trans (0 + s.B (10 ^ 610)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (s.B (10 ^ 630)) (@BoundCore.R_add s true 0 (s.B (10 ^ 610))
          (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 0) 0 1 (@BoundCore.R_trans true 0 (@BoundCore.v s
          (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 0)) (@BoundCore.R_of_eq true 0
          (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)) (@BoundCore.le_of_zeros s (@BoundCore.G.mk 0 0 0 0)
          (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 0))) (@BoundCore.R_of_eq true (s.B (10 ^ 610)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate2))) (@Nat.le_trans
          (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostSimulate6 0 1)) (s.B (10 ^ 630)) (@Nat.le_of_lt (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate6 0 1))
          (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostSimulate2 0 1)
          (@BoundCore.G.mk 0 gradeIndexHostSimulate6 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 630)) (@BoundCore.v s
          (@BoundCore.G.mk 0 gradeIndexHostSimulate6 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate6)))))

set_option maxRecDepth 10000 in
theorem test_legal : Test (arityGate s) (dataCodec s).src (testBudget s) S.Legal := by
  let f (r : A.Row) : Data s := (none, S.row r)
  let g (h : s.Header) : Data s := (some h, S.exterior h)
  have he (a : Data s) :
      (a = (none, blank s) ∨ a ∈ Set.range f ∨ a ∈ Set.range g) ↔ S.Legal a := by
    constructor
    · rintro (rfl|⟨r, rfl⟩|⟨h, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some r, rfl⟩
      · rfl
    · rcases a with ⟨_|h, b⟩
      · rintro ⟨_|r, rfl⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨r, rfl⟩)
      · intro e
        exact Or.inr (Or.inr ⟨h, Prod.ext rfl e⟩)
  have hb := (Easy.id (dataCodec s) (w := arityGate s) (k := 0)).eq_const (none, blank s)
  have hf : S.data.row.Easy (arityGate s) ((dataCodec s).ofFn f) 0 id :=
    Easy.of_patch (easy_payload_iff.mp (Easy.from_input (dataCodec s) f).snd).1
  have hg : s.headerCodec.Easy (arityGate s) ((dataCodec s).ofFn g) 0 id :=
    Easy.of_some (Easy.from_input (dataCodec s) g).fst
  have hu := S.data.row_fast.test_image (f := f) (d := dataCodec s)
    (easy_prod_iff.mpr ⟨.const _, S.easy_row⟩) hf
  have hv := s.fast_headerCodec.test_image (f := g) (d := dataCodec s)
    (easy_prod_iff.mpr ⟨(Easy.id _).some, S.easy_exterior⟩) hg
  exact ((hb.or (hu.or hv)).congr he).mono (by
    simp only [Nat.mul_zero]
    exact (@Nat.le_trans ((dataCodec s).len * (0 + 2) + (0 + (arity s + (dataCodec s).len * (s.B (10 ^ 620) + 2) + 2) + (0 + (s.B
        (10 ^ 9) + (dataCodec s).len * (s.B (10 ^ 630) + 2) + 2)) + 1) + 1) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 8)) (testBudget s) (@BoundCore.R_add s true ((dataCodec s).len * (0 + 2) +
        (0 + (arity s + (dataCodec s).len * (s.B (10 ^ 620) + 2) + 2) + (0 + (s.B (10 ^ 9) + (dataCodec s).len * (s.B
        (10 ^ 630) + 2) + 2)) + 1)) 1 (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 7) 7 1
        (@BoundCore.R_add s true ((dataCodec s).len * (0 + 2)) (0 + (arity s + (dataCodec s).len * (s.B (10 ^ 620) + 2) + 2) +
        (0 + (s.B (10 ^ 9) + (dataCodec s).len * (s.B (10 ^ 630) + 2) + 2)) + 1)
        (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 1) 1 6 (@BoundCore.R_trans true ((dataCodec s).len * (0 + 2))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 2)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 1)) (@BoundCore.R_mul s true ((dataCodec s).len) (0 + 2)
        (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1) (@BoundCore.G.mk 0 0 0 2)
        (@BoundCore.R_trans true ((dataCodec s).len) (s.B (10 ^ 620)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1)) ((fast_data s 0).len_le) (@BoundCore.R_of_eq true (s.B (10 ^ 620))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate4)))
        (@BoundCore.R_add s true 0 2 (@BoundCore.G.mk 0 0 0 0) 0 2 (@BoundCore.R_of_eq true 0 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)) (@BoundCore.R_of_eq true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2))
        (@BoundCore.v_lit s 2)))) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 2)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 2)
        (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 1) rfl))) (@BoundCore.R_add s true (0 + (arity s + (dataCodec s).len * (s.B
        (10 ^ 620) + 2) + 2) + (0 + (s.B (10 ^ 9) + (dataCodec s).len * (s.B (10 ^ 630) + 2) + 2))) 1
        (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 5) 5 1 (@BoundCore.R_add s true (0 + (arity s + (dataCodec s).len * (s.B
        (10 ^ 620) + 2) + 2)) (0 + (s.B (10 ^ 9) + (dataCodec s).len * (s.B (10 ^ 630) + 2) + 2))
        (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 1) 1 4 (@BoundCore.R_trans true (0 + (arity s + (dataCodec s).len * (s.B
        (10 ^ 620) + 2) + 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate5 0 4)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 1)) (@BoundCore.R_add s true 0 (arity s + (dataCodec s).len * (s.B
        (10 ^ 620) + 2) + 2) (@BoundCore.G.mk 0 gradeIndexHostSimulate5 0 0) 0 4 (@BoundCore.R_trans true 0 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate5 0 0)) (@BoundCore.R_of_eq true 0
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)) (@BoundCore.le_of_zeros s (@BoundCore.G.mk 0 0 0 0)
        (@BoundCore.G.mk 0 gradeIndexHostSimulate5 0 0))) (@BoundCore.R_add s true (arity s + (dataCodec s).len * (s.B
        (10 ^ 620) + 2)) 2 (@BoundCore.G.mk 0 gradeIndexHostSimulate5 0 3) 3 1
        (@BoundCore.R_add s true (arity s) ((dataCodec s).len * (s.B (10 ^ 620) + 2))
        (@BoundCore.G.mk 0 gradeIndexHostSimulate5 0 1) 1 2 (@BoundCore.R_trans true (arity s) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate5 0 1))
        (@BoundCore.R_of_eq true (s.B (10 ^ 600)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1))
        (@BoundCore.v_B s gradeIndexHostSimulate0)) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate5 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostSimulate0 0 1)
        (@BoundCore.G.mk 0 gradeIndexHostSimulate5 0 1) rfl))) (@BoundCore.R_mul s true ((dataCodec s).len) (s.B (10 ^ 620) + 2)
        (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1) (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 2)
        (@BoundCore.R_trans true ((dataCodec s).len) (s.B (10 ^ 620)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1)) ((fast_data s 0).len_le) (@BoundCore.R_of_eq true (s.B (10 ^ 620))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate4)))
        (@BoundCore.R_add s true (s.B (10 ^ 620)) 2 (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1) 1 1
        (@BoundCore.R_of_eq true (s.B (10 ^ 620)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1))
        (@BoundCore.v_B s gradeIndexHostSimulate4)) (@BoundCore.R_trans true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1)) (@BoundCore.R_of_eq true 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 2)
        (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1) rfl)))))) (@BoundCore.R_trans true 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate5 0 1)) (@BoundCore.R_of_eq true 2
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate5 0 1)) (@BoundCore.lt_of_dom s
        (@BoundCore.G.mk 0 0 0 2) (@BoundCore.G.mk 0 gradeIndexHostSimulate5 0 1) rfl))))) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate5 0 4)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostSimulate5 0 4)
        (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 1) rfl))) (@BoundCore.R_add s true 0 (s.B (10 ^ 9) + (dataCodec s).len * (s.B
        (10 ^ 630) + 2) + 2) (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 0) 0 4 (@BoundCore.R_trans true 0 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 0)) (@BoundCore.R_of_eq true 0
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v_lit s 0)) (@BoundCore.le_of_zeros s (@BoundCore.G.mk 0 0 0 0)
        (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 0))) (@BoundCore.R_add s true (s.B (10 ^ 9) + (dataCodec s).len * (s.B
        (10 ^ 630) + 2)) 2 (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 3) 3 1
        (@BoundCore.R_add s true (s.B (10 ^ 9)) ((dataCodec s).len * (s.B (10 ^ 630) + 2))
        (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 1) 1 2 (@BoundCore.R_trans true (s.B (10 ^ 9)) (@BoundCore.v s
        (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 1))
        (@BoundCore.R_of_eq true (s.B (10 ^ 9)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1))
        (@BoundCore.v_B s 1000000000)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 1000000000 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1000000000 0 1)
        (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 1) rfl))) (@BoundCore.R_mul s true ((dataCodec s).len) (s.B (10 ^ 630) + 2)
        (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1) (@BoundCore.G.mk 0 gradeIndexHostSimulate6 0 2)
        (@BoundCore.R_trans true ((dataCodec s).len) (s.B (10 ^ 620)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1)) ((fast_data s 0).len_le) (@BoundCore.R_of_eq true (s.B (10 ^ 620))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate4 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate4)))
        (@BoundCore.R_add s true (s.B (10 ^ 630)) 2 (@BoundCore.G.mk 0 gradeIndexHostSimulate6 0 1) 1 1
        (@BoundCore.R_of_eq true (s.B (10 ^ 630)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate6 0 1))
        (@BoundCore.v_B s gradeIndexHostSimulate6)) (@BoundCore.R_trans true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate6 0 1)) (@BoundCore.R_of_eq true 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2))
        (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate6 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 2)
        (@BoundCore.G.mk 0 gradeIndexHostSimulate6 0 1) rfl)))))) (@BoundCore.R_trans true 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 1)) (@BoundCore.R_of_eq true 2
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)) (@Nat.le_of_lt (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 1)) (@BoundCore.lt_of_dom s
        (@BoundCore.G.mk 0 0 0 2) (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 1) rfl)))))) (@BoundCore.R_trans true 1
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 1))
        (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
        (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 1))
        (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 1) rfl)))))
        (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 1)) (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1))
        (@BoundCore.v_lit s 1)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 1)
        (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 1) rfl)))) (@Nat.le_trans (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 8)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate8 0 1))
        (testBudget s) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 8)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate8 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexHostSimulate7 0 8)
        (@BoundCore.G.mk 0 gradeIndexHostSimulate8 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 700)) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexHostSimulate8 0 1)) (@BoundCore.v_B s gradeIndexHostSimulate8)))))

/- ## Input and packet correspondence -/

structure Session where
  input : s.Input
  scripts : Data s → Script s
  ok (t : Option s.Header) (u : Packet s) :
    Allowed input t u ↔ S.Legal (t, u.body) ∧ scripts (t, u.body) = u.script

set_option maxRecDepth 10000 in
theorem exists_session : Nonempty S.Session := by
  have h : 4 ≤ arityGate s := by exact (@Nat.le_trans 4 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 4)) (arityGate s)
      (@BoundCore.R_of_eq true 4 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 4)) (@BoundCore.v_lit s 4)) (@Nat.le_trans
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 4)) (@BoundCore.v s (@BoundCore.G.mk 0 30000 0 1)) (arityGate s) (@Nat.le_of_lt
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 4)) (@BoundCore.v s (@BoundCore.G.mk 0 30000 0 1)) (@BoundCore.lt_of_dom s
      (@BoundCore.G.mk 0 0 0 4) (@BoundCore.G.mk 0 30000 0 1) rfl)) (@BoundCore.R_of_eq false (s.B 30000) (@BoundCore.v s
      (@BoundCore.G.mk 0 30000 0 1)) (@BoundCore.v_B s 30000))))
  obtain ⟨x, y, hy⟩ := JointPairs.realize (width_le s) (max_le h le_rfl)
    (s.B_pos _) S.test_legal
  exact ⟨⟨x, y, fun t u => hy (t, u.body) u.script⟩⟩

namespace Session

variable {S} (J : S.Session)

def ord (a : Option A.Row) : Packet s :=
  ⟨S.padded a, J.scripts (none, S.padded a)⟩

def ext (h : s.Header) : Packet s :=
  ⟨S.exterior h, J.scripts (some h, S.exterior h)⟩

theorem allowed_none (u) :
    Allowed J.input none u ↔ ∃ a, J.ord a = u := by
  rw [J.ok]
  constructor
  · rcases u with ⟨b, y⟩
    dsimp only
    rintro ⟨⟨a, e⟩, rfl⟩
    change S.padded a = b at e
    subst b
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a, rfl⟩, rfl⟩

theorem allowed_some (h u) :
    Allowed J.input (some h) u ↔ J.ext h = u := by
  rw [J.ok]
  constructor
  · rcases u with ⟨b, y⟩
    dsimp only [Legal]
    rintro ⟨rfl, rfl⟩
    rfl
  · rintro rfl; exact ⟨rfl, rfl⟩

theorem ord_injective : Function.Injective J.ord :=
  fun _ _ e => S.padded_injective (congrArg Packet.body e)

abbrev Tape (A : Soup s) := Block (s.L + qh s) (Option A.Row)

def plans (i : s.Pin) (a : Tape A) : Plans s :=
  fun p => fun
    | none => J.ext (header J.input i p)
    | some j => J.ord (a (slot s _ (p, j)))

variable (i : s.Pin)

theorem permitted_plans (a) : Permitted J.input i (J.plans i a) := by
  rintro p (_|j)
  · exact (J.allowed_some ..).mpr rfl
  · exact (J.allowed_none ..).mpr ⟨_, rfl⟩

theorem plans_surj {v} (h : Permitted J.input i v) :
    ∃ a, J.plans i a = v := by
  choose u hu using fun p j => (J.allowed_none ..).mp (h p (some j))
  refine ⟨flatten s _ u, funext fun p => funext ?_⟩
  rintro (_|j)
  · exact (J.allowed_some ..).mp (h p none)
  · rw [plans, flatten_slot]
    exact hu p j

open Recut

theorem queue_plans (a) : queue (J.plans i a) = J.ord ∘ a := by
  funext k
  obtain ⟨⟨p, j⟩, rfl⟩ := (slot s _).surjective k
  rw [queue, flatten_slot]
  rfl

theorem plans_injective : Function.Injective (J.plans i) := by
  intro a b e
  have he := congrArg queue e
  rw [queue_plans, queue_plans] at he
  exact funext fun k => J.ord_injective (congrFun he k)

/- ## Checking the count -/

variable (a : Tape A)

theorem prod_plans {M : Type} [CommMonoid M] (f : Payload s → M) (h : f (blank s) = 1) :
    (∏ p, ∏ k, f (J.plans i a p k).body) =
      ((contents a).map (f ∘ S.row)).prod *
        ∏ p, f (S.exterior (header J.input i p)) := by
  simp only [Fintype.prod_option, Finset.prod_mul_distrib]
  rw [mul_comm, prod_contents, ← (slot s (qh s)).prod_comp (fun k => Option.elim (a k) 1 (f ∘ S.row)),
    Fintype.prod_prod_type]
  refine congrArg₂ _ ?_ rfl
  refine Finset.prod_congr rfl fun p _ => Finset.prod_congr rfl fun j _ => ?_
  change f (S.padded (a (slot s _ (p, j)))) = _
  cases a _
  · exact h
  · rfl

set_option maxRecDepth 10000 in
theorem sum_plans (f : Payload s → ℤ) (h : f (blank s) = 0) :
    (∑ p, ∑ k, f (J.plans i a p k).body) =
      ((contents a).map (f ∘ S.row)).sum +
        ∑ p, f (S.exterior (header J.input i p)) :=
  J.prod_plans (M := Multiplicative ℤ) i a f h

theorem weights_plans :
    weights (J.plans i a) = A.weights (contents a) := by
  have he := J.prod_plans i a (fun y => y.wt.val) rfl
  change weights _ = A.weights _ * ∏ _ : s.pid, (1 : ℤ) at he
  rwa [Finset.prod_const_one, mul_one] at he

set_option maxRecDepth 10000 in
theorem box_plans (c : A.Coord) :
    (∑ p, ∑ k, notesAmt (J.plans i a p k).body.notes (S.box c)) =
      A.charges (contents a) c + ∑ p, A.extCharge p (J.input p) c := by
  refine (J.sum_plans i a (fun y => notesAmt y.notes (S.box c)) (blank_notes _)).trans ?_
  congr 1
  · rw [Soup.charges]
    generalize contents a = m
    induction m using Multiset.induction_on with
    | empty => simp
    | cons r m ih =>
      rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
        ih, Pi.add_apply]
      exact congrArg (· + _) (S.notes_box S.rowEm r c)
  · exact Finset.sum_congr rfl fun p _ => S.notes_box S.extEm _ c

theorem box_outside {b} (hb : b ∉ Set.range S.box) :
    (∑ p, ∑ k, notesAmt (J.plans i a p k).body.notes b) = 0 := by
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun k _ => ?_
  cases k with
  | none => exact S.notes_outside S.extEm _ hb
  | some j =>
    change notesAmt (S.padded (a (slot s _ (p, j)))).notes b = 0
    cases a _
    · exact blank_notes b
    · exact S.notes_outside S.rowEm _ hb

def tally (j : Fin 3) : ℤ := ∑ p, ∑ k, ((J.plans i a p k).body.special j).val

theorem tally_eq (j : Fin 3) :
    J.tally i a j =
      ((contents a).map (fun r => (three oneAmt (S.exponent r) j).val)).sum +
        (three S.cap (pin i) j).val := by
  refine (J.sum_plans i a (fun y => (y.special j).val) rfl).trans (congrArg₂ (· + ·) rfl ?_)
  rw [Finset.sum_eq_single_of_mem (base s) (Finset.mem_univ _)]
  · simp [exterior, header]
  · intro p _ h
    simp [exterior, header, h, zeroAmt]

theorem tally_spec :
    (∀ j, J.tally i a j ≤ 0) ↔
      (contents a).card ≤ A.cap ∧ A.exponent (contents a) = -(i.val : ℤ) := by
  have h0 : J.tally i a 0 = (contents a).card + -(A.cap : ℤ) := by
    rw [tally_eq]
    change ((contents a).map (fun _ => (1 : ℤ))).sum + -(A.cap : ℤ) = _
    rw [Multiset.map_const', Multiset.sum_replicate, nsmul_one]
  have h1 : J.tally i a 1 = A.exponent (contents a) + i.val := J.tally_eq i a 1
  have h2 : J.tally i a 2 = -A.exponent (contents a) + -(i.val : ℤ) :=
    (J.tally_eq i a 2).trans (congrArg₂ (· + ·) (Multiset.sum_map_neg (f := A.exp)) rfl)
  constructor
  · intro h
    have := h 0
    have := h 1
    have := h 2
    omega
  · intro h j
    rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl|rfl|rfl <;> omega

def Pinned (m : Multiset A.Row) : Prop :=
  A.Valid J.input m ∧ A.exponent m = -(i.val : ℤ)

theorem admissible_plans :
    Admissible J.input i (J.plans i a) ↔
      Monotone (J.ord ∘ a) ∧ J.Pinned i (contents a) := by
  rw [← J.queue_plans i]
  constructor
  · intro h
    obtain ⟨hc, he⟩ := (J.tally_spec i a).mp h.special
    refine ⟨h.sorted, ⟨hc, by omega, by omega, fun c => ?_⟩, he⟩
    rw [← J.box_plans i]
    exact h.box _
  · rintro ⟨hs, h, he⟩
    refine ⟨J.permitted_plans i a, hs, fun b => ?_, (J.tally_spec i a).mpr ⟨h.size, he⟩⟩
    by_cases hb : b ∈ Set.range S.box
    · obtain ⟨c, rfl⟩ := hb
      rw [box_plans]
      exact h.charges _
    · rw [box_outside _ _ _ hb]
      exact Int.natCast_nonneg _

/- ## Matching counts -/

abbrev Good := {a : Tape A // Monotone (J.ord ∘ a) ∧ J.Pinned i (contents a)}

theorem score_eq :
    score J.input i = ∑ᶠ a : J.Good i, A.weights (contents a.val) := by
  unfold score
  refine transport (fun a => ⟨J.plans i a.val, (J.admissible_plans ..).mpr a.property⟩)
    (fun _ _ e => Subtype.ext (J.plans_injective i (congrArg Subtype.val e)))
    (fun a => J.weights_plans i a.val) ?_
  rintro ⟨v, hv⟩ -
  obtain ⟨a, rfl⟩ := J.plans_surj i hv.permitted
  exact ⟨⟨a, (J.admissible_plans ..).mp hv⟩, rfl⟩

set_option maxRecDepth 10000 in
theorem score_pinCounts : score J.input i = A.pinCounts J.input i.val := by
  let : LinearOrder (Option A.Row) := LinearOrder.lift' J.ord J.ord_injective
  rw [score_eq, Soup.pinCounts]
  symm
  refine transport (fun a => ⟨contents a.val, a.property.2.1⟩) ?_ ?_ ?_
  · intro a b e
    apply Subtype.ext
    exact contents_inj (v := a.val) (w := b.val) a.property.1 b.property.1
      (congrArg Subtype.val e)
  · intro a
    exact ite_eq_left a.property.2.2
  · rintro ⟨m, hm⟩ hn
    have he : A.exponent m = -(i.val : ℤ) := of_not_not (fun h => hn (ite_eq_right h))
    have h : m.card ≤ Fintype.card (Pos (s.L + qh s)) := by
      rw [Fintype.card_fin, pow_add, pow_qh]
      exact hm.size.trans S.small
    obtain ⟨a, ha, rfl⟩ := exists_contents_eq m h
    exact ⟨⟨a, ha, hm, he⟩, rfl⟩

theorem diagonal :
    (verifier s).val J.input = 1 + A.val J.input := by
  apply val_eq_one_add
  intro j
  rw [verifier_count, J.score_pinCounts]

end Session
end Sim

theorem assemblyStep : HostDiagonal := by
  intro s
  refine ⟨verifier s, verifier_fast s, ?_⟩
  rintro A h ⟨d⟩
  obtain ⟨J⟩ := Sim.exists_session (A := A) ⟨h, d⟩
  exact ⟨J.input, J.diagonal⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

end
end

end

/- OAI/NumberTheory/Transcendence/Tensor/Diagonal/PhaseA.lean -/
section

/- # First compression on the host

Combine the constructions of this folder to compress the local host
tensors, wire the kits at the specified inputs/cables/pins, and produce
a soup with mesoscopic grouping sparsity. -/

noncomputable section

private abbrev gradeIndexPhaseA0 : ℕ :=
    10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseA1 : ℕ :=
    10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000
private abbrev gradeIndexPhaseA2 : ℕ :=
    10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000
private abbrev gradeIndexPhaseA3 : ℕ :=
    10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000
private abbrev gradeIndexPhaseA4 : ℕ :=
    10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000001
private abbrev gradeIndexPhaseA5 : ℕ :=
    10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000
private abbrev gradeIndexPhaseA6 : ℕ :=
    1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseA7 : ℕ :=
    4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
private abbrev gradeIndexPhaseA8 : ℕ :=
    10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace PhaseA

open Classical

variable {s : Scale}

abbrev p := (10:ℕ)^1300
abbrev z := peak + 10^10

theorem arity_pos (s : Scale) : 0 < s.arity :=
  (Nat.mul_pos s.L_pos s.n_pos).trans_le (Nat.le_add_left ..)

set_option maxRecDepth 10000 in
theorem arity_bound (s : Scale) : s.arity ≤ s.B z := by
  exact (@Nat.le_trans s.arity (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseA1 0 2)) (s.B z)
      (@BoundCore.R_add s true s.headerLen (s.L * s.n) (@BoundCore.G.mk 0 gradeIndexPhaseA1 0 1) 1 1
      (@BoundCore.R_trans true s.headerLen (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 4)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseA1 0 1)) (@BoundCore.R_trans true s.headerCodec.len (3 * s.L + 2) (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000 0 4)) (Scale.header_len s) (@BoundCore.R_add s true (3 * s.L) 2
      (@BoundCore.G.mk 0 1000000 0 3) 3 1 (@BoundCore.R_mul s true 3 s.L (@BoundCore.G.mk 0 0 0 3)
      (@BoundCore.G.mk 0 1000000 0 1) (@BoundCore.R_of_eq true 3 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 3))
      (@BoundCore.v_lit s 3)) (@BoundCore.R_of_eq true (s.B 1000000) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1))
      (@BoundCore.v_B s 1000000))) (@BoundCore.R_trans true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.R_of_eq true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2))
      (@BoundCore.v_lit s 2)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 2) (@BoundCore.G.mk 0 1000000 0 1) rfl)))))
      (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 4)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseA1 0 1))
      (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1000000 0 4) (@BoundCore.G.mk 0 gradeIndexPhaseA1 0 1) rfl)))
      (@BoundCore.R_mul s true s.L s.n (@BoundCore.G.mk 0 1000000 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseA0 0 1)
      (@BoundCore.R_of_eq true (s.B 1000000) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.v_B s 1000000))
      (@BoundCore.R_of_eq true (s.B peak) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseA0 0 1))
      (@BoundCore.v_B s gradeIndexPhaseA0)))) (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseA1 0 2))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseA3 0 1)) (s.B z) (@Nat.le_of_lt (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseA1 0 2)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseA3 0 1))
      (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexPhaseA1 0 2) (@BoundCore.G.mk 0 gradeIndexPhaseA3 0 1) rfl))
      (@BoundCore.R_of_eq false (s.B z) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseA3 0 1))
      (@BoundCore.v_B s gradeIndexPhaseA3))))

theorem total (s : Scale) : ∑ _ : s.pid, s.arity ≤ s.N * s.B z := by
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
    show Fintype.card s.pid = s.N by simp [Scale.pid, Scale.N]]
  exact Nat.mul_le_mul_left _ (arity_bound s)

set_option maxRecDepth 10000 in
theorem calls (s : Scale) : Fintype.card s.Call ≤ 2^(s.N * s.B z) := by
  have h : Fintype.card s.Wiring ≤ Fintype.card (s.pid → s.Cables) :=
    Fintype.card_le_of_injective _ Subtype.val_injective
  simp only [Scale.pid, Scale.Cables, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
  rw [Fintype.card_prod, Fintype.card_fin]
  refine (Nat.mul_le_mul_left _ h).trans ?_
  change (s.D+1)*(((2^s.n)^s.L)^s.N) ≤ _
  exact (@Nat.le_trans ((s.D + 1) * ((2 ^ s.n) ^ s.L) ^ s.N) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 1 gradeIndexPhaseA1 0 2))) (2 ^ (s.N * s.B z)) (@BoundCore.L_mul s true (s.D + 1) (((2 ^ s.n) ^ s.L) ^ s.N)
      (@BoundCore.G.mk 1 gradeIndexPhaseA1 0 1) 1 1 (@BoundCore.R_trans true (s.D + 1) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000 0 3))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 1 gradeIndexPhaseA1 0 1)))
      (@BoundCore.R_trans true (s.D + 1) (@Nat.pow 2 (@Nat.add (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2)) 1)) (@Nat.pow 2
      (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 3))) (@BoundCore.L_add s.D 1 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2))
      (@BoundCore.L_pow s true s.N 2 (@BoundCore.G.mk 0 1000000 0 1) (@BoundCore.G.mk 0 0 0 2) (@BoundCore.R_of_eq true s.N
      (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1))) (@BoundCore.L_N s)) (@BoundCore.R_of_eq true 2
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2))) (@BoundCore.R_trans true 1 (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 0))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2))) (@BoundCore.L_lit_hi s 1 0 rfl)
      (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0))) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000 0 2))) (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 0)) (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000 0 2)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 0) (@BoundCore.G.mk 0 1000000 0 2) rfl)))))
      (@BoundCore.R_two true (@Nat.add (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2)) 1) (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000 0 3)) (@BoundCore.R_add s true (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 2)) 1
      (@BoundCore.G.mk 0 1000000 0 2) 2 1 (Nat.le_refl (BoundCore.v s { n := 0, b := 1000000, t := 0, c := 2 }))
      (@BoundCore.R_trans true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1))
      (@BoundCore.R_of_eq true 1 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v_lit s 1)) (@Nat.le_of_lt
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.lt_of_dom s
      (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 1000000 0 1) rfl)))))) (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000 0 3))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 1 gradeIndexPhaseA1 0 1)))
      (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 0 1000000 0 3)) (@BoundCore.v s
      (@BoundCore.G.mk 1 gradeIndexPhaseA1 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 1000000 0 3)
      (@BoundCore.G.mk 1 gradeIndexPhaseA1 0 1) rfl)))) (@BoundCore.L_pow s true ((2 ^ s.n) ^ s.L) s.N
      (@BoundCore.G.mk 0 gradeIndexPhaseA1 0 1) (@BoundCore.G.mk 1 0 0 1) (@BoundCore.L_pow s true (2 ^ s.n) s.L
      (@BoundCore.G.mk 0 gradeIndexPhaseA0 0 1) (@BoundCore.G.mk 0 1000000 0 1) (@BoundCore.L_pow s true 2 s.n
      (@BoundCore.G.mk 0 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseA0 0 1) (@BoundCore.L_lit_hi s 2 1 rfl)
      (@BoundCore.R_of_eq true (s.B peak) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseA0 0 1))
      (@BoundCore.v_B s gradeIndexPhaseA0))) (@BoundCore.R_of_eq true (s.B 1000000) (@BoundCore.v s
      (@BoundCore.G.mk 0 1000000 0 1)) (@BoundCore.v_B s 1000000))) (@BoundCore.R_of_eq true s.N (@BoundCore.v s
      (@BoundCore.G.mk 1 0 0 1)) (@BoundCore.v_N s)))) (@Nat.le_trans (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 1 gradeIndexPhaseA1 0 2))) (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 1 gradeIndexPhaseA3 0 1))) (2 ^ (s.N * s.B z)) (@Nat.le_of_lt (@Nat.pow 2 (@BoundCore.v s
      (@BoundCore.G.mk 1 gradeIndexPhaseA1 0 2))) (@Nat.pow 2 (@BoundCore.v s (@BoundCore.G.mk 1 gradeIndexPhaseA3 0 1)))
      (@BoundCore.two_lt (@BoundCore.v s (@BoundCore.G.mk 1 gradeIndexPhaseA1 0 2)) (@BoundCore.v s
      (@BoundCore.G.mk 1 gradeIndexPhaseA3 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 1 gradeIndexPhaseA1 0 2)
      (@BoundCore.G.mk 1 gradeIndexPhaseA3 0 1) rfl))) (@BoundCore.L_pow s false 2 (s.N * s.B z) (@BoundCore.G.mk 0 0 0 1)
      (@BoundCore.G.mk 1 gradeIndexPhaseA3 0 1) (@BoundCore.L_lit_lo s 2 1 rfl) (@BoundCore.R_mul s false s.N (s.B z)
      (@BoundCore.G.mk 1 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseA3 0 1) (@BoundCore.R_of_eq false s.N (@BoundCore.v s
      (@BoundCore.G.mk 1 0 0 1)) (@BoundCore.v_N s)) (@BoundCore.R_of_eq false (s.B z) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseA3 0 1)) (@BoundCore.v_B s gradeIndexPhaseA3))))))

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

set_option maxRecDepth 10000 in
theorem bounded : (bus c).Bounded := by
  intro x t ht
  obtain ⟨size,lo,hi⟩ :=
    c.bounds _ (total s) _ _ (s.shift_nonpos t.1.1) t.2 ht
  exact ⟨size.trans (by exact (@Nat.le_trans (s.N * s.B z * s.B 1) (@BoundCore.v s
      (@BoundCore.G.mk 1 gradeIndexPhaseA4 0 1)) s.loomCap (@BoundCore.R_mul s true (s.N * s.B z) (s.B 1)
      (@BoundCore.G.mk 1 gradeIndexPhaseA3 0 1) (@BoundCore.G.mk 0 1 0 1) (@BoundCore.R_mul s true s.N (s.B z)
      (@BoundCore.G.mk 1 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseA3 0 1) (@BoundCore.R_of_eq true s.N (@BoundCore.v s
      (@BoundCore.G.mk 1 0 0 1)) (@BoundCore.v_N s)) (@BoundCore.R_of_eq true (s.B z) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseA3 0 1)) (@BoundCore.v_B s gradeIndexPhaseA3))) (@BoundCore.R_of_eq true (s.B 1)
      (@BoundCore.v s (@BoundCore.G.mk 0 1 0 1)) (@BoundCore.v_B s 1))) (@Nat.le_trans (@BoundCore.v s
      (@BoundCore.G.mk 1 gradeIndexPhaseA4 0 1)) (@BoundCore.v s (@BoundCore.G.mk 1 gradeIndexPhaseA5 0 1)) s.loomCap
      (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 1 gradeIndexPhaseA4 0 1)) (@BoundCore.v s
      (@BoundCore.G.mk 1 gradeIndexPhaseA5 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 1 gradeIndexPhaseA4 0 1)
      (@BoundCore.G.mk 1 gradeIndexPhaseA5 0 1) rfl)) (@BoundCore.R_mul s false s.N (s.B (peak + 10 ^ 20))
      (@BoundCore.G.mk 1 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseA5 0 1) (@BoundCore.R_of_eq false s.N (@BoundCore.v s
      (@BoundCore.G.mk 1 0 0 1)) (@BoundCore.v_N s)) (@BoundCore.R_of_eq false (s.B (peak + 10 ^ 20)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseA5 0 1)) (@BoundCore.v_B s gradeIndexPhaseA5)))))), lo, hi⟩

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

set_option maxRecDepth 10000 in
theorem near [SparseGenus] {F : Host s} (h : Works slab F) (x : s.Input) :
    Near (1/4) (F.val x) ((bus c).loom.val x) := by
  rw [sum_host h x, (bus c).loom_val (bounded c) (bus c).correct,
    show (1/4 : ℝ) = err 2 by norm_num [err]]
  exact Near.sum_budget
    (fun a _ => c.near _ (total s) (s.query x a) _ (s.shift_nonpos a.1))
    (by rw [Finset.card_univ]; exact calls s)
    (by exact (@Nat.le_trans (s.N * s.B z + 2) (@BoundCore.v s (@BoundCore.G.mk 1 gradeIndexPhaseA3 0 2)) (s.N * s.B z * s.B 1)
        (@BoundCore.R_add s true (s.N * s.B z) 2 (@BoundCore.G.mk 1 gradeIndexPhaseA3 0 1) 1 1
        (@BoundCore.R_mul s true s.N (s.B z) (@BoundCore.G.mk 1 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseA3 0 1)
        (@BoundCore.R_of_eq true s.N (@BoundCore.v s (@BoundCore.G.mk 1 0 0 1)) (@BoundCore.v_N s))
        (@BoundCore.R_of_eq true (s.B z) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseA3 0 1))
        (@BoundCore.v_B s gradeIndexPhaseA3))) (@BoundCore.R_trans true 2 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2))
        (@BoundCore.v s (@BoundCore.G.mk 1 gradeIndexPhaseA3 0 1)) (@BoundCore.R_of_eq true 2 (@BoundCore.v s
        (@BoundCore.G.mk 0 0 0 2)) (@BoundCore.v_lit s 2)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 2))
        (@BoundCore.v s (@BoundCore.G.mk 1 gradeIndexPhaseA3 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 2)
        (@BoundCore.G.mk 1 gradeIndexPhaseA3 0 1) rfl)))) (@Nat.le_trans (@BoundCore.v s
        (@BoundCore.G.mk 1 gradeIndexPhaseA3 0 2)) (@BoundCore.v s (@BoundCore.G.mk 1 gradeIndexPhaseA4 0 1))
        (s.N * s.B z * s.B 1) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 1 gradeIndexPhaseA3 0 2)) (@BoundCore.v s
        (@BoundCore.G.mk 1 gradeIndexPhaseA4 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 1 gradeIndexPhaseA3 0 2)
        (@BoundCore.G.mk 1 gradeIndexPhaseA4 0 1) rfl)) (@BoundCore.R_mul s false (s.N * s.B z) (s.B 1)
        (@BoundCore.G.mk 1 gradeIndexPhaseA3 0 1) (@BoundCore.G.mk 0 1 0 1) (@BoundCore.R_mul s false s.N (s.B z)
        (@BoundCore.G.mk 1 0 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseA3 0 1) (@BoundCore.R_of_eq false s.N (@BoundCore.v s
        (@BoundCore.G.mk 1 0 0 1)) (@BoundCore.v_N s)) (@BoundCore.R_of_eq false (s.B z) (@BoundCore.v s
        (@BoundCore.G.mk 0 gradeIndexPhaseA3 0 1)) (@BoundCore.v_B s gradeIndexPhaseA3))) (@BoundCore.R_of_eq false (s.B 1)
        (@BoundCore.v s (@BoundCore.G.mk 0 1 0 1)) (@BoundCore.v_B s 1))))))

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

set_option maxRecDepth 10000 in
theorem host_slab {F : Host s} (h : F.Fast) :
    ∃ a : Slab s.arity, a.Small (s.B p) (s.B 100) ∧ Works a F := by
  obtain ⟨a,hs,hv⟩ := (s.fast_invocCodec.mono (by exact (@Nat.le_trans (s.B (peak + 10 ^ 9)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseA2 0 1)) (s.B (10 ^ 1200)) (@BoundCore.R_of_eq true (s.B (peak + 10 ^ 9)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseA2 0 1)) (@BoundCore.v_B s gradeIndexPhaseA2)) (@Nat.le_trans (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseA2 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseA6 0 1)) (s.B (10 ^ 1200))
      (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseA2 0 1)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseA6 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexPhaseA2 0 1)
      (@BoundCore.G.mk 0 gradeIndexPhaseA6 0 1) rfl)) (@BoundCore.R_of_eq false (s.B (10 ^ 1200)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseA6 0 1)) (@BoundCore.v_B s gradeIndexPhaseA6)))))).slab
    (ask_easy _ _) h.digits (fun _ => h.bound ..)
  refine ⟨a, hs.mono (by exact (@Nat.le_trans ((s.arity + s.B (10 ^ 1200) + 6) ^ 4) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseA7 0 81)) (s.B p) (@BoundCore.R_pow s true (s.arity + s.B (10 ^ 1200) + 6) 4
      (@BoundCore.G.mk 0 gradeIndexPhaseA6 0 3) (@BoundCore.R_add s true (s.arity + s.B (10 ^ 1200)) 6
      (@BoundCore.G.mk 0 gradeIndexPhaseA6 0 2) 2 1 (@BoundCore.R_add s true s.arity (s.B (10 ^ 1200))
      (@BoundCore.G.mk 0 gradeIndexPhaseA6 0 1) 1 1 (@BoundCore.R_trans true s.arity (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseA3 0 1)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseA6 0 1))
      (@BoundCore.R_trans true s.arity (s.B z) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseA3 0 1)) (arity_bound s)
      (@BoundCore.R_of_eq true (s.B z) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseA3 0 1))
      (@BoundCore.v_B s gradeIndexPhaseA3))) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseA3 0 1))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseA6 0 1)) (@BoundCore.lt_of_dom s
      (@BoundCore.G.mk 0 gradeIndexPhaseA3 0 1) (@BoundCore.G.mk 0 gradeIndexPhaseA6 0 1) rfl)))
      (@BoundCore.R_of_eq true (s.B (10 ^ 1200)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseA6 0 1))
      (@BoundCore.v_B s gradeIndexPhaseA6))) (@BoundCore.R_trans true 6 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 6))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseA6 0 1)) (@BoundCore.R_of_eq true 6 (@BoundCore.v s
      (@BoundCore.G.mk 0 0 0 6)) (@BoundCore.v_lit s 6)) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 0 0 6))
      (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseA6 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 0 0 6)
      (@BoundCore.G.mk 0 gradeIndexPhaseA6 0 1) rfl))))) (@Nat.le_trans (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseA7 0 81)) (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseA8 0 1)) (s.B p)
      (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 gradeIndexPhaseA7 0 81)) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseA8 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 gradeIndexPhaseA7 0 81)
      (@BoundCore.G.mk 0 gradeIndexPhaseA8 0 1) rfl)) (@BoundCore.R_of_eq false (s.B p) (@BoundCore.v s
      (@BoundCore.G.mk 0 gradeIndexPhaseA8 0 1)) (@BoundCore.v_B s gradeIndexPhaseA8))))) (by exact (@Nat.le_trans (s.B 50 + 10)
      (@BoundCore.v s (@BoundCore.G.mk 0 50 0 2)) (s.B 100) (@BoundCore.R_add s true (s.B 50) 10 (@BoundCore.G.mk 0 50 0 1) 1 1
      (@BoundCore.R_of_eq true (s.B 50) (@BoundCore.v s (@BoundCore.G.mk 0 50 0 1)) (@BoundCore.v_B s 50))
      (@BoundCore.R_trans true 10 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 10)) (@BoundCore.v s (@BoundCore.G.mk 0 50 0 1))
      (@BoundCore.R_of_eq true 10 (@BoundCore.v s (@BoundCore.G.mk 0 0 0 10)) (@BoundCore.v_lit s 10)) (@Nat.le_of_lt
      (@BoundCore.v s (@BoundCore.G.mk 0 0 0 10)) (@BoundCore.v s (@BoundCore.G.mk 0 50 0 1)) (@BoundCore.lt_of_dom s
      (@BoundCore.G.mk 0 0 0 10) (@BoundCore.G.mk 0 50 0 1) rfl)))) (@Nat.le_trans (@BoundCore.v s (@BoundCore.G.mk 0 50 0 2))
      (@BoundCore.v s (@BoundCore.G.mk 0 100 0 1)) (s.B 100) (@Nat.le_of_lt (@BoundCore.v s (@BoundCore.G.mk 0 50 0 2))
      (@BoundCore.v s (@BoundCore.G.mk 0 100 0 1)) (@BoundCore.lt_of_dom s (@BoundCore.G.mk 0 50 0 2)
      (@BoundCore.G.mk 0 100 0 1) rfl)) (@BoundCore.R_of_eq false (s.B 100) (@BoundCore.v s (@BoundCore.G.mk 0 100 0 1))
      (@BoundCore.v_B s 100))))), fun u => ?_⟩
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
