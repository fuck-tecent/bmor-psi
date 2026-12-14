import Mathlib

/-
Rational weight audit adapted from Buchstab Switching by Visio-Vanitas.
https://github.com/Visio-Vanitas/buchstab-switching/blob/bd6b2eeb802459cd7be6f2c1a357faed43134ae9/1+a/OnePlusA/Audit/CounterexampleWu2008.lean#L47

The frozen statement is proved in small pieces: every boolean count of the model is
computed by its own kernel-checked `decide` certificate, and the certificates are then
substituted into the integer right-hand side.  A single `decide` on the whole statement
does not reduce, because the frozen `check` function is one large nested `let` term.
-/

namespace Conjectures.EmberEdisonNumberTheory

namespace AuditModel

/-- All coordinates outside `excl` are at least `z`.  Mirrors the local `ge` of the frozen statement. -/
def geAux (xs : List ℚ) : List ℚ → ℚ → Bool :=
  fun excl z => xs.all (fun y => decide (y ∈ excl) || decide (z ≤ y))

/-- All coordinates outside `excl` are strictly above `z`.  Mirrors the local `gt` of the frozen statement. -/
def gtAux (xs : List ℚ) : List ℚ → ℚ → Bool :=
  fun excl z => xs.all (fun y => decide (y ∈ excl) || decide (z < y))

/-- Increasing pairs of coordinates.  Mirrors the local `ps` of the frozen statement. -/
def psAux (xs : List ℚ) : List (ℚ × ℚ) :=
  xs.flatMap (fun x1 => (xs.filter (fun x2 => decide (x1 < x2))).map (fun x2 => (x1, x2)))

/-- Increasing quadruples of coordinates.  Mirrors the local `qs` of the frozen statement. -/
def qsAux (xs : List ℚ) : List (ℚ × ℚ × ℚ × ℚ) :=
  xs.flatMap (fun x1 => (xs.filter (fun x2 => decide (x1 < x2))).flatMap (fun x2 => (xs.filter (fun x3 => decide (x2 < x3))).flatMap (fun x3 => (xs.filter (fun x4 => decide (x3 < x4))).map (fun x4 => (x1, x2, x3, x4)))))

/-- The u1-th count of the frozen statement, packaged as a definition. -/
def u1Aux (xs : List ℚ) (k1 : ℚ) : ℤ :=
  if xs.all (fun x => decide (k1 ≤ x)) then 1 else 0

/-- The u2-th count of the frozen statement, packaged as a definition. -/
def u2Aux (xs : List ℚ) (k2 : ℚ) : ℤ :=
  if xs.all (fun x => decide (k2 ≤ x)) then 1 else 0

/-- The u3-th count of the frozen statement, packaged as a definition. -/
def u3Aux (xs : List ℚ) (k1 : ℚ) : ℤ :=
  (xs.filter (fun x => decide (k1 ≤ x) && decide (x < 1 / 3) && geAux xs [x] k1)).length

/-- The u4-th count of the frozen statement, packaged as a definition. -/
def u4Aux (xs : List ℚ) (k1 sig : ℚ) : ℤ :=
  (xs.filter (fun x => decide (k1 ≤ x) && decide (x < sig) && geAux xs [x] k1)).length

/-- The u5-th count of the frozen statement, packaged as a definition. -/
def u5Aux (xs : List ℚ) (k1 k2 : ℚ) : ℤ :=
  ((psAux xs).filter (fun p => decide (k1 ≤ p.1) && decide (p.2 < k2) && geAux xs [p.1, p.2] k1)).length

/-- The u6-th count of the frozen statement, packaged as a definition. -/
def u6Aux (xs : List ℚ) (k1 k2 sig : ℚ) : ℤ :=
  ((psAux xs).filter (fun p => decide (k1 ≤ p.1) && decide (p.1 < k2) && decide (k2 ≤ p.2) && decide (p.2 < sig) && geAux xs [p.1, p.2] k1)).length

/-- The u7-th count of the frozen statement, packaged as a definition. -/
def u7Aux (xs : List ℚ) (sig : ℚ) : ℤ :=
  ((psAux xs).filter (fun p => decide (sig ≤ p.1) && decide (p.1 + 2 * p.2 < 1) && gtAux xs [p.1, p.2] p.2)).length

/-- The u8-th count of the frozen statement, packaged as a definition. -/
def u8Aux (xs : List ℚ) (k1 : ℚ) : ℤ :=
  ((psAux xs).filter (fun p => decide (k1 ≤ p.1) && decide (p.1 < 1 / 3) && decide (1 / 3 ≤ p.2) && decide (p.1 + 2 * p.2 < 1) && gtAux xs [p.1, p.2] p.2)).length

/-- The u9-th count of the frozen statement, packaged as a definition. -/
def u9Aux (xs : List ℚ) (k2 sig : ℚ) : ℤ :=
  ((psAux xs).filter (fun p => decide (k2 ≤ p.1) && decide (p.1 < sig) && decide (sig ≤ p.2) && decide (p.1 + 2 * p.2 < 1) && geAux xs [p.1, p.2] ((1 - p.1 - p.2) / 2))).length

/-- The u10-th count of the frozen statement, packaged as a definition. -/
def u10Aux (xs : List ℚ) (k1 k2 : ℚ) : ℤ :=
  ((qsAux xs).filter (fun q => decide (k1 ≤ q.1) && decide (q.2.2.2 < k2) && gtAux xs [q.1, q.2.1, q.2.2.1, q.2.2.2] q.2.1)).length

/-- The u11o-th count of the frozen statement, packaged as a definition. -/
def u11oAux (xs : List ℚ) (k1 k2 : ℚ) : ℤ :=
  ((qsAux xs).filter (fun q => decide (k1 ≤ q.1) && decide (q.2.2.1 < k2) && decide (k2 ≤ q.2.2.2) && decide (q.2.2.2 < 1 / 2 - 2 * k1 - q.2.2.1) && gtAux xs [q.1, q.2.1, q.2.2.1, q.2.2.2] q.2.1)).length

/-- The u11r-th count of the frozen statement, packaged as a definition. -/
def u11rAux (xs : List ℚ) (k1 k2 sig : ℚ) : ℤ :=
  ((qsAux xs).filter (fun q => decide (k1 ≤ q.1) && decide (q.2.2.1 < k2) && decide (k2 ≤ q.2.2.2) && decide (q.2.2.2 < sig) && gtAux xs [q.1, q.2.1, q.2.2.1, q.2.2.2] q.2.1)).length

/-- The rational weight model of Wu (2008), equation (2.2), packaged as a definition.  This is
definitionally the `check` function of the frozen statement. -/
def checkAux (xs : List ℚ) (k1 k2 sig : ℚ) : Prop :=
  let u1 : ℤ := u1Aux xs k1
  let u2 : ℤ := u2Aux xs k2
  let u3 : ℤ := u3Aux xs k1
  let u4 : ℤ := u4Aux xs k1 sig
  let u5 : ℤ := u5Aux xs k1 k2
  let u6 : ℤ := u6Aux xs k1 k2 sig
  let u7 : ℤ := u7Aux xs sig
  let u8 : ℤ := u8Aux xs k1
  let u9 : ℤ := u9Aux xs k2 sig
  let u10 : ℤ := u10Aux xs k1 k2
  let u11o : ℤ := u11oAux xs k1 k2
  let u11r : ℤ := u11rAux xs k1 k2 sig
  let rhsO : ℤ := 3 * u1 + u2 - u3 - u4 + u5 + u6 - 2 * u7 - u8 - u9 - u10 - u11o
  let rhsR : ℤ := 3 * u1 + u2 - u3 - u4 + u5 + u6 - 2 * u7 - u8 - u9 - u10 - u11r
  xs.length = 5 ∧ xs.sum = 1 ∧ xs.Pairwise (· < ·) ∧ sig = 1 / 2 - 3 * k1 ∧
  rhsO = 1 ∧ rhsR = 0

/-- The five coordinates of the A witness of Wu (2008), Lemma 2.2. -/
def xsA : List ℚ := [17/200, 19/200, 7/50, 51/200, 17/40]

/-- The parameter κ₁ of the A witness. -/
def k1A : ℚ := 2 / 25

/-- The parameter κ₂ of the A witness. -/
def k2A : ℚ := 5 / 32

/-- The parameter σ of the A witness. -/
def sigA : ℚ := 13 / 50

set_option maxHeartbeats 1600000 in
theorem auditA : checkAux xsA k1A k2A sigA := by
  have h_u1 : u1Aux xsA k1A = 1 := by decide +kernel
  have h_u2 : u2Aux xsA k2A = 0 := by decide +kernel
  have h_u3 : u3Aux xsA k1A = 4 := by decide +kernel
  have h_u4 : u4Aux xsA k1A sigA = 4 := by decide +kernel
  have h_u5 : u5Aux xsA k1A k2A = 3 := by decide +kernel
  have h_u6 : u6Aux xsA k1A k2A sigA = 3 := by decide +kernel
  have h_u7 : u7Aux xsA sigA = 0 := by decide +kernel
  have h_u8 : u8Aux xsA k1A = 0 := by decide +kernel
  have h_u9 : u9Aux xsA k2A sigA = 0 := by decide +kernel
  have h_u10 : u10Aux xsA k1A k2A = 0 := by decide +kernel
  have h_u11o : u11oAux xsA k1A k2A = 0 := by decide +kernel
  have h_u11r : u11rAux xsA k1A k2A sigA = 1 := by decide +kernel
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  · -- the witness has five coordinates
    rfl
  · norm_num [xsA, List.sum_cons]
  · -- the coordinates are strictly increasing
    first
    | decide
    | norm_num [xsA, List.pairwise_cons, List.Pairwise]
  · norm_num [sigA, k1A]
  · -- the original right-hand side of (2.2) is one
    simp only [h_u1, h_u2, h_u3, h_u4, h_u5, h_u6, h_u7, h_u8, h_u9, h_u10, h_u11o]
    norm_num
  · -- the right-hand side of (2.2) with the eleventh cutoff x₄ < σ is zero
    simp only [h_u1, h_u2, h_u3, h_u4, h_u5, h_u6, h_u7, h_u8, h_u9, h_u10, h_u11r]
    norm_num

/-- The five coordinates of the B witness of Wu (2008), Lemma 2.2. -/
def xsB : List ℚ := [9/100, 1 / 10, 7/50, 23/100, 11 / 25]

/-- The parameter κ₁ of the B witness. -/
def k1B : ℚ := 100 / 1149

/-- The parameter κ₂ of the B witness. -/
def k2B : ℚ := 50 / 309

/-- The parameter σ of the B witness. -/
def sigB : ℚ := 183 / 766

set_option maxHeartbeats 1600000 in
theorem auditB : checkAux xsB k1B k2B sigB := by
  have h_u1 : u1Aux xsB k1B = 1 := by decide +kernel
  have h_u2 : u2Aux xsB k2B = 0 := by decide +kernel
  have h_u3 : u3Aux xsB k1B = 4 := by decide +kernel
  have h_u4 : u4Aux xsB k1B sigB = 4 := by decide +kernel
  have h_u5 : u5Aux xsB k1B k2B = 3 := by decide +kernel
  have h_u6 : u6Aux xsB k1B k2B sigB = 3 := by decide +kernel
  have h_u7 : u7Aux xsB sigB = 0 := by decide +kernel
  have h_u8 : u8Aux xsB k1B = 0 := by decide +kernel
  have h_u9 : u9Aux xsB k2B sigB = 0 := by decide +kernel
  have h_u10 : u10Aux xsB k1B k2B = 0 := by decide +kernel
  have h_u11o : u11oAux xsB k1B k2B = 0 := by decide +kernel
  have h_u11r : u11rAux xsB k1B k2B sigB = 1 := by decide +kernel
  refine And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_))))
  · -- the witness has five coordinates
    rfl
  · norm_num [xsB, List.sum_cons]
  · -- the coordinates are strictly increasing
    first
    | decide
    | norm_num [xsB, List.pairwise_cons, List.Pairwise]
  · norm_num [sigB, k1B]
  · -- the original right-hand side of (2.2) is one
    simp only [h_u1, h_u2, h_u3, h_u4, h_u5, h_u6, h_u7, h_u8, h_u9, h_u10, h_u11o]
    norm_num
  · -- the right-hand side of (2.2) with the eleventh cutoff x₄ < σ is zero
    simp only [h_u1, h_u2, h_u3, h_u4, h_u5, h_u6, h_u7, h_u8, h_u9, h_u10, h_u11r]
    norm_num

end AuditModel

set_option maxHeartbeats 1600000 in
theorem BuchstabWu2008Audit :
    (let check := fun (xs : List ℚ) (k1 k2 sig : ℚ) =>
  let ge : List ℚ → ℚ → Bool := fun excl z => xs.all (fun y => decide (y ∈ excl) || decide (z ≤ y))
  let gt : List ℚ → ℚ → Bool := fun excl z => xs.all (fun y => decide (y ∈ excl) || decide (z < y))
  let ps : List (ℚ × ℚ) := xs.flatMap (fun x1 => (xs.filter (fun x2 => decide (x1 < x2))).map (fun x2 => (x1, x2)))
  let qs : List (ℚ × ℚ × ℚ × ℚ) := xs.flatMap (fun x1 => (xs.filter (fun x2 => decide (x1 < x2))).flatMap (fun x2 => (xs.filter (fun x3 => decide (x2 < x3))).flatMap (fun x3 => (xs.filter (fun x4 => decide (x3 < x4))).map (fun x4 => (x1, x2, x3, x4)))))
  let u1 : ℤ := if xs.all (fun x => decide (k1 ≤ x)) then 1 else 0
  let u2 : ℤ := if xs.all (fun x => decide (k2 ≤ x)) then 1 else 0
  let u3 : ℤ := (xs.filter (fun x => decide (k1 ≤ x) && decide (x < 1 / 3) && ge [x] k1)).length
  let u4 : ℤ := (xs.filter (fun x => decide (k1 ≤ x) && decide (x < sig) && ge [x] k1)).length
  let u5 : ℤ := (ps.filter (fun p => decide (k1 ≤ p.1) && decide (p.2 < k2) && ge [p.1, p.2] k1)).length
  let u6 : ℤ := (ps.filter (fun p => decide (k1 ≤ p.1) && decide (p.1 < k2) && decide (k2 ≤ p.2) && decide (p.2 < sig) && ge [p.1, p.2] k1)).length
  let u7 : ℤ := (ps.filter (fun p => decide (sig ≤ p.1) && decide (p.1 + 2 * p.2 < 1) && gt [p.1, p.2] p.2)).length
  let u8 : ℤ := (ps.filter (fun p => decide (k1 ≤ p.1) && decide (p.1 < 1 / 3) && decide (1 / 3 ≤ p.2) && decide (p.1 + 2 * p.2 < 1) && gt [p.1, p.2] p.2)).length
  let u9 : ℤ := (ps.filter (fun p => decide (k2 ≤ p.1) && decide (p.1 < sig) && decide (sig ≤ p.2) && decide (p.1 + 2 * p.2 < 1) && ge [p.1, p.2] ((1 - p.1 - p.2) / 2))).length
  let u10 : ℤ := (qs.filter (fun q => decide (k1 ≤ q.1) && decide (q.2.2.2 < k2) && gt [q.1, q.2.1, q.2.2.1, q.2.2.2] q.2.1)).length
  let u11o : ℤ := (qs.filter (fun q => decide (k1 ≤ q.1) && decide (q.2.2.1 < k2) && decide (k2 ≤ q.2.2.2) && decide (q.2.2.2 < 1 / 2 - 2 * k1 - q.2.2.1) && gt [q.1, q.2.1, q.2.2.1, q.2.2.2] q.2.1)).length
  let u11r : ℤ := (qs.filter (fun q => decide (k1 ≤ q.1) && decide (q.2.2.1 < k2) && decide (k2 ≤ q.2.2.2) && decide (q.2.2.2 < sig) && gt [q.1, q.2.1, q.2.2.1, q.2.2.2] q.2.1)).length
  let rhsO : ℤ := 3 * u1 + u2 - u3 - u4 + u5 + u6 - 2 * u7 - u8 - u9 - u10 - u11o
  let rhsR : ℤ := 3 * u1 + u2 - u3 - u4 + u5 + u6 - 2 * u7 - u8 - u9 - u10 - u11r
  xs.length = 5 ∧ xs.sum = 1 ∧ xs.Pairwise (· < ·) ∧ sig = 1 / 2 - 3 * k1 ∧
  rhsO = 1 ∧ rhsR = 0
check [17/200,19/200,7/50,51/200,17/40] (2/25) (5/32) (13/50) ∧
check [9/100,1/10,7/50,23/100,11/25] (100/1149) (50/309) (183/766))
 := by
  change (AuditModel.checkAux AuditModel.xsA AuditModel.k1A AuditModel.k2A AuditModel.sigA ∧
          AuditModel.checkAux AuditModel.xsB AuditModel.k1B AuditModel.k2B AuditModel.sigB)
  exact ⟨AuditModel.auditA, AuditModel.auditB⟩

end Conjectures.EmberEdisonNumberTheory
