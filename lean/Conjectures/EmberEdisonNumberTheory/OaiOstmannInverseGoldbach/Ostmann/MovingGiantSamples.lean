import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ArithmeticSplitData
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.ExpandedRangeReplay
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.PairedFrequencyProjection
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.CharacterTargetGaps
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.MovingHarmonicKeyMass
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.GroupedPhaseFactorization
import Conjectures.EmberEdisonNumberTheory.OaiOstmannInverseGoldbach.Ostmann.WordTransferArrays

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingGiantTree.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical ComplexConjugate

inductive MovingGiantTree : ℕ → ℕ → Type
  | leaf (s : ℤ) (C : ℕ) : MovingGiantTree 0 C
  | node {n : ℕ} (s : ℤ) (CL CR u : ℕ)
      (left : MovingGiantTree n (u * CL))
      (right : MovingGiantTree n (u * CR)) : MovingGiantTree (n + 1) (CL * CR)

abbrev MovingGiantTree.frequency :
    {n C : ℕ} → MovingGiantTree n C → ℤ
  | _, _, .leaf s _ => s
  | _, _, .node s _ _ _ _ _ => s

def movingGiantPivot (s v w : ℤ) (CL CR u XL XR ML MR : ℕ) : ℕ :=
  reconstructedPivot (v * ((XR * CR * MR : ℕ) : ℤ) -
    w * ((XL * CL * ML : ℕ) : ℤ)) s / u

theorem movingGiantPivot_of_node {State : Type*}
    {sys : TransferHistorySystem State} {σ : State} {s v w : ℤ} {P : ℕ}
    (h : ValidTransferNode sys σ s v w P) (CL CR u p XL XR ML MR : ℕ)
    (hu : 0 < u) (hP : P = u * p)
    (hL : sys.leftProduct σ = XL * CL * ML)
    (hR : sys.rightProduct σ = XR * CR * MR) :
    movingGiantPivot s v w CL CR u XL XR ML MR = p := by
  unfold movingGiantPivot
  rw [← hL, ← hR, reconstructedPivot_of_eq _ _ h.root_ne_zero P h.relation, hP]
  exact Nat.mul_div_cancel_left p hu

def MovingGiantTree.Integral : {n C : ℕ} → MovingGiantTree n C →
    ℕ → ℕ → TreeLeafTuple ℕ n → Prop
  | _, _, .leaf _ _, _, _, _ => True
  | n + 1, _, .node s CL CR u left right, XL, XR, x =>
      let p := movingGiantPivot s left.frequency right.frequency CL CR u XL XR
        (treeLeafProduct n x.1) (treeLeafProduct n x.2)
      0 < p ∧
      left.frequency * ((XR * CR * treeLeafProduct n x.2 : ℕ) : ℤ) -
          right.frequency * ((XL * CL * treeLeafProduct n x.1 : ℕ) : ℤ) =
        s * ((u * p : ℕ) : ℤ) ∧
      left.Integral p XL x.1 ∧ right.Integral p XR x.2

def MovingGiantTree.UnitsAt (q : ℕ) : {n C : ℕ} → MovingGiantTree n C → Prop
  | _, _, .leaf s C => (s : ZMod q) ≠ 0 ∧ (C : ZMod q) ≠ 0
  | _, _, .node s CL CR u left right =>
      (s : ZMod q) ≠ 0 ∧ (CL : ZMod q) ≠ 0 ∧ (CR : ZMod q) ≠ 0 ∧
      (u : ZMod q) ≠ 0 ∧ left.UnitsAt q ∧ right.UnitsAt q

def TreeNaturalLift {q : ℕ} : (n : ℕ) →
    TreeLeafTuple ℕ n → TreeLeafTuple (ZMod q)ˣ n → Prop
  | 0, x, y => ((show ℕ from x) : ZMod q) = (show (ZMod q)ˣ from y)
  | n + 1, x, y => TreeNaturalLift n x.1 y.1 ∧ TreeNaturalLift n x.2 y.2

theorem TreeNaturalLift.product {q : ℕ} {n : ℕ}
    {x : TreeLeafTuple ℕ n} {y : TreeLeafTuple (ZMod q)ˣ n}
    (h : TreeNaturalLift n x y) :
    ((treeLeafProduct n x : ℕ) : ZMod q) = (treeLeafProduct n y : (ZMod q)ˣ) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [treeLeafProduct, Nat.cast_mul, Units.val_mul]
    rw [ih h.1, ih h.2]


noncomputable def movingGiantAmplitude {q : ℕ} [Fact q.Prime]
    (g : ZMod q → ℂ) (D : (ZMod q)ˣ) :
    {n C : ℕ} → MovingGiantTree n C → ℕ → ℕ → TreeLeafTuple ℕ n → ℂ
  | _, _, .leaf s C, XL, XR, x =>
      g ((s : ZMod q) / ((D : ZMod q) * ((XL * XR * C * treeLeafProduct 0 x : ℕ) : ZMod q)))
  | n + 1, _, .node s CL CR u left right, XL, XR, x =>
      let p := movingGiantPivot s left.frequency right.frequency CL CR u XL XR
        (treeLeafProduct n x.1) (treeLeafProduct n x.2)
      if (p : ZMod q) = 0 then 0 else
        movingGiantAmplitude g D left p XL x.1 *
          conj (movingGiantAmplitude g D right p XR x.2)


theorem MovingGiantTree.exists_residue_diagram {q : ℕ} [Fact q.Prime]
    {n C : ℕ} (T : MovingGiantTree n C) (hT : T.UnitsAt q) :
    ∃ (U : (ZMod q)ˣ) (R : RationalTreeData (ZMod q)ˣ n U),
      (C : ZMod q) = U ∧ (T.frequency : ZMod q) = R.frequency ∧
      ∀ (g : ZMod q → ℂ) (D : (ZMod q)ˣ) (XL XR : ℕ)
        (A B : (ZMod q)ˣ) (x : TreeLeafTuple ℕ n) (y : TreeLeafTuple (ZMod q)ˣ n),
        (XL : ZMod q) = A → (XR : ZMod q) = B → TreeNaturalLift n x y →
        T.Integral XL XR x → ∀ b : Bool,
        (if b then conj (movingGiantAmplitude g D T XL XR x)
          else movingGiantAmplitude g D T XL XR x) =
          rationalTreeAmplitude g D R A B (transferConjugations n b) y := by
  induction T with
  | leaf s C =>
    let S : (ZMod q)ˣ := Units.mk0 (s : ZMod q) hT.1
    let U : (ZMod q)ˣ := Units.mk0 (C : ZMod q) hT.2
    refine ⟨U, .leaf S U, rfl, rfl, ?_⟩
    intro g D XL XR A B x y hA hB hxy _ b
    change ((show ℕ from x) : ZMod q) = (show (ZMod q)ˣ from y) at hxy
    have he : (s : ZMod q) / ((D : ZMod q) * ((XL * XR * C * treeLeafProduct 0 x : ℕ) : ZMod q)) =
        (rationalTreeArgument S U D A B y : ZMod q) := by
      simp only [Nat.cast_mul, hA, hB, show (C : ZMod q) = U from rfl, hxy,
        rationalTreeArgument, Units.val_div_eq_div_val, Units.val_mul, treeLeafProduct]
      congr 1
      ring
    cases b <;> simp only [movingGiantAmplitude, he, rationalTreeAmplitude,
      transferConjugations, Bool.false_eq_true, ↓reduceIte, Complex.star_def]
  | @node n s CL CR u left right ihL ihR =>
    obtain ⟨hs, hCL, hCR, hu, hl, hr⟩ := hT
    let S : (ZMod q)ˣ := Units.mk0 (s : ZMod q) hs
    let A₀ : (ZMod q)ˣ := Units.mk0 (CL : ZMod q) hCL
    let B₀ : (ZMod q)ˣ := Units.mk0 (CR : ZMod q) hCR
    let U₀ : (ZMod q)ˣ := Units.mk0 (u : ZMod q) hu
    obtain ⟨UL, L, hUL, hfL, hL⟩ := ihL hl
    obtain ⟨UR, R, hUR, hfR, hR⟩ := ihR hr
    have eL : UL = U₀ * A₀ := by
      apply Units.ext
      simpa only [U₀, A₀, Units.val_mul, Units.val_mk0, Nat.cast_mul] using hUL.symm
    have eR : UR = U₀ * B₀ := by
      apply Units.ext
      simpa only [U₀, B₀, Units.val_mul, Units.val_mk0, Nat.cast_mul] using hUR.symm
    subst UL
    subst UR
    refine ⟨A₀ * B₀, .node S A₀ B₀ U₀ L R, ?_, rfl, ?_⟩
    · simp only [Nat.cast_mul, Units.val_mul, Units.val_mk0, A₀, B₀]
    intro g D XL XR A B x y hA hB hxy hI b
    let p := movingGiantPivot s left.frequency right.frequency CL CR u XL XR
      (treeLeafProduct n x.1) (treeLeafProduct n x.2)
    have hrec : reconstructedEntry (S : ZMod q) L.frequency R.frequency U₀
        ((A * A₀ * treeLeafProduct n y.1 : (ZMod q)ˣ) : ZMod q)
        ((B * B₀ * treeLeafProduct n y.2 : (ZMod q)ˣ) : ZMod q) = (p : ZMod q) := by
      have he := congrArg (fun z : ℤ => (z : ZMod q)) hI.2.1
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul,
        hA, hB, hxy.1.product, hxy.2.product, hfL, hfR] at he
      unfold reconstructedEntry
      apply (div_eq_iff (mul_ne_zero hs hu)).mpr
      simpa only [Units.val_mul, Units.val_mk0, S, A₀, B₀, U₀, mul_assoc,
        mul_comm, mul_left_comm] using he
    by_cases hp : (p : ZMod q) = 0
    · cases b <;> simp only [movingGiantAmplitude, show
        (movingGiantPivot s left.frequency right.frequency CL CR u XL XR
          (treeLeafProduct n x.1) (treeLeafProduct n x.2) : ZMod q) = 0 from hp,
        ↓reduceIte, map_zero, rationalTreeAmplitude, hrec, hp, Bool.false_eq_true,
        dite_true]
    · let V : (ZMod q)ˣ := Units.mk0 (p : ZMod q) hp
      have hVL : (p : ZMod q) = V := rfl
      have hleft := hL g D p XL V A x.1 y.1 hVL hA hxy.1 hI.2.2.1 b
      have hright := hR g D p XR V B x.2 y.2 hVL hB hxy.2 hI.2.2.2 (!b)
      have hV : Units.mk0
          (reconstructedEntry (S : ZMod q) L.frequency R.frequency U₀
            ((A * A₀ * treeLeafProduct n y.1 : (ZMod q)ˣ) : ZMod q)
            ((B * B₀ * treeLeafProduct n y.2 : (ZMod q)ˣ) : ZMod q))
          (by rw [hrec]; exact hp) = V := Units.ext hrec
      simp only [movingGiantAmplitude, show
        (movingGiantPivot s left.frequency right.frequency CL CR u XL XR
          (treeLeafProduct n x.1) (treeLeafProduct n x.2) : ZMod q) ≠ 0 from hp,
        ↓reduceIte, rationalTreeAmplitude, transferConjugations]
      rw [dite_eq_right (by rw [hrec]; exact hp), hV, ← hleft, ← hright]
      cases b <;> simp [p]

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingGiantRows.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
namespace GiantRows

variable {R : Type*} [CommRing R]

def swap (T : GiantRows R) : GiantRows R := ⟨T.c, T.d, T.a, T.b⟩

@[simp] theorem eval_swap (T : GiantRows R) (x y : R) :
    T.swap.eval x y = ((T.eval x y).2, (T.eval x y).1) := rfl

theorem det_swap (T : GiantRows R) : T.swap.det = -T.det := by
  simp only [swap, det]
  ring

def movingReverse (T : GiantRows R) (left : Bool) (v w u : Rˣ) : GiantRows R :=
  if left then (T.reverse true v w u).swap else T.reverse false v w u

theorem eval_movingReverse (T : GiantRows R) (left : Bool) (v w u : Rˣ) (x y : R) :
    (T.movingReverse left v w u).eval x y =
      ((u⁻¹ : Rˣ) * ((v : R) * (T.eval x y).2 - (w : R) * (T.eval x y).1),
        if left then (T.eval x y).1 else (T.eval x y).2) := by
  cases left <;> simp only [movingReverse, Bool.false_eq_true, ite_false, ite_true,
    eval_swap, eval_reverse]

theorem isUnit_det_movingReverse (T : GiantRows R) (hT : IsUnit T.det)
    (left : Bool) (v w u : Rˣ) : IsUnit (T.movingReverse left v w u).det := by
  cases left
  · exact isUnit_det_reverse T hT false v w u
  · change IsUnit (T.reverse true v w u).swap.det
    rw [det_swap]
    exact (isUnit_det_reverse T hT true v w u).neg

theorem movingReverse_integer_node {q : ℕ} [Fact q.Prime]
    (T : GiantRows (ZMod q)) (left : Bool) (v w u : (ZMod q)ˣ)
    (x y : ZMod q) (XL XR p CL CR ML MR comp : ℕ) (s fv fw : ℤ)
    (hpair : T.eval x y = ((XL : ZMod q), (XR : ZMod q)))
    (hv : (v : ZMod q) = (fv : ZMod q) * ((CR * MR : ℕ) : ZMod q))
    (hw : (w : ZMod q) = (fw : ZMod q) * ((CL * ML : ℕ) : ZMod q))
    (hu : (u : ZMod q) = (s : ZMod q) * (comp : ZMod q))
    (hnode : fv * ((XR * CR * MR : ℕ) : ℤ) -
      fw * ((XL * CL * ML : ℕ) : ℤ) = s * ((comp * p : ℕ) : ℤ)) :
    (T.movingReverse left v w u).eval x y =
      ((p : ZMod q), if left then (XL : ZMod q) else (XR : ZMod q)) := by
  have he : (v : ZMod q) * XR - (w : ZMod q) * XL = (u : ZMod q) * p := by
    have hc := congrArg (fun a : ℤ => (a : ZMod q)) hnode
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Nat.cast_mul] at hc
    rw [hv, hw, hu]
    simp only [Nat.cast_mul]
    convert hc using 1 <;> ring
  rw [eval_movingReverse, hpair]
  dsimp only
  rw [he, Units.val_inv_eq_inv_val, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero u), one_mul]

end GiantRows

def movingGiantAncestorRows {R : Type*} [CommRing R] : List (GiantReversal R) → GiantRows R
  | [] => GiantRows.identity
  | s :: steps => (movingGiantAncestorRows steps).movingReverse s.left s.v s.w s.u

theorem movingGiantAncestorRows_isUnit_det {R : Type*} [CommRing R]
    (steps : List (GiantReversal R)) : IsUnit (movingGiantAncestorRows steps).det := by
  induction steps with
  | nil => simp [movingGiantAncestorRows, GiantRows.identity, GiantRows.det]
  | cons s steps ih => exact GiantRows.isUnit_det_movingReverse _ ih _ _ _ _

theorem movingGiantAncestorRows_numerator_nonzero {q : ℕ} [Fact q.Prime]
    (steps : List (GiantReversal (ZMod q))) (v w : (ZMod q)ˣ) :
    (v : ZMod q) * (movingGiantAncestorRows steps).c -
        (w : ZMod q) * (movingGiantAncestorRows steps).a ≠ 0 ∨
      (v : ZMod q) * (movingGiantAncestorRows steps).d -
        (w : ZMod q) * (movingGiantAncestorRows steps).b ≠ 0 :=
  GiantRows.numerator_nonzero _ (movingGiantAncestorRows_isUnit_det steps).ne_zero v w

namespace PolynomialGiantRows

variable {σ : Type*}

noncomputable def swap (T : PolynomialGiantRows σ) : PolynomialGiantRows σ :=
  ⟨T.rows.swap, T.denominator⟩

noncomputable def movingReverse (T : PolynomialGiantRows σ) (left : Bool)
    (v w u : MvPolynomial σ ℤ) : PolynomialGiantRows σ :=
  if left then (T.reverse true v w u).swap else T.reverse false v w u

@[simp] theorem normalized_swap {K : Type*} [Field K] (T : PolynomialGiantRows σ)
    (φ : MvPolynomial σ ℤ →+* K) : T.swap.normalized φ = (T.normalized φ).swap := rfl

theorem normalized_movingReverse {K : Type*} [Field K] (T : PolynomialGiantRows σ)
    (φ : MvPolynomial σ ℤ →+* K) (left : Bool) (v w u : MvPolynomial σ ℤ)
    (hd : φ T.denominator ≠ 0) (hv : φ v ≠ 0) (hw : φ w ≠ 0) (hu : φ u ≠ 0) :
    (T.movingReverse left v w u).normalized φ =
      (T.normalized φ).movingReverse left (Units.mk0 (φ v) hv) (Units.mk0 (φ w) hw)
        (Units.mk0 (φ u) hu) := by
  cases left <;> simp only [movingReverse, GiantRows.movingReverse, Bool.false_eq_true,
    ite_false, ite_true, normalized_swap, normalized_reverse T φ _ v w u hd hv hw hu]

theorem degreeLE_movingReverse (T : PolynomialGiantRows σ) (left : Bool)
    (v w u : MvPolynomial σ ℤ) (d e : ℕ) (hT : T.DegreeLE d)
    (hv : v.totalDegree ≤ e) (hw : w.totalDegree ≤ e) (hu : u.totalDegree ≤ e) :
    (T.movingReverse left v w u).DegreeLE (d + e) := by
  have h := degreeLE_reverse T left v w u d e hT hv hw hu
  cases left
  · exact h
  · exact ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2⟩

end PolynomialGiantRows
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingGiantPolynomial.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
namespace PolynomialGiantRows

variable {σ : Type*}

theorem denominator_movingReverse (T : PolynomialGiantRows σ) (left : Bool)
    (v w u : MvPolynomial σ ℤ) :
    (T.movingReverse left v w u).denominator = T.denominator * u := by
  cases left <;> rfl

theorem usesOnly_movingReverse [DecidableEq σ] (T : PolynomialGiantRows σ)
    (S : Finset σ) (hT : T.UsesOnly S) (left : Bool) (v w u : MvPolynomial σ ℤ)
    (hv : v.vars ⊆ S) (hw : w.vars ⊆ S) (hu : u.vars ⊆ S) :
    (T.movingReverse left v w u).UsesOnly S := by
  have h := usesOnly_reverse T S hT left v w u hv hw hu
  cases left
  · exact h
  · exact ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2⟩

theorem valueLE_movingReverse (T : PolynomialGiantRows σ)
    (φ : MvPolynomial σ ℤ →+* ℝ) (left : Bool) (v w u : MvPolynomial σ ℤ)
    (H L : ℝ) (hH : 0 ≤ H) (hL : 0 ≤ L) (hT : T.ValueLE φ H)
    (hv : |φ v| ≤ L) (hw : |φ w| ≤ L) (hu : |φ u| ≤ L) :
    (T.movingReverse left v w u).ValueLE φ (2 * L * H) := by
  have h := valueLE_reverse T φ left v w u H L hH hL hT hv hw hu
  cases left
  · exact h
  · exact ⟨h.2.2.1, h.2.2.2.1, h.1, h.2.1, h.2.2.2.2⟩

end PolynomialGiantRows

noncomputable def movingPolynomialAncestors {σ : Type*} :
    List (PolynomialReversal σ) → PolynomialGiantRows σ
  | [] => PolynomialGiantRows.identity
  | s :: steps => (movingPolynomialAncestors steps).movingReverse s.left s.v s.w s.u

theorem movingPolynomialAncestors_denominator {σ K : Type*} [Field K]
    (steps : List (PolynomialReversal σ)) (φ : MvPolynomial σ ℤ →+* K)
    (h : ∀ s ∈ steps, φ s.u ≠ 0) :
    φ (movingPolynomialAncestors steps).denominator ≠ 0 := by
  induction steps with
  | nil => simp [movingPolynomialAncestors, PolynomialGiantRows.identity]
  | cons s steps ih =>
    rw [movingPolynomialAncestors, PolynomialGiantRows.denominator_movingReverse, map_mul]
    exact mul_ne_zero (ih fun t ht => h t (by simp [ht])) (h s (by simp))

theorem movingPolynomialAncestors_det {σ K : Type*} [Field K]
    (steps : List (PolynomialReversal σ)) (φ : MvPolynomial σ ℤ →+* K)
    (h : ∀ s ∈ steps, φ s.v ≠ 0 ∧ φ s.w ≠ 0 ∧ φ s.u ≠ 0) :
    IsUnit ((movingPolynomialAncestors steps).normalized φ).det := by
  induction steps with
  | nil => simp [movingPolynomialAncestors, PolynomialGiantRows.identity,
      PolynomialGiantRows.normalized, GiantRows.identity, GiantRows.det]
  | cons s steps ih =>
    have hs := h s (by simp)
    have ht := ih (fun t ht => h t (by simp [ht]))
    have hd := movingPolynomialAncestors_denominator steps φ
      (fun t ht => (h t (by simp [ht])).2.2)
    rw [movingPolynomialAncestors, PolynomialGiantRows.normalized_movingReverse _ φ
      s.left s.v s.w s.u hd hs.1 hs.2.1 hs.2.2]
    exact GiantRows.isUnit_det_movingReverse _ ht _ _ _ _

theorem movingPolynomialAncestors_degree {σ : Type*}
    (steps : List (PolynomialReversal σ)) (d : ℕ)
    (h : ∀ s ∈ steps, s.v.totalDegree ≤ d ∧ s.w.totalDegree ≤ d ∧ s.u.totalDegree ≤ d) :
    (movingPolynomialAncestors steps).DegreeLE (steps.length * d) := by
  induction steps with
  | nil => simpa only [movingPolynomialAncestors, List.length_nil, Nat.zero_mul] using
      (PolynomialGiantRows.degreeLE_identity (σ := σ))
  | cons s steps ih =>
    have hs := h s (by simp)
    simpa only [movingPolynomialAncestors, List.length_cons, Nat.add_mul, one_mul] using
      PolynomialGiantRows.degreeLE_movingReverse (movingPolynomialAncestors steps)
        s.left s.v s.w s.u (steps.length * d) d (ih fun t ht => h t (by simp [ht]))
        hs.1 hs.2.1 hs.2.2

theorem movingPolynomialAncestors_usesOnly {σ : Type*} [DecidableEq σ]
    (steps : List (PolynomialReversal σ)) (S : Finset σ)
    (h : ∀ s ∈ steps, s.v.vars ⊆ S ∧ s.w.vars ⊆ S ∧ s.u.vars ⊆ S) :
    (movingPolynomialAncestors steps).UsesOnly S := by
  induction steps with
  | nil => exact PolynomialGiantRows.usesOnly_identity S
  | cons s steps ih =>
    have hs := h s (by simp)
    exact PolynomialGiantRows.usesOnly_movingReverse _ S
      (ih fun t ht => h t (by simp [ht])) s.left s.v s.w s.u hs.1 hs.2.1 hs.2.2

theorem movingPolynomialAncestors_value {σ : Type*}
    (steps : List (PolynomialReversal σ)) (φ : MvPolynomial σ ℤ →+* ℝ)
    (L : ℝ) (hL : 0 ≤ L)
    (h : ∀ s ∈ steps, |φ s.v| ≤ L ∧ |φ s.w| ≤ L ∧ |φ s.u| ≤ L) :
    (movingPolynomialAncestors steps).ValueLE φ ((2 * L) ^ steps.length) := by
  induction steps with
  | nil => exact PolynomialGiantRows.valueLE_identity φ
  | cons s steps ih =>
    have hs := h s (by simp)
    have he : 2 * L * (2 * L) ^ steps.length = (2 * L) ^ (s :: steps).length := by
      rw [List.length_cons, pow_succ]
      ring
    rw [← he]
    exact PolynomialGiantRows.valueLE_movingReverse _ φ s.left s.v s.w s.u _ L
      (pow_nonneg (by positivity) _) hL (ih fun t ht => h t (by simp [ht]))
      hs.1 hs.2.1 hs.2.2

noncomputable def movingHistoryLine {σ : Type*} (steps : List (PolynomialReversal σ))
    (v w : MvPolynomial σ ℤ) : PolynomialGiantLine σ :=
  (movingPolynomialAncestors steps).numeratorLine v w

theorem movingHistoryLine_nonzero {σ K : Type*} [Field K]
    (steps : List (PolynomialReversal σ)) (v w : MvPolynomial σ ℤ)
    (φ : MvPolynomial σ ℤ →+* K)
    (h : ∀ s ∈ steps, φ s.v ≠ 0 ∧ φ s.w ≠ 0 ∧ φ s.u ≠ 0)
    (hv : φ v ≠ 0) (hw : φ w ≠ 0) :
    φ (movingHistoryLine steps v w).a ≠ 0 ∨ φ (movingHistoryLine steps v w).b ≠ 0 := by
  have hd := movingPolynomialAncestors_denominator steps φ (fun s hs => (h s hs).2.2)
  have hdet := (movingPolynomialAncestors_det steps φ h).ne_zero
  have hn := GiantRows.numerator_nonzero ((movingPolynomialAncestors steps).normalized φ)
    hdet (Units.mk0 (φ v) hv) (Units.mk0 (φ w) hw)
  have hn' : ((movingHistoryLine steps v w).normalized φ).1 ≠ 0 ∨
      ((movingHistoryLine steps v w).normalized φ).2 ≠ 0 := by
    rw [movingHistoryLine, PolynomialGiantRows.normalized_numeratorLine _ v w φ hd]
    simpa only [Units.val_mk0] using hn
  have hz := (movingHistoryLine steps v w).normalized_zero_iff φ hd
  exact hn'.imp (fun h h₀ => h (hz.1.mpr h₀)) (fun h h₀ => h (hz.2.mpr h₀))

theorem movingHistoryLine_degree {σ : Type*}
    (steps : List (PolynomialReversal σ)) (v w : MvPolynomial σ ℤ)
    (d : ℕ) (hs : ∀ s ∈ steps,
      s.v.totalDegree ≤ d ∧ s.w.totalDegree ≤ d ∧ s.u.totalDegree ≤ d)
    (hv : v.totalDegree ≤ d) (hw : w.totalDegree ≤ d) :
    (movingHistoryLine steps v w).a.totalDegree ≤ (steps.length + 1) * d ∧
      (movingHistoryLine steps v w).b.totalDegree ≤ (steps.length + 1) * d := by
  simpa only [movingHistoryLine, Nat.add_mul, one_mul] using
    PolynomialGiantRows.numeratorLine_degree_le (movingPolynomialAncestors steps) v w
      (steps.length * d) d (movingPolynomialAncestors_degree steps d hs) hv hw

theorem movingHistoryLine_value {σ : Type*}
    (steps : List (PolynomialReversal σ)) (v w : MvPolynomial σ ℤ)
    (φ : MvPolynomial σ ℤ →+* ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hs : ∀ s ∈ steps, |φ s.v| ≤ L ∧ |φ s.w| ≤ L ∧ |φ s.u| ≤ L)
    (hv : |φ v| ≤ L) (hw : |φ w| ≤ L) :
    |φ (movingHistoryLine steps v w).a| ≤ (2 * L) ^ (steps.length + 1) ∧
      |φ (movingHistoryLine steps v w).b| ≤ (2 * L) ^ (steps.length + 1) := by
  have h := PolynomialGiantRows.numeratorLine_value_le (movingPolynomialAncestors steps)
    v w φ ((2 * L) ^ steps.length) L hL (movingPolynomialAncestors_value steps φ L hL hs) hv hw
  have he : 2 * L * (2 * L) ^ steps.length = (2 * L) ^ (steps.length + 1) := by
    rw [pow_succ]
    ring
  simpa only [movingHistoryLine, he] using h

theorem movingHistoryLine_vars_subset {σ : Type*} [DecidableEq σ]
    (steps : List (PolynomialReversal σ)) (v w : MvPolynomial σ ℤ) (S : Finset σ)
    (hs : ∀ s ∈ steps, s.v.vars ⊆ S ∧ s.w.vars ⊆ S ∧ s.u.vars ⊆ S)
    (hv : v.vars ⊆ S) (hw : w.vars ⊆ S) :
    (movingHistoryLine steps v w).a.vars ⊆ S ∧ (movingHistoryLine steps v w).b.vars ⊆ S :=
  PolynomialGiantRows.numeratorLine_vars_subset _ v w S
    (movingPolynomialAncestors_usesOnly steps S hs) hv hw

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingLineComparison.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical


theorem moving_line_probability_comparison {A J : Type*} [Fintype A] [Fintype J]
    {n : ℕ} (value : A → ℤ) (hinj : Function.Injective value)
    (steps : J → List (PolynomialReversal (Fin n)))
    (v w : J → MvPolynomial (Fin n) ℤ) (i : J) (external : Bool)
    (k d : ℕ) (hlen : ∀ j, (steps j).length ≤ k)
    (hdegree : ∀ j, (∀ s ∈ steps j,
      s.v.totalDegree ≤ d ∧ s.w.totalDegree ≤ d ∧ s.u.totalDegree ≤ d) ∧
      (v j).totalDegree ≤ d ∧ (w j).totalDegree ≤ d)
    (K : ℝ) (hK : 1 ≤ K)
    (hheight : ∀ (x : Fin n → A) j,
      let φ := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) (fun a => (value (x a) : ℝ))
      (∀ s ∈ steps j, |φ s.v| ≤ K ∧ |φ s.w| ≤ K ∧ |φ s.u| ≤ K) ∧
        |φ (v j)| ≤ K ∧ |φ (w j)| ≤ K)
    (μ : Fin n → A → ℝ) (hμ : ∀ j a, 0 ≤ μ j a)
    (hmass : ∀ j, ∑ a, μ j a = 1)
    (α : ℝ) (hα : 0 ≤ α) (hmax : ∀ j a, μ j a ≤ α)
    (P : Finset ℕ) (hprime : ∀ p ∈ P, p.Prime)
    (ν : ℕ → ℝ) (hν : ∀ p ∈ P, 0 ≤ ν p) (hνmass : ∑ p ∈ P, ν p = 1)
    (β V : ℝ) (hβ : 0 ≤ β) (hV : 0 < V)
    (hνmax : ∀ p ∈ P, ν p ≤ β) (hsize : ∀ p ∈ P, V ≤ Real.log (p : ℝ))
    (hunits : ∀ (x : Fin n → A) (p : P) j,
      let φ := integerLineReduction value x p
      (∀ s ∈ steps j, φ s.v ≠ 0 ∧ φ s.w ≠ 0 ∧ φ s.u ≠ 0) ∧
        φ (v j) ≠ 0 ∧ φ (w j) ≠ 0)
    (F : (Fin n → A) → ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B) (hF : ∀ x p, ‖F x p‖ ≤ B) :
    let L := fun j => movingHistoryLine (steps j) (v j) (w j)
    ‖∑ x, ∑ p : P, ((productPrior μ x * ν p : ℝ) : ℂ) * F x p *
      ((sampledLineProbability value L external P hprime x p : ℂ) -
        (internalLineFlagWeight external p
          (fun s => arithmeticTestFlag (lineTestPolynomials L i s = 0)) : ℂ))‖ ≤
      2 * B * (2 + Fintype.card J) *
        ((2 * ((k + 1) * d) : ℕ) * α +
          (Real.log (2 * ((2 * K) ^ (k + 1)) ^ 2) / V) * β) := by
  let L := fun j => movingHistoryLine (steps j) (v j) (w j)
  let H := (2 * K) ^ (k + 1)
  have hK0 : 0 ≤ K := by linarith
  have hH : 1 ≤ H := one_le_pow₀ (by linarith)
  have hlineDegree (j : J) : (L j).a.totalDegree ≤ (k + 1) * d ∧
      (L j).b.totalDegree ≤ (k + 1) * d := by
    have hj := movingHistoryLine_degree (steps j) (v j) (w j) d
      (hdegree j).1 (hdegree j).2.1 (hdegree j).2.2
    have hb : ((steps j).length + 1) * d ≤ (k + 1) * d :=
      Nat.mul_le_mul_right d (Nat.add_le_add_right (hlen j) 1)
    exact ⟨hj.1.trans hb, hj.2.trans hb⟩
  have hlineHeight (x : Fin n → A) (j : J) :
      let φ := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) (fun a => (value (x a) : ℝ))
      |φ (L j).a| ≤ H ∧ |φ (L j).b| ≤ H := by
    have hj := movingHistoryLine_value (steps j) (v j) (w j) _ K hK0
      (hheight x j).1 (hheight x j).2.1 (hheight x j).2.2
    have hb : (2 * K) ^ ((steps j).length + 1) ≤ H := by
      apply pow_le_pow_right₀ (by linarith : 1 ≤ 2 * K)
      exact Nat.add_le_add_right (hlen j) 1
    exact ⟨hj.1.trans hb, hj.2.trans hb⟩
  have htestHeight (s : Bool ⊕ J) (x : Fin n → A) :
      |(integerTestValue value (lineTestPolynomials L i s) x : ℝ)| ≤ 2 * H ^ 2 := by
    rw [integerTestValue_real_cast]
    exact lineTestPolynomials_value_le L i _ H hH (hlineHeight x) s
  have hHfull : 1 ≤ 2 * H ^ 2 := by nlinarith [sq_nonneg H]
  have hden (x : Fin n → A) (p : P) (j : J) :
      integerLineReduction value x p (L j).denominator ≠ 0 := by
    let : Fact (p.val.Prime) := ⟨hprime _ p.property⟩
    exact movingPolynomialAncestors_denominator (steps j) _
      (fun s hs => ((hunits x p j).1 s hs).2.2)
  have hrow (x : Fin n → A) (p : P) :
      integerLineReduction value x p (L i).a ≠ 0 ∨
        integerLineReduction value x p (L i).b ≠ 0 := by
    let : Fact (p.val.Prime) := ⟨hprime _ p.property⟩
    exact movingHistoryLine_nonzero (steps i) (v i) (w i) _
      (hunits x p i).1 (hunits x p i).2.1 (hunits x p i).2.2
  have hcomp := sampled_line_probability_comparison_le value hinj L i external μ hμ hmass
    α hα hmax P hprime ν hν hνmass β V (2 * H ^ 2) hβ hV hHfull hνmax hsize
    htestHeight hden hrow F B hB hF
  apply hcomp.trans
  have hterm (s : Bool ⊕ J) :
      ((lineTestPolynomials L i s).totalDegree : ℝ) * α +
          (Real.log (2 * H ^ 2) / V) * β ≤
        ((2 * ((k + 1) * d) : ℕ) : ℝ) * α + (Real.log (2 * H ^ 2) / V) * β := by
    have hd : ((lineTestPolynomials L i s).totalDegree : ℝ) ≤
        ((2 * ((k + 1) * d) : ℕ) : ℝ) := by
      exact_mod_cast lineTestPolynomials_degree_le L i ((k + 1) * d) hlineDegree s
    exact add_le_add (mul_le_mul_of_nonneg_right hd hα) le_rfl
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun s _ => hterm s)
  apply (mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) hB)).trans_eq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat, H]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSlotPolynomials.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

noncomputable def movingSlotProduct {σ : Type*} (slots : List σ) : MvPolynomial σ ℤ :=
  (slots.map MvPolynomial.X).prod

noncomputable def movingSlotCoefficient {σ : Type*} (s : ℤ) (slots : List σ) :
    MvPolynomial σ ℤ := MvPolynomial.C s * movingSlotProduct slots

theorem movingSlotProduct_eval {σ R : Type*} [CommRing R]
    (f : ℤ →+* R) (x : σ → R) (slots : List σ) :
    MvPolynomial.eval₂Hom f x (movingSlotProduct slots) = (slots.map x).prod := by
  induction slots with
  | nil => simp [movingSlotProduct]
  | cons i slots ih => simpa [movingSlotProduct] using congrArg (x i * ·) ih

theorem movingSlotCoefficient_eval {σ R : Type*} [CommRing R]
    (f : ℤ →+* R) (x : σ → R) (s : ℤ) (slots : List σ) :
    MvPolynomial.eval₂Hom f x (movingSlotCoefficient s slots) =
      f s * (slots.map x).prod := by
  simp only [movingSlotCoefficient, map_mul, MvPolynomial.eval₂Hom_C,
    movingSlotProduct_eval]

theorem movingSlotProduct_degree {σ : Type*} (slots : List σ) :
    (movingSlotProduct slots).totalDegree ≤ slots.length := by
  induction slots with
  | nil => simp [movingSlotProduct]
  | cons i slots ih =>
    change (MvPolynomial.X i * movingSlotProduct slots).totalDegree ≤ slots.length + 1
    exact (MvPolynomial.totalDegree_mul _ _).trans (by
      rw [MvPolynomial.totalDegree_X]
      omega)

theorem movingSlotCoefficient_degree {σ : Type*} (s : ℤ) (slots : List σ) :
    (movingSlotCoefficient s slots).totalDegree ≤ slots.length := by
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    simpa only [MvPolynomial.totalDegree_C, zero_add] using movingSlotProduct_degree slots)

theorem movingSlotProduct_vars {σ : Type*} [DecidableEq σ] (slots : List σ) :
    (movingSlotProduct slots).vars ⊆ slots.toFinset := by
  induction slots with
  | nil => simp [movingSlotProduct]
  | cons i slots ih =>
    intro j hj
    have h := MvPolynomial.vars_mul (MvPolynomial.X i) (movingSlotProduct slots) hj
    rcases Finset.mem_union.mp h with h | h
    · have hji : j = i := by
        simpa only [MvPolynomial.vars_X, Finset.mem_singleton] using h
      simp [hji]
    · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp (ih h)))

theorem movingSlotCoefficient_vars {σ : Type*} [DecidableEq σ] (s : ℤ) (slots : List σ) :
    (movingSlotCoefficient s slots).vars ⊆ slots.toFinset := by
  intro i hi
  have h := MvPolynomial.vars_mul (MvPolynomial.C s) (movingSlotProduct slots) hi
  rcases Finset.mem_union.mp h with h | h
  · rw [MvPolynomial.vars_C] at h
    exact (Finset.notMem_empty _ h).elim
  · exact movingSlotProduct_vars slots h

theorem movingSlotProduct_abs_le {σ : Type*} (x : σ → ℝ) (slots : List σ)
    (T : ℝ) (hT : 0 ≤ T) (hx : ∀ i ∈ slots, |x i| ≤ T) :
    |(slots.map x).prod| ≤ T ^ slots.length := by
  induction slots with
  | nil => simp
  | cons i slots ih =>
    simp only [List.map_cons, List.prod_cons, abs_mul, List.length_cons, pow_succ]
    calc
      |x i| * |(slots.map x).prod| ≤ T * T ^ slots.length :=
        mul_le_mul (hx i (by simp)) (ih fun j hj => hx j (by simp [hj]))
          (abs_nonneg _) hT
      _ = _ := mul_comm _ _

theorem movingSlotCoefficient_abs_le {σ : Type*} (x : σ → ℝ) (s : ℤ)
    (slots : List σ) (F T : ℝ) (hF : |(s : ℝ)| ≤ F) (hT : 0 ≤ T)
    (hx : ∀ i ∈ slots, |x i| ≤ T) :
    |MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x (movingSlotCoefficient s slots)| ≤
      F * T ^ slots.length := by
  rw [movingSlotCoefficient_eval, abs_mul]
  exact mul_le_mul hF (movingSlotProduct_abs_le x slots T hT hx)
    (abs_nonneg _) (le_trans (abs_nonneg _) hF)

theorem movingSlotCoefficient_ne_zero {σ K : Type*} [Field K]
    (x : σ → K) (s : ℤ) (slots : List σ)
    (hs : (s : K) ≠ 0) (hx : ∀ i ∈ slots, x i ≠ 0) :
    MvPolynomial.eval₂Hom (Int.castRingHom K) x (movingSlotCoefficient s slots) ≠ 0 := by
  rw [movingSlotCoefficient_eval]
  apply mul_ne_zero hs
  induction slots with
  | nil => simp
  | cons i slots ih =>
    exact mul_ne_zero (hx i (by simp)) (ih fun j hj => hx j (by simp [hj]))


structure MovingSlotReversal (σ : Type*) where
  left : Bool
  rootFrequency : ℤ
  leftFrequency : ℤ
  rightFrequency : ℤ
  leftSlots : List σ
  rightSlots : List σ
  compensationSlots : List σ

namespace MovingSlotReversal

noncomputable def polynomial {σ : Type*} (s : MovingSlotReversal σ) : PolynomialReversal σ where
  left := s.left
  v := movingSlotCoefficient s.leftFrequency s.rightSlots
  w := movingSlotCoefficient s.rightFrequency s.leftSlots
  u := movingSlotCoefficient s.rootFrequency s.compensationSlots

def lengthLE {σ : Type*} (s : MovingSlotReversal σ) (d : ℕ) : Prop :=
  s.rightSlots.length ≤ d ∧ s.leftSlots.length ≤ d ∧ s.compensationSlots.length ≤ d

def frequencyLE {σ : Type*} (s : MovingSlotReversal σ) (F : ℝ) : Prop :=
  |(s.leftFrequency : ℝ)| ≤ F ∧ |(s.rightFrequency : ℝ)| ≤ F ∧
    |(s.rootFrequency : ℝ)| ≤ F

theorem polynomial_degree {σ : Type*} (s : MovingSlotReversal σ) (d : ℕ)
    (h : s.lengthLE d) :
    s.polynomial.v.totalDegree ≤ d ∧ s.polynomial.w.totalDegree ≤ d ∧
      s.polynomial.u.totalDegree ≤ d :=
  ⟨(movingSlotCoefficient_degree _ _).trans h.1,
   (movingSlotCoefficient_degree _ _).trans h.2.1,
   (movingSlotCoefficient_degree _ _).trans h.2.2⟩

theorem polynomial_height {σ : Type*} (s : MovingSlotReversal σ) (x : σ → ℝ)
    (F T : ℝ) (d : ℕ) (hF : s.frequencyLE F) (hT : 1 ≤ T)
    (hd : s.lengthLE d) (hx : ∀ i, |x i| ≤ T) :
    let φ := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x
    |φ s.polynomial.v| ≤ F * T ^ d ∧ |φ s.polynomial.w| ≤ F * T ^ d ∧
      |φ s.polynomial.u| ≤ F * T ^ d := by
  have hF0 : 0 ≤ F := (abs_nonneg _).trans hF.1
  have hb (a : ℤ) (slots : List σ) (ha : |(a : ℝ)| ≤ F) (hlen : slots.length ≤ d) :
      |MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x (movingSlotCoefficient a slots)| ≤ F * T ^ d :=
    (movingSlotCoefficient_abs_le x a slots F T ha (by linarith) (fun i _ => hx i)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT hlen) hF0)
  exact ⟨hb _ _ hF.1 hd.1, hb _ _ hF.2.1 hd.2.1, hb _ _ hF.2.2 hd.2.2⟩

theorem polynomial_units {σ K : Type*} [Field K] (s : MovingSlotReversal σ)
    (x : σ → K) (hfreq : (s.leftFrequency : K) ≠ 0 ∧
      (s.rightFrequency : K) ≠ 0 ∧ (s.rootFrequency : K) ≠ 0)
    (hx : ∀ i, x i ≠ 0) :
    let φ := MvPolynomial.eval₂Hom (Int.castRingHom K) x
    φ s.polynomial.v ≠ 0 ∧ φ s.polynomial.w ≠ 0 ∧ φ s.polynomial.u ≠ 0 :=
  ⟨movingSlotCoefficient_ne_zero x _ _ hfreq.1 (fun i _ => hx i),
   movingSlotCoefficient_ne_zero x _ _ hfreq.2.1 (fun i _ => hx i),
   movingSlotCoefficient_ne_zero x _ _ hfreq.2.2 (fun i _ => hx i)⟩

end MovingSlotReversal
end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSlotLines.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators Classical

noncomputable def movingSlotLine {σ : Type*} (path : List (MovingSlotReversal σ))
    (current : MovingSlotReversal σ) : PolynomialGiantLine σ :=
  movingHistoryLine (path.map MovingSlotReversal.polynomial)
    current.polynomial.v current.polynomial.w

theorem movingSlotLine_degree {σ : Type*} (path : List (MovingSlotReversal σ))
    (current : MovingSlotReversal σ) (k d : ℕ)
    (hlen : path.length ≤ k) (hd : ∀ s ∈ path, s.lengthLE d) (hc : current.lengthLE d) :
    (movingSlotLine path current).a.totalDegree ≤ (k + 1) * d ∧
      (movingSlotLine path current).b.totalDegree ≤ (k + 1) * d := by
  have h := movingHistoryLine_degree (path.map MovingSlotReversal.polynomial)
    current.polynomial.v current.polynomial.w d
    (by intro s hs; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs; exact t.polynomial_degree d (hd t ht))
    (current.polynomial_degree d hc).1 (current.polynomial_degree d hc).2.1
  have hb : ((path.map MovingSlotReversal.polynomial).length + 1) * d ≤ (k + 1) * d := by
    simpa only [List.length_map] using Nat.mul_le_mul_right d (Nat.add_le_add_right hlen 1)
  exact ⟨h.1.trans hb, h.2.trans hb⟩

theorem movingSlotLine_height {σ : Type*} (path : List (MovingSlotReversal σ))
    (current : MovingSlotReversal σ) (x : σ → ℝ) (k d : ℕ) (F T : ℝ)
    (hF : 1 ≤ F) (hT : 1 ≤ T) (hlen : path.length ≤ k)
    (hd : ∀ s ∈ path, s.lengthLE d ∧ s.frequencyLE F)
    (hc : current.lengthLE d ∧ current.frequencyLE F) (hx : ∀ i, |x i| ≤ T) :
    let φ := MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x
    |φ (movingSlotLine path current).a| ≤ (2 * (F * T ^ d)) ^ (k + 1) ∧
      |φ (movingSlotLine path current).b| ≤ (2 * (F * T ^ d)) ^ (k + 1) := by
  have hK : 1 ≤ F * T ^ d := one_le_mul_of_one_le_of_one_le hF (one_le_pow₀ hT)
  have hh := movingHistoryLine_value (path.map MovingSlotReversal.polynomial)
    current.polynomial.v current.polynomial.w _ (F * T ^ d) (by linarith)
    (by
      intro s hs
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
      exact t.polynomial_height x F T d (hd t ht).2 hT (hd t ht).1 hx)
    (current.polynomial_height x F T d hc.2 hT hc.1 hx).1
    (current.polynomial_height x F T d hc.2 hT hc.1 hx).2.1
  have hb : (2 * (F * T ^ d)) ^ ((path.map MovingSlotReversal.polynomial).length + 1) ≤
      (2 * (F * T ^ d)) ^ (k + 1) := by
    apply pow_le_pow_right₀ (by linarith)
    simpa only [List.length_map] using Nat.add_le_add_right hlen 1
  exact ⟨hh.1.trans hb, hh.2.trans hb⟩

theorem movingSlotLine_vars {σ : Type*} [DecidableEq σ]
    (path : List (MovingSlotReversal σ)) (current : MovingSlotReversal σ) (S : Finset σ)
    (hp : ∀ s ∈ path, (∀ i ∈ s.leftSlots, i ∈ S) ∧ (∀ i ∈ s.rightSlots, i ∈ S) ∧
      (∀ i ∈ s.compensationSlots, i ∈ S))
    (hc : (∀ i ∈ current.leftSlots, i ∈ S) ∧ (∀ i ∈ current.rightSlots, i ∈ S)) :
    (movingSlotLine path current).a.vars ⊆ S ∧ (movingSlotLine path current).b.vars ⊆ S := by
  have hsub (a : ℤ) (slots : List σ) (h : ∀ i ∈ slots, i ∈ S) :
      (movingSlotCoefficient a slots).vars ⊆ S :=
    (movingSlotCoefficient_vars a slots).trans (fun i hi => h i (List.mem_toFinset.mp hi))
  apply movingHistoryLine_vars_subset
  · intro s hs
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
    exact ⟨hsub _ _ (hp t ht).2.1, hsub _ _ (hp t ht).1, hsub _ _ (hp t ht).2.2⟩
  · exact hsub _ _ hc.2
  · exact hsub _ _ hc.1


theorem moving_slot_joint_symbolic_comparison {A J O : Type*}
    [Fintype A] [Nonempty A] [Fintype J] [Fintype O] {n : ℕ}
    (value : A → ℤ) (hinj : Function.Injective value)
    (prime : A → ℕ) (hpInj : Function.Injective prime) (hprime : ∀ a, (prime a).Prime)
    (path : J → O → List (MovingSlotReversal (Fin (n + 1))))
    (current : J → O → MovingSlotReversal (Fin (n + 1)))
    (base : J → O) (coordinate : J → Fin (n + 1))
    (k d : ℕ) (F T : ℝ) (hF : 1 ≤ F) (hT : 1 ≤ T)
    (hlen : ∀ j o, (path j o).length ≤ k)
    (hd : ∀ j o, (∀ s ∈ path j o, s.lengthLE d ∧ s.frequencyLE F) ∧
      (current j o).lengthLE d ∧ (current j o).frequencyLE F)
    (habsent : ∀ j o,
      (∀ s ∈ path j o, coordinate j ∉ s.leftSlots ∧ coordinate j ∉ s.rightSlots ∧
        coordinate j ∉ s.compensationSlots) ∧
      coordinate j ∉ (current j o).leftSlots ∧ coordinate j ∉ (current j o).rightSlots)
    (hvalues : ∀ a, |(value a : ℝ)| ≤ T)
    (μ : Fin (n + 1) → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a)
    (hmass : ∀ i, ∑ a, μ i a = 1)
    (α β V : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β) (hV : 0 < V)
    (hmax : ∀ i a, μ i a ≤ α) (hpmax : ∀ j a, μ (coordinate j) a ≤ β)
    (hsize : ∀ j a, μ (coordinate j) a ≠ 0 → V ≤ Real.log (prime a : ℝ))
    (Ψ : (Fin (n + 1) → A) → (J × (Bool ⊕ O) → Bool) → ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hΨ : ∀ x flags, ‖Ψ x flags‖ ≤ B) :
    let tests := fun t : J × (Bool ⊕ O) =>
      lineTestPolynomials (fun o => movingSlotLine (path t.1 o) (current t.1 o)) (base t.1) t.2
    ‖∑ x, (productPrior μ x : ℂ) *
      (Ψ x (fun t => arithmeticTestFlag
        (prime (x (coordinate t.1)) ∣ (integerTestValue value (tests t) x).natAbs)) -
       Ψ x (fun t => arithmeticTestFlag (tests t = 0)))‖ ≤
      2 * B * (Fintype.card J * (2 + Fintype.card O)) *
        ((2 * ((k + 1) * d) : ℕ) * α +
          (Real.log (2 * ((2 * (F * T ^ d)) ^ (k + 1)) ^ 2) / V) * β) := by
  let lines := fun j o => movingSlotLine (path j o) (current j o)
  let tests := fun t : J × (Bool ⊕ O) => lineTestPolynomials (lines t.1) (base t.1) t.2
  let H := (2 * (F * T ^ d)) ^ (k + 1)
  have hH : 1 ≤ H := one_le_pow₀ (by
    have := one_le_mul_of_one_le_of_one_le hF (one_le_pow₀ hT (n := d))
    linarith)
  have hdeg (t : J × (Bool ⊕ O)) : (tests t).totalDegree ≤ 2 * ((k + 1) * d) :=
    lineTestPolynomials_degree_le (lines t.1) (base t.1) _
      (fun o => movingSlotLine_degree _ _ k d (hlen _ _) (fun s hs => (hd _ _).1 s hs |>.1)
        (hd _ _).2.1) t.2
  have hheight (t : J × (Bool ⊕ O)) (x : Fin (n + 1) → A) :
      |(integerTestValue value (tests t) x : ℝ)| ≤ 2 * H ^ 2 := by
    rw [integerTestValue_real_cast]
    apply lineTestPolynomials_value_le (lines t.1) (base t.1) _ H hH
    intro o
    exact movingSlotLine_height _ _ _ k d F T hF hT (hlen _ _) (hd _ _).1 (hd _ _).2
      (fun i => hvalues (x i))
  have hab (t : J × (Bool ⊕ O)) : coordinate t.1 ∉ (tests t).vars := by
    let S : Finset (Fin (n + 1)) := Finset.univ.erase (coordinate t.1)
    have hl (o : O) : (lines t.1 o).a.vars ⊆ S ∧ (lines t.1 o).b.vars ⊆ S := by
      apply movingSlotLine_vars
      · intro s hs
        refine ⟨?_, ?_, ?_⟩ <;> intro i hi <;> apply Finset.mem_erase.mpr <;>
          refine ⟨?_, Finset.mem_univ _⟩
        · exact fun h => (habsent t.1 o).1 s hs |>.1 (h ▸ hi)
        · exact fun h => (habsent t.1 o).1 s hs |>.2.1 (h ▸ hi)
        · exact fun h => (habsent t.1 o).1 s hs |>.2.2 (h ▸ hi)
      · constructor <;> intro i hi <;> apply Finset.mem_erase.mpr <;>
          refine ⟨?_, Finset.mem_univ _⟩
        · exact fun h => (habsent t.1 o).2.1 (h ▸ hi)
        · exact fun h => (habsent t.1 o).2.2 (h ▸ hi)
    exact fun h => Finset.notMem_erase _ _
      (lineTestPolynomials_vars_subset (lines t.1) (base t.1) S hl t.2 h)
  have hh := joint_sampled_polynomial_comparison_le value hinj prime hpInj hprime tests
    (fun t => coordinate t.1) hab μ hμ hmass α β V (2 * H ^ 2) hα hβ hV
    (by nlinarith [sq_nonneg H]) hmax (fun t => hpmax t.1) (fun t => hsize t.1) hheight Ψ B hB hΨ
  apply hh.trans
  have hterm (t : J × (Bool ⊕ O)) :
      ((tests t).totalDegree : ℝ) * α + (Real.log (2 * H ^ 2) / V) * β ≤
        ((2 * ((k + 1) * d) : ℕ) : ℝ) * α + (Real.log (2 * H ^ 2) / V) * β := by
    have hd' : ((tests t).totalDegree : ℝ) ≤ ((2 * ((k + 1) * d) : ℕ) : ℝ) := by
      exact_mod_cast hdeg t
    exact add_le_add (mul_le_mul_of_nonneg_right hd' hα) le_rfl
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun t _ => hterm t)
  apply (mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) hB)).trans_eq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_sum,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, H]
  ring

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingSlotOccurrences.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped Classical


inductive MovingSlotData (σ : Type*) : ℕ → Type _
  | leaf (s : ℤ) (regular : List σ) : MovingSlotData σ 0
  | node {n : ℕ} (s : ℤ) (leftRegular rightRegular compensation : List σ)
      (left right : MovingSlotData σ n) : MovingSlotData σ (n + 1)

def MovingSlotData.frequency {σ : Type*} : {n : ℕ} → MovingSlotData σ n → ℤ
  | _, .leaf s _ => s
  | _, .node s _ _ _ _ _ => s

def MovingSlotData.step {σ : Type*} {n : ℕ} (s : ℤ) (CL CR u : List σ)
    (left right : MovingSlotData σ n) (b : Bool) : MovingSlotReversal σ where
  left := b
  rootFrequency := s
  leftFrequency := left.frequency
  rightFrequency := right.frequency
  leftSlots := CL
  rightSlots := CR
  compensationSlots := u

structure MovingSlotOccurrence (σ : Type*) where
  level : ℕ
  current : MovingSlotReversal σ
  path : List (MovingSlotReversal σ)

def MovingSlotOccurrence.extend {σ : Type*} (o : MovingSlotOccurrence σ)
    (s : MovingSlotReversal σ) : MovingSlotOccurrence σ :=
  { o with path := o.path ++ [s] }


def MovingSlotData.occurrences {σ : Type*} : {n : ℕ} → MovingSlotData σ n → List (MovingSlotOccurrence σ)
  | _, .leaf _ _ => []
  | n + 1, .node s CL CR u left right =>
      ⟨n + 1, step s CL CR u left right false, []⟩ ::
        (left.occurrences.map (fun o => o.extend (step s CL CR u left right true))) ++
        (right.occurrences.map (fun o => o.extend (step s CL CR u left right false)))

def MovingSlotData.Levels {σ : Type*} (tier : σ → ℕ) :
    {n : ℕ} → MovingSlotData σ n → Prop
  | _, .leaf _ _ => True
  | n + 1, .node _ CL CR u left right =>
      (∀ i ∈ CL, n + 1 ≤ tier i) ∧ (∀ i ∈ CR, n + 1 ≤ tier i) ∧
      (∀ i ∈ u, tier i = n) ∧ left.Levels tier ∧ right.Levels tier

def MovingSlotOccurrence.AvoidsBelow {σ : Type*} (tier : σ → ℕ)
    (o : MovingSlotOccurrence σ) : Prop :=
  (∀ s ∈ o.path, (∀ i ∈ s.leftSlots, o.level ≤ tier i) ∧
    (∀ i ∈ s.rightSlots, o.level ≤ tier i) ∧
    (∀ i ∈ s.compensationSlots, o.level ≤ tier i)) ∧
  (∀ i ∈ o.current.leftSlots, o.level ≤ tier i) ∧
  (∀ i ∈ o.current.rightSlots, o.level ≤ tier i)


theorem MovingSlotData.occurrence_bounds {σ : Type*} (tier : σ → ℕ) {n : ℕ}
    (T : MovingSlotData σ n) (hT : T.Levels tier) :
    ∀ o ∈ T.occurrences, 0 < o.level ∧ o.level + o.path.length ≤ n ∧ o.AvoidsBelow tier := by
  induction T with
  | leaf s regular => simp [occurrences]
  | @node n s CL CR u left right ihL ihR =>
    intro o ho
    rcases List.mem_cons.mp ho with ho | ho
    · subst o
      refine ⟨by change 0 < n + 1; omega, by change n + 1 + 0 ≤ n + 1; omega, ?_⟩
      exact ⟨by simp, hT.1, hT.2.1⟩
    · have hl := ihL hT.2.2.2.1
      have hr := ihR hT.2.2.2.2
      rcases List.mem_append.mp ho with ho | ho
      · obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
        obtain ⟨hp, hlen, ha, hb, hc⟩ := hl o' ho'
        refine ⟨hp, ?_, ?_, hb, hc⟩
        · simpa only [MovingSlotOccurrence.extend, List.length_append, List.length_singleton] using
            (show o'.level + (o'.path.length + 1) ≤ n + 1 by omega)
        · intro t ht
          rcases List.mem_append.mp ht with ht | ht
          · exact ha t ht
          · have he := List.mem_singleton.mp ht
            subst t
            refine ⟨?_, ?_, ?_⟩
            · intro i hi
              exact (show o'.level ≤ n + 1 by omega).trans (hT.1 i hi)
            · intro i hi
              exact (show o'.level ≤ n + 1 by omega).trans (hT.2.1 i hi)
            · intro i hi
              change o'.level ≤ tier i
              rw [hT.2.2.1 i hi]
              omega
      · obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
        obtain ⟨hp, hlen, ha, hb, hc⟩ := hr o' ho'
        refine ⟨hp, ?_, ?_, hb, hc⟩
        · simpa only [MovingSlotOccurrence.extend, List.length_append, List.length_singleton] using
            (show o'.level + (o'.path.length + 1) ≤ n + 1 by omega)
        · intro t ht
          rcases List.mem_append.mp ht with ht | ht
          · exact ha t ht
          · have he := List.mem_singleton.mp ht
            subst t
            refine ⟨?_, ?_, ?_⟩
            · intro i hi
              exact (show o'.level ≤ n + 1 by omega).trans (hT.1 i hi)
            · intro i hi
              exact (show o'.level ≤ n + 1 by omega).trans (hT.2.1 i hi)
            · intro i hi
              change o'.level ≤ tier i
              rw [hT.2.2.1 i hi]
              omega

theorem MovingSlotOccurrence.absent_of_level {σ : Type*} (tier : σ → ℕ)
    (o : MovingSlotOccurrence σ) (ho : o.AvoidsBelow tier) (i : σ) (hi : tier i < o.level) :
    (∀ s ∈ o.path, i ∉ s.leftSlots ∧ i ∉ s.rightSlots ∧ i ∉ s.compensationSlots) ∧
      i ∉ o.current.leftSlots ∧ i ∉ o.current.rightSlots := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    exact ⟨fun h => (not_le.mpr hi) ((ho.1 s hs).1 i h),
      fun h => (not_le.mpr hi) ((ho.1 s hs).2.1 i h),
      fun h => (not_le.mpr hi) ((ho.1 s hs).2.2 i h)⟩
  · exact fun h => (not_le.mpr hi) (ho.2.1 i h)
  · exact fun h => (not_le.mpr hi) (ho.2.2 i h)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/RangedWordPairBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical

theorem rangedWordTransfer_pair_dyadic_bound {J σ : Type*} [Fintype J] {n : ℕ}
    (template template' : WordTransferTemplate σ n)
    (D D' : WordRangeDecoration σ n) (t t' : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (hn' : NonzeroInternalFrequencies n t')
    (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B) (hwords' : template'.WordsBounded B)
    (hD : D.WordsBounded B) (hD' : D'.WordsBounded B)
    (hz : ∀ s ∈ allFrequencyList n t, s ≠ 0) (hz' : ∀ s ∈ allFrequencyList n t', s ≠ 0)
    (f f' : WordFourierParameters n)
    (χ : (Bool ⊕ J) → ∀ p : ℕ, DirichletCharacter ℂ p)
    (graph : (Bool ⊕ J) → (Bool ⊕ J) → ℤ)
    (unary : (Bool ⊕ J) → ℕ → ℂ) (outside : J → ℕ)
    (hunary : ∀ i x, ‖unary i x‖ ≤ 1)
    (hself : graph (.inl true) (.inl true) = 0 ∧ graph (.inl false) (.inl false) = 0)
    (hreverse : graph (.inl false) (.inl true) = 0)
    (P Q : Finset ℕ) (hprime : ∀ q ∈ Q, q.Prime)
    (hnonprincipal : ∀ q ∈ Q, χ (.inl true) q ^ graph (.inl true) (.inl false) ≠ 1)
    (A E : ℕ) (hA : 0 < A)
    (hMA : wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B ≤ A)
    (hsmall : ∀ q ∈ Q, ∀ s ∈ allFrequencyList n t, s.natAbs < q)
    (hsmall' : ∀ q ∈ Q, ∀ s ∈ allFrequencyList n t', s.natAbs < q)
    (hlow : ∀ p ∈ P, 2 * A ≤ p) (hhigh : ∀ p ∈ P, p ≤ E)
    (b : ℝ) (hb : 0 < b) (hbQ : ∀ q ∈ Q, b ≤ (q : ℝ))
    (hPmass : 0 < ∑ p ∈ P, (p : ℝ)⁻¹) (hQmass : 0 < ∑ q ∈ Q, (q : ℝ)⁻¹)
    (fixed : Q → σ → ℤ) (coord : σ) (Bq : ℕ) (hBq : ∀ q : Q, (q : ℕ) ≤ Bq) :
    let M := wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B
    let R := (3 * 2 ^ n + 3 * (2 ^ n - 1) + 2 * (D.count + D'.count)) * B ^ (n + 1)
    let C := f.budget template t hn * f'.budget template' t' hn'
    ‖∑ p : P, (primeSubsetPrior P P p : ℂ) *
      ∑ q : Q, (primeSubsetPrior Q Q q : ℂ) *
        (finiteEdgeWeight (dirichletGraphEdge χ graph) unary
          (twoVertexLabels outside (q : ℕ) (p : ℕ)) *
          (f.rangedCoefficient D template t hn (Function.update (fixed q) coord (p : ℕ)) *
            conj (f'.rangedCoefficient D' template' t' hn' (Function.update (fixed q) coord (p : ℕ)))))‖ ^ 2 ≤
      ((Nat.log 2 E + 1 : ℕ) : ℝ) * (∑ p ∈ P, (p : ℝ)⁻¹)⁻¹ *
        (((∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ * b⁻¹) * (2 * C ^ 2) +
          (M : ℝ) * ((3 ^ (2 * (R + R)) : ℕ) * (2 * (A : ℝ)⁻¹ * C ^ 2)) * (Bq : ℝ) ^ 2) := by
  let M := wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B
  let R := (3 * 2 ^ n + 3 * (2 ^ n - 1) + 2 * (D.count + D'.count)) * B ^ (n + 1)
  let G := template.guardAt t hn
  let G' := template'.guardAt t' hn'
  have hMpos : 0 < M := Nat.mul_pos (wordTransferFullPeriod_pos n t B hz)
    (wordTransferFullPeriod_pos n t' B hz')
  let : NeZero M := ⟨Nat.ne_of_gt hMpos⟩
  have hM (q : Q) : M.Coprime (q : ℕ) := by
    exact ((prime_coprime_wordTransferFullPeriod n t B q (hprime q q.property)
      (fun s hs => ⟨Int.natAbs_pos.mpr (hz s hs), hsmall q q.property s hs⟩)).mul_right
      (prime_coprime_wordTransferFullPeriod n t' B q (hprime q q.property)
        (fun s hs => ⟨Int.natAbs_pos.mpr (hz' s hs), hsmall' q q.property s hs⟩))).symm
  have hden (i : Fin ((2 ^ n - 1 + (2 ^ n - 1)) + (2 ^ n - 1 + (2 ^ n - 1)))) :
      Fin.append (wordGuardDenominators G) (wordGuardDenominators G') i ≠ 0 := by
    exact Fin.addCases (fun j => by simpa only [Fin.append_left] using template.guardAt_denominators_ne_zero t hn j)
      (fun j => by simpa only [Fin.append_right] using template'.guardAt_denominators_ne_zero t' hn' j) i
  have hdiv (i : Fin ((2 ^ n - 1 + (2 ^ n - 1)) + (2 ^ n - 1 + (2 ^ n - 1)))) :
      Fin.append (wordGuardDenominators G) (wordGuardDenominators G') i *
        ((Fin.append (wordGuardModuli G) (wordGuardModuli G') i : ℕ) : ℤ) ∣ (M : ℤ) := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left, M, Nat.cast_mul] using
        (template.guardAt_full_period t hn B hB hwords j).trans (dvd_mul_right _ _)
    · simpa only [Fin.append_right, M, Nat.cast_mul] using
        (template'.guardAt_full_period t' hn' B hB hwords' j).trans (dvd_mul_left _ _)
  simp_rw [f.rangedCoefficient_local D template t hn, f'.rangedCoefficient_local D' template' t' hn']
  simp_rw [← guardedHistoryAmplitude_pair]
  apply dyadic_guarded_graph_bound χ graph unary outside hunary hself hreverse P Q hprime
    hnonprincipal A E M hA hMA hM hlow hhigh b hb hbQ hPmass hQmass
  · exact fun _ => hden
  · exact fun _ => hdiv
  · exact mul_nonneg (f.budget_nonneg template t hn) (f'.budget_nonneg template' t' hn')
  · intro q
    rw [pairedPolynomialFactors_budget, f.factors_budget, f'.factors_budget]
  · intro q
    rw [polynomialWeightComplexity_pair]
    have hleft := f.ranged_complexity_bound D template t hn (fixed q) coord B hB hwords hD
    have hright := f'.ranged_complexity_bound D' template' t' hn' (fixed q) coord B hB hwords' hD'
    apply Nat.add_le_add
    · apply hleft.trans
      apply Nat.mul_le_mul_right
      omega
    · apply hright.trans
      apply Nat.mul_le_mul_right
      omega

  · exact hBq

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/RangedExpandedWordPairBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators ComplexConjugate Classical

noncomputable def rangedWordTransferPairBound {σ : Type*} {n : ℕ}
    (template template' : WordTransferTemplate σ n)
    (D D' : WordRangeDecoration σ n) (t t' : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (hn' : NonzeroInternalFrequencies n t')
    (B : ℕ) (f f' : WordFourierParameters n) (A E : ℕ)
    (P Q : Finset ℕ) (b : ℝ) (Bq : ℕ) : ℝ :=
  let M := wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B
  let R := (3 * 2 ^ n + 3 * (2 ^ n - 1) + 2 * (D.count + D'.count)) * B ^ (n + 1)
  let C := f.budget template t hn * f'.budget template' t' hn'
  ((Nat.log 2 E + 1 : ℕ) : ℝ) * (∑ p ∈ P, (p : ℝ)⁻¹)⁻¹ *
    (((∑ q ∈ Q, (q : ℝ)⁻¹)⁻¹ * b⁻¹) * (2 * C ^ 2) +
      (M : ℝ) * ((3 ^ (2 * (R + R)) : ℕ) * (2 * (A : ℝ)⁻¹ * C ^ 2)) * (Bq : ℝ) ^ 2)

theorem selected_ranged_expanded_word_pair_bound {V : Type*} [Fintype V]
    (a b : V) (hab : a ≠ b) {n : ℕ}
    (template template' : WordTransferTemplate (ExpandedScheduledVariable V n) n)
    (D D' : WordRangeDecoration (ExpandedScheduledVariable V n) n) (t t' : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (hn' : NonzeroInternalFrequencies n t')
    (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B) (hwords' : template'.WordsBounded B)
    (hD : D.WordsBounded B) (hD' : D'.WordsBounded B)
    (hz : ∀ s ∈ allFrequencyList n t, s ≠ 0) (hz' : ∀ s ∈ allFrequencyList n t', s ≠ 0)
    (f f' : WordFourierParameters n)
    (χ : V → ∀ p : ℕ, DirichletCharacter ℂ p) (graph : V → V → ℤ)
    (unary : V → ℕ → ℂ) (hunary : ∀ i x, ‖unary i x‖ ≤ 1)
    (hself : graph a a = 0 ∧ graph b b = 0) (hreverse : graph b a = 0)
    (P Q : Finset ℕ) (hprime : ∀ q ∈ Q, q.Prime)
    (hnonprincipal : ∀ q ∈ Q, χ a q ^ graph a b ≠ 1)
    (A E : ℕ) (hA : 0 < A)
    (hMA : wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B ≤ A)
    (hsmall : ∀ q ∈ Q, ∀ s ∈ allFrequencyList n t, s.natAbs < q)
    (hsmall' : ∀ q ∈ Q, ∀ s ∈ allFrequencyList n t', s.natAbs < q)
    (hlow : ∀ p ∈ P, 2 * A ≤ p) (hhigh : ∀ p ∈ P, p ≤ E)
    (lower : ℝ) (hlower : 0 < lower) (hlowerQ : ∀ q ∈ Q, lower ≤ (q : ℝ))
    (hPmass : 0 < ∑ p ∈ P, (p : ℝ)⁻¹) (hQmass : 0 < ∑ q ∈ Q, (q : ℝ)⁻¹)
    (Bq : ℕ) (hBq : ∀ q : Q, (q : ℕ) ≤ Bq) (outside : OtherVertices a b → ℕ) :
    ‖∑ p : P, (primeSubsetPrior P P p : ℂ) *
      ∑ q : Q, (primeSubsetPrior Q Q q : ℂ) *
        (let x := twoCoordinateAssignment a b hab outside (q : ℕ) (p : ℕ)
         finiteEdgeWeight (dirichletGraphEdge χ graph) unary x *
           (f.rangedCoefficient D template t hn (expandedPrimeValues n (fun i => (x i : ℤ))) *
             conj (f'.rangedCoefficient D' template' t' hn' (expandedPrimeValues n (fun i => (x i : ℤ))))))‖ ^ 2 ≤
      rangedWordTransferPairBound template template' D D' t t' hn hn' B f f' A E P Q lower Bq := by
  let e := twoVertexEquiv a b hab
  let fixed (q : Q) := expandedPrimeValues n
    (twoCoordinateAssignment a b hab (fun i => (outside i : ℤ)) (q : ℕ) 0)
  have hh := rangedWordTransfer_pair_dyadic_bound template template' D D' t t' hn hn' B hB hwords hwords'
    hD hD' hz hz' f f' (fun i => χ (e i)) (fun i j => graph (e i) (e j))
    (fun i => unary (e i)) outside (fun i x => hunary (e i) x) hself hreverse
    P Q hprime hnonprincipal A E hA hMA hsmall hsmall' hlow hhigh lower hlower hlowerQ
    hPmass hQmass fixed (.inl b) Bq hBq
  simp_rw [finiteEdgeWeight_twoCoordinate_reindex a b hab,
    expandedPrimeValues_twoCoordinate a b hab n]
  exact hh


theorem ranged_expanded_word_pair_original_bound {V : Type*} [Fintype V]
    (a b : V) (hab : a ≠ b) {n : ℕ}
    (template template' : WordTransferTemplate (ExpandedScheduledVariable V n) n)
    (D D' : WordRangeDecoration (ExpandedScheduledVariable V n) n) (t t' : FrequencyTree ℤ n)
    (hn : NonzeroInternalFrequencies n t) (hn' : NonzeroInternalFrequencies n t')
    (B : ℕ) (hB : 1 ≤ B) (hwords : template.WordsBounded B) (hwords' : template'.WordsBounded B)
    (hD : D.WordsBounded B) (hD' : D'.WordsBounded B)
    (hz : ∀ s ∈ allFrequencyList n t, s ≠ 0) (hz' : ∀ s ∈ allFrequencyList n t', s ≠ 0)
    (f f' : WordFourierParameters n)
    (χ : V → ∀ p : ℕ, DirichletCharacter ℂ p) (graph : V → V → ℤ)
    (unary : V → ℕ → ℂ) (hunary : ∀ i x, ‖unary i x‖ ≤ 1)
    (hself : graph a a = 0 ∧ graph b b = 0) (hreverse : graph b a = 0)
    (P : Finset ℕ) (Q : V → Finset ℕ) (hQP : ∀ i, Q i ⊆ P)
    (hQmass : ∀ i, 0 < ∑ q ∈ Q i, (q : ℝ)⁻¹)
    (hprime : ∀ q ∈ Q a, q.Prime)
    (hnonprincipal : ∀ q ∈ Q a, χ a q ^ graph a b ≠ 1)
    (A E : ℕ) (hA : 0 < A)
    (hMA : wordTransferFullPeriod n t B * wordTransferFullPeriod n t' B ≤ A)
    (hsmall : ∀ q ∈ Q a, ∀ s ∈ allFrequencyList n t, s.natAbs < q)
    (hsmall' : ∀ q ∈ Q a, ∀ s ∈ allFrequencyList n t', s.natAbs < q)
    (hlow : ∀ p ∈ Q b, 2 * A ≤ p) (hhigh : ∀ p ∈ Q b, p ≤ E)
    (lower : ℝ) (hlower : 0 < lower) (hlowerQ : ∀ q ∈ Q a, lower ≤ (q : ℝ))
    (Bq : ℕ) (hBq : ∀ q : Q a, (q : ℕ) ≤ Bq)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hnum : rangedWordTransferPairBound template template' D D' t t' hn hn' B f f' A E (Q b) (Q a) lower Bq ≤ δ ^ 2) :
    ‖∑ x : V → P, ((∏ i, primeSubsetPrior P (Q i) (x i) : ℝ) : ℂ) *
      (finiteEdgeWeight (dirichletGraphEdge χ graph) unary (fun i => (x i : ℕ)) *
        (f.rangedCoefficient D template t hn (expandedPrimeValues n (fun i => (x i : ℤ))) *
          conj (f'.rangedCoefficient D' template' t' hn' (expandedPrimeValues n (fun i => (x i : ℤ))))))‖ ≤ δ := by
  apply original_harmonic_pair_bound a b hab P Q hQP (fun i => (hQmass i).ne')
    (fun x => finiteEdgeWeight (dirichletGraphEdge χ graph) unary x *
      (f.rangedCoefficient D template t hn (expandedPrimeValues n (fun i => (x i : ℤ))) *
        conj (f'.rangedCoefficient D' template' t' hn' (expandedPrimeValues n (fun i => (x i : ℤ)))))) δ hδ
  intro outside
  have hs := selected_ranged_expanded_word_pair_bound a b hab template template' D D' t t' hn hn' B hB
    hwords hwords' hD hD' hz hz' f f' χ graph unary hunary hself hreverse (Q b) (Q a) hprime
    hnonprincipal A E hA hMA hsmall hsmall' hlow hhigh lower hlower hlowerQ
    (hQmass b) (hQmass a) Bq hBq (fun i => (outside i : ℕ))
  exact (sq_le_sq₀ (norm_nonneg _) hδ).mp (hs.trans hnum)

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/ReconstructedCoprimalityBound.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann

open scoped BigOperators Classical

theorem reconstructed_coprimality_bound
    {A I : Type*} [Fintype A] [Nonempty A] [Fintype I] {n : ℕ}
    (prime : A → ℕ) (hpInj : Function.Injective prime) (hprime : ∀ a, (prime a).Prime)
    (F : I → HistoryFormula (Fin (n + 1))) (coord : I → Fin (n + 1))
    (y : I → (Fin (n + 1) → A) → ℤ)
    (μ : Fin (n + 1) → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (hmass : ∀ i, ∑ a, μ i a = 1)
    (α V R : ℝ) (β : I → ℝ) (hα : 0 ≤ α) (hβ : ∀ j, 0 ≤ β j)
    (hV : 0 < V) (hR : 3 ≤ R)
    (hmax : ∀ i a, μ i a ≤ α) (hpmax : ∀ j a, μ (coord j) a ≤ β j)
    (hlower : ∀ a, V ≤ Real.log (prime a : ℝ)) (hupper : ∀ a, (prime a : ℝ) ≤ R)
    (hinputs : ∀ j, (F j).InputsBounded R)
    (W : (Fin (n + 1) → A) → ℂ) (B δ : ℝ)
    (hB : 0 ≤ B) (hδ : 0 ≤ δ) (hW : ∀ x, ‖W x‖ ≤ B)
    (hvalid : ∀ x, W x ≠ 0 → ∀ j,
      (F j).value (fun i => (prime (x i) : ℚ)) = y j x ∧
      ¬prime (x (coord j)) ∣ (F j).cleared.denominator.natAbs)
    (hcancel : ‖∑ x, (productPrior μ x : ℂ) * W x‖ ≤ δ) :
    ‖∑ x, (productPrior μ x : ℂ) *
      (if ∀ j, (prime (x (coord j))).Coprime (y j x).natAbs then W x else 0)‖ ≤
      δ + B * ∑ j, ((F j).cost : ℝ) * (α + Real.log R / V * β j) := by
  by_cases hz : ∀ j, zeroHistoryVariable (coord j) (F j).cleared.numerator ≠ 0
  · have hgate (x : Fin (n + 1) → A) :
        (if ∀ j, (prime (x (coord j))).Coprime (y j x).natAbs then W x else 0) =
        (if ∀ j, ¬prime (x (coord j)) ∣
          (integerTestValue (fun a => (prime a : ℤ)) (F j).cleared.numerator x).natAbs
          then W x else 0) := by
      by_cases hw : W x = 0
      · simp only [hw, ite_self]
      · have hi (j : I) := (F j).cleared.prime_coprime_integer_value
          (fun i => (prime (x i) : ℤ)) (prime (x (coord j))) (hprime _)
          (hvalid x hw j).2 (y j x) (by
            simpa only [HistoryFormula.value, Int.cast_natCast] using (hvalid x hw j).1)
        have hg : (∀ j, (prime (x (coord j))).Coprime (y j x).natAbs) ↔
            (∀ j, ¬prime (x (coord j)) ∣
              (integerTestValue (fun a => (prime a : ℤ)) (F j).cleared.numerator x).natAbs) :=
          forall_congr' hi
        simp only [hg]
    simp_rw [hgate]
    let S := ∑ x, (productPrior μ x : ℂ) * W x
    have he := formula_coprimality_removal prime hpInj hprime F coord hz μ hμ hmass
      α V R β hα hβ hV hR hmax hpmax hlower hupper hinputs W B hB hW
    calc
      _ = ‖((∑ x, (productPrior μ x : ℂ) *
            (if ∀ j, ¬prime (x (coord j)) ∣
              (integerTestValue (fun a => (prime a : ℤ)) (F j).cleared.numerator x).natAbs
              then W x else 0)) - S) + S‖ := by rw [sub_add_cancel]
      _ ≤ ‖(∑ x, (productPrior μ x : ℂ) *
            (if ∀ j, ¬prime (x (coord j)) ∣
              (integerTestValue (fun a => (prime a : ℤ)) (F j).cleared.numerator x).natAbs
              then W x else 0)) - S‖ + ‖S‖ := norm_add_le _ _
      _ ≤ B * ∑ j, ((F j).cost : ℝ) * (α + Real.log R / V * β j) + δ :=
        (add_le_add) he hcancel
      _ = _ := add_comm _ _
  · obtain ⟨j, hj⟩ := not_forall.mp hz
    have hj0 : zeroHistoryVariable (coord j) (F j).cleared.numerator = 0 :=
      Classical.not_not.mp hj
    have hzero (x : Fin (n + 1) → A) :
        (if ∀ k, (prime (x (coord k))).Coprime (y k x).natAbs then W x else 0) = 0 := by
      split_ifs with hg
      · by_contra hw
        have hn := zero_cleared_history_support (F j).cleared.numerator (coord j) hj0
          (fun i => (prime (x i) : ℤ)) (prime (x (coord j))) (hprime _) rfl
          (F j).cleared.denominator (y j x)
          ((F j).cleared.integer_value_cleared _ _ (by
            simpa only [HistoryFormula.value, Int.cast_natCast] using (hvalid x hw j).1))
          (hvalid x hw j).2
        exact hn (hg j)
      · rfl
    simp_rw [hzero, mul_zero]
    rw [Finset.sum_const_zero, norm_zero]
    have hlog : 0 ≤ Real.log R := Real.log_nonneg (by linarith)
    exact add_nonneg hδ (mul_nonneg hB (Finset.sum_nonneg fun j _ =>
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg hα
        (mul_nonneg (div_nonneg hlog hV.le) (hβ j)))))

end Ostmann

end OAI

end

section
/-
Adapted from https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Ostmann/Arithmetic/MovingGiantSamples.lean
Apache License 2.0.
-/

namespace OAI


namespace Ostmann
open scoped BigOperators

inductive MovingGiantSamples : ℕ → Type
  | leaf : MovingGiantSamples 0
  | node {n : ℕ} (samples : TreeLeafTuple (Fin 4 → ℕ) n)
      (left right : MovingGiantSamples n) : MovingGiantSamples (n + 1)

def compensationLeafProducts : (n : ℕ) →
    TreeLeafTuple (Fin 4 → ℕ) n → TreeLeafTuple ℕ n
  | 0, x => (∏ i : Fin 4, (show Fin 4 → ℕ from x) i : ℕ)
  | n + 1, x => (compensationLeafProducts n x.1, compensationLeafProducts n x.2)

def multiplySmallLeaves : (n : ℕ) →
    TreeLeafTuple ℕ n → TreeLeafTuple ℕ n → TreeLeafTuple ℕ n
  | 0, x, y => (show ℕ from x) * (show ℕ from y)
  | n + 1, x, y => (multiplySmallLeaves n x.1 y.1, multiplySmallLeaves n x.2 y.2)

theorem multiplySmallLeaves_product (n : ℕ) (x y : TreeLeafTuple ℕ n) :
    treeLeafProduct n (multiplySmallLeaves n x y) = treeLeafProduct n x * treeLeafProduct n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [multiplySmallLeaves, treeLeafProduct, ih]
    ring

def MovingGiantTree.castConstant {n C D : ℕ} (h : C = D)
    (T : MovingGiantTree n C) : MovingGiantTree n D := h ▸ T

@[simp] theorem MovingGiantTree.castConstant_frequency {n C D : ℕ} (h : C = D)
    (T : MovingGiantTree n C) : (T.castConstant h).frequency = T.frequency := by
  subst D
  rfl

@[simp] theorem MovingGiantTree.castConstant_units {n C D : ℕ} (h : C = D)
    (T : MovingGiantTree n C) (q : ℕ) : (T.castConstant h).UnitsAt q ↔ T.UnitsAt q := by
  subst D
  rfl


def buildMovingGiantTree : (n : ℕ) → (t : FrequencyTree ℤ n) →
    (small : TreeLeafTuple ℕ n) → MovingGiantSamples n →
      MovingGiantTree n (treeLeafProduct n small)
  | 0, t, small, .leaf => .leaf (frequencyRoot 0 t) (treeLeafProduct 0 small)
  | n + 1, t, small, .node samples left right =>
      let u := compensationLeafProducts n samples
      let L := buildMovingGiantTree n t.2.1 (multiplySmallLeaves n u small.1) left
      let R := buildMovingGiantTree n t.2.2 (multiplySmallLeaves n u small.2) right
      .node t.1 (treeLeafProduct n small.1) (treeLeafProduct n small.2) (treeLeafProduct n u)
        (L.castConstant (multiplySmallLeaves_product n u small.1))
        (R.castConstant (multiplySmallLeaves_product n u small.2))

theorem buildMovingGiantTree_frequency (n : ℕ) (t : FrequencyTree ℤ n)
    (small : TreeLeafTuple ℕ n) (samples : MovingGiantSamples n) :
    (buildMovingGiantTree n t small samples).frequency = frequencyRoot n t := by
  cases samples <;> rfl

def movingGiantFrequencyUnits (q : ℕ) : (n : ℕ) → FrequencyTree ℤ n → Prop
  | 0, t => ((frequencyRoot 0 t : ℤ) : ZMod q) ≠ 0
  | n + 1, t => (t.1 : ZMod q) ≠ 0 ∧
      movingGiantFrequencyUnits q n t.2.1 ∧ movingGiantFrequencyUnits q n t.2.2

def MovingGiantSamples.UnitsAt (q : ℕ) : {n : ℕ} → MovingGiantSamples n → Prop
  | _, .leaf => True
  | n + 1, .node samples left right =>
      ((treeLeafProduct n (compensationLeafProducts n samples) : ℕ) : ZMod q) ≠ 0 ∧
      left.UnitsAt q ∧ right.UnitsAt q


theorem buildMovingGiantTree_units {q n : ℕ} [Fact q.Prime] (t : FrequencyTree ℤ n)
    (small : TreeLeafTuple ℕ n) (samples : MovingGiantSamples n)
    (hfreq : movingGiantFrequencyUnits q n t)
    (hsmall : ((treeLeafProduct n small : ℕ) : ZMod q) ≠ 0)
    (hsamples : samples.UnitsAt q) :
    (buildMovingGiantTree n t small samples).UnitsAt q := by
  induction samples with
  | leaf => exact ⟨hfreq, hsmall⟩
  | @node n samples left right ihL ihR =>
    have hparts : ((treeLeafProduct n small.1 : ℕ) : ZMod q) ≠ 0 ∧
        ((treeLeafProduct n small.2 : ℕ) : ZMod q) ≠ 0 := by
      simpa only [treeLeafProduct, Nat.cast_mul, mul_ne_zero_iff] using hsmall
    refine ⟨hfreq.1, hparts.1, hparts.2, hsamples.1, ?_, ?_⟩
    · rw [MovingGiantTree.castConstant_units]
      apply ihL _ _ hfreq.2.1 _ hsamples.2.1
      rw [multiplySmallLeaves_product, Nat.cast_mul]
      exact mul_ne_zero hsamples.1 hparts.1
    · rw [MovingGiantTree.castConstant_units]
      apply ihR _ _ hfreq.2.2 _ hsamples.2.2
      rw [multiplySmallLeaves_product, Nat.cast_mul]
      exact mul_ne_zero hsamples.1 hparts.2

theorem movingGiantFrequencyUnits_of_bounds {q n : ℕ} [Fact q.Prime]
    (t : FrequencyTree ℤ n)
    (h : ∀ s ∈ allFrequencyList n t, s ≠ 0 ∧ s.natAbs < q) :
    movingGiantFrequencyUnits q n t := by
  induction n with
  | zero =>
    have hs := h (frequencyRoot 0 t) (by simp [allFrequencyList, frequencyRoot])
    exact spectator_frequency_ne_zero _ hs.1 hs.2
  | succ n ih =>
    refine ⟨spectator_frequency_ne_zero _ (h t.1 (by simp [allFrequencyList])).1
      (h t.1 (by simp [allFrequencyList])).2, ?_, ?_⟩
    · apply ih t.2.1
      intro s hs
      exact h s (List.mem_cons_of_mem _ (List.mem_append_left _ hs))
    · apply ih t.2.2
      intro s hs
      exact h s (List.mem_cons_of_mem _ (List.mem_append_right _ hs))

def MovingGiantSamples.sampleCount : {n : ℕ} → MovingGiantSamples n → ℕ
  | _, .leaf => 0
  | n + 1, .node _ left right => 4 * 2 ^ n + left.sampleCount + right.sampleCount

theorem MovingGiantSamples.sampleCount_eq {n : ℕ} (samples : MovingGiantSamples n) :
    samples.sampleCount = 2 * n * 2 ^ n := by
  induction samples with
  | leaf => rfl
  | @node n samples left right ihL ihR =>
    simp only [sampleCount, ihL, ihR, pow_succ]
    ring

end Ostmann

end OAI

end
