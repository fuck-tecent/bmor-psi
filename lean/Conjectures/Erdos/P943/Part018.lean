import Conjectures.Erdos.P943.Part017

-- Arithmetic work from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Adapted to 4.36.0, using parts of the port at goldbach-proofs 4c30c74f242f249bc362662202547678ec81e5d3.
-- Short intervals application by Peilin Liu with OpenAI Codex.
-- Apache License, Version 2.0. Full sources and credits appear in P943.

-- From the 4.36.0 mathematical port, Part061Transfer.
section
/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.ABC.Decoder.Orbit
section

/-!
# Normal-form space interface for packets

The coordinates before translation are the variables indexed by `Slot`,
including `centerVar`. For each unitriangular group element require a
translated generic point, subject to triangularity and degree bounds.
Additionally require

* access to the central coordinates after undoing a mask;
* paths for elementary moves, with change of increment preserving
  through-weight jet equalities.

See “Central translations and elementary moves”, the degree calculation in
“Decoding with unrestricted factors”, and “Lowering the degree on an
elementary line”. We anchor each path at a prescribed integer rather than
appealing separately to independence from a choice of lift.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open MvPolynomial OAI.NumberTheory.ABC.Witt

/-  Central vector of the generic point. -/
def centerVar (p s : ℕ) [NeZero s] :
    W p s (MvPolynomial (Slot s) (ZMod p)) :=
  W.mk fun j => X (Slot.central j)

/-  Family of polynomial shifts to be realized by unitriangular action. -/
structure Orbit (p s : ℕ) [Fact p.Prime] [NeZero s] where
  /-  Point obtained by translating generic normal coordinates. -/
  point : G s ℤ → Slot s → MvPolynomial (Slot s) (ZMod p)
  deg g v : Deg (carnot p) (carnot p v) (point g v)
  /-  Translation unitriangular wrt Carnot weight. -/
  tri g (n m : Slot s →₀ ℕ) :
    Finsupp.weight (carnot p) n ≤ Finsupp.weight (carnot p) m →
      coeff m (aeval (point g) (monomial n (1 : ZMod p))) = if n = m then 1 else 0
  /-  Reading the center after undoing a mask. -/
  center (g : G s ℤ) : ∃ θ : W p s (MvPolynomial (Slot s) (ZMod p)),
    WDeg (carnot p) s θ ∧ ∀ y : ℤ,
      W.map (aeval (point (g * central s y))) θ = y + centerVar p s
  /-  Path anchored at parameter `t`, controlled locally about each parameter `x`. -/
  line (g : G s ℤ) (i : Fin s) (t : ℤ) :
    ∃ path : Slot s → MvPolynomial (Option (Slot s)) (ZMod p),
      (∀ v, Deg (fun j => Option.elim j 1 (carnot p)) (carnot p v) (path v)) ∧
      (∀ v, aeval (fun j => Option.elim j (C (t : ZMod p)) X) (path v) =
        point (g * simple i t) v) ∧
      ∀ x : ℤ, ∃ change : Slot s → MvPolynomial (Option (Slot s)) (ZMod p),
        (∀ v, Low (fun j => Option.elim j 1 (smallWt p)) (smallWt p v) (change v)) ∧
        ∀ v, aeval (fun j => Option.elim j (C (x : ZMod p) + X none)
          (fun u => X (some u))) (path v) =
            aeval change (point (g * simple i x) v)

/-  Interface existence. -/
def OrbitStatement : Prop :=
  ∀ (p s : ℕ) [Fact p.Prime] [NeZero s], Nonempty (Orbit p s)

end OAI.NumberTheory.ABC.Decoder

end
end
end

-- OAI.NumberTheory.ABC.Decoder.PacketOption
section

section

namespace OAI.NumberTheory.ABC.Decoder

open MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-
The proof of `optionEquivRight_monomial` adapts `optionEquivLeft_monomial`
from Mathlib.Algebra.MvPolynomial.Equiv to the right-hand equivalence.
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Johan Commelin, Mario Carneiro, Elias Judin
-/
theorem optionEquivRight_monomial (m : Option σ →₀ ℕ) (a : R) :
    optionEquivRight R σ (monomial m a) =
      monomial m.some (Polynomial.monomial (m none) a) := by
  rw [optionEquivRight_apply, aeval_monomial, Finsupp.prod_option_index]
  · rw [monomial_eq, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Option.elim_none, Option.elim_some, MvPolynomial.algebraMap_apply, Polynomial.algebraMap_eq,
      map_mul, map_pow, mul_assoc]
  · simp
  · intros; rw [pow_add]

theorem optionEquivRight_coeff_coeff (f : MvPolynomial (Option σ) R)
    (m : σ →₀ ℕ) (n : ℕ) :
    ((optionEquivRight R σ f).coeff m).coeff n = f.coeff (Finsupp.optionElim n m) := by
  classical
  refine Eq.trans ?_ (optionEquivLeft_coeff_coeff R f n m)
  induction f using MvPolynomial.induction_on' with
  | monomial j a =>
    rw [optionEquivRight_monomial, optionEquivLeft_monomial]
    by_cases h : j.some = m <;> by_cases h' : j none = n <;>
      simp [coeff_monomial, Polynomial.coeff_monomial, h, h']
  | add f g hf hg =>
    simp only [map_add, MvPolynomial.coeff_add, Polynomial.coeff_add, hf, hg]

theorem optionEquivRight_eval_coeff (f : MvPolynomial (Option σ) R)
    (m : σ →₀ ℕ) (x : R) :
    ((optionEquivRight R σ f).coeff m).eval x =
      (aeval (fun i => Option.elim i (C x) X) f).coeff m := by
  have e : (mapAlgHom (Polynomial.aeval x)).comp (optionEquivRight R σ).toAlgHom =
      aeval (fun i => Option.elim i (C x) X) := by
    apply MvPolynomial.algHom_ext
    rintro (_|i) <;> simp [mapAlgHom_apply]
  simp only [← e, AlgHom.comp_apply, mapAlgHom_apply, MvPolynomial.coeff_map]
  simp

theorem optionEquivRight_taylor_coeff (f : MvPolynomial (Option σ) R)
    (m : σ →₀ ℕ) (x : R) :
    Polynomial.taylor x ((optionEquivRight R σ f).coeff m) =
      (optionEquivRight R σ
        (aeval (fun i => Option.elim i (C x + X none) (fun j => X (some j))) f)).coeff m := by
  have e : (mapAlgHom (Polynomial.taylorAlgHom x)).comp (optionEquivRight R σ).toAlgHom =
      (optionEquivRight R σ).toAlgHom.comp
        (aeval (fun i => Option.elim i (C x + X none) (fun j => X (some j)))) := by
    apply MvPolynomial.algHom_ext
    rintro (_|i) <;> simp [mapAlgHom_apply, add_comm]
  apply_fun fun g => (g f).coeff m at e
  simp only [AlgHom.comp_apply, mapAlgHom_apply, MvPolynomial.coeff_map] at e
  exact e

end OAI.NumberTheory.ABC.Decoder

end
end

-- OAI.NumberTheory.ABC.Decoder.Parameter
section

/-!
# A parameter of weight one

If a polynomial has weight ≤ `d` with the parameter of weight one,
taking the coefficient of a monomial of weight `w` in the other variables
gives parameter degree ≤ any natural-number upper bound on `d-w`. In
particular at or above leading weight `d` it is independent of the
parameter. We give the corresponding criterion for unitriangularity of
a substitution.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open MvPolynomial OAI.NumberTheory.ABC.Witt

variable {σ R : Type*} [CommSemiring R]

theorem weight_option (w : σ → ℝ) (m : σ →₀ ℕ) (n : ℕ) :
    Finsupp.weight (fun i => Option.elim i 1 w) (Finsupp.optionElim n m) =
      n + Finsupp.weight w m := by
  rw [Finsupp.weight_apply, Finsupp.sum_option_index, Finsupp.weight_apply]
  · simp
  · simp
  · intros; exact add_smul _ _ _

variable {w : σ → ℝ} {f : MvPolynomial (Option σ) R}

theorem option_degree_le {d : ℝ} (hf : Deg (fun i => Option.elim i 1 w) d f)
    {m : σ →₀ ℕ} {k : ℕ} (h : d ≤ k + Finsupp.weight w m) :
    ((optionEquivRight R σ f).coeff m).natDegree ≤ k := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [optionEquivRight_coeff_coeff]
  apply hf.coeff_eq_zero
  rw [weight_option]
  refine h.trans_lt ?_
  gcongr

theorem option_degree_coarse {d : ℕ} (hw : ∀ i, 0 ≤ w i)
    (hf : Deg (fun i => Option.elim i 1 w) (d : ℝ) f) (m : σ →₀ ℕ) :
    ((optionEquivRight R σ f).coeff m).natDegree ≤ d :=
  option_degree_le hf (le_add_of_nonneg_right (Witt.weight_nonneg hw m))

theorem option_leading {d : ℝ} (hf : Deg (fun i => Option.elim i 1 w) d f)
    {m : σ →₀ ℕ} (hm : d ≤ Finsupp.weight w m) (x y : R) :
    (aeval (fun i => Option.elim i (C x) X) f).coeff m =
      (aeval (fun i => Option.elim i (C y) X) f).coeff m := by
  have h := option_degree_le hf (k := 0) (m := m) (by simpa)
  rw [← optionEquivRight_eval_coeff, ← optionEquivRight_eval_coeff,
    Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h),
    Polynomial.eval_C, Polynomial.eval_C]

/-  If our substitution has a one-parameter deformation to the identity,
degree-bounded with parameter of weight one, then it interacts with
coefficients like a unitriangular matrix for the weight filtration. -/
theorem option_tri [DecidableEq σ]
    {y : σ → MvPolynomial σ R} (z : σ → MvPolynomial (Option σ) R)
    (hz : ∀ i, Deg (fun j => Option.elim j 1 w) (w i) (z i))
    (h0 : ∀ i, aeval (fun j => Option.elim j (0 : MvPolynomial σ R) X) (z i) = X i)
    (h1 : ∀ i, aeval (fun j => Option.elim j 1 X) (z i) = y i)
    (n m : σ →₀ ℕ) (h : Finsupp.weight w n ≤ Finsupp.weight w m) :
    (aeval y (monomial n (1 : R))).coeff m = if n = m then 1 else 0 := by
  have hf : Deg w (Finsupp.weight w n) (monomial n (1 : R)) := Deg.monomial le_rfl
  have he := option_leading (hf.aeval hz) h 1 0
  simpa only [map_one, map_zero, ← AlgHom.comp_apply, comp_aeval, h1, h0,
    aeval_X_left_apply, coeff_monomial] using he

end OAI.NumberTheory.ABC.Decoder

end
end
end

-- OAI.NumberTheory.ABC.Decoder.OrbitProof
section

/-!
# Polynomial translates of the normal-form cell

We verify `OrbitStatement` using normal forms `N`. Functoriality allows us
to compute polynomial substitutions by specializing group operations.
Weights give the degree estimate as well as application to decoding
at the center (`center`). Two one-parameter arguments give the
other properties:

* `tri`: deform the translating element to the identity along a dilation.
  With the parameter included, we still have bounded Carnot degree.
* `line`: vary the translating element along an elementary line. Anchor it
  at a prescribed integer. Around any other integer the mismatch to a
  standard small step is hidden, so we shift it into the increment by
  conjugation.
-/

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder
namespace NormalForm

open OAI.LinearAlgebra MvPolynomial OAI.NumberTheory.ABC.Witt

variable (p : ℕ) {s : ℕ} [Fact p.Prime]

/-  View an integral matrix over the Witt ring. -/
private def liftZ {R : Type*} [CommRing R] :
    G s ℤ →* G s (W p s R) :=
  Unitriangular.map (Int.castRingHom (W p s R))

section
variable {R S σ : Type*} [CommRing R] [CommRing S]

private theorem entry_liftZ (g : G s ℤ) (r : Root s) :
    (entry (liftZ p g) r : W p s R) = (entry g r : ℤ) := rfl

private theorem liftZ_simple (i : Fin s) (x : ℤ) :
    liftZ p (simple i x) = simple i (x : W p s R) :=
  map_simple (Int.castRingHom (W p s R)) i x

private theorem liftZ_central [NeZero s] (x : ℤ) :
    liftZ p (central s x) = central s (x : W p s R) :=
  map_central s (Int.castRingHom (W p s R)) x

private theorem map_liftZ (f : W p s R →+* W p s S) (g : G s ℤ) :
    Unitriangular.map f (liftZ p g) = liftZ p g := by
  apply entry_ext
  intro r
  rw [entry_map, entry_liftZ, entry_liftZ, map_intCast]

variable {w : σ → ℝ}

private theorem degree_int (z : ℤ) :
    WDeg w 0 (z : W p s (MvPolynomial σ R)) := by
  rw [← map_intCast (W.map (p := p) (s := s) (C (σ := σ) (R := R)))]
  exact WDeg.map_C

private theorem hasDegree_liftZ (g : G s ℤ) :
    HasDegree w (liftZ p g : G s (W p s (MvPolynomial σ R))) := by
  intro r
  rw [entry_liftZ]
  exact (degree_int p _).mono (Nat.cast_nonneg _)

private theorem hasDegree_scaled (g : G s ℤ)
    {z : W p s (MvPolynomial σ R)} (hz : WDeg w 1 z) :
    HasDegree w (Unitriangular.scale z (liftZ p g)) := by
  intro r
  change WDeg _ _ (z ^ r.step * entry (liftZ p g) r)
  rw [entry_liftZ]
  simpa only [mul_one, add_zero] using (hz.pow r.step).mul (degree_int p (entry g r))

end

/-! ## The translates -/

/-  Translate the generic cell point by an integral group element. -/
private def translate (g : G s ℤ) : G s (W p s (MvPolynomial (Slot s) (ZMod p))) :=
  N (liftZ p g * cell p X)

private def point (g : G s ℤ) : Slot s → MvPolynomial (Slot s) (ZMod p) :=
  coords (translate p g)

private theorem hasDegree_translate (g : G s ℤ) :
    HasDegree (carnot p) (translate p g) :=
  ((hasDegree_liftZ p g).mul (hasDegree_cell (fun _ => Deg.X le_rfl))).normal

private theorem aeval_translate {R : Type*} [CommRing R] [Algebra (ZMod p) R]
    (g : G s ℤ) (x : Slot s → R) :
    Unitriangular.map (W.map (aeval (R := ZMod p) x)) (translate p g) =
      N (liftZ p g * cell p x) := by
  simp only [translate, map_N, map_mul, map_liftZ, map_cell, aeval_X]

/-  Undo a mask, then read the center. -/
private theorem center [NeZero s] (g : G s ℤ) :
    ∃ θ : W p s (MvPolynomial (Slot s) (ZMod p)),
      WDeg (carnot p) s θ ∧ ∀ y : ℤ,
        W.map (aeval (point p (g * central s y))) θ = y + centerVar p s := by
  refine ⟨entry (translate p g⁻¹) (Root.top s), ?_, ?_⟩
  · simpa only [Root.step_top] using hasDegree_translate p g⁻¹ (Root.top s)
  intro y
  rw [← entry_map, aeval_translate, point, translate, cell_coords_N, N_mul_N,
    map_inv, map_mul, liftZ_central, mul_assoc, inv_mul_cancel_left,
    ((isL_cell _).central_mul _).N_eq_self, entry_central_mul, ite_eq_left rfl]
  congr 1
  apply W.ext
  intro j
  have hj : j.val < (Root.top s).step := by rw [Root.step_top]; exact j.isLt
  rw [slot_cell, dite_eq_left hj]
  rfl

/-  Deform the translating element by dilation from zero to one. -/
private theorem tri (g : G s ℤ) (n m : Slot s →₀ ℕ) :
    Finsupp.weight (carnot p) n ≤ Finsupp.weight (carnot p) m →
      (aeval (point p g) (monomial n (1 : ZMod p))).coeff m = if n = m then 1 else 0 := by
  apply option_tri (coords (N (Unitriangular.scale (W.teich (X none)) (liftZ p g) *
    cell p (fun v => X (some v)))))
  · apply HasDegree.onSlot
    apply HasDegree.normal
    apply HasDegree.mul
    · exact hasDegree_scaled p g (WDeg.teich (Deg.X le_rfl))
    · exact hasDegree_cell fun _ => Deg.X le_rfl
  · intro v
    simp only [map_coords, map_N, map_mul, Unitriangular.map_scale, W.map_teich, aeval_X,
      Option.elim_none, map_zero, Unitriangular.scale_zero, one_mul,
      map_cell, Option.elim_some, N_cell, coords_cell]
  · intro v
    simp only [map_coords, map_N, map_mul, Unitriangular.map_scale, W.map_teich, aeval_X,
      Option.elim_none, map_one, Unitriangular.scale_one, map_liftZ,
      map_cell, Option.elim_some, point, translate]

/-! ## Lines -/

variable [NeZero s]

/-  A comparison of the points
`g * simple i z` and `g * simple i x`, moving the discrepancy into
an increment. We have a small step `u` from `x` to `z` only at the
level of the base slot. So we factor off the small step with a hidden
remainder. Move the remainder to the far right, conjugating the
increment; there the remainder can be discarded. -/
private theorem exists_change (g : G s ℤ) (i : Fin s) (x : ℤ)
    {σ : Type*} {w : σ → ℝ} (hw : ∀ j, 0 ≤ w j)
    {Δ : G s (W p s (MvPolynomial σ (ZMod p)))} (hΔ : IsSmall w Δ)
    {u z : W p s (MvPolynomial σ (ZMod p))}
    (hu : WLow w 1 u) (hz : W.base z = x + W.base u) :
    ∃ change : Slot s → MvPolynomial σ (ZMod p),
      (∀ v, Low w (smallWt p v) (change v)) ∧
      ∀ v, coords (N (liftZ p g * simple i z * Δ)) v =
        aeval change (point p (g * simple i x) v) := by
  let h := simple i (z - (x + u))
  have hh : IsH h := isH_simple i (by rw [map_sub, map_add, map_intCast, hz, sub_self])
  have hz' : simple i z = simple i (x : W p s _) * simple i u * h := by
    unfold h
    rw [← simple_add, ← simple_add, add_sub_cancel]
  let δ := simple i u * (h * Δ * h⁻¹)
  have hδ : IsSmall w δ := (isSmall_simple i hu).mul (hΔ.conj hw h)
  have he : liftZ p g * simple i z * Δ = liftZ p (g * simple i x) * δ * h := by
    rw [hz', map_mul, liftZ_simple]
    simp only [δ, ← mul_assoc, inv_mul_cancel_right]
  refine ⟨coords (N δ), hδ.normal.onSlot, ?_⟩
  intro v
  rw [he, N_mul_right _ hh, point, map_coords, aeval_translate, cell_coords_N, N_mul_N]

/-  Use the parameter `U` to insert the simple-root entry
`t + teich (U - t)`, anchored exactly at the integer `t`. Thus we
need no separate argument about change of lift at the anchor. -/
private theorem line (g : G s ℤ) (i : Fin s) (t : ℤ) :
    ∃ path : Slot s → MvPolynomial (Option (Slot s)) (ZMod p),
      (∀ v, Deg (fun j => Option.elim j 1 (carnot p)) (carnot p v) (path v)) ∧
      (∀ v, aeval (fun j => Option.elim j (C (t : ZMod p)) X) (path v) =
        point p (g * simple i t) v) ∧
      ∀ x : ℤ, ∃ change : Slot s → MvPolynomial (Option (Slot s)) (ZMod p),
        (∀ v, Low (fun j => Option.elim j 1 (smallWt p)) (smallWt p v) (change v)) ∧
        ∀ v, aeval (fun j => Option.elim j (C (x : ZMod p) + X none)
          (fun u => X (some u))) (path v) =
            aeval change (point p (g * simple i x) v) := by
  let z : W p s (MvPolynomial (Option (Slot s)) (ZMod p)) :=
    (t : W p s _) + W.teich (X none - C (t : ZMod p))
  refine ⟨coords (N (liftZ p g * simple i z *
    cell p (fun v => X (some v)))), ?_, ?_, ?_⟩
  · apply HasDegree.onSlot
    apply HasDegree.normal
    apply HasDegree.mul
    · refine (hasDegree_liftZ p g).mul (hasDegree_simple i ?_)
      exact ((degree_int p t).mono zero_le_one).add
        (WDeg.teich ((Deg.X le_rfl).sub (Deg.C zero_le_one)))
    · exact hasDegree_cell fun _ => Deg.X le_rfl
  · intro v
    simp only [z, map_coords, map_N, map_mul, map_liftZ, map_simple, map_add, map_intCast,
      W.map_teich, map_sub, map_cell, aeval_X, Option.elim_none, Option.elim_some,
      sub_self, map_zero, add_zero, point, translate, liftZ_simple]
  · intro x
    simp only [z, map_coords, map_N, map_mul, map_liftZ, map_simple, map_add, map_intCast,
      W.map_teich, map_sub, map_cell, aeval_X, Option.elim_none, Option.elim_some]
    refine exists_change p g i x (u := W.teich (X none)) ?_ ?_ ?_ ?_
    · rintro (_ | j)
      · exact zero_le_one
      · exact pow_nonneg (Nat.cast_nonneg p) _
    · exact isSmall_cell fun _ => Low.X le_rfl
    · exact WLow.teich (Low.X le_rfl)
    · rw [map_add, map_intCast, W.base_teich, add_sub_cancel, W.base_teich]

end NormalForm

/-  The orbit interface, realized using cosets and normal forms. -/
theorem orbitStatement : OrbitStatement := by
  intro p s _ _
  exact ⟨{
    point := NormalForm.point p
    deg g := (NormalForm.hasDegree_translate p g).onSlot
    tri := NormalForm.tri p
    center := NormalForm.center p
    line := NormalForm.line p
  }⟩

end OAI.NumberTheory.ABC.Decoder

end
end

-- OAI.NumberTheory.ABC.Decoder.PacketFrame
section

/-!
# Interface between an orbit and the decoder

A frame picks a section of the common projection for each mask. Its defining
property `liftAmbient` tracks how to write functionals as combinations of
translated coefficient functionals. This is used at both ordinary channels
(where the input comes from the section) and unrestricted channels.
-/

section

noncomputable section
namespace OAI.NumberTheory.ABC.Decoder

open MvPolynomial

variable {p s : ℕ} [Fact p.Prime] [NeZero s]

/-  Rows indexed by ambient test monomials, columns by translated coefficient
functionals. -/
def Orbit.pointMat (o : Orbit p s) (q : ℕ) (g : G s ℤ) :
    Matrix (Ambient p s q) (Ambient p s q) (ZMod p) :=
  .of fun u v => (aeval (o.point g) (monomial u.val (1 : ZMod p))).coeff v.val

/-  Projection selecting the common test coordinates. -/
def testProj (p s q : ℕ) (a : ℝ) :
    Matrix (Aperture p s q a) (Ambient p s q) (ZMod p) :=
  .of fun b v => if b.val = v.val then 1 else 0

omit [NeZero s] in
theorem testProj_apply {q : ℕ} {a : ℝ} (ha : a ≤ 1)
    (b : Aperture p s q a) (v : Ambient p s q) :
    testProj p s q a b v = if Aperture.embed ha b = v then 1 else 0 := by
  rw [testProj, Matrix.of_apply]
  exact if_congr (Subtype.coe_inj (a := Aperture.embed ha b)) rfl rfl

structure FrameData (o : Orbit p s) (q : ℕ) (a : ℝ) where
  nonempty : Nonempty (Aperture p s q a)
  frame : G s ℤ → Matrix (Ambient p s q) (Aperture p s q a) (ZMod p)
  left_inv (g : G s ℤ) : testProj p s q a * frame g = 1
  /-  Any input can be written in translated coefficients. For the section,
  this uses only coefficients in the prescribed aperture. -/
  liftAmbient (g : G s ℤ)
      (P : Matrix (Ambient p s q) (Aperture p s q a) (ZMod p)) :
    ∃ Q, P = o.pointMat q g * Q ∧
      (P = frame g → ∀ v : Ambient p s q,
        a * q * (p : ℝ)^(s-1) < Finsupp.weight (smallWt p) v.val → ∀ b, Q v b = 0)

def FrameData.packet {o : Orbit p s} {q : ℕ} {a : ℝ}
    (d : FrameData o q a) : Packet (G s ℤ) p where
  V := Ambient p s q
  B := Aperture p s q a
  inhB := d.nonempty
  π := testProj p s q a
  F := d.frame
  left_inv := d.left_inv

/-  Packet realization (Sections 6.2 and 7.2). -/
def FrameStatement : Prop :=
  ∀ (p s : ℕ) [Fact p.Prime] [NeZero s] (o : Orbit p s)
    (q : ℕ) (a : ℝ), 2 ≤ s → s^3 ≤ q → 0 < a → a ≤ 1/4 →
    ∃ d : FrameData o q a, d.packet.Strong a q

end OAI.NumberTheory.ABC.Decoder

end
end
end

-- OAI.NumberTheory.ABC.Decoder.Block
section

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

section

open Finsupp

variable {ι σ M N : Type*}

section
variable [Finite ι] [AddCommMonoid M]

/-  Joins one exponent vector from each of finitely many blocks. -/
def joinAddEquiv : (ι → σ →₀ M) ≃+ ((ι × σ) →₀ M) :=
  addEquivFunOnFinite.symm.trans curryAddEquiv.symm

@[simp] theorem joinAddEquiv_apply (f : ι → σ →₀ M) (x : ι × σ) :
    joinAddEquiv f x = f x.1 x.2 := rfl

@[simp] theorem curry_joinAddEquiv (f : ι → σ →₀ M) (i : ι) :
    (joinAddEquiv f).curry i = f i := by
  ext; rfl

@[simp] theorem joinAddEquiv_curry (f : (ι × σ) →₀ M) :
    joinAddEquiv f.curry = f := by
  ext; rfl
end

variable [Fintype ι]

theorem sum_mapDomain_mk [AddCommMonoid M] (f : ι → σ →₀ M) :
    ∑ i, mapDomain (Prod.mk i) (f i) = joinAddEquiv f := by
  ext ⟨i, j⟩
  rw [finsetSum_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · exact mapDomain_apply_of_injective (Prod.mk_right_injective i) _ _
  · rintro k _ h
    apply mapDomain_of_notMem_range
    rintro ⟨_, he⟩
    exact h (congrArg Prod.fst he)

theorem weight_eq_sum_curry [Semiring M] [AddCommMonoid N] [Module M N]
    (w : ι × σ → N) (f : (ι × σ) →₀ M) :
    weight w f = ∑ i, weight (fun x => w (i, x)) (f.curry i) := by
  have h := f.sum_curry_index (fun i x c => c • w (i, x))
  rw [sum_fintype _ _ (by simp)] at h
  simpa only [Prod.mk.eta, weight_apply] using h.symm

theorem weight_joinAddEquiv [Semiring M] [AddCommMonoid N] [Module M N]
    (w : ι × σ → N) (f : ι → σ →₀ M) :
    weight w (joinAddEquiv f) = ∑ i, weight (fun x => w (i, x)) (f i) := by
  rw [weight_eq_sum_curry]
  simp

end

open MvPolynomial

variable {ι σ R : Type*} [CommSemiring R]

variable [Fintype ι]

theorem prod_rename_monomial (d : ι → σ →₀ ℕ) (a : ι → R) :
    ∏ i, rename (Prod.mk i) (monomial (d i) (a i)) =
      monomial (joinAddEquiv d) (∏ i, a i) := by
  simp only [rename_monomial, ← monomial_sum_prod, sum_mapDomain_mk]

theorem coeff_prod_rename (f : ι → MvPolynomial σ R) (d : ι → σ →₀ ℕ) :
    (∏ i, rename (Prod.mk i) (f i)).coeff (joinAddEquiv d) = ∏ i, (f i).coeff (d i) := by
  classical
  have expand (i : ι) : rename (Prod.mk i) (f i) =
      ∑ m ∈ (f i).support, rename (Prod.mk i) (monomial m ((f i).coeff m)) := by
    conv_lhs => rw [(f i).as_sum, map_sum]
  simp only [expand, Finset.prod_univ_sum, prod_rename_monomial, coeff_sum,
    coeff_monomial, EmbeddingLike.apply_eq_iff_eq, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · simp only [Fintype.mem_piFinset, mem_support_iff, not_forall, not_not] at h
    obtain ⟨i, hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) hi).symm

end OAI.NumberTheory.ABC.Decoder

end
end
end

-- OAI.NumberTheory.ABC.Decoder.Inflate
section

/-!
# Reading blockwise coefficients of a polynomial matrix

Map a polynomial matrix `F` to a larger scalar matrix:
record the coefficients of `M * F` for each chosen test monomial
`M`. This commutes with right multiplication by scalar matrices.
Feeding blockwise product inputs (represented here as Kronecker
products) associated to blockwise substitutions allows us to invoke
local coefficient identities after substitution. This file packages
the formal linear algebra for that step of robust decoding (§6).
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open Finsupp MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Matrix Kronecker

variable {ι V σ k : Type*} [CommRing k]

/-  Blockwise substitution. -/
def inBlocks (f : ι → σ → MvPolynomial σ k) :
    MvPolynomial (ι × σ) k →ₐ[k] MvPolynomial (ι × σ) k :=
  aeval fun x => rename (Prod.mk x.1) (f x.1 x.2)

theorem inBlocks_rename (f : ι → σ → MvPolynomial σ k) (i : ι) (g : MvPolynomial σ k) :
    inBlocks f (rename (Prod.mk i) g) = rename (Prod.mk i) (aeval (f i) g) := by
  rw [inBlocks, aeval_rename, ← AlgHom.comp_apply, comp_aeval]
  rfl

/-  Substitution action on a finite set of coefficients (row-vector convention). -/
def substMatrix (addr : V → σ →₀ ℕ) (f : σ → MvPolynomial σ k) : Matrix V V k :=
  Matrix.of fun v w => (aeval f (monomial (addr v) (1 : k))).coeff (addr w)

variable [Fintype ι]

/-  The joint monomial indexed by choosing one address in each block. -/
def joint (addr : V → σ →₀ ℕ) (v : ι → V) : (ι × σ) →₀ ℕ :=
  joinAddEquiv (addr ∘ v)

theorem joint_injective {addr : V → σ →₀ ℕ} (ha : Function.Injective addr) :
    Function.Injective (joint (ι := ι) addr) :=
  joinAddEquiv.injective.comp (Function.Injective.comp_left ha)

theorem jointAction (addr : V → σ →₀ ℕ) (f : ι → σ → MvPolynomial σ k)
    (v w : ι → V) :
    (inBlocks f (monomial (joint addr v) 1)).coeff (joint addr w) =
      piKronecker (fun i => substMatrix addr (f i)) v w := by
  have h := prod_rename_monomial (addr ∘ v) (fun _ => (1:k))
  rw [Finset.prod_const_one] at h
  simp only [joint, ← h, map_prod, inBlocks_rename, coeff_prod_rename]
  rfl

/-  Row vector of joint coefficients. -/
def coeffRow (addr : V → σ →₀ ℕ) (g : MvPolynomial (ι × σ) k) (v : ι → V) : k :=
  g.coeff (joint addr v)

private theorem coeffRow_sub (addr : V → σ →₀ ℕ) (g h : MvPolynomial (ι × σ) k) :
    coeffRow addr (g - h) = coeffRow addr g - coeffRow addr h := by
  funext v
  simp [coeffRow]

variable [DecidableEq ι] [Fintype V]

private theorem sum_joint {addr : V → σ →₀ ℕ} (ha : Function.Injective addr)
    (g : MvPolynomial (ι × σ) k) (hg : ∀ m ∈ g.support, m ∈ Set.range (joint addr)) :
    g = ∑ v, C (coeffRow addr g v) * monomial (joint addr v) 1 := by
  classical
  conv_lhs => rw [g.as_sum]
  have sub : g.support ⊆ Finset.univ.image (joint addr) := by
    intro m hm
    obtain ⟨v, rfl⟩ := hg m hm
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
  rw [Finset.sum_subset sub, Finset.sum_image (joint_injective ha).injOn]
  · simp only [coeffRow, C_mul_monomial, mul_one]
  · intro m _ hm
    simp [MvPolynomial.notMem_support_iff.mp hm]

theorem coeffRow_translate {addr : V → σ →₀ ℕ} (ha : Function.Injective addr)
    (f : ι → σ → MvPolynomial σ k)
    (g : MvPolynomial (ι × σ) k) (hg : ∀ m ∈ g.support, m ∈ Set.range (joint addr)) :
    coeffRow addr (inBlocks f g) =
      coeffRow addr g ᵥ* piKronecker (fun i => substMatrix addr (f i)) := by
  conv_lhs => rw [sum_joint ha g hg]
  funext w
  simp only [coeffRow, map_sum, map_mul, algHom_C, MvPolynomial.algebraMap_eq,
    coeff_sum, coeff_C_mul, jointAction]
  rfl

variable {B R D : Type*}

private theorem pairing_zero {addr : V → σ →₀ ℕ} (ha : Function.Injective addr)
    (f : ι → σ → MvPolynomial σ k) (P Q : ι → Matrix V B k)
    (hP : ∀ i, P i = substMatrix addr (f i) * Q i)
    (g : MvPolynomial (ι × σ) k) (hg : ∀ m ∈ g.support, m ∈ Set.range (joint addr))
    (hzero : ∀ v b, piKronecker Q v b ≠ 0 →
      (inBlocks f g).coeff (joint addr v) = 0) :
    coeffRow addr g ᵥ* piKronecker P = 0 := by
  rw [funext hP, piKronecker_mul, ← Matrix.vecMul_vecMul, ← coeffRow_translate ha f g hg]
  funext b
  refine Finset.sum_eq_zero fun v _ => ?_
  change AddMonoidAlgebra.coeff _ _ * piKronecker Q v b = 0
  by_cases h : piKronecker Q v b = 0
  · rw [h, mul_zero]
  · exact mul_eq_zero_of_left (hzero v b h) _

/-  A joint test monomial. -/
def testMonomial (addr : V → σ →₀ ℕ) (incl : B → V) (b : ι → B) :
    MvPolynomial (ι × σ) k :=
  monomial (joint addr (incl ∘ b)) 1

/-  Record joint coefficients of `M * F` for every test monomial `M`. -/
def inflate (addr : V → σ →₀ ℕ) (incl : B → V)
    (F : Matrix D R (MvPolynomial (ι × σ) k)) :
    Matrix ((ι → B) × D) ((ι → V) × R) k :=
  Matrix.of fun x y => coeffRow addr (testMonomial addr incl x.1 * F x.2 y.2) y.1

private theorem pairing_test [DecidableEq V] {addr : V → σ →₀ ℕ}
    (ha : Function.Injective addr) (incl : B → V) (proj : Matrix B V k)
    (hp : ∀ b v, proj b v = if incl b = v then 1 else 0)
    (P : ι → Matrix V B k) (b c : ι → B) (t : k) :
    (coeffRow addr (testMonomial addr incl b * C t) ᵥ* piKronecker P) c =
      piKronecker (fun i => proj * P i) b c * t := by
  classical
  rw [mul_comm _ (C t), testMonomial, C_mul_monomial, mul_one]
  simp [Matrix.vecMul, dotProduct, coeffRow, coeff_monomial, (joint_injective (ι := ι) ha).eq_iff,
    piKronecker_apply, Matrix.mul_apply, hp, mul_comm t]

variable [Fintype R]

private theorem pairing_product (addr : V → σ →₀ ℕ) (incl : B → V)
    (F : Matrix D R (MvPolynomial (ι × σ) k)) (S : Matrix R D k) (P : ι → Matrix V B k)
    (b c : ι → B) (d d' : D) :
    (coeffRow addr (testMonomial addr incl b * (F * S.map (C (σ := ι × σ))) d d')
      ᵥ* piKronecker P) c =
      (inflate addr incl F * (piKronecker P ⊗ₖ S)) (b, d) (c, d') := by
  simp only [Matrix.mul_apply, Matrix.map_apply, Finset.mul_sum, Fintype.sum_prod_type,
    Matrix.vecMul, dotProduct, inflate, Matrix.of_apply, coeffRow, coeff_sum, Finset.sum_mul,
    Matrix.kronecker_apply]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun r _ => ?_
  rw [← mul_assoc, mul_comm _ (C (S r d')), coeff_C_mul]
  ac_rfl

/-  Correctness criterion entrywise on the residual polynomial. After
multiplying in each test monomial, require

* support in the joint address range;
* vanishing after substitution at each coefficient which the input reads.
-/
theorem inflate_correct [DecidableEq V] {addr : V → σ →₀ ℕ}
    (ha : Function.Injective addr) (incl : B → V) (proj : Matrix B V k)
    (hp : ∀ b v, proj b v = if incl b = v then 1 else 0)
    (f : ι → σ → MvPolynomial σ k)
    (F : Matrix D R (MvPolynomial (ι × σ) k)) (S : Matrix R D k) (target : Matrix D D k)
    (P Q : ι → Matrix V B k)
    (hP : ∀ i, P i = substMatrix addr (f i) * Q i)
    (h : ∀ (b : ι → B) (d d' : D),
      let g := testMonomial addr incl b *
        ((F * S.map (C (σ := ι × σ))) d d' - C (target d d'))
      (∀ m ∈ g.support, m ∈ Set.range (joint addr)) ∧
      ∀ v c, piKronecker Q v c ≠ 0 → (inBlocks f g).coeff (joint addr v) = 0) :
    inflate addr incl F * (piKronecker P ⊗ₖ S) =
      piKronecker (fun i => proj * P i) ⊗ₖ target := by
  ext ⟨b, d⟩ ⟨c, d'⟩
  rw [← pairing_product, Matrix.kronecker_apply, ← pairing_test ha incl proj hp]
  obtain ⟨hs, hz⟩ := h b d d'
  have H := pairing_zero ha f P Q hP _ hs hz
  rw [mul_sub, coeffRow_sub, Matrix.sub_vecMul, sub_eq_zero] at H
  exact congrFun H c

end OAI.NumberTheory.ABC.Decoder

end
end
end

-- OAI.NumberTheory.ABC.Decoder.JetDecode
section

/-!
# Reading probe identities from jets on a product of orbits

The input packets factor through coefficient rows by `liftAmbient`.
A used joint coefficient only spends the aperture in a good channel,
and at most the ambient Carnot cutoff in a bad channel. This is
the weight bound `joint_budget`. The test monomials from the
projection are cheap in Carnot degree since they lie in the aperture.
Hence the inflation correctness criterion applies to probe residuals
of small per-channel degree and high order at packet centers.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open OAI.NumberTheory.ABC.Witt Finsupp MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker

variable {s p q n : ℕ} {a : ℝ}

/-  Per-channel Carnot weight. -/
def channelWt (p : ℕ) (i : Fin n) (x : Fin n × Slot s) : ℝ :=
  if x.1 = i then carnot p x.2 else 0

theorem weight_channelWt (i : Fin n) (m : (Fin n × Slot s) →₀ ℕ) :
    weight (channelWt p i) m = weight (carnot p) (m.curry i) := by
  rw [weight_eq_sum_curry, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [channelWt]
  · intro j _ hj
    simp [channelWt, hj, weight_apply]

private theorem test_deg (ha : a ≤ 1) (b : Fin n → Aperture p s q a) (i : Fin n) :
    Deg (channelWt p i) ((s : ℝ)^2 * q * (p : ℝ)^(s-1))
      (testMonomial (k := ZMod p) Subtype.val (Aperture.embed ha) b) := by
  apply Deg.monomial
  rw [weight_channelWt, joint, curry_joinAddEquiv]
  exact (b i).carnot_le ha

private theorem support_tested (ha : a ≤ 1) (b : Fin n → Aperture p s q a)
    {f : MvPolynomial (Fin n × Slot s) (ZMod p)}
    (hf : ∀ i, Deg (channelWt p i) ((s : ℝ)^2 * q * (p : ℝ)^(s-1)) f) :
    ∀ m ∈ (testMonomial Subtype.val (Aperture.embed ha) b * f).support,
      m ∈ Set.range (joint (Subtype.val : Ambient p s q → _)) := by
  intro m hm
  refine ⟨fun i => ⟨m.curry i, ?_⟩, joinAddEquiv_curry _⟩
  rw [← weight_channelWt i m]
  refine ((test_deg ha b i).mul (hf i) m hm).trans ?_
  rw [← two_mul, ← mul_assoc, ← mul_assoc]
  gcongr
  norm_num

private theorem joint_budget (ha : 0 ≤ a) {β : ℝ}
    (J : Finset (Fin n)) (hJ : (J.card : ℝ) ≤ β * n)
    (v : Fin n → Ambient p s q)
    (hv : ∀ j ∉ J, weight (smallWt p) (v j).val ≤ a * q * (p : ℝ)^(s-1)) :
    weight (fun x => smallWt p x.2) (joint Subtype.val v) ≤
      (a + β * (4 * (s : ℝ)^2)) * n * q * (p : ℝ)^(s-1) := by
  let aperture := a * q * (p : ℝ)^(s-1)
  let cutoff := 4 * (s : ℝ)^2 * q * (p : ℝ)^(s-1)
  have ha' : 0 ≤ aperture := by dsimp [aperture]; positivity
  rw [joint, weight_joinAddEquiv]
  calc
    _ ≤ ∑ j, (aperture + if j ∈ J then cutoff else 0) := by
      refine Finset.sum_le_sum fun j _ => ?_
      split
      · exact (weight_smallWt_le p (v j).val).trans
          ((v j).property.trans (le_add_of_nonneg_left ha'))
      · rw [add_zero]
        exact hv j ‹_›
    _ = n * aperture + J.card * cutoff := by
      simp [Finset.sum_add_distrib]
    _ ≤ n * aperture + β * n * cutoff := by
      have : 0 ≤ cutoff := by dsimp [cutoff]; positivity
      gcongr
    _ = _ := by dsimp [aperture, cutoff]; ring

variable [Fact p.Prime] [NeZero s] {o : Orbit p s}
variable {Row Col : Type*} [Fintype Row] {β radius : ℝ}

/-  A per-channel degree bound and a jet vanishing condition. -/
def Residual (q : ℕ) (o : Orbit p s) (g : Fin n → G s ℤ) (radius : ℝ)
    (f : MvPolynomial (Fin n × Slot s) (ZMod p)) : Prop :=
  (∀ i, Deg (channelWt p i) ((s : ℝ)^2 * q * (p : ℝ)^(s-1)) f) ∧
  High (fun x => smallWt p x.2) radius
    (inBlocks (fun j => o.point (g j)) f)

theorem readJets (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hr : (a + β * (4 * (s : ℝ)^2)) * n * q * (p : ℝ)^(s-1) ≤ radius)
    (g : Fin n → G s ℤ)
    (F : Matrix Col Row (MvPolynomial (Fin n × Slot s) (ZMod p)))
    (S : Matrix Row Col (ZMod p)) (target : Matrix Col Col (ZMod p))
    (P : Fin n → Matrix (Ambient p s q) (Aperture p s q a) (ZMod p))
    (J : Finset (Fin n)) (hJ : (J.card : ℝ) ≤ β * n)
    (hP : ∀ j ∉ J, P j = fr.frame (g j))
    (h : ∀ d d', Residual q o g radius
      ((F * S.map (C (σ := Fin n × Slot s))) d d' - C (target d d'))) :
    inflate Subtype.val (Aperture.embed (p := p) (s := s) (q := q) ha') F * (piKronecker P ⊗ₖ S) =
      piKronecker (fun j => testProj p s q a * P j) ⊗ₖ target := by
  choose Q hQ hgood using fun j => fr.liftAmbient (g j) (P j)
  refine inflate_correct Subtype.val_injective _ _ (testProj_apply ha')
    (fun j => o.point (g j)) F S target P Q ?_ ?_
  · exact hQ
  intro b d d'
  refine ⟨support_tested ha' b (h d d').1, ?_⟩
  intro v c nz
  rw [piKronecker_apply, Finset.prod_ne_zero_iff] at nz
  rw [map_mul]
  apply ((h d d').2.mul_left (fun x => smallWt_nonneg ..)).coeff_eq_zero
  refine (joint_budget ha J hJ v ?_).trans hr
  intro j hj
  exact le_of_not_gt fun hx =>
    nz j (Finset.mem_univ j) (hgood j (hP j hj) (v j) hx (c j))

end OAI.NumberTheory.ABC.Decoder

end
end
end

-- OAI.NumberTheory.ABC.Decoder.Transfer
section

/-!
# Transfer polarized certificates to a product of orbits

The transfer operator `T` first polarizes (channels encoded by `A`),
then substitutes for each channel the central vector after undoing
the mask (`Orbit.center`). It is linear and preserves constants.
It carries jet vanishing at the input to the degree and order
bounds needed for `readJets`.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open OAI.NumberTheory.ABC.Witt MvPolynomial Polar

variable {n p s q : ℕ} [Fact p.Prime]

private def combine (θ : Fin n → (W p s (MvPolynomial (Slot s) (ZMod p)))) (i : Fin n) : W p s (MvPolynomial (Fin n × Slot s) (ZMod p)) :=
  W.map (rename (Prod.mk i)) (θ i)

private theorem combine_deg (θ : Fin n → (W p s (MvPolynomial (Slot s) (ZMod p)))) (hθ : ∀ i, WDeg (carnot p) s (θ i))
    (f : WP (Fin n) s (ZMod p)) (i : Fin n) {d : ℝ}
    (hf : Deg (fun x => if x.1 = i then wt p x else 0) d f) :
    Deg (channelWt p i) (s * d) (waeval (combine θ) f) := by
  refine (hf.scaled (Nat.cast_nonneg s)).aeval ?_
  rintro ⟨j, r⟩
  simp only [combine, W.slot_map, Pi.smul_apply, smul_eq_mul]
  split
  next h =>
    subst i
    exact (hθ j r).rename (by simp [channelWt])
  next h =>
    have hx := (hθ j r).scaled (show (0 : ℝ) ≤ 0 from le_rfl)
    rw [zero_mul] at hx
    rw [mul_zero]
    exact hx.rename (by simp [channelWt, h])

private theorem combine_subst (θ : Fin n → (W p s (MvPolynomial (Slot s) (ZMod p))))
    (c : Fin n → Slot s → MvPolynomial (Slot s) (ZMod p)) (i : Fin n) :
    W.map (inBlocks c) (combine θ i) =
      combine (fun j => W.map (aeval (c j)) (θ j)) i := by
  apply W.ext; intro r
  simp only [combine, W.slot_map, inBlocks_rename]

variable [NeZero s]

private theorem combine_high (o : Orbit p s) (g : Fin n → G s ℤ)
    (θ : Fin n → (W p s (MvPolynomial (Slot s) (ZMod p)))) (y : Fin n → ℤ)
    (hθ : ∀ i, W.map (aeval (o.point (g i))) (θ i) = y i + centerVar p s)
    (f : WP (Fin n) s (ZMod p)) {r : ℝ}
    (hf : Jet (fun i => (y i : W p s (ZMod p))) r f 0) :
    High (fun x => smallWt p x.2) r
      (inBlocks (fun i => o.point (g i)) (waeval (combine θ) f)) := by
  let center := combine (fun _ : Fin n => centerVar p s)
  have eq : inBlocks (fun i => o.point (g i)) (waeval (combine θ) f) =
      waeval center (shift (fun i => (y i : W p s (ZMod p))) f) := by
    rw [algHom_waeval, waeval_shift]
    apply waeval_congr
    intro i
    rw [combine_subst]
    simp only [center, combine, hθ, map_add, map_intCast]
  rw [eq]
  rw [Jet, sub_zero] at hf
  refine hf.aeval ?_
  rintro ⟨i, j⟩
  simp only [center, combine, W.slot_map, centerVar, rename_X]
  exact Low.X le_rfl

variable {σ : Type} [Fintype σ] {D : ℝ}

/-  Transfer operator: once the masks are fixed there is a single
constant-preserving linear substitution (not necessarily multiplicative)
for all integer input tuples. It carries a vanishing jet through any
radius into the corresponding residual condition. -/
theorem exists_transfer
    (o : Orbit p s) (mask : Fin n → G s ℤ)
    (A : Fin n → σ → ℤ) (pol : Polarization A p s D (s * q * (p : ℝ)^(s-1))) :
    ∃ T : WP σ s (ZMod p) →ₗ[ZMod p] (MvPolynomial (Fin n × Slot s) (ZMod p)), T 1 = 1 ∧
      ∀ (z : σ → ℤ) (r : ℝ) (f),
        Deg (wt p) D f →
        Jet (fun i => (z i : W p s (ZMod p))) r f 0 →
        Residual q o (fun i => mask i * central s (∑ x, A i x * z x)) r (T f) := by
  choose θ hdeg hcenter using fun i => o.center (mask i)
  refine ⟨(waeval (combine θ)).toLinearMap.comp pol.T, by simp [pol.one], ?_⟩
  intro z r f hD hf
  change Residual _ _ _ _ (waeval (combine θ) (pol.T f))
  constructor
  · intro i
    exact (combine_deg θ hdeg (pol.T f) i (pol.deg f i)).mono (le_of_eq (by ring))
  · refine combine_high _ _ θ (fun i => ∑ x, A i x * z x) (fun i => hcenter i _) _ ?_
    simpa using (pol.jet hD Deg.zero hf)

end OAI.NumberTheory.ABC.Decoder

end
end
end
end

-- From the 4.36.0 mathematical port, Part077Main.
section
/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.ABC.Decoder.Ratio
section

/-!
# Comparing simplex lattice counts

A discrete version of the unit-cube volume argument for (decoder:counts).
Map each unit cube of the larger count, subdivided in mesh 1/n, into
cubes of the smaller count, subdivided in mesh 1/m, where m/n is large
enough to capture vertex-rounding costs.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open Finsupp

variable {ι X : Type*} [Fintype ι] {w : ι → ℝ} {f : X → ι →₀ ℕ} {a : ℝ}

private theorem subdivide
    (hw : ∀ i, 0 ≤ w i) (hf : Function.Injective f)
    {m n : ℕ} [NeZero m] [NeZero n]
    (h : ∀ x, (weight w (f x) + ∑ i, w i) * n ≤ a * m) :
    Nonempty ((X × (ι → Fin n)) ↪ ({t : ι →₀ ℕ // weight w t ≤ a} × (ι → Fin m))) := by
  -- Change quotient/remainder base from n to m.
  let e : (ℕ × Fin n) ≃ (ℕ × Fin m) :=
    (Nat.divModEquiv n).symm.trans (Nat.divModEquiv m)
  let g (p : X × (ι → Fin n)) : ι →₀ ℕ :=
    equivFunOnFinite.symm fun i => (e (f p.1 i, p.2 i)).1
  have hval (p : X × (ι → Fin n)) (i) :
      g p i * m ≤ (f p.1 i + 1) * n := by
    exact (Nat.div_mul_le_self (f p.1 i * n + (p.2 i).val) m).trans (by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left (p.2 i).isLt.le _)
  have hg (p : X × (ι → Fin n)) : weight w (g p) ≤ a := by
    refine le_of_mul_le_mul_right ?_ (show 0 < (m:ℝ) by exact_mod_cast NeZero.pos m)
    refine le_trans ?_ (h p.1)
    rw [weight_apply, weight_apply, sum_fintype _ _ (by simp), sum_fintype _ _ (by simp),
      ← Finset.sum_add_distrib, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [nsmul_eq_mul, ← add_one_mul]
    rw [mul_right_comm, mul_right_comm _ (w i) (n:ℝ)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hval p i) (hw i)
  refine ⟨⟨fun p => (⟨g p, hg p⟩, fun i => (e (f p.1 i, p.2 i)).2), ?_⟩⟩
  intro p q hpq
  have hp (i) : (f p.1 i, p.2 i) = (f q.1 i, q.2 i) :=
    e.injective (Prod.ext
      (congrArg (fun t => t.1.val i) hpq)
      (congrArg (fun t => t.2 i) hpq))
  exact Prod.ext (hf (Finsupp.ext fun i => congrArg Prod.fst (hp i)))
    (funext fun i => congrArg Prod.snd (hp i))

open Filter in
theorem count_ratio [Fintype X] [Fintype {t : ι →₀ ℕ // weight w t ≤ a}]
    (hw : ∀ i, 0 ≤ w i) (hf : Function.Injective f)
    (ha : 0 ≤ a) {C : ℝ} (hC : 0 < C)
    (h : ∀ x, weight w (f x) + ∑ i, w i ≤ a * C) :
    (Fintype.card X : ℝ) ≤ C ^ Fintype.card ι * Fintype.card {t : ι →₀ ℕ // weight w t ≤ a} := by
  classical
  apply le_of_tendsto_of_tendsto tendsto_const_nhds
    ((((tendsto_nat_ceil_mul_div_atTop hC.le).comp tendsto_natCast_atTop_atTop).pow _).mul_const _)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let m := ⌈C * (n:ℝ)⌉₊
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨(Nat.ceil_pos.mpr (by positivity)).ne'⟩
  obtain ⟨e⟩ := subdivide hw hf (a := a) (m := m) (n := n) fun x =>
    (mul_le_mul_of_nonneg_right (h x) (Nat.cast_nonneg n)).trans (by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) ha)
  simp only [Function.comp_apply]
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm ((m:ℝ)^_)]
  norm_cast
  simpa using Fintype.card_le_of_embedding e

end OAI.NumberTheory.ABC.Decoder

end
end
end

-- OAI.NumberTheory.ABC.Decoder.Count
section

/-!
# Decoder dimensions

Equation (decoder:counts), using `s^3` as an upper bound for the number
of slots. The aperture growth estimate is given in the small-parameter
regime needed for transport.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open Finsupp

variable {s q : ℕ} (p : ℕ) [Fact p.Prime] {a : ℝ}

theorem Ambient.pop :
    Fintype.card (Ambient p s q) ≤ (4 * s^2 * q * p^s + 1)^(s^3) := by
  apply (Ambient.card_le _).trans
  have : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  gcongr
  omega

private theorem ratio
    {I : Type*} [Fintype I]
    (ha : 0 < a) {C : ℝ} (hC : 1 ≤ C)
    {f : I → (Slot s →₀ ℕ)} (hf : Function.Injective f)
    {d : ℝ} (hd : ∀ i, weight (smallWt p) (f i) ≤ d * (p:ℝ)^(s-1))
    (hcost : d + (s:ℝ)^3 ≤ a * q * C) :
    (Fintype.card I : ℝ) ≤ C^(s^3 : ℕ) * Fintype.card (Aperture p s q a) := by
  apply le_trans (b := C^Fintype.card (Slot s) * Fintype.card (Aperture p s q a)) _ (by
    gcongr
    exact Slot.card_le s)
  refine count_ratio (smallWt_nonneg p) hf (by positivity) (zero_lt_one.trans_le hC) ?_
  intro i
  calc
    _ ≤ d * (p:ℝ)^(s-1) + Fintype.card (Slot s) * (p:ℝ)^(s-1) := add_le_add (hd i) (by
        simpa using Finset.sum_le_sum (s := Finset.univ) fun (v : Slot s) _ => smallWt_le p v)
    _ ≤ (a * q * C) * (p:ℝ)^(s-1) := by
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ((add_le_add le_rfl ?_).trans hcost) (by positivity)
      exact_mod_cast Slot.card_le s
    _ = _ := mul_right_comm _ _ _

variable [NeZero s]

theorem Ambient.dim (ha : 0 < a) (ha' : a ≤ 1) (hq : s^3 ≤ q) :
    (Fintype.card (Ambient p s q) : ℝ) ≤
      (8 * (s:ℝ)^2 / a)^(s^3 : ℕ) * Fintype.card (Aperture p s q a) := by
  have h1 : 1 ≤ (s:ℝ)^2 := one_le_pow₀ (by exact_mod_cast NeZero.pos s)
  refine ratio p ha ((le_div_iff₀ ha).2 (by linarith))
    (f := Subtype.val) Subtype.val_injective (d := 4 * (s:ℝ)^2 * q)
    (fun m => (weight_smallWt_le ..).trans m.property) ?_
  calc
    _ ≤ 4 * (s:ℝ)^2 * q + 4 * s^2 * q := add_le_add le_rfl ((show (s:ℝ)^3 ≤ q by exact_mod_cast hq).trans
        (le_mul_of_one_le_left (by positivity) (by linarith)))
    _ = _ := by field_simp; ring

private theorem pow_small {n : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : n * x ≤ 1) :
    (1+x)^n ≤ 1 + 2 * (n * x) := by
  have h0 : 0 ≤ n * x := by positivity
  calc
    _ ≤ Real.exp x ^ n := pow_le_pow_left₀ (by positivity) (by
      rw [add_comm]
      exact Real.add_one_le_exp x) n
    _ = Real.exp (n * x) := (Real.exp_nat_mul ..).symm
    _ ≤ _ := (Real.exp_le_two_add_div_two_sub h0 (by linarith)).trans (by
      rw [div_le_iff₀ (by linarith)]
      nlinarith)

theorem Aperture.grow {σ : ℝ} (ha : 0 < a) (hσ : 0 < σ)
    (hσ' : σ ≤ a / (2 * (s:ℝ)^3)) (hq : (s:ℝ)^3 ≤ σ * q) :
    (Fintype.card (Aperture p s q (a + σ)) : ℝ) ≤
      (1 + 4 * (s:ℝ)^3 * σ / a) * Fintype.card (Aperture p s q a) := by
  have hs : 0 < (s:ℝ) := by exact_mod_cast NeZero.pos s
  rw [le_div_iff₀ (by positivity)] at hσ'
  have h1 : 1 ≤ 1 + 2 * σ / a := le_add_of_nonneg_right (by positivity)
  have hcost : (a + σ) * q + (s:ℝ)^3 ≤ a * q * (1 + 2 * σ / a) := by
    exact (add_le_add le_rfl hq).trans_eq (by field_simp; ring)
  refine (ratio p ha h1 (f := Subtype.val) Subtype.val_injective
    (fun (m : Aperture p s q (a + σ)) => m.property) hcost).trans ?_
  refine mul_le_mul_of_nonneg_right ((pow_small (by positivity) ?_).trans_eq ?_) (by positivity)
  · push_cast
    rwa [← mul_div_assoc, div_le_one ha, ← mul_assoc,
      mul_comm _ σ, mul_comm _ 2]
  · push_cast
    ring

end OAI.NumberTheory.ABC.Decoder

end
end
end

-- OAI.NumberTheory.ABC.Decoder.PacketConstruct
section

/-!
# Constructing frames

At a mask `g`, a coefficient functional takes a test polynomial, translates
it by `g`, and reads off a particular coefficient. The packet spans these
functionals over the aperture. The coefficient functionals on the (larger)
ambient index set form a basis by unitriangularity in the Carnot weight.
On restricting both functionals and tests to the aperture, unitriangularity
still holds; hence a frame exists, with each column belonging to the packet.
See Section 6.2.
-/

section

noncomputable section
namespace OAI.NumberTheory.ABC.Decoder.Orbit

open Matrix (BlockUnitriangular)

open MvPolynomial

variable {p s : ℕ} [Fact p.Prime] [NeZero s] (o : Orbit p s)
  (q : ℕ) (a : ℝ) (g : G s ℤ)

/-  A coefficient functional after translating by a mask. -/
def gen (m : Slot s →₀ ℕ) (v : Ambient p s q) : ZMod p :=
  (aeval (o.point g) (monomial v.val (1 : ZMod p))).coeff m

/-  Packet of coefficient functionals, at a given aperture. -/
def packetSpan : Submodule (ZMod p) (Ambient p s q → ZMod p) :=
  Submodule.span _ (Set.range fun b : Aperture p s q a => o.gen q g b.val)

theorem finrank_packetSpan_le :
    Module.finrank (ZMod p) (o.packetSpan q a g) ≤ Fintype.card (Aperture p s q a) :=
  finrank_range_le_card (R := ZMod p) _

theorem gen_mem (m : Slot s →₀ ℕ)
    (hm : Finsupp.weight (smallWt p) m ≤ a * q * (p : ℝ)^(s-1)) :
    o.gen q g m ∈ o.packetSpan q a g :=
  Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩

theorem packetSpan_mono {a a' : ℝ} (ha : a ≤ a') :
    o.packetSpan q a g ≤ o.packetSpan q a' g := by
  apply Submodule.span_le.mpr
  rintro _ ⟨b, rfl⟩
  exact o.gen_mem _ _ _ _ (b.property.trans (by gcongr))

theorem frame_col_mem (d : FrameData o q a) (b : Aperture p s q a) :
    (d.frame g).col b ∈ o.packetSpan q a g := by
  obtain ⟨Q, hQ, hz⟩ := d.liftAmbient g (d.frame g)
  have : (d.frame g).col b = ∑ v, Q v b • o.gen q g v.val := by
    funext u
    rw [hQ, Matrix.col_apply, Matrix.mul_apply, Finset.sum_apply]
    exact Finset.sum_congr rfl fun v _ => mul_comm ((o.pointMat q g) u v) _
  rw [this]
  refine Submodule.sum_mem _ fun v _ => ?_
  by_cases h : Finsupp.weight (smallWt p) v.val ≤ a * q * (p : ℝ)^(s-1)
  · exact Submodule.smul_mem _ _ (o.gen_mem q a g v.val h)
  · rw [hz rfl v (lt_of_not_ge h) b, zero_smul]
    exact Submodule.zero_mem _

private theorem triangular :
    BlockUnitriangular (o.pointMat q g)
      (fun v => OrderDual.toDual (Finsupp.weight (carnot p) v.val)) := by
  intro u v h
  have huv : Finsupp.weight (carnot p) u.val ≤ Finsupp.weight (carnot p) v.val :=
    le_of_not_gt h
  rw [pointMat, Matrix.of_apply, o.tri g _ _ huv, Matrix.one_apply]
  exact if_congr Subtype.coe_inj rfl rfl

open Matrix

private theorem compressed_mul_inv (ha : a ≤ 1) :
    let C := testProj p s q a * o.pointMat q g * (testProj p s q a)ᵀ
    C * C⁻¹ = 1 := by
  intro C
  have e : C = (o.pointMat q g).submatrix (Aperture.embed ha) (Aperture.embed ha) := by
    ext
    simp [C, Matrix.mul_apply, testProj_apply ha]
  rw [e]
  exact ((triangular o q g).submatrix (Aperture.embed ha).injective).mul_inv

theorem exists_frameData (ha₀ : 0 ≤ a) (ha : a ≤ 1) : Nonempty (FrameData o q a) := by
  let M := o.pointMat q
  let S := testProj p s q a
  let C (g : G s ℤ) := S * M g * Sᵀ
  let L (g : G s ℤ) := Sᵀ * (C g)⁻¹
  refine ⟨{
    nonempty := Aperture.nonempty ha₀
    frame g := M g * L g
    left_inv := ?_
    liftAmbient := ?_
  }⟩
  · intro g
    rw [← Matrix.mul_assoc]
    unfold L
    rw [← Matrix.mul_assoc]
    exact compressed_mul_inv o q a g ha
  · intro g P
    by_cases h : P = M g * L g
    · refine ⟨L g, h, ?_⟩
      intro _ v hv b
      have z (i : Aperture p s q a) : Sᵀ v i = 0 := by
        have : i.val ≠ v.val := by
          intro e
          rw [← e] at hv
          exact hv.not_ge i.property
        simp only [S, transpose_apply, testProj, of_apply, ite_eq_right this]
      simp only [L, Matrix.mul_apply, z, zero_mul, Finset.sum_const_zero]
    · refine ⟨(o.pointMat q g)⁻¹ * P, ?_, fun he => (h he).elim⟩
      rw [← Matrix.mul_assoc, (triangular o q g).mul_inv, Matrix.one_mul]

end OAI.NumberTheory.ABC.Decoder.Orbit

end
end
end

-- OAI.NumberTheory.ABC.Decoder.PacketCartier
section

/-!
# Lowering degree by Frobenius

For a positive integer `P`, `Cartier.top P` takes the segment of a polynomial
on exponents `h*P + (P-1)`. When `P` is a power of the field characteristic,
this operation commutes with translation (up to Frobenius on the translation
parameter). Over the prime field the twist disappears.

`Cartier.lower` uses `top` to lower the degree while preserving the value at
a chosen point and with control on Taylor coefficients, as needed to interpolate
on a simple-root line.
-/

section

namespace OAI.NumberTheory.ABC.Decoder.Cartier

noncomputable section

open Polynomial

section

variable {R : Type*} [CommSemiring R] {P : ℕ}

/-  Extract the segment on exponents ending in the digit `P-1`. -/
def top (P : ℕ) (f : R[X]) : R[X] := (contract P (X * f)).divX

theorem coeff_top (hP : 0 < P) (f : R[X]) (h : ℕ) :
    (top P f).coeff h = f.coeff (h * P + (P - 1)) := by
  rw [top, coeff_divX, coeff_contract hP.ne', Nat.add_mul, Nat.one_mul,
      show h * P + P = h * P + (P - 1) + 1 by omega, coeff_X_mul]

theorem top_add (hP : 0 < P) (f g : R[X]) : top P (f + g) = top P f + top P g := by
  ext
  simp only [coeff_top hP, coeff_add]

theorem top_mul_C (hP : 0 < P) (f : R[X]) (a : R) : top P (f * C a) = top P f * C a := by
  ext
  simp only [coeff_top hP, coeff_mul_C]

theorem top_mul_X_pow (hP : 0 < P) (f : R[X]) :
    top P (f * X ^ P) = top P f * X := by
  ext n
  cases n with
  | zero =>
    rw [coeff_top hP, coeff_mul_X_pow', Nat.zero_mul, Nat.zero_add,
      ite_eq_right (by omega : ¬ P ≤ P - 1)]
    simp
  | succ n =>
    rw [coeff_top hP, coeff_mul_X, coeff_top hP, Nat.succ_mul, Nat.add_right_comm,
      coeff_mul_X_pow]

theorem top_eq_C (hP : 0 < P) {f : R[X]} (hf : f.natDegree < P) :
    top P f = C (f.coeff (P - 1)) := by
  ext n
  rw [coeff_top hP]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_mul, coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

private theorem top_taylor_small (hP : 0 < P) {f : R[X]} (hf : f.natDegree < P) (x y : R) :
    top P (taylor x f) = taylor y (top P f) := by
  rw [top_eq_C hP (show (taylor x f).natDegree < P by simpa),
    top_eq_C hP hf, taylor_C]
  rcases (show f.natDegree ≤ P - 1 by omega).eq_or_lt with he | he
  · rw [← he, coeff_taylor_natDegree, coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt he, coeff_eq_zero_of_natDegree_lt (by simpa)]

theorem top_taylor (hP : 0 < P) {x y : R}
    (hxy : (X + C x)^P = X^P + C y) (f : R[X]) :
    top P (taylor x f) = taylor y (top P f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, top_add hP, hf, hg, top_add hP, map_add]
  | monomial n a =>
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      rcases lt_or_ge n P with hn|hn
      · exact top_taylor_small hP ((natDegree_monomial_le a).trans_lt hn) x y
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      rw [← C_mul_X_pow_eq_monomial, pow_add, ← mul_assoc,
        C_mul_X_pow_eq_monomial, taylor_mul, taylor_pow, taylor_X, hxy,
        mul_add, top_add hP, top_mul_X_pow hP, top_mul_C hP,
        ih m (by omega), top_mul_X_pow hP, taylor_mul, taylor_X, mul_add]

end

section

variable {R : Type*} [CommRing R] {P : ℕ}

/-  Degree reduction around the anchor `t`. -/
def lower (P : ℕ) (t : R) (f : R[X]) : R[X] := top P ((X - C t)^(P - 1) * f)

theorem natDegree_lower_le (hP : 0 < P) (t : R) {f : R[X]} {d : ℕ}
    (hd : f.natDegree ≤ d * P) : (lower P t f).natDegree ≤ d := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [lower, coeff_top hP]
  apply coeff_eq_zero_of_natDegree_lt
  have h : ((X - C t)^(P-1)).natDegree ≤ P-1 :=
    natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (P-1) (natDegree_X_sub_C_le t))
  have := Nat.mul_lt_mul_of_pos_right hn hP
  exact lt_of_le_of_lt natDegree_mul_le (by omega)

variable (p : ℕ) [Fact p.Prime] [CharP R p]

theorem top_taylor_int (s : ℕ) (x : ℤ) (f : R[X]) :
    top (p^s) (taylor (x : R) f) = taylor (x : R) (top (p^s) f) := by
  apply top_taylor (pow_pos (Fact.out : p.Prime).pos _)
  rw [add_pow_char_pow, ← map_pow]
  have : (x : R)^(p^s) = (x : R) := by
    simpa only [iterateFrobenius_def] using map_intCast (iterateFrobenius R p s) x
  rw [this]

theorem eval_lower (s : ℕ) (t : ℤ) (f : R[X]) :
    (lower (p^s) (t : R) f).eval (t : R) = f.eval (t : R) := by
  rw [← taylor_coeff_zero, lower, ← top_taylor_int,
    coeff_top (pow_pos (Fact.out : p.Prime).pos _), taylor_mul, taylor_pow,
    map_sub, taylor_X, taylor_C, add_sub_cancel_right, Nat.zero_mul,
    mul_comm, coeff_mul_X_pow, taylor_coeff_zero]

/-  Control on the Taylor coefficients after lowering, stated for vector-valued
polynomials represented by their scalar coordinate polynomials. -/
theorem taylor_coeff_lower_mem {V : Type*} (s : ℕ) (t : R) (x : ℤ) (h : ℕ)
    (B : Submodule R (V → R)) (f : V → R[X])
    (hf : ∀ d < (h+1) * p^s, (fun v => (taylor (x : R) (f v)).coeff d) ∈ B) :
    (fun v => (taylor (x : R) (lower (p^s) t (f v))).coeff h) ∈ B := by
  have hP := pow_pos (Fact.out : p.Prime).pos s
  suffices (∑ ij ∈ Finset.antidiagonal (h * p^s + (p^s - 1)),
      (taylor (x : R) ((X - C t) ^ (p^s - 1))).coeff ij.1 •
        (fun v => (taylor (x : R) (f v)).coeff ij.2)) ∈ B by
    refine Set.mem_of_eq_of_mem ?_ this
    funext v
    simp only [lower, ← top_taylor_int, coeff_top hP, taylor_mul, coeff_mul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine B.sum_mem fun ij hij => B.smul_mem _ (hf _ ?_)
  rw [Finset.mem_antidiagonal] at hij
  rw [Nat.succ_mul]
  omega

end

end

end OAI.NumberTheory.ABC.Decoder.Cartier

end
end

-- OAI.NumberTheory.ABC.Decoder.PacketLine
section

/-!
# Interpolation on an elementary line

The orbit data supply a polynomial path anchored at a chosen integer on the
line, with degree control in the Carnot grading and changes of increment
controlled for small weight. Extracting an increment coefficient thus gives
a polynomial section with Taylor coefficients landing in enlarged packets.
We finally lower its degree by a power of Frobenius. See Section 7.2.
-/

noncomputable section
namespace OAI.NumberTheory.ABC.Decoder.Orbit

open MvPolynomial OAI.NumberTheory.ABC.Witt

/-  Read a functional as a combination of coefficient functionals,
on a finite list of polynomials. -/
private theorem combine_mem {ι σ R : Type*} [Fintype ι] [CommSemiring R]
    (f : ι → MvPolynomial σ R) (ψ : MvPolynomial σ R →ₗ[R] R)
    (B : Submodule R (ι → R))
    (h : ∀ n, ψ (monomial n 1) ≠ 0 → (fun i => (f i).coeff n) ∈ B) :
    (fun i => ψ (f i)) ∈ B := by
  classical
  let S := Finset.univ.biUnion fun i => (f i).support
  have hf i : f i = ∑ n ∈ S, (f i).coeff n • monomial n (1 : R) := by
    simp only [← map_smul, smul_eq_mul, mul_one]
    refine (as_sum (f i)).trans (Finset.sum_subset ?_ ?_)
    · intro n hn
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hn⟩
    · intro n _ hn
      rw [notMem_support_iff.mp hn, map_zero]
  have he : (fun i => ψ (f i)) =
      ∑ n ∈ S, ψ (monomial n 1) • (fun i => (f i).coeff n) := by
    funext i
    calc
      _ = ψ (∑ n ∈ S, (f i).coeff n • monomial n 1) := congrArg ψ (hf i)
      _ = _ := by simp [Finset.sum_apply, mul_comm]
  rw [he]
  refine B.sum_mem fun n _ => ?_
  by_cases hz : ψ (monomial n 1) = 0
  · rw [hz, zero_smul]; exact B.zero_mem
  · exact B.smul_mem _ (h _ hz)

variable {p s : ℕ} [Fact p.Prime] [NeZero s] (o : Orbit p s)

/-  A change of increment preserving small-weight lower bounds. -/
private theorem change_mem (q : ℕ) (a : ℝ) (g : G s ℤ)
    (change : Slot s → MvPolynomial (Option (Slot s)) (ZMod p))
    (hc : ∀ v, Low (fun i => Option.elim i 1 (smallWt p)) (smallWt p v) (change v))
    (m : Option (Slot s) →₀ ℕ)
    (hm : Finsupp.weight (fun i => Option.elim i 1 (smallWt p)) m ≤
      a * q * (p : ℝ)^(s-1)) :
    (fun v : Ambient p s q =>
      (aeval change (aeval (o.point g) (monomial v.val (1 : ZMod p)))).coeff m)
      ∈ o.packetSpan q a g := by
  refine combine_mem (fun v : Ambient p s q =>
    aeval (o.point g) (monomial v.val (1 : ZMod p)))
    ((lcoeff (ZMod p) m).comp (aeval change).toLinearMap) (o.packetSpan q a g) ?_
  intro n hn
  have low : Low (smallWt p) (Finsupp.weight (smallWt p) n)
      (monomial n (1 : ZMod p)) := Low.monomial le_rfl
  exact o.gen_mem q a g n (((low.aeval hc) m (mem_support_iff.mpr hn)).trans hm)

variable (q : ℕ) (a σ : ℝ) (g : G s ℤ) (i : Fin s) (t : ℤ)

private def Interpolates (z : Ambient p s q → ZMod p) : Prop :=
  ∃ w : Ambient p s q → Polynomial (ZMod p),
    (∀ v, (w v).natDegree ≤ 4 * s^2 * q) ∧
    (∀ v, (w v).eval (t : ZMod p) = z v) ∧
    ∀ (x : ℤ) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
      (fun v => (Polynomial.taylor (x : ZMod p) (w v)).coeff h)
      ∈ o.packetSpan q (a + σ) (g * simple i x)

private theorem gen_interpolates (m : Aperture p s q a) :
    o.Interpolates q a σ g i t (o.gen q (g * simple i t) m.val) := by
  obtain ⟨path, hd, ht, hx⟩ := o.line g i t
  let M (v : Ambient p s q) := monomial v.val (1 : ZMod p)
  let f (v : Ambient p s q) : Polynomial (ZMod p) :=
    (optionEquivRight _ _ (aeval path (M v))).coeff m.val
  have hP : 0 < p^(s-1) := pow_pos (Fact.out : p.Prime).pos _
  refine ⟨fun v => Cartier.lower (p^(s-1)) (t : ZMod p) (f v), ?_, ?_, ?_⟩
  · intro v
    apply Cartier.natDegree_lower_le hP
    have hMv : Deg (carnot p) ((4*s^2*q*p^(s-1) : ℕ) : ℝ) (M v) := by
      push_cast
      exact Deg.monomial v.property
    exact option_degree_coarse (fun i => zero_le_one.trans (one_le_carnot _ i)) (hMv.aeval hd) _
  · intro v
    rw [Cartier.eval_lower]
    unfold f
    rw [optionEquivRight_eval_coeff, ← AlgHom.comp_apply, comp_aeval,
      show (fun v => aeval (fun j => Option.elim j (C (t : ZMod p)) X) (path v)) = _
        from funext ht]
    rfl
  · intro x h hh
    apply Cartier.taylor_coeff_lower_mem
    intro d hd
    -- Compare expansion along the path at x with expansion at the
    -- mask g * simple i x after a change of increment.
    obtain ⟨change, hc, he⟩ := hx x
    simp only [f, optionEquivRight_taylor_coeff, optionEquivRight_coeff_coeff]
    have he' (u : MvPolynomial (Slot s) (ZMod p)) :
        aeval (fun j => Option.elim j (C (x : ZMod p) + X none) (fun v => X (some v)))
            (aeval path u) =
          aeval change (aeval (o.point (g * simple i x)) u) := by
      simp only [← AlgHom.comp_apply, comp_aeval, he]
    simp only [he']
    refine o.change_mem q _ _ change hc _ ?_
    rw [weight_option, add_mul, add_mul, add_comm (_ * _ * _)]
    apply add_le_add _ m.property
    calc
      (d : ℝ) ≤ ((h : ℝ) + 1) * (p : ℝ)^(s-1) := by exact_mod_cast hd.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (by positivity)

theorem packetSpan_interpolate (z : Ambient p s q → ZMod p)
    (hz : z ∈ o.packetSpan q a (g * simple i t)) :
    ∃ w : Ambient p s q → Polynomial (ZMod p),
      (∀ v, (w v).natDegree ≤ 4 * s^2 * q) ∧
      (∀ v, (w v).eval (t : ZMod p) = z v) ∧
      ∀ (x : ℤ) (h : ℕ), (h : ℝ) + 1 ≤ σ * q →
        (fun v => (Polynomial.taylor (x : ZMod p) (w v)).coeff h)
        ∈ o.packetSpan q (a + σ) (g * simple i x) := by
  induction hz using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨m, rfl⟩ := hy
    exact o.gen_interpolates q a σ g i t m
  | zero =>
    refine ⟨fun _ => 0, by simp, by simp, fun x h _ => ?_⟩
    simp only [map_zero, Polynomial.coeff_zero]
    exact Submodule.zero_mem _
  | add y y' _ _ ih ih' =>
    obtain ⟨w, hd, he, hw⟩ := ih
    obtain ⟨w', hd', he', hw'⟩ := ih'
    refine ⟨fun v => w v + w' v, fun v => ?_, by simp [he, he'], fun x h hh => ?_⟩
    · exact (Polynomial.natDegree_add_le _ _).trans (max_le (hd v) (hd' v))
    · simp only [map_add, Polynomial.coeff_add]
      exact Submodule.add_mem _ (hw x h hh) (hw' x h hh)
  | smul r y _ ih =>
    obtain ⟨w, hd, he, hw⟩ := ih
    refine ⟨fun v => r • w v, fun v => ?_, by simp [Polynomial.eval_smul, he], fun x h hh => ?_⟩
    · exact (Polynomial.natDegree_smul_le _ _).trans (hd v)
    · simp only [map_smul, Polynomial.coeff_smul]
      exact Submodule.smul_mem _ r (hw x h hh)

end OAI.NumberTheory.ABC.Decoder.Orbit

end
end

-- OAI.NumberTheory.ABC.Decoder.PacketRealize
section

/-!
# Packet realization and interpolation from orbit data

This supplies exactly the interface used from Sections 6.2 and 7.2 of the
manuscript.

* `Frame`: desired projection-section identities and the lifting property
  used for robust decoding.
* `Construct`: constructs these by unitriangularity.
* `Line`: interpolation along elementary moves, lowering degree using
  `Cartier`.
* Here: realize the dimension and interpolation requirements `Packet.Strong`
  from `Count` and `Line`.

We work solely with masks in the integral unitriangular group, mapped to
the Witt group for the underlying orbit proofs. We only use normal-form
increments in defining packets. We do not state general coset invariance or
left equivariance of the packets: for the line argument the orbit interface
already compares a path anchored at the chosen integer to expansions at
every integer parameter (by changes of increment); in the transport argument
one can build uniformity under left translation into the path estimates.
-/

namespace OAI.NumberTheory.ABC.Decoder

theorem frame_realize : FrameStatement := by
  intro p s _ _ o q a _ hq ha ha'
  have ha1 : a ≤ 1 := ha'.trans (by norm_num)
  obtain ⟨d⟩ := o.exists_frameData q a ha.le ha1
  refine ⟨d, {
    dim := Ambient.dim p ha ha1 hq
    pop := Ambient.pop p
    line := ?_
  }⟩
  intro σ hσ hσ' hq'
  refine ⟨o.packetSpan q (a + σ), ?_, ?_, ?_⟩
  · intro g
    change LinearMap.range (d.frame g).mulVecLin ≤ _
    rw [Matrix.range_mulVecLin]
    apply Submodule.span_le.mpr
    rintro _ ⟨b, rfl⟩
    exact o.packetSpan_mono q g (le_add_of_nonneg_right hσ.le)
      (o.frame_col_mem q a g d b)
  · intro g
    exact (Nat.cast_le.mpr (o.finrank_packetSpan_le q (a + σ) g)).trans
      (Aperture.grow p ha hσ hσ' hq')
  · intro g i t b
    exact o.packetSpan_interpolate q a σ g i t _ (o.frame_col_mem q a _ d b)

end OAI.NumberTheory.ABC.Decoder

end

-- OAI.NumberTheory.ABC.Decoder.Robust
section

/-!
# Robust decoding (§6)

Apply the transfer operator to each entry of the certificate;
it is linear and preserves constants, so probe differences and
identity comparison satisfy the required residual conditions.
Combine `exists_transfer` and `readJets`.
-/

section

noncomputable section

namespace OAI.NumberTheory.ABC.Decoder

open OAI.NumberTheory.ABC.Witt MvPolynomial Polar OAI.NumberTheory.Transcendence.MatrixApprox
open scoped Kronecker

variable {Row Col : Type} [Fintype Row]

section
variable {α β k : Type} [CommRing k]
  {T : MvPolynomial α k →ₗ[k] MvPolynomial β k}

private theorem transfer_C (hT : T 1 = 1) (c : k) : T (C c) = C c := by
  have : C c = c • (1 : MvPolynomial α k) := by
    rw [Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq]
  rw [this, map_smul, hT, Algebra.smul_def, mul_one, MvPolynomial.algebraMap_eq]

private theorem transfer_mul_C (f : MvPolynomial α k) (c : k) :
    T (f * C c) = T f * C c := by
  simpa only [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_comm (C c)] using map_smul T c f

private theorem transfer_entry (hT : T 1 = 1)
    (F : Matrix Col Row (MvPolynomial α k)) (S : Matrix Row Col k) (d e : Col) (t : k) :
    T ((F * S.map (C (σ := α))) d e - C t) =
      (F.map T * S.map (C (σ := β))) d e - C t := by
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sub, transfer_C hT, map_sum, transfer_mul_C]

private theorem deg_entry {w : α → ℝ} {D : ℝ} (hD : 0 ≤ D)
    (F : Matrix Col Row (MvPolynomial α k)) (hF : ∀ d r, Deg w D (F d r))
    (S : Matrix Row Col k) (d e : Col) (t : k) :
    Deg w D ((F * S.map (C (σ := α))) d e - C t) := by
  rw [Matrix.mul_apply]
  refine Deg.sub (Deg.sum fun r _ => ?_) (Deg.C hD)
  rw [Matrix.map_apply, mul_comm]
  exact (hF d r).C_mul _

private theorem sub_probe (F : Matrix Col Row (MvPolynomial α k)) (S S' : Matrix Row Col k) :
    F * (S - S').map (C (σ := α)) =
      F * S.map (C (σ := α)) - F * S'.map (C (σ := α)) := by
  rw [← Matrix.mul_sub]
  congr 1
  ext; simp
end

variable {s p n q : ℕ} [NeZero s] [Fact p.Prime]
variable {σ L Alt : Type} [Fintype σ] [DecidableEq Col]
variable {A : Fin n → σ → ℤ} {z : L → σ → ℤ}
  {S : L → Alt → Matrix Row Col (ZMod p)} {first : Alt}
  {D degree radius β a : ℝ}

/-  Product with a probe is the target constant matrix up to residuals. -/
private def Reads (q : ℕ) (o : Orbit p s) (g : Fin n → G s ℤ) (radius : ℝ)
    (F : Matrix Col Row (MvPolynomial (Fin n × Slot s) (ZMod p))) (U : Matrix Row Col (ZMod p)) (Y : Matrix Col Col (ZMod p)) : Prop :=
  ∀ d e, Residual q o g radius
    ((F * U.map (C (σ := Fin n × Slot s))) d e - C (Y d e))

private def centers (s : ℕ) [NeZero s] (A : Fin n → σ → ℤ) (z : L → σ → ℤ)
    (mask : Fin n → G s ℤ) (i : L) (j : Fin n) : G s ℤ :=
  mask j * central s (∑ x, A j x * z i x)

private theorem reads_certificate
    (pol : Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)))
    (hD : 0 ≤ D) (hd : degree ≤ D) (target : L)
    (hcert : HasCert (fun i x => (z i x : W p s (ZMod p))) S first target degree radius)
    (o : Orbit p s) (mask : Fin n → G s ℤ) :
    ∃ F : Matrix Col Row (MvPolynomial (Fin n × Slot s) (ZMod p)),
      (∀ i alt, Reads q o (centers s A z mask i) radius F (S i first - S i alt) 0) ∧
      Reads q o (centers s A z mask target) radius F (S target first) 1 := by
  obtain ⟨T, hT, ht⟩ := exists_transfer o mask A pol
  obtain ⟨F, hdeg, hdiff, hid⟩ := hcert
  have hdeg' := fun d r => (hdeg d r).mono hd
  refine ⟨F.map T, ?_, ?_⟩
  · intro i alt d e
    rw [← transfer_entry hT]
    refine ht (z i) _ _ (deg_entry hD F hdeg' _ _ _ _) ?_
    rw [Matrix.zero_apply, map_zero, sub_zero, sub_probe, Matrix.sub_apply, Jet, sub_zero]
    exact hdiff i alt d e
  · intro d e
    rw [← transfer_entry hT]
    refine ht (z target) _ _ (deg_entry hD F hdeg' _ _ _ _) ?_
    simpa only [Jet, sub_zero, Matrix.one_apply, apply_ite C, map_zero, map_one] using hid d e

variable {o : Orbit p s}

private theorem hasDecode_frame
    (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (pol : Polarization A p s D ((s : ℝ) * q * (p : ℝ) ^ (s-1)))
    (hcert : ∀ target, HasCert (fun i x => (z i x : W p s (ZMod p))) S first target degree radius)
    (hD : 0 ≤ D) (hd : degree ≤ D)
    (hr : (a + β * (4 * (s : ℝ)^2)) * n * q * (p : ℝ) ^ (s-1) ≤ radius) :
    HasDecode β S first (testProj p s q a)
      (fun i j mask => fr.frame (mask * central s (∑ x, A j x * z i x))) := by
  intro target mask
  obtain ⟨F, hdiff, hid⟩ := reads_certificate pol hD hd target (hcert target) o mask
  refine ⟨inflate Subtype.val (Aperture.embed ha') F, ?_⟩
  intro i P J hJ hP
  constructor
  · intro alt
    rw [readJets fr ha ha' hr (centers s A z mask i) F _ 0 P J hJ hP (hdiff i alt)]
    simp
  · rintro rfl
    exact readJets fr ha ha' hr _ F _ _ P J hJ hP hid

/-  Robust decoding (§6), for packets coming from an orbit and frame. -/
theorem FrameData.robust
    (fr : FrameData o q a) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    fr.packet.Robust a q := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pol hcert hD hd _ hr
  exact hasDecode_frame fr ha ha' pol hcert hD hd hr

/-  Reduce decoder specification to orbit and frame realization. -/
theorem spec_of_orbit_frame (ho : OrbitStatement) (hf : FrameStatement) : Spec := by
  intro s _ hs a ha ha' q hq
  have both (p : ℕ) [Fact p.Prime] :
      ∃ P : Packet (G s ℤ) p, P.Strong a q ∧ P.Robust a q := by
    obtain ⟨o⟩ := ho p s
    obtain ⟨fr, hfr⟩ := hf p s o q a hs hq ha ha'
    exact ⟨fr.packet, hfr, fr.robust ha.le (ha'.trans (by norm_num))⟩
  choose P hP hd using both
  exact ⟨P, hP, hd⟩

end OAI.NumberTheory.ABC.Decoder

end
end
end

-- OAI.NumberTheory.ABC.Decoder.Main
section

/-!
# Decoder theorem

Here we combine orbit construction, packet/interpolation, and robust decoding
to obtain the specification used in Assembly.
-/

namespace OAI.NumberTheory.ABC.Decoder

/-  Strong packet systems with robust decoding exist for all sufficiently large `q`. -/
theorem decoder : Spec :=
  spec_of_orbit_frame orbitStatement frame_realize

end OAI.NumberTheory.ABC.Decoder

end
end

-- From the 4.36.0 mathematical port, Part063RestoreDecoder.
section
/-
Adapted from OpenAI/math 0a7d702ba75db81ba09de7600adeefcd637588c1
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean
Apache License 2.0, see LICENSE.
Changes for Goldbach and v4.36.0 include regrouping modules, making
instances explicit and updating proofs. Source paths appear below.
-/

-- OAI.NumberTheory.ABC.Cost.TailSplit
section

/-!
# The common kernel requirement

Part of the transport-data interface (Section 8.1).
-/

section

noncomputable section
namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.MatrixApprox (LowRank)

variable {I X Y F : Type} {n : ℕ}

/-  Stack the matrices vertically (shared input space). -/
def vcat (A : I → Matrix Y X F) : Matrix (I × Y) X F :=
  Matrix.of fun p x => A p.1 p.2 x

/- 
The transport discrepancies allow the splitting used in Section 12.1 to estimate
a horizontal flattening rank.

For each channel `j`, all the discrepancies have a common input space. They split into
`E`, bounded in rank *after* stacking the labels (equivalently, the intersection of
the kernels has small codimension), and `E'`, with a stronger rank bound per label.
-/
def HasSplit [Field F] [Fintype X]
    (lam κ B : ℝ) (Δ : I → Fin n → Matrix Y X F) : Prop :=
  ∀ j, ∃ E E' : I → Matrix Y X F,
    (∀ i, Δ i j = E i + E' i) ∧
    LowRank (Real.exp (-lam * B) * Fintype.card X) (vcat E) ∧
    ∀ i, LowRank (Real.exp (-κ * B) * Fintype.card X) (E' i)

end OAI.NumberTheory.ABC.Cost

end
end
end

-- OAI.NumberTheory.ABC.Cost.Data
section

/-!
# Endpoint of transport, starting point of the price argument

Variant of the statement in `assembly:data`, `assembly:impossible`
of *Witt jets, the abc conjecture, and uniform heights on marked curves*.
Here:

* parameters are specialized to master-scale choices;
* arbitrary number fields are allowed (in universe 0 to match the price
  library; this suffices for abc);
* transport matrices are integral and we bound their archimedean
  entries in each channel;
* at arbitrarily large primes we require residue data, including a
  reduction homomorphism to the prime field (no unramified hypothesis);
* the robust decoder is expressed and used in a matrix identity form;
* split error ranks are expressed using vertical concatenation for the
  common-kernel requirement;
* needed probe rank is derived, not hypothesized;
* the initial-height condition (put here on every height, harmless since
  heights are increasing) uses a denominator also including log probe
  column dimension (bounded by log probe row dimension under full column rank).

The obstruction is stated separately as the proposition `NoTransport`.
It is this variant we use on the route to abc; we aren't claiming
to have derived `assembly:impossible` in full generality from it.

The effective argument uses arbitrary label types and pulls the data back
along maps of labels. `LooseProbeData.Wins` imposes separation and saving
at a given label. `NoTransport` requires these at every label of `Fin σ.N`.
-/

section

namespace OAI.NumberTheory.ABC.Cost

open NumberField Filter
open Fintype (card)
open Real (exp log)

/-  Fixed characteristic-zero data. -/
structure Data (K : Type) [Field K] [NumberField K]
    (σ : Scale) (Label : Type := Fin σ.N) extends LooseProbeData K σ Label where
  /-  Transport coordinates, row or column. -/
  D : Type
  /-  Input masks. -/
  Minus : Type
  /-  Output masks. -/
  Plus : Type
  [finD : Fintype D]
  [decD : DecidableEq D]
  [inhD : Nonempty D]
  [finMinus : Fintype Minus]
  [decMinus : DecidableEq Minus]
  [inhMinus : Nonempty Minus]
  [finPlus : Fintype Plus]
  [decPlus : DecidableEq Plus]
  [inhPlus : Nonempty Plus]
  minus : D → Minus
  plus : D → Plus
  even_minus : Transport.EvenFibers minus
  even_plus : Transport.EvenFibers plus
  size_minus : log (card Minus) ≤ σ.B
  size_plus : log (card Plus) ≤ σ.cmask * σ.B
  /-  Transport on one channel at one label. -/
  R : Label → Fin σ.n → Matrix D D ℤ
  det_ne (i j) : (R i j).det ≠ 0
  small (i j y x) : |(R i j y x : ℝ)| ≤ exp (σ.zeta * h i / (4 * σ.n))

namespace Data

instance {K : Type} [Field K] [NumberField K] {σ : Scale} {L : Type} (t : Data K σ L) : Fintype t.D := finD t
instance {K : Type} [Field K] [NumberField K] {σ : Scale} {L : Type} (t : Data K σ L) : DecidableEq t.D := decD t
instance {K : Type} [Field K] [NumberField K] {σ : Scale} {L : Type} (t : Data K σ L) : Nonempty t.D := inhD t
instance {K : Type} [Field K] [NumberField K] {σ : Scale} {L : Type} (t : Data K σ L) : Fintype t.Minus := finMinus t
instance {K : Type} [Field K] [NumberField K] {σ : Scale} {L : Type} (t : Data K σ L) : DecidableEq t.Minus := decMinus t
instance {K : Type} [Field K] [NumberField K] {σ : Scale} {L : Type} (t : Data K σ L) : Nonempty t.Minus := inhMinus t
instance {K : Type} [Field K] [NumberField K] {σ : Scale} {L : Type} (t : Data K σ L) : Fintype t.Plus := finPlus t
instance {K : Type} [Field K] [NumberField K] {σ : Scale} {L : Type} (t : Data K σ L) : DecidableEq t.Plus := decPlus t
instance {K : Type} [Field K] [NumberField K] {σ : Scale} {L : Type} (t : Data K σ L) : Nonempty t.Plus := inhPlus t

variable {K : Type} [Field K] [NumberField K] {σ : Scale}

/-  Pull back the data along a function on labels. -/
noncomputable def restrict {L L' : Type} (d : Data K σ L) (f : L' → L) : Data K σ L' where
  toLooseProbeData := d.toLooseProbeData.restrict f
  R i := d.R (f i)
  det_ne i := d.det_ne (f i)
  small i := d.small (f i)
  __ := d

/-  Residue evidence at a single prime. -/
structure Residue (d : Data K σ) (p : ℕ) [Fact p.Prime] where
  red : 𝓞 K →+* ZMod p
  /-  Ambient space coordinates. -/
  V : Type
  /-  Packet coordinates. -/
  B : Type
  [finV : Fintype V]
  [finB : Fintype B]
  [decV : DecidableEq V]
  [decB : DecidableEq B]
  [inhV : Nonempty V]
  [inhB : Nonempty B]
  aspect : log (card V) ≤ σ.S ^ 5 + log (card B)
  π : Matrix B V (ZMod p)
  Fminus : d.Minus → Matrix V B (ZMod p)
  Fplus : Fin σ.N → Fin σ.n → d.Plus → Matrix V B (ZMod p)
  proj_minus (a) : π * Fminus a = 1
  proj_plus (i j b) : π * Fplus i j b = 1
  split : HasSplit σ.lam σ.kappa σ.B (fun i j =>
    Transport.discrepancy (Fminus ∘ d.minus) (Fplus i j ∘ d.plus)
      (Transport.red p (d.R i j)))
  decode : Decoder.HasDecode σ.beta (fun i a => (d.probe i a).map red) d.first π Fplus

instance {d : Data K σ} {p : ℕ} [Fact p.Prime] (t : Residue d p) : Fintype t.V := Residue.finV t
instance {d : Data K σ} {p : ℕ} [Fact p.Prime] (t : Residue d p) : Fintype t.B := Residue.finB t
instance {d : Data K σ} {p : ℕ} [Fact p.Prime] (t : Residue d p) : DecidableEq t.V := Residue.decV t
instance {d : Data K σ} {p : ℕ} [Fact p.Prime] (t : Residue d p) : DecidableEq t.B := Residue.decB t
instance {d : Data K σ} {p : ℕ} [Fact p.Prime] (t : Residue d p) : Nonempty t.V := Residue.inhV t
instance {d : Data K σ} {p : ℕ} [Fact p.Prime] (t : Residue d p) : Nonempty t.B := Residue.inhB t

variable (d : Data K σ)

/-  Residue evidence at arbitrarily large primes with polynomial growth. -/
def Decodable : Prop :=
  ∃ e : ℕ, ∃ᶠ p : ℕ in atTop, ∃ (_ : Fact p.Prime) (r : d.Residue p), card r.V ≤ p ^ e

/-  Heights sufficiently large relative to dimensions. -/
def Tall (h₀ : ℝ) : Prop :=
  ∀ i, h₀ * (1 + log (card d.Row) + log (card d.Col) + log (card d.D)) ≤ d.h i

end Data

/-  Proposition: incompatibility of transport and saving. -/
def NoTransport : Prop :=
  ∀ σ, ∃ h₀ : ℝ, ∀ (K : Type) [Field K] [NumberField K]
    (d : Data K σ), (∀ i, d.Wins i) → d.Tall h₀ → ¬d.Decodable

end OAI.NumberTheory.ABC.Cost

end
end

-- OAI.NumberTheory.ABC.Cost.Scene
section

/-!
# Four price sites (ABC §11.1)

We use horizontal gap 1 and long gap g; auxiliary sites L0,M0
are the projections of L,M directly below (for positive t).
Negative, zero t also available to use convexity for §11.2.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.Tensor

/-  Shape parameters. -/
structure Scene where
  g : ℝ
  t : ℝ
  gone : 1 ≤ g
  th : t ∈ Set.Icc (-1) 1

namespace Scene

def pt (x y : ℝ) : Plane := !₂[x, y]

variable (s : Scene)

/-  Holder of input masks; one endpoint of the testing wire. -/
def A (_s : Scene) : Plane := pt (-1) 0

/-  Holder of transport columns. -/
def L : Plane := pt 0 s.t

/-  Holder of transport rows, tag and probe column. -/
def M : Plane := pt 1 s.t

/-  Holder of output masks and probe row; other endpoint of the testing wire. -/
def T : Plane := pt (1 + s.g) 0

def sites : Finset Plane := {s.A, s.L, s.M, s.T}

@[simp] lemma A_mem : s.A ∈ s.sites := by simp [sites]

@[simp] lemma L_mem : s.L ∈ s.sites := by simp [sites]

@[simp] lemma M_mem : s.M ∈ s.sites := by simp [sites]

@[simp] lemma T_mem : s.T ∈ s.sites := by simp [sites]

lemma sites_nonempty : s.sites.Nonempty := ⟨_, s.A_mem⟩

def L0 (_s : Scene) : Plane := pt 0 0

def M0 (_s : Scene) : Plane := pt 1 0

/-  Flatten the four sites. Then L,M become L0,M0. -/
def flat : Scene := ⟨s.g, 0, s.gone, by constructor <;> norm_num⟩

/-  Reflection through the abscissa axis. -/
def flip : Scene := ⟨s.g, -s.t, s.gone, by
  constructor <;> linarith only [s.th.1, s.th.2]⟩

lemma mid_L :
    (1 / 2 : ℝ) • s.L + (1 / 2 : ℝ) • s.flip.L = s.flat.L := by
  ext i
  fin_cases i <;> simp [L, pt, flat, flip]

lemma mid_M :
    (1 / 2 : ℝ) • s.M + (1 / 2 : ℝ) • s.flip.M = s.flat.M := by
  ext i
  fin_cases i <;> norm_num [M, pt, flat, flip]

lemma dist_pt (x y x' y' : ℝ) :
    dist (pt x y) (pt x' y') = Real.sqrt ((x' - x) ^ 2 + (y' - y) ^ 2) := by
  rw [dist_comm, EuclideanSpace.dist_eq]
  simp [pt, Fin.sum_univ_two, Real.dist_eq]

lemma dist_AT : dist s.A s.T = 2 + s.g := by
  rw [A, T, dist_pt, sub_self, pow_two (0 : ℝ), zero_mul, add_zero,
      show 1 + s.g - -1 = 2 + s.g by ring]
  exact Real.sqrt_sq (by linarith only [s.gone])

lemma dist_LM : dist s.L s.M = 1 := by
  rw [L, M, dist_pt]
  simp

lemma dist_AL0 : dist s.A s.L0 = 1 := by
  rw [A, L0, dist_pt]
  simp

lemma dist_M0T : dist s.M0 s.T = s.g := by
  rw [M0, T, dist_pt]
  simp [Real.sqrt_sq (show 0 ≤ s.g from zero_le_one.trans s.gone)]

lemma dist_AL : dist s.A s.L = Real.sqrt (1 + s.t ^ 2) := by
  rw [A, L, dist_pt]
  simp

lemma dist_MT : dist s.M s.T = Real.sqrt (s.g ^ 2 + s.t ^ 2) := by
  rw [M, T, dist_pt]
  simp

lemma dist_AM : dist s.A s.M = Real.sqrt (4 + s.t ^ 2) := by
  rw [A, M, dist_pt]
  norm_num

lemma dist_flip_AL : dist s.flip.A s.flip.L = dist s.A s.L := by
  rw [dist_AL, dist_AL]
  simp [flip]

lemma dist_flip_MT : dist s.flip.M s.flip.T = dist s.M s.T := by
  rw [dist_MT, dist_MT]
  simp [flip]

lemma gap {a b : ℝ} (ha : 0 < a) :
    Real.sqrt (a ^ 2 + b ^ 2) - a ∈ Set.Icc 0 (b ^ 2 / (2 * a)) := by
  constructor
  · rw [sub_nonneg]
    exact (Real.sqrt_sq ha.le).symm.trans_le
      (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
  · refine (le_div_iff₀ (by positivity : 0 < 2 * a)).mpr ?_
    linarith only [sq_nonneg (Real.sqrt (a ^ 2 + b ^ 2) - a),
      Real.sq_sqrt (show 0 ≤ a ^ 2 + b ^ 2 by positivity)]

lemma al : dist s.A s.L - 1 ∈ Set.Icc 0 (s.t ^ 2 / 2) := by
  rw [dist_AL]
  simpa using gap (b := s.t) zero_lt_one

lemma mt : dist s.M s.T - s.g ∈ Set.Icc 0 (s.t ^ 2 / (2 * s.g)) := by
  rw [dist_MT]
  exact gap (zero_lt_one.trans_le s.gone)

lemma mt' : (dist s.M s.T - s.g) * s.g ≤ s.t ^ 2 / 2 := by
  have := s.mt.2
  rw [← div_div, le_div_iff₀ (zero_lt_one.trans_le s.gone)] at this
  exact this

lemma am : 2 + s.t ^ 2 / 5 ≤ dist s.A s.M := by
  rw [dist_AM]
  refine Real.le_sqrt_of_sq_le ?_
  have h : s.t ^ 2 ≤ 1 := by
    linarith only [mul_nonneg (sub_nonneg.mpr s.th.1) (sub_nonneg.mpr s.th.2)]
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg s.t), sq_nonneg s.t]

/-  Shape at master scale S. -/
def ofScale (S : ℝ) (hS : 1 ≤ S) : Scene :=
  have hs : 1 ≤ S ^ 40 := one_le_pow₀ hS
  ⟨S ^ 20, 1 / S ^ 40, one_le_pow₀ hS,
    (show 0 ≤ 1 / S ^ 40 from by positivity).trans' (by norm_num),
    (div_le_one (zero_lt_one.trans_le hs)).mpr hs⟩

end Scene
end OAI.NumberTheory.ABC.Cost

end
end
end

-- OAI.NumberTheory.ABC.Cost.Stack
section

/-!
# Stack tensors

Definitions for §§11–12. We use one fixed tag space for all stacks
(the product of labels with altertives) and zero padding, including
for the distinguished block C.
-/

section
noncomputable section

namespace OAI.NumberTheory.ABC

/-  Sites chosen from the master scale. -/
def Scale.scene (σ : Scale) : Cost.Scene :=
  .ofScale σ.S (le_trans (by norm_num : (1 : ℝ) ≤ 10 ^ 10) σ.hS)

namespace Cost.Data
open NumberField OAI.NumberTheory.Transcendence.Tensor
open Fintype (card)
open Real (log)

variable {K : Type} [Field K] [NumberField K] {σ : Scale} (d : Data K σ)

abbrev MinusN := Fin σ.n → d.Minus
abbrev PlusN := Fin σ.n → d.Plus
abbrev DN := Fin σ.n → d.D

/-  M holds tag (label and altertive), transport row and probe column. -/
abbrev MLeg := Fin σ.N × d.Alt × d.DN × d.Col

/-  Masks at A, transport column at L, M leg as above, masks at T. -/
abbrev Base := d.MinusN × d.DN × d.MLeg × d.PlusN

/-  Indices of a stack. Keep probe row at T as well. -/
abbrev X := d.Base × d.Row

def baseLayout : Layout Plane d.Base :=
  (Layout.atom σ.scene.A _).prod
    ((Layout.atom σ.scene.L _).prod
      ((Layout.atom σ.scene.M _).prod (.atom σ.scene.T _)))

def layout : Layout Plane d.X :=
  d.baseLayout.prod (.atom σ.scene.T _)

/-  A probe contribution inserted into each tag. -/
abbrev Blocks := Fin σ.N → d.Alt → Matrix d.Row d.Col (𝓞 K)

/-  Stack at M. Coefficients vanish unless the masks match; on matching
masks they are transport coefficient times probe contribution. -/
def stack (z : d.Blocks) : d.X → 𝓞 K :=
  fun ((a, x, (i, l, y, c), b), r) =>
    if a = d.minus ∘ x ∧ b = d.plus ∘ y then
      (∏ j, (d.R i j (y j) (x j) : 𝓞 K)) * z i l r c
    else 0

/-  Differences from the first probe, stacked over the first j labels. -/
def old (j : ℕ) : d.Blocks :=
  fun i l => if i.val < j then d.probe i d.first - d.probe i l else 0

/-  Singleton tag at a given target and the first altertive. -/
def spike (target : Fin σ.N) (z : Matrix d.Row d.Col (𝓞 K)) : d.Blocks :=
  fun i l => if i = target ∧ l = d.first then z else 0

/-  Tensor accumulating probe differences. -/
def U (j : ℕ) : d.X → 𝓞 K :=
  d.stack (d.old j)

/-  Tensor holding the first probe at the target. -/
def C (target : Fin σ.N) : d.X → 𝓞 K :=
  d.stack (d.spike target (d.probe target d.first))

/-  Reference price: mask wires AL and MT, transport wire LM,
and probe-row wire MT (here use row rather than column dimension). -/
def P : ℝ :=
  dist σ.scene.A σ.scene.L * log (card d.MinusN) +
  dist σ.scene.L σ.scene.M * log (card d.DN) +
  dist σ.scene.M σ.scene.T * log (card d.PlusN) +
  dist σ.scene.M σ.scene.T * log (card d.Row)

/-! ## Basic lemmas -/

lemma layout_supp : d.layout.supp ⊆ σ.scene.sites := by
  unfold layout baseLayout
  repeat' first
  | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
  | refine (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ?_)
  all_goals simp

lemma stack_apply (z : d.Blocks) (a x i l y c b r) :
    d.stack z ((a, x, (i, l, y, c), b), r) =
      if a = d.minus ∘ x ∧ b = d.plus ∘ y then
        (∏ j, (d.R i j (y j) (x j) : 𝓞 K)) * z i l r c
      else 0 := rfl

/-  Entry rule after embedding into K or reducing. -/
lemma map_stack_apply {A : Type} [CommRing A] (f : 𝓞 K →+* A)
    (z : d.Blocks) (a x i l y c b r) :
    (f ∘ d.stack z) ((a, x, (i, l, y, c), b), r) =
      if a = d.minus ∘ x ∧ b = d.plus ∘ y then
        (∏ j, (d.R i j (y j) (x j) : A)) * f (z i l r c)
      else 0 := by
  simp only [Function.comp_apply, stack_apply, apply_ite f, map_mul, map_prod,
    map_intCast, map_zero]

end Cost.Data
end OAI.NumberTheory.ABC

end
end
end

-- OAI.NumberTheory.ABC.Cost.StackBoundInterface
section

/-!
# Uniform price bounds for stacks: interface

Corollary of StackBound.Spec, specialized to the parameters actually used.
-/

section

namespace OAI.NumberTheory.ABC.Cost

open NumberField OAI.NumberTheory.ExtendedRiemannHypothesis

namespace Data
variable {K : Type} [Field K] [NumberField K] {σ : Scale}

/-  Benchmark interval condition for a stack over the ring of integers. -/
structure InRange (d : Data K σ) (H : ColdPrice K) (z : d.X → 𝓞 K) : Prop where
  ne : algebraMap (𝓞 K) K ∘ z ≠ 0
  lower : d.P - 3 * σ.n * σ.S ^ 120 ≤ H.real d.layout (algebraMap (𝓞 K) K ∘ z)
  upper : H.real d.layout (algebraMap (𝓞 K) K ∘ z) ≤ d.P

end Data

/-  Uniform price bound for stacks.
Probe ranks are needed here; we use `Decodable` to obtain them. -/
def BoundSpec : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {σ : Scale}
    (d : Data K σ) (H : ColdPrice K), d.Decodable →
    (∀ j, 0 < j → d.InRange H (d.U j)) ∧
    ∀ i, d.InRange H (d.C i)

end OAI.NumberTheory.ABC.Cost

end
end

-- OAI.NumberTheory.ABC.Cost.Tail
section

/-!
# The stacked error array in one test

Definitions for Section 12.1 of “Witt jets, the abc conjecture, and uniform heights
on marked curves”. We use one array for both tests: we stack *all* labels, and can
select any substack by a local map at M.
-/

section

noncomputable section
namespace OAI.NumberTheory.ABC.Cost

open OAI.NumberTheory.Transcendence.MatrixApprox (piKronecker)

variable {I D b V A C F : Type} [Field F] {n : ℕ}

/-  The high-discrepancy tail of `piKronecker f`, expanded around `g`. -/
def tail (β : ℝ) (f g : Fin n → Matrix V b F) :
    Matrix (Fin n → V) (Fin n → b) F :=
  ∑ J : Finset (Fin n) with β * n < J.card,
    piKronecker (J.piecewise (f - g) g)

/-  Indices of the four sites in order: A (packet input), L (transport column),
M (label and transport row), T (packet output). -/
abbrev TailIdx (n : ℕ) (I D b V : Type) :=
  (Fin n → b) × (Fin n → D) × (I × (Fin n → D)) × (Fin n → V)

/-  The error array, before copying masks, inserting probes or decoding.
For each label and each transport coefficient, put that coefficient times
the high-discrepancy tail of the input packet sections expanded around
the output packet sections. -/
def tailTensor (β : ℝ) (m : D → A) (l : D → C) (R : I → Fin n → Matrix D D F)
    (f : A → Matrix V b F) (g : I → Fin n → C → Matrix V b F) :
    TailIdx n I D b V → F :=
  fun (a, x, (i, y), v) =>
    (∏ j, R i j (y j) (x j)) *
      tail β (fun j => f (m (x j))) (fun j => g i j (l (y j))) v a

end OAI.NumberTheory.ABC.Cost

end
end
end

-- OAI.NumberTheory.ABC.Cost.TailStackRank
section

/-!
# Rank control for a stacked tail

Linear-algebra lemma for the Horizontal rank paragraph of Section 12.1.

There are input and output matrices for each label `i` and channel `j`. Form the
high-discrepancy tail (in the channels) for each label and stack all these tails.
The key point is to bound the rank *of the stack*. Summing bounds for the individual
labels would pay a factor equal to the number of labels, which is enormous.

Suppose each discrepancy (difference of input and output) is a sum of two errors:
* A common error of low rank even after stacking labels.
* A tiny error of extremely low rank at each label.

Split each term in the tail using the two errors. Either enough channels use the tiny
error (in which case we can afford to estimate each label separately), or enough channels
use the common error. In the latter case we estimate the tensor product of stacks: our
desired stack of tensor products is a submatrix and thus also satisfies the rank bound.

We use a bound of `2^n * 2^n` on the number of patterns (rather than `3^n`), since
we split at *all* channels, using zero for one of the summands at channels with no
discrepancy. The extra slack does not matter at our scales.

For rank calculus over a field we reuse the `LowRank` and `piKronecker` API in
`Transcendence.MatrixApprox`.
-/

namespace OAI.NumberTheory.ABC.Cost

open Finset OAI.NumberTheory.Transcendence.MatrixApprox
open Real (exp)

variable {I X Y F : Type} [Field F] {n : ℕ}

/-  Stacking commutes with a finite sum. -/
private theorem vcat_sum {K : Type} (s : Finset K) (A : I → K → Matrix Y X F) :
    vcat (fun i => ∑ k ∈ s, A i k) = ∑ k ∈ s, vcat (fun i => A i k) := by
  ext
  simp only [vcat, Matrix.of_apply, Matrix.sum_apply]

variable [Fintype X]

/-  Summing at most 2^n equal rank bounds. -/
private theorem rank_sum_sets {s : Finset (Finset (Fin n))}
    {A : Finset (Fin n) → Matrix Y X F} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ K ∈ s, LowRank r (A K)) :
    LowRank (2 ^ n * r) (∑ K ∈ s, A K) := by
  apply (LowRank.finset_sum (r := fun _ => r) h).mono
  rw [sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hr
  exact_mod_cast (show s.card ≤ 2 ^ n from by simpa using s.card_le_univ)

variable [Fintype Y]

/-  A bound on each label yields a bound on the stack, paying the number of labels. -/
private theorem rank_vcat [Fintype I] {A : I → Matrix Y X F} {r : ℝ}
    (h : ∀ i, LowRank r (A i)) :
    LowRank (Fintype.card I * r) (vcat A) := by
  classical
  let D : Matrix (X × I) X F := .of fun p x => if p.1 = x then 1 else 0
  have hv : vcat A = (Matrix.blockDiagonal A * D).submatrix Prod.swap id := by
    ext ⟨i, y⟩ x
    simp [vcat, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply, D]
  rw [hv]
  simpa only [sum_const, card_univ, nsmul_eq_mul] using
    ((LowRank.blockDiagonal (r := fun _ => r) h).mul_right D).submatrix Prod.swap id

/-  Relative ranks multiply: many small factors give a big saving. -/
private theorem rank_prod {r d : ℝ} (hd : d ≤ 0)
    {J : Finset (Fin n)} (hJ : r ≤ J.card) {A : Fin n → Matrix Y X F}
    (h : ∀ j ∈ J, LowRank (exp d * Fintype.card X) (A j)) :
    LowRank (exp (r * d) * (Fintype.card X : ℝ) ^ n) (piKronecker A) := by
  have ha (j : Fin n) :
      LowRank ((if j ∈ J then exp d else 1) * Fintype.card X) (A j) := by
    split
    · exact h j ‹_›
    · rw [one_mul]; exact LowRank.width _
  apply (LowRank.piKronecker ha).mono
  rw [prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, prod_const, card_univ,
    Fintype.card_fin, ← Real.exp_nat_mul]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hJ hd)) (by positivity)

variable [Fintype I] {r d d' : ℝ}

/-  Product with small *stacked* ranks at some channels. -/
private theorem rank_vcat_prod (hd : d ≤ 0)
    {J : Finset (Fin n)} (hJ : r ≤ J.card) {A : I → Fin n → Matrix Y X F}
    (h : ∀ j ∈ J, LowRank (exp d * Fintype.card X) (vcat (fun i => A i j))) :
    LowRank (exp (r * d) * (Fintype.card X : ℝ) ^ n)
      (vcat (fun i => piKronecker (A i))) := by
  -- The stack of products is a submatrix of the product of stacks:
  -- keep rows with the same label at every channel.
  have eqn : vcat (fun i => piKronecker (A i)) =
      (piKronecker (fun j => vcat (fun i => A i j))).submatrix (fun p j => (p.1, p.2 j)) id :=
    rfl
  rw [eqn]
  exact (rank_prod hd hJ h).submatrix _ _

/-  Rank bound for one split pattern. K selects channels taking the tiny
factor T; channels outside K take C, known to obey a common rank bound at J. -/
private theorem rank_piece (hd : d ≤ 0) (hd' : d' ≤ 0)
    (hcost : Fintype.card I * exp (r * d') ≤ exp (r * d))
    {J : Finset (Fin n)} (hJ : 2 * r ≤ J.card)
    (C T : I → Fin n → Matrix Y X F)
    (hC : ∀ j ∈ J, LowRank (exp d * Fintype.card X) (vcat (fun i => C i j)))
    (hT : ∀ i j, LowRank (exp d' * Fintype.card X) (T i j)) (K : Finset (Fin n)) :
    LowRank (exp (r * d) * (Fintype.card X : ℝ) ^ n)
      (vcat (fun i => piKronecker (K.piecewise (T i) (C i)))) := by
  by_cases hK : r ≤ K.card
  · -- Many tiny errors: pay the number of labels.
    have each (i : I) : LowRank (exp (r * d') * (Fintype.card X : ℝ) ^ n)
        (piKronecker (K.piecewise (T i) (C i))) := by
      apply rank_prod hd' hK
      intro j hj
      simpa [hj] using hT i j
    apply (rank_vcat each).mono
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcost (by positivity)
  · -- Many common errors: use the stack rank directly.
    have large : r ≤ (J \ K).card := by
      have : (J.card : ℝ) ≤ (J \ K).card + (K.card : ℝ) := by
        exact_mod_cast (J.card_sdiff_add_card_inter K).symm.le.trans
          (Nat.add_le_add (le_refl _) (card_le_card inter_subset_right))
      linarith only [hJ, this, hK]
    apply rank_vcat_prod hd large
    intro j hj
    simpa [(mem_sdiff.mp hj).2] using hC j (mem_sdiff.mp hj).1

/-  Rank bound for one choice of discrepancy channels J in the expansion
around G. At these channels the factors Δ allow a common + tiny splitting. -/
private theorem rank_outer (hd : d ≤ 0) (hd' : d' ≤ 0)
    (hcost : Fintype.card I * exp (r * d') ≤ exp (r * d))
    {J : Finset (Fin n)} (hJ : 2 * r ≤ J.card)
    (Δ G : I → Fin n → Matrix Y X F)
    (hsplit : ∀ j, ∃ E E' : I → Matrix Y X F, (∀ i, Δ i j = E i + E' i) ∧
      LowRank (exp d * Fintype.card X) (vcat E) ∧
      ∀ i, LowRank (exp d' * Fintype.card X) (E' i)) :
    LowRank (2 ^ n * (exp (r * d) * (Fintype.card X : ℝ) ^ n))
      (vcat (fun i => piKronecker (J.piecewise (Δ i) (G i)))) := by
  choose E E' hΔ hE hE' using hsplit
  -- Use zero as the tiny summand outside J.
  let C i := J.piecewise (fun j => E j i) (G i)
  let T i := J.piecewise (fun j => E' j i) 0
  have hC (j) (hj : j ∈ J) :
      LowRank (exp d * Fintype.card X) (vcat (fun i => C i j)) := by
    simpa [C, hj] using hE j
  have hT (i j) : LowRank (exp d' * Fintype.card X) (T i j) := by
    by_cases hj : j ∈ J
    · simpa [T, hj] using hE' j i
    · simp only [T, piecewise_eq_of_notMem J _ _ hj, Pi.zero_apply]
      exact LowRank.zero.mono (by positivity)
  have eqn (i) : piKronecker (J.piecewise (Δ i) (G i)) =
      ∑ K : Finset (Fin n), piKronecker (K.piecewise (T i) (C i)) := by
    have : J.piecewise (Δ i) (G i) = T i + C i := by
      funext j
      by_cases hj : j ∈ J <;> simp [hj, C, T, hΔ, add_comm]
    rw [this]
    exact piKroneckerMulti.map_add_univ (T i) (C i)
  rw [funext eqn, vcat_sum]
  exact rank_sum_sets (by positivity)
    (fun K _ => rank_piece hd hd' hcost hJ C T hC hT K)

/-  The stack-rank bound. Here `r` is the threshold between few and many selected
factors (typically half of βn), and `hcost` says why we can afford the number of labels
in the many-tiny-errors case. The overhead `2 * n` absorbs counting the patterns. -/
theorem HasSplit.rank_stack_tail {β lam κ B : ℝ} (P Q : I → Fin n → Matrix Y X F)
    (hsplit : HasSplit lam κ B (fun i j => P i j - Q i j))
    (hd : -lam * B ≤ 0) (hd' : -κ * B ≤ 0) (hr : 2 * r ≤ β * n)
    (hcost : Fintype.card I * exp (r * (-κ * B)) ≤ exp (r * (-lam * B))) :
    LowRank (exp (2 * n + r * (-lam * B)) * (Fintype.card X : ℝ) ^ n)
      (vcat (fun i => tail β (P i) (Q i))) := by
  unfold tail
  rw [vcat_sum]
  refine (rank_sum_sets ?_ (fun J hj =>
    rank_outer hd hd' hcost (hr.trans (mem_filter.mp hj).2.le)
      (fun i => P i - Q i) Q hsplit)).mono ?_
  · positivity
  · rw [← mul_assoc, ← mul_assoc, Real.exp_add]
    have h2 : (2 : ℝ)^n ≤ exp n := by
      simpa [← Real.exp_nat_mul] using
        (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
          (by linarith only [Real.add_one_le_exp 1] : (2 : ℝ) ≤ exp 1) n)
    rw [two_mul (n : ℝ), Real.exp_add]
    gcongr

end OAI.NumberTheory.ABC.Cost

end

-- OAI.NumberTheory.ABC.Cost.RestoreDecoder
section

/-!
# Decode a packet input up to the stacked tail error

Section 12.1 expands a tensor product of packet inputs as output plus discrepancy in
each channel. Here we **factor out** the transport scalar for each fixed block, so
expand directly with the two packet *sections*. We also modify the decoder, by
postcomposing its probe output with the target probe, so in the ideal match that probe
is restored verbatim.

`Robust` is a specification for this modified decoder. The main identity
`decode_minus` says all but the high-discrepancy terms decode to the ideal output,
because discrepancies project to zero.
-/

section

noncomputable section

open OAI.NumberTheory.Transcendence.MatrixApprox
open Matrix
open scoped Kronecker

namespace OAI.NumberTheory.ABC.Cost.Restore

variable {F : Type} [Field F]
variable {n : ℕ} {B V H d : Type}

private lemma sum_left {I : Type} (s : Finset I) (A : I → Matrix V B F) (P : Matrix H d F) :
    (∑ i ∈ s, A i) ⊗ₖ P = ∑ i ∈ s, A i ⊗ₖ P :=
  map_sum ((kroneckerBilinear (R := F)).flip P) A s

private lemma split_tail (minus plus : Fin n → Matrix V B F) (β : ℝ) :
    piKronecker minus =
    (∑ J : Finset (Fin n) with (J.card : ℝ) ≤ β * n,
      piKronecker (J.piecewise (minus - plus) plus)) + tail β minus plus := by
  rw [add_comm]
  have h := Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun J : Finset (Fin n) => β * n < J.card)
    (fun J => piKronecker (J.piecewise (minus - plus) plus))
  simp only [not_lt] at h
  refine Eq.trans ?_ h.symm
  simpa only [piKroneckerMulti_apply, sub_add_cancel] using
    piKroneckerMulti.map_add_univ (minus - plus) plus

variable [Fintype V] [Fintype H]

/-  A decoder D reads packet outputs plus probe columns; with up to βn arbitrary
packet inputs it projects the packets and turns probe P into Q. -/
def Robust (β : ℝ)
    (D : Matrix ((Fin n → B) × H) ((Fin n → V) × H) F) (π : Matrix B V F)
    (plus : Fin n → Matrix V B F) (P Q : Matrix H d F) : Prop :=
  ∀ (g : Fin n → Matrix V B F) (J : Finset (Fin n)), (J.card : ℝ) ≤ β * n →
    (∀ j ∉ J, g j = plus j) →
    D * (piKronecker g ⊗ₖ P) = piKronecker (fun j => π * g j) ⊗ₖ Q

/-  Decoding the packet *input* with probe P. The result differs from projected
packets with probe Q by exactly the high-discrepancy tail decoded with P. -/
lemma decode_minus [DecidableEq B]
    {β : ℝ} (hβ : 0 ≤ β)
    {D : Matrix ((Fin n → B) × H) ((Fin n → V) × H) F} {π : Matrix B V F}
    {minus plus : Fin n → Matrix V B F} (hm : ∀ j, π * minus j = 1)
    (hp : ∀ j, π * plus j = 1) {P Q : Matrix H d F}
    (rob : Robust β D π plus P Q) :
    D * (piKronecker minus ⊗ₖ P) = (1 ⊗ₖ Q) + D * (tail β minus plus ⊗ₖ P) := by
  have he : ((∅ : Finset (Fin n)).card : ℝ) ≤ β * n := by
    simpa using mul_nonneg hβ (Nat.cast_nonneg n)
  rw [split_tail minus plus β, add_kronecker, Matrix.mul_add, add_left_inj, sum_left,
    Matrix.mul_sum]
  refine (Finset.sum_eq_single_of_mem ∅
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩) ?_).trans ?_
  · intro J hJ hne
    rw [rob _ J (Finset.mem_filter.1 hJ).2
      (fun _ hj => Finset.piecewise_eq_of_notMem _ _ _ hj)]
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    rw [piKronecker_eq_zero _ (i := j), zero_kronecker]
    rw [Finset.piecewise_eq_of_mem _ _ _ hj, Pi.sub_apply, Matrix.mul_sub, hm, hp, sub_self]
  · rw [Finset.piecewise_empty, rob _ ∅ he (fun _ _ => rfl), funext hp, piKronecker_one]

variable {β : ℝ} {π : Matrix B V F}

lemma Robust.zero (D : Matrix ((Fin n → B) × H) ((Fin n → V) × H) F)
    (plus : Fin n → Matrix V B F) :
    Robust β D π plus (0 : Matrix H d F) 0 := by
  intro g J _ _
  rw [kronecker_zero, Matrix.mul_zero, kronecker_zero]

/-  From robust decoding, postcompose with the target probe to restore it. -/
lemma restoring_decoder [Fintype B] [Fintype d] [DecidableEq d]
    {I J C : Type} {S : I → J → Matrix H d F} {first : J}
    {g : I → Fin n → C → Matrix V B F}
    (h : Decoder.HasDecode β S first π g)
    (target : I) (δ : Fin n → C) :
    ∃ D : Matrix ((Fin n → B) × H) ((Fin n → V) × H) F,
      (∀ i j, Robust β D π (fun k => g i k (δ k)) (S i first - S i j) 0) ∧
      Robust β D π (fun k => g target k (δ k)) (S target first) (S target first) := by
  classical
  obtain ⟨dec, hd⟩ := h target δ
  refine ⟨(1 ⊗ₖ S target first) * dec, ?_, ?_⟩
  · intro i j P E hE hP
    rw [Matrix.mul_assoc, (hd i P E hE hP).1 j, Matrix.mul_zero, kronecker_zero]
  · intro P E hE hP
    rw [Matrix.mul_assoc, (hd target P E hE hP).2 rfl, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one]

end OAI.NumberTheory.ABC.Cost.Restore

end
end
end
end

