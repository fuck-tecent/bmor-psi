import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Dart
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.Chain
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.SplitIfs

-- Adapted from Alex Gu's Grunbaum–Nash-Williams formalization.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/1e2125380378bbc64f20a7c2848604f490f4463f/grunbaum-nash-williams/lean
-- SPDX-License-Identifier: Apache-2.0. Modified grouping, imports and declarations.

section Source_TorusLattice
namespace GNW.Lattice

 

 
def det (x y : ℤ × ℤ) : ℤ := x.1 * y.2 - x.2 * y.1

 
def Primitive (x : ℤ × ℤ) : Prop := Int.gcd x.1 x.2 = 1

section detLemmas

variable (x y z : ℤ × ℤ) (t : ℤ)

@[simp] lemma det_self : det x x = 0 := by unfold det; ring

lemma det_comm : det y x = -det x y := by unfold det; ring

@[simp] lemma det_add_left : det (x + y) z = det x z + det y z := by
  simp only [det, Prod.fst_add, Prod.snd_add]; ring

@[simp] lemma det_add_right : det x (y + z) = det x y + det x z := by
  simp only [det, Prod.fst_add, Prod.snd_add]; ring

@[simp] lemma det_sub_left : det (x - y) z = det x z - det y z := by
  simp only [det, Prod.fst_sub, Prod.snd_sub]; ring

@[simp] lemma det_sub_right : det x (y - z) = det x y - det x z := by
  simp only [det, Prod.fst_sub, Prod.snd_sub]; ring

@[simp] lemma det_neg_left : det (-x) y = -det x y := by
  simp only [det, Prod.fst_neg, Prod.snd_neg]; ring

@[simp] lemma det_neg_right : det x (-y) = -det x y := by
  simp only [det, Prod.fst_neg, Prod.snd_neg]; ring

@[simp] lemma det_smul_left : det (t • x) y = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

@[simp] lemma det_smul_right : det x (t • y) = t * det x y := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

@[simp] lemma det_zero_left : det 0 x = 0 := by simp [det]

@[simp] lemma det_zero_right : det x 0 = 0 := by simp [det]

end detLemmas

 
lemma plucker (u v g w : ℤ × ℤ) :
    det u v * det g w + det v g * det u w + det g u * det v w = 0 := by
  unfold det; ring

 
lemma decomp {T Γ : ℤ × ℤ} (h : det T Γ = 1) (X : ℤ × ℤ) :
    X = det X Γ • T + det T X • Γ := by
  unfold det at h ⊢
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    linear_combination (-X.1) * h
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination (-X.2) * h

lemma bezout {Γ : ℤ × ℤ} (h : Primitive Γ) : ∃ α β : ℤ, Γ.1 * α + Γ.2 * β = 1 := by
  refine ⟨Γ.1.gcdA Γ.2, Γ.1.gcdB Γ.2, ?_⟩
  have h1 := Int.gcd_eq_gcd_ab Γ.1 Γ.2
  have h2 : Int.gcd Γ.1 Γ.2 = 1 := h
  rw [h2, Nat.cast_one] at h1
  exact h1.symm

 
lemma exists_det_eq_one {Γ : ℤ × ℤ} (h : Primitive Γ) : ∃ E, det Γ E = 1 := by
  obtain ⟨α, β, hb⟩ := bezout h
  exact ⟨(-β, α), by simp only [det]; linear_combination hb⟩

 
lemma eq_smul_of_det_eq_zero {Γ V : ℤ × ℤ} (h : Primitive Γ) (hV : det V Γ = 0) :
    ∃ t : ℤ, V = t • Γ := by
  obtain ⟨α, β, hb⟩ := bezout h
  unfold det at hV
  refine ⟨α * V.1 + β * V.2, ?_⟩
  ext
  · simp only [Prod.smul_fst, smul_eq_mul]
    linear_combination (-V.1) * hb + β * hV
  · simp only [Prod.smul_snd, smul_eq_mul]
    linear_combination (-V.2) * hb - α * hV

lemma Primitive.ne_zero {Γ : ℤ × ℤ} (h : Primitive Γ) : Γ ≠ 0 := by
  rintro rfl
  have : Int.gcd (0 : ℤ) 0 = 1 := h
  simp at this

@[simp] lemma primitive_neg {Γ : ℤ × ℤ} : Primitive (-Γ) ↔ Primitive Γ := by
  simp only [Primitive, Prod.fst_neg, Prod.snd_neg, Int.neg_gcd, Int.gcd_neg]

lemma eq_zero_of_smul_eq_zero {t : ℤ} {Γ : ℤ × ℤ} (hΓ : Γ ≠ 0) (h : t • Γ = 0) : t = 0 := by
  have h1 : t * Γ.1 = 0 := by
    have := congrArg Prod.fst h
    rwa [Prod.smul_fst, smul_eq_mul, Prod.fst_zero] at this
  have h2 : t * Γ.2 = 0 := by
    have := congrArg Prod.snd h
    rwa [Prod.smul_snd, smul_eq_mul, Prod.snd_zero] at this
  by_contra ht
  apply hΓ
  have e1 : Γ.1 = 0 := (mul_eq_zero.mp h1).resolve_left ht
  have e2 : Γ.2 = 0 := (mul_eq_zero.mp h2).resolve_left ht
  exact Prod.ext e1 e2

lemma smul_cancel {t t' : ℤ} {Γ : ℤ × ℤ} (hΓ : Γ ≠ 0) (h : t • Γ = t' • Γ) : t = t' := by
  have : (t - t') • Γ = 0 := by rw [sub_smul, h, sub_self]
  linarith [eq_zero_of_smul_eq_zero hΓ this]

 
lemma exists_primitive {V : ℤ × ℤ} (hV : V ≠ 0) :
    ∃ g : ℤ, 0 < g ∧ g = (Int.gcd V.1 V.2 : ℤ) ∧ ∃ P, Primitive P ∧ V = g • P := by
  have hpos : 0 < Int.gcd V.1 V.2 := by
    rw [Int.gcd_pos_iff]
    by_contra hc
    push Not at hc
    exact hV (Prod.ext hc.1 hc.2)
  refine ⟨Int.gcd V.1 V.2, by exact_mod_cast hpos, rfl,
    (V.1 / Int.gcd V.1 V.2, V.2 / Int.gcd V.1 V.2), Int.gcd_div_gcd_div_gcd hpos, ?_⟩
  ext
  · simp only [Prod.smul_fst, smul_eq_mul]
    exact (Int.mul_ediv_cancel' (Int.gcd_dvd_left V.1 V.2)).symm
  · simp only [Prod.smul_snd, smul_eq_mul]
    exact (Int.mul_ediv_cancel' (Int.gcd_dvd_right V.1 V.2)).symm

lemma gcd_smul_primitive {g : ℤ} (hg : 0 ≤ g) {P : ℤ × ℤ} (hP : Primitive P) :
    (Int.gcd (g • P).1 (g • P).2 : ℤ) = g := by
  have hP' : Int.gcd P.1 P.2 = 1 := hP
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Int.gcd_mul_left, hP', mul_one]
  exact Int.natAbs_of_nonneg hg

 

lemma gcd_dvd_gcd_map (f : ℤ × ℤ →+ ℤ × ℤ) (X : ℤ × ℤ) :
    Int.gcd X.1 X.2 ∣ Int.gcd (f X).1 (f X).2 := by
  obtain ⟨P, hP⟩ : ∃ P : ℤ × ℤ, X = (Int.gcd X.1 X.2 : ℤ) • P :=
    ⟨(X.1 / Int.gcd X.1 X.2, X.2 / Int.gcd X.1 X.2), by
      ext
      · simp only [Prod.smul_fst, smul_eq_mul]
        exact (Int.mul_ediv_cancel' (Int.gcd_dvd_left X.1 X.2)).symm
      · simp only [Prod.smul_snd, smul_eq_mul]
        exact (Int.mul_ediv_cancel' (Int.gcd_dvd_right X.1 X.2)).symm⟩
  have hfX : f X = (Int.gcd X.1 X.2 : ℤ) • f P := (congrArg f hP).trans (map_zsmul f _ P)
  apply Int.dvd_gcd
  · rw [hfX, Prod.smul_fst, smul_eq_mul]; exact dvd_mul_right _ _
  · rw [hfX, Prod.smul_snd, smul_eq_mul]; exact dvd_mul_right _ _

lemma gcd_map_eq (f g : ℤ × ℤ →+ ℤ × ℤ) (h : ∀ X, g (f X) = X) (X : ℤ × ℤ) :
    Int.gcd (f X).1 (f X).2 = Int.gcd X.1 X.2 := by
  apply Nat.dvd_antisymm
  · have := gcd_dvd_gcd_map g (f X)
    rwa [h] at this
  · exact gcd_dvd_gcd_map f X

 
def coordHom (T Γ : ℤ × ℤ) : ℤ × ℤ →+ ℤ × ℤ :=
  AddMonoidHom.mk' (fun X => (det X Γ, det T X)) (by intro X Y; ext <;> simp)

 
def combHom (T Γ : ℤ × ℤ) : ℤ × ℤ →+ ℤ × ℤ :=
  AddMonoidHom.mk' (fun Y => Y.1 • T + Y.2 • Γ) (by
    intro X Y; simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel)

 
lemma gcd_eq_gcd_det {T Γ : ℤ × ℤ} (h : det T Γ = 1) (X : ℤ × ℤ) :
    Int.gcd X.1 X.2 = Int.gcd (det X Γ) (det T X) := by
  have := gcd_map_eq (coordHom T Γ) (combHom T Γ)
    (fun X => by
      simp only [coordHom, combHom, AddMonoidHom.mk'_apply]
      exact (decomp h X).symm) X
  simpa [coordHom] using this.symm

 

 
structure DetEquiv where
  e : (ℤ × ℤ) ≃+ (ℤ × ℤ)
  det_map : ∀ x y, det (e x) (e y) = det x y

 

def DetEquiv.ofBasis (T Γ : ℤ × ℤ) (h : det T Γ = 1) : DetEquiv where
  e :=
    { toFun := fun X => (det X Γ, det T X)
      invFun := fun Y => Y.1 • T + Y.2 • Γ
      left_inv := fun X => (decomp h X).symm
      right_inv := fun Y => by
        ext <;> simp only [det_add_left, det_add_right, det_smul_left, det_smul_right, det_self,
          h, mul_one, mul_zero, add_zero, zero_add]
      map_add' := fun X Y => by ext <;> simp }
  det_map := fun x y => by
    show det (det x Γ, det T x) (det y Γ, det T y) = det x y
    simp only [det] at h ⊢
    linear_combination (x.1 * y.2 - x.2 * y.1) * h

@[simp] lemma DetEquiv.ofBasis_apply (T Γ : ℤ × ℤ) (h : det T Γ = 1) (X : ℤ × ℤ) :
    (DetEquiv.ofBasis T Γ h).e X = (det X Γ, det T X) := rfl

 
theorem exists_detEquiv_primitive {a : ℤ × ℤ} (ha : Primitive a) :
    ∃ φ : DetEquiv, φ.e a = (1, 0) := by
  obtain ⟨E, hE⟩ := exists_det_eq_one ha
  exact ⟨DetEquiv.ofBasis a E hE, by rw [DetEquiv.ofBasis_apply, hE, det_self]⟩

namespace DetEquiv

variable (φ : DetEquiv)

lemma gcd_map (X : ℤ × ℤ) : Int.gcd (φ.e X).1 (φ.e X).2 = Int.gcd X.1 X.2 := by
  have := gcd_map_eq φ.e.toAddMonoidHom φ.e.symm.toAddMonoidHom (fun X => by simp) X
  simpa using this

lemma primitive_iff (X : ℤ × ℤ) : Primitive (φ.e X) ↔ Primitive X := by
  unfold Primitive; rw [φ.gcd_map]

end DetEquiv

 

 
def sMax (W : Finset (ℤ × ℤ)) (Γ : ℤ × ℤ) : ℤ :=
  if h : W.Nonempty then W.sup' h (fun X => det X Γ) else 0

lemma le_sMax {W : Finset (ℤ × ℤ)} {X : ℤ × ℤ} (hX : X ∈ W) (Γ : ℤ × ℤ) :
    det X Γ ≤ sMax W Γ := by
  have hW : W.Nonempty := ⟨X, hX⟩
  rw [sMax, dif_pos hW]
  exact Finset.le_sup' (fun X => det X Γ) hX

lemma exists_eq_sMax {W : Finset (ℤ × ℤ)} (h : W.Nonempty) (Γ : ℤ × ℤ) :
    ∃ X ∈ W, det X Γ = sMax W Γ := by
  rw [sMax, dif_pos h]
  obtain ⟨X, hX, he⟩ := Finset.exists_mem_eq_sup' h (fun X => det X Γ)
  exact ⟨X, hX, he.symm⟩

lemma sMax_eq_of {W : Finset (ℤ × ℤ)} {Γ : ℤ × ℤ} {s : ℤ}
    (hle : ∀ X ∈ W, det X Γ ≤ s) (hex : ∃ X ∈ W, det X Γ = s) : sMax W Γ = s := by
  obtain ⟨X, hX, hXs⟩ := hex
  obtain ⟨Y, hY, hYs⟩ := exists_eq_sMax ⟨X, hX⟩ Γ
  have h1 := le_sMax hX Γ
  have h2 := hle Y hY
  omega

 
def NegClosed (W : Finset (ℤ × ℤ)) : Prop := ∀ X ∈ W, -X ∈ W

 
def Spans (W : Finset (ℤ × ℤ)) : Prop := ∃ X ∈ W, ∃ Y ∈ W, det X Y ≠ 0

lemma exists_det_ne_zero {W : Finset (ℤ × ℤ)} (hsp : Spans W) {Γ : ℤ × ℤ} (hΓ : Γ ≠ 0) :
    ∃ X ∈ W, det X Γ ≠ 0 := by
  obtain ⟨X, hX, Y, hY, hXY⟩ := hsp
  by_contra hc
  push Not at hc
  have h1 := hc X hX
  have h2 := hc Y hY
  apply hΓ
  unfold det at h1 h2 hXY
  have e1 : (X.1 * Y.2 - X.2 * Y.1) * Γ.1 = 0 := by linear_combination Y.1 * h1 - X.1 * h2
  have e2 : (X.1 * Y.2 - X.2 * Y.1) * Γ.2 = 0 := by linear_combination Y.2 * h1 - X.2 * h2
  exact Prod.ext ((mul_eq_zero.mp e1).resolve_left hXY) ((mul_eq_zero.mp e2).resolve_left hXY)

 
lemma sMax_pos {W : Finset (ℤ × ℤ)} (hn : NegClosed W) (hsp : Spans W) {Γ : ℤ × ℤ}
    (hΓ : Γ ≠ 0) : 0 < sMax W Γ := by
  obtain ⟨X, hX, hne⟩ := exists_det_ne_zero hsp hΓ
  rcases lt_or_gt_of_ne hne with h | h
  · have := le_sMax (hn X hX) Γ
    rw [det_neg_left] at this
    linarith
  · linarith [le_sMax hX Γ]

 
def IsEdgeNormal (W : Finset (ℤ × ℤ)) (Γ : ℤ × ℤ) : Prop :=
  Primitive Γ ∧ ∃ X ∈ W, ∃ Y ∈ W, X ≠ Y ∧ det X Γ = sMax W Γ ∧ det Y Γ = sMax W Γ

 
def IsMaxEdgeNormal (W : Finset (ℤ × ℤ)) (Γ : ℤ × ℤ) : Prop :=
  IsEdgeNormal W Γ ∧ ∀ Δ, IsEdgeNormal W Δ → sMax W Δ ≤ sMax W Γ

 
theorem IsEdgeNormal.parallel {W : Finset (ℤ × ℤ)} {Γ : ℤ × ℤ} (h : IsEdgeNormal W Γ) :
    ∃ X ∈ W, ∃ Y ∈ W, X ≠ Y ∧ ∃ t : ℤ, t ≠ 0 ∧ X - Y = t • Γ := by
  obtain ⟨hp, X, hX, Y, hY, hXY, hXm, hYm⟩ := h
  obtain ⟨t, ht⟩ := eq_smul_of_det_eq_zero hp
    (show det (X - Y) Γ = 0 by rw [det_sub_left, hXm, hYm, sub_self])
  refine ⟨X, hX, Y, hY, hXY, t, ?_, ht⟩
  rintro rfl
  apply hXY
  rw [zero_smul, sub_eq_zero] at ht
  exact ht

 
theorem isEdgeNormal_finite (W : Finset (ℤ × ℤ)) : {Γ | IsEdgeNormal W Γ}.Finite := by
  set M : ℤ := ∑ X ∈ W, (|X.1| + |X.2|) with hMdef
  have hM : ∀ X ∈ W, |X.1| ≤ M ∧ |X.2| ≤ M := by
    intro X hX
    have := Finset.single_le_sum (f := fun X : ℤ × ℤ => |X.1| + |X.2|)
      (fun Y _ => by positivity) hX
    constructor <;> linarith [abs_nonneg X.1, abs_nonneg X.2]
  apply (Finset.Icc (-(2 * M)) (2 * M) ×ˢ Finset.Icc (-(2 * M)) (2 * M) :
    Finset (ℤ × ℤ)).finite_toSet.subset
  intro Γ hΓ
  obtain ⟨X, hX, Y, hY, -, t, ht0, ht⟩ := IsEdgeNormal.parallel hΓ
  have ht1 : 1 ≤ |t| := Int.one_le_abs ht0
  have c1 : X.1 - Y.1 = t * Γ.1 := by
    have := congrArg Prod.fst ht
    rwa [Prod.fst_sub, Prod.smul_fst, smul_eq_mul] at this
  have c2 : X.2 - Y.2 = t * Γ.2 := by
    have := congrArg Prod.snd ht
    rwa [Prod.snd_sub, Prod.smul_snd, smul_eq_mul] at this
  have b1 : |Γ.1| ≤ 2 * M := by
    have e : |Γ.1| ≤ |X.1 - Y.1| := by
      rw [c1, abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) ht1
    have hx := abs_le.mp (hM X hX).1
    have hy := abs_le.mp (hM Y hY).1
    have : |X.1 - Y.1| ≤ 2 * M := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have b2 : |Γ.2| ≤ 2 * M := by
    have e : |Γ.2| ≤ |X.2 - Y.2| := by
      rw [c2, abs_mul]; exact le_mul_of_one_le_left (abs_nonneg _) ht1
    have hx := abs_le.mp (hM X hX).2
    have hy := abs_le.mp (hM Y hY).2
    have : |X.2 - Y.2| ≤ 2 * M := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  simp only [Finset.coe_product, Finset.coe_Icc, Set.mem_prod, Set.mem_Icc]
  exact ⟨abs_le.mp b1, abs_le.mp b2⟩

 

lemma det_trans {U V X Γ : ℤ × ℤ} (hU : 0 < det Γ U) (hV : det V Γ < 0) (hX : 0 < det Γ X)
    (h1 : det U V ≤ 0) (h2 : det V X ≤ 0) : det U X ≤ 0 := by
  have hp := plucker U V Γ X
  by_contra hc
  push Not at hc
  have a1 : 0 ≤ -det U V * det Γ X := mul_nonneg (by linarith) hX.le
  have a2 : 0 ≤ det Γ U * -det V X := mul_nonneg hU.le (by linarith)
  have a3 : det V Γ * det U X < 0 := mul_neg_of_neg_of_pos hV hc
  linarith

 
lemma exists_extremal (Γ : ℤ × ℤ) (S : Finset (ℤ × ℤ)) (hS : S.Nonempty)
    (hneg : ∀ V ∈ S, det V Γ < 0) : ∃ V ∈ S, ∀ U ∈ S, det U V ≤ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hS).elim
  | @insert x S hx ih =>
    have hxΓ : det x Γ < 0 := hneg x (Finset.mem_insert_self x S)
    rcases S.eq_empty_or_nonempty with h | h
    · refine ⟨x, Finset.mem_insert_self x S, fun U hU => ?_⟩
      rw [h] at hU
      have : U = x := by simpa using hU
      rw [this, det_self]
    · obtain ⟨V, hV, hmax⟩ := ih h (fun V hV => hneg V (Finset.mem_insert_of_mem hV))
      by_cases hxV : det x V ≤ 0
      · refine ⟨V, Finset.mem_insert_of_mem hV, fun U hU => ?_⟩
        rcases Finset.mem_insert.mp hU with rfl | hU
        · exact hxV
        · exact hmax U hU
      · push Not at hxV
        refine ⟨x, Finset.mem_insert_self x S, fun U hU => ?_⟩
        rcases Finset.mem_insert.mp hU with rfl | hU
        · rw [det_self]
        · have hVx : det V x ≤ 0 := by rw [det_comm]; linarith
          have hUΓ := hneg U (Finset.mem_insert_of_mem hU)
          have hVΓ := hneg V (Finset.mem_insert_of_mem hV)
          exact det_trans (by rw [det_comm]; linarith) hVΓ (by rw [det_comm]; linarith)
            (hmax U hU) hVx

 


theorem exists_other_edge {W : Finset (ℤ × ℤ)} {A Γ : ℤ × ℤ}
    (hmax : ∀ X ∈ W, det X Γ ≤ det A Γ)
    (hend : ∀ X ∈ W, det X Γ = det A Γ → ∃ t : ℤ, t ≤ 0 ∧ X - A = t • Γ)
    (hlow : ∃ X ∈ W, det X Γ < det A Γ) :
    ∃ Γ', Primitive Γ' ∧ det Γ Γ' < 0 ∧ (∀ X ∈ W, det A Γ' ≤ det X Γ') ∧
      ∃ C ∈ W, C ≠ A ∧ det C Γ' = det A Γ' := by
  classical
  set H := (W.image (fun X => X - A)).filter (fun V => det V Γ < 0) with hH
  have hmemH : ∀ V, V ∈ H ↔ (∃ X ∈ W, X - A = V) ∧ det V Γ < 0 := fun V => by
    rw [hH, Finset.mem_filter, Finset.mem_image]
  have hHne : H.Nonempty := by
    obtain ⟨X, hX, hXlt⟩ := hlow
    exact ⟨X - A, (hmemH _).mpr ⟨⟨X, hX, rfl⟩, by rw [det_sub_left]; linarith⟩⟩
  obtain ⟨V, hVH, hVmax⟩ := exists_extremal Γ H hHne (fun V hV => ((hmemH V).mp hV).2)
  obtain ⟨⟨X₀, hX₀, rfl⟩, hVΓ⟩ := (hmemH _).mp hVH
  have hV0 : X₀ - A ≠ 0 := by
    intro h0; rw [h0, det_zero_left] at hVΓ; exact lt_irrefl _ hVΓ
  obtain ⟨g, hg, -, P, hP, hVP⟩ := exists_primitive hV0
  have hPΓ : det P Γ < 0 := by
    have : det (X₀ - A) Γ = g * det P Γ := by rw [hVP, det_smul_left]
    nlinarith
  refine ⟨-P, primitive_neg.mpr hP, ?_, ?_, X₀, hX₀, ?_, ?_⟩
  · rw [det_neg_right, det_comm]; linarith
  · intro X hX
    rw [det_neg_right, det_neg_right, neg_le_neg_iff]
    have key : det (X - A) P ≤ 0 := by
      rcases lt_trichotomy (det (X - A) Γ) 0 with hlt | heq | hgt
      · have h1 := hVmax (X - A) ((hmemH _).mpr ⟨⟨X, hX, rfl⟩, hlt⟩)
        rw [hVP, det_smul_right] at h1
        nlinarith
      · obtain ⟨t, ht, htX⟩ := hend X hX (by rw [det_sub_left] at heq; linarith)
        rw [htX, det_smul_left, det_comm P Γ]
        nlinarith [mul_nonneg (neg_nonneg.mpr ht) (le_of_lt (neg_pos.mpr hPΓ))]
      · exfalso
        rw [det_sub_left] at hgt
        linarith [hmax X hX]
    rw [det_sub_left] at key
    linarith
  · intro hC; apply hV0; rw [hC, sub_self]
  · rw [det_neg_right, det_neg_right, neg_inj]
    have : det (X₀ - A) P = 0 := by rw [hVP, det_smul_left, det_self, mul_zero]
    rw [det_sub_left] at this
    linarith

 
theorem exists_isEdgeNormal {W : Finset (ℤ × ℤ)} (hn : NegClosed W) (hsp : Spans W) :
    ∃ Γ, IsEdgeNormal W Γ := by
  classical
  have hne : W.Nonempty := by obtain ⟨X, hX, -⟩ := hsp; exact ⟨X, hX⟩
  obtain ⟨A₀, hA₀, hA₀max⟩ := W.exists_max_image (fun X => X.1) hne
  have hA₀max' : ∀ X ∈ W, X.1 ≤ A₀.1 := fun X hX => hA₀max X hX
  set W₁ := W.filter (fun X => X.1 = A₀.1) with hW₁
  have hmemW₁ : ∀ X, X ∈ W₁ ↔ X ∈ W ∧ X.1 = A₀.1 := fun X => by
    rw [hW₁, Finset.mem_filter]
  have hW₁ne : W₁.Nonempty := ⟨A₀, (hmemW₁ A₀).mpr ⟨hA₀, rfl⟩⟩
  obtain ⟨A, hAW₁, hAmax⟩ := W₁.exists_max_image (fun X => X.2) hW₁ne
  obtain ⟨hA, hA1⟩ := (hmemW₁ A).mp hAW₁
  have hAmax' : ∀ X ∈ W, X.1 = A₀.1 → X.2 ≤ A.2 :=
    fun X hX hX1 => hAmax X ((hmemW₁ X).mpr ⟨hX, hX1⟩)
  have hdet : ∀ X : ℤ × ℤ, det X (0, 1) = X.1 := fun X => by simp [det]
  have hlow : ∃ X ∈ W, det X (0, 1) < det A (0, 1) := by
    obtain ⟨Z, hZ, hZ1⟩ : ∃ Z ∈ W, Z.1 ≠ 0 := by
      obtain ⟨X, hX, Y, hY, hXY⟩ := hsp
      by_contra hc
      push Not at hc
      apply hXY
      simp [det, hc X hX, hc Y hY]
    have h1 := hA₀max' Z hZ
    have h2 := hA₀max' (-Z) (hn Z hZ)
    rw [Prod.fst_neg] at h2
    rcases lt_or_gt_of_ne hZ1 with h | h
    · exact ⟨Z, hZ, by rw [hdet, hdet, hA1]; linarith⟩
    · exact ⟨-Z, hn Z hZ, by rw [hdet, hdet, hA1, Prod.fst_neg]; linarith⟩
  obtain ⟨Γ', hprim, -, hmin, C, hC, hCA, hCdet⟩ := exists_other_edge (Γ := (0, 1))
    (fun X hX => by rw [hdet, hdet, hA1]; exact hA₀max' X hX)
    (fun X hX hXA => by
      rw [hdet, hdet] at hXA
      have hX2 : X.2 ≤ A.2 := hAmax' X hX (by rw [hXA, hA1])
      refine ⟨X.2 - A.2, by linarith, ?_⟩
      ext
      · simp [hXA]
      · simp)
    hlow
  have hs : sMax W (-Γ') = -det A Γ' := by
    apply sMax_eq_of
    · intro X hX; rw [det_neg_right, neg_le_neg_iff]; exact hmin X hX
    · exact ⟨A, hA, by rw [det_neg_right]⟩
  refine ⟨-Γ', primitive_neg.mpr hprim, A, hA, C, hC, hCA.symm, ?_, ?_⟩
  · rw [hs, det_neg_right]
  · rw [hs, det_neg_right, hCdet]

 
theorem exists_isMaxEdgeNormal {W : Finset (ℤ × ℤ)} (hn : NegClosed W) (hsp : Spans W) :
    ∃ Γ, IsMaxEdgeNormal W Γ := by
  obtain ⟨Γ₀, hΓ₀⟩ := exists_isEdgeNormal hn hsp
  have hfin := isEdgeNormal_finite W
  have hF : hfin.toFinset.Nonempty := ⟨Γ₀, hfin.mem_toFinset.mpr hΓ₀⟩
  obtain ⟨Γ, hΓF, hΓmax⟩ := hfin.toFinset.exists_max_image (sMax W) hF
  exact ⟨Γ, hfin.mem_toFinset.mp hΓF, fun Δ hΔ => hΓmax Δ (hfin.mem_toFinset.mpr hΔ)⟩

 

 


structure EdgeSetup (W : Finset (ℤ × ℤ)) where
  Γ : ℤ × ℤ
  A : ℤ × ℤ
  B : ℤ × ℤ
  d : ℤ
  k : ℤ
  a : ℤ × ℤ
  ℓ : ℤ
  b : ℤ × ℤ
  Γ' : ℤ × ℤ
  negClosed : NegClosed W
  spans : Spans W
  maxEdge : IsMaxEdgeNormal W Γ
  A_mem : A ∈ W
  B_mem : B ∈ W
  A_max : det A Γ = sMax W Γ
  B_max : det B Γ = sMax W Γ
  seg : ∀ X ∈ W, det X Γ = sMax W Γ → ∃ t : ℤ, 0 ≤ t ∧ t ≤ d ∧ X = A - t • Γ
  A_sub_B : A - B = d • Γ
  d_pos : 0 < d
  k_pos : 0 < k
  a_prim : Primitive a
  A_eq : A = k • a
  ℓ_pos : 0 < ℓ
  b_prim : Primitive b
  B_eq : B = ℓ • b
  Γ'_prim : Primitive Γ'
  Γ'_min : ∀ X ∈ W, det A Γ' ≤ det X Γ'
  Γ'_two : ∃ C ∈ W, C ≠ A ∧ det C Γ' = det A Γ'
  B_gt : det A Γ' < det B Γ'
  sMax_neg_Γ' : sMax W (-Γ') = -det A Γ'
  sMax_neg_Γ'_le : sMax W (-Γ') ≤ sMax W Γ

namespace EdgeSetup

 
theorem exists_of_max {W : Finset (ℤ × ℤ)} (hn : NegClosed W) (hsp : Spans W)
    {Γ : ℤ × ℤ} (hΓ : IsMaxEdgeNormal W Γ) : ∃ S : EdgeSetup W, S.Γ = Γ := by
  classical
  obtain ⟨hprim, X₁, hX₁, Y₁, hY₁, hXY, hX₁m, hY₁m⟩ := hΓ.1
  have hΓ0 : Γ ≠ 0 := hprim.ne_zero
  have hNpos : 0 < sMax W Γ := sMax_pos hn hsp hΓ0
  obtain ⟨E, hE⟩ := exists_det_eq_one hprim
  set M := W.filter (fun X => det X Γ = sMax W Γ) with hM
  have hmemM : ∀ X, X ∈ M ↔ X ∈ W ∧ det X Γ = sMax W Γ := fun X => by
    rw [hM, Finset.mem_filter]
  have hMne : M.Nonempty := ⟨X₁, (hmemM X₁).mpr ⟨hX₁, hX₁m⟩⟩
  obtain ⟨A, hAM, hAmax⟩ := M.exists_max_image (fun X => det X E) hMne
  obtain ⟨B, hBM, hBmin⟩ := M.exists_min_image (fun X => det X E) hMne
  obtain ⟨hA, hAN⟩ := (hmemM A).mp hAM
  obtain ⟨hB, hBN⟩ := (hmemM B).mp hBM
  have hAmax' : ∀ X ∈ W, det X Γ = sMax W Γ → det X E ≤ det A E :=
    fun X hX hXN => hAmax X ((hmemM X).mpr ⟨hX, hXN⟩)
  have hBmin' : ∀ X ∈ W, det X Γ = sMax W Γ → det B E ≤ det X E :=
    fun X hX hXN => hBmin X ((hmemM X).mpr ⟨hX, hXN⟩)
  have hline : ∀ X ∈ W, det X Γ = sMax W Γ → X = A - (det A E - det X E) • Γ := by
    intro X hX hXN
    obtain ⟨t, ht⟩ := eq_smul_of_det_eq_zero hprim
      (show det (X - A) Γ = 0 by rw [det_sub_left, hXN, hAN, sub_self])
    have htE : det X E - det A E = t := by
      have := congrArg (fun V => det V E) ht
      simp only [det_sub_left, det_smul_left, hE, mul_one] at this
      exact this
    have h' : det A E - det X E = -t := by linarith
    rw [h', neg_smul, sub_neg_eq_add, ← ht]
    abel
  have hBA : B = A - (det A E - det B E) • Γ := hline B hB hBN
  have hd0 : 0 ≤ det A E - det B E := by have := hBmin' A hA hAN; linarith
  have hdpos : 0 < det A E - det B E := by
    rcases hd0.lt_or_eq with h | h
    · exact h
    · exfalso
      apply hXY
      have a1 := hAmax' X₁ hX₁ hX₁m
      have a2 := hAmax' Y₁ hY₁ hY₁m
      have b1 := hBmin' X₁ hX₁ hX₁m
      have b2 := hBmin' Y₁ hY₁ hY₁m
      have c1 : det A E - det X₁ E = 0 := by linarith
      have c2 : det A E - det Y₁ E = 0 := by linarith
      have e1 : X₁ = A := by
        have := hline X₁ hX₁ hX₁m
        rwa [c1, zero_smul, sub_zero] at this
      have e2 : Y₁ = A := by
        have := hline Y₁ hY₁ hY₁m
        rwa [c2, zero_smul, sub_zero] at this
      rw [e1, e2]
  have hA0 : A ≠ 0 := by
    intro h0; rw [h0, det_zero_left] at hAN; linarith
  have hB0 : B ≠ 0 := by
    intro h0; rw [h0, det_zero_left] at hBN; linarith
  obtain ⟨k, hk, -, a, ha, hAa⟩ := exists_primitive hA0
  obtain ⟨ℓ, hℓ, -, b, hb, hBb⟩ := exists_primitive hB0
  obtain ⟨Γ', hprim', hΓΓ', hmin', C, hC, hCA, hCdet⟩ := exists_other_edge
    (fun X hX => by rw [hAN]; exact le_sMax hX Γ)
    (fun X hX hXA => by
      rw [hAN] at hXA
      refine ⟨-(det A E - det X E), by linarith [hAmax' X hX hXA], ?_⟩
      conv_lhs => rw [hline X hX hXA]
      rw [neg_smul]
      abel)
    ⟨-A, hn A hA, by rw [det_neg_left, hAN]; linarith⟩
  have hsneg : sMax W (-Γ') = -det A Γ' := by
    apply sMax_eq_of
    · intro X hX; rw [det_neg_right, neg_le_neg_iff]; exact hmin' X hX
    · exact ⟨A, hA, by rw [det_neg_right]⟩
  have hedge' : IsEdgeNormal W (-Γ') := by
    refine ⟨primitive_neg.mpr hprim', A, hA, C, hC, hCA.symm, ?_, ?_⟩
    · rw [hsneg, det_neg_right]
    · rw [hsneg, det_neg_right, hCdet]
  refine ⟨{ Γ := Γ, A := A, B := B, d := det A E - det B E, k := k, a := a, ℓ := ℓ, b := b,
            Γ' := Γ', negClosed := hn, spans := hsp, maxEdge := hΓ, A_mem := hA,
            B_mem := hB, A_max := hAN, B_max := hBN, seg := ?_, A_sub_B := ?_,
            d_pos := hdpos, k_pos := hk, a_prim := ha, A_eq := hAa, ℓ_pos := hℓ,
            b_prim := hb, B_eq := hBb, Γ'_prim := hprim', Γ'_min := hmin',
            Γ'_two := ⟨C, hC, hCA, hCdet⟩, B_gt := ?_, sMax_neg_Γ' := hsneg,
            sMax_neg_Γ'_le := hΓ.2 _ hedge' }, rfl⟩
  · intro X hX hXN
    exact ⟨det A E - det X E, by linarith [hAmax' X hX hXN], by linarith [hBmin' X hX hXN],
      hline X hX hXN⟩
  · conv_lhs => rw [hBA]
    abel
  · rw [hBA, det_sub_left, det_smul_left]
    nlinarith [mul_neg_of_pos_of_neg hdpos hΓΓ']

 
theorem nonempty {W : Finset (ℤ × ℤ)} (hn : NegClosed W) (hsp : Spans W) :
    Nonempty (EdgeSetup W) := by
  obtain ⟨Γ, hΓ⟩ := exists_isMaxEdgeNormal hn hsp
  obtain ⟨S, -⟩ := exists_of_max hn hsp hΓ
  exact ⟨S⟩

variable {W : Finset (ℤ × ℤ)} (S : EdgeSetup W)

lemma Γ_prim : Primitive S.Γ := S.maxEdge.1.1

lemma Γ_ne_zero : S.Γ ≠ 0 := S.Γ_prim.ne_zero

 
lemma N_pos : 0 < sMax W S.Γ := sMax_pos S.negClosed S.spans S.Γ_ne_zero

lemma k_eq_gcd : S.k = (Int.gcd S.A.1 S.A.2 : ℤ) := by
  rw [S.A_eq, gcd_smul_primitive S.k_pos.le S.a_prim]

lemma ℓ_eq_gcd : S.ℓ = (Int.gcd S.B.1 S.B.2 : ℤ) := by
  rw [S.B_eq, gcd_smul_primitive S.ℓ_pos.le S.b_prim]

lemma B_eq_A_sub : S.B = S.A - S.d • S.Γ := by
  rw [← S.A_sub_B]; abel

lemma negΓ'_edge : IsEdgeNormal W (-S.Γ') := by
  obtain ⟨C, hC, hCA, hCd⟩ := S.Γ'_two
  refine ⟨primitive_neg.mpr S.Γ'_prim, S.A, S.A_mem, C, hC, hCA.symm, ?_, ?_⟩
  · rw [S.sMax_neg_Γ', det_neg_right]
  · rw [S.sMax_neg_Γ', det_neg_right, hCd]

 
lemma δ_pos : 0 < det S.Γ' S.Γ := by
  have h := S.B_gt
  rw [S.B_eq_A_sub, det_sub_left, det_smul_left, det_comm S.Γ' S.Γ] at h
  nlinarith [S.d_pos]

 
lemma det_A_Γ'_neg : det S.A S.Γ' < 0 := by
  have := sMax_pos S.negClosed S.spans (neg_ne_zero.mpr S.Γ'_prim.ne_zero)
  rw [S.sMax_neg_Γ'] at this
  linarith

 
lemma neg_det_A_Γ'_le : -det S.A S.Γ' ≤ sMax W S.Γ := by
  have := S.sMax_neg_Γ'_le; rwa [S.sMax_neg_Γ'] at this

 

lemma A_unique {A' : ℤ × ℤ} (hA' : A' ∈ W) (hmax : det A' S.Γ = sMax W S.Γ)
    (hext : ∀ X ∈ W, det X S.Γ = sMax W S.Γ → ∃ t : ℤ, 0 ≤ t ∧ X = A' - t • S.Γ) :
    A' = S.A := by
  obtain ⟨t₁, ht₁, -, h₁⟩ := S.seg A' hA' hmax
  obtain ⟨t₂, ht₂, h₂⟩ := hext S.A S.A_mem S.A_max
  have e1 : t₁ • S.Γ = S.A - A' := by rw [h₁]; abel
  have e2 : t₂ • S.Γ = A' - S.A := by rw [h₂]; abel
  have e : (t₁ + t₂) • S.Γ = 0 := by rw [add_smul, e1, e2]; abel
  have h0 := eq_zero_of_smul_eq_zero S.Γ_ne_zero e
  have ht : t₁ = 0 := by linarith
  rw [h₁, ht, zero_smul, sub_zero]

lemma B_unique {B' : ℤ × ℤ} (hB' : B' ∈ W) (hmax : det B' S.Γ = sMax W S.Γ)
    (hext : ∀ X ∈ W, det X S.Γ = sMax W S.Γ → ∃ t : ℤ, 0 ≤ t ∧ X = B' + t • S.Γ) :
    B' = S.B := by
  obtain ⟨t₁, -, ht₁, h₁⟩ := S.seg B' hB' hmax
  obtain ⟨t₂, ht₂, h₂⟩ := hext S.B S.B_mem S.B_max
  have hB := S.B_eq_A_sub
  have e1 : S.d • S.Γ = S.A - S.B := by rw [hB]; abel
  have e2 : t₁ • S.Γ = S.A - B' := by rw [h₁]; abel
  have e3 : t₂ • S.Γ = S.B - B' := by rw [h₂]; abel
  have e : (S.d - t₁ + t₂) • S.Γ = 0 := by
    rw [add_smul, sub_smul, e1, e2, e3]; abel
  have h0 := eq_zero_of_smul_eq_zero S.Γ_ne_zero e
  have ht : t₂ = 0 := by linarith
  rw [h₂, ht, zero_smul, add_zero]

 

lemma A_coords (ha : S.a = (1, 0)) : S.A = (S.k, 0) := by
  rw [S.A_eq, ha]; ext <;> simp

 

theorem coords (ha : S.a = (1, 0)) {s₀ r p q : ℤ} (hΓ : S.Γ = (s₀, r))
    (hΓ' : S.Γ' = (p, -q)) :
    S.A = (S.k, 0) ∧ sMax W S.Γ = S.k * r ∧ 0 < r ∧ 0 < q ∧
      det S.Γ' S.Γ = p * r + q * s₀ ∧ 0 < p * r + q * s₀ ∧ S.k * q ≤ sMax W S.Γ := by
  have hA := S.A_coords ha
  have hN : sMax W S.Γ = S.k * r := by
    rw [← S.A_max, hA, hΓ]; simp [det]
  have hδ : det S.Γ' S.Γ = p * r + q * s₀ := by
    rw [hΓ, hΓ']; simp only [det]; ring
  have hAΓ' : det S.A S.Γ' = -(S.k * q) := by
    rw [hA, hΓ']; simp only [det]; ring
  have hkq : S.k * q ≤ sMax W S.Γ := by
    have := S.neg_det_A_Γ'_le; rw [hAΓ'] at this; linarith
  have hq : 0 < q := by
    have := S.det_A_Γ'_neg; rw [hAΓ'] at this; nlinarith [S.k_pos]
  have hr : 0 < r := by
    have := S.N_pos; rw [hN] at this; nlinarith [S.k_pos]
  have hδpos : 0 < p * r + q * s₀ := by rw [← hδ]; exact S.δ_pos
  exact ⟨hA, hN, hr, hq, hδ, hδpos, hkq⟩

 

 
theorem A_eq_T {T : ℤ × ℤ} (hT : det T S.Γ = 1) :
    S.A = sMax W S.Γ • T - det S.A T • S.Γ := by
  conv_lhs => rw [decomp hT S.A]
  rw [S.A_max, det_comm S.A T, neg_smul, sub_eq_add_neg]

 
theorem B_eq_T {T : ℤ × ℤ} (hT : det T S.Γ = 1) :
    S.B = sMax W S.Γ • T - (det S.A T + S.d) • S.Γ := by
  conv_lhs => rw [S.B_eq_A_sub]
  conv_lhs => rw [S.A_eq_T hT]
  rw [add_smul]
  abel

 
theorem exists_T : ∃ T, det T S.Γ = 1 ∧ 0 ≤ det S.A T ∧ det S.A T < sMax W S.Γ := by
  obtain ⟨E, hE⟩ := exists_det_eq_one S.Γ_prim
  have hN := S.N_pos
  have h1 : det E S.Γ = -1 := by rw [det_comm S.Γ E, hE]
  have key : det S.A (-E - (det S.A (-E) / sMax W S.Γ) • S.Γ) =
      det S.A (-E) % sMax W S.Γ := by
    rw [det_sub_right, det_smul_right, S.A_max, Int.emod_def]; ring
  refine ⟨-E - (det S.A (-E) / sMax W S.Γ) • S.Γ, ?_, ?_, ?_⟩
  · rw [det_sub_left, det_neg_left, det_smul_left, det_self, mul_zero, sub_zero, h1, neg_neg]
  · rw [key]; exact Int.emod_nonneg _ hN.ne'
  · rw [key]; exact Int.emod_lt_of_pos _ hN

 
lemma σ_coords (ha : S.a = (1, 0)) (u v : ℤ) : det S.A (u, v) = S.k * v := by
  rw [S.A_coords ha]; simp [det]

 
theorem exists_T_coords (ha : S.a = (1, 0)) {s₀ r : ℤ} (hΓ : S.Γ = (s₀, r)) :
    ∃ u v : ℤ, det (u, v) S.Γ = 1 ∧ 0 ≤ v ∧ v < r := by
  obtain ⟨T, hT, h0, hlt⟩ := S.exists_T
  have hN : sMax W S.Γ = S.k * r := by
    rw [← S.A_max, S.A_coords ha, hΓ]; simp [det]
  have hσ := S.σ_coords ha T.1 T.2
  have hk := S.k_pos
  refine ⟨T.1, T.2, hT, ?_, ?_⟩
  · rw [hσ] at h0; nlinarith
  · rw [hσ, hN] at hlt; nlinarith

 

theorem AB_coords (ha : S.a = (1, 0)) {u v : ℤ} (hT : det (u, v) S.Γ = 1) :
    S.A = sMax W S.Γ • (u, v) - (S.k * v) • S.Γ ∧
      S.B = sMax W S.Γ • (u, v) - (S.k * v + S.d) • S.Γ := by
  have h := S.σ_coords ha u v
  constructor
  · rw [← h]; exact S.A_eq_T hT
  · rw [← h]; exact S.B_eq_T hT

 

theorem k_eq_gcd_σ {T : ℤ × ℤ} (hT : det T S.Γ = 1) :
    S.k = (Int.gcd (sMax W S.Γ) (det S.A T) : ℤ) := by
  rw [S.k_eq_gcd, gcd_eq_gcd_det hT S.A, S.A_max, det_comm S.A T, Int.gcd_neg]

theorem ℓ_eq_gcd_σ {T : ℤ × ℤ} (hT : det T S.Γ = 1) :
    S.ℓ = (Int.gcd (sMax W S.Γ) (det S.A T + S.d) : ℤ) := by
  rw [S.ℓ_eq_gcd, gcd_eq_gcd_det hT S.B, S.B_max, S.B_eq_A_sub, det_sub_right,
    det_smul_right, hT, mul_one, det_comm S.A T,
    show -det S.A T - S.d = -(det S.A T + S.d) by ring, Int.gcd_neg]

end EdgeSetup

 

 

theorem a0_le_N_sub_k {N k r p q s₀ a₀ : ℤ} (hN : N = k * r) (hk : 0 < k)
    (hδ : 0 < p * r + q * s₀) (hkq : k * q ≤ N) (hr : 2 ≤ r) (ha₀ : 0 ≤ a₀)
    (h : a₀ * (p * r + q * s₀) ≤ k * q) : a₀ ≤ N - k := by
  subst hN
  rcases (show p * r + q * s₀ = 1 ∨ 2 ≤ p * r + q * s₀ by omega) with h1 | h2
  · have hqr : q ≤ r := by nlinarith
    have hqr' : q ≠ r := by
      rintro rfl
      have e : q * (p + s₀) = 1 := by linear_combination h1
      rcases Int.eq_one_or_neg_one_of_mul_eq_one e with e1 | e1 <;> omega
    have hq1 : q ≤ r - 1 := by omega
    rw [h1, mul_one] at h
    nlinarith
  · nlinarith [mul_nonneg ha₀ (by linarith : (0:ℤ) ≤ p * r + q * s₀ - 2),
      mul_nonneg hk.le (by linarith : (0:ℤ) ≤ r - 2)]

 
theorem EdgeSetup.a0_le {W : Finset (ℤ × ℤ)} (S : EdgeSetup W) (ha : S.a = (1, 0))
    {s₀ r p q : ℤ} (hΓ : S.Γ = (s₀, r)) (hΓ' : S.Γ' = (p, -q)) (hr : 2 ≤ r) {a₀ : ℤ}
    (ha₀ : 0 ≤ a₀) (h : a₀ * det S.Γ' S.Γ ≤ S.k * q) : a₀ ≤ sMax W S.Γ - S.k := by
  obtain ⟨-, hN, -, -, hδ, hδpos, hkq⟩ := S.coords ha hΓ hΓ'
  rw [hδ] at h
  exact a0_le_N_sub_k hN S.k_pos hδpos hkq hr ha₀ h

 

theorem gcd_coprime_succ (N σ : ℤ) :
    IsCoprime (Int.gcd N σ : ℤ) (Int.gcd N (σ + 1) : ℤ) := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  have h1 : (Int.gcd (Int.gcd N σ : ℤ) (Int.gcd N (σ + 1) : ℤ) : ℤ) ∣ σ :=
    (Int.gcd_dvd_left _ _).trans (Int.gcd_dvd_right N σ)
  have h2 : (Int.gcd (Int.gcd N σ : ℤ) (Int.gcd N (σ + 1) : ℤ) : ℤ) ∣ σ + 1 :=
    (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_right N (σ + 1))
  have h3 : (Int.gcd (Int.gcd N σ : ℤ) (Int.gcd N (σ + 1) : ℤ) : ℤ) ∣ 1 := by
    have := dvd_sub h2 h1
    rwa [add_sub_cancel_left] at this
  have h4 : Int.gcd (Int.gcd N σ : ℤ) (Int.gcd N (σ + 1) : ℤ) ∣ 1 := by exact_mod_cast h3
  exact Nat.dvd_one.mp h4

theorem gcd_mul_gcd_dvd (N σ : ℤ) : (Int.gcd N σ : ℤ) * Int.gcd N (σ + 1) ∣ N :=
  (gcd_coprime_succ N σ).mul_dvd (Int.gcd_dvd_left N σ) (Int.gcd_dvd_left N (σ + 1))

 
theorem le_and_two_mul_le {N k ℓ : ℤ} (hN : 0 < N) (hk : 2 ≤ k) (hℓ : 2 ≤ ℓ)
    (h : k * ℓ ∣ N) : k * ℓ ≤ N ∧ 2 * ((k - 1) + (ℓ - 1)) ≤ k * ℓ :=
  ⟨Int.le_of_dvd hN h, by nlinarith⟩

 
theorem gcd_swap (N σ : ℤ) :
    Int.gcd N (N - σ - 1) = Int.gcd N (σ + 1) ∧ Int.gcd N (N - σ - 1 + 1) = Int.gcd N σ := by
  constructor
  · rw [show N - σ - 1 = N - (σ + 1) by ring, Int.gcd_self_sub_right]
  · rw [show N - σ - 1 + 1 = N - σ by ring, Int.gcd_self_sub_right]

 


theorem choose_end_int {N σ : ℤ} (hσ : 0 ≤ σ) (hσN : σ < N)
    (hk : 2 ≤ (Int.gcd N σ : ℤ)) (hℓ : 2 ≤ (Int.gcd N (σ + 1) : ℤ)) :
    ((Int.gcd N σ : ℤ) + Int.gcd N (σ + 1) - 1 ≤ N - σ ∧ (Int.gcd N σ : ℤ) ≤ σ) ∨
      ((Int.gcd N (σ + 1) : ℤ) + Int.gcd N σ - 1 ≤ N - (N - σ - 1) ∧
        (Int.gcd N (σ + 1) : ℤ) ≤ N - σ - 1) := by
  have hN : 0 < N := by omega
  have hkl : (Int.gcd N σ : ℤ) * Int.gcd N (σ + 1) ≤ N :=
    Int.le_of_dvd hN (gcd_mul_gcd_dvd N σ)
  have hprod : 2 * ((Int.gcd N σ : ℤ) + Int.gcd N (σ + 1)) - 4 ≤
      (Int.gcd N σ : ℤ) * Int.gcd N (σ + 1) := by nlinarith
  have hσk : (Int.gcd N σ : ℤ) ≤ σ := by
    have hdvd : (Int.gcd N σ : ℤ) ∣ σ := Int.gcd_dvd_right N σ
    rcases hσ.lt_or_eq with h | h
    · exact Int.le_of_dvd h hdvd
    · exfalso
      subst h
      have : Int.gcd N (0 + 1) = 1 := by simp
      rw [this] at hℓ
      norm_num at hℓ
  have hσℓ : (Int.gcd N (σ + 1) : ℤ) ≤ N - σ - 1 := by
    have hdvd : (Int.gcd N (σ + 1) : ℤ) ∣ N - σ - 1 := by
      rw [show N - σ - 1 = N - (σ + 1) by ring]
      exact dvd_sub (Int.gcd_dvd_left N (σ + 1)) (Int.gcd_dvd_right N (σ + 1))
    rcases (show 0 < N - σ - 1 ∨ N - σ - 1 = 0 by omega) with h | h
    · exact Int.le_of_dvd h hdvd
    · exfalso
      have h1 : (Int.gcd N σ : ℤ) ∣ N - σ :=
        dvd_sub (Int.gcd_dvd_left N σ) (Int.gcd_dvd_right N σ)
      rw [show N - σ = 1 by omega] at h1
      have := Int.le_of_dvd one_pos h1
      omega
  by_cases h1 : (Int.gcd N σ : ℤ) + Int.gcd N (σ + 1) - 1 ≤ N - σ
  · exact Or.inl ⟨h1, hσk⟩
  · push Not at h1
    exact Or.inr ⟨by linarith, hσℓ⟩

 

theorem sigma_zero_of_gcd_eq {N σ d : ℤ} (hN : 2 ≤ N) (hσ : 0 ≤ σ) (hσN : σ < N)
    (hd : 0 < d) (hk : (Int.gcd N σ : ℤ) = N) (hℓ : (Int.gcd N (σ + d) : ℤ) = N) :
    σ = 0 ∧ N ∣ d ∧ 2 ≤ d := by
  have h1 : N ∣ σ := by
    have := Int.gcd_dvd_right N σ
    rwa [hk] at this
  have hσ0 : σ = 0 := Int.eq_zero_of_dvd_of_nonneg_of_lt hσ hσN h1
  have h2 : N ∣ σ + d := by
    have := Int.gcd_dvd_right N (σ + d)
    rwa [hℓ] at this
  rw [hσ0, zero_add] at h2
  exact ⟨hσ0, h2, le_trans hN (Int.le_of_dvd hd h2)⟩

namespace EdgeSetup

variable {W : Finset (ℤ × ℤ)} (S : EdgeSetup W)

 
theorem d_one (hd : S.d = 1) {T : ℤ × ℤ} (hT : det T S.Γ = 1) :
    S.k = (Int.gcd (sMax W S.Γ) (det S.A T) : ℤ) ∧
      S.ℓ = (Int.gcd (sMax W S.Γ) (det S.A T + 1) : ℤ) ∧
      IsCoprime S.k S.ℓ ∧ S.k * S.ℓ ∣ sMax W S.Γ := by
  have hk := S.k_eq_gcd_σ hT
  have hℓ := S.ℓ_eq_gcd_σ hT
  rw [hd] at hℓ
  refine ⟨hk, hℓ, ?_, ?_⟩
  · rw [hk, hℓ]; exact gcd_coprime_succ _ _
  · rw [hk, hℓ]; exact gcd_mul_gcd_dvd _ _

 
theorem d_one_bound (hd : S.d = 1) (hk : 2 ≤ S.k) (hℓ : 2 ≤ S.ℓ) :
    S.k * S.ℓ ≤ sMax W S.Γ ∧ 2 * ((S.k - 1) + (S.ℓ - 1)) ≤ S.k * S.ℓ := by
  obtain ⟨T, hT, -, -⟩ := S.exists_T
  exact le_and_two_mul_le S.N_pos hk hℓ (S.d_one hd hT).2.2.2

 
theorem sigma_zero (hk : S.k = sMax W S.Γ) (hℓ : S.ℓ = sMax W S.Γ) (hN : 2 ≤ sMax W S.Γ)
    {T : ℤ × ℤ} (hT : det T S.Γ = 1) (hσ0 : 0 ≤ det S.A T) (hσN : det S.A T < sMax W S.Γ) :
    det S.A T = 0 ∧ sMax W S.Γ ∣ S.d ∧ 2 ≤ S.d :=
  sigma_zero_of_gcd_eq hN hσ0 hσN S.d_pos ((S.k_eq_gcd_σ hT).symm.trans hk)
    ((S.ℓ_eq_gcd_σ hT).symm.trans hℓ)

end EdgeSetup

 

namespace DetEquiv

variable (φ : DetEquiv)

lemma sMax_image (W : Finset (ℤ × ℤ)) (Γ : ℤ × ℤ) :
    sMax (W.image φ.e) (φ.e Γ) = sMax W Γ := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | hW
  · simp [sMax]
  · apply sMax_eq_of
    · intro X' hX'
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
      rw [φ.det_map]; exact le_sMax hX Γ
    · obtain ⟨X, hX, hXe⟩ := exists_eq_sMax hW Γ
      exact ⟨φ.e X, Finset.mem_image_of_mem _ hX, by rw [φ.det_map, hXe]⟩

lemma isEdgeNormal_image {W : Finset (ℤ × ℤ)} {Γ : ℤ × ℤ} :
    IsEdgeNormal (W.image φ.e) (φ.e Γ) ↔ IsEdgeNormal W Γ := by
  unfold IsEdgeNormal
  rw [φ.primitive_iff, φ.sMax_image]
  constructor
  · rintro ⟨hp, X', hX', Y', hY', hne, hX'm, hY'm⟩
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hY'
    rw [φ.det_map] at hX'm hY'm
    exact ⟨hp, X, hX, Y, hY, fun h => hne (by rw [h]), hX'm, hY'm⟩
  · rintro ⟨hp, X, hX, Y, hY, hne, hXm, hYm⟩
    exact ⟨hp, φ.e X, Finset.mem_image_of_mem _ hX, φ.e Y, Finset.mem_image_of_mem _ hY,
      fun h => hne (φ.e.injective h), by rw [φ.det_map, hXm], by rw [φ.det_map, hYm]⟩

lemma isMaxEdgeNormal_image {W : Finset (ℤ × ℤ)} {Γ : ℤ × ℤ} (h : IsMaxEdgeNormal W Γ) :
    IsMaxEdgeNormal (W.image φ.e) (φ.e Γ) := by
  refine ⟨φ.isEdgeNormal_image.mpr h.1, fun Δ hΔ => ?_⟩
  obtain ⟨Δ₀, rfl⟩ : ∃ Δ₀, Δ = φ.e Δ₀ := ⟨φ.e.symm Δ, (φ.e.apply_symm_apply Δ).symm⟩
  rw [φ.sMax_image, φ.sMax_image]
  exact h.2 _ (φ.isEdgeNormal_image.mp hΔ)

lemma negClosed_image {W : Finset (ℤ × ℤ)} (h : NegClosed W) : NegClosed (W.image φ.e) := by
  intro X' hX'
  obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
  rw [show -φ.e X = φ.e (-X) from (map_neg φ.e X).symm]
  exact Finset.mem_image_of_mem _ (h X hX)

lemma spans_image {W : Finset (ℤ × ℤ)} (h : Spans W) : Spans (W.image φ.e) := by
  obtain ⟨X, hX, Y, hY, hXY⟩ := h
  exact ⟨φ.e X, Finset.mem_image_of_mem _ hX, φ.e Y, Finset.mem_image_of_mem _ hY,
    by rwa [φ.det_map]⟩

end DetEquiv

 
def EdgeSetup.map {W : Finset (ℤ × ℤ)} (S : EdgeSetup W) (φ : DetEquiv) :
    EdgeSetup (W.image φ.e) where
  Γ := φ.e S.Γ
  A := φ.e S.A
  B := φ.e S.B
  d := S.d
  k := S.k
  a := φ.e S.a
  ℓ := S.ℓ
  b := φ.e S.b
  Γ' := φ.e S.Γ'
  negClosed := φ.negClosed_image S.negClosed
  spans := φ.spans_image S.spans
  maxEdge := φ.isMaxEdgeNormal_image S.maxEdge
  A_mem := Finset.mem_image_of_mem _ S.A_mem
  B_mem := Finset.mem_image_of_mem _ S.B_mem
  A_max := by rw [φ.det_map, φ.sMax_image, S.A_max]
  B_max := by rw [φ.det_map, φ.sMax_image, S.B_max]
  seg := by
    intro X' hX' hX'm
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
    rw [φ.det_map, φ.sMax_image] at hX'm
    obtain ⟨t, ht0, htd, hXt⟩ := S.seg X hX hX'm
    exact ⟨t, ht0, htd, by rw [hXt, map_sub, map_zsmul]⟩
  A_sub_B := by rw [← map_sub, S.A_sub_B, map_zsmul]
  d_pos := S.d_pos
  k_pos := S.k_pos
  a_prim := (φ.primitive_iff _).mpr S.a_prim
  A_eq := by rw [S.A_eq, map_zsmul]
  ℓ_pos := S.ℓ_pos
  b_prim := (φ.primitive_iff _).mpr S.b_prim
  B_eq := by rw [S.B_eq, map_zsmul]
  Γ'_prim := (φ.primitive_iff _).mpr S.Γ'_prim
  Γ'_min := by
    intro X' hX'
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
    rw [φ.det_map, φ.det_map]; exact S.Γ'_min X hX
  Γ'_two := by
    obtain ⟨C, hC, hCA, hCd⟩ := S.Γ'_two
    exact ⟨φ.e C, Finset.mem_image_of_mem _ hC, fun h => hCA (φ.e.injective h),
      by rw [φ.det_map, φ.det_map, hCd]⟩
  B_gt := by rw [φ.det_map, φ.det_map]; exact S.B_gt
  sMax_neg_Γ' := by
    rw [show -φ.e S.Γ' = φ.e (-S.Γ') from (map_neg φ.e S.Γ').symm, φ.sMax_image,
      S.sMax_neg_Γ', φ.det_map]
  sMax_neg_Γ'_le := by
    rw [show -φ.e S.Γ' = φ.e (-S.Γ') from (map_neg φ.e S.Γ').symm, φ.sMax_image,
      φ.sMax_image]
    exact S.sMax_neg_Γ'_le

 
theorem EdgeSetup.normalize {W : Finset (ℤ × ℤ)} (S : EdgeSetup W) :
    ∃ φ : DetEquiv, (S.map φ).a = (1, 0) :=
  exists_detEquiv_primitive S.a_prim

 

theorem exists_normalized {W : Finset (ℤ × ℤ)} (hn : NegClosed W) (hsp : Spans W) :
    ∃ φ : DetEquiv, ∃ S : EdgeSetup (W.image φ.e), S.a = (1, 0) := by
  obtain ⟨S⟩ := EdgeSetup.nonempty hn hsp
  obtain ⟨φ, hφ⟩ := S.normalize
  exact ⟨φ, S.map φ, hφ⟩

 

 
def mirror : (ℤ × ℤ) ≃+ (ℤ × ℤ) where
  toFun X := (X.1, -X.2)
  invFun X := (X.1, -X.2)
  left_inv X := by simp
  right_inv X := by simp
  map_add' X Y := by ext <;> simp only [Prod.fst_add, Prod.snd_add]; ring

@[simp] lemma mirror_apply (X : ℤ × ℤ) : mirror X = (X.1, -X.2) := rfl

lemma det_mirror (x y : ℤ × ℤ) : det (mirror x) (mirror y) = -det x y := by
  simp only [mirror_apply, det]; ring

lemma det_mirror_neg (x y : ℤ × ℤ) : det (mirror x) (mirror (-y)) = det x y := by
  rw [det_mirror, det_neg_right, neg_neg]

lemma primitive_mirror (x : ℤ × ℤ) : Primitive (mirror x) ↔ Primitive x := by
  simp only [Primitive, mirror_apply, Int.gcd_neg]

lemma sMax_mirror (W : Finset (ℤ × ℤ)) (Δ : ℤ × ℤ) :
    sMax (W.image mirror) (mirror (-Δ)) = sMax W Δ := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | hW
  · simp [sMax]
  · apply sMax_eq_of
    · intro X' hX'
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
      rw [det_mirror_neg]; exact le_sMax hX Δ
    · obtain ⟨X, hX, hXe⟩ := exists_eq_sMax hW Δ
      exact ⟨mirror X, Finset.mem_image_of_mem _ hX, by rw [det_mirror_neg, hXe]⟩

lemma isEdgeNormal_mirror {W : Finset (ℤ × ℤ)} {Δ : ℤ × ℤ} :
    IsEdgeNormal (W.image mirror) (mirror (-Δ)) ↔ IsEdgeNormal W Δ := by
  unfold IsEdgeNormal
  rw [primitive_mirror, primitive_neg, sMax_mirror]
  constructor
  · rintro ⟨hp, X', hX', Y', hY', hne, hX'm, hY'm⟩
    obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hY'
    rw [det_mirror_neg] at hX'm hY'm
    exact ⟨hp, X, hX, Y, hY, fun h => hne (by rw [h]), hX'm, hY'm⟩
  · rintro ⟨hp, X, hX, Y, hY, hne, hXm, hYm⟩
    exact ⟨hp, mirror X, Finset.mem_image_of_mem _ hX, mirror Y,
      Finset.mem_image_of_mem _ hY, fun h => hne (mirror.injective h),
      by rw [det_mirror_neg, hXm], by rw [det_mirror_neg, hYm]⟩

lemma isMaxEdgeNormal_mirror {W : Finset (ℤ × ℤ)} {Δ : ℤ × ℤ} (h : IsMaxEdgeNormal W Δ) :
    IsMaxEdgeNormal (W.image mirror) (mirror (-Δ)) := by
  refine ⟨isEdgeNormal_mirror.mpr h.1, fun Δ' hΔ' => ?_⟩
  obtain ⟨Δ₀, rfl⟩ : ∃ Δ₀, Δ' = mirror (-Δ₀) :=
    ⟨-mirror Δ', by rw [neg_neg]; exact (mirror.apply_symm_apply Δ').symm⟩
  rw [sMax_mirror, sMax_mirror]
  exact h.2 _ (isEdgeNormal_mirror.mp hΔ')

lemma negClosed_mirror {W : Finset (ℤ × ℤ)} (h : NegClosed W) :
    NegClosed (W.image mirror) := by
  intro X' hX'
  obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
  rw [show -mirror X = mirror (-X) from (map_neg mirror X).symm]
  exact Finset.mem_image_of_mem _ (h X hX)

lemma spans_mirror {W : Finset (ℤ × ℤ)} (h : Spans W) : Spans (W.image mirror) := by
  obtain ⟨X, hX, Y, hY, hXY⟩ := h
  exact ⟨mirror X, Finset.mem_image_of_mem _ hX, mirror Y, Finset.mem_image_of_mem _ hY,
    by rw [det_mirror]; exact neg_ne_zero.mpr hXY⟩

namespace EdgeSetup

variable {W : Finset (ℤ × ℤ)} (S : EdgeSetup W)

 

theorem swap : ∃ S' : EdgeSetup (W.image mirror), S'.Γ = mirror (-S.Γ) ∧
    S'.A = mirror S.B ∧ S'.B = mirror S.A ∧ S'.d = S.d ∧ S'.k = S.ℓ ∧ S'.ℓ = S.k := by
  classical
  obtain ⟨S', hS'⟩ := exists_of_max (negClosed_mirror S.negClosed) (spans_mirror S.spans)
    (isMaxEdgeNormal_mirror S.maxEdge)
  have hA' : S'.A = mirror S.B := by
    symm
    apply S'.A_unique (Finset.mem_image_of_mem _ S.B_mem)
    · rw [hS', det_mirror_neg, sMax_mirror, S.B_max]
    · intro X' hX' hX'm
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
      rw [hS', det_mirror_neg, sMax_mirror] at hX'm
      obtain ⟨t, ht0, htd, hXt⟩ := S.seg X hX hX'm
      refine ⟨S.d - t, by linarith, ?_⟩
      rw [hS', hXt, show S.A = S.B + S.d • S.Γ by rw [S.B_eq_A_sub]; abel]
      simp only [map_add, map_sub, map_neg, map_zsmul, sub_smul, smul_neg]
      abel
  have hB' : S'.B = mirror S.A := by
    symm
    apply S'.B_unique (Finset.mem_image_of_mem _ S.A_mem)
    · rw [hS', det_mirror_neg, sMax_mirror, S.A_max]
    · intro X' hX' hX'm
      obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hX'
      rw [hS', det_mirror_neg, sMax_mirror] at hX'm
      obtain ⟨t, ht0, -, hXt⟩ := S.seg X hX hX'm
      refine ⟨t, ht0, ?_⟩
      rw [hS', hXt]
      simp only [map_sub, map_neg, map_zsmul, smul_neg]
      abel
  have hm : mirror (-S.Γ) ≠ 0 := hS' ▸ S'.Γ_ne_zero
  have hd' : S'.d = S.d := by
    have h1 := S'.A_sub_B
    rw [hA', hB', hS'] at h1
    have h2 : mirror S.B - mirror S.A = S.d • mirror (-S.Γ) := by
      rw [← map_sub, ← map_zsmul, smul_neg, ← S.A_sub_B, neg_sub]
    exact smul_cancel hm (h1.symm.trans h2)
  have hk' : S'.k = S.ℓ := by
    rw [S'.k_eq_gcd, hA', S.ℓ_eq_gcd, mirror_apply]
    simp only [Int.gcd_neg]
  have hℓ' : S'.ℓ = S.k := by
    rw [S'.ℓ_eq_gcd, hB', S.k_eq_gcd, mirror_apply]
    simp only [Int.gcd_neg]
  exact ⟨S', hS', hA', hB', hd', hk', hℓ'⟩

 

theorem swap_σ {T : ℤ × ℤ} (hT : det T S.Γ = 1) :
    det (mirror (T - S.Γ)) (mirror (-S.Γ)) = 1 ∧
      det (mirror S.B) (mirror (T - S.Γ)) = sMax W S.Γ - det S.A T - S.d := by
  constructor
  · rw [det_mirror_neg, det_sub_left, det_self, sub_zero, hT]
  · rw [det_mirror, det_sub_right, S.B_max, S.B_eq_A_sub, det_sub_left, det_smul_left,
      det_comm T S.Γ, hT]
    ring

 

theorem choose_end (hd : S.d = 1) (hk : 2 ≤ S.k) (hℓ : 2 ≤ S.ℓ) :
    ∃ W' : Finset (ℤ × ℤ), ∃ S' : EdgeSetup W', ∃ T : ℤ × ℤ,
      (W' = W ∨ W' = W.image mirror) ∧ sMax W' S'.Γ = sMax W S.Γ ∧ S'.d = 1 ∧
      ((S'.k = S.k ∧ S'.ℓ = S.ℓ) ∨ (S'.k = S.ℓ ∧ S'.ℓ = S.k)) ∧
      det T S'.Γ = 1 ∧ S'.k ≤ det S'.A T ∧
      S'.k + S'.ℓ - 1 ≤ sMax W' S'.Γ - det S'.A T := by
  obtain ⟨T, hT, h0, hlt⟩ := S.exists_T
  obtain ⟨hkg, hℓg, -, -⟩ := S.d_one hd hT
  rcases choose_end_int h0 hlt (hkg ▸ hk) (hℓg ▸ hℓ) with h | h
  · refine ⟨W, S, T, Or.inl rfl, rfl, hd, Or.inl ⟨rfl, rfl⟩, hT, ?_, ?_⟩
    · rw [hkg]; exact h.2
    · rw [hkg, hℓg]; exact h.1
  · obtain ⟨S', hΓ, hA, -, hd', hk', hℓ'⟩ := S.swap
    obtain ⟨hT', hσ'⟩ := S.swap_σ hT
    have hN' : sMax (W.image mirror) S'.Γ = sMax W S.Γ := by rw [hΓ, sMax_mirror]
    refine ⟨W.image mirror, S', mirror (T - S.Γ), Or.inr rfl, hN', hd'.trans hd,
      Or.inr ⟨hk', hℓ'⟩, by rw [hΓ]; exact hT', ?_, ?_⟩
    · rw [hA, hσ', hk', hℓg, hd]; exact h.2
    · rw [hA, hσ', hk', hℓ', hN', hd, hkg, hℓg]; linarith [h.1]

end EdgeSetup

end GNW.Lattice
end Source_TorusLattice

section Source_TorusCylArcGap
namespace GNW

 
private lemma periodic_iter_gap {P : ℕ} (E : ℕ → Prop) (hE : ∀ t, E (t + P) ↔ E t) :
    ∀ q x, E (x + P * q) ↔ E x := by
  intro q
  induction q with
  | zero => intro x; simp
  | succ q ih => intro x; rw [Nat.mul_succ, ← add_assoc, hE, ih]

theorem exists_gap {P : ℕ} (hP : 0 < P) (E : ℕ → Prop) [DecidablePred E] (fin fout : ℕ → ℤ)
    (hE : ∀ t, E (t + P) ↔ E t) (hfin : ∀ t, fin (t + P) = fin t)
    (hfout : ∀ t, fout (t + P) = fout t)
    (hsum : ∑ t ∈ (Finset.range P).filter E, (fout t - fin t) ≠ 0) :
    ∃ p e, E p ∧ E e ∧ p < e ∧ e ≤ p + P ∧ (∀ s, p < s → s < e → ¬ E s) ∧ fout p ≠ fin e := by
  classical
  
  obtain ⟨s, hsP, hEs⟩ : ∃ s, s < P ∧ E s := by
    by_contra hne
    push_neg at hne
    apply hsum
    apply Finset.sum_eq_zero
    intro t ht
    rw [Finset.mem_filter, Finset.mem_range] at ht
    exact (hne t ht.1 ht.2).elim
  
  have hwin : ∀ t, ∃ x, t < x ∧ x ≤ P + t ∧ E x := by
    intro t
    have h1 := Nat.div_add_mod (P + t - s) P
    have h2 := Nat.mod_lt (P + t - s) hP
    refine ⟨s + P * ((P + t - s) / P), ?_, ?_, (periodic_iter_gap E hE _ s).2 hEs⟩
    · generalize P * ((P + t - s) / P) = m at h1 ⊢
      generalize (P + t - s) % P = r at h1 h2
      omega
    · generalize P * ((P + t - s) / P) = m at h1 ⊢
      generalize (P + t - s) % P = r at h1 h2
      omega
  
  obtain ⟨L, hL⟩ : ∃ L : ℕ → ℕ, ∀ t, L t = Nat.findGreatest E (P + t) := ⟨_, fun _ => rfl⟩
  have hLspec : ∀ t, E (L t) ∧ t < L t ∧ L t ≤ P + t ∧ ∀ k, L t < k → k ≤ P + t → ¬ E k := by
    intro t
    obtain ⟨x, hx1, hx2, hx3⟩ := hwin t
    rw [hL]
    exact ⟨Nat.findGreatest_spec hx2 hx3, lt_of_lt_of_le hx1 (Nat.le_findGreatest hx2 hx3),
      Nat.findGreatest_le _, fun k hk1 hk2 => Nat.findGreatest_is_greatest hk1 hk2⟩
  have hstep : ∀ t, L (t + 1) = if E (t + 1) then t + 1 + P else L t := by
    intro t
    rw [hL, hL]
    show Nat.findGreatest E (P + t + 1) = _
    rw [Nat.findGreatest_succ]
    have h2 : E (P + t + 1) ↔ E (t + 1) := by
      rw [show P + t + 1 = t + 1 + P by omega]; exact hE (t + 1)
    by_cases h : E (t + 1)
    · rw [if_pos (h2.2 h), if_pos h]; omega
    · rw [if_neg (mt h2.1 h), if_neg h]
  have hper : L P = L 0 + P := by
    obtain ⟨hE0, -, hle0, hmax0⟩ := hLspec 0
    rw [hL P, Nat.findGreatest_eq_iff]
    refine ⟨by omega, fun _ => (hE _).2 hE0, ?_⟩
    intro k hk1 hk2 hk
    have hk' : E (k - P) := (hE (k - P)).1 (by rwa [Nat.sub_add_cancel (by omega : P ≤ k)])
    exact hmax0 (k - P) (by omega) (by omega) hk'
  
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℤ, ∀ t, g t = fout (L t) := ⟨_, fun _ => rfl⟩
  have hgP : g P = g 0 := by
    rw [hg, hg, hper, hfout]
  have htel : ∑ t ∈ Finset.range P, (g (t + 1) - g t) = 0 := by
    rw [Finset.sum_range_sub g P, hgP, sub_self]
  have hdiff : ∀ t, g (t + 1) - g t = if E (t + 1) then fout (t + 1) - g t else 0 := by
    intro t
    by_cases h : E (t + 1)
    · rw [if_pos h, hg (t + 1), hstep, if_pos h, hfout]
    · rw [if_neg h, hg (t + 1), hstep, if_neg h, ← hg, sub_self]
  have hA : ∑ t ∈ Finset.range P, (if E (t + 1) then fout (t + 1) - g t else 0) = 0 := by
    exact Eq.trans (Finset.sum_congr rfl fun t _ => (hdiff t).symm) htel
  
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℤ, ∀ t, φ t = if E t then fout t - fin t else 0 :=
    ⟨_, fun _ => rfl⟩
  have hφP : φ P = φ 0 := by
    rw [hφ, hφ]
    have e0 := hE 0
    have f0 := hfout 0
    have i0 := hfin 0
    rw [zero_add] at e0 f0 i0
    rw [f0, i0]
    by_cases h : E 0
    · rw [if_pos (e0.2 h), if_pos h]
    · rw [if_neg (mt e0.1 h), if_neg h]
  have hshift : ∑ t ∈ Finset.range P, φ (t + 1) = ∑ t ∈ Finset.range P, φ t := by
    have h1 := Finset.sum_range_succ φ P
    have h2 := Finset.sum_range_succ' φ P
    rw [hφP] at h1
    linarith
  have hB : ∑ t ∈ Finset.range P, φ (t + 1) ≠ 0 := by
    rw [hshift]
    rw [Finset.sum_filter] at hsum
    intro h0
    apply hsum
    exact Eq.trans (Finset.sum_congr rfl fun t _ => (hφ t).symm) h0
  have hC : ∑ t ∈ Finset.range P, (if E (t + 1) then g t - fin (t + 1) else 0) ≠ 0 := by
    intro h0
    apply hB
    have hsplit : ∀ t, φ (t + 1) = (if E (t + 1) then fout (t + 1) - g t else 0) +
        (if E (t + 1) then g t - fin (t + 1) else 0) := by
      intro t
      rw [hφ]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun t _ => hsplit t), Finset.sum_add_distrib, hA, h0, add_zero]
  obtain ⟨t, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hC
  have hEt : E (t + 1) := by
    by_contra h
    rw [if_neg h] at hne
    exact hne rfl
  rw [if_pos hEt] at hne
  obtain ⟨hEL, hltL, hleL, hmaxL⟩ := hLspec t
  refine ⟨L t, t + 1 + P, hEL, (hE (t + 1)).2 hEt, by omega, by omega, ?_, ?_⟩
  · intro k hk1 hk2
    exact hmaxL k hk1 (by omega)
  · rw [hfin, ← hg]
    exact sub_ne_zero.mp hne

end GNW
end Source_TorusCylArcGap

section Source_TorusFoldGap
namespace GNW

theorem exists_gap_short {P : ℕ} (hP : 0 < P) (E : ℕ → Prop) [DecidablePred E]
    (fin fout : ℕ → ℤ) (hE : ∀ t, E (t + P) ↔ E t) (hfin : ∀ t, fin (t + P) = fin t)
    (hfout : ∀ t, fout (t + P) = fout t)
    (hfin01 : ∀ t, 0 ≤ fin t ∧ fin t ≤ 1) (hfout01 : ∀ t, 0 ≤ fout t ∧ fout t ≤ 1)
    (hsum : ∑ t ∈ (Finset.range P).filter E, (fout t - fin t) ≠ 0) :
    ∃ p e, E p ∧ E e ∧ p < e ∧ e ≤ p + P ∧ (∀ s, p < s → s < e → ¬ E s) ∧ fout p ≠ fin e ∧
      ((e - p : ℕ) : ℤ) * |∑ t ∈ (Finset.range P).filter E, (fout t - fin t)| ≤ P := by
  classical
  set T := (Finset.range P).filter E with hT
  set Sg := ∑ t ∈ T, (fout t - fin t) with hSg
  
  have hEk : ∀ t k, E (t + k * P) ↔ E t := by
    intro t k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← add_assoc, hE, ih]
  have hfink : ∀ t k, fin (t + k * P) = fin t := by
    intro t k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← add_assoc, hfin, ih]
  have hEmod : ∀ t, E t ↔ E (t % P) := by
    intro t
    have h := hEk (t % P) (t / P)
    rw [show t % P + t / P * P = t by rw [mul_comm]; exact Nat.mod_add_div t P] at h
    exact h
  have hfinmod : ∀ t, fin t = fin (t % P) := by
    intro t
    have h := hfink (t % P) (t / P)
    rw [show t % P + t / P * P = t by rw [mul_comm]; exact Nat.mod_add_div t P] at h
    exact h
  have hmemT : ∀ t, t ∈ T ↔ t < P ∧ E t := by
    intro t; simp [hT]
  
  have hTne : T.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [hSg, h, Finset.sum_empty] at hsum
    exact hsum rfl
  obtain ⟨t₀, ht₀⟩ := hTne
  have ht₀E : E t₀ := ((hmemT t₀).1 ht₀).2
  
  have hex : ∀ t, ∃ e, t < e ∧ E e := by
    intro t
    refine ⟨t₀ + (t + 1) * P, ?_, (hEk t₀ (t + 1)).2 ht₀E⟩
    have : t + 1 ≤ (t + 1) * P := Nat.le_mul_of_pos_right _ hP
    omega
  set nxt : ℕ → ℕ := fun t => Nat.find (hex t) with hnxtdef
  have hnxt : ∀ t, t < nxt t ∧ E (nxt t) := fun t => Nat.find_spec (hex t)
  have hnxt_min : ∀ t s, t < s → s < nxt t → ¬ E s := fun t s h1 h2 hs =>
    Nat.find_min (hex t) h2 ⟨h1, hs⟩
  have hnxt_le : ∀ t s, t < s → E s → nxt t ≤ s := fun t s h1 hs =>
    Nat.find_min' (hex t) ⟨h1, hs⟩
  have hnxt_P : ∀ t, E t → nxt t ≤ t + P := fun t ht =>
    hnxt_le t (t + P) (by omega) ((hE t).2 ht)
  
  set g : ℕ → ℕ := fun t => nxt t % P with hgdef
  have hg_mem : ∀ t ∈ T, g t ∈ T := by
    intro t _
    rw [hmemT]
    exact ⟨Nat.mod_lt _ hP, (hEmod _).1 (hnxt t).2⟩
  have hlt_of : ∀ t ∈ T, ∀ t' ∈ T, t < t' → nxt t < nxt t' ∧ nxt t' < nxt t + P := by
    intro t ht t' ht' hlt
    have h1 := (hmemT t).1 ht
    have h2 := (hmemT t').1 ht'
    have a1 : nxt t ≤ t' := hnxt_le t t' hlt h2.2
    have a2 : t' < nxt t' := (hnxt t').1
    have a3 : nxt t' ≤ t + P := hnxt_le t' (t + P) (by omega) ((hE t).2 h1.2)
    have a4 : t < nxt t := (hnxt t).1
    omega
  have hmod_ne : ∀ a b : ℕ, a < b → b < a + P → a % P ≠ b % P := by
    intro a b h1 h2 h
    have hd : P ∣ b - a := (Nat.modEq_iff_dvd' h1.le).1 h
    have hpos : 0 < b - a := by omega
    have := Nat.le_of_dvd hpos hd
    omega
  have hg_inj : Set.InjOn g T := by
    intro t ht t' ht' h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · obtain ⟨b1, b2⟩ := hlt_of t ht t' ht' hlt
      exact hmod_ne _ _ b1 b2 h
    · obtain ⟨b1, b2⟩ := hlt_of t' ht' t ht hlt
      exact hmod_ne _ _ b1 b2 h.symm
  have himg : T.image g = T := by
    apply Finset.eq_of_subset_of_card_le
    · intro u hu
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hu
      exact hg_mem t ht
    · rw [Finset.card_image_of_injOn hg_inj]
  have hsum_g : ∀ F : ℕ → ℤ, ∑ t ∈ T, F (g t) = ∑ u ∈ T, F u := by
    intro F
    conv_rhs => rw [← himg]
    rw [Finset.sum_image hg_inj]
  
  have hW : ∑ t ∈ T, (fin (nxt t) - fout t) = -Sg := by
    have e1 : ∑ t ∈ T, fin (nxt t) = ∑ t ∈ T, fin t := by
      rw [← hsum_g fin]
      exact Finset.sum_congr rfl fun t _ => hfinmod (nxt t)
    rw [Finset.sum_sub_distrib, e1, hSg, Finset.sum_sub_distrib]
    ring
  
  obtain ⟨tm, htmT, htm_max⟩ : ∃ tm ∈ T, ∀ t ∈ T, t ≤ tm :=
    ⟨T.max' ⟨t₀, ht₀⟩, T.max'_mem _, fun t ht => T.le_max' t ht⟩
  have hdiv : ∀ t ∈ T, nxt t / P = if t = tm then 1 else 0 := by
    intro t ht
    have h1 := (hmemT t).1 ht
    have hle := hnxt_P t h1.2
    split_ifs with htm
    · subst htm
      have hge : P ≤ nxt t := by
        by_contra hcon
        push_neg at hcon
        have := htm_max (nxt t) ((hmemT _).2 ⟨hcon, (hnxt t).2⟩)
        have := (hnxt t).1
        omega
      exact Nat.div_eq_of_lt_le (by omega) (by omega)
    · have hlt : t < tm := lt_of_le_of_ne (htm_max t ht) htm
      have := hnxt_le t tm hlt ((hmemT tm).1 htmT).2
      have := ((hmemT tm).1 htmT).1
      exact Nat.div_eq_of_lt (by omega)
  have hL : ∑ t ∈ T, ((nxt t : ℤ) - t) = P := by
    have e1 : ∀ t, (nxt t : ℤ) = (g t : ℤ) + P * (nxt t / P : ℕ) := by
      intro t
      have h := (Nat.mod_add_div (nxt t) P).symm
      simp only [hgdef]
      exact_mod_cast h
    have e2 : ∑ t ∈ T, (g t : ℤ) = ∑ t ∈ T, (t : ℤ) := hsum_g (fun u => (u : ℤ))
    have e3 : ∑ t ∈ T, ((nxt t / P : ℕ) : ℤ) = 1 := by
      rw [Finset.sum_congr rfl fun t ht => by rw [hdiv t ht]]
      push_cast
      rw [Finset.sum_ite_eq' T tm (fun _ => (1 : ℤ)), ite_eq_left_iff.2 (fun h => absurd htmT h)]
    simp only [e1, Finset.sum_sub_distrib, Finset.sum_add_distrib, e2, ← Finset.mul_sum, e3]
    ring
  
  set sg : ℤ := if 0 < Sg then -1 else 1 with hsg
  have hsgabs : sg * (-Sg) = |Sg| := by
    rw [hsg]
    split_ifs with h
    · rw [abs_of_pos h]; ring
    · rw [abs_of_nonpos (not_lt.1 h)]; ring
  have hw_bd : ∀ t, sg * (fin (nxt t) - fout t) ≤ 1 := by
    intro t
    have := hfin01 (nxt t)
    have := hfout01 t
    rw [hsg]; split_ifs <;> linarith
  set Gs := T.filter fun t => sg * (fin (nxt t) - fout t) = 1 with hGs
  have hcount : |Sg| ≤ Gs.card := by
    rw [← hsgabs, ← hW, Finset.mul_sum]
    calc ∑ t ∈ T, sg * (fin (nxt t) - fout t)
        ≤ ∑ t ∈ T, (if sg * (fin (nxt t) - fout t) = 1 then (1 : ℤ) else 0) := by
          refine Finset.sum_le_sum fun t _ => ?_
          split_ifs with h
          · rw [h]
          · have h1 := hw_bd t
            have h2 : sg * (fin (nxt t) - fout t) ≠ 1 := h
            have hint : ∀ z : ℤ, z ≤ 1 → z ≠ 1 → z ≤ 0 := fun z a b => by omega
            exact hint _ h1 h2
      _ = Gs.card := by rw [Finset.sum_boole, hGs]
  have hSgpos : 0 < |Sg| := abs_pos.2 hsum
  have hGne : Gs.Nonempty := by
    rw [← Finset.card_pos]
    exact_mod_cast lt_of_lt_of_le hSgpos hcount
  
  have hex_short : ∃ t ∈ Gs, ((nxt t : ℤ) - t) * |Sg| ≤ P := by
    by_contra hcon
    push_neg at hcon
    have hlt : ∑ t ∈ Gs, (P : ℤ) < ∑ t ∈ Gs, ((nxt t : ℤ) - t) * |Sg| :=
      Finset.sum_lt_sum_of_nonempty hGne fun t ht => hcon t ht
    have hsub : ∑ t ∈ Gs, ((nxt t : ℤ) - t) ≤ ∑ t ∈ T, ((nxt t : ℤ) - t) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro t _ _
      have := (hnxt t).1
      omega
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul] at hlt
    have h1 : (Gs.card : ℤ) * P ≥ |Sg| * P := by
      exact mul_le_mul_of_nonneg_right hcount (by positivity)
    have h2 : (∑ t ∈ Gs, ((nxt t : ℤ) - t)) * |Sg| ≤ P * |Sg| := by
      rw [hL] at hsub
      exact mul_le_mul_of_nonneg_right hsub (abs_nonneg _)
    nlinarith
  obtain ⟨t, htG, hshort⟩ := hex_short
  have htT : t ∈ T := (Finset.mem_filter.1 htG).1
  have htw : sg * (fin (nxt t) - fout t) = 1 := (Finset.mem_filter.1 htG).2
  have htP := (hmemT t).1 htT
  refine ⟨t, nxt t, htP.2, (hnxt t).2, (hnxt t).1, hnxt_P t htP.2, fun s h1 h2 => hnxt_min t s h1 h2,
    ?_, ?_⟩
  · intro h
    rw [h, sub_self, mul_zero] at htw
    exact zero_ne_one htw
  · rw [Nat.cast_sub (hnxt t).1.le]
    exact hshort

end GNW
end Source_TorusFoldGap
