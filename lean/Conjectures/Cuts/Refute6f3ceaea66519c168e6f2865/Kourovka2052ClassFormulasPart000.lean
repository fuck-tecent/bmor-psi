import Conjectures.Cuts.Refute6f3ceaea66519c168e6f2865.Kourovka2052Spec
import Mathlib.GroupTheory.CommutingProbability
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.SchurZassenhaus
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-
MIT License

Copyright (c) 2026 Sohaib Ali

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

来源 https://github.com/SohaibAli9/math-research
改动：证明分片、导入重定位、冻结声明桥接。
-/
section
namespace Kourovka2052
universe u
open Subgroup
section Prelims

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
abbrev commGroupOfIsMulCommutative {G : Type*} [Group G] (h : IsMulCommutative G) : CommGroup G :=
  { ‹Group G› with mul_comm := h.is_comm.comm }

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma commPairs_eq_card_mul_classNum (G : Type*) [Group G] [Finite G] :
    commPairs G = Nat.card G * classNum G := by
  unfold commPairs classNum
  rw [mul_comm, ← card_comm_eq_card_conjClasses_mul_card]
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma cf_classNum_pos (G : Type*) [Group G] [Finite G] : 0 < classNum G := by
  unfold classNum
  exact Nat.card_pos

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma one_lt_card_iff_ne_bot {G : Type*} [Group G] [Finite G] {K : Subgroup G} :
    1 < Nat.card K ↔ K ≠ ⊥ := by
  rw [ne_eq, ← Subgroup.card_eq_one]
  have hpos : 0 < Nat.card K := Nat.card_pos
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma cf_classNum_eq_card_of_comm (G : Type*) [Group G] [Finite G] [IsMulCommutative G] :
    classNum G = Nat.card G := by
  have h1 := commPairs_eq_card_mul_classNum G
  have h2 : commPairs G = Nat.card G * Nat.card G := by
    unfold commPairs
    rw [← Nat.card_prod]
    apply Nat.card_congr
    exact
      { toFun := Subtype.val
        invFun := fun p => ⟨p, mul_comm' p.1 p.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hpos : 0 < Nat.card G := Nat.card_pos
  exact Nat.eq_of_mul_eq_mul_left hpos (h1.symm.trans h2)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma conjClasses_map_mk {G H : Type*} [Group G] [Group H] (f : G →* H) (g : G) :
    ConjClasses.map f (ConjClasses.mk g) = ConjClasses.mk (f g) := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma conjClasses_surj {G : Type*} [Group G] (c : ConjClasses G) :
    ∃ g : G, ConjClasses.mk g = c :=
  Quotient.exists_rep c

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma classNum_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    classNum G = classNum H := by
  unfold classNum
  exact Nat.card_congr
    { toFun := ConjClasses.map e.toMonoidHom
      invFun := ConjClasses.map e.symm.toMonoidHom
      left_inv := fun c => by
        refine Quotient.inductionOn c (fun g => ?_)
        change ConjClasses.map e.symm.toMonoidHom (ConjClasses.map e.toMonoidHom (ConjClasses.mk g)) =
          ConjClasses.mk g
        rw [conjClasses_map_mk, conjClasses_map_mk]
        simp
      right_inv := fun c => by
        refine Quotient.inductionOn c (fun h => ?_)
        change ConjClasses.map e.toMonoidHom (ConjClasses.map e.symm.toMonoidHom (ConjClasses.mk h)) =
          ConjClasses.mk h
        rw [conjClasses_map_mk, conjClasses_map_mk]
        simp }

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma classNum_quotient_bound {X : Type*} [Group X] [Finite X] (N : Subgroup X) [N.Normal] :
    classNum X * Nat.card (X ⧸ N) ≤ classNum (X ⧸ N) * Nat.card X := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Fintype (X ⧸ N) := Fintype.ofFinite (X ⧸ N)
  have : Fintype N := Fintype.ofFinite N
  have hcomm : commPairs X ≤ commPairs (X ⧸ N) * (Nat.card N) ^ 2 := by
    let π := QuotientGroup.mk' N
    let f : { p : X × X // p.1 * p.2 = p.2 * p.1 } →
        { q : (X ⧸ N) × (X ⧸ N) // q.1 * q.2 = q.2 * q.1 } :=
      fun p => ⟨(π p.1.1, π p.1.2), by rw [← map_mul, ← map_mul, p.2]⟩
    have hfib : ∀ q, Fintype.card { p // f p = q } ≤ Fintype.card (N × N) := by
      intro q
      by_cases hne : Nonempty { p // f p = q }
      · obtain ⟨⟨⟨⟨x₀, y₀⟩, _⟩, hq₀⟩⟩ := hne
        have hinj : Function.Injective (fun p : { p // f p = q } =>
            ((⟨x₀⁻¹ * p.1.1.1, by
                have h1 : (x₀ : X ⧸ N) = (p.1.1.1 : X ⧸ N) :=
                  congrArg (fun z => z.1.1) (hq₀.trans p.2.symm)
                exact QuotientGroup.eq.mp h1⟩ : N),
             (⟨y₀⁻¹ * p.1.1.2, by
                have h2 : (y₀ : X ⧸ N) = (p.1.1.2 : X ⧸ N) :=
                  congrArg (fun z => z.1.2) (hq₀.trans p.2.symm)
                exact QuotientGroup.eq.mp h2⟩ : N))) := by
          intro a b hab
          have h1 : x₀⁻¹ * a.1.1.1 = x₀⁻¹ * b.1.1.1 := congrArg (fun z => z.1.1) hab
          have h2 : y₀⁻¹ * a.1.1.2 = y₀⁻¹ * b.1.1.2 := congrArg (fun z => z.2.1) hab
          ext
          · exact mul_left_cancel h1
          · exact mul_left_cancel h2
        exact Fintype.card_le_of_injective _ hinj
      · rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)]
        exact Nat.zero_le _
    unfold commPairs
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    calc Fintype.card { p : X × X // p.1 * p.2 = p.2 * p.1 }
        = ∑ q, Fintype.card { p // f p = q } := by
          rw [← Fintype.card_sigma]
          exact Fintype.card_congr (Equiv.sigmaFiberEquiv f).symm
      _ ≤ ∑ _q : { q : (X ⧸ N) × (X ⧸ N) // q.1 * q.2 = q.2 * q.1 }, Fintype.card (N × N) :=
          Finset.sum_le_sum (fun q _ => hfib q)
      _ = Fintype.card { q : (X ⧸ N) × (X ⧸ N) // q.1 * q.2 = q.2 * q.1 } * (Fintype.card N) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_prod, sq]
  rw [commPairs_eq_card_mul_classNum, commPairs_eq_card_mul_classNum] at hcomm
  have hlag : Nat.card X = Nat.card (X ⧸ N) * Nat.card N := by
    rw [mul_comm, ← Subgroup.index_eq_card, Subgroup.card_mul_index]
  have hNpos : 0 < Nat.card N := Nat.card_pos
  have h1 : Nat.card N * (classNum X * Nat.card (X ⧸ N)) ≤
      Nat.card N * (classNum (X ⧸ N) * Nat.card X) := by
    calc Nat.card N * (classNum X * Nat.card (X ⧸ N))
        = Nat.card X * classNum X := by rw [hlag]; ring
      _ ≤ Nat.card (X ⧸ N) * classNum (X ⧸ N) * (Nat.card N) ^ 2 := hcomm
      _ = Nat.card N * (classNum (X ⧸ N) * (Nat.card (X ⧸ N) * Nat.card N)) := by ring
      _ = Nat.card N * (classNum (X ⧸ N) * Nat.card X) := by rw [← hlag]
  exact Nat.le_of_mul_le_mul_left h1 hNpos

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma classNum_subgroup_bound {X : Type*} [Group X] [Finite X] (Y : Subgroup X) :
    classNum X * Nat.card Y ≤ classNum Y * Nat.card X := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  have hrel : ∀ x : X,
      Fintype.card { z : X // x * z = z * x } ≤
        Y.index * Fintype.card { y : Y // x * y.1 = y.1 * x } := by
    intro x
    let C : Subgroup X := Subgroup.centralizer {x}
    have hC1 : Fintype.card { z : X // x * z = z * x } = Nat.card C := by
      rw [Nat.card_eq_fintype_card]
      apply Fintype.card_congr
      exact
        { toFun := fun z => ⟨z.1, by
            show z.1 ∈ Subgroup.centralizer {x}
            rw [Subgroup.mem_centralizer_iff]
            intro m hm
            rw [Set.mem_singleton_iff.mp hm]
            exact z.2⟩
          invFun := fun z => ⟨z.1,
            Subgroup.mem_centralizer_iff.mp z.2 x (Set.mem_singleton x)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hC2 : Fintype.card { y : Y // x * y.1 = y.1 * x } = Nat.card (C ⊓ Y : Subgroup X) := by
      rw [Nat.card_eq_fintype_card]
      apply Fintype.card_congr
      exact
        { toFun := fun y => ⟨y.1.1, ⟨by
            show y.1.1 ∈ Subgroup.centralizer {x}
            rw [Subgroup.mem_centralizer_iff]
            intro m hm
            rw [Set.mem_singleton_iff.mp hm]
            exact y.2, y.1.2⟩⟩
          invFun := fun y => ⟨⟨y.1, y.2.2⟩,
            Subgroup.mem_centralizer_iff.mp y.2.1 x (Set.mem_singleton x)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hC1, hC2]
    have hidx : (Y.subgroupOf C).index ≤ Y.index := by
      change Y.relIndex C ≤ Y.index
      rw [← Y.relIndex_top_right]
      exact Subgroup.relIndex_le_of_le_right le_top (by
        rw [Y.relIndex_top_right]
        exact Subgroup.index_ne_zero_of_finite)
    have hcard : Nat.card (Y.subgroupOf C) = Nat.card (C ⊓ Y : Subgroup X) := by
      apply Nat.card_congr
      exact
        { toFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
          invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    calc Nat.card C = Nat.card (Y.subgroupOf C) * (Y.subgroupOf C).index :=
          (Subgroup.card_mul_index (Y.subgroupOf C)).symm
      _ = (Y.subgroupOf C).index * Nat.card (C ⊓ Y : Subgroup X) := by rw [mul_comm, hcard]
      _ ≤ Y.index * Nat.card (C ⊓ Y : Subgroup X) := Nat.mul_le_mul_right _ hidx
  have hsum1 : commPairs X = ∑ x : X, Fintype.card { z : X // x * z = z * x } := by
    unfold commPairs
    rw [Nat.card_eq_fintype_card, ← Fintype.card_sigma]
    apply Fintype.card_congr
    exact
      { toFun := fun p => ⟨p.1.1, ⟨p.1.2, p.2⟩⟩
        invFun := fun p => ⟨(p.1, p.2.1), p.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hsum2 : ∑ x : X, Fintype.card { y : Y // x * y.1 = y.1 * x } =
      ∑ y : Y, Fintype.card { x : X // y.1 * x = x * y.1 } := by
    rw [← Fintype.card_sigma, ← Fintype.card_sigma]
    apply Fintype.card_congr
    exact
      { toFun := fun p => ⟨p.2.1, ⟨p.1, p.2.2.symm⟩⟩
        invFun := fun p => ⟨p.2.1, ⟨p.1, p.2.2.symm⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hsum3 : commPairs Y = ∑ y : Y, Fintype.card { z : Y // y.1 * z.1 = z.1 * y.1 } := by
    unfold commPairs
    rw [Nat.card_eq_fintype_card, ← Fintype.card_sigma]
    apply Fintype.card_congr
    exact
      { toFun := fun p => ⟨p.1.1, ⟨p.1.2, congrArg Subtype.val p.2⟩⟩
        invFun := fun p => ⟨(p.1, p.2.1), Subtype.ext p.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have hcomm : commPairs X ≤ Y.index ^ 2 * commPairs Y := by
    calc commPairs X
        = ∑ x : X, Fintype.card { z : X // x * z = z * x } := hsum1
      _ ≤ ∑ x : X, Y.index * Fintype.card { y : Y // x * y.1 = y.1 * x } :=
          Finset.sum_le_sum (fun x _ => hrel x)
      _ = Y.index * ∑ x : X, Fintype.card { y : Y // x * y.1 = y.1 * x } := by
          rw [Finset.mul_sum]
      _ = Y.index * ∑ y : Y, Fintype.card { x : X // y.1 * x = x * y.1 } := by rw [hsum2]
      _ ≤ Y.index * ∑ y : Y, Y.index * Fintype.card { z : Y // y.1 * z.1 = z.1 * y.1 } :=
          Nat.mul_le_mul_left _ (Finset.sum_le_sum (fun y _ => hrel y.1))
      _ = Y.index ^ 2 * commPairs Y := by rw [← Finset.mul_sum, ← hsum3, ← mul_assoc, sq]
  rw [commPairs_eq_card_mul_classNum, commPairs_eq_card_mul_classNum] at hcomm
  have hlag : Nat.card X = Nat.card Y * Y.index := (Subgroup.card_mul_index Y).symm
  have hipos : 0 < Y.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have h1 : Y.index * (classNum X * Nat.card Y) ≤ Y.index * (classNum Y * Nat.card X) := by
    calc Y.index * (classNum X * Nat.card Y)
        = Nat.card X * classNum X := by rw [hlag]; ring
      _ ≤ Y.index ^ 2 * (Nat.card Y * classNum Y) := hcomm
      _ = Y.index * (classNum Y * (Nat.card Y * Y.index)) := by ring
      _ = Y.index * (classNum Y * Nat.card X) := by rw [← hlag]
  exact Nat.le_of_mul_le_mul_left h1 hipos

end Prelims

section ArrowDef

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def HasArrow (t a p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p ∣ t ∧ q ∣ t ∧ p ≠ q ∧
    ∃ i ≥ 1, q ^ i ∣ t ∧ p ∣ q ^ i - 1 ∧ a * p ^ 2 * q ^ i ≤ t * (q ^ i + p ^ 2 - 1)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def hasArrowBool (t a p q : ℕ) : Bool :=
  if t == 0 then
    decide p.Prime && decide q.Prime && (p != q) && (a == 0)
  else
    decide p.Prime && decide q.Prime && (t % p == 0) && (t % q == 0) && (p != q) &&
      (List.range (Nat.log q t)).any fun k =>
        let qi := q ^ (k + 1)
        (t % qi == 0) && ((qi - 1) % p == 0) && decide (a * p ^ 2 * qi ≤ t * (qi + p ^ 2 - 1))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem hasArrowBool_iff (t a p q : ℕ) : hasArrowBool t a p q = true ↔ HasArrow t a p q := by
  unfold hasArrowBool HasArrow
  by_cases ht : t = 0
  · subst ht
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
      beq_iff_eq, dvd_zero, zero_mul, Nat.le_zero, mul_eq_zero, true_and]
    constructor
    · rintro ⟨⟨⟨hp, hq⟩, hne⟩, rfl⟩
      refine ⟨hp, hq, hne, p - 1, Nat.sub_pos_of_lt hp.one_lt, ?_, Or.inl (Or.inl rfl)⟩
      have hcop : Nat.Coprime q p := (Nat.coprime_primes hq hp).mpr hne.symm
      have hflt : q ^ (p - 1) ≡ 1 [MOD p] := by
        rw [← Nat.totient_prime hp]
        exact Nat.ModEq.pow_totient hcop
      have h1 : 1 ≤ q ^ (p - 1) := Nat.one_le_pow _ _ hq.pos
      exact (Nat.modEq_iff_dvd' h1).mp hflt.symm
    · rintro ⟨hp, hq, hne, i, _, _, ha⟩
      refine ⟨⟨⟨hp, hq⟩, hne⟩, ?_⟩
      rcases ha with (rfl | hp0) | hq0
      · rfl
      · exact absurd hp0 (pow_ne_zero 2 hp.ne_zero)
      · exact absurd hq0 (pow_ne_zero i hq.ne_zero)
  · simp only [beq_iff_eq, ht, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
      List.any_eq_true, List.mem_range, Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨⟨⟨⟨⟨hp, hq⟩, hpt⟩, hqt⟩, hne⟩, k, _, ⟨hqi, hpqi⟩, hineq⟩
      exact ⟨hp, hq, hpt, hqt, hne, k + 1, Nat.succ_pos k, hqi, hpqi, hineq⟩
    · rintro ⟨hp, hq, hpt, hqt, hne, i, hi, hqi, hpqi, hineq⟩
      refine ⟨⟨⟨⟨⟨hp, hq⟩, hpt⟩, hqt⟩, hne⟩, i - 1, ?_, ?_⟩
      · have hle : q ^ i ≤ t := Nat.le_of_dvd (Nat.pos_of_ne_zero ht) (Nat.dvd_iff_mod_eq_zero.mpr hqi)
        have hlog : i ≤ Nat.log q t := Nat.le_log_of_pow_le hq.one_lt hle
        omega
      · rw [Nat.sub_add_cancel hi]
        exact ⟨⟨hqi, hpqi⟩, hineq⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def fixedByAut {Y : Type*} [Group Y] (φ : MulAut Y) : Subgroup Y where
  carrier := { y : Y | φ y = y }
  mul_mem' := fun {a b} ha hb => by
    change φ (a * b) = a * b
    rw [map_mul, ha, hb]
  one_mem' := map_one φ
  inv_mem' := fun {a} ha => by
    change φ a⁻¹ = a⁻¹
    rw [map_inv, ha]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma card_fixedByAut_dvd {Y : Type*} [Group Y] [Finite Y] (φ : MulAut Y) :
    Nat.card (fixedByAut φ) ∣ Nat.card Y :=
  Subgroup.card_subgroup_dvd_card (fixedByAut φ)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem card_fixedByAut_modEq {Y : Type*} [Group Y] [Finite Y] {r : ℕ} (hr : r.Prime)
    (φ : MulAut Y) (hφ : φ ^ r = 1) :
    Nat.card (fixedByAut φ) ≡ Nat.card Y [MOD r] := by
  have : Fact r.Prime := ⟨hr⟩
  let C := Subgroup.zpowers φ
  have hC_pgroup : IsPGroup r C := by
    rw [isPGroup_iff_pow_pow_eq_one]
    rintro ⟨g, hg⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
    refine ⟨1, Subtype.ext ?_⟩
    change (φ ^ k) ^ (r ^ 1) = 1
    rw [pow_one, ← zpow_natCast, ← zpow_mul, mul_comm k (r : ℤ), zpow_mul, zpow_natCast, hφ, one_zpow]
  let : MulAction C Y :=
    { smul := fun g y => g.1 y
      one_smul := fun y => rfl
      mul_smul := fun g h y => rfl }
  have hmod := hC_pgroup.card_modEq_card_fixedPoints Y
  have hfix : Nat.card (MulAction.fixedPoints C Y) = Nat.card (fixedByAut φ) := by
    apply Nat.card_congr
    exact
      { toFun := fun y => ⟨y.1, y.2 ⟨φ, Subgroup.mem_zpowers φ⟩⟩
        invFun := fun y => ⟨y.1, by
          rintro ⟨g, hg⟩
          obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
          change (φ ^ k) y.1 = y.1
          have hy : φ y.1 = y.1 := y.2
          have hyinv : φ⁻¹ y.1 = y.1 := by
            have := congrArg (fun z => (φ⁻¹ : MulAut Y) z) hy
            simpa using this.symm
          clear hg
          induction k with
          | zero => rfl
          | succ n ih =>
            rw [zpow_add_one, MulAut.mul_apply, hy, ih]
          | pred n ih =>
            rw [zpow_sub_one, MulAut.mul_apply, hyinv, ih]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [← hfix]
  exact hmod.symm

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma card_fixedByAut_lt_of_ne_one {Y : Type*} [Group Y] [Finite Y]
    (φ : MulAut Y) (hφ : φ ≠ 1) :
    Nat.card (fixedByAut φ) < Nat.card Y := by
  have hne : fixedByAut φ ≠ ⊤ := by
    intro htop
    apply hφ
    ext y
    have hy : y ∈ fixedByAut φ := htop.symm ▸ Subgroup.mem_top y
    exact hy
  have hlt : 1 < (fixedByAut φ).index := Subgroup.one_lt_index_of_ne_top hne
  have hlag := Subgroup.card_mul_index (fixedByAut φ)
  have hpos : 0 < Nat.card (fixedByAut φ) := Nat.card_pos
  nlinarith

end ArrowDef

section FrattiniGL

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma isCoatom_normal_and_index_eq {Q : Type*} [Group Q] [Finite Q] {q : ℕ}
    (hq : q.Prime) (hQ : IsPGroup q Q) {M : Subgroup Q} (hM : IsCoatom M) :
    M.Normal ∧ M.index = q := by
  have : Fact q.Prime := ⟨hq⟩
  have : Group.IsNilpotent Q := hQ.isNilpotent
  have hMnorm : M.Normal := Group.normalizerCondition_of_isNilpotent.normal_of_coatom M hM
  refine ⟨hMnorm, ?_⟩
  have hQquot : IsPGroup q (Q ⧸ M) := hQ.to_quotient M
  have hnt : Nontrivial (Q ⧸ M) := by
    rw [nontrivial_iff_exists_ne (1 : Q ⧸ M)]
    obtain ⟨g, hg⟩ : ∃ g : Q, g ∉ M := by
      by_contra h
      push Not at h
      exact hM.1 (eq_top_iff.mpr (fun x _ => h x))
    exact ⟨QuotientGroup.mk g, fun h1 => hg ((QuotientGroup.eq_one_iff g).mp h1)⟩
  have hno_sub : ∀ K : Subgroup (Q ⧸ M), K = ⊥ ∨ K = ⊤ := by
    intro K
    by_cases hK : K = ⊤
    · exact Or.inr hK
    · left
      have hcomap_lt : K.comap (QuotientGroup.mk' M) < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop
        apply hK
        have := congrArg (Subgroup.map (QuotientGroup.mk' M)) htop
        rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M),
          Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective M)] at this
        exact this
      have hle : M ≤ K.comap (QuotientGroup.mk' M) := by
        intro x hx
        change QuotientGroup.mk' M x ∈ K
        rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
        exact K.one_mem
      have heq : M = K.comap (QuotientGroup.mk' M) := by
        by_contra hne
        exact hcomap_lt.ne (hM.2 _ (lt_of_le_of_ne hle hne))
      have := congrArg (Subgroup.map (QuotientGroup.mk' M)) heq.symm
      rw [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M)] at this
      rw [this, eq_bot_iff]
      rintro y ⟨x, hx, rfl⟩
      rw [QuotientGroup.mk'_apply]
      exact (QuotientGroup.eq_one_iff x).mpr hx
  obtain ⟨x, hx⟩ := exists_ne (1 : Q ⧸ M)
  have hz : Subgroup.zpowers x = ⊤ := (hno_sub _).resolve_left (by
    intro hbot
    apply hx
    have : x ∈ (⊥ : Subgroup (Q ⧸ M)) := hbot ▸ Subgroup.mem_zpowers x
    exact Subgroup.mem_bot.mp this)
  obtain ⟨k, hk⟩ := IsPGroup.iff_orderOf.mp hQquot x
  have hk1 : k = 1 := by
    by_cases hk0 : k = 0
    · exfalso; rw [hk0, pow_zero] at hk; exact hx (orderOf_eq_one_iff.mp hk)
    · by_contra hk_ne
      have hk2 : 2 ≤ k := by omega
      have hpow_ne1 : x ^ q ≠ 1 := by
        intro h1
        have hdvd : orderOf x ∣ q := orderOf_dvd_of_pow_eq_one h1
        rw [hk] at hdvd
        have hle := Nat.le_of_dvd hq.pos hdvd
        have hlt2 : q < q ^ k := by
          calc q = q ^ 1 := (pow_one q).symm
            _ < q ^ k := Nat.pow_lt_pow_right hq.one_lt (by omega)
        omega
      have hz2 : Subgroup.zpowers (x ^ q) = ⊤ := (hno_sub _).resolve_left (by
        intro hbot
        apply hpow_ne1
        exact Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers (x ^ q)))
      have hcard_eq : Nat.card (Subgroup.zpowers (x ^ q)) = Nat.card (Subgroup.zpowers x) := by
        rw [hz2, hz]
      rw [Nat.card_zpowers, Nat.card_zpowers, orderOf_pow, hk] at hcard_eq
      have hg : Nat.gcd (q ^ k) q = q := Nat.gcd_eq_right (dvd_pow_self q hk0)
      rw [hg] at hcard_eq
      have hdiv : q ^ k / q < q ^ k := Nat.div_lt_self (pow_pos hq.pos k) hq.one_lt
      omega
  rw [Subgroup.index_eq_card, ← Subgroup.card_top, ← hz, Nat.card_zpowers, hk, hk1, pow_one]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma frattini_quotient_comm_and_pow_eq_one {Q : Type*} [Group Q] [Finite Q] {q : ℕ}
    (hq : q.Prime) (hQ : IsPGroup q Q) :
    IsMulCommutative (Q ⧸ frattini Q) ∧ ∀ x : Q ⧸ frattini Q, x ^ q = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hcomm_mem : ∀ a b : Q, a * b * a⁻¹ * b⁻¹ ∈ frattini Q := by
    intro a b
    rw [frattini, Order.radical]
    simp only [Subgroup.mem_iInf]
    intro M hM
    obtain ⟨hMnorm, hMidx⟩ := isCoatom_normal_and_index_eq hq hQ hM
    have : M.Normal := hMnorm
    have hcard : Nat.card (Q ⧸ M) = q := by rwa [← Subgroup.index_eq_card]
    have : IsCyclic (Q ⧸ M) := isCyclic_of_prime_card hcard
    have hmul : ∀ u v : Q ⧸ M, u * v = v * u := fun u v => mul_comm' u v
    rw [← QuotientGroup.eq_one_iff]
    simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
    rw [hmul (QuotientGroup.mk a) (QuotientGroup.mk b)]
    group
  have hpow_mem : ∀ a : Q, a ^ q ∈ frattini Q := by
    intro a
    rw [frattini, Order.radical]
    simp only [Subgroup.mem_iInf]
    intro M hM
    obtain ⟨hMnorm, hMidx⟩ := isCoatom_normal_and_index_eq hq hQ hM
    have : M.Normal := hMnorm
    have : Fintype (Q ⧸ M) := Fintype.ofFinite (Q ⧸ M)
    have hcard : Fintype.card (Q ⧸ M) = q := by
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index_eq_card]
      exact hMidx
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hcard]
    exact pow_card_eq_one
  constructor
  · refine ⟨⟨fun x y => ?_⟩⟩
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    have h1 : (QuotientGroup.mk a : Q ⧸ frattini Q) * QuotientGroup.mk b *
        (QuotientGroup.mk a)⁻¹ * (QuotientGroup.mk b)⁻¹ = 1 := by
      simp only [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, QuotientGroup.eq_one_iff]
      exact hcomm_mem a b
    calc (QuotientGroup.mk a : Q ⧸ frattini Q) * QuotientGroup.mk b
        = ((QuotientGroup.mk a : Q ⧸ frattini Q) * QuotientGroup.mk b *
            (QuotientGroup.mk a)⁻¹ * (QuotientGroup.mk b)⁻¹) *
            (QuotientGroup.mk b * QuotientGroup.mk a) := by group
      _ = QuotientGroup.mk b * QuotientGroup.mk a := by rw [h1, one_mul]
  · intro x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact hpow_mem a

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def autToFrattiniQuot (Q : Type*) [Group Q] : MulAut Q →* MulAut (Q ⧸ frattini Q) where
  toFun φ :=
    QuotientGroup.congr (frattini Q) (frattini Q) φ
      (Subgroup.characteristic_iff_map_eq.mp (inferInstance : (frattini Q).Characteristic) φ)
  map_one' := by
    ext x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    simp [QuotientGroup.congr]
  map_mul' φ ψ := by
    ext x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
    simp [QuotientGroup.congr]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma autToFrattiniQuot_apply_mk {Q : Type*} [Group Q] (φ : MulAut Q) (a : Q) :
    autToFrattiniQuot Q φ (QuotientGroup.mk a) = QuotientGroup.mk (φ a) := by
  simp [autToFrattiniQuot, QuotientGroup.congr]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem isPGroup_ker_autToFrattiniQuot {Q : Type*} [Group Q] [Finite Q] {q : ℕ}
    (hq : q.Prime) (hQ : IsPGroup q Q) :
    IsPGroup q (autToFrattiniQuot Q).ker := by
  have : Fact q.Prime := ⟨hq⟩
  let π := QuotientGroup.mk' (frattini Q)
  let S := { f : (Q ⧸ frattini Q) → Q // ∀ x, π (f x) = x }
  have hS_card : Nat.card S = (Nat.card (frattini Q)) ^ Nat.card (Q ⧸ frattini Q) := by
    have : Fintype (Q ⧸ frattini Q) := Fintype.ofFinite _
    have : Fintype (frattini Q) := Fintype.ofFinite _
    choose sec hsec using QuotientGroup.mk'_surjective (frattini Q)
    have heq : S ≃ ((Q ⧸ frattini Q) → frattini Q) :=
      { toFun := fun f x => ⟨(sec x)⁻¹ * f.1 x, by
          have h1 : (sec x : Q ⧸ frattini Q) = (f.1 x : Q ⧸ frattini Q) :=
            (hsec x).trans (f.2 x).symm
          exact QuotientGroup.eq.mp h1⟩
        invFun := fun g => ⟨fun x => sec x * (g x).1, fun x => by
          rw [map_mul, hsec x, QuotientGroup.mk'_apply,
            (QuotientGroup.eq_one_iff _).mpr (g x).2, mul_one]⟩
        left_inv := fun f => by ext x; simp
        right_inv := fun g => by ext x; simp }
    rw [Nat.card_congr heq, Nat.card_fun]
  let K := (autToFrattiniQuot Q).ker
  let : MulAction K S :=
    { smul := fun φ f => ⟨fun x => φ.1 (f.1 x), fun x => by
        have hker : autToFrattiniQuot Q φ.1 = 1 := φ.2
        have h1 : autToFrattiniQuot Q φ.1 (QuotientGroup.mk (f.1 x)) = QuotientGroup.mk (f.1 x) := by
          rw [hker]; rfl
        rw [autToFrattiniQuot_apply_mk] at h1
        change QuotientGroup.mk (φ.1 (f.1 x)) = x
        rw [h1]
        exact f.2 x⟩
      one_smul := fun f => by ext x; rfl
      mul_smul := fun φ ψ f => by ext x; rfl }
  have hfree : ∀ (f : S) (φ : K), φ • f = f → φ = 1 := by
    intro f φ hfix
    have hsup : Subgroup.closure (Set.range f.1) ⊔ frattini Q = ⊤ := by
      rw [eq_top_iff]
      intro a _
      have hmem : (f.1 (π a))⁻¹ * a ∈ frattini Q :=
        QuotientGroup.eq.mp (f.2 (π a))
      have ha : a = f.1 (π a) * ((f.1 (π a))⁻¹ * a) := by group
      rw [ha]
      exact Subgroup.mul_mem _
        (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨π a, rfl⟩))
        (Subgroup.mem_sup_right hmem)
    have hgen : Subgroup.closure (Set.range f.1) = ⊤ := frattini_nongenerating hsup
    ext a
    have ha : a ∈ Subgroup.closure (Set.range f.1) := hgen.symm ▸ Subgroup.mem_top a
    refine Subgroup.closure_induction ?_ (map_one φ.1) (fun x y _ _ hx hy => by
      simp [map_mul, hx, hy]) (fun x _ hx => by simp [map_inv, hx]) ha
    rintro _ ⟨x, rfl⟩
    exact congrFun (congrArg Subtype.val hfix) x
  have hK_dvd_S : Nat.card K ∣ Nat.card S := by
    classical
    have : Fintype S := Fintype.ofFinite S
    have : Fintype K := Fintype.ofFinite K
    have horb : ∀ f : S, Fintype.card (MulAction.orbit K f) = Fintype.card K := by
      intro f
      have hst := MulAction.card_orbit_mul_card_stabilizer_eq_card_group K f
      have hstab : Fintype.card (MulAction.stabilizer K f) = 1 := by
        rw [Fintype.card_eq_one_iff]
        exact ⟨⟨1, one_mem _⟩, fun ⟨φ, hφ⟩ => Subtype.ext (hfree f φ hφ)⟩
      rw [hstab, mul_one] at hst
      exact hst
    let qmap : S → MulAction.orbitRel.Quotient K S := Quotient.mk''
    have hfib : ∀ ω : MulAction.orbitRel.Quotient K S,
        Fintype.card { f : S // qmap f = ω } = Fintype.card K := by
      intro ω
      rw [← horb (Quotient.out ω)]
      apply Fintype.card_congr
      exact
        { toFun := fun ⟨f, hf⟩ => ⟨f, by
            have hrel : (MulAction.orbitRel K S) f (Quotient.out ω) :=
              Quotient.exact' (hf.trans (Quotient.out_eq' ω).symm)
            exact (MulAction.orbitRel_apply.mp hrel)⟩
          invFun := fun ⟨f, hf⟩ => ⟨f, by
            have hrel : (MulAction.orbitRel K S) f (Quotient.out ω) :=
              MulAction.orbitRel_apply.mpr hf
            exact (Quotient.sound' hrel).trans (Quotient.out_eq' ω)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hsum : Fintype.card S =
        ∑ ω : MulAction.orbitRel.Quotient K S, Fintype.card { f : S // qmap f = ω } := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv qmap).symm
    rw [hsum]
    simp_rw [hfib]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact dvd_mul_left _ _
  have hPhi_pgroup : IsPGroup q (frattini Q) := hQ.to_subgroup (frattini Q)
  obtain ⟨m, hm⟩ := IsPGroup.iff_card.mp hPhi_pgroup
  rw [hS_card, hm, ← pow_mul] at hK_dvd_S
  exact IsPGroup.of_card_dvd_pow hK_dvd_S

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
abbrev zmodModuleOfExpPrime {A : Type*} [CommGroup A] {p : ℕ} (hp : p.Prime)
    (hexp : ∀ a : A, a ^ p = 1) : Module (ZMod p) (Additive A) where
  smul c x := c.val • x
  one_smul x := by
    have : Fact (1 < p) := ⟨hp.one_lt⟩
    change (1 : ZMod p).val • x = x
    rw [ZMod.val_one, one_nsmul]
  mul_smul c d x := by
    have : NeZero p := ⟨hp.ne_zero⟩
    change (c * d).val • x = c.val • (d.val • x)
    rw [← mul_nsmul', ZMod.val_mul]
    have hmod : (c.val * d.val) % p + p * ((c.val * d.val) / p) = c.val * d.val :=
      Nat.mod_add_div _ _
    have hpx : ∀ y : Additive A, p • y = 0 := fun y => hexp y.toMul
    calc ((c.val * d.val) % p) • x
        = ((c.val * d.val) % p) • x + ((c.val * d.val) / p) • (p • x) := by
          rw [hpx, smul_zero, add_zero]
      _ = ((c.val * d.val) % p + p * ((c.val * d.val) / p)) • x := by
          rw [← mul_nsmul', ← add_nsmul, mul_comm ((c.val * d.val) / p) p]
      _ = (c.val * d.val) • x := by rw [hmod]
  smul_zero c := nsmul_zero c.val
  smul_add c x y := nsmul_add x y c.val; add_smul c d x := by
    have : NeZero p := ⟨hp.ne_zero⟩
    change (c + d).val • x = c.val • x + d.val • x
    rw [← add_nsmul, ZMod.val_add]
    have hmod : (c.val + d.val) % p + p * ((c.val + d.val) / p) = c.val + d.val :=
      Nat.mod_add_div _ _
    have hpx : ∀ y : Additive A, p • y = 0 := fun y => hexp y.toMul
    calc ((c.val + d.val) % p) • x
        = ((c.val + d.val) % p) • x + ((c.val + d.val) / p) • (p • x) := by
          rw [hpx, smul_zero, add_zero]
      _ = ((c.val + d.val) % p + p * ((c.val + d.val) / p)) • x := by
          rw [← mul_nsmul', ← add_nsmul, mul_comm ((c.val + d.val) / p) p]
      _ = (c.val + d.val) • x := by rw [hmod]
  zero_smul x := by
    change (0 : ZMod p).val • x = 0
    simp

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem card_dvd_prod_prime_pow_sub_one_of_faithful_isPGroup
    {Q R : Type*} [Group Q] [Finite Q] [Group R] [Finite R]
    {p r m : ℕ} (hp : p.Prime) (hr : r.Prime) (hneq : r ≠ p)
    (hQcard : Nat.card Q = p ^ m) (hR : IsPGroup r R)
    (ρ : R →* MulAut Q) (hρ : Function.Injective ρ) :
    ∃ j ≤ m, Nat.card (Q ⧸ frattini Q) = p ^ j ∧
      Nat.card R ∣ ∏ i ∈ Finset.Icc 1 j, (p ^ i - 1) ∧
      Nat.card R ∣ ∏ i ∈ Finset.Icc 1 m, (p ^ i - 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact r.Prime := ⟨hr⟩
  have hQ : IsPGroup p Q := IsPGroup.of_card hQcard
  obtain ⟨hcomm, hpow⟩ := frattini_quotient_comm_and_pow_eq_one hp hQ
  let : CommGroup (Q ⧸ frattini Q) := commGroupOfIsMulCommutative hcomm
  let : Module (ZMod p) (Additive (Q ⧸ frattini Q)) := zmodModuleOfExpPrime hp hpow
  let ψ : R →* MulAut (Q ⧸ frattini Q) := (autToFrattiniQuot Q).comp ρ
  have hψ_inj : Function.Injective ψ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    have hker : ρ x ∈ (autToFrattiniQuot Q).ker := hx
    have hp_ord : ∃ k, orderOf (⟨ρ x, hker⟩ : (autToFrattiniQuot Q).ker) = p ^ k :=
      IsPGroup.iff_orderOf.mp (isPGroup_ker_autToFrattiniQuot hp hQ) ⟨ρ x, hker⟩
    have hr_ord : ∃ l, orderOf x = r ^ l := IsPGroup.iff_orderOf.mp hR x
    obtain ⟨k, hk⟩ := hp_ord
    obtain ⟨l, hl⟩ := hr_ord
    rw [Subgroup.orderOf_mk] at hk
    have hord_eq : orderOf (ρ x) = orderOf x := orderOf_injective ρ hρ x
    rw [hord_eq, hl] at hk
    have hl0 : l = 0 := by
      by_contra hne
      have hdvd : r ∣ p ^ k := hk ▸ dvd_pow_self r hne
      exact hneq ((Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hdvd))
    rw [hl0, pow_zero] at hl
    exact Subgroup.mem_bot.mpr (orderOf_eq_one_iff.mp hl)
  let V := Additive (Q ⧸ frattini Q)
  have : Finite V := inferInstanceAs (Finite (Q ⧸ frattini Q))
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  let j := Module.finrank (ZMod p) V
  let b : Module.Basis (Fin j) (ZMod p) V := Module.finBasis (ZMod p) V
  have hVcard : Nat.card (Q ⧸ frattini Q) = p ^ j := by
    have h1 : Nat.card V = Nat.card (Fin j → ZMod p) := Nat.card_congr b.equivFun.toEquiv
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin] at h1
    exact h1
  have hjm : j ≤ m := by
    have hdvd : Nat.card (Q ⧸ frattini Q) ∣ Nat.card Q := Subgroup.card_quotient_dvd_card (frattini Q)
    rw [hVcard, hQcard] at hdvd
    exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
  let toLinEquiv : MulAut (Q ⧸ frattini Q) →* (V ≃ₗ[ZMod p] V) :=
    { toFun := fun φ =>
        { toFun := fun v => Additive.ofMul (φ v.toMul)
          invFun := fun v => Additive.ofMul (φ.symm v.toMul)
          left_inv := fun v => by simp
          right_inv := fun v => by simp
          map_add' := fun u v => by
            change Additive.ofMul (φ (u.toMul * v.toMul)) =
              Additive.ofMul (φ u.toMul * φ v.toMul)
            rw [map_mul]
          map_smul' := fun c v => by
            simp only [RingHom.id_apply]
            have hsmul : ∀ (a : ZMod p) (w : V), a • w = a.val • w := fun _ _ => rfl
            rw [hsmul, hsmul]
            change Additive.ofMul (φ (Additive.toMul (c.val • v))) =
              c.val • Additive.ofMul (φ (Additive.toMul v))
            rw [toMul_nsmul, map_pow]
            rfl }
      map_one' := by ext v; rfl
      map_mul' := fun φ ψ => by ext v; rfl }
  let toGL : MulAut (Q ⧸ frattini Q) →* Matrix.GeneralLinearGroup (Fin j) (ZMod p) :=
    (Matrix.GeneralLinearGroup.toLin' b).symm.toMonoidHom.comp
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) V).symm.toMonoidHom.comp toLinEquiv)
  have htoGL_inj : Function.Injective toGL := by
    refine ((Matrix.GeneralLinearGroup.toLin' b).symm.injective.comp
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv (ZMod p) V).symm.injective.comp ?_))
    intro φ₁ φ₂ h
    ext x
    have := LinearEquiv.congr_fun h (Additive.ofMul x)
    exact this
  let emb : R →* Matrix.GeneralLinearGroup (Fin j) (ZMod p) := toGL.comp ψ
  have hemb_inj : Function.Injective emb := htoGL_inj.comp hψ_inj
  have hdvd_GL : Nat.card R ∣ Nat.card (Matrix.GeneralLinearGroup (Fin j) (ZMod p)) := by
    have hcard_range : Nat.card emb.range = Nat.card R :=
      Nat.card_congr (MulEquiv.ofBijective emb.rangeRestrict
        ⟨fun a b h => hemb_inj (congrArg Subtype.val h), emb.rangeRestrict_surjective⟩).symm.toEquiv
    rw [← hcard_range]
    exact Subgroup.card_subgroup_dvd_card emb.range
  have hGLcard : Nat.card (Matrix.GeneralLinearGroup (Fin j) (ZMod p)) =
      (∏ k : Fin j, p ^ (k : ℕ)) * (∏ i ∈ Finset.Icc 1 j, (p ^ i - 1)) := by
    rw [Matrix.card_GL_field (𝔽 := ZMod p) j]
    simp only [ZMod.card p]
    have hfac : ∀ k : Fin j, p ^ j - p ^ (k : ℕ) = p ^ (k : ℕ) * (p ^ (j - k) - 1) := by
      intro k
      rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le (le_of_lt k.2)]
    simp_rw [hfac, Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_bij (fun (k : Fin j) _ => j - (k : ℕ)) ?_ ?_ ?_ ?_
    · intro k _; simp only [Finset.mem_Icc]; omega
    · intro a _ b _ h; ext; omega
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      exact ⟨⟨j - i, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
    · intro k _; rfl
  rw [hGLcard] at hdvd_GL
  have hcop : Nat.Coprime (Nat.card R) (∏ k : Fin j, p ^ (k : ℕ)) := by
    obtain ⟨t, ht⟩ := IsPGroup.iff_card.mp hR
    rw [ht]
    exact Nat.Coprime.prod_right fun k _ =>
      ((Nat.coprime_primes hr hp).mpr hneq).pow t k
  have hdvd_j : Nat.card R ∣ ∏ i ∈ Finset.Icc 1 j, (p ^ i - 1) :=
    hcop.dvd_of_dvd_mul_left hdvd_GL
  have hdvd_m : Nat.card R ∣ ∏ i ∈ Finset.Icc 1 m, (p ^ i - 1) :=
    dvd_trans hdvd_j (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right hjm))
  exact ⟨j, hjm, hVcard, hdvd_j, hdvd_m⟩

end FrattiniGL

section CyclicQuotients

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def jordanTotient2 (e : ℕ) : ℕ :=
  ((Finset.range e ×ˢ Finset.range e).filter (fun p => Nat.gcd (Nat.gcd p.1 p.2) e = 1)).card

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma jordanTotient2_one : jordanTotient2 1 = 1 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma jordanTotient2_three : jordanTotient2 3 = 8 := by decide
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma jordanTotient2_nine : jordanTotient2 9 = 72 := by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma jordanTotient2_prime {p : ℕ} (hp : p.Prime) : jordanTotient2 p = p ^ 2 - 1 := by
  unfold jordanTotient2
  have hsub : ((Finset.range p ×ˢ Finset.range p).filter
      (fun x => Nat.gcd (Nat.gcd x.1 x.2) p = 1)) =
      (Finset.range p ×ˢ Finset.range p).erase (0, 0) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_erase,
      ne_eq, Prod.mk.injEq, not_and]
    constructor
    · rintro ⟨⟨ha, hb⟩, hgcd⟩
      refine ⟨?_, ha, hb⟩
      rintro rfl rfl
      simp [hp.ne_one] at hgcd
    · rintro ⟨hne, ha, hb⟩
      refine ⟨⟨ha, hb⟩, ?_⟩
      rcases hp.eq_one_or_self_of_dvd (Nat.gcd (Nat.gcd a b) p) (Nat.gcd_dvd_right _ _) with h1 | hp_dvd
      · exact h1
      · exfalso
        have hd1 : p ∣ Nat.gcd a b := hp_dvd ▸ Nat.gcd_dvd_left _ _
        have ha0 : a = 0 := Nat.eq_zero_of_dvd_of_lt (dvd_trans hd1 (Nat.gcd_dvd_left a b)) ha
        have hb0 : b = 0 := Nat.eq_zero_of_dvd_of_lt (dvd_trans hd1 (Nat.gcd_dvd_right a b)) hb
        exact hne ha0 hb0
  rw [hsub, Finset.card_erase_of_mem (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp.pos,
    Finset.mem_range.mpr hp.pos⟩), Finset.card_product, Finset.card_range, sq]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def cf_conjAutNormal {X : Type*} [Group X] (Y : Subgroup X) [hY : Y.Normal] (x : X) : MulAut Y where
  toFun y := ⟨x * y.1 * x⁻¹, hY.conj_mem y.1 y.2 x⟩
  invFun y := ⟨x⁻¹ * y.1 * x, by simpa using hY.conj_mem y.1 y.2 x⁻¹⟩
  left_inv y := by ext; change x⁻¹ * (x * y.1 * x⁻¹) * x = y.1; group
  right_inv y := by ext; change x * (x⁻¹ * y.1 * x) * x⁻¹ = y.1; group
  map_mul' a b := by ext; change x * (a.1 * b.1) * x⁻¹ = (x * a.1 * x⁻¹) * (x * b.1 * x⁻¹); group

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma conjAutNormal_one {X : Type*} [Group X] (Y : Subgroup X) [Y.Normal] :
    cf_conjAutNormal Y 1 = 1 := by
  ext y; change 1 * y.1 * 1⁻¹ = y.1; group

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma conjAutNormal_mul {X : Type*} [Group X] (Y : Subgroup X) [Y.Normal] (x₁ x₂ : X) :
    cf_conjAutNormal Y (x₁ * x₂) = cf_conjAutNormal Y x₁ * cf_conjAutNormal Y x₂ := by
  ext y; change (x₁ * x₂) * y.1 * (x₁ * x₂)⁻¹ = x₁ * (x₂ * y.1 * x₂⁻¹) * x₁⁻¹; group

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def conjClassAct {X : Type*} [Group X] (Y : Subgroup X) [Y.Normal] :
    (X ⧸ Y) → ConjClasses Y → ConjClasses Y :=
  Quotient.lift (fun x c => ConjClasses.map (cf_conjAutNormal Y x).toMonoidHom c) (by
    intro x₁ x₂ hrel
    funext c
    refine Quotient.inductionOn c (fun y => ?_)
    change ConjClasses.map (cf_conjAutNormal Y x₁).toMonoidHom (ConjClasses.mk y) =
      ConjClasses.map (cf_conjAutNormal Y x₂).toMonoidHom (ConjClasses.mk y)
    rw [conjClasses_map_mk, conjClasses_map_mk, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    have hmem : x₁⁻¹ * x₂ ∈ Y := QuotientGroup.leftRel_apply.mp hrel
    let y₀ : Y := ⟨x₁⁻¹ * x₂, hmem⟩
    let u : Y := cf_conjAutNormal Y x₁ y₀
    refine ⟨u, ?_⟩
    ext
    change (x₁ * (x₁⁻¹ * x₂) * x₁⁻¹) * (x₁ * y.1 * x₁⁻¹) * (x₁ * (x₁⁻¹ * x₂) * x₁⁻¹)⁻¹ =
      x₂ * y.1 * x₂⁻¹
    group)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma conjClassAct_mk {X : Type*} [Group X] (Y : Subgroup X) [Y.Normal] (x : X) (y : Y) :
    conjClassAct Y (QuotientGroup.mk x) (ConjClasses.mk y) =
      ConjClasses.mk (cf_conjAutNormal Y x y) := rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma conjClassAct_one {X : Type*} [Group X] (Y : Subgroup X) [Y.Normal] (c : ConjClasses Y) :
    conjClassAct Y 1 c = c := by
  obtain ⟨y, rfl⟩ := conjClasses_surj c
  change conjClassAct Y (QuotientGroup.mk 1) (ConjClasses.mk y) = ConjClasses.mk y
  rw [conjClassAct_mk, conjAutNormal_one]
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma conjClassAct_mul {X : Type*} [Group X] (Y : Subgroup X) [Y.Normal]
    (q₁ q₂ : X ⧸ Y) (c : ConjClasses Y) :
    conjClassAct Y (q₁ * q₂) c = conjClassAct Y q₁ (conjClassAct Y q₂ c) := by
  obtain ⟨x₁, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨x₂, rfl⟩ := QuotientGroup.mk_surjective q₂
  obtain ⟨y, rfl⟩ := conjClasses_surj c
  change conjClassAct Y (QuotientGroup.mk (x₁ * x₂)) (ConjClasses.mk y) =
    conjClassAct Y (QuotientGroup.mk x₁) (conjClassAct Y (QuotientGroup.mk x₂) (ConjClasses.mk y))
  rw [conjClassAct_mk, conjClassAct_mk, conjClassAct_mk, conjAutNormal_mul]
  rfl

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
noncomputable def fixedClassCount {X : Type*} [Group X] (Y : Subgroup X) [Y.Normal] (e : ℕ) : ℕ :=
  Nat.card { c : ConjClasses Y // ∀ q : X ⧸ Y, q ^ e = 1 → conjClassAct Y q c = c }

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma fixedClassCount_one {X : Type*} [Group X] (Y : Subgroup X) [Y.Normal] :
    fixedClassCount Y 1 = classNum Y := by
  unfold fixedClassCount classNum
  apply Nat.card_congr
  exact
    { toFun := Subtype.val
      invFun := fun c => ⟨c, fun q hq => by rw [pow_one] at hq; rw [hq, conjClassAct_one]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma fixedClassCount_pos {X : Type*} [Group X] [Finite X] (Y : Subgroup X) [Y.Normal] (e : ℕ) :
    1 ≤ fixedClassCount Y e := by
  unfold fixedClassCount
  have : Nonempty { c : ConjClasses Y // ∀ q : X ⧸ Y, q ^ e = 1 → conjClassAct Y q c = c } :=
    ⟨⟨ConjClasses.mk 1, fun q _ => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      rw [conjClassAct_mk, map_one]⟩⟩
  exact Nat.card_pos

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma fixedClassCount_le_of_dvd {X : Type*} [Group X] [Finite X] (Y : Subgroup X) [Y.Normal]
    {e₁ e₂ : ℕ} (hdvd : e₁ ∣ e₂) :
    fixedClassCount Y e₂ ≤ fixedClassCount Y e₁ := by
  unfold fixedClassCount
  obtain ⟨k, rfl⟩ := hdvd
  exact Nat.card_le_card_of_injective
    (fun c => ⟨c.1, fun q hq => c.2 q (by rw [pow_mul, hq, one_pow])⟩)
    (fun a b h => Subtype.ext (by simpa using congrArg Subtype.val h))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma fixedClassCount_le_classNum {X : Type*} [Group X] [Finite X] (Y : Subgroup X) [Y.Normal]
    (e : ℕ) : fixedClassCount Y e ≤ classNum Y := by
  rw [← fixedClassCount_one Y]
  exact fixedClassCount_le_of_dvd Y (one_dvd e)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma odd_fixedClassCount_of_odd {X : Type*} [Group X] [Finite X] (Y : Subgroup X) [Y.Normal]
    (hodd : Odd (Nat.card X)) (e : ℕ) : Odd (fixedClassCount Y e) := by
  have hYodd : Odd (Nat.card Y) := hodd.of_dvd_nat (Subgroup.card_subgroup_dvd_card Y)
  let F := { c : ConjClasses Y // ∀ q : X ⧸ Y, q ^ e = 1 → conjClassAct Y q c = c }
  
  let invClass : ConjClasses Y → ConjClasses Y :=
    Quotient.lift (fun y : Y => ConjClasses.mk y⁻¹) (by
      intro a b hab
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
      obtain ⟨g, rfl⟩ := isConj_iff.mp hab
      exact ⟨g, by group⟩)
  have hinv_mk : ∀ y : Y, invClass (ConjClasses.mk y) = ConjClasses.mk y⁻¹ := fun _ => rfl
  have hinv_inv : ∀ c : ConjClasses Y, invClass (invClass c) = c := fun c => by
    obtain ⟨y, rfl⟩ := conjClasses_surj c
    rw [hinv_mk, hinv_mk, inv_inv]
  have hinv_comm : ∀ (q : X ⧸ Y) (c : ConjClasses Y),
      conjClassAct Y q (invClass c) = invClass (conjClassAct Y q c) := by
    intro q c
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨y, rfl⟩ := conjClasses_surj c
    rw [hinv_mk, conjClassAct_mk, conjClassAct_mk, hinv_mk, map_inv]
  
  have hinv_fix : ∀ c : ConjClasses Y, invClass c = c → c = ConjClasses.mk 1 := by
    intro c hc
    obtain ⟨y, rfl⟩ := conjClasses_surj c
    rw [hinv_mk] at hc
    obtain ⟨g, hg⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hc)
    have hg1 : g * y * g⁻¹ = y⁻¹ := by
      have h := congrArg Inv.inv hg
      calc g * y * g⁻¹ = (g * y⁻¹ * g⁻¹)⁻¹ := by group
        _ = y⁻¹ := h
    have hg2 : g ^ 2 * y * (g ^ 2)⁻¹ = y := by
      rw [sq]
      calc g * g * y * (g * g)⁻¹ = g * (g * y * g⁻¹) * g⁻¹ := by group
        _ = g * y⁻¹ * g⁻¹ := by rw [hg1]
        _ = y := hg
    have hord_odd : Odd (orderOf g) := hYodd.of_dvd_nat (orderOf_dvd_natCard g)
    obtain ⟨k, hk⟩ := hord_odd
    have hg_pow : g = (g ^ 2) ^ (k + 1) := by
      have h1 : g ^ (2 * k + 1) = 1 := hk ▸ pow_orderOf_eq_one g
      calc g = g * 1 := (mul_one g).symm
        _ = g * g ^ (2 * k + 1) := by rw [h1]
        _ = g ^ (2 * k + 2) := by rw [← pow_succ']
        _ = g ^ (2 * (k + 1)) := by ring_nf
        _ = (g ^ 2) ^ (k + 1) := by rw [pow_mul]
    have hcomm_g2 : Commute (g ^ 2) y := by
      change g ^ 2 * y = y * g ^ 2
      calc g ^ 2 * y = g ^ 2 * y * (g ^ 2)⁻¹ * g ^ 2 := by group
        _ = y * g ^ 2 := by rw [hg2]
    have hcomm_g : Commute g y := by
      rw [hg_pow]
      exact hcomm_g2.pow_left (k + 1)
    have hy_inv : y⁻¹ = y := by
      calc y⁻¹ = g * y * g⁻¹ := hg1.symm
        _ = y * g * g⁻¹ := by rw [hcomm_g.eq]
        _ = y := by group
    have hy2 : y ^ 2 = 1 := by
      calc y ^ 2 = y⁻¹ * y := by rw [sq, hy_inv]
        _ = 1 := inv_mul_cancel y
    have hy_ord_dvd : orderOf y ∣ 2 := orderOf_dvd_of_pow_eq_one hy2
    have hy_ord_odd : Odd (orderOf y) := hYodd.of_dvd_nat (orderOf_dvd_natCard y)
    have hy_ord_1 : orderOf y = 1 := by
      have hle := Nat.le_of_dvd (by norm_num) hy_ord_dvd
      obtain ⟨m, hm⟩ := hy_ord_odd
      omega
    rw [orderOf_eq_one_iff.mp hy_ord_1]
  
  let ι : F → F := fun c => ⟨invClass c.1, fun q hq => by rw [hinv_comm, c.2 q hq]⟩
  have hι_inv : Function.Involutive ι := fun c => Subtype.ext (hinv_inv c.1)
  have hι_fix : ∀ c : F, ι c = c ↔ c.1 = ConjClasses.mk 1 := by
    intro c
    constructor
    · intro h; exact hinv_fix c.1 (congrArg Subtype.val h)
    · intro h
      apply Subtype.ext
      change invClass c.1 = c.1
      rw [h, hinv_mk, inv_one]
  let c₀ : F := ⟨ConjClasses.mk 1, fun q _ => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
    rw [conjClassAct_mk, map_one]⟩
  let G2 := Multiplicative (ZMod 2)
  have hG2_pgroup : IsPGroup 2 G2 := IsPGroup.of_card (by
    change Nat.card (ZMod 2) = 2 ^ 1
    rw [Nat.card_zmod, pow_one])
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hzmod2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := fun x => by
    fin_cases x
    · left; rfl
    · right; rfl
  let : MulAction G2 F :=
    { smul := fun g c => if (g.toAdd : ZMod 2) = 0 then c else ι c
      one_smul := fun c => by change (if (0 : ZMod 2) = 0 then c else ι c) = c; simp
      mul_smul := fun a b c => by
        change (if a.toAdd + b.toAdd = (0 : ZMod 2) then c else ι c) =
          (if a.toAdd = (0 : ZMod 2) then (if b.toAdd = 0 then c else ι c)
           else ι (if b.toAdd = 0 then c else ι c))
        rcases hzmod2 a.toAdd with ha | ha <;> rcases hzmod2 b.toAdd with hb | hb
        · simp [ha, hb]
        · simp [ha, hb]
        · simp [ha, hb]
        · have h11 : (1 : ZMod 2) + 1 = 0 := rfl
          simp [ha, hb, h11, hι_inv c] }
  have hmod := hG2_pgroup.card_modEq_card_fixedPoints F
  have hfix_card : Nat.card (MulAction.fixedPoints G2 F) = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩, ⟨⟨c₀, fun g => ?_⟩⟩⟩
    · have ha : a.1 = c₀ := Subtype.ext ((hι_fix a.1).mp (by
        have h1 : (if ((1 : ZMod 2) : ZMod 2) = 0 then a.1 else ι a.1) = a.1 :=
          a.2 (Multiplicative.ofAdd (1 : ZMod 2))
        simpa using h1))
      have hb : b.1 = c₀ := Subtype.ext ((hι_fix b.1).mp (by
        have h1 : (if ((1 : ZMod 2) : ZMod 2) = 0 then b.1 else ι b.1) = b.1 :=
          b.2 (Multiplicative.ofAdd (1 : ZMod 2))
        simpa using h1))
      exact Subtype.ext (ha.trans hb.symm)
    · change (if (g.toAdd : ZMod 2) = 0 then c₀ else ι c₀) = c₀
      split_ifs with h
      · rfl
      · exact (hι_fix c₀).mpr rfl
  rw [hfix_card] at hmod
  exact Nat.odd_iff.mpr hmod

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
noncomputable def fiberCommCount {X : Type*} [Group X] (Y : Subgroup X) [Y.Normal]
    (u v : X ⧸ Y) : ℕ :=
  Nat.card { p : X × X // QuotientGroup.mk p.1 = u ∧ QuotientGroup.mk p.2 = v ∧
    p.1 * p.2 = p.2 * p.1 }

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma fiberCommCount_swap {X : Type*} [Group X] (Y : Subgroup X) [Y.Normal] (u v : X ⧸ Y) :
    fiberCommCount Y u v = fiberCommCount Y v u := by
  unfold fiberCommCount
  apply Nat.card_congr
  exact
    { toFun := fun ⟨⟨a, b⟩, ha, hb, h⟩ => ⟨(b, a), hb, ha, h.symm⟩
      invFun := fun ⟨⟨a, b⟩, ha, hb, h⟩ => ⟨(b, a), hb, ha, h.symm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma fiberCommCount_shear {X : Type*} [Group X] (Y : Subgroup X) [Y.Normal]
    (u v : X ⧸ Y) :
    fiberCommCount Y u v = fiberCommCount Y u (u⁻¹ * v) := by
  unfold fiberCommCount
  apply Nat.card_congr
  exact
    { toFun := fun ⟨⟨a, b⟩, ha, hb, h⟩ =>
        ⟨(a, a⁻¹ * b), ha, by rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ha, hb], by
          calc a * (a⁻¹ * b) = b := by group
            _ = a⁻¹ * (a * b) := by group
            _ = a⁻¹ * (b * a) := by rw [h]
            _ = a⁻¹ * b * a := by group⟩
      invFun := fun ⟨⟨a, b⟩, ha, hb, h⟩ =>
        ⟨(a, a * b), ha, by rw [QuotientGroup.mk_mul, ha, hb]; group, by
          calc a * (a * b) = a * (b * a) := by rw [h]
            _ = a * b * a := by group⟩
      left_inv := fun ⟨⟨a, b⟩, _⟩ => by ext <;> simp
      right_inv := fun ⟨⟨a, b⟩, _⟩ => by ext <;> simp }

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma fiberCommCount_pow_eq_gcd {X : Type*} [Group X] (Y : Subgroup X) [Y.Normal]
    (g : X ⧸ Y) : ∀ a b : ℕ, fiberCommCount Y (g ^ a) (g ^ b) =
      fiberCommCount Y (g ^ Nat.gcd a b) 1 := by
  intro a b
  induction h : a + b using Nat.strong_induction_on generalizing a b with
  | ind s ih =>
    by_cases hb : b = 0
    · subst hb; simp
    · by_cases ha : a = 0
      · subst ha; rw [Nat.gcd_zero_left, fiberCommCount_swap]; simp
      · by_cases hle : a ≤ b
        · have hsub : a + (b - a) < s := by omega
          have h1 : fiberCommCount Y (g ^ a) (g ^ b) =
              fiberCommCount Y (g ^ a) (g ^ (b - a)) := by
            rw [fiberCommCount_shear]
            congr 1
            rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_natCast]
            congr 1
            omega
          rw [h1, ih (a + (b - a)) hsub a (b - a) rfl]
          congr 2
          rw [Nat.gcd_sub_self_right hle]
        · have hlt : b ≤ a := by omega
          have hsub : b + (a - b) < s := by omega
          rw [fiberCommCount_swap]
          have h1 : fiberCommCount Y (g ^ b) (g ^ a) =
              fiberCommCount Y (g ^ b) (g ^ (a - b)) := by
            rw [fiberCommCount_shear]
            congr 1
            rw [← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add, ← zpow_natCast]
            congr 1
            omega
          rw [h1, ih (b + (a - b)) hsub b (a - b) rfl]
          congr 2
          rw [Nat.gcd_sub_self_right hlt, Nat.gcd_comm]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma fiberCommCount_one_right {X : Type*} [Group X] [Finite X] (Y : Subgroup X) [hY : Y.Normal]
    (w : X ⧸ Y) :
    fiberCommCount Y w 1 = Nat.card Y * Nat.card { c : ConjClasses Y // conjClassAct Y w c = c } := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Fintype Y := Fintype.ofFinite Y
  have : Fintype (ConjClasses Y) := Fintype.ofFinite (ConjClasses Y)
  obtain ⟨x₀, rfl⟩ := QuotientGroup.mk_surjective w
  
  have heq : { p : X × X // QuotientGroup.mk p.1 = (QuotientGroup.mk x₀ : X ⧸ Y) ∧
      QuotientGroup.mk p.2 = (1 : X ⧸ Y) ∧ p.1 * p.2 = p.2 * p.1 } ≃
      Σ y : Y, { z : Y // cf_conjAutNormal Y x₀ y = z⁻¹ * y * z } :=
    { toFun := fun ⟨⟨a, b⟩, ha, hb, hcomm⟩ =>
        let hy : b ∈ Y := (QuotientGroup.eq_one_iff b).mp hb
        let hz : a * x₀⁻¹ ∈ Y := by
          have h1 : x₀⁻¹ * a ∈ Y := QuotientGroup.eq.mp ha.symm
          have h2 : x₀ * (x₀⁻¹ * a) * x₀⁻¹ ∈ Y := hY.conj_mem _ h1 x₀
          simpa [mul_assoc] using h2
        ⟨⟨b, hy⟩, ⟨⟨a * x₀⁻¹, hz⟩, by
          ext
          change x₀ * b * x₀⁻¹ = (a * x₀⁻¹)⁻¹ * b * (a * x₀⁻¹)
          calc x₀ * b * x₀⁻¹ = x₀ * (a⁻¹ * a * b) * x₀⁻¹ := by group
            _ = x₀ * a⁻¹ * (a * b) * x₀⁻¹ := by group
            _ = x₀ * a⁻¹ * (b * a) * x₀⁻¹ := by rw [hcomm]
            _ = (a * x₀⁻¹)⁻¹ * b * (a * x₀⁻¹) := by group⟩⟩
      invFun := fun ⟨y, ⟨z, hconj⟩⟩ =>
        ⟨(z.1 * x₀, y.1), by
          rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff z.1).mpr z.2, one_mul],
          (QuotientGroup.eq_one_iff y.1).mpr y.2, by
          have hval : x₀ * y.1 * x₀⁻¹ = z.1⁻¹ * y.1 * z.1 := congrArg Subtype.val hconj
          calc z.1 * x₀ * y.1 = z.1 * (x₀ * y.1 * x₀⁻¹) * x₀ := by group
            _ = z.1 * (z.1⁻¹ * y.1 * z.1) * x₀ := by rw [hval]
            _ = y.1 * (z.1 * x₀) := by group⟩
      left_inv := fun ⟨⟨a, b⟩, _⟩ => by ext <;> simp
      right_inv := fun ⟨y, ⟨z, _⟩⟩ => by ext <;> simp }
  unfold fiberCommCount
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_sigma]
  
  have hgroup : ∑ y : Y, Fintype.card { z : Y // cf_conjAutNormal Y x₀ y = z⁻¹ * y * z } =
      ∑ c : ConjClasses Y, ∑ y ∈ Finset.univ.filter (fun y : Y => ConjClasses.mk y = c),
        Fintype.card { z : Y // cf_conjAutNormal Y x₀ y = z⁻¹ * y * z } := by
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
  rw [hgroup]
  have hclass_sum : ∀ c : ConjClasses Y,
      ∑ y ∈ Finset.univ.filter (fun y : Y => ConjClasses.mk y = c),
        Fintype.card { z : Y // cf_conjAutNormal Y x₀ y = z⁻¹ * y * z } =
      if conjClassAct Y (QuotientGroup.mk x₀) c = c then Nat.card Y else 0 := by
    intro c
    split_ifs with hfix
    · have hterm : ∀ y ∈ Finset.univ.filter (fun y : Y => ConjClasses.mk y = c),
          Fintype.card { z : Y // cf_conjAutNormal Y x₀ y = z⁻¹ * y * z } =
          Fintype.card { z : Y // z * y = y * z } := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        have hconj_y : IsConj y (cf_conjAutNormal Y x₀ y) := by
          have h1 : ConjClasses.mk (cf_conjAutNormal Y x₀ y) = ConjClasses.mk y := by
            rw [← conjClassAct_mk, hy, hfix]
          exact (ConjClasses.mk_eq_mk_iff_isConj.mp h1).symm
        obtain ⟨z₀, hz₀⟩ := isConj_iff.mp hconj_y
        apply Fintype.card_congr
        exact
          { toFun := fun ⟨z, hz⟩ => ⟨z * z₀, by
              have h1 : z⁻¹ * y * z = z₀ * y * z₀⁻¹ := hz.symm.trans hz₀.symm
              calc z * z₀ * y = z * (z₀ * y * z₀⁻¹) * z₀ := by group
                _ = z * (z⁻¹ * y * z) * z₀ := by rw [← h1]
                _ = y * (z * z₀) := by group⟩
            invFun := fun ⟨w, hw⟩ => ⟨w * z₀⁻¹, by
              rw [← hz₀]
              calc z₀ * y * z₀⁻¹ = z₀ * (w⁻¹ * (w * y)) * z₀⁻¹ := by group
                _ = z₀ * (w⁻¹ * (y * w)) * z₀⁻¹ := by rw [hw]
                _ = (w * z₀⁻¹)⁻¹ * y * (w * z₀⁻¹) := by group⟩
            left_inv := fun ⟨z, _⟩ => by ext; dsimp only; group
            right_inv := fun ⟨w, _⟩ => by ext; dsimp only; group }
      rw [Finset.sum_congr rfl hterm]
      obtain ⟨y₀, rfl⟩ := conjClasses_surj c
      have horb : ∀ y ∈ Finset.univ.filter (fun y : Y => ConjClasses.mk y = ConjClasses.mk y₀),
          Fintype.card { z : Y // z * y = y * z } *
            (Finset.univ.filter (fun y : Y => ConjClasses.mk y = ConjClasses.mk y₀)).card =
          Fintype.card Y := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        let conjAct : MulAction Y Y :=
          { smul := fun g a => g * a * g⁻¹
            one_smul := fun a => by change 1 * a * 1⁻¹ = a; group
            mul_smul := fun g h a => by change (g * h) * a * (g * h)⁻¹ = g * (h * a * h⁻¹) * g⁻¹; group }
        have hst := @MulAction.card_orbit_mul_card_stabilizer_eq_card_group Y Y _ conjAct y _ _ _
        have hcard_orb : Fintype.card (@MulAction.orbit Y Y conjAct.toSMul y) =
            (Finset.univ.filter (fun a : Y => ConjClasses.mk a = ConjClasses.mk y₀)).card := by
          rw [← Fintype.card_coe]
          apply Fintype.card_congr
          exact
            { toFun := fun ⟨a, ha⟩ => ⟨a, by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                obtain ⟨g, rfl⟩ := ha
                have hconj : IsConj y (g * y * g⁻¹) := isConj_iff.mpr ⟨g, rfl⟩
                exact (ConjClasses.mk_eq_mk_iff_isConj.mpr hconj).symm.trans hy⟩
              invFun := fun ⟨a, ha⟩ => ⟨a, by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
                have hconj : IsConj y a := ConjClasses.mk_eq_mk_iff_isConj.mp (hy.trans ha.symm)
                obtain ⟨g, rfl⟩ := isConj_iff.mp hconj
                exact ⟨g, rfl⟩⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        have hcard_stab : Fintype.card (@MulAction.stabilizer Y Y _ conjAct y) =
            Fintype.card { z : Y // z * y = y * z } := by
          apply Fintype.card_congr
          exact
            { toFun := fun ⟨z, hz⟩ => ⟨z, by
                have h1 : z * y * z⁻¹ = y := hz
                calc z * y = z * y * z⁻¹ * z := by group
                  _ = y * z := by rw [h1]⟩
              invFun := fun ⟨z, hz⟩ => ⟨z, by
                change z * y * z⁻¹ = y
                rw [hz]; group⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [hcard_orb, hcard_stab, mul_comm] at hst
        exact hst
      have hconst : ∀ y ∈ Finset.univ.filter (fun y : Y => ConjClasses.mk y = ConjClasses.mk y₀),
          Fintype.card { z : Y // z * y = y * z } =
            Fintype.card { z : Y // z * y₀ = y₀ * z } := by
        intro y hy
        have h1 := horb y hy
        have h2 := horb y₀ (by simp)
        have hpos : 0 < (Finset.univ.filter (fun a : Y => ConjClasses.mk a = ConjClasses.mk y₀)).card :=
          Finset.card_pos.mpr ⟨y₀, by simp⟩
        exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm,
        horb y₀ (by simp), Nat.card_eq_fintype_card]
    · apply Finset.sum_eq_zero
      intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      rw [Fintype.card_eq_zero_iff]
      refine ⟨fun ⟨z, hz⟩ => hfix ?_⟩
      rw [← hy, conjClassAct_mk, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
      exact ⟨z, by rw [hz]; group⟩
  simp_rw [hclass_sum]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
  apply Fintype.card_congr
  exact
    { toFun := fun ⟨c, hc⟩ => ⟨c, (Finset.mem_filter.mp hc).2⟩
      invFun := fun ⟨c, hc⟩ => ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem cyclic_quotient_classNum {X : Type*} [Group X] [Finite X]
    (Y : Subgroup X) [Y.Normal] [hcyc : IsCyclic (X ⧸ Y)] :
    Nat.card (X ⧸ Y) * classNum X =
      ∑ e ∈ (Nat.card (X ⧸ Y)).divisors, jordanTotient2 e * fixedClassCount Y e := by
  classical
  have : Fintype X := Fintype.ofFinite X
  have : Fintype (X ⧸ Y) := Fintype.ofFinite (X ⧸ Y)
  have : Fintype Y := Fintype.ofFinite Y
  set d := Nat.card (X ⧸ Y) with hd_def
  have hd_pos : 0 < d := Nat.card_pos
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
  have hord_g : orderOf g = d := by
    rw [← Nat.card_zpowers, hg, Subgroup.card_top]
  
  have hpow_bij : Function.Bijective (fun a : Fin d => g ^ (a : ℕ)) := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b hab => ?_, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]⟩
    have hmod := pow_inj_mod (x := g) (n := a.1) (m := b.1)
    rw [hord_g, Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2] at hmod
    exact Fin.ext (hmod.mp hab)
  
  have hfib_eq : ∀ a b : ℕ,
      fiberCommCount Y (g ^ a) (g ^ b) =
        Nat.card Y * fixedClassCount Y (d / Nat.gcd (Nat.gcd a b) d) := by
    intro a b
    rw [fiberCommCount_pow_eq_gcd, fiberCommCount_one_right]
    congr 1
    set m := Nat.gcd a b
    set k := Nat.gcd m d
    set e := d / k
    have hk_dvd_d : k ∣ d := Nat.gcd_dvd_right m d
    have hke : k * e = d := Nat.mul_div_cancel' hk_dvd_d
    have hk_pos : 0 < k := Nat.gcd_pos_of_pos_right m hd_pos
    unfold fixedClassCount
    apply Nat.card_congr
    refine
      { toFun := fun ⟨c, hc⟩ => ⟨c, fun q hqe => ?_⟩
        invFun := fun ⟨c, hc⟩ => ⟨c, hc (g ^ m) ?_⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    · obtain ⟨r, rfl⟩ := hpow_bij.2 q
      dsimp only at hqe ⊢
      have hord_dvd : orderOf g ∣ (r : ℕ) * e := by
        rw [← pow_mul] at hqe
        exact orderOf_dvd_of_pow_eq_one hqe
      rw [hord_g] at hord_dvd
      have hk_dvd_r : k ∣ (r : ℕ) := by
        have hke_dvd : k * e ∣ (r : ℕ) * e := hke.symm ▸ hord_dvd
        have he_pos : 0 < e := Nat.div_pos (Nat.le_of_dvd hd_pos hk_dvd_d) hk_pos
        exact (Nat.mul_dvd_mul_iff_right he_pos).mp hke_dvd
      have hbez : (k : ℤ) = (m : ℤ) * Nat.gcdA m d + (d : ℤ) * Nat.gcdB m d :=
        Nat.gcd_eq_gcd_ab m d
      have hgk : g ^ k = (g ^ m) ^ (Nat.gcdA m d) := by
        rw [← zpow_natCast g k, hbez, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast,
          ← hord_g, pow_orderOf_eq_one, one_zpow, mul_one]
      obtain ⟨t, ht⟩ := hk_dvd_r
      have hq_eq : g ^ (r : ℕ) = (g ^ m) ^ (Nat.gcdA m d * (t : ℤ)) := by
        rw [ht, pow_mul, hgk, ← zpow_natCast ((g ^ m) ^ Nat.gcdA m d) t, ← zpow_mul]
      rw [hq_eq]
      
      have hfix_zpow : ∀ s : ℤ, conjClassAct Y ((g ^ m) ^ s) c = c := by
        intro s
        have hinv : conjClassAct Y (g ^ m)⁻¹ c = c := by
          have := congrArg (conjClassAct Y (g ^ m)⁻¹) hc
          rw [← conjClassAct_mul, inv_mul_cancel, conjClassAct_one] at this
          exact this.symm
        induction s with
        | zero => rw [zpow_zero, conjClassAct_one]
        | succ n ih => rw [zpow_add_one, conjClassAct_mul, hc, ih]
        | pred n ih => rw [zpow_sub_one, conjClassAct_mul, hinv, ih]
      exact hfix_zpow _
    · 
      rw [← pow_mul]
      apply orderOf_dvd_iff_pow_eq_one.mp
      rw [hord_g, ← hke]
      exact Nat.mul_dvd_mul_right (Nat.gcd_dvd_left m d) e
  
  have htotal : commPairs X = ∑ p : Fin d × Fin d, fiberCommCount Y (g ^ (p.1 : ℕ)) (g ^ (p.2 : ℕ)) := by
    let φ : { p : X × X // p.1 * p.2 = p.2 * p.1 } → (X ⧸ Y) × (X ⧸ Y) :=
      fun p => (QuotientGroup.mk p.1.1, QuotientGroup.mk p.1.2)
    have h1 : commPairs X = ∑ q : (X ⧸ Y) × (X ⧸ Y), fiberCommCount Y q.1 q.2 := by
      unfold commPairs fiberCommCount
      rw [Nat.card_eq_fintype_card]
      calc Fintype.card { p : X × X // p.1 * p.2 = p.2 * p.1 }
          = ∑ q : (X ⧸ Y) × (X ⧸ Y), Fintype.card { p // φ p = q } := by
            rw [← Fintype.card_sigma]
            exact Fintype.card_congr (Equiv.sigmaFiberEquiv φ).symm
        _ = ∑ q : (X ⧸ Y) × (X ⧸ Y), Nat.card { p : X × X // QuotientGroup.mk p.1 = q.1 ∧
            QuotientGroup.mk p.2 = q.2 ∧ p.1 * p.2 = p.2 * p.1 } := by
            refine Finset.sum_congr rfl (fun q _ => ?_)
            rw [Nat.card_eq_fintype_card]
            apply Fintype.card_congr
            exact
              { toFun := fun ⟨⟨p, hp⟩, hφ⟩ =>
                  ⟨p, congrArg Prod.fst hφ, congrArg Prod.snd hφ, hp⟩
                invFun := fun ⟨p, h1, h2, hp⟩ => ⟨⟨p, hp⟩, Prod.ext h1 h2⟩
                left_inv := fun _ => rfl
                right_inv := fun _ => rfl }
    rw [h1]
    let eFin : Fin d ≃ (X ⧸ Y) := Equiv.ofBijective _ hpow_bij
    exact (Fintype.sum_equiv (Equiv.prodCongr eFin eFin) _ _ (fun _ => rfl)).symm
  simp_rw [hfib_eq] at htotal
  rw [← Finset.mul_sum] at htotal
  
  have hgroup_sum : ∑ p : Fin d × Fin d, fixedClassCount Y (d / Nat.gcd (Nat.gcd p.1.1 p.2.1) d) =
      ∑ e ∈ d.divisors, jordanTotient2 e * fixedClassCount Y e := by
    have hmap : ∀ p ∈ (Finset.univ : Finset (Fin d × Fin d)),
        d / Nat.gcd (Nat.gcd p.1.1 p.2.1) d ∈ d.divisors := by
      intro p _
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _), hd_pos.ne'⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl (fun e he => ?_)
    have he_dvd : e ∣ d := (Nat.mem_divisors.mp he).1
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd hd_pos
    have hconst : ∀ p ∈ Finset.univ.filter (fun p : Fin d × Fin d =>
        d / Nat.gcd (Nat.gcd p.1.1 p.2.1) d = e),
        fixedClassCount Y (d / Nat.gcd (Nat.gcd p.1.1 p.2.1) d) = fixedClassCount Y e := by
      intro p hp
      rw [(Finset.mem_filter.mp hp).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    congr 1
    
    set k := d / e
    have hke : k * e = d := Nat.div_mul_cancel he_dvd
    have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hd_pos he_dvd) he_pos
    unfold jordanTotient2
    refine Finset.card_bij (fun p _ => (p.1.1 / k, p.2.1 / k)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hgcd_eq : Nat.gcd (Nat.gcd p.1.1 p.2.1) d = k := by
        have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_right (Nat.gcd p.1.1 p.2.1) d)
        rw [hp] at h1
        have h2 : e * Nat.gcd (Nat.gcd p.1.1 p.2.1) d = e * k := by rw [h1, mul_comm, hke]
        exact Nat.eq_of_mul_eq_mul_left he_pos h2
      have hk1 : k ∣ p.1.1 := dvd_trans (hgcd_eq ▸ Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hk2 : k ∣ p.2.1 := dvd_trans (hgcd_eq ▸ Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact Nat.div_lt_of_lt_mul (by rw [hke]; exact p.1.2)
      · exact Nat.div_lt_of_lt_mul (by rw [hke]; exact p.2.2)
      · have hmul : k * Nat.gcd (Nat.gcd (p.1.1 / k) (p.2.1 / k)) e = k * 1 := by
          rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_left, Nat.mul_div_cancel' hk1,
            Nat.mul_div_cancel' hk2, hke, hgcd_eq, mul_one]
        exact Nat.eq_of_mul_eq_mul_left hk_pos hmul
    · intro p₁ hp₁ p₂ hp₂ heq_div
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hgcd1 : Nat.gcd (Nat.gcd p₁.1.1 p₁.2.1) d = k := by
        have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_right (Nat.gcd p₁.1.1 p₁.2.1) d)
        rw [hp₁] at h1
        exact Nat.eq_of_mul_eq_mul_left he_pos (by rw [h1, mul_comm, hke])
      have hgcd2 : Nat.gcd (Nat.gcd p₂.1.1 p₂.2.1) d = k := by
        have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_right (Nat.gcd p₂.1.1 p₂.2.1) d)
        rw [hp₂] at h1
        exact Nat.eq_of_mul_eq_mul_left he_pos (by rw [h1, mul_comm, hke])
      have hk11 : k ∣ p₁.1.1 := dvd_trans (hgcd1 ▸ Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hk12 : k ∣ p₁.2.1 := dvd_trans (hgcd1 ▸ Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have hk21 : k ∣ p₂.1.1 := dvd_trans (hgcd2 ▸ Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      have hk22 : k ∣ p₂.2.1 := dvd_trans (hgcd2 ▸ Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have h1 : p₁.1.1 / k = p₂.1.1 / k := congrArg Prod.fst heq_div
      have h2 : p₁.2.1 / k = p₂.2.1 / k := congrArg Prod.snd heq_div
      ext
      · rw [← Nat.mul_div_cancel' hk11, ← Nat.mul_div_cancel' hk21, h1]
      · rw [← Nat.mul_div_cancel' hk12, ← Nat.mul_div_cancel' hk22, h2]
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      refine ⟨(⟨k * q.1, by rw [← hke]; exact Nat.mul_lt_mul_of_pos_left hq.1.1 hk_pos⟩,
               ⟨k * q.2, by rw [← hke]; exact Nat.mul_lt_mul_of_pos_left hq.1.2 hk_pos⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hgcd_q : Nat.gcd (Nat.gcd (k * q.1) (k * q.2)) d = k := by
          rw [← hke, Nat.gcd_mul_left, Nat.gcd_mul_left, hq.2, mul_one]
        rw [hgcd_q, ← hke, Nat.mul_div_cancel_left _ hk_pos]
      · simp [Nat.mul_div_cancel_left _ hk_pos]
  rw [hgroup_sum, commPairs_eq_card_mul_classNum] at htotal
  have hlag : Nat.card X = Nat.card Y * d := by
    rw [hd_def, ← Subgroup.index_eq_card, Subgroup.card_mul_index]
  rw [hlag, mul_assoc] at htotal
  exact Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := Y)) htotal

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
def fixedSubgroup {C Y : Type*} [Group C] [Group Y] (φ : C →* MulAut Y) : Subgroup Y where
  carrier := { y : Y | ∀ c : C, φ c y = y }
  mul_mem' := fun {a b} ha hb c => by rw [map_mul, ha c, hb c]
  one_mem' := fun c => map_one (φ c)
  inv_mem' := fun {a} ha c => by rw [map_inv, ha c]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
lemma coprime_fixed_classes_bijective_of_prime {R Y : Type*} [Group R] [Finite R]
    [Group Y] [Finite Y] {r : ℕ} (hr : r.Prime) (hRcard : Nat.card R = r)
    (hcop : Nat.Coprime (Nat.card R) (Nat.card Y)) (φ : R →* MulAut Y) :
    Function.Bijective (fun cl : ConjClasses (fixedSubgroup φ) =>
      (⟨ConjClasses.map (fixedSubgroup φ).subtype cl, fun c => by
        refine Quotient.inductionOn cl (fun y => ?_)
        change ConjClasses.map (φ c).toMonoidHom (ConjClasses.mk y.1) = ConjClasses.mk y.1
        rw [conjClasses_map_mk]
        congr 1
        exact y.2 c⟩ :
        { cl : ConjClasses Y // ∀ c : R, ConjClasses.map (φ c).toMonoidHom cl = cl })) := by
  have : Fact r.Prime := ⟨hr⟩
  have hR_pgroup : IsPGroup r R := IsPGroup.of_card (by rw [hRcard, pow_one])
  have hndvd_Y : ¬ r ∣ Nat.card Y := by
    rw [hRcard] at hcop
    exact fun hdvd => hr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl hdvd)
  constructor
  · 
    intro cl₁ cl₂ hEq
    refine Quotient.inductionOn₂ cl₁ cl₂ (fun y₁ y₂ h => ?_) hEq
    have hconj : IsConj y₁.1 y₂.1 :=
      ConjClasses.mk_eq_mk_iff_isConj.mp (congrArg Subtype.val h)
    let T := { g : Y // g * y₁.1 * g⁻¹ = y₂.1 }
    obtain ⟨g₀, hg₀⟩ := isConj_iff.mp hconj
    have hT_dvd : Nat.card T ∣ Nat.card Y := by
      let C₁ := Subgroup.centralizer ({y₁.1} : Set Y)
      have hTeq : Nat.card T = Nat.card C₁ := by
        apply Nat.card_congr
        exact
          { toFun := fun ⟨g, hg⟩ => ⟨g₀⁻¹ * g, by
              show g₀⁻¹ * g ∈ Subgroup.centralizer {y₁.1}
              rw [Subgroup.mem_centralizer_iff]
              intro m hm
              rw [Set.mem_singleton_iff.mp hm]
              calc y₁.1 * (g₀⁻¹ * g) = g₀⁻¹ * (g₀ * y₁.1 * g₀⁻¹) * g := by group
                _ = g₀⁻¹ * y₂.1 * g := by rw [hg₀]
                _ = g₀⁻¹ * (g * y₁.1 * g⁻¹) * g := by rw [← hg]
                _ = g₀⁻¹ * g * y₁.1 := by group⟩
            invFun := fun ⟨z, hz⟩ => ⟨g₀ * z, by
              have hcomm : y₁.1 * z = z * y₁.1 :=
                Subgroup.mem_centralizer_iff.mp hz y₁.1 (Set.mem_singleton _)
              calc g₀ * z * y₁.1 * (g₀ * z)⁻¹ = g₀ * (z * y₁.1) * z⁻¹ * g₀⁻¹ := by group
                _ = g₀ * (y₁.1 * z) * z⁻¹ * g₀⁻¹ := by rw [← hcomm]
                _ = g₀ * y₁.1 * g₀⁻¹ := by group
                _ = y₂.1 := hg₀⟩
            left_inv := fun ⟨g, _⟩ => by ext; dsimp only; group
            right_inv := fun ⟨z, _⟩ => by ext; dsimp only; group }
      rw [hTeq]
      exact Subgroup.card_subgroup_dvd_card C₁
    let : MulAction R T :=
      { smul := fun c ⟨g, hg⟩ => ⟨φ c g, by
          calc φ c g * y₁.1 * (φ c g)⁻¹ = φ c g * φ c y₁.1 * (φ c g)⁻¹ := by rw [y₁.2 c]
            _ = φ c (g * y₁.1 * g⁻¹) := by simp [map_mul, map_inv]
            _ = φ c y₂.1 := by rw [hg]
            _ = y₂.1 := y₂.2 c⟩
        one_smul := fun ⟨g, _⟩ => Subtype.ext (by change φ 1 g = g; rw [map_one]; rfl)
        mul_smul := fun a b ⟨g, _⟩ => Subtype.ext (by change φ (a * b) g = φ a (φ b g); rw [map_mul]; rfl) }
    have hmod := hR_pgroup.card_modEq_card_fixedPoints T
    have hT_ndvd : ¬ r ∣ Nat.card T := fun h => hndvd_Y (dvd_trans h hT_dvd)
    have hfix_ne : Nat.card (MulAction.fixedPoints R T) ≠ 0 := by
      intro h0
      rw [h0] at hmod
      exact hT_ndvd (Nat.dvd_of_mod_eq_zero hmod)
    have hfix_pos : 0 < Nat.card (MulAction.fixedPoints R T) := Nat.pos_of_ne_zero hfix_ne
    obtain ⟨⟨⟨g, hg⟩, hfix⟩⟩ := Nat.card_pos_iff.mp hfix_pos
    change ConjClasses.mk y₁ = ConjClasses.mk y₂
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
    refine ⟨⟨g, fun c => congrArg Subtype.val (hfix c)⟩, ?_⟩
    ext
    exact hg
  · 
    rintro ⟨cl, hcl⟩
    obtain ⟨y, rfl⟩ := conjClasses_surj cl
    let Orb := { y' : Y // ConjClasses.mk y' = ConjClasses.mk y }
    have hOrb_dvd : Nat.card Orb ∣ Nat.card Y := by
      classical
      let conjAct : MulAction Y Y :=
        { smul := fun g a => g * a * g⁻¹
          one_smul := fun a => by change 1 * a * 1⁻¹ = a; group
          mul_smul := fun g h a => by change (g * h) * a * (g * h)⁻¹ = g * (h * a * h⁻¹) * g⁻¹; group }
      have : Fintype Y := Fintype.ofFinite Y
      have : Fintype Orb := Fintype.ofFinite Orb
      have : Fintype (@MulAction.orbit Y Y conjAct.toSMul y) := Fintype.ofFinite _
      have : Fintype (@MulAction.stabilizer Y Y _ conjAct y) := Fintype.ofFinite _
      have hst := @MulAction.card_orbit_mul_card_stabilizer_eq_card_group Y Y _ conjAct y _ _ _
      have hcard_eq : Nat.card Orb = Fintype.card (@MulAction.orbit Y Y conjAct.toSMul y) := by
        rw [Nat.card_eq_fintype_card]
        apply Fintype.card_congr
        exact
          { toFun := fun ⟨y', hy'⟩ => ⟨y', by
              obtain ⟨g, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hy').symm
              exact ⟨g, rfl⟩⟩
            invFun := fun ⟨y', hy'⟩ => ⟨y', by
              obtain ⟨g, rfl⟩ := hy'
              exact (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨g, rfl⟩)).symm⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [hcard_eq, Nat.card_eq_fintype_card]
      exact ⟨Fintype.card (@MulAction.stabilizer Y Y _ conjAct y), hst.symm⟩
    let : MulAction R Orb :=
      { smul := fun c ⟨y', hy'⟩ => ⟨φ c y', by
          have h1 : ConjClasses.map (φ c).toMonoidHom (ConjClasses.mk y') = ConjClasses.mk y := by
            rw [hy', hcl c]
          exact h1⟩
        one_smul := fun ⟨y', _⟩ => Subtype.ext (by change φ 1 y' = y'; rw [map_one]; rfl)
        mul_smul := fun a b ⟨y', _⟩ => Subtype.ext (by change φ (a * b) y' = φ a (φ b y'); rw [map_mul]; rfl) }
    have hmod := hR_pgroup.card_modEq_card_fixedPoints Orb
    have hOrb_ndvd : ¬ r ∣ Nat.card Orb := fun h => hndvd_Y (dvd_trans h hOrb_dvd)
    have hfix_ne : Nat.card (MulAction.fixedPoints R Orb) ≠ 0 := by
      intro h0
      rw [h0] at hmod
      exact hOrb_ndvd (Nat.dvd_of_mod_eq_zero hmod)
    obtain ⟨⟨⟨y', hy'⟩, hfix⟩⟩ := Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hfix_ne)
    refine ⟨ConjClasses.mk ⟨y', fun c => congrArg Subtype.val (hfix c)⟩, ?_⟩
    ext
    exact hy'

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem coprime_fixed_classes_eq_classNum_fixedSubgroup
    {C Y : Type*} [Group C] [Finite C] [IsCyclic C] [Group Y] [Finite Y]
    (hcop : Nat.Coprime (Nat.card C) (Nat.card Y)) (φ : C →* MulAut Y) :
    Nat.card { cl : ConjClasses Y // ∀ c : C, ConjClasses.map (φ c).toMonoidHom cl = cl } =
      classNum (fixedSubgroup φ) := by
  induction hn : Nat.card C using Nat.strong_induction_on generalizing C Y with
  | ind n ih =>
    by_cases hn1 : n ≤ 1
    · have h1 : Nat.card C = 1 := by
        have hpos : 0 < Nat.card C := Nat.card_pos
        omega
      have : Subsingleton C := (Nat.card_eq_one_iff_unique.mp h1).1
      have htop : fixedSubgroup φ = ⊤ := by
        rw [eq_top_iff]
        intro y _ c
        rw [Subsingleton.elim c 1, map_one]; rfl
      rw [htop, classNum_congr Subgroup.topEquiv]
      unfold classNum
      apply Nat.card_congr
      exact
        { toFun := Subtype.val
          invFun := fun cl => ⟨cl, fun c => by
            rw [Subsingleton.elim c 1, map_one]
            refine Quotient.inductionOn cl (fun y => rfl)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    · 
      have hlt1 : 1 < n := by omega
      obtain ⟨r, hr, hr_dvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      have : Fact r.Prime := ⟨hr⟩
      have : Fintype C := Fintype.ofFinite C
      have hR_exists : ∃ g : C, orderOf g = r :=
        exists_prime_orderOf_dvd_card r (by rw [← Nat.card_eq_fintype_card, hn]; exact hr_dvd)
      obtain ⟨g, hg⟩ := hR_exists
      let R : Subgroup C := Subgroup.zpowers g
      have hRcard : Nat.card R = r := by rw [Nat.card_zpowers, hg]
      have hC_comm : ∀ a b : C, a * b = b * a := fun a b => mul_comm' a b
      have hRnorm : R.Normal := ⟨fun a ha b => by rw [hC_comm b a, mul_inv_cancel_right]; exact ha⟩
      let φR : R →* MulAut Y := φ.comp R.subtype
      let U : Subgroup Y := fixedSubgroup φR
      have hcopR : Nat.Coprime (Nat.card R) (Nat.card Y) :=
        hcop.coprime_dvd_left (Subgroup.card_subgroup_dvd_card R)
      
      have hpresU : ∀ (c : C) (u : U), φ c u.1 ∈ U := by
        intro c u x
        change φ x.1 (φ c u.1) = φ c u.1
        have hxu : φ x.1 u.1 = u.1 := u.2 x
        calc φ x.1 (φ c u.1) = (φ (x.1 * c)) u.1 := by rw [map_mul]; rfl
          _ = (φ (c * x.1)) u.1 := by rw [hC_comm x.1 c]
          _ = φ c (φ x.1 u.1) := by rw [map_mul]; rfl
          _ = φ c u.1 := by rw [hxu]
      let actC : C →* MulAut U :=
        { toFun := fun c =>
            { toFun := fun u => ⟨φ c u.1, hpresU c u⟩
              invFun := fun u => ⟨φ c⁻¹ u.1, hpresU c⁻¹ u⟩
              left_inv := fun u => Subtype.ext (by
                change φ c⁻¹ (φ c u.1) = u.1
                calc φ c⁻¹ (φ c u.1) = (φ (c⁻¹ * c)) u.1 := by rw [map_mul]; rfl
                  _ = u.1 := by rw [inv_mul_cancel, map_one]; rfl)
              right_inv := fun u => Subtype.ext (by
                change φ c (φ c⁻¹ u.1) = u.1
                calc φ c (φ c⁻¹ u.1) = (φ (c * c⁻¹)) u.1 := by rw [map_mul]; rfl
                  _ = u.1 := by rw [mul_inv_cancel, map_one]; rfl)
              map_mul' := fun a b => Subtype.ext (map_mul (φ c) a.1 b.1) }
          map_one' := by ext u; change φ 1 u.1 = u.1; rw [map_one]; rfl
          map_mul' := fun a b => by ext u; change φ (a * b) u.1 = φ a (φ b u.1); rw [map_mul]; rfl }
      let ψ : (C ⧸ R) →* MulAut U :=
        QuotientGroup.lift R actC (fun c hc => by
          ext u
          exact u.2 ⟨c, hc⟩)
      
      have hbijR := coprime_fixed_classes_bijective_of_prime hr hRcard hcopR φR
      let eR := Equiv.ofBijective _ hbijR
      have hstep : Nat.card { cl : ConjClasses Y // ∀ c : C, ConjClasses.map (φ c).toMonoidHom cl = cl } =
          Nat.card { cl : ConjClasses U // ∀ q : C ⧸ R, ConjClasses.map (ψ q).toMonoidHom cl = cl } := by
        apply Nat.card_congr
        refine
          { toFun := fun ⟨cl, hcl⟩ =>
              ⟨eR.symm ⟨cl, fun x => hcl x.1⟩, fun q => by
                obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
                apply eR.injective
                ext
                have hspec : (eR (eR.symm ⟨cl, fun x => hcl x.1⟩)).1 = cl :=
                  congrArg Subtype.val (eR.apply_symm_apply _)
                set clU := eR.symm ⟨cl, fun x => hcl x.1⟩
                have heqU : ConjClasses.map U.subtype clU = cl := hspec
                have hcomm_map : ConjClasses.map U.subtype
                    (ConjClasses.map (ψ (QuotientGroup.mk c)).toMonoidHom clU) =
                    ConjClasses.map (φ c).toMonoidHom (ConjClasses.map U.subtype clU) := by
                  obtain ⟨u, hu⟩ := conjClasses_surj clU
                  rw [← hu]
                  rfl
                change ConjClasses.map U.subtype
                  (ConjClasses.map (ψ (QuotientGroup.mk c)).toMonoidHom clU) =
                  ConjClasses.map U.subtype clU
                rw [hcomm_map, heqU, hcl c]⟩
            invFun := fun ⟨clU, hclU⟩ =>
              ⟨ConjClasses.map U.subtype clU, fun c => by
                have hcomm_map : ConjClasses.map (φ c).toMonoidHom (ConjClasses.map U.subtype clU) =
                    ConjClasses.map U.subtype
                      (ConjClasses.map (ψ (QuotientGroup.mk c)).toMonoidHom clU) := by
                  obtain ⟨u, rfl⟩ := conjClasses_surj clU
                  rfl
                rw [hcomm_map, hclU (QuotientGroup.mk c)]⟩
            left_inv := fun ⟨cl, hcl⟩ => by
              apply Subtype.ext
              dsimp only
              exact congrArg Subtype.val (eR.apply_symm_apply ⟨cl, fun x => hcl x.1⟩)
            right_inv := fun ⟨clU, hclU⟩ => by
              apply Subtype.ext
              exact eR.symm_apply_apply clU }
      rw [hstep]
      have hquot_lt : Nat.card (C ⧸ R) < n := by
        rw [← hn, ← Subgroup.index_eq_card]
        have hlag := Subgroup.card_mul_index R
        have hipos : 0 < R.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        rw [hRcard] at hlag
        have hr1 : 1 < r := hr.one_lt
        nlinarith
      have hcopQ : Nat.Coprime (Nat.card (C ⧸ R)) (Nat.card U) :=
        (hcop.coprime_dvd_left (Subgroup.card_quotient_dvd_card R)).coprime_dvd_right
          (Subgroup.card_subgroup_dvd_card U)
      have : IsCyclic (C ⧸ R) := isCyclic_of_surjective _ (QuotientGroup.mk'_surjective R)
      rw [ih (Nat.card (C ⧸ R)) hquot_lt hcopQ ψ rfl]
      
      apply classNum_congr
      exact
        { toFun := fun ⟨⟨y, hyR⟩, hyQ⟩ => ⟨y, fun c => congrArg Subtype.val (hyQ (QuotientGroup.mk c))⟩
          invFun := fun ⟨y, hyC⟩ => ⟨⟨y, fun x => hyC x.1⟩, fun q => by
            obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
            exact Subtype.ext (hyC c)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem prime_index_classNum {X : Type*} [Group X] [Finite X]
    (Y : Subgroup X) [Y.Normal] {r : ℕ} (hr : r.Prime) (hidx : Nat.card (X ⧸ Y) = r) :
    ∃ f : ℕ,
      f = fixedClassCount Y r ∧
      r * classNum X = classNum Y + (r ^ 2 - 1) * f ∧
      1 ≤ f ∧ f ≤ classNum Y ∧
      f ≡ classNum Y [MOD r] ∧
      (Odd (Nat.card X) → Odd f) ∧
      (¬ r ∣ Nat.card Y →
        ∃ U : Subgroup Y, f = classNum U ∧ Nat.card U ≡ Nat.card Y [MOD r] ∧
          Nat.card U ∣ Nat.card Y) := by
  have : Fact r.Prime := ⟨hr⟩
  have : IsCyclic (X ⧸ Y) := isCyclic_of_prime_card hidx
  refine ⟨fixedClassCount Y r, rfl, ?_, fixedClassCount_pos Y r,
    fixedClassCount_le_classNum Y r, ?_, fun hodd => odd_fixedClassCount_of_odd Y hodd r, ?_⟩
  · 
    have h3 := cyclic_quotient_classNum Y
    rw [hidx, hr.divisors, Finset.sum_pair hr.ne_one.symm, jordanTotient2_one, one_mul,
      fixedClassCount_one, jordanTotient2_prime hr] at h3
    exact h3
  · 
    have hQ_pgroup : IsPGroup r (X ⧸ Y) := IsPGroup.of_card (by rw [hidx, pow_one])
    let : MulAction (X ⧸ Y) (ConjClasses Y) :=
      { smul := conjClassAct Y
        one_smul := conjClassAct_one Y
        mul_smul := conjClassAct_mul Y }
    have hmod := hQ_pgroup.card_modEq_card_fixedPoints (ConjClasses Y)
    have hfix_eq : Nat.card (MulAction.fixedPoints (X ⧸ Y) (ConjClasses Y)) =
        fixedClassCount Y r := by
      unfold fixedClassCount
      apply Nat.card_congr
      exact
        { toFun := fun ⟨c, hc⟩ => ⟨c, fun q _ => hc q⟩
          invFun := fun ⟨c, hc⟩ => ⟨c, fun q => hc q (by
            have : Fintype (X ⧸ Y) := Fintype.ofFinite _
            rw [← hidx, Nat.card_eq_fintype_card]; exact pow_card_eq_one)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hfix_eq] at hmod
    exact hmod.symm
  · 
    intro hndvd
    have hcopY : Nat.Coprime (Nat.card Y) Y.index := by
      rw [Subgroup.index_eq_card, hidx]
      exact (hr.coprime_iff_not_dvd.mpr hndvd).symm
    obtain ⟨C, hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hcopY
    have hCcard : Nat.card C = r := by
      rw [← hcomp.symm.index_eq_card, Subgroup.index_eq_card, hidx]
    have : IsCyclic C := isCyclic_of_prime_card hCcard
    let φ : C →* MulAut Y :=
      { toFun := fun c => cf_conjAutNormal Y c.1
        map_one' := conjAutNormal_one Y
        map_mul' := fun a b => conjAutNormal_mul Y a.1 b.1 }
    have hcopC : Nat.Coprime (Nat.card C) (Nat.card Y) := by
      rw [hCcard]; exact hr.coprime_iff_not_dvd.mpr hndvd
    have hbij_q : Function.Surjective (fun c : C => (QuotientGroup.mk c.1 : X ⧸ Y)) := by
      intro q
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨⟨y, c⟩, hxy⟩ := (Subgroup.isComplement'_def.mp hcomp).2 x
      refine ⟨c, ?_⟩
      change (QuotientGroup.mk c.1 : X ⧸ Y) = QuotientGroup.mk x
      have hxy' : y.1 * c.1 = x := hxy
      rw [← hxy', QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff y.1).mpr y.2, one_mul]
    have hf_eq : fixedClassCount Y r =
        Nat.card { cl : ConjClasses Y // ∀ c : C, ConjClasses.map (φ c).toMonoidHom cl = cl } := by
      unfold fixedClassCount
      apply Nat.card_congr
      exact
        { toFun := fun ⟨cl, hcl⟩ => ⟨cl, fun c => by
            have hq := hcl (QuotientGroup.mk c.1) (by
              have : Fintype (X ⧸ Y) := Fintype.ofFinite _
              rw [← hidx, Nat.card_eq_fintype_card]; exact pow_card_eq_one)
            exact hq⟩
          invFun := fun ⟨cl, hcl⟩ => ⟨cl, fun q _ => by
            obtain ⟨c, rfl⟩ := hbij_q q
            exact hcl c⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    refine ⟨fixedSubgroup φ, ?_, ?_, Subgroup.card_subgroup_dvd_card _⟩
    · rw [hf_eq]
      exact coprime_fixed_classes_eq_classNum_fixedSubgroup hcopC φ
    · have hC_pgroup : IsPGroup r C := IsPGroup.of_card (by rw [hCcard, pow_one])
      let : MulAction C Y :=
        { smul := fun c y => φ c y
          one_smul := fun y => by change φ 1 y = y; rw [map_one]; rfl
          mul_smul := fun a b y => by change φ (a * b) y = φ a (φ b y); rw [map_mul]; rfl }
      have hmod := hC_pgroup.card_modEq_card_fixedPoints Y
      have hfix : Nat.card (MulAction.fixedPoints C Y) = Nat.card (fixedSubgroup φ) := by
        apply Nat.card_congr
        exact
          { toFun := fun ⟨y, hy⟩ => ⟨y, hy⟩
            invFun := fun ⟨y, hy⟩ => ⟨y, hy⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [hfix] at hmod
      exact hmod.symm

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem cyclic_order9_classNum {X : Type*} [Group X] [Finite X]
    (Y : Subgroup X) [Y.Normal] [hcyc : IsCyclic (X ⧸ Y)] (hidx : Nat.card (X ⧸ Y) = 9) :
    ∃ f g : ℕ,
      f = fixedClassCount Y 3 ∧ g = fixedClassCount Y 9 ∧
      9 * classNum X = classNum Y + 8 * f + 72 * g ∧
      1 ≤ g ∧ g ≤ f ∧ f ≤ classNum Y ∧
      9 ∣ classNum Y - f ∧ 3 ∣ f - g ∧
      (Odd (Nat.card X) → Odd f ∧ Odd g) := by
  have h3 := cyclic_quotient_classNum Y
  rw [hidx] at h3
  have hdiv9 : (9 : ℕ).divisors = {1, 3, 9} := by decide
  rw [hdiv9] at h3
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    or_self, not_false_eq_true, Finset.sum_singleton, Nat.reduceEqDiff] at h3
  rw [jordanTotient2_one, one_mul, fixedClassCount_one, jordanTotient2_three,
    jordanTotient2_nine] at h3
  refine ⟨fixedClassCount Y 3, fixedClassCount Y 9, rfl, rfl, by omega,
    fixedClassCount_pos Y 9, fixedClassCount_le_of_dvd Y (by norm_num),
    fixedClassCount_le_classNum Y 3, ?_, ?_, fun hodd =>
      ⟨odd_fixedClassCount_of_odd Y hodd 3, odd_fixedClassCount_of_odd Y hodd 9⟩⟩
  · 
    classical
    have : Fintype (X ⧸ Y) := Fintype.ofFinite _
    have : Fintype (ConjClasses Y) := Fintype.ofFinite _
    obtain ⟨gen, hgen⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hcyc
    have hord_gen : orderOf gen = 9 := by
      rw [← Nat.card_zpowers, hgen, Subgroup.card_top, hidx]
    let : MulAction (X ⧸ Y) (ConjClasses Y) :=
      { smul := conjClassAct Y
        one_smul := conjClassAct_one Y
        mul_smul := conjClassAct_mul Y }
    let S := { c : ConjClasses Y // ¬ (∀ q : X ⧸ Y, q ^ 3 = 1 → conjClassAct Y q c = c) }
    have hS_card : Nat.card S = classNum Y - fixedClassCount Y 3 := by
      unfold classNum fixedClassCount
      simp only [Nat.card_eq_fintype_card]
      have hadd := Fintype.card_subtype_compl (fun c : ConjClasses Y =>
        ∀ q : X ⧸ Y, q ^ 3 = 1 → conjClassAct Y q c = c)
      omega
    
    let : MulAction (X ⧸ Y) S :=
      { smul := fun q ⟨c, hc⟩ => ⟨conjClassAct Y q c, fun hfix => hc (fun r hr => by
          have hcomm : q * r = r * q := mul_comm' q r
          have h1 : conjClassAct Y q (conjClassAct Y r c) = conjClassAct Y q c := by
            rw [← conjClassAct_mul, hcomm, conjClassAct_mul, hfix r hr]
          have h2 := congrArg (conjClassAct Y q⁻¹) h1
          rw [← conjClassAct_mul, inv_mul_cancel, conjClassAct_one,
            ← conjClassAct_mul, inv_mul_cancel, conjClassAct_one] at h2
          exact h2)⟩
        one_smul := fun ⟨c, _⟩ => Subtype.ext (conjClassAct_one Y c)
        mul_smul := fun a b ⟨c, _⟩ => Subtype.ext (conjClassAct_mul Y a b c) }
    have hfree : ∀ (c : S) (q : X ⧸ Y), q • c = c → q = 1 := by
      intro c q hq
      by_contra hne
      have hord_dvd : orderOf q ∣ 9 := by
        rw [← hidx]; exact orderOf_dvd_natCard q
      have hord_ne1 : orderOf q ≠ 1 := fun h => hne (orderOf_eq_one_iff.mp h)
      have h3_dvd_ord : 3 ∣ orderOf q := by
        have hdiv : orderOf q ∈ (9 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hord_dvd, by norm_num⟩
        rw [hdiv9] at hdiv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hdiv
        rcases hdiv with h1 | h3 | h9
        · exact absurd h1 hord_ne1
        · omega
        · omega
      let r₀ := q ^ (orderOf q / 3)
      have hr₀_ord : orderOf r₀ = 3 := by
        rw [orderOf_pow]
        obtain ⟨k, hk⟩ := h3_dvd_ord
        have hpos : 0 < k := by
          have : 0 < orderOf q := orderOf_pos q
          omega
        have hdiv : orderOf q / 3 = k := by rw [hk]; omega
        rw [hdiv, hk, Nat.gcd_eq_right (dvd_mul_left k 3)]
        exact Nat.mul_div_cancel 3 hpos
      have hr₀_fix : conjClassAct Y r₀ c.1 = c.1 := by
        have hq_fix : conjClassAct Y q c.1 = c.1 := congrArg Subtype.val hq
        have hpow : ∀ n : ℕ, conjClassAct Y (q ^ n) c.1 = c.1 := by
          intro n
          induction n with
          | zero => rw [pow_zero, conjClassAct_one]
          | succ n ih => rw [pow_succ, conjClassAct_mul, hq_fix, ih]
        exact hpow _
      have hord_gen_z : (orderOf gen : ℤ) = 9 := by exact_mod_cast hord_gen
      have h3_sub : ∀ r : X ⧸ Y, r ^ 3 = 1 → r ∈ Subgroup.zpowers r₀ := by
        intro r hr3
        have hr_in : r ∈ Subgroup.zpowers gen := hgen.symm ▸ Subgroup.mem_top r
        obtain ⟨a, rfl⟩ := Subgroup.mem_zpowers_iff.mp hr_in
        have hr0_in : r₀ ∈ Subgroup.zpowers gen := hgen.symm ▸ Subgroup.mem_top r₀
        obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp hr0_in
        have ha9 : (9 : ℤ) ∣ 3 * a := by
          rw [← hord_gen_z, orderOf_dvd_iff_zpow_eq_one, mul_comm, zpow_mul]
          simpa using hr3
        have ha3 : (3 : ℤ) ∣ a := by omega
        have hb9 : (9 : ℤ) ∣ 3 * b := by
          rw [← hord_gen_z, orderOf_dvd_iff_zpow_eq_one, mul_comm, zpow_mul, hb]
          have : r₀ ^ (3 : ℕ) = 1 := by rw [← hr₀_ord]; exact pow_orderOf_eq_one r₀
          simpa using this
        have hb3 : (3 : ℤ) ∣ b := by omega
        have hnb9 : ¬ ((9 : ℤ) ∣ b) := by
          intro h9
          have h1 : r₀ = 1 := by
            rw [← hb]
            exact orderOf_dvd_iff_zpow_eq_one.mp (hord_gen_z.symm ▸ h9)
          rw [h1, orderOf_one] at hr₀_ord
          omega
        obtain ⟨a', rfl⟩ := ha3
        obtain ⟨b', rfl⟩ := hb3
        have hb'ndvd : ¬ ((3 : ℤ) ∣ b') := fun ⟨m, hm⟩ => hnb9 ⟨m, by omega⟩
        have hcong : (9 : ℤ) ∣ (3 * a' - (3 * b') * (b' * a')) := by
          have hmod3 : b' % 3 = 1 ∨ b' % 3 = 2 := by omega
          rcases hmod3 with h1 | h2
          · obtain ⟨q', hq'⟩ : ∃ q' : ℤ, b' = 3 * q' + 1 := ⟨b' / 3, by omega⟩
            refine ⟨-a' * (3 * q' * q' + 2 * q'), ?_⟩
            rw [hq']; ring
          · obtain ⟨q', hq'⟩ : ∃ q' : ℤ, b' = 3 * q' + 2 := ⟨b' / 3, by omega⟩
            refine ⟨-a' * (3 * q' * q' + 4 * q' + 1), ?_⟩
            rw [hq']; ring
        rw [Subgroup.mem_zpowers_iff]
        refine ⟨b' * a', ?_⟩
        rw [← hb, ← zpow_mul]
        have hdiff : gen ^ (3 * a' - 3 * b' * (b' * a')) = 1 :=
          orderOf_dvd_iff_zpow_eq_one.mp (hord_gen_z.symm ▸ hcong)
        rw [zpow_sub] at hdiff
        exact (mul_inv_eq_one.mp hdiff).symm
      apply c.2
      intro r hr3
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (h3_sub r hr3)
      rw [← hk]
      have hr₀_inv : conjClassAct Y r₀⁻¹ c.1 = c.1 := by
        have := congrArg (conjClassAct Y r₀⁻¹) hr₀_fix
        rw [← conjClassAct_mul, inv_mul_cancel, conjClassAct_one] at this
        exact this.symm
      clear hr3 hk
      induction k with
      | zero => rw [zpow_zero, conjClassAct_one]
      | succ n ih => rw [zpow_add_one, conjClassAct_mul, hr₀_fix, ih]
      | pred n ih => rw [zpow_sub_one, conjClassAct_mul, hr₀_inv, ih]
    
    rw [← hS_card, ← hidx, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    let qmap : S → MulAction.orbitRel.Quotient (X ⧸ Y) S := Quotient.mk''
    have hfib : ∀ ω : MulAction.orbitRel.Quotient (X ⧸ Y) S,
        Fintype.card { s : S // qmap s = ω } = Fintype.card (X ⧸ Y) := by
      intro ω
      have hst := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (X ⧸ Y) (Quotient.out ω)
      have hstab : Fintype.card (MulAction.stabilizer (X ⧸ Y) (Quotient.out ω)) = 1 := by
        rw [Fintype.card_eq_one_iff]
        exact ⟨⟨1, one_mem _⟩, fun ⟨q, hq⟩ => Subtype.ext (hfree _ q hq)⟩
      rw [hstab, mul_one] at hst
      rw [← hst]
      apply Fintype.card_congr
      exact
        { toFun := fun ⟨s, hs⟩ => ⟨s, MulAction.orbitRel_apply.mp
            (Quotient.exact' (hs.trans (Quotient.out_eq' ω).symm))⟩
          invFun := fun ⟨s, hs⟩ => ⟨s, (Quotient.sound' (MulAction.orbitRel_apply.mpr hs)).trans
            (Quotient.out_eq' ω)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    have hsum : Fintype.card S =
        ∑ ω : MulAction.orbitRel.Quotient (X ⧸ Y) S, Fintype.card { s : S // qmap s = ω } := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv qmap).symm
    rw [hsum]
    simp_rw [hfib]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact dvd_mul_left _ _
  · 
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hQ_pgroup : IsPGroup 3 (X ⧸ Y) := IsPGroup.of_card (n := 2) (by rw [hidx]; norm_num)
    let F3 := { c : ConjClasses Y // ∀ q : X ⧸ Y, q ^ 3 = 1 → conjClassAct Y q c = c }
    let : MulAction (X ⧸ Y) F3 :=
      { smul := fun q ⟨c, hc⟩ => ⟨conjClassAct Y q c, fun r hr => by
          have hcomm : q * r = r * q := mul_comm' q r
          rw [← conjClassAct_mul, ← hcomm, conjClassAct_mul, hc r hr]⟩
        one_smul := fun ⟨c, _⟩ => Subtype.ext (conjClassAct_one Y c)
        mul_smul := fun a b ⟨c, _⟩ => Subtype.ext (conjClassAct_mul Y a b c) }
    have hmod := hQ_pgroup.card_modEq_card_fixedPoints F3
    have hfix_eq : Nat.card (MulAction.fixedPoints (X ⧸ Y) F3) = fixedClassCount Y 9 := by
      unfold fixedClassCount
      apply Nat.card_congr
      exact
        { toFun := fun ⟨⟨c, _⟩, hc⟩ => ⟨c, fun q _ => congrArg Subtype.val (hc q)⟩
          invFun := fun ⟨c, hc⟩ => ⟨⟨c, fun q hq => hc q (by
            have : Fintype (X ⧸ Y) := Fintype.ofFinite _
            rw [← hidx, Nat.card_eq_fintype_card]; exact pow_card_eq_one)⟩,
            fun q => Subtype.ext (hc q (by
              have : Fintype (X ⧸ Y) := Fintype.ofFinite _
              rw [← hidx, Nat.card_eq_fintype_card]; exact pow_card_eq_one))⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hfix_eq] at hmod
    exact (Nat.modEq_iff_dvd' (fixedClassCount_le_of_dvd Y (by norm_num))).mp hmod.symm

end CyclicQuotients


end Kourovka2052
end
