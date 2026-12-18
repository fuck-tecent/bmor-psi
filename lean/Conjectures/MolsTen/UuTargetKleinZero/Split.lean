import Conjectures.MolsTen.UuTargetKleinZero.Model
import Conjectures.MolsTen.UuTargetKleinZero.Compute

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Conjectures.MolsTen.UuTargetKleinThree and UuTargetKleinFour
by makai891124-prog in goldbach-proofs. The first coordinate has repeated
top colours in this case. Its two remaining matchings must both be tested.
-/

namespace KZero
open KTen

open Classical in
noncomputable def fakeCol (m : MMap) (a : Ax) (e : Edge) : Nat :=
  if h : ∃ hd : Mark × Fin 2, m a hd.1 hd.2 = e then
    (KTen.shade (Classical.choose h).1 (Classical.choose h).2).val
  else 0

theorem toKTenMiddle {f : FMap} {t : TMap} {c : ColMap} {m : MMap}
    (hm : Middle0 f t c m) : KTen.Middle f t (fakeCol m) m := by
  classical
  refine ⟨?_, hm.left, hm.right, hm.leftNe, hm.rightNe, hm.apart, hm.inject, hm.disj⟩
  intro a h d
  have hex : ∃ hd : Mark × Fin 2, m a hd.1 hd.2 = m a h d := ⟨(h, d), rfl⟩
  unfold fakeCol
  rw [dite_eq_left hex]
  have heq : Classical.choose hex = (h, d) :=
    hm.inject a (Classical.choose_spec hex)
  rw [heq]

theorem split0_sound (f : Packed) (t : TMap) (c : ColMap) (m : MMap)
    (hf : Legal (decode f)) (hm : Middle0 (decode f) t c m) (h : Mark) :
    ∃ x y z : Nat, x < 6 ∧ y < 6 ∧ z < 6 ∧
      KTen.Front.Meet f m 0 h (6*x+y) ∧
      KTen.Front.Meet f m 1 h (6*y+z) ∧
      KTen.Front.Meet f m 2 h (6*x+z) :=
  KTen.Front.split_sound f t (fakeCol m) m hf (toKTenMiddle hm) h

namespace TopZero
open KTen.Top

theorem barred (f : Packed) {t : TMap} {c : ColMap} (ht : Paint0 (decode f) t c)
    (h : Mark) : banned f &&& mask (codes (core t h)) = 0 := by
  have hf (p : Place) : blocked f p.val &&& mask (codes (core t h)) = 0 := by
    rw [blocked_eq]
    apply mask_disjoint
    intro a hq
    have hv : c a (t a h) = 4 := (ht.missing _ _).mpr ⟨p,hq.symm⟩
    rw [ht.tint a h] at hv
    have := (cap a h).isLt
    omega
  unfold banned
  have hh : ∀ i ∈ List.range 12, i < 12 := by simp
  generalize List.range 12 = l at *
  induction l with
  | nil => simp
  | cons i is ih =>
    rw [List.foldr_cons,Nat.lor_eq,Nat.and_or_distrib_right]
    have hi := hf ⟨i,hh _ (by simp)⟩
    rw [hi,ih (fun a ha => hh a (List.mem_cons_of_mem _ ha)),Nat.or_zero]

theorem avoid (f : Packed) {t : TMap} {c : ColMap} (ht : Paint0 (decode f) t c)
    (i j : Mark) (hn : i ≠ j) :
    mask (codes (core t i)) &&& mask (codes (core t j)) = 0 := by
  apply mask_disjoint
  intro a h
  apply hn
  exact ht.inject a h

theorem picks_mem (f : Packed) (hf : Legal (decode f)) {t : TMap} {c : ColMap}
    (ht : Paint0 (decode f) t c) (h : Mark) : sel t h ∈ picks f (banned f) h.val := by
  have h0 := choice_mem f hf 0 h (t 2 h).1 (t 1 h).2 (ht.left 2 h) (ht.right 1 h)
    (Ne.symm (ht.apart 1 h))
  have h1 := choice_mem f hf 1 h (t 0 h).1 (t 2 h).2 (ht.left 0 h) (ht.right 2 h)
    (Ne.symm (ht.apart 2 h))
  have h2 := choice_mem f hf 2 h (t 1 h).1 (t 0 h).2 (ht.left 1 h) (ht.right 0 h)
    (Ne.symm (ht.apart 0 h))
  refine List.mem_flatMap.mpr ⟨_,h0,List.mem_flatMap.mpr ⟨_,h1,List.mem_flatMap.mpr ⟨_,h2,?_⟩⟩⟩
  change sel t h ∈ if banned f &&& mask (codes (core t h)) == 0 then [sel t h] else []
  rw [barred f ht h]
  simp

theorem lists_mem (f : Packed) (hf : Legal (decode f)) {t : TMap} {c : ColMap}
    (ht : Paint0 (decode f) t c) :
    assemble (sel t 0).1 (sel t 1).1 (sel t 2).1 (sel t 3).1 ∈ tops f := by
  have h01 := avoid f ht 0 1 (by decide)
  have h02 := avoid f ht 0 2 (by decide)
  have h12 := avoid f ht 1 2 (by decide)
  have h03 := avoid f ht 0 3 (by decide)
  have h13 := avoid f ht 1 3 (by decide)
  have h23 := avoid f ht 2 3 (by decide)
  refine List.mem_flatMap.mpr ⟨_,picks_mem f hf ht 0, List.mem_flatMap.mpr ⟨_,picks_mem f hf ht 1,?_⟩⟩
  simp only [sel,Nat.land_eq,Nat.lor_eq,h01,beq_self_eq_true,ite_true]
  refine List.mem_flatMap.mpr ⟨_,picks_mem f hf ht 2,?_⟩
  simp only [sel,Nat.and_or_distrib_right,h02,h12,Nat.or_zero,beq_self_eq_true,ite_true]
  refine List.mem_flatMap.mpr ⟨_,picks_mem f hf ht 3,?_⟩
  simp only [sel,h03,h13,h23,Nat.or_zero,beq_self_eq_true,ite_true,
    List.mem_singleton]

end TopZero

theorem tops_complete0 (f : Packed) (t : TMap) (c : ColMap) :
    Legal (decode f) → Paint0 (decode f) t c → ∃ u ∈ tops f, readT u = t := by
  intro hf ht
  exact ⟨_,TopZero.lists_mem f hf ht, Top.read_assembled t⟩

open KTen.Front

theorem separate_ok {f : FMap} {t : Packed} {c : ColMap}
    (ht : Paint0 f (readT t) c) : Eval.separate t.1 = true := by
  have diff (h k : Mark) (hn : h ≠ k) (he : cap 0 h = cap 0 k) :
      (readT t 0 h).1 ≠ (readT t 0 k).1 ∧ (readT t 0 h).2 ≠ (readT t 0 k).2 := by
    have H : ¬ ((readT t 0 h).1 = (readT t 0 k).1 ∨ (readT t 0 h).2 = (readT t 0 k).2) :=
      fun hs => hn (ht.inject 0 (ht.proper _ _ _ (by rw [ht.tint]; exact Fin.isLt _)
        (by rw [ht.tint,ht.tint,he]) hs))
    exact not_or.mp H
  have sl (h : Mark) : slot t.1 h.val = Cl.code (readT t 0 h) := read_slot t 0 h
  have h0 := diff 0 2 (by decide) rfl
  have h1 := diff 1 3 (by decide) rfl
  unfold Eval.separate
  rw [show slot t.1 0 = _ from sl 0, show slot t.1 1 = _ from sl 1,
    show slot t.1 2 = _ from sl 2, show slot t.1 3 = _ from sl 3]
  have left (e : Edge) : Nat.div (Cl.code e) 6 = e.1.val := Cl.code_left e
  have right (e : Edge) : Nat.mod (Cl.code e) 6 = e.2.val := Cl.code_right e
  have no (x y : Un) (h : x ≠ y) : Nat.beq x.val y.val = false :=
    Bool.eq_false_iff.mpr fun e => h (Fin.ext (Nat.beq_eq.mp e))
  simp only [left,right,no _ _ h0.1,no _ _ h0.2,no _ _ h1.1,no _ _ h1.2]
  rfl

end KZero
