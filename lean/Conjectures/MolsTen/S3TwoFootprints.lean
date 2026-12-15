import Mathlib
import Conjectures.MolsTen.S3TwoFootprints.Case00
import Conjectures.MolsTen.S3TwoFootprints.Case01
import Conjectures.MolsTen.S3TwoFootprints.Case02
import Conjectures.MolsTen.S3TwoFootprints.Case03
import Conjectures.MolsTen.S3TwoFootprints.Case04
import Conjectures.MolsTen.S3TwoFootprints.Case05
import Conjectures.MolsTen.S3TwoFootprints.Case06
import Conjectures.MolsTen.S3TwoFootprints.Case07
import Conjectures.MolsTen.S3TwoFootprints.Case08
import Conjectures.MolsTen.S3TwoFootprints.Case09
import Conjectures.MolsTen.S3TwoFootprints.Case10
import Conjectures.MolsTen.S3TwoFootprints.Case11
import Conjectures.MolsTen.S3TwoFootprints.Case12
import Conjectures.MolsTen.S3TwoFootprints.Case13
import Conjectures.MolsTen.S3TwoFootprints.Case14
import Conjectures.MolsTen.S3TwoFootprints.Case15
import Conjectures.MolsTen.S3TwoFootprints.Case16
import Conjectures.MolsTen.S3TwoFootprints.Case17
import Conjectures.MolsTen.S3TwoFootprints.Case18
import Conjectures.MolsTen.S3TwoFootprints.Case19
import Conjectures.MolsTen.S3TwoFootprints.Case20
import Conjectures.MolsTen.S3TwoFootprints.Case21
import Conjectures.MolsTen.S3TwoFootprints.Case22
import Conjectures.MolsTen.S3TwoFootprints.Case23

open Conjectures.MolsTen.S3TwoFootprints

theorem Conjectures.MolsTen.S3TwoFootprints : (by
  classical
  let Label : Type := Fin 10
  let Axis : Type := Fin 3
  let Point : Type := Label × Label
  let Levels : Type := Axis → Point → Label
  let IsArray : Levels → Prop := fun L =>
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
    (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))
  let z3Val : Fin 9 → Axis → Label := fun x =>
    ![⟨x.val / 3, by omega⟩, ⟨x.val % 3, by omega⟩,
      ⟨((x.val / 3) + (x.val % 3)) % 3, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]
  let anchor : Fin 9 → Point := ![(0,0), (1,1), (2,2), (2,3), (3,0), (4,4), (5,5), (2,6), (6,0)]
  let p0 : List Point := [(0,1), (0,8), (1,4), (1,6), (3,3), (3,9), (4,1), (4,5), (5,8), (5,9), (6,5), (6,7), (7,2), (7,3), (7,9), (8,2), (8,4), (8,7), (9,6), (9,7), (9,8)]
  let p1 : List Point := [(0,7), (0,9), (1,7), (1,8), (3,7), (3,8), (4,2), (4,8), (5,3), (5,6), (6,4), (6,9), (7,1), (7,4), (7,6), (8,3), (8,5), (8,9), (9,1), (9,2), (9,5)]
  let old2 : List Point := [(0,4), (0,6), (1,3), (1,9), (3,2), (3,5), (4,7), (4,9), (5,2), (5,7), (6,1), (6,8), (7,5), (7,7), (7,8), (8,1), (8,6), (8,8), (9,3), (9,4), (9,9)]
  let Foot : Levels → Axis → List Point → Prop := fun L a footprint =>
    (∀ p : Point,
      ((∀ x : Fin 9, p ≠ anchor x) ∧ (L a p).val < 3) ↔ p ∈ footprint)
  exact ¬ (∃ L : Levels,
    IsArray L ∧
    (∀ x : Fin 9, ∀ a : Axis, L a (anchor x) = z3Val x a) ∧
    Foot L 0 p0 ∧ Foot L 1 p1 ∧ ¬ Foot L 2 old2)) := by
  classical
  dsimp only
  rintro ⟨L, hArr, hAnc, hF0, hF1, hNF2⟩
  have hV : ValidArray L := ⟨hArr, hAnc, hF0, hF1, hNF2⟩
  have hs0 : (smallMask L hV.1 0 0, smallMask L hV.1 0 1, smallMask L hV.1 0 2) = s0v0 ∨
      (smallMask L hV.1 0 0, smallMask L hV.1 0 1, smallMask L hV.1 0 2) = s0v1 := by
    have h := small0_mem_s0List L hV
    rw [s0List_eq] at h
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using h
  have hs1 : (smallMask L hV.1 1 0, smallMask L hV.1 1 1, smallMask L hV.1 1 2) = s1v0 ∨
      (smallMask L hV.1 1 0, smallMask L hV.1 1 1, smallMask L hV.1 1 2) = s1v1 := by
    have h := small1_mem_s1List L hV
    rw [s1List_eq] at h
    simpa only [List.mem_cons, List.not_mem_nil, or_false] using h
  have hs2 := small2_mem_s2List L hV
  rw [s2List_eq] at hs2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs2
  rcases hs1 with h1 | h1
  · rcases hs2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
    · exact killCase00 L hV hs0 h1 h2
    · exact killCase01 L hV hs0 h1 h2
    · exact killCase02 L hV hs0 h1 h2
    · exact killCase03 L hV hs0 h1 h2
    · exact killCase04 L hV hs0 h1 h2
    · exact killCase05 L hV hs0 h1 h2
    · exact killCase06 L hV hs0 h1 h2
    · exact killCase07 L hV hs0 h1 h2
    · exact killCase08 L hV hs0 h1 h2
    · exact killCase09 L hV hs0 h1 h2
    · exact killCase10 L hV hs0 h1 h2
    · exact killCase11 L hV hs0 h1 h2
  · rcases hs2 with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2
    · exact killCase12 L hV hs0 h1 h2
    · exact killCase13 L hV hs0 h1 h2
    · exact killCase14 L hV hs0 h1 h2
    · exact killCase15 L hV hs0 h1 h2
    · exact killCase16 L hV hs0 h1 h2
    · exact killCase17 L hV hs0 h1 h2
    · exact killCase18 L hV hs0 h1 h2
    · exact killCase19 L hV hs0 h1 h2
    · exact killCase20 L hV hs0 h1 h2
    · exact killCase21 L hV hs0 h1 h2
    · exact killCase22 L hV hs0 h1 h2
    · exact killCase23 L hV hs0 h1 h2
