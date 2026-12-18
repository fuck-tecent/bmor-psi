import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Finset.Card

namespace EarIntersectingTriangulations

structure Chord (sides : ℕ) where
  lo : Fin sides
  hi : Fin sides
  lo_add_pair_le : lo.val + 2 ≤ hi.val
  hi_add_succ_lt : hi.val + 1 < lo.val + sides

def ChordsCross {sides : ℕ} (chordA chordB : Chord sides) : Prop :=
  (chordA.lo.val < chordB.lo.val ∧ chordB.lo.val < chordA.hi.val ∧ chordA.hi.val < chordB.hi.val) ∨
  (chordB.lo.val < chordA.lo.val ∧ chordA.lo.val < chordB.hi.val ∧ chordB.hi.val < chordA.hi.val)

def IsEar {sides : ℕ} (chord : Chord sides) : Prop :=
  chord.hi.val = chord.lo.val + 2 ∨ chord.lo.val + sides = chord.hi.val + 2

def Triangulation (sides : ℕ) : Type :=
  { chords : Finset (Chord sides) //
    chords.card = sides - 3 ∧
      ∀ chordA ∈ chords, ∀ chordB ∈ chords, ¬ ChordsCross chordA chordB }

def IsEarStar {sides : ℕ} (ear : Chord sides) (fam : Finset (Triangulation sides)) : Prop :=
  ∀ tri : Triangulation sides, tri ∈ fam ↔ ear ∈ tri.val

end EarIntersectingTriangulations

namespace KalaiMeagher

def Intersecting {n : ℕ} (F : Finset (EarIntersectingTriangulations.Triangulation n)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ∃ d : EarIntersectingTriangulations.Chord n, d ∈ A.val ∧ d ∈ B.val

end KalaiMeagher
