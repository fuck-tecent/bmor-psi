import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Factors
import Conjectures.Goldbach.Ogp00ElliottAll.Trace13

/-
SPDX-License-Identifier: Apache-2.0
Gaussian integer version of parts of OpenAI math, Family 007 at 231fff3d.
Adapted via the Goldbach-Proofs formalizations in DyadicChowlaOai007H1BaseBridge
and Ogp00ElliottAll.
-/
namespace GaussTrace
open GaussianChen Finset DyadicChowlaOai007 DyadicChowlaOai007.TwoPointCorrelations
open scoped Classical
noncomputable section

section MWalksProhibitedWords

structure SignedStep where
  forward : Bool
  tuple : G
  padding : G
  deriving DecidableEq

namespace SignedStep

def flip (a : SignedStep) : SignedStep := ⟨!a.forward, a.tuple, a.padding⟩

@[simp] lemma flip_flip (a : SignedStep) : a.flip.flip = a := by
  cases a
  simp [flip]

def displacement (h : G) (a : SignedStep) : G :=
  (if a.forward then 1 else -1) * (h : G) * a.padding * a.tuple

def divisor (a : SignedStep) : G := (a.padding : G) * a.tuple

@[simp] lemma displacement_flip (h : G) (a : SignedStep) :
    a.flip.displacement h = -a.displacement h := by
  rcases a with ⟨b, d, q⟩
  cases b <;> simp [flip, displacement]

lemma divisor_dvd_displacement (h : G) (a : SignedStep) : a.divisor ∣ a.displacement h := by
  refine ⟨(if a.forward then 1 else -1) * (h : G), ?_⟩
  simp only [divisor, displacement]
  ring

@[simp] lemma divisor_flip (a : SignedStep) : a.flip.divisor = a.divisor := rfl

lemma divisor_dvd_arrival (h : G) (a : SignedStep) (x : G) (hx : a.divisor ∣ x) :
    a.divisor ∣ x + a.displacement h := hx.add (a.divisor_dvd_displacement h)

lemma prime_not_dvd_displacement (h p : G) (hp : IsPrimaryPrime p) (a : SignedStep)
    (hh : ¬p ∣ h) (hq : ¬p ∣ a.padding) (hd : ¬p ∣ a.tuple) :
    ¬(p : G) ∣ a.displacement h := by
  have hn : ¬p ∣ h * a.padding * a.tuple := hp.not_dvd_mul (hp.not_dvd_mul hh hq) hd
  have hi : ¬(p : G) ∣ ((h * a.padding * a.tuple : G) : G) := by exact_mod_cast hn
  rcases a with ⟨b, d, q⟩
  cases b <;> simpa [displacement, mul_assoc] using hi

end SignedStep

def wordDisplacement (h : G) (w : List SignedStep) : G :=
  (w.map (SignedStep.displacement h)).sum

@[simp] lemma wordDisplacement_nil (h : G) : wordDisplacement h [] = 0 := rfl

@[simp] lemma wordDisplacement_cons (h : G) (a : SignedStep) (w : List SignedStep) :
    wordDisplacement h (a :: w) = a.displacement h + wordDisplacement h w := rfl

@[simp] lemma wordDisplacement_append (h : G) (u v : List SignedStep) :
    wordDisplacement h (u ++ v) = wordDisplacement h u + wordDisplacement h v := by
  simp [wordDisplacement]

def reverseWord (w : List SignedStep) : List SignedStep := w.reverse.map SignedStep.flip

@[simp] lemma reverseWord_nil : reverseWord [] = [] := rfl

@[simp] lemma reverseWord_cons (a : SignedStep) (w : List SignedStep) :
    reverseWord (a :: w) = reverseWord w ++ [a.flip] := by simp [reverseWord]

@[simp] lemma reverseWord_append (u v : List SignedStep) :
    reverseWord (u ++ v) = reverseWord v ++ reverseWord u := by simp [reverseWord]

@[simp] lemma reverseWord_length (w : List SignedStep) : (reverseWord w).length = w.length := by
  simp [reverseWord]

@[simp] lemma reverseWord_reverseWord (w : List SignedStep) : reverseWord (reverseWord w) = w := by
  simp [reverseWord, List.map_map, Function.comp_def]

@[simp] lemma wordDisplacement_reverseWord (h : G) (w : List SignedStep) :
    wordDisplacement h (reverseWord w) = -wordDisplacement h w := by
  induction w with
  | nil => simp
  | cons a w ih => simp [ih]

def PositiveWord (h : G) (x : G) : List SignedStep → Prop
  | [] => True
  | a :: w => a.divisor ∣ x ∧ PositiveWord h (x + a.displacement h) w

@[simp] lemma positiveWord_nil (h : G) (x : G) : PositiveWord h x [] := trivial

@[simp] lemma positiveWord_cons (h : G) (x : G) (a : SignedStep) (w : List SignedStep) :
    PositiveWord h x (a :: w) ↔ a.divisor ∣ x ∧ PositiveWord h (x + a.displacement h) w := Iff.rfl

lemma positiveWord_append (h : G) (x : G) (u v : List SignedStep) :
    PositiveWord h x (u ++ v) ↔
      PositiveWord h x u ∧ PositiveWord h (x + wordDisplacement h u) v := by
  induction u generalizing x with
  | nil => simp
  | cons a u ih =>
      simp only [List.cons_append, positiveWord_cons, ih, wordDisplacement_cons]
      simp only [add_assoc, and_assoc]

lemma PositiveWord.reverse {h : G} {x : G} {w : List SignedStep} (hw : PositiveWord h x w) :
    PositiveWord h (x + wordDisplacement h w) (reverseWord w) := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
      rcases hw with ⟨ha, hw⟩
      rw [reverseWord_cons, positiveWord_append]
      constructor
      · simpa only [wordDisplacement_cons, add_assoc] using ih hw
      · have hav := a.divisor_dvd_arrival h x ha
        simpa [PositiveWord, wordDisplacement_cons, add_assoc] using hav

def WordVertex (h : G) (x : G) (w : List SignedStep) (y : G) : Prop :=
  ∃ u v, w = u ++ v ∧ y = x + wordDisplacement h u

lemma WordVertex.reverse {h : G} {x y : G} {w : List SignedStep}
    (hy : WordVertex h (x + wordDisplacement h w) (reverseWord w) y) :
    WordVertex h x w y := by
  obtain ⟨u, v, huv, hy⟩ := hy
  have hsplit : w = reverseWord v ++ reverseWord u := by
    simpa only [reverseWord_reverseWord, reverseWord_append] using congrArg reverseWord huv
  refine ⟨reverseWord v, reverseWord u, hsplit, ?_⟩
  have hsum := congrArg (wordDisplacement h) huv
  simp only [wordDisplacement_reverseWord, wordDisplacement_append] at hsum ⊢
  linear_combination hy - hsum

lemma PositiveWord.subword {h : G} {x : G} {u w : List SignedStep}
    (hw : PositiveWord h x w) (hu : u <:+: w) :
    ∃ y, WordVertex h x w y ∧ PositiveWord h y u := by
  obtain ⟨a, b, hab⟩ := hu
  have hpositive : PositiveWord h x (a ++ (u ++ b)) := by
    rw [← hab] at hw
    simpa only [List.append_assoc] using hw
  obtain ⟨_, hub⟩ := (positiveWord_append h x a (u ++ b)).mp hpositive
  refine ⟨x + wordDisplacement h a, ⟨a, u ++ b, by simpa only [List.append_assoc] using hab.symm, rfl⟩,
    ((positiveWord_append h (x + wordDisplacement h a) u b).mp hub).1⟩

def OrientedInfix (u w : List SignedStep) : Prop := u <:+: w ∨ u <:+: reverseWord w

lemma OrientedInfix.refl (w : List SignedStep) : OrientedInfix w w := Or.inl ⟨[], [], by simp⟩

lemma reverseWord_infix {u w : List SignedStep} (hu : u <:+: w) :
    reverseWord u <:+: reverseWord w := hu.reverse.map SignedStep.flip

lemma OrientedInfix.trans {u v w : List SignedStep}
    (hu : OrientedInfix u v) (hv : OrientedInfix v w) : OrientedInfix u w := by
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · exact Or.inl (hu.trans hv)
  · exact Or.inr (hu.trans hv)
  · exact Or.inr (hu.trans (reverseWord_infix hv))
  · exact Or.inl (hu.trans (by simpa using reverseWord_infix hv))

lemma OrientedInfix.length_le {u w : List SignedStep} (hu : OrientedInfix u w) :
    u.length ≤ w.length := by
  rcases hu with hu | hu
  · exact hu.length_le
  · simpa using hu.length_le

lemma PositiveWord.orientedInfix {h : G} {x : G} {u w : List SignedStep}
    (hw : PositiveWord h x w) (hu : OrientedInfix u w) :
    ∃ y, WordVertex h x w y ∧ PositiveWord h y u := by
  rcases hu with hu | hu
  · exact hw.subword hu
  · obtain ⟨y, hy, hu⟩ := hw.reverse.subword hu
    exact ⟨y, hy.reverse, hu⟩

def MinimalWord (P : List SignedStep → Prop) (w : List SignedStep) : Prop :=
  P w ∧ ∀ u, OrientedInfix u w → u.length < w.length → ¬P u

theorem exists_minimal_orientedInfix (P : List SignedStep → Prop) (w : List SignedStep)
    (hw : P w) : ∃ u, OrientedInfix u w ∧ MinimalWord P u := by
  classical
  have hex : ∃ n : ℕ, ∃ u, OrientedInfix u w ∧ u.length = n ∧ P u :=
    ⟨w.length, w, OrientedInfix.refl w, rfl, hw⟩
  obtain ⟨u, hu, hlen, hP⟩ := Nat.find_spec hex
  refine ⟨u, hu, hP, ?_⟩
  intro v hv hlt hPv
  have hmin := Nat.find_min' hex ⟨v, hv.trans hu, rfl, hPv⟩
  omega

def TuplePrimeAt (w : List SignedStep) (p : G) (i : ℕ) : Prop :=
  IsPrimaryPrime p ∧ ∃ a, w[i]? = some a ∧ p ∣ a.tuple

def TuplePrimeIntervals (w : List SignedStep) : Prop :=
  ∀ p i j k, i ≤ j → j ≤ k → k < w.length →
    TuplePrimeAt w p i → TuplePrimeAt w p k → TuplePrimeAt w p j

def ForwardProhibited (h : G) (s : ℕ) (supply : G → G → Prop) (w : List SignedStep) : Prop :=
  3 ≤ w.length ∧ w.length ≤ s ∧
  (∀ a ∈ w, supply a.tuple a.padding) ∧
  w.IsChain (fun a b => a.tuple ≠ b.tuple) ∧ TuplePrimeIntervals w ∧
  ∃ p, TuplePrimeAt w p 0 ∧ ¬TuplePrimeAt w p (w.length - 1) ∧
    ∃ a, 0 < a ∧ a + 1 < w.length ∧ (p : G) ∣ wordDisplacement h (w.drop a)

def ProhibitedWitness (h : G) (s : ℕ) (supply : G → G → Prop) (x : G)
    (w : List SignedStep) : Prop :=
  PositiveWord h x w ∧ MinimalWord (ForwardProhibited h s supply) w

def ProhibitedSite (h : G) (s : ℕ) (supply : G → G → Prop) (x : G) : Prop :=
  ∃ w, ProhibitedWitness h s supply x w

theorem PositiveWord.prohibited_witness {h : G} {s : ℕ} {supply : G → G → Prop}
    {x : G} {w : List SignedStep} (hw : PositiveWord h x w)
    (hpro : ForwardProhibited h s supply w) :
    ∃ y, WordVertex h x w y ∧ ProhibitedSite h s supply y := by
  obtain ⟨u, hu, hmin⟩ := exists_minimal_orientedInfix (ForwardProhibited h s supply) w hpro
  obtain ⟨y, hy, hpositive⟩ := hw.orientedInfix hu
  exact ⟨y, hy, u, hpositive, hmin⟩

theorem PositiveWord.not_prohibited {h : G} {s : ℕ} {supply : G → G → Prop}
    {x : G} {w : List SignedStep} (hw : PositiveWord h x w)
    (hsurvive : ∀ y, WordVertex h x w y → ¬ProhibitedSite h s supply y) :
    ¬ForwardProhibited h s supply w := by
  intro hpro
  obtain ⟨y, hy, hbad⟩ := hw.prohibited_witness hpro
  exact hsurvive y hy hbad

theorem PositiveWord.not_prohibited_orientedInfix {h : G} {s : ℕ} {supply : G → G → Prop}
    {x : G} {u w : List SignedStep} (hw : PositiveWord h x w)
    (hsurvive : ∀ y, WordVertex h x w y → ¬ProhibitedSite h s supply y)
    (hu : OrientedInfix u w) : ¬ForwardProhibited h s supply u := by
  intro hpro
  obtain ⟨v, hv, hmin⟩ := exists_minimal_orientedInfix (ForwardProhibited h s supply) u hpro
  obtain ⟨y, hy, hpositive⟩ := hw.orientedInfix (hv.trans hu)
  exact hsurvive y hy ⟨v, hpositive, hmin⟩

end MWalksProhibitedWords
