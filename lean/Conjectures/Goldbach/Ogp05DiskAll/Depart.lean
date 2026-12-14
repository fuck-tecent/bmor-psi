import Mathlib
import Conjectures.Goldbach.Ogp05DiskAll.Segments
import Conjectures.Goldbach.Ogp00ElliottAll.Trace18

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

section MWalksColumnRankRelations

open Finset Matrix

variable {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]

noncomputable def integerColumnDeparture (label : ℕ → α) (t : ℕ → G) (n : ℕ) (z : α) : G :=
  ∑ a ∈ range n, if label a = z then t a else 0

lemma integerColumnDeparture_cast (label : ℕ → α) (t : ℕ → G) (n : ℕ) (z : α) :
    (integerColumnDeparture label t n z : ℂ) =
      formalDeparture label (fun a => (t a : ℂ)) n z := by
  classical
  simp [integerColumnDeparture, map_sum, formalDeparture, Pi.basisFun_apply, Pi.single_apply, apply_ite GaussianInt.toComplex, eq_comm]

lemma integerColumnDeparture_eval (label : ℕ → α) (t : ℕ → G) (n : ℕ) (value : α → G) :
    (∑ z, integerColumnDeparture label t n z * value z) =
      ∑ a ∈ range n, t a * value (label a) := by
  classical
  simp only [integerColumnDeparture, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  simp [ite_mul, eq_comm]

noncomputable def columnDifference (label : ℕ → α) (t : ℕ → G)
    (left right : ρ → ℕ) (i : ρ) (z : α) : G :=
  integerColumnDeparture label t (left i) z - integerColumnDeparture label t (right i) z

omit [Fintype ρ] [DecidableEq ρ] in
lemma columnDifference_cast (label : ℕ → α) (t : ℕ → G)
    (left right : ρ → ℕ) (i : ρ) :
    (fun z => (columnDifference label t left right i z : ℂ)) =
      formalDeparture label (fun a => (t a : ℂ)) (left i) -
        formalDeparture label (fun a => (t a : ℂ)) (right i) := by
  funext z
  simp only [columnDifference, map_sub, integerColumnDeparture_cast, Pi.sub_apply]

omit [Fintype ρ] [DecidableEq ρ] in
lemma columnDifference_eval (label : ℕ → α) (t : ℕ → G)
    (left right : ρ → ℕ) (i : ρ) (value : α → G) :
    (∑ z, columnDifference label t left right i z * value z) =
      (∑ a ∈ range (left i), t a * value (label a)) -
        ∑ a ∈ range (right i), t a * value (label a) := by
  simp only [columnDifference, sub_mul, sum_sub_distrib, integerColumnDeparture_eval]

omit [Fintype ρ] [DecidableEq ρ] in

theorem column_congruence_of_departure_divisibilities (h : G) (word : List SignedStep)
    (base : G) (label : ℕ → α) (t : ℕ → G) (value : α → G)
    (hstep : ∀ a < word.length, wordStepDisplacement h word a = t a * (value (label a) : G))
    (left right : ρ → ℕ) (control : ρ → α)
    (hleft : ∀ i, left i ≤ word.length) (hright : ∀ i, right i ≤ word.length)
    (hlit : ∀ i, (value (control i) : G) ∣ base + wordDisplacement h (word.take (left i)))
    (hrit : ∀ i, (value (control i) : G) ∣ base + wordDisplacement h (word.take (right i)))
    (i : ρ) :
    (value (control i) : G) ∣ ∑ z, columnDifference label t left right i z * (value z : G) := by
  have heval (n : ℕ) (hn : n ≤ word.length) : wordDisplacement h (word.take n) =
      ∑ a ∈ range n, t a * (value (label a) : G) := by
    rw [wordDisplacement_take]
    exact sum_congr rfl (fun a ha => hstep a ((mem_range.mp ha).trans_le hn))
  have hd := dvd_sub (hlit i) (hrit i)
  rw [add_sub_add_left_eq_sub, heval _ (hleft i), heval _ (hright i)] at hd
  simpa only [columnDifference_eval] using hd

end MWalksColumnRankRelations
