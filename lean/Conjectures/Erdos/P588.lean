import Mathlib
import Conjectures.Erdos.P588.Part014

/-
Erdős Problem 588: for every k at least 4, lines through k points, o(n^2) bound.
Source: github.com/ThVerg/open-math-agents, pull request 275920 to lefttosolve2/open-math-agents,
file proofs/Erdos588.erdos_588.lean at commit 44de71b5eb1ea99501b996db5388d63f6fe7fbb2,
author ThVerg (agent codex, model gpt-6.3-astra). Licensed under the Apache License, Version 2.0.
Definitions from google-deepmind/formal-conjectures at commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53,
Copyright 2025 and 2026 The Formal Conjectures Authors, Apache License, Version 2.0.
Modifications: split into the helper modules Conjectures.Erdos.P588.Part000 to Part014, comments removed,
formal-conjectures definitions vendored into Part000, adapted to toolchain v4.36.0 (one proof step
restated with explicit rewriting). The bridge below, from the form proved in the source to the frozen
statement of this task, is new.
-/

open EuclideanGeometry

namespace P588Bridge

theorem coe_filter_card (S : Finset (EuclideanSpace ℝ (Fin 2)))
    (L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) [DecidablePred (· ∈ L)] :
    (S.filter (· ∈ L)).card = ((S : Set (EuclideanSpace ℝ (Fin 2))) ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).ncard := by
  rw [← Set.ncard_coe_finset, Finset.coe_filter]
  congr 1

theorem finrank_pair {p q : EuclideanSpace ℝ (Fin 2)} (h : p ≠ q) :
    Module.finrank ℝ (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))).direction = 1 := by
  rw [direction_affineSpan, vectorSpan_pair]
  exact finrank_span_singleton (vsub_ne_zero.mpr h)

theorem pair_eq_line {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : Module.finrank ℝ L.direction = 1)
    {p q : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ L) (hq : q ∈ L) (h : p ≠ q) :
    affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) = L := by
  have hle : affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2))) ≤ L := by
    rw [affineSpan_le]
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact hp
    · exact hq
  have hd : (affineSpan ℝ ({p, q} : Set (EuclideanSpace ℝ (Fin 2)))).direction = L.direction := by
    apply Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle)
    rw [finrank_pair h, hL]
  exact AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hd
    ⟨p, subset_affineSpan ℝ _ (Set.mem_insert p _)⟩ hle

theorem noncollinear_of_cap (S : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) (hk : 1 ≤ k)
    (h4 : ∀ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), Module.finrank ℝ L.direction = 1 →
      ((S : Set (EuclideanSpace ℝ (Fin 2))) ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).ncard ≤ k) :
    NonCollinearFor (k + 1) (S : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro A hAS hAfin hA5 hcol
  have hle : Module.finrank ℝ (vectorSpan ℝ A) ≤ 1 := collinear_iff_finrank_le_one.mp hcol
  have hne : vectorSpan ℝ A ≠ ⊥ := by
    intro hbot
    rw [vectorSpan_eq_bot_iff_subsingleton] at hbot
    have h1 : A.ncard ≤ 1 := (Set.ncard_le_one hAfin).mpr (fun a ha b hb => hbot ha hb)
    omega
  have hpos : 0 < Module.finrank ℝ (vectorSpan ℝ A) :=
    Nat.pos_of_ne_zero (fun h0 => hne (Submodule.finrank_eq_zero.mp h0))
  have hdir : Module.finrank ℝ (affineSpan ℝ A).direction = 1 := by
    rw [direction_affineSpan]
    omega
  have hsub : A ⊆ (S : Set (EuclideanSpace ℝ (Fin 2))) ∩ (affineSpan ℝ A : Set (EuclideanSpace ℝ (Fin 2))) :=
    fun x hx => ⟨hAS hx, subset_affineSpan ℝ A hx⟩
  have hfin : ((S : Set (EuclideanSpace ℝ (Fin 2))) ∩ (affineSpan ℝ A : Set (EuclideanSpace ℝ (Fin 2)))).Finite :=
    S.finite_toSet.inter_of_left _
  have h6 := Set.ncard_le_ncard hsub hfin
  have h7 := h4 _ hdir
  omega

theorem rich_subset (S : Finset (EuclideanSpace ℝ (Fin 2))) (k : ℕ) (hk : 2 ≤ k)
    (h4 : ∀ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), Module.finrank ℝ L.direction = 1 →
      ((S : Set (EuclideanSpace ℝ (Fin 2))) ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).ncard ≤ k) :
    {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) | Module.finrank ℝ L.direction = 1 ∧
      k ≤ ((S : Set (EuclideanSpace ℝ (Fin 2))) ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).ncard} ⊆
      linesWithPointsFor k (S : Set (EuclideanSpace ℝ (Fin 2))) := by
  rintro L ⟨hL, h4L⟩
  have heq : ((S : Set (EuclideanSpace ℝ (Fin 2))) ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).ncard = k :=
    le_antisymm (h4 L hL) h4L
  have hfin : ((S : Set (EuclideanSpace ℝ (Fin 2))) ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).Finite :=
    S.finite_toSet.inter_of_left _
  have h1 : 1 < ((S : Set (EuclideanSpace ℝ (Fin 2))) ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).ncard := by
    omega
  obtain ⟨p, hp, q, hq, hpq⟩ := (Set.one_lt_ncard hfin).mp h1
  simp only [linesWithPointsFor, Set.mem_ofPred_eq]
  refine ⟨⟨p, hp.1, q, hq.1, hpq, pair_eq_line hL hp.2 hq.2 hpq⟩, ?_⟩
  rw [Set.inter_comm]
  exact heq

theorem lines_le_max (T : Set (EuclideanSpace ℝ (Fin 2))) (k : ℕ) (hT : T.Finite)
    (h5 : NonCollinearFor (k + 1) T) :
    (linesWithPointsFor k T).ncard ≤ Erdos588.numLinesWithPointsMax k T.ncard := by
  unfold Erdos588.numLinesWithPointsMax
  refine le_csSup ?_ ⟨T, rfl, hT, h5, rfl⟩
  refine ⟨T.ncard ^ 2, ?_⟩
  rintro _ ⟨U, hUn, hU, _, rfl⟩
  let f : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
    fun z => affineSpan ℝ ({z.1, z.2} : Set (EuclideanSpace ℝ (Fin 2)))
  have ht : linesWithPointsFor k U ⊆ f '' (U ×ˢ U) := by
    rintro _ ⟨⟨p, hp, q, hq, _, rfl⟩, _⟩
    exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩
  calc (linesWithPointsFor k U).ncard ≤ (f '' (U ×ˢ U)).ncard :=
        Set.ncard_le_ncard ht ((hU.prod hU).image f)
    _ ≤ (U ×ˢ U).ncard := Set.ncard_image_le (hU.prod hU)
    _ = T.ncard ^ 2 := by rw [Set.ncard_prod, hUn, pow_two]

theorem lines_finite (T : Set (EuclideanSpace ℝ (Fin 2))) (k : ℕ) (hT : T.Finite) :
    (linesWithPointsFor k T).Finite := by
  apply ((hT.prod hT).image (fun z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
    affineSpan ℝ ({z.1, z.2} : Set (EuclideanSpace ℝ (Fin 2))))).subset
  rintro _ ⟨⟨p, hp, q, hq, _, rfl⟩, _⟩
  exact ⟨(p, q), ⟨hp, hq⟩, rfl⟩

theorem main_clean
    (hsol : ∀ k : ℕ, 4 ≤ k → (fun n : ℕ => (Erdos588.numLinesWithPointsMax k n : ℝ)) =o[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ 2))
    (k : ℕ) (hk : 4 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ S : Finset (EuclideanSpace ℝ (Fin 2)), S.card = n →
      (∀ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), Module.finrank ℝ L.direction = 1 →
        ((S : Set (EuclideanSpace ℝ (Fin 2))) ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).ncard ≤ k) →
      (({L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) | Module.finrank ℝ L.direction = 1 ∧
        k ≤ ((S : Set (EuclideanSpace ℝ (Fin 2))) ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).ncard}.ncard : ℕ) : ℝ)
          ≤ ε * (n : ℝ) ^ 2 := by
  filter_upwards [(hsol k hk).def hε] with n hn S hSn h4
  have hn' : (Erdos588.numLinesWithPointsMax k n : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
    have h0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg h0] at hn
    exact hn
  have hT : (S : Set (EuclideanSpace ℝ (Fin 2))).Finite := S.finite_toSet
  have hcard : (S : Set (EuclideanSpace ℝ (Fin 2))).ncard = n := by
    rw [Set.ncard_coe_finset, hSn]
  have k1 := Set.ncard_le_ncard (rich_subset S k (by omega) h4) (lines_finite _ k hT)
  have k2 := lines_le_max _ k hT (noncollinear_of_cap S k (by omega) h4)
  rw [hcard] at k2
  have k3 : (({L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) | Module.finrank ℝ L.direction = 1 ∧
        k ≤ ((S : Set (EuclideanSpace ℝ (Fin 2))) ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).ncard}.ncard : ℕ) : ℝ)
        ≤ (Erdos588.numLinesWithPointsMax k n : ℝ) := by
    exact_mod_cast k1.trans k2
  exact k3.trans hn'

end P588Bridge


theorem Conjectures.Erdos.P588 : ((
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
let Plane := EuclideanSpace ℝ (Fin 2);
let count (S : Finset Plane) (L : AffineSubspace ℝ Plane) := (S.filter (· ∈ L)).card;
let line (L : AffineSubspace ℝ Plane) := Module.finrank ℝ L.direction = 1;
let rich (S : Finset Plane) (k : ℕ) := {L : AffineSubspace ℝ Plane | line L ∧ k ≤ count S L};
∀ k : ℕ, 4 ≤ k → ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
  ∀ S : Finset Plane, S.card = n → (∀ L, line L → count S L ≤ k) →
    ((rich S k).ncard : ℝ) ≤ ε * (n : ℝ)^2
)) := by
  classical
  intro Plane count line rich k hk ε hε
  filter_upwards [P588Bridge.main_clean OMA.solution k hk ε hε] with n hn S hSn h4
  have hc : ∀ L : AffineSubspace ℝ Plane, count S L =
      ((S : Set (EuclideanSpace ℝ (Fin 2))) ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).ncard :=
    fun L => P588Bridge.coe_filter_card S L
  have h4' : ∀ L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)), Module.finrank ℝ L.direction = 1 →
      ((S : Set (EuclideanSpace ℝ (Fin 2))) ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).ncard ≤ k := by
    intro L hL
    rw [← hc L]
    exact h4 L hL
  have hr : rich S k = {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) | Module.finrank ℝ L.direction = 1 ∧
      k ≤ ((S : Set (EuclideanSpace ℝ (Fin 2))) ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).ncard} := by
    ext L
    show (line L ∧ k ≤ count S L) ↔ (Module.finrank ℝ L.direction = 1 ∧
      k ≤ ((S : Set (EuclideanSpace ℝ (Fin 2))) ∩ (L : Set (EuclideanSpace ℝ (Fin 2)))).ncard)
    rw [hc L]
  rw [hr]
  exact hn S hSn h4'
