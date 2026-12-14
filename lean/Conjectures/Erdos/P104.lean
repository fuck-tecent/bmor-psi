import Mathlib
import Conjectures.Erdos.P104.Part013

/-
Erdős Problem 104: unit circles through three points, o(n^2) bound.
Source: github.com/ThVerg/open-math-agents, pull request 269990 to lefttosolve2/open-math-agents,
file proofs/Erdos104.erdos_104.lean at commit c19bd9660dc4312f930cf59a0560577b1fa053fa,
author ThVerg (agent codex, model gpt-6.3-astra). Licensed under the Apache License, Version 2.0.
Definitions from google-deepmind/formal-conjectures at commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53,
Copyright 2025 and 2026 The Formal Conjectures Authors, Apache License, Version 2.0.
Modifications: split into the helper modules Conjectures.Erdos.P104.Part000 to Part013, comments removed,
formal-conjectures definitions vendored into Part000, adapted to toolchain v4.36.0 (one proof step
restated with explicit rewriting). The bridge below, from the form proved in the source to the frozen
statement of this task, is new.
-/

open EuclideanGeometry

namespace P104Bridge

open EuclideanGeometry

theorem sphere_eq_of_three {s t : Sphere (EuclideanSpace ℝ (Fin 2))}
    (hs : s.radius = 1) (ht : t.radius = 1)
    {a b c : EuclideanSpace ℝ (Fin 2)} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (has : a ∈ s) (hbs : b ∈ s) (hcs : c ∈ s)
    (hat : a ∈ t) (hbt : b ∈ t) (hct : c ∈ t) : s = t := by
  by_contra hne
  have hc : s.center ≠ t.center := by
    intro h
    exact hne (Sphere.ext h (hs.trans ht.symm))
  rw [mem_sphere] at has hbs hcs hat hbt hct
  rcases eq_of_dist_eq_of_dist_eq_of_finrank_eq_two (by simp) hc hab has hbs hcs hat hbt hct
    with h | h
  · exact hac h.symm
  · exact hbc h.symm

theorem rich_finite_and_bound (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    {s : Sphere (EuclideanSpace ℝ (Fin 2)) | s.radius = 1 ∧
      3 ≤ {p ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) | p ∈ s}.ncard}.Finite ∧
    Erdos104.unitCircleCount P ≤ 2 ^ P.card := by
  classical
  let S : Set (Sphere (EuclideanSpace ℝ (Fin 2))) :=
    {s : Sphere (EuclideanSpace ℝ (Fin 2)) | s.radius = 1 ∧
      3 ≤ {p ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) | p ∈ s}.ncard}
  let f : Sphere (EuclideanSpace ℝ (Fin 2)) → Finset (EuclideanSpace ℝ (Fin 2)) :=
    fun s => P.filter (fun p => p ∈ s)
  have hmaps : Set.MapsTo f S (P.powerset : Set (Finset (EuclideanSpace ℝ (Fin 2)))) := by
    intro s _
    exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
  have hinj : Set.InjOn f S := by
    intro s hs t ht hst
    have hfin : {p ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) | p ∈ s}.Finite :=
      P.finite_toSet.subset (fun p hp => hp.1)
    have h3 : 2 < {p ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) | p ∈ s}.ncard := by
      have := hs.2
      omega
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := (Set.two_lt_ncard hfin).mp h3
    have key : ∀ x, x ∈ P → x ∈ s → x ∈ t := by
      intro x hxP hxs
      have hx : x ∈ f s := Finset.mem_filter.mpr ⟨hxP, hxs⟩
      rw [hst] at hx
      exact (Finset.mem_filter.mp hx).2
    exact sphere_eq_of_three hs.1 ht.1 hab hac hbc ha.2 hb.2 hc.2
      (key a ha.1 ha.2) (key b hb.1 hb.2) (key c hc.1 hc.2)
  have hfinT : (P.powerset : Set (Finset (EuclideanSpace ℝ (Fin 2)))).Finite :=
    P.powerset.finite_toSet
  have hfinS : S.Finite :=
    Set.Finite.of_finite_image (hfinT.subset hmaps.image_subset) hinj
  refine ⟨hfinS, ?_⟩
  have hle := Set.ncard_le_ncard_of_injOn f hmaps hinj hfinT
  rw [Set.ncard_coe_finset, Finset.card_powerset] at hle
  exact hle

theorem bddAbove_possible (n : ℕ) : BddAbove (Erdos104.possibleUnitCircleCounts n) := by
  refine ⟨2 ^ n, ?_⟩
  intro k hk
  obtain ⟨Q, hQ, rfl⟩ := hk
  rw [← hQ]
  exact (rich_finite_and_bound Q).2

theorem le_max (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    Erdos104.unitCircleCount P ≤ Erdos104.maxUnitCircleCount P.card := by
  unfold Erdos104.maxUnitCircleCount
  exact le_csSup (bddAbove_possible P.card) ⟨P, rfl, rfl⟩

theorem card_centers_le (P centers : Finset (EuclideanSpace ℝ (Fin 2)))
    (h : ∀ o ∈ centers, 3 ≤ {x ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) | dist o x = 1}.ncard) :
    centers.card ≤ Erdos104.unitCircleCount P := by
  have hfin := (rich_finite_and_bound P).1
  rw [← Set.ncard_coe_finset centers]
  unfold Erdos104.unitCircleCount
  refine Set.ncard_le_ncard_of_injOn
    (fun o => (⟨o, 1⟩ : Sphere (EuclideanSpace ℝ (Fin 2)))) ?_ ?_ hfin
  · intro o ho
    have heq : {p ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) |
        p ∈ (⟨o, 1⟩ : Sphere (EuclideanSpace ℝ (Fin 2)))} =
        {x ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) | dist o x = 1} := by
      ext x
      simp [mem_sphere, dist_comm]
    have h3 := h o (Finset.mem_coe.mp ho)
    rw [← heq] at h3
    exact ⟨rfl, h3⟩
  · intro a _ b _ hab
    exact congrArg Sphere.center hab

end P104Bridge


theorem Conjectures.Erdos.P104 : ((
letI := Classical.propDecidable;
open scoped Classical in
∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ P : Finset (EuclideanSpace ℝ (Fin 2)), N ≤ P.card →
 ∀ centers : Finset (EuclideanSpace ℝ (Fin 2)),
 (∀ o ∈ centers, 3 ≤ (P.filter (fun x => dist o x = 1)).card) →
 (centers.card : ℝ) ≤ ε * (P.card : ℝ)^2
)) := by
  classical
  intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (OMA.solution.def hε)
  refine ⟨N, fun P hP centers hc => ?_⟩
  have h1 : centers.card ≤ Erdos104.unitCircleCount P := by
    apply P104Bridge.card_centers_le P centers
    intro o ho
    have h3 := hc o ho
    rw [← Set.ncard_coe_finset, Finset.coe_filter] at h3
    exact h3
  have h2 := P104Bridge.le_max P
  have h3 : ‖(Erdos104.maxUnitCircleCount P.card : ℝ)‖ ≤ ε * ‖((P.card : ℝ) ^ 2)‖ :=
    hN P.card hP
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)] at h3
  have h4 : (centers.card : ℝ) ≤ (Erdos104.maxUnitCircleCount P.card : ℝ) := by
    exact_mod_cast h1.trans h2
  exact h4.trans h3
