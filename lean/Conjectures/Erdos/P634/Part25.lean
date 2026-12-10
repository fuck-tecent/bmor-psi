import Mathlib
import Conjectures.Erdos.P634.Part05
import Conjectures.Erdos.P634.Part10
import Conjectures.Erdos.P634.Part11
import Conjectures.Erdos.P634.Part12
import Conjectures.Erdos.P634.Part13
import Conjectures.Erdos.P634.Part14
import Conjectures.Erdos.P634.Part17
import Conjectures.Erdos.P634.Part18
import Conjectures.Erdos.P634.Part20
import Conjectures.Erdos.P634.Part22
import Conjectures.Erdos.P634.Part23
import Conjectures.Erdos.P634.Part24

/-
Adapted from Vico Bonfioli, erdos_634_proof (MIT License).
Copyright (c) 2026 Vico Bonfioli.
Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files, to deal in the Software
without restriction, including without limitation the rights to use, copy,
modify, merge, publish, distribute, sublicense, and/or sell copies of the
Software, subject to the MIT License terms.
Modified for compiler 4.36.0 multi-file packaging and Erdős 634 n=19 bridge.
-/

section PackMod_25_01
namespace Erdos634.Geometry.Dissection

variable {N : ℕ}

theorem exists_tile_mem (D : Dissection N) {p : Plane} (hp : p ∈ D.target.carrier) :
    ∃ i, p ∈ (D.tile i).carrier := by
  rw [← D.covers] at hp
  simpa using hp

def badSet (D : Dissection N) : Set Plane := ⋃ i, frontier (D.tile i).carrier

theorem volume_badSet (D : Dissection N) : MeasureTheory.volume D.badSet = 0 :=
  (MeasureTheory.measure_iUnion_null_iff).mpr (fun i => (D.tile i).volume_frontier)

theorem tile_unique_of_not_mem_badSet (D : Dissection N) {p : Plane} (hbad : p ∉ D.badSet)
    {i j : Fin N} (hi : p ∈ (D.tile i).carrier) (hj : p ∈ (D.tile j).carrier) : i = j := by
  by_contra hij
  have hfi : p ∉ frontier (D.tile i).carrier := fun h => hbad (Set.mem_iUnion.mpr ⟨i, h⟩)
  have hfj : p ∉ frontier (D.tile j).carrier := fun h => hbad (Set.mem_iUnion.mpr ⟨j, h⟩)
  have hii : p ∈ interior (D.tile i).carrier := by
    by_contra hnot
    exact hfi ⟨subset_closure hi, hnot⟩
  have hjj : p ∈ interior (D.tile j).carrier := by
    by_contra hnot
    exact hfj ⟨subset_closure hj, hnot⟩
  exact Set.disjoint_left.mp (D.interiors_disjoint hij) hii hjj

noncomputable def tileAt (D : Dissection N) {p : Plane} (hp : p ∈ D.target.carrier) : Fin N :=
  (D.exists_tile_mem hp).choose

theorem tileAt_mem (D : Dissection N) {p : Plane} (hp : p ∈ D.target.carrier) :
    p ∈ (D.tile (D.tileAt hp)).carrier :=
  (D.exists_tile_mem hp).choose_spec

theorem tileAt_eq_of_mem (D : Dissection N) {p : Plane} (hp : p ∈ D.target.carrier)
    (hbad : p ∉ D.badSet) {i : Fin N} (hi : p ∈ (D.tile i).carrier) : D.tileAt hp = i :=
  D.tile_unique_of_not_mem_badSet hbad (D.tileAt_mem hp) hi

theorem tileAt_congr (D : Dissection N) {p : Plane} (hp hp' : p ∈ D.target.carrier)
    (hbad : p ∉ D.badSet) : D.tileAt hp = D.tileAt hp' :=
  D.tileAt_eq_of_mem hp hbad (D.tileAt_mem hp')

theorem target_vertex_not_interior (T : Erdos634.Geometry.Tri) (k : Fin 3) :
    T.pts k ∉ interior T.carrier := by
  rw [T.mem_interior_iff_coord_pos]
  push_neg
  refine ⟨k + 1, ?_⟩
  have hne : (k + 1 : Fin 3) ≠ k := by
    have h : ∀ x : Fin 3, x + 1 ≠ x := by decide
    exact h k
  have hz : T.basis.coord (k + 1) (T.pts k) = 0 := by
    have h := T.basis.coord_apply (k + 1) k
    simp only [if_neg hne] at h
    exact h
  rw [hz]

theorem target_vertex_not_interior_tile (D : Dissection N) (k : Fin 3) (i : Fin N) :
    D.target.pts k ∉ interior (D.tile i).carrier := by
  intro h
  exact target_vertex_not_interior D.target k (Erdos634.BaseSelection.tile_interior_subset D i h)

theorem target_vertex_mem_badSet (D : Dissection N) (k : Fin 3) :
    D.target.pts k ∈ D.badSet := by
  have hk : D.target.pts k ∈ D.target.carrier :=
    subset_convexHull ℝ _ (Set.mem_range_self k)
  obtain ⟨i, hi⟩ := D.exists_tile_mem hk
  exact Set.mem_iUnion.mpr ⟨i, subset_closure hi, D.target_vertex_not_interior_tile k i⟩

theorem localAngle_ne_two_pi_of_not_mem_interior {T : Erdos634.Geometry.Tri} {p : Plane}
    (hp : p ∉ interior T.carrier) : T.localAngle p ≠ 2 * Real.pi := by
  classical
  intro h2
  rw [Erdos634.Geometry.Tri.localAngle] at h2
  split at h2
  · rename_i hv
    have hle := EuclideanGeometry.angle_le_pi ((T.pts (hv.choose + 1)))
      (T.pts hv.choose) (T.pts (hv.choose + 2))
    have hpi := Real.pi_pos
    rw [Erdos634.Geometry.cornerAngle] at h2
    rw [h2] at hle; linarith
  · split at h2
    · rename_i hall
      exact hp (T.mem_interior_iff_coord_pos p |>.mpr hall)
    · split at h2 <;> [skip; skip] <;>
        first
          | (exfalso; have := Real.pi_pos; linarith)
          | (exfalso; have := Real.pi_pos; linarith)

theorem exists_corner_tile (D : Dissection N) (k : Fin 3) :
    ∃ i : Fin N, D.target.pts k ∈ (D.tile i).carrier ∧
      (D.tile i).localAngle (D.target.pts k) ≠ 0 ∧
      (D.tile i).localAngle (D.target.pts k) ≠ 2 * Real.pi := by
  have hk : D.target.pts k ∈ D.target.carrier :=
    subset_convexHull ℝ _ (Set.mem_range_self k)
  obtain ⟨i, hi⟩ := D.exists_tile_mem hk
  exact ⟨i, hi, Erdos634.MarchFlank.localAngle_ne_zero_of_mem _ hi,
    localAngle_ne_two_pi_of_not_mem_interior (D.target_vertex_not_interior_tile k i)⟩

theorem tile_angle_dichotomy_at_vertex (D : Dissection N) (k : Fin 3) {i : Fin N}
    (hi : D.target.pts k ∈ (D.tile i).carrier) :
    (∃ j : Fin 3, D.target.pts k = (D.tile i).pts j ∧
        (D.tile i).localAngle (D.target.pts k)
          = cornerAngle ((D.tile i).pts (j + 1)) ((D.tile i).pts j) ((D.tile i).pts (j + 2))) ∨
    (D.tile i).localAngle (D.target.pts k) = Real.pi := by
  rcases Erdos634.PinPlumbing.localAngle_cases (D.tile i) (D.target.pts k) with
    hvertex | h2pi | hpi | h0
  · exact Or.inl hvertex
  · exact absurd h2pi (localAngle_ne_two_pi_of_not_mem_interior (D.target_vertex_not_interior_tile k i))
  · exact Or.inr hpi
  · exact absurd h0 (Erdos634.MarchFlank.localAngle_ne_zero_of_mem _ hi)

open Erdos634.TilePlacement in

theorem congruentDissection_localAngle_mem (D : CongruentDissection N) (α β γ : ℝ)
    (hα : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (k : Fin 3) (i : Fin N) :
    (D.tile i).localAngle (D.target.pts k) ∈ ({α, β, γ, Real.pi, 0} : Finset ℝ) := by
  classical
  by_cases hi : D.target.pts k ∈ (D.tile i).carrier
  · rcases D.toDissection.tile_angle_dichotomy_at_vertex k hi with ⟨j, hjp, hjeq⟩ | hpi
    · obtain ⟨m, hm⟩ := congruent_corner_angles (D.tiles_congruent i).symm j
      rw [hjeq, hm]
      have hcases : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hcases with rfl | rfl | rfl
      · left; rw [← hα]; congr 1
      · right; left; rw [← hβ]; congr 1
      · right; right; left; rw [← hγ]; congr 1
    · simp [hpi]
  · 
    have h0 : (D.tile i).localAngle (D.target.pts k) = 0 := by
      classical
      rw [Erdos634.Geometry.Tri.localAngle]
      split
      · rename_i hv
        have hvmem : (D.target.pts k) ∈ Set.range (D.tile i).pts := ⟨hv.choose, hv.choose_spec.symm⟩
        exact absurd (subset_convexHull ℝ _ hvmem) hi
      · split
        · rename_i hall
          have hint : D.target.pts k ∈ interior (D.tile i).carrier :=
            (D.tile i).mem_interior_iff_coord_pos _ |>.mpr hall
          exact absurd (interior_subset hint) hi
        · split
          · rename_i hedge
            obtain ⟨kk, hkk1, hkk2⟩ := hedge
            have hmem : D.target.pts k ∈ (D.tile i).carrier := by
              rw [(D.tile i).carrier_eq_nonneg_coord]
              intro j
              rcases eq_or_ne j kk with rfl | hne
              · exact hkk1.ge
              · exact (hkk2 j hne).le
            exact absurd hmem hi
          · rfl
    simp [h0]

open Erdos634.TilePlacement in

theorem congruentDissection_base_corner_counts (D : CongruentDissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (k : Fin 3)
    (hcorner : cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) = β) :
    ({i | (D.tile i).localAngle (D.target.pts k) = α} : Finset (Fin N)).card = 0 ∧
    ({i | (D.tile i).localAngle (D.target.pts k) = β} : Finset (Fin N)).card = 1 ∧
    ({i | (D.tile i).localAngle (D.target.pts k) = γ} : Finset (Fin N)).card = 0 ∧
    ({i | (D.tile i).localAngle (D.target.pts k) = Real.pi} : Finset (Fin N)).card = 0 :=
  base_corner_counts D.toDissection α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0 hγdef hrel hirr k
    (fun i => congruentDissection_localAngle_mem D α β γ hα' hβ' hγ' k i) hcorner

open Erdos634.TilePlacement in

theorem congruentDissection_apex_counts (D : CongruentDissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (k : Fin 3)
    (hcorner : cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2))
      = 3 * α) :
    ({i | (D.tile i).localAngle (D.target.pts k) = α} : Finset (Fin N)).card = 3 ∧
    ({i | (D.tile i).localAngle (D.target.pts k) = β} : Finset (Fin N)).card = 0 ∧
    ({i | (D.tile i).localAngle (D.target.pts k) = γ} : Finset (Fin N)).card = 0 ∧
    ({i | (D.tile i).localAngle (D.target.pts k) = Real.pi} : Finset (Fin N)).card = 0 := by
  classical
  have hvals : ∀ i, (D.tile i).localAngle (D.target.pts k) ∈ ({α, β, γ, Real.pi, 0} : Finset ℝ) :=
    fun i => congruentDissection_localAngle_mem D α β γ hα' hβ' hγ' k i
  have h := corner_multiplicities D.toDissection α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0 k
    hvals
  rw [hcorner] at h
  exact apex_counts hγdef hrel hirr _ _ _ _ h

open Erdos634.TilePlacement in

theorem congruentDissection_base_corner_tile_unique (D : CongruentDissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (k : Fin 3)
    (hcorner : cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) = β) :
    ∃! i : Fin N, D.target.pts k ∈ (D.tile i).carrier := by
  classical
  have hvals : ∀ i, (D.tile i).localAngle (D.target.pts k) ∈ ({α, β, γ, Real.pi, 0} : Finset ℝ) :=
    fun i => congruentDissection_localAngle_mem D α β γ hα' hβ' hγ' k i
  obtain ⟨hαc, hβc, hγc, hπc⟩ :=
    congruentDissection_base_corner_counts D α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0
      hγdef hrel hirr hα' hβ' hγ' k hcorner
  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hβc
  have hnotv : ∀ (v : ℝ) (i : Fin N),
      ({j : Fin N | (D.tile j).localAngle (D.target.pts k) = v} : Finset (Fin N)).card = 0 →
      (D.tile i).localAngle (D.target.pts k) ≠ v := by
    intro v i hv heq
    have hmem : i ∈ ({j : Fin N | (D.tile j).localAngle (D.target.pts k) = v} : Finset (Fin N)) := by
      simpa using heq
    rw [Finset.card_eq_zero.mp hv] at hmem
    exact absurd hmem (Finset.notMem_empty i)
  have heq_of_ne : ∀ i : Fin N, (D.tile i).localAngle (D.target.pts k) ≠ 0 → i = i0 := by
    intro i hine
    have hv := hvals i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    have hbeta : (D.tile i).localAngle (D.target.pts k) = β := by
      rcases hv with h | h | h | h | h
      · exact absurd h (hnotv α i hαc)
      · exact h
      · exact absurd h (hnotv γ i hγc)
      · exact absurd h (hnotv Real.pi i hπc)
      · exact absurd h hine
    have hmem : i ∈ ({j : Fin N | (D.tile j).localAngle (D.target.pts k) = β} : Finset (Fin N)) := by
      simpa using hbeta
    rw [hi0] at hmem
    simpa using hmem
  refine ⟨i0, ?_, fun j hj => heq_of_ne j (Erdos634.MarchFlank.localAngle_ne_zero_of_mem _ hj)⟩
  obtain ⟨w, hw⟩ := D.toDissection.exists_tile_mem
    (subset_convexHull ℝ _ (Set.mem_range_self k) : D.target.pts k ∈ D.target.carrier)
  rw [← heq_of_ne w (Erdos634.MarchFlank.localAngle_ne_zero_of_mem _ hw)]
  exact hw

open Erdos634.TilePlacement in

theorem congruentDissection_base_corner_tile_vertex (D : CongruentDissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0) (hβ2π : β ≠ 2 * Real.pi)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (k : Fin 3)
    (hcorner : cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) = β) :
    ∃ i : Fin N, ∃ j : Fin 3, D.target.pts k = (D.tile i).pts j
      ∧ (D.tile i).localAngle (D.target.pts k) = β
      ∧ ∀ i' : Fin N, D.target.pts k ∈ (D.tile i').carrier → i' = i := by
  classical
  obtain ⟨i0, hi0mem, hi0uniq⟩ :=
    congruentDissection_base_corner_tile_unique D α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0
      hγdef hrel hirr hα' hβ' hγ' k hcorner
  have hvals : ∀ i, (D.tile i).localAngle (D.target.pts k) ∈ ({α, β, γ, Real.pi, 0} : Finset ℝ) :=
    fun i => congruentDissection_localAngle_mem D α β γ hα' hβ' hγ' k i
  obtain ⟨hαc, hβc, hγc, hπc⟩ :=
    congruentDissection_base_corner_counts D α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0
      hγdef hrel hirr hα' hβ' hγ' k hcorner
  have hangle : (D.tile i0).localAngle (D.target.pts k) = β := by
    have hv := hvals i0
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    have hnotv : ∀ (v : ℝ),
        ({j : Fin N | (D.tile j).localAngle (D.target.pts k) = v} : Finset (Fin N)).card = 0 →
        (D.tile i0).localAngle (D.target.pts k) ≠ v := by
      intro v hv0 heq
      have hmem : i0 ∈ ({j : Fin N | (D.tile j).localAngle (D.target.pts k) = v} :
          Finset (Fin N)) := by simpa using heq
      rw [Finset.card_eq_zero.mp hv0] at hmem
      exact absurd hmem (Finset.notMem_empty i0)
    rcases hv with h | h | h | h | h
    · exact absurd h (hnotv α hαc)
    · exact h
    · exact absurd h (hnotv γ hγc)
    · exact absurd h (hnotv Real.pi hπc)
    · exact absurd h (Erdos634.MarchFlank.localAngle_ne_zero_of_mem _ hi0mem)
  have hisvertex : ∃ j, D.target.pts k = (D.tile i0).pts j := by
    classical
    by_contra hcon
    push_neg at hcon
    rw [Erdos634.Geometry.Tri.localAngle] at hangle
    simp only [hcon, exists_false, dif_neg, not_false_eq_true] at hangle
    split at hangle
    · exact hβ2π hangle.symm
    · split at hangle
      · exact hβπ hangle.symm
      · exact hβ0 hangle.symm
  obtain ⟨j, hj⟩ := hisvertex
  exact ⟨i0, j, hj, hangle, hi0uniq⟩

open Erdos634.TilePlacement Erdos634.WallEndpoints Erdos634.BaseChain Erdos634.Placement in

theorem congruentDissection_endpoints_of_chain (D : CongruentDissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (kbase kapex : Fin 3) (dir : Plane →ₗ[ℝ] ℝ)
    (hcornerbase : cornerAngle (D.target.pts (kbase + 1)) (D.target.pts kbase)
      (D.target.pts (kbase + 2)) = β)
    (hcornerapex : cornerAngle (D.target.pts (kapex + 1)) (D.target.pts kapex)
      (D.target.pts (kapex + 2)) = 3 * α)
    (E : ℕ → Fin N × Fin 3) (n : ℕ)
    (hwest : edgeWest D.toDissection dir (E 0) = D.target.pts kbase)
    (heast : edgeEast D.toDissection dir (E (n - 1)) = D.target.pts kapex) :
    (D.tile (E 0).1).localAngle (D.target.pts kbase) = β ∧
      (D.tile (E (n - 1)).1).localAngle (D.target.pts kapex) = α := by
  refine ⟨?_, ?_⟩
  · 
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, D.target.pts kbase = (D.tile (E 0).1).pts j := by
      unfold edgeWest at hwest
      split at hwest
      · exact ⟨(E 0).2, hwest.symm⟩
      · exact ⟨(E 0).2 + 1, hwest.symm⟩
    have hval : (D.tile (E 0).1).localAngle (D.target.pts kbase)
        = cornerAngle ((D.tile (E 0).1).pts (j + 1)) ((D.tile (E 0).1).pts j)
          ((D.tile (E 0).1).pts (j + 2)) := by
      rw [hj, Tri.localAngle_vertex]
    obtain ⟨m, hm⟩ := congruent_corner_angles (D.tiles_congruent (E 0).1).symm j
    rw [hval, hm]
    
    have h := congruentDissection_base_corner_counts D α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0
      hγπ hγ0 hπ0 hγdef hrel hirr hα' hβ' hγ' kbase hcornerbase
    have hcard : ({i | (D.tile i).localAngle (D.target.pts kbase)
        = cornerAngle (D.model.pts (m + 1)) (D.model.pts m) (D.model.pts (m + 2))} :
        Finset (Fin N)).card ≠ 0 := by
      refine Finset.card_ne_zero_of_mem (a := (E 0).1) ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      rw [hval, hm]
    fin_cases m
    · exact absurd (show cornerAngle (D.model.pts (0 + 1)) (D.model.pts 0)
        (D.model.pts (0 + 2)) = α from hα') (fun heq => hcard (heq ▸ h.1))
    · exact hβ'
    · exact absurd (show cornerAngle (D.model.pts (2 + 1)) (D.model.pts 2)
        (D.model.pts (2 + 2)) = γ from hγ') (fun heq => hcard (heq ▸ h.2.2.1))
  · 
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, D.target.pts kapex = (D.tile (E (n - 1)).1).pts j := by
      unfold edgeEast at heast
      split at heast
      · exact ⟨(E (n - 1)).2 + 1, heast.symm⟩
      · exact ⟨(E (n - 1)).2, heast.symm⟩
    have hval : (D.tile (E (n - 1)).1).localAngle (D.target.pts kapex)
        = cornerAngle ((D.tile (E (n - 1)).1).pts (j + 1)) ((D.tile (E (n - 1)).1).pts j)
          ((D.tile (E (n - 1)).1).pts (j + 2)) := by
      rw [hj, Tri.localAngle_vertex]
    obtain ⟨m, hm⟩ := congruent_corner_angles (D.tiles_congruent (E (n - 1)).1).symm j
    rw [hval, hm]
    have h := congruentDissection_apex_counts D α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0
      hγπ hγ0 hπ0 hγdef hrel hirr hα' hβ' hγ' kapex hcornerapex
    have hcard : ({i | (D.tile i).localAngle (D.target.pts kapex)
        = cornerAngle (D.model.pts (m + 1)) (D.model.pts m) (D.model.pts (m + 2))} :
        Finset (Fin N)).card ≠ 0 := by
      refine Finset.card_ne_zero_of_mem (a := (E (n - 1)).1) ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      rw [hval, hm]
    fin_cases m
    · exact hα'
    · exact absurd (show cornerAngle (D.model.pts (1 + 1)) (D.model.pts 1)
        (D.model.pts (1 + 2)) = β from hβ') (fun heq => hcard (heq ▸ h.2.1))
    · exact absurd (show cornerAngle (D.model.pts (2 + 1)) (D.model.pts 2)
        (D.model.pts (2 + 2)) = γ from hγ') (fun heq => hcard (heq ▸ h.2.2.1))

open Erdos634.TilePlacement Erdos634.WallEndpoints Erdos634.BaseChain Erdos634.Placement in

theorem congruentDissection_endpoints (hN : 0 < N) (D : CongruentDissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (kbase kapex : Fin 3) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ) (dir : Plane →ₗ[ℝ] ℝ)
    (hker : ∀ v : Plane, g.linear v = 0 → dir v = 0 → v = 0)
    (hwall : ∀ y ∈ D.target.carrier, g y ≤ c)
    (hab : D.target.pts kbase ≠ D.target.pts kapex)
    (hdirab : dir (D.target.pts kbase) ≤ dir (D.target.pts kapex))
    (hbase : segment ℝ (D.target.pts kbase) (D.target.pts kapex) ⊆ frontier D.target.carrier)
    (hline : ∀ y ∈ segment ℝ (D.target.pts kbase) (D.target.pts kapex), g y = c)
    (hface : ∀ y ∈ D.target.carrier, g y = c →
      y ∈ segment ℝ (D.target.pts kbase) (D.target.pts kapex))
    (hthird : ∀ p ∈ wallList D.toDissection g c, g ((D.tile p.1).pts (p.2 + 2)) < c)
    (hcornerbase : cornerAngle (D.target.pts (kbase + 1)) (D.target.pts kbase)
      (D.target.pts (kbase + 2)) = β)
    (hcornerapex : cornerAngle (D.target.pts (kapex + 1)) (D.target.pts kapex)
      (D.target.pts (kapex + 2)) = 3 * α) :
    ∃ E : ℕ → Fin N × Fin 3, ∃ n : ℕ, n = (wallList D.toDissection g c).length ∧ 0 < n ∧
      
      
      (∀ m, m < n → E m ∈ wallList D.toDissection g c) ∧
      (∀ m1 m2, m1 < n → m2 < n → E m1 = E m2 → m1 = m2) ∧
      (∀ x ∈ wallList D.toDissection g c, ∃ i < n, E i = x) ∧
      edgeWest D.toDissection dir (E 0) = D.target.pts kbase ∧
      edgeEast D.toDissection dir (E (n - 1)) = D.target.pts kapex ∧
      (D.tile (E 0).1).localAngle (D.target.pts kbase) = β ∧
      (D.tile (E (n - 1)).1).localAngle (D.target.pts kapex) = α := by
  obtain ⟨E, n, hneq, hn0, hwest, heast, hinternal, hmem, hEinj, -, -, -, hsurj⟩ :=
    chain_endpoints hN D.toDissection g c dir hker hwall (D.target.pts kbase)
      (D.target.pts kapex) hab hdirab hbase hline hface hthird
  exact ⟨E, n, hneq, hn0, hmem, hEinj, hsurj, hwest, heast,
    congruentDissection_endpoints_of_chain D α β γ hαβ hαγ hαπ hα0 hβγ hβπ
    hβ0 hγπ hγ0 hπ0 hγdef hrel hirr hα' hβ' hγ' kbase kapex dir hcornerbase hcornerapex E n
    hwest heast⟩

open Erdos634.TilePlacement Erdos634.VertexFigureReal in

theorem congruentDissection_hcorners (D : CongruentDissection N) (α β γ : ℝ)
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ) :
    ∀ (i : Fin N) (j : Fin 3),
      cornerAngle ((D.tile i).pts (j + 1)) ((D.tile i).pts j) ((D.tile i).pts (j + 2))
        ∈ ({α, β, γ} : Finset ℝ) := by
  intro i j
  obtain ⟨m, hm⟩ := congruent_corner_angles (D.tiles_congruent i).symm j
  rw [hm]
  fin_cases m
  · simp [hα']
  · simp [hβ']
  · simp [hγ']

open Erdos634.TilePlacement Erdos634.VertexFigureReal in

theorem congruentDissection_no_double_gamma (D : CongruentDissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    {v : Plane} (hv : v ∈ frontier D.target.carrier) (hnv : v ∉ Set.range D.target.pts)
    (i1 i2 : Fin N) (hi12 : i1 ≠ i2)
    (h1 : (D.tile i1).localAngle v = γ) (h2 : (D.tile i2).localAngle v = γ) : False := by
  classical
  have hcorners := congruentDissection_hcorners D α β γ hα' hβ' hγ'
  have hvals : ∀ i, (D.tile i).localAngle v ∈ ({α, β, γ, Real.pi, 0} : Finset ℝ) :=
    fun i => localAngle_mem D.toDissection α β γ hv hnv hcorners i
  obtain ⟨-, -, hcardγ, -⟩ :=
    gamma_boundary_figure_real D.toDissection hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0
      hγdef hrel hirr hv hnv hvals i1 h1
  have hmem1 : i1 ∈ ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]; exact h1
  have hmem2 : i2 ∈ ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]; exact h2
  have hcard2 : 2 ≤ ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card :=
    Finset.one_lt_card.mpr ⟨i1, hmem1, i2, hmem2, hi12⟩
  omega

open Erdos634.VertexFigureReal in

theorem congruentDissection_localAngle_mem_boundary (D : CongruentDissection N) (α β γ : ℝ)
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    {v : Plane} (hv : v ∈ frontier D.target.carrier) (hnv : v ∉ Set.range D.target.pts)
    (i : Fin N) : (D.tile i).localAngle v ∈ ({α, β, γ, Real.pi, 0} : Finset ℝ) :=
  localAngle_mem D.toDissection α β γ hv hnv (congruentDissection_hcorners D α β γ hα' hβ' hγ') i

open Erdos634.VertexFigureReal in

theorem congruentDissection_boundary_figure_cases (D : CongruentDissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    {v : Plane} (hv : v ∈ frontier D.target.carrier) (hnv : v ∉ Set.range D.target.pts) :
    (({i | (D.tile i).localAngle v = Real.pi} : Finset (Fin N)).card = 1 ∧
      ({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 0 ∧
      ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 0 ∧
      ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 0) ∨
    (({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 3 ∧
      ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 2 ∧
      ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 0) ∨
    (({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 1 ∧
      ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 1 ∧
      ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 1) := by
  classical
  have hvals := congruentDissection_localAngle_mem_boundary D α β γ hα' hβ' hγ' hv hnv
  have hsum := boundary_multiplicities_cards D.toDissection α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0
    hγπ hγ0 hπ0 hv hnv hvals
  rcases boundary_figure_cases hγdef hrel hirr _ _ _ _ hsum with
    ⟨hs, hp, hq, hr⟩ | ⟨hs, hcase⟩
  · exact Or.inl ⟨hs, hp, hq, hr⟩
  · rcases hcase with ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩
    · exact Or.inr (Or.inl ⟨hp, hq, hr⟩)
    · exact Or.inr (Or.inr ⟨hp, hq, hr⟩)

theorem congruentDissection_boundary_figure_cases_at_vertex (D : CongruentDissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    {v : Plane} (hv : v ∈ frontier D.target.carrier) (hnv : v ∉ Set.range D.target.pts)
    (i0 : Fin N) (hi0 : (D.tile i0).localAngle v = α ∨ (D.tile i0).localAngle v = β
      ∨ (D.tile i0).localAngle v = γ) :
    (({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 3 ∧
      ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 2 ∧
      ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 0) ∨
    (({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 1 ∧
      ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 1 ∧
      ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 1) := by
  classical
  rcases congruentDissection_boundary_figure_cases D α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0
    hπ0 hγdef hrel hirr hα' hβ' hγ' hv hnv with ⟨hπ1, hαc, hβc, hγc⟩ | h | h
  · exfalso
    rcases hi0 with h | h | h
    · have hmem : i0 ∈ ({i | (D.tile i).localAngle v = α} : Finset (Fin N)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]; exact h
      simp [Finset.card_eq_zero.mp hαc] at hmem
    · have hmem : i0 ∈ ({i | (D.tile i).localAngle v = β} : Finset (Fin N)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]; exact h
      simp [Finset.card_eq_zero.mp hβc] at hmem
    · have hmem : i0 ∈ ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]; exact h
      simp [Finset.card_eq_zero.mp hγc] at hmem
  · exact Or.inl h
  · exact Or.inr h

end Erdos634.Geometry.Dissection
end PackMod_25_01

section PackMod_25_02
open scoped Classical

namespace Erdos634.Geometry

variable {N : ℕ}

theorem Row4.coeff_split {α : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) {x y : ℤ}
    (h : (x : ℝ) * Real.pi + (y : ℝ) * α = 0) : x = 0 ∧ y = 0 := by
  by_cases hy : y = 0
  · subst hy
    have h' : (x : ℝ) * Real.pi = 0 := by simpa using h
    have hx : (x : ℝ) = 0 := (mul_eq_zero.mp h').resolve_right Real.pi_ne_zero
    exact ⟨by exact_mod_cast hx, rfl⟩
  · exfalso
    apply hα
    have hy' : (y : ℝ) ≠ 0 := by exact_mod_cast hy
    refine ⟨-x / y, ?_⟩
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff hy']
    linarith

theorem Row4.fig_arith {α : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) {P Q R S T : ℕ} {j k : ℤ}
    (h : (P : ℝ) * α + (Q : ℝ) * (Real.pi - 3 * α) + (R : ℝ) * (2 * α) + (S : ℝ) * Real.pi
      + (T : ℝ) * (2 * Real.pi) = (j : ℝ) * Real.pi + (k : ℝ) * α) :
    (Q : ℤ) + S + 2 * T = j ∧ (P : ℤ) - 3 * Q + 2 * R = k := by
  have := Row4.coeff_split hα (x := (Q : ℤ) + S + 2 * T - j) (y := (P : ℤ) - 3 * Q + 2 * R - k)
    (by push_cast; linear_combination h)
  omega

theorem Row4.tile_angle_mem (D : CongruentDissection N) {α a b c : ℝ}
    (h : D.model.TwoAlphaData α a b c) (i : Fin N) (j : Fin 3) :
    (D.tile i).angleAt j = α ∨ (D.tile i).angleAt j = Real.pi - 3 * α ∨
      (D.tile i).angleAt j = 2 * α := by
  obtain ⟨σ', hσ'⟩ := (D.tiles_congruent i).exists_perm
  obtain ⟨σ, h0, -, h1, -, h2, -⟩ := h
  rw [(hσ' j).1]
  obtain ⟨m, hm⟩ := σ.surjective (σ' j)
  rw [← hm]
  have hm3 : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp
  rcases hm3 with rfl | rfl | rfl
  · exact Or.inl h0
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h2)

theorem Row4.localAngle_mem (D : CongruentDissection N) {α a b c : ℝ}
    (h : D.model.TwoAlphaData α a b c) (v : Plane) (i : Fin N) :
    (D.tile i).localAngle v
      ∈ ({α, Real.pi - 3 * α, 2 * α, Real.pi, 2 * Real.pi, 0} : Finset ℝ) := by
  rcases Erdos634.PinPlumbing.localAngle_cases (D.tile i) v with ⟨j, -, hval⟩ | h2 | h1 | h0
  · rw [hval]
    show (D.tile i).angleAt j ∈ _
    rcases Row4.tile_angle_mem D h i j with e | e | e <;> rw [e] <;> simp
  · rw [h2]; simp
  · rw [h1]; simp
  · rw [h0]; simp

theorem Row4.count_eq (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.TwoAlphaData α a b c)
    (hα0 : 0 < α) (hα3 : α < Real.pi / 3) (v : Plane) :
    D.target.localAngle v
      = (({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card : ℝ) * α
        + (({i | (D.tile i).localAngle v = Real.pi - 3 * α} : Finset (Fin N)).card : ℝ)
          * (Real.pi - 3 * α)
        + (({i | (D.tile i).localAngle v = 2 * α} : Finset (Fin N)).card : ℝ) * (2 * α)
        + (({i | (D.tile i).localAngle v = Real.pi} : Finset (Fin N)).card : ℝ) * Real.pi
        + (({i | (D.tile i).localAngle v = 2 * Real.pi} : Finset (Fin N)).card : ℝ)
          * (2 * Real.pi) := by
  have hπ := Real.pi_pos
  have d1 : α ≠ Real.pi - 3 * α := fun e => hα ⟨1 / 4, by push_cast; linarith⟩
  have d6 : Real.pi - 3 * α ≠ 2 * α := fun e => hα ⟨1 / 5, by push_cast; linarith⟩
  have hsum := D.toDissection.sum_localAngle_eq v
  rw [Erdos634.VertexFigureReal.sum_by_value _ _ (Row4.localAngle_mem D h v)] at hsum
  rw [Finset.sum_insert (by simp [d1, (by linarith : α ≠ 2 * α), (by linarith : α ≠ Real.pi),
      (by linarith : α ≠ 2 * Real.pi), (by linarith : α ≠ 0)]),
    Finset.sum_insert (by simp [d6, (by linarith : Real.pi - 3 * α ≠ Real.pi),
      (by linarith : Real.pi - 3 * α ≠ 2 * Real.pi), (by linarith : Real.pi - 3 * α ≠ 0)]),
    Finset.sum_insert (by simp [(by linarith : 2 * α ≠ Real.pi), (by linarith : 2 * α ≠ 2 * Real.pi),
      (by linarith : 2 * α ≠ 0)]),
    Finset.sum_insert (by simp [(by linarith : Real.pi ≠ 2 * Real.pi), Real.pi_ne_zero]),
    Finset.sum_insert (by simp [Real.pi_ne_zero]), Finset.sum_singleton] at hsum
  linarith

theorem Row4.corner_A (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.TwoAlphaData α a b c)
    (hα0 : 0 < α) (hα3 : α < Real.pi / 3) {k : Fin 3} (hk : D.target.angleAt k = α) (i : Fin N) :
    (D.tile i).localAngle (D.target.pts k) ≠ Real.pi - 3 * α ∧
      (D.tile i).localAngle (D.target.pts k) ≠ 2 * α := by
  have hc := Row4.count_eq D hα h hα0 hα3 (D.target.pts k)
  rw [D.target.localAngle_vertex k] at hc
  change D.target.angleAt k = _ at hc
  rw [hk] at hc
  set P := ({i | (D.tile i).localAngle (D.target.pts k) = α} : Finset (Fin N)).card
  set Q := ({i | (D.tile i).localAngle (D.target.pts k) = Real.pi - 3 * α} : Finset (Fin N)).card
  set R := ({i | (D.tile i).localAngle (D.target.pts k) = 2 * α} : Finset (Fin N)).card
  set S := ({i | (D.tile i).localAngle (D.target.pts k) = Real.pi} : Finset (Fin N)).card
  set T := ({i | (D.tile i).localAngle (D.target.pts k) = 2 * Real.pi} : Finset (Fin N)).card
  obtain ⟨h1, h2⟩ := Row4.fig_arith hα (P := P) (Q := Q) (R := R) (S := S) (T := T) (j := 0) (k := 1)
    (by push_cast; linear_combination -hc)
  have hQ : Q = 0 := by omega
  have hR : R = 0 := by omega
  constructor
  · intro e
    have : i ∈ ({i | (D.tile i).localAngle (D.target.pts k) = Real.pi - 3 * α} : Finset (Fin N)) := by
      simp [e]
    rw [Finset.card_eq_zero.mp hQ] at this; simp at this
  · intro e
    have : i ∈ ({i | (D.tile i).localAngle (D.target.pts k) = 2 * α} : Finset (Fin N)) := by
      simp [e]
    rw [Finset.card_eq_zero.mp hR] at this; simp at this

theorem Row4.corner_B (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.TwoAlphaData α a b c)
    (hα0 : 0 < α) (hα3 : α < Real.pi / 3) {k : Fin 3}
    (hk : D.target.angleAt k = Real.pi - 2 * α) :
    (∀ i, (D.tile i).localAngle (D.target.pts k) ≠ 2 * α) ∧
      ∀ i j, (D.tile i).localAngle (D.target.pts k) = Real.pi - 3 * α →
        (D.tile j).localAngle (D.target.pts k) = Real.pi - 3 * α → i = j := by
  have hc := Row4.count_eq D hα h hα0 hα3 (D.target.pts k)
  rw [D.target.localAngle_vertex k] at hc
  change D.target.angleAt k = _ at hc
  rw [hk] at hc
  set P := ({i | (D.tile i).localAngle (D.target.pts k) = α} : Finset (Fin N)).card
  set Q := ({i | (D.tile i).localAngle (D.target.pts k) = Real.pi - 3 * α} : Finset (Fin N)).card
    with hQdef
  set R := ({i | (D.tile i).localAngle (D.target.pts k) = 2 * α} : Finset (Fin N)).card with hRdef
  set S := ({i | (D.tile i).localAngle (D.target.pts k) = Real.pi} : Finset (Fin N)).card
  set T := ({i | (D.tile i).localAngle (D.target.pts k) = 2 * Real.pi} : Finset (Fin N)).card
  obtain ⟨h1, h2⟩ := Row4.fig_arith hα (P := P) (Q := Q) (R := R) (S := S) (T := T) (j := 1)
    (k := -2) (by push_cast; linear_combination -hc)
  have hQ : Q ≤ 1 := by omega
  have hR : R = 0 := by omega
  constructor
  · intro i e
    have : i ∈ ({i | (D.tile i).localAngle (D.target.pts k) = 2 * α} : Finset (Fin N)) := by
      simp [e]
    rw [Finset.card_eq_zero.mp hR] at this; simp at this
  · intro i j ei ej
    have hi : i ∈ ({i | (D.tile i).localAngle (D.target.pts k) = Real.pi - 3 * α} : Finset (Fin N)) := by
      simp [ei]
    have hj : j ∈ ({i | (D.tile i).localAngle (D.target.pts k) = Real.pi - 3 * α} : Finset (Fin N)) := by
      simp [ej]
    exact Finset.card_le_one.mp hQ i hi j hj

theorem Row4.model_sides (D : CongruentDissection N) {α a b c : ℝ}
    (h : D.model.TwoAlphaData α a b c) :
    0 < α ∧ α < Real.pi / 3 ∧ 0 < a ∧ c = 2 * Real.cos α * a ∧
      b = (4 * Real.cos α ^ 2 - 1) * a := by
  obtain ⟨σ, h0, o0, h1, o1, h2, o2⟩ := h
  have hαpos : 0 < α := h0 ▸ D.model.angleAt_pos' (σ 0)
  have hβpos : 0 < Real.pi - 3 * α := h1 ▸ D.model.angleAt_pos' (σ 1)
  have hπ := Real.pi_pos
  have hsα : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hαpos (by linarith)
  have hs3 : Real.sin (Real.pi - 3 * α) = Real.sin α * (4 * Real.cos α ^ 2 - 1) := by
    rw [Real.sin_pi_sub, Real.sin_three_mul]
    have p := Real.sin_sq_add_cos_sq α
    linear_combination (-4 * Real.sin α) * p
  have ls1 := D.model.lawSin (σ 0) (σ 2)
  have ls2 := D.model.lawSin (σ 0) (σ 1)
  rw [h0, o2, h2, o0, Real.sin_two_mul] at ls1
  rw [h0, o1, h1, o0, hs3] at ls2
  refine ⟨hαpos, by linarith, o0 ▸ D.model.oppLen_pos (σ 0), ?_, ?_⟩
  · exact mul_left_cancel₀ hsα.ne' (by linear_combination ls1)
  · exact mul_left_cancel₀ hsα.ne' (by linear_combination ls2)

theorem Row4.scalene (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.TwoAlphaData α a b c) :
    a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  obtain ⟨hα0, hα3, ha, hc, hb⟩ := Row4.model_sides D h
  have hπ := Real.pi_pos
  have hκ1 : 1 / 2 < Real.cos α := by
    rw [← Real.cos_pi_div_three]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hα0.le (by linarith) (by linarith)
  have hmem : α ∈ Set.Icc 0 Real.pi := ⟨hα0.le, by linarith⟩
  refine ⟨fun hab => ?_, fun hac => ?_, fun hbc => ?_⟩
  · 
    have e : a * (2 * (Real.cos α ^ 2 - Real.cos (Real.pi / 4) ^ 2)) = 0 := by
      rw [Real.cos_pi_div_four]
      have h2 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      rw [hb] at hab
      linear_combination (-1 / 2 : ℝ) * hab - a / 2 * h2
    have e2 := (mul_eq_zero.mp e).resolve_left ha.ne'
    have hc4 : 0 < Real.cos (Real.pi / 4) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have e3 : (Real.cos α - Real.cos (Real.pi / 4)) * (Real.cos α + Real.cos (Real.pi / 4)) = 0 := by
      linear_combination e2 / 2
    have e4 := sub_eq_zero.mp ((mul_eq_zero.mp e3).resolve_right (by linarith))
    have := Real.injOn_cos hmem ⟨by linarith, by linarith⟩ e4
    exact hα ⟨1 / 4, by rw [this]; push_cast; ring⟩
  · rw [hc] at hac
    have : a * (1 - 2 * Real.cos α) = 0 := by linear_combination hac
    have := (mul_eq_zero.mp this).resolve_left ha.ne'
    linarith
  · 
    have q5 : 4 * Real.cos (Real.pi / 5) ^ 2 - 2 * Real.cos (Real.pi / 5) - 1 = 0 :=
      Real.quadratic_root_cos_pi_div_five
    rw [hb, hc] at hbc
    have e : a * (4 * Real.cos α ^ 2 - 2 * Real.cos α - 1) = 0 := by linear_combination hbc
    have e2 := (mul_eq_zero.mp e).resolve_left ha.ne'
    have hc5 : 0 < Real.cos (Real.pi / 5) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have e3 : (Real.cos α - Real.cos (Real.pi / 5))
        * (4 * (Real.cos α + Real.cos (Real.pi / 5)) - 2) = 0 := by linear_combination e2 - q5
    have e4 := sub_eq_zero.mp ((mul_eq_zero.mp e3).resolve_right (by linarith))
    have := Real.injOn_cos hmem ⟨by linarith, by linarith⟩ e4
    exact hα ⟨1 / 5, by rw [this]; push_cast; ring⟩

theorem Row4.tile_angles_ne (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.TwoAlphaData α a b c) (i : Fin N)
    {j j' : Fin 3} (hjj' : j ≠ j') : (D.tile i).angleAt j ≠ (D.tile i).angleAt j' := by
  obtain ⟨hα0, hα3, -⟩ := Row4.model_sides D h
  have hπ := Real.pi_pos
  have d1 : α ≠ Real.pi - 3 * α := fun e => hα ⟨1 / 4, by push_cast; linarith⟩
  have d6 : Real.pi - 3 * α ≠ 2 * α := fun e => hα ⟨1 / 5, by push_cast; linarith⟩
  have d2 : α ≠ 2 * α := by intro e; linarith
  obtain ⟨σ', hσ'⟩ := (D.tiles_congruent i).exists_perm
  obtain ⟨σ, h0, -, h1, -, h2, -⟩ := h
  rw [(hσ' j).1, (hσ' j').1]
  have hne : σ' j ≠ σ' j' := fun e => hjj' (σ'.injective e)
  obtain ⟨m, hm⟩ := σ.surjective (σ' j)
  obtain ⟨m', hm'⟩ := σ.surjective (σ' j')
  rw [← hm, ← hm'] at hne ⊢
  have hmm : m ≠ m' := fun e => hne (by rw [e])
  have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases h3 m with rfl | rfl | rfl <;> rcases h3 m' with rfl | rfl | rfl
  · exact absurd rfl hmm
  · rw [h0, h1]; exact d1
  · rw [h0, h2]; exact d2
  · rw [h1, h0]; exact d1.symm
  · exact absurd rfl hmm
  · rw [h1, h2]; exact d6
  · rw [h2, h0]; exact d2.symm
  · rw [h2, h1]; exact d6.symm
  · exact absurd rfl hmm

theorem Row4.a_edge_ends (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.TwoAlphaData α a b c) (i : Fin N)
    (k : Fin 3) (hlen : D.eLen (i, k) = a) :
    (D.tile i).angleAt (k + 2) = α ∧
      ((D.tile i).angleAt k = Real.pi - 3 * α ∨ (D.tile i).angleAt k = 2 * α) ∧
      ((D.tile i).angleAt (k + 1) = Real.pi - 3 * α ∨ (D.tile i).angleAt (k + 1) = 2 * α) := by
  obtain ⟨hab, hac, hbc⟩ := Row4.scalene D hα h
  have hopp : (D.tile i).oppLen (k + 2) = a := by
    rw [← hlen]; unfold Tri.oppLen Dissection.eLen
    rw [show k + 2 + 1 = k by fin_cases k <;> rfl, show k + 2 + 2 = k + 1 by fin_cases k <;> rfl]
  obtain ⟨σ', hσ'⟩ := (D.tiles_congruent i).exists_perm
  have hk2 : (D.tile i).angleAt (k + 2) = α := by
    obtain ⟨σ, h0, o0, h1, o1, h2, o2⟩ := h
    rw [(hσ' (k + 2)).1]
    rw [(hσ' (k + 2)).2] at hopp
    obtain ⟨m, hm⟩ := σ.surjective (σ' (k + 2))
    rw [← hm] at hopp ⊢
    have h3 : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp
    rcases h3 with rfl | rfl | rfl
    · exact h0
    · rw [o1] at hopp; exact absurd hopp.symm hab
    · rw [o2] at hopp; exact absurd hopp.symm hac
  have hne0 : k ≠ k + 2 := by fin_cases k <;> decide
  have hne1 : k + 1 ≠ k + 2 := by fin_cases k <;> decide
  have a0 := Row4.tile_angles_ne D hα h i hne0
  have a1 := Row4.tile_angles_ne D hα h i hne1
  rw [hk2] at a0 a1
  refine ⟨hk2, ?_, ?_⟩
  · rcases Row4.tile_angle_mem D h i k with e | e | e
    · exact absurd e a0
    · exact Or.inl e
    · exact Or.inr e
  · rcases Row4.tile_angle_mem D h i (k + 1) with e | e | e
    · exact absurd e a1
    · exact Or.inl e
    · exact Or.inr e

theorem Row4.a_edge_unique (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.TwoAlphaData α a b c) (i : Fin N)
    {k k' : Fin 3} (hk : D.eLen (i, k) = a) (hk' : D.eLen (i, k') = a) : k = k' := by
  have e1 := (Row4.a_edge_ends D hα h i k hk).1
  have e2 := (Row4.a_edge_ends D hα h i k' hk').1
  by_contra hne
  have : k + 2 ≠ k' + 2 := fun e => hne (by simpa using e)
  exact Row4.tile_angles_ne D hα h i this (e1.trans e2.symm)

theorem Row4.endpoint_of_subsegment {x y p q : Plane} (hxy : x ≠ y)
    (hsub : segment ℝ p q ⊆ segment ℝ x y) (hx : x ∈ segment ℝ p q) : x = p ∨ x = q := by
  have hp : p ∈ segment ℝ x y := hsub (left_mem_segment ℝ p q)
  have hq : q ∈ segment ℝ x y := hsub (right_mem_segment ℝ p q)
  rw [segment_eq_image'] at hp hq hx
  obtain ⟨s, ⟨hs0, hs1⟩, hps⟩ := hp
  obtain ⟨t, ⟨ht0, ht1⟩, hqt⟩ := hq
  obtain ⟨l, ⟨hl0, hl1⟩, hl⟩ := hx
  simp only at hps hqt hl
  have hyx : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have e : (s + l * (t - s)) • (y - x) = 0 := by
    rw [← hps, ← hqt] at hl
    rw [← sub_eq_zero.mpr hl]
    module
  have e2 : s + l * (t - s) = 0 := (smul_eq_zero.mp e).resolve_right hyx
  by_cases hl1' : l < 1
  · left
    have : s = 0 := by nlinarith
    rw [← hps, this, zero_smul, add_zero]
  · right
    have hl' : l = 1 := le_antisymm hl1 (not_lt.mp hl1')
    rw [hl'] at e2
    have : t = 0 := by linarith
    rw [← hqt, this, zero_smul, add_zero]

theorem Row4.vertex_on_side (D : CongruentDissection N) (j : Fin 3) {P Q : Plane}
    (hPQ : P ≠ Q) (hside : D.target.edge j = segment ℝ P Q) :
    ∃ e ∈ D.sideEdges j, ∃ m : Fin 3, (m = e.2 ∨ m = e.2 + 1) ∧ (D.tile e.1).pts m = P := by
  obtain ⟨part, hpart⟩ := hasEdgeChains_edge D.toDissection j
  have hP : P ∈ segment ℝ (D.target.pts j) (D.target.pts (j + 1)) := by
    rw [show segment ℝ (D.target.pts j) (D.target.pts (j + 1)) = D.target.edge j from rfl, hside]
    exact left_mem_segment ℝ P Q
  rw [← hpart] at hP
  obtain ⟨e, he, hPe⟩ := Set.mem_iUnion₂.mp hP
  have hsub : D.eSet e ⊆ D.target.edge j := fun z hz => by
    have : z ∈ ⋃ e ∈ part, (D.tile e.1).edge e.2 := Set.mem_iUnion₂.mpr ⟨e, he, hz⟩
    rw [hpart] at this; exact this
  refine ⟨e, ?_, ?_⟩
  · unfold Dissection.sideEdges; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsub⟩
  · rw [hside] at hsub
    rcases Row4.endpoint_of_subsegment hPQ hsub hPe with h1 | h1
    · exact ⟨e.2, Or.inl rfl, h1.symm⟩
    · exact ⟨e.2 + 1, Or.inr rfl, h1.symm⟩

theorem Row4.leg_beta_at_apex (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.TwoAlphaData α a b c) {j : Fin 3}
    {P B : Plane} (hPB : P ≠ B) (hside : D.target.edge j = segment ℝ P B)
    (hP : ∀ i, (D.tile i).localAngle P ≠ Real.pi - 3 * α ∧ (D.tile i).localAngle P ≠ 2 * α)
    (hBγ : ∀ i, (D.tile i).localAngle B ≠ 2 * α) {ea ec : Fin N × Fin 3}
    (hset : D.sideEdges j = {ea, ec}) (hea : D.eLen ea = a) (hec : D.eLen ec = c)
    (hlen : dist P B = a + c) (ha : 0 < a) :
    (D.tile ea.1).localAngle B = Real.pi - 3 * α := by
  
  obtain ⟨eP, heP, m, hm, hmP⟩ := Row4.vertex_on_side D j hPB hside
  have hends : ∀ (e : Fin N × Fin 3) (m : Fin 3), (m = e.2 ∨ m = e.2 + 1) → D.eLen e = a →
      (D.tile e.1).localAngle ((D.tile e.1).pts m) = Real.pi - 3 * α ∨
        (D.tile e.1).localAngle ((D.tile e.1).pts m) = 2 * α := by
    intro e m hm he
    rw [(D.tile e.1).localAngle_vertex m]
    show (D.tile e.1).angleAt m = _ ∨ (D.tile e.1).angleAt m = _
    obtain ⟨-, h1, h2⟩ := Row4.a_edge_ends D hα h e.1 e.2 he
    rcases hm with rfl | rfl
    · exact h1
    · exact h2
  have hmemP : eP = ea ∨ eP = ec := by
    rw [hset] at heP; simpa using heP
  have hePc : eP = ec := by
    rcases hmemP with e | e
    · exfalso
      have := hends eP m hm (e ▸ hea)
      rw [hmP] at this
      rcases this with h' | h'
      · exact (hP eP.1).1 h'
      · exact (hP eP.1).2 h'
    · exact e
  
  have hside' : D.target.edge j = segment ℝ B P := by rw [hside, segment_symm]
  obtain ⟨eB, heB, m', hm', hm'B⟩ := Row4.vertex_on_side D j hPB.symm hside'
  have hmemB : eB = ea ∨ eB = ec := by
    rw [hset] at heB; simpa using heB
  have heBa : eB = ea := by
    rcases hmemB with e | e
    · exact e
    · exfalso
      
      rw [e] at hm' hm'B
      rw [hePc] at hm hmP
      have hmm : m ≠ m' := fun e' => hPB (by rw [← hmP, ← hm'B, e'])
      have hd : dist P B = D.eLen ec := by
        unfold Dissection.eLen
        rw [← hmP, ← hm'B]
        rcases hm with rfl | rfl <;> rcases hm' with rfl | rfl
        · exact absurd rfl hmm
        · rfl
        · exact dist_comm _ _
        · exact absurd rfl hmm
      rw [hec, hlen] at hd
      linarith
  have := hends eB m' hm' (heBa ▸ hea)
  rw [hm'B, heBa] at this
  rcases this with h' | h'
  · exact h'
  · exact absurd h' (hBγ ea.1)

theorem Row4.L8_ac (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.TwoAlphaData α a b c)
    (hA : D.target.angleAt 0 = α) (hC : D.target.angleAt 1 = α)
    {ea₁ ec₁ ea₂ ec₂ : Fin N × Fin 3}
    (hAB : D.sideEdges 2 = {ea₁, ec₁}) (ha₁ : D.eLen ea₁ = a) (hc₁ : D.eLen ec₁ = c)
    (hCB : D.sideEdges 1 = {ea₂, ec₂}) (ha₂ : D.eLen ea₂ = a) (hc₂ : D.eLen ec₂ = c) : False := by
  obtain ⟨hα0, hα3, ha, -, -⟩ := Row4.model_sides D h
  obtain ⟨-, hac, -⟩ := Row4.scalene D hα h
  have hB : D.target.angleAt 2 = Real.pi - 2 * α := by
    have := D.target.angleAt_sum; rw [hA, hC] at this; linarith
  have hP0 := fun i => Row4.corner_A D hα h hα0 hα3 hA i
  have hP1 := fun i => Row4.corner_A D hα h hα0 hα3 hC i
  obtain ⟨hBγ, hBβ⟩ := Row4.corner_B D hα h hα0 hα3 hB
  have hne : ∀ i j : Fin 3, i ≠ j → D.target.pts i ≠ D.target.pts j := fun i j hij e =>
    hij (D.target.indep.injective e)
  
  have hlen : ∀ {j : Fin 3} {ea ec : Fin N × Fin 3}, D.sideEdges j = {ea, ec} → D.eLen ea = a →
      D.eLen ec = c → dist (D.target.pts j) (D.target.pts (j + 1)) = a + c := by
    intro j ea ec hs hea hec
    have hsum := D.toDissection.side_len_sum j
    have hneq : ea ≠ ec := fun e => hac (by rw [← hea, ← hec, e])
    rw [hs, Finset.sum_pair hneq, hea, hec] at hsum
    exact hsum.symm
  
  have hsAB : D.target.edge 2 = segment ℝ (D.target.pts 0) (D.target.pts 2) := by
    show segment ℝ (D.target.pts 2) (D.target.pts (2 + 1)) = _
    rw [show (2 : Fin 3) + 1 = 0 from rfl, segment_symm]
  have hsCB : D.target.edge 1 = segment ℝ (D.target.pts 1) (D.target.pts 2) := rfl
  have hl₁ : dist (D.target.pts 0) (D.target.pts 2) = a + c := by
    rw [dist_comm]; have := hlen hAB ha₁ hc₁; simpa using this
  have hl₂ : dist (D.target.pts 1) (D.target.pts 2) = a + c := by
    have := hlen hCB ha₂ hc₂; simpa using this
  have hβ₁ := Row4.leg_beta_at_apex D hα h (hne 0 2 (by decide)) hsAB hP0 hBγ hAB ha₁ hc₁ hl₁ ha
  have hβ₂ := Row4.leg_beta_at_apex D hα h (hne 1 2 (by decide)) hsCB hP1 hBγ hCB ha₂ hc₂ hl₂ ha
  
  have ht := hBβ ea₁.1 ea₂.1 hβ₁ hβ₂
  have hk := Row4.a_edge_unique D hα h ea₁.1 (k := ea₁.2) (k' := ea₂.2) ha₁ (ht ▸ ha₂)
  have heq : ea₁ = ea₂ := Prod.ext ht hk
  have h1 : ea₁ ∈ D.sideEdges 2 := by rw [hAB]; simp
  have h2 : ea₁ ∈ D.sideEdges 1 := by rw [hCB, heq]; simp
  exact Finset.disjoint_left.mp (D.toDissection.sideEdges_disjoint (by decide : (2 : Fin 3) ≠ 1)) h1 h2

theorem Row4.eLen_abc (D : CongruentDissection N) {α a b c : ℝ} (h : D.model.TwoAlphaData α a b c)
    (e : Fin N × Fin 3) : D.eLen e = a ∨ D.eLen e = b ∨ D.eLen e = c := by
  obtain ⟨k, hk⟩ := D.eLen_mem e
  obtain ⟨σ, -, o0, -, o1, -, o2⟩ := h
  obtain ⟨m, rfl⟩ := σ.surjective k
  have h3 : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp
  rcases h3 with rfl | rfl | rfl
  · exact Or.inl (hk.trans o0)
  · exact Or.inr (Or.inl (hk.trans o1))
  · exact Or.inr (Or.inr (hk.trans o2))

theorem Row4.side_word_counts (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.TwoAlphaData α a b c) (i : Fin 3) :
    D.target.oppLen i = (((D.sideEdges (i + 1)).filter (fun e => D.eLen e = a)).card : ℝ) * a
      + (((D.sideEdges (i + 1)).filter (fun e => D.eLen e = b)).card : ℝ) * b
      + (((D.sideEdges (i + 1)).filter (fun e => D.eLen e = c)).card : ℝ) * c := by
  obtain ⟨hab, hac, hbc⟩ := Row4.scalene D hα h
  obtain ⟨σ, h0, o0, h1, o1, h2, o2⟩ := h
  have hscal : ∀ k k', k ≠ k' → D.model.oppLen k ≠ D.model.oppLen k' := by
    intro k k' hkk'
    obtain ⟨m, rfl⟩ := σ.surjective k
    obtain ⟨m', rfl⟩ := σ.surjective k'
    have hmm : m ≠ m' := fun e => hkk' (by rw [e])
    have h3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases h3 m with rfl | rfl | rfl <;> rcases h3 m' with rfl | rfl | rfl
    · exact absurd rfl hmm
    · rw [o0, o1]; exact hab
    · rw [o0, o2]; exact hac
    · rw [o1, o0]; exact hab.symm
    · exact absurd rfl hmm
    · rw [o1, o2]; exact hbc
    · rw [o2, o0]; exact hac.symm
    · rw [o2, o1]; exact hbc.symm
    · exact absurd rfl hmm
  have hs := D.sideCount_sum hscal i
  rw [← Equiv.sum_comp σ (fun k => (D.sideCount i k : ℝ) * D.model.oppLen k), Fin.sum_univ_three,
    o0, o1, o2] at hs
  unfold CongruentDissection.sideCount at hs
  rw [o0, o1, o2] at hs
  exact hs.symm

theorem Row4.prime_reduced (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.TwoAlphaData α a b c)
    (hA : D.target.angleAt 0 = α) (hC : D.target.angleAt 1 = α) (hN : N.Prime) :
    ∃ j : Fin 3, (j = 1 ∨ j = 2) ∧ ∃ k : ℕ, 2 ≤ k ∧ N = 2 * k + 1 ∧
      ((D.sideEdges j).filter (fun e => D.eLen e = b)).card = k ∧
      ∀ e ∈ D.sideEdges j, D.eLen e = b := by
  obtain ⟨k, hk2, hNk, -, -, -, hwords⟩ := Row4.prime_leg_words D hα h hA hC hN
  obtain ⟨-, -, -, -, -, -, -, -, hX1⟩ := Row4.sides D h hA hC
  obtain ⟨hab, hac, hbc⟩ := Row4.scalene D hα h
  
  have hw : ∀ i : Fin 3, (i = 0 ∨ i = 1) →
      (((D.sideEdges (i + 1)).filter (fun e => D.eLen e = a)).card = 0 ∧
        ((D.sideEdges (i + 1)).filter (fun e => D.eLen e = b)).card = k ∧
        ((D.sideEdges (i + 1)).filter (fun e => D.eLen e = c)).card = 0) ∨
      (((D.sideEdges (i + 1)).filter (fun e => D.eLen e = a)).card = 1 ∧
        ((D.sideEdges (i + 1)).filter (fun e => D.eLen e = b)).card = 0 ∧
        ((D.sideEdges (i + 1)).filter (fun e => D.eLen e = c)).card = 1) := by
    intro i hi
    apply hwords
    rw [← Row4.side_word_counts D hα h i]
    rcases hi with rfl | rfl
    · rfl
    · exact hX1.symm
  
  have hstruct : ∀ j : Fin 3,
      ((D.sideEdges j).filter (fun e => D.eLen e = a)).card = 1 →
      ((D.sideEdges j).filter (fun e => D.eLen e = b)).card = 0 →
      ((D.sideEdges j).filter (fun e => D.eLen e = c)).card = 1 →
      ∃ ea ec, D.sideEdges j = {ea, ec} ∧ D.eLen ea = a ∧ D.eLen ec = c := by
    intro j h1 h2 h3
    obtain ⟨ea, hea⟩ := Finset.card_eq_one.mp h1
    obtain ⟨ec, hec⟩ := Finset.card_eq_one.mp h3
    have hmea : ea ∈ (D.sideEdges j).filter (fun e => D.eLen e = a) := by rw [hea]; simp
    have hmec : ec ∈ (D.sideEdges j).filter (fun e => D.eLen e = c) := by rw [hec]; simp
    refine ⟨ea, ec, ?_, (Finset.mem_filter.mp hmea).2, (Finset.mem_filter.mp hmec).2⟩
    ext e
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro he
      rcases Row4.eLen_abc D h e with e1 | e1 | e1
      · left
        have : e ∈ (D.sideEdges j).filter (fun e => D.eLen e = a) := Finset.mem_filter.mpr ⟨he, e1⟩
        rw [hea] at this; simpa using this
      · exfalso
        have : e ∈ (D.sideEdges j).filter (fun e => D.eLen e = b) := Finset.mem_filter.mpr ⟨he, e1⟩
        rw [Finset.card_eq_zero.mp h2] at this; simp at this
      · right
        have : e ∈ (D.sideEdges j).filter (fun e => D.eLen e = c) := Finset.mem_filter.mpr ⟨he, e1⟩
        rw [hec] at this; simpa using this
    · rintro (rfl | rfl)
      · exact (Finset.mem_filter.mp hmea).1
      · exact (Finset.mem_filter.mp hmec).1
  have hbk : ∀ j : Fin 3,
      ((D.sideEdges j).filter (fun e => D.eLen e = a)).card = 0 →
      ((D.sideEdges j).filter (fun e => D.eLen e = c)).card = 0 →
      ∀ e ∈ D.sideEdges j, D.eLen e = b := by
    intro j h1 h3 e he
    rcases Row4.eLen_abc D h e with e1 | e1 | e1
    · exfalso
      have : e ∈ (D.sideEdges j).filter (fun e => D.eLen e = a) := Finset.mem_filter.mpr ⟨he, e1⟩
      rw [Finset.card_eq_zero.mp h1] at this; simp at this
    · exact e1
    · exfalso
      have : e ∈ (D.sideEdges j).filter (fun e => D.eLen e = c) := Finset.mem_filter.mpr ⟨he, e1⟩
      rw [Finset.card_eq_zero.mp h3] at this; simp at this
  rcases hw 0 (Or.inl rfl) with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨1, Or.inl rfl, k, hk2, hNk, h2, hbk 1 h1 h3⟩
  rcases hw 1 (Or.inr rfl) with ⟨h1', h2', h3'⟩ | ⟨h1', h2', h3'⟩
  · exact ⟨2, Or.inr rfl, k, hk2, hNk, h2', hbk 2 h1' h3'⟩
  exfalso
  obtain ⟨ea₂, ec₂, hs₂, ha₂, hc₂⟩ := hstruct 1 h1 h2 h3
  obtain ⟨ea₁, ec₁, hs₁, ha₁, hc₁⟩ := hstruct 2 h1' h2' h3'
  exact Row4.L8_ac D hα h hA hC hs₁ ha₁ hc₁ hs₂ ha₂ hc₂

end Erdos634.Geometry
end PackMod_25_02

section PackMod_25_03
open scoped Classical

namespace Erdos634.Geometry

variable {N : ℕ}

def Row2.QMu (μ z : ℝ) : Prop := ∃ q₁ q₂ : ℚ, z = q₁ + q₂ * μ

theorem Row2.QMu.rat (μ : ℝ) (q : ℚ) : Row2.QMu μ q := ⟨q, 0, by simp⟩

theorem Row2.QMu.nat (μ : ℝ) (n : ℕ) : Row2.QMu μ n := ⟨n, 0, by simp⟩

theorem Row2.QMu.mu (μ : ℝ) : Row2.QMu μ μ := ⟨0, 1, by simp⟩

theorem Row2.QMu.add {μ z w : ℝ} (hz : Row2.QMu μ z) (hw : Row2.QMu μ w) : Row2.QMu μ (z + w) := by
  obtain ⟨a, b, rfl⟩ := hz
  obtain ⟨c, d, rfl⟩ := hw
  exact ⟨a + c, b + d, by push_cast; ring⟩

theorem Row2.QMu.sub {μ z w : ℝ} (hz : Row2.QMu μ z) (hw : Row2.QMu μ w) : Row2.QMu μ (z - w) := by
  obtain ⟨a, b, rfl⟩ := hz
  obtain ⟨c, d, rfl⟩ := hw
  exact ⟨a - c, b - d, by push_cast; ring⟩

theorem Row2.QMu.mul {μ z w : ℝ} {p : ℤ} (hp : μ ^ 2 = p) (hz : Row2.QMu μ z)
    (hw : Row2.QMu μ w) : Row2.QMu μ (z * w) := by
  obtain ⟨a, b, rfl⟩ := hz
  obtain ⟨c, d, rfl⟩ := hw
  exact ⟨a * c + b * d * p, a * d + b * c, by push_cast; linear_combination ((b : ℝ) * d) * hp⟩

theorem Row2.QMu.inv {μ z : ℝ} {p : ℤ} (hμ : ¬ ∃ r : ℚ, μ = r) (hp : μ ^ 2 = p)
    (hz : Row2.QMu μ z) : Row2.QMu μ z⁻¹ := by
  obtain ⟨a, b, rfl⟩ := hz
  by_cases h0 : (a : ℝ) + b * μ = 0
  · rw [h0, inv_zero]; exact ⟨0, 0, by simp⟩
  have hn : (a : ℝ) ^ 2 - p * b ^ 2 ≠ 0 := by
    intro hn
    have e : ((a : ℝ) + b * μ) * ((a : ℝ) - b * μ) = 0 := by linear_combination hn - (b : ℝ) ^ 2 * hp
    have e2 := (mul_eq_zero.mp e).resolve_left h0
    by_cases hb : b = 0
    · subst hb; apply h0; simp at e2 ⊢; exact_mod_cast e2
    · apply hμ
      refine ⟨a / b, ?_⟩
      have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
      push_cast
      rw [eq_div_iff hb']
      linarith
  have hnq : ((a ^ 2 - p * b ^ 2 : ℚ) : ℝ) ≠ 0 := by push_cast; exact hn
  have hnq0 : (a ^ 2 - p * b ^ 2 : ℚ) ≠ 0 := fun h => hnq (by rw [h, Rat.cast_zero])
  have hprod : ((a : ℝ) + b * μ) * ((a : ℝ) - b * μ) = ((a ^ 2 - p * b ^ 2 : ℚ) : ℝ) := by
    push_cast; linear_combination (-(b : ℝ) ^ 2) * hp
  have hinv : ((a : ℝ) + b * μ)⁻¹ = ((a : ℝ) - b * μ) * (((1 / (a ^ 2 - p * b ^ 2)) : ℚ) : ℝ) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← mul_assoc, hprod, ← Rat.cast_mul, mul_one_div_cancel hnq0, Rat.cast_one]
  rw [hinv]
  exact ((Row2.QMu.rat μ a).sub ((Row2.QMu.rat μ b).mul hp (Row2.QMu.mu μ))).mul hp
    (Row2.QMu.rat μ _)

theorem Row2.QMu.div {μ z w : ℝ} {p : ℤ} (hμ : ¬ ∃ r : ℚ, μ = r) (hp : μ ^ 2 = p)
    (hz : Row2.QMu μ z) (hw : Row2.QMu μ w) : Row2.QMu μ (z / w) := by
  rw [div_eq_mul_inv]; exact hz.mul hp (hw.inv hμ hp)

theorem Row2.par_cross {r₀ r₁ r₂ s₀ s₁ s₂ v₀ v₁ v₂ : ℝ}
    (hr : r₀ * v₀ + r₁ * v₁ + r₂ * v₂ = 0) (hs : s₀ * v₀ + s₁ * v₁ + s₂ * v₂ = 0) :
    v₀ * (r₂ * s₀ - r₀ * s₂) = v₁ * (r₁ * s₂ - r₂ * s₁) ∧
    v₀ * (r₀ * s₁ - r₁ * s₀) = v₂ * (r₁ * s₂ - r₂ * s₁) ∧
    v₁ * (r₀ * s₁ - r₁ * s₀) = v₂ * (r₂ * s₀ - r₀ * s₂) :=
  ⟨by linear_combination r₂ * hs - s₂ * hr, by linear_combination s₁ * hr - r₁ * hs,
    by linear_combination r₀ * hs - s₀ * hr⟩

theorem Row2.ratio_of_par {c₀ c₁ c₂ v₀ v₁ v₂ : ℝ} (hv₂ : 0 < v₂)
    (h01 : v₀ * c₁ = v₁ * c₀) (h02 : v₀ * c₂ = v₂ * c₀) (h12 : v₁ * c₂ = v₂ * c₁)
    (hc : c₀ ≠ 0 ∨ c₁ ≠ 0 ∨ c₂ ≠ 0) : c₂ ≠ 0 ∧ v₀ / v₂ = c₀ / c₂ ∧ v₁ / v₂ = c₁ / c₂ := by
  have hc₂ : c₂ ≠ 0 := by
    intro h
    rw [h, mul_zero] at h02 h12
    have e0 : c₀ = 0 := (mul_eq_zero.mp h02.symm).resolve_left hv₂.ne'
    have e1 : c₁ = 0 := (mul_eq_zero.mp h12.symm).resolve_left hv₂.ne'
    rcases hc with h' | h' | h'
    · exact h' e0
    · exact h' e1
    · exact h' h
  refine ⟨hc₂, ?_, ?_⟩
  · rw [div_eq_div_iff hv₂.ne' hc₂]; linarith
  · rw [div_eq_div_iff hv₂.ne' hc₂]; linarith

theorem Row2.lemmaK (D : Fin 3 → Fin 3 → ℕ) (v : Fin 3 → ℝ) (hv : ∀ i, 0 < v i) {μ : ℝ}
    (hμ : ¬ ∃ r : ℚ, μ = r) {p : ℤ} (hp : μ ^ 2 = p)
    (hDv : ∀ i, ∑ j, (D i j : ℝ) * v j = μ * v i) :
    Row2.QMu μ (v 0 / v 2) ∧ Row2.QMu μ (v 1 / v 2) ∧
      ¬ ((∃ r : ℚ, v 0 = r * v 2) ∧ (∃ r : ℚ, v 1 = r * v 2)) := by
  have E0 := hDv 0
  have E1 := hDv 1
  have E2 := hDv 2
  rw [Fin.sum_univ_three] at E0 E1 E2
  
  have R0 : ((D 0 0 : ℝ) - μ) * v 0 + (D 0 1 : ℝ) * v 1 + (D 0 2 : ℝ) * v 2 = 0 := by
    linear_combination E0
  have R1 : (D 1 0 : ℝ) * v 0 + ((D 1 1 : ℝ) - μ) * v 1 + (D 1 2 : ℝ) * v 2 = 0 := by
    linear_combination E1
  have R2 : (D 2 0 : ℝ) * v 0 + (D 2 1 : ℝ) * v 1 + ((D 2 2 : ℝ) - μ) * v 2 = 0 := by
    linear_combination E2
  
  have q := fun (i j : Fin 3) => Row2.QMu.nat μ (D i j)
  have qd := fun (i : Fin 3) => (Row2.QMu.nat μ (D i i)).sub (Row2.QMu.mu μ)
  
  have hdet : (((D 0 0 : ℝ) - μ) * (((D 1 1 : ℝ) - μ) * ((D 2 2 : ℝ) - μ) - (D 1 2 : ℝ) * D 2 1)
      - (D 0 1 : ℝ) * ((D 1 0 : ℝ) * ((D 2 2 : ℝ) - μ) - (D 1 2 : ℝ) * D 2 0)
      + (D 0 2 : ℝ) * ((D 1 0 : ℝ) * D 2 1 - ((D 1 1 : ℝ) - μ) * D 2 0)) * v 2 = 0 := by
    linear_combination ((D 1 0 : ℝ) * D 2 1 - ((D 1 1 : ℝ) - μ) * D 2 0) * R0
      - (((D 0 0 : ℝ) - μ) * D 2 1 - (D 0 1 : ℝ) * D 2 0) * R1
      + (((D 0 0 : ℝ) - μ) * ((D 1 1 : ℝ) - μ) - (D 0 1 : ℝ) * D 1 0) * R2
  have hdet' := (mul_eq_zero.mp hdet).resolve_right (hv 2).ne'
  have e : (((-p - ((D 0 0 : ℤ) * D 1 1 + (D 0 0 : ℤ) * D 2 2 + (D 1 1 : ℤ) * D 2 2
        - (D 1 2 : ℤ) * D 2 1 - (D 0 1 : ℤ) * D 1 0 - (D 0 2 : ℤ) * D 2 0)) : ℤ) : ℝ) * μ
      + ((((D 0 0 : ℤ) + D 1 1 + D 2 2) * p
        + ((D 0 0 : ℤ) * D 1 1 * D 2 2 - (D 0 0 : ℤ) * D 1 2 * D 2 1 - (D 0 1 : ℤ) * D 1 0 * D 2 2
          + (D 0 1 : ℤ) * D 1 2 * D 2 0 + (D 0 2 : ℤ) * D 1 0 * D 2 1
          - (D 0 2 : ℤ) * D 1 1 * D 2 0) : ℤ) : ℝ) = 0 := by
    push_cast
    linear_combination hdet' + (μ - ((D 0 0 : ℝ) + D 1 1 + D 2 2)) * hp
  obtain ⟨hS, -⟩ := irr_coord_eq_zero hμ e
  have hS' := congrArg (fun z : ℤ => (z : ℝ)) hS
  push_cast at hS'
  
  have hminor : ((D 1 1 : ℝ) - μ) * ((D 2 2 : ℝ) - μ) - (D 1 2 : ℝ) * D 2 1 ≠ 0 ∨
      (D 0 2 : ℝ) * D 2 0 - ((D 0 0 : ℝ) - μ) * ((D 2 2 : ℝ) - μ) ≠ 0 ∨
      ((D 0 0 : ℝ) - μ) * ((D 1 1 : ℝ) - μ) - (D 0 1 : ℝ) * D 1 0 ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨h12, h02, h01⟩ := hall
    have e2 : (((-2 * ((D 0 0 : ℤ) + D 1 1 + D 2 2)) : ℤ) : ℝ) * μ + (((2 * p) : ℤ) : ℝ) = 0 := by
      push_cast
      linear_combination h12 - h02 + h01 - 3 * hp + hS'
    obtain ⟨hT, hp0⟩ := irr_coord_eq_zero hμ e2
    have hp00 : p = 0 := by omega
    rw [hp00, Int.cast_zero] at hp
    have hμ0 : μ = 0 := (pow_eq_zero_iff two_ne_zero).mp hp
    exact hμ ⟨0, by rw [hμ0]; simp⟩
  
  rcases hminor with hm | hm | hm
  · 
    obtain ⟨h01, h02, h12⟩ := Row2.par_cross R1 R2
    obtain ⟨-, k0, k1⟩ := Row2.ratio_of_par (hv 2) h01 h02 h12 (Or.inl hm)
    refine ⟨?_, ?_, ?_⟩
    · rw [k0]
      exact (((qd 1).mul hp (qd 2)).sub ((q 1 2).mul hp (q 2 1))).div hμ hp
        (((q 1 0).mul hp (q 2 1)).sub ((qd 1).mul hp (q 2 0)))
    · rw [k1]
      exact (((q 1 2).mul hp (q 2 0)).sub ((q 1 0).mul hp (qd 2))).div hμ hp
        (((q 1 0).mul hp (q 2 1)).sub ((qd 1).mul hp (q 2 0)))
    · rintro ⟨⟨r₀, hr₀⟩, ⟨r₁, hr₁⟩⟩
      apply hμ
      refine ⟨(D 2 0 : ℚ) * r₀ + (D 2 1 : ℚ) * r₁ + (D 2 2 : ℚ), ?_⟩
      have : v 2 * ((D 2 0 : ℝ) * r₀ + (D 2 1 : ℝ) * r₁ + (D 2 2 : ℝ) - μ) = 0 := by
        rw [hr₀, hr₁] at R2; linear_combination R2
      have := (mul_eq_zero.mp this).resolve_left (hv 2).ne'
      push_cast; linarith
  · 
    obtain ⟨h01, h02, h12⟩ := Row2.par_cross R0 R2
    obtain ⟨-, k0, k1⟩ := Row2.ratio_of_par (hv 2) h01 h02 h12 (Or.inr (Or.inl hm))
    refine ⟨?_, ?_, ?_⟩
    · rw [k0]
      exact (((q 0 1).mul hp (qd 2)).sub ((q 0 2).mul hp (q 2 1))).div hμ hp
        (((qd 0).mul hp (q 2 1)).sub ((q 0 1).mul hp (q 2 0)))
    · rw [k1]
      exact (((q 0 2).mul hp (q 2 0)).sub ((qd 0).mul hp (qd 2))).div hμ hp
        (((qd 0).mul hp (q 2 1)).sub ((q 0 1).mul hp (q 2 0)))
    · rintro ⟨⟨r₀, hr₀⟩, ⟨r₁, hr₁⟩⟩
      apply hμ
      refine ⟨(D 2 0 : ℚ) * r₀ + (D 2 1 : ℚ) * r₁ + (D 2 2 : ℚ), ?_⟩
      have : v 2 * ((D 2 0 : ℝ) * r₀ + (D 2 1 : ℝ) * r₁ + (D 2 2 : ℝ) - μ) = 0 := by
        rw [hr₀, hr₁] at R2; linear_combination R2
      have := (mul_eq_zero.mp this).resolve_left (hv 2).ne'
      push_cast; linarith
  · 
    obtain ⟨h01, h02, h12⟩ := Row2.par_cross R0 R1
    obtain ⟨-, k0, k1⟩ := Row2.ratio_of_par (hv 2) h01 h02 h12 (Or.inr (Or.inr hm))
    refine ⟨?_, ?_, ?_⟩
    · rw [k0]
      exact (((q 0 1).mul hp (q 1 2)).sub ((q 0 2).mul hp (qd 1))).div hμ hp
        (((qd 0).mul hp (qd 1)).sub ((q 0 1).mul hp (q 1 0)))
    · rw [k1]
      exact (((q 0 2).mul hp (q 1 0)).sub ((qd 0).mul hp (q 1 2))).div hμ hp
        (((qd 0).mul hp (qd 1)).sub ((q 0 1).mul hp (q 1 0)))
    · rintro ⟨⟨r₀, hr₀⟩, ⟨r₁, hr₁⟩⟩
      apply hμ
      refine ⟨(D 2 0 : ℚ) * r₀ + (D 2 1 : ℚ) * r₁ + (D 2 2 : ℚ), ?_⟩
      have : v 2 * ((D 2 0 : ℝ) * r₀ + (D 2 1 : ℝ) * r₁ + (D 2 2 : ℝ) - μ) = 0 := by
        rw [hr₀, hr₁] at R2; linear_combination R2
      have := (mul_eq_zero.mp this).resolve_left (hv 2).ne'
      push_cast; linarith

theorem Row2.lemmaK_cos (D : Fin 3 → Fin 3 → ℕ) (v : Fin 3 → ℝ) (hv : ∀ i, 0 < v i) {μ : ℝ}
    (hμ : ¬ ∃ r : ℚ, μ = r) {p : ℤ} (hp : μ ^ 2 = p)
    (hDv : ∀ i, ∑ j, (D i j : ℝ) * v j = μ * v i) :
    Row2.QMu μ ((v 1 ^ 2 + v 2 ^ 2 - v 0 ^ 2) / (2 * v 1 * v 2)) ∧
    Row2.QMu μ ((v 2 ^ 2 + v 0 ^ 2 - v 1 ^ 2) / (2 * v 2 * v 0)) ∧
    Row2.QMu μ ((v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2) / (2 * v 0 * v 1)) := by
  obtain ⟨h0, h1, -⟩ := Row2.lemmaK D v hv hμ hp hDv
  set t₀ := v 0 / v 2 with ht₀
  set t₁ := v 1 / v 2 with ht₁
  have hv2 := (hv 2).ne'
  have e₀ : v 0 = t₀ * v 2 := by rw [ht₀, div_mul_cancel₀ _ hv2]
  have e₁ : v 1 = t₁ * v 2 := by rw [ht₁, div_mul_cancel₀ _ hv2]
  have one : Row2.QMu μ 1 := by simpa using Row2.QMu.nat μ 1
  have two : Row2.QMu μ 2 := by simpa using Row2.QMu.nat μ 2
  have ht0 : t₀ ≠ 0 := div_ne_zero (hv 0).ne' hv2
  have ht1 : t₁ ≠ 0 := div_ne_zero (hv 1).ne' hv2
  refine ⟨?_, ?_, ?_⟩
  · have : (v 1 ^ 2 + v 2 ^ 2 - v 0 ^ 2) / (2 * v 1 * v 2) = (t₁ * t₁ + 1 - t₀ * t₀) / (2 * t₁) := by
      rw [e₀, e₁]; field_simp
    rw [this]
    exact (((h1.mul hp h1).add one).sub (h0.mul hp h0)).div hμ hp (two.mul hp h1)
  · have : (v 2 ^ 2 + v 0 ^ 2 - v 1 ^ 2) / (2 * v 2 * v 0) = (1 + t₀ * t₀ - t₁ * t₁) / (2 * t₀) := by
      rw [e₀, e₁]; field_simp
    rw [this]
    exact ((one.add (h0.mul hp h0)).sub (h1.mul hp h1)).div hμ hp (two.mul hp h0)
  · have : (v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2) / (2 * v 0 * v 1)
        = (t₀ * t₀ + t₁ * t₁ - 1) / (2 * t₀ * t₁) := by
      rw [e₀, e₁]; field_simp
    rw [this]
    exact (((h0.mul hp h0).add (h1.mul hp h1)).sub one).div hμ hp ((two.mul hp h0).mul hp h1)

theorem Row2.lemmaK_tiling (D : CongruentDissection N) (μ : ℝ)
    (hside : ∀ k, D.target.oppLen k = μ * D.model.oppLen k)
    (hscal : ∀ k k', k ≠ k' → D.model.oppLen k ≠ D.model.oppLen k') (hN : ¬ IsSquare N) :
    μ ^ 2 = N ∧ Row2.QMu μ (D.model.oppLen 0 / D.model.oppLen 2) ∧
      Row2.QMu μ (D.model.oppLen 1 / D.model.oppLen 2) ∧
      ¬ ((∃ r : ℚ, D.model.oppLen 0 = r * D.model.oppLen 2) ∧
        (∃ r : ℚ, D.model.oppLen 1 = r * D.model.oppLen 2)) ∧
      ∀ k, Row2.QMu μ (Real.cos (D.model.angleAt k)) := by
  obtain ⟨hμ, hp⟩ := Row2.mu_irrational D μ hside hN
  have hDv := Row2.sideCount_eigen D μ hside hscal
  obtain ⟨k0, k1, knot⟩ := Row2.lemmaK D.sideCount D.model.oppLen D.model.oppLen_pos hμ hp hDv
  obtain ⟨c0, c1, c2⟩ := Row2.lemmaK_cos D.sideCount D.model.oppLen D.model.oppLen_pos hμ hp hDv
  refine ⟨by exact_mod_cast hp, k0, k1, knot, fun k => ?_⟩
  have hpos := D.model.oppLen_pos
  have hcos : ∀ k, Real.cos (D.model.angleAt k)
      = (D.model.oppLen (k + 1) ^ 2 + D.model.oppLen (k + 2) ^ 2 - D.model.oppLen k ^ 2)
        / (2 * D.model.oppLen (k + 1) * D.model.oppLen (k + 2)) := by
    intro k
    have hl := D.model.lawCos k
    have hne : 2 * D.model.oppLen (k + 1) * D.model.oppLen (k + 2) ≠ 0 :=
      (mul_pos (mul_pos two_pos (hpos _)) (hpos _)).ne'
    rw [eq_div_iff hne]
    linarith
  rw [hcos k]
  fin_cases k
  · exact c0
  · exact c1
  · exact c2

end Erdos634.Geometry
end PackMod_25_03

section PackMod_25_04
open Erdos634.Geometry Erdos634.SideWall Erdos634.TilePlacement

theorem eq_lineMap_of_wallFun_eq_zero (T : Tri) (k : Fin 3) {p : Plane} (hp : wallFun T k p = 0) :
    p = AffineMap.lineMap (T.pts k) (T.pts (k+1)) (T.basis.coord (k+1) p) := by
  have hcoord2 : T.basis.coord (k+2) p = 0 := by simpa [wallFun] using hp
  have hrepr := T.basis.affineCombination_coord_eq_self p
  rw [Finset.affineCombination_eq_linear_combination _ _ _
    (T.basis.sum_coord_apply_eq_one (k := ℝ) p)] at hrepr
  rw [Fin.sum_univ_three] at hrepr
  have hsum := T.basis.sum_coord_apply_eq_one (k := ℝ) p
  rw [Fin.sum_univ_three] at hsum
  rw [AffineMap.lineMap_apply]
  show p = (T.basis.coord (k+1) p) • (T.pts (k+1) -ᵥ T.pts k) +ᵥ T.pts k
  rw [vadd_eq_add, vsub_eq_sub]
  have hbT : ∀ i, (T.basis : Fin 3 → Plane) i = T.pts i := fun i => rfl
  rw [hbT, hbT, hbT] at hrepr
  fin_cases k
  · show p = T.basis.coord 1 p • (T.pts 1 - T.pts 0) + T.pts 0
    have hc2 : T.basis.coord (2:Fin 3) p = 0 := hcoord2
    have hs2 : T.basis.coord (0:Fin 3) p + T.basis.coord 1 p + T.basis.coord 2 p = 1 := hsum
    rw [hc2, zero_smul, add_zero] at hrepr
    nth_rewrite 1 [← hrepr]
    rw [hc2] at hs2
    have hval : T.basis.coord (0:Fin 3) p = 1 - T.basis.coord 1 p := by linarith
    rw [hval]; module
  · show p = T.basis.coord 2 p • (T.pts 2 - T.pts 1) + T.pts 1
    have hc2 : T.basis.coord (0:Fin 3) p = 0 := hcoord2
    have hs2 : T.basis.coord (0:Fin 3) p + T.basis.coord 1 p + T.basis.coord 2 p = 1 := hsum
    rw [hc2, zero_smul, zero_add] at hrepr
    nth_rewrite 1 [← hrepr]
    rw [hc2] at hs2
    have hval : T.basis.coord (1:Fin 3) p = 1 - T.basis.coord 2 p := by linarith
    rw [hval]; module
  · show p = T.basis.coord 0 p • (T.pts 0 - T.pts 2) + T.pts 2
    have hc2 : T.basis.coord (1:Fin 3) p = 0 := hcoord2
    have hs2 : T.basis.coord (0:Fin 3) p + T.basis.coord 1 p + T.basis.coord 2 p = 1 := hsum
    rw [hc2, zero_smul] at hrepr
    simp only [add_zero] at hrepr
    nth_rewrite 1 [← hrepr]
    rw [hc2] at hs2
    have hval : T.basis.coord (2:Fin 3) p = 1 - T.basis.coord 0 p := by linarith
    rw [hval]; module

noncomputable def dirFun (T : Tri) (k : Fin 3) : Plane →ᵃ[ℝ] ℝ :=
  (sideOpp T (k+2)) • (T.basis.coord (k+1))

theorem hiso_wallFun (T : Tri) (k : Fin 3) {p q : Plane}
    (hp : wallFun T k p = 0) (hq : wallFun T k q = 0) :
    dist p q = |dirFun T k p - dirFun T k q| := by
  rw [eq_lineMap_of_wallFun_eq_zero T k hp, eq_lineMap_of_wallFun_eq_zero T k hq,
    dist_lineMap_lineMap]
  show dist (T.basis.coord (k+1) p) (T.basis.coord (k+1) q) * dist (T.pts k) (T.pts (k+1))
    = |dirFun T k (AffineMap.lineMap (T.pts k) (T.pts (k+1)) (T.basis.coord (k+1) p))
      - dirFun T k (AffineMap.lineMap (T.pts k) (T.pts (k+1)) (T.basis.coord (k+1) q))|
  rw [← eq_lineMap_of_wallFun_eq_zero T k hp, ← eq_lineMap_of_wallFun_eq_zero T k hq]
  show |T.basis.coord (k+1) p - T.basis.coord (k+1) q| * dist (T.pts k) (T.pts (k+1))
    = |dirFun T k p - dirFun T k q|
  have hdd : dist (T.pts k) (T.pts (k+1)) = sideOpp T (k+2) := by
    show dist (T.pts k) (T.pts (k+1)) = dist (T.pts (k+2+1)) (T.pts (k+2+2))
    have h1 : (k+2+1 : Fin 3) = k := by fin_cases k <;> decide
    have h2 : (k+2+2 : Fin 3) = k+1 := by fin_cases k <;> decide
    rw [h1, h2]
  rw [hdd]
  show |T.basis.coord (k+1) p - T.basis.coord (k+1) q| * sideOpp T (k+2)
    = |sideOpp T (k+2) * T.basis.coord (k+1) p - sideOpp T (k+2) * T.basis.coord (k+1) q|
  have hSpos : 0 < sideOpp T (k+2) := by
    unfold sideOpp
    exact dist_pos.mpr
      (Erdos634.TilePlacement.pts_ne T (show (k+2+1:Fin 3) ≠ k+2+2 from by fin_cases k <;> decide))
  rw [show sideOpp T (k+2) * T.basis.coord (k+1) p - sideOpp T (k+2) * T.basis.coord (k+1) q
    = sideOpp T (k+2) * (T.basis.coord (k+1) p - T.basis.coord (k+1) q) from by ring,
    abs_mul, abs_of_pos hSpos, mul_comm]

theorem hker_wallFun (T : Tri) (k : Fin 3) :
    ∀ v : Plane, (wallFun T k).linear v = 0 → (dirFun T k).linear v = 0 → v = 0 := by
  intro v hv1 hv2
  have hc2 : (T.basis.coord (k+2)).linear v = 0 := by
    have heq : (wallFun T k).linear v = -(T.basis.coord (k+2)).linear v := rfl
    rw [heq] at hv1
    linarith
  have hc1 : (T.basis.coord (k+1)).linear v = 0 := by
    have heq : (dirFun T k).linear v = sideOpp T (k+2) * (T.basis.coord (k+1)).linear v := rfl
    rw [heq] at hv2
    have hSne : sideOpp T (k+2) ≠ 0 := by
      unfold sideOpp
      exact dist_ne_zero.mpr
        (Erdos634.TilePlacement.pts_ne T (show (k+2+1:Fin 3) ≠ k+2+2 from by fin_cases k <;> decide))
    exact (mul_eq_zero.mp hv2).resolve_left hSne
  set p := v +ᵥ T.pts k with hpdef
  have hbT : (T.basis : Fin 3 → Plane) k = T.pts k := rfl
  have hk1 : T.basis.coord (k+1) (T.pts k) = 0 := by
    rw [← hbT, AffineBasis.coord_apply_ne]; fin_cases k <;> decide
  have hk2 : T.basis.coord (k+2) (T.pts k) = 0 := by
    rw [← hbT, AffineBasis.coord_apply_ne]; fin_cases k <;> decide
  have hkk : T.basis.coord k (T.pts k) = 1 := by rw [← hbT, AffineBasis.coord_apply_eq]
  have hp1 : T.basis.coord (k+1) p = 0 := by
    rw [hpdef, AffineMap.map_vadd, vadd_eq_add, hc1, hk1]; ring
  have hp2 : T.basis.coord (k+2) p = 0 := by
    rw [hpdef, AffineMap.map_vadd, vadd_eq_add, hc2, hk2]; ring
  have hp0 : T.basis.coord k p = 1 := by
    have hsum := T.basis.sum_coord_apply_eq_one (k := ℝ) p
    rw [Fin.sum_univ_three] at hsum
    fin_cases k <;> simp_all <;> linarith
  have hpeq : p = T.pts k := by
    apply T.basis.ext_elem
    intro i
    fin_cases i
    · fin_cases k <;> [exact hp0.trans hkk.symm; exact hp2.trans hk2.symm; exact hp1.trans hk1.symm]
    · fin_cases k <;> [exact hp1.trans hk1.symm; exact hp0.trans hkk.symm; exact hp2.trans hk2.symm]
    · fin_cases k <;> [exact hp2.trans hk2.symm; exact hp1.trans hk1.symm; exact hp0.trans hkk.symm]
  have hveq : v +ᵥ T.pts k = T.pts k := hpdef ▸ hpeq
  rw [vadd_eq_add] at hveq
  linear_combination (norm := module) hveq

theorem mem_convexHull_max_affine (f : Plane →ᵃ[ℝ] ℝ) (c : ℝ) (s : Finset Plane)
    (hle : ∀ v ∈ s, f v ≤ c) {x : Plane} (hx : x ∈ convexHull ℝ (s : Set Plane)) (hfx : f x = c) :
    x ∈ convexHull ℝ ((s.filter (fun v => f v = c) : Finset Plane) : Set Plane) := by
  classical
  rw [Finset.convexHull_eq] at hx
  obtain ⟨w, hw0, hw1, hcm⟩ := hx
  have hcomb : ∑ v ∈ s, w v • v = x := by
    rw [← hcm, Finset.centerMass_eq_of_sum_1 _ _ hw1]; rfl
  have hfaff : ∀ y : Plane, f y = f 0 + f.linear y := by
    intro y
    have h1 : f (y +ᵥ (0:Plane)) = f.linear y +ᵥ f 0 := AffineMap.map_vadd f 0 y
    rw [add_comm]; simpa using h1
  have hdef : ∑ v ∈ s, w v * (c - f v) = 0 := by
    have hfsum : ∑ v ∈ s, w v * f v = c := by
      have hkey : f (∑ v ∈ s, w v • v) = ∑ v ∈ s, w v * f v := by
        rw [hfaff (∑ v ∈ s, w v • v), map_sum]
        simp only [map_smul, smul_eq_mul]
        have heq2 : ∑ v ∈ s, w v * f.linear v = ∑ v ∈ s, w v * (f v - f 0) := by
          apply Finset.sum_congr rfl
          intro v _
          rw [hfaff v]; ring
        rw [heq2]
        have heq3 : ∑ v ∈ s, w v * (f v - f 0) = ∑ v ∈ s, w v * f v - (∑ v ∈ s, w v) * f 0 := by
          rw [Finset.sum_mul]
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun v _ => by ring)
        rw [heq3, hw1]; ring
      rw [hcomb] at hkey
      rw [← hkey, hfx]
    calc ∑ v ∈ s, w v * (c - f v)
        = (∑ v ∈ s, w v) * c - ∑ v ∈ s, w v * f v := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun v _ => by ring)
      _ = 0 := by rw [hw1, hfsum]; ring
  have hterm : ∀ v ∈ s, w v * (c - f v) = 0 := by
    refine (Finset.sum_eq_zero_iff_of_nonneg ?_).mp hdef
    intro v hv
    exact mul_nonneg (hw0 v hv) (by linarith [hle v hv])
  have hsupp : ∀ v ∈ s, w v ≠ 0 → f v = c := by
    intro v hv hne
    rcases mul_eq_zero.mp (hterm v hv) with h | h
    · exact absurd h hne
    · linarith
  have hzero : ∀ v ∈ s, v ∉ s.filter (fun v => f v = c) → w v = 0 := by
    intro v hv hnot
    by_contra hne
    exact hnot (Finset.mem_filter.mpr ⟨hv, hsupp v hv hne⟩)
  have hsub : s.filter (fun v => f v = c) ⊆ s := Finset.filter_subset _ _
  have hsum1 : ∑ v ∈ s.filter (fun v => f v = c), w v = 1 := by
    rw [Finset.sum_subset hsub hzero]; exact hw1
  rw [Finset.convexHull_eq]
  refine ⟨w, ?_, hsum1, ?_⟩
  · intro v hv; exact hw0 v (Finset.mem_filter.mp hv).1
  · rw [Finset.centerMass_eq_of_sum_1 _ _ hsum1]
    have hlast : ∑ v ∈ s.filter (fun v => f v = c), w v • id v = ∑ v ∈ s, w v • v := by
      refine Finset.sum_subset hsub ?_
      intro v hv hnot; simp [hzero v hv hnot]
    rw [hlast]; exact hcomb

theorem hface_wallFun (T : Tri) (k : Fin 3) :
    ∀ y ∈ T.carrier, wallFun T k y = 0 → y ∈ segment ℝ (T.pts k) (T.pts (k+1)) := by
  intro y hy hgy
  set s : Finset Plane := {T.pts 0, T.pts 1, T.pts 2} with hs
  have hrange : Set.range T.pts = (s : Set Plane) := by
    rw [hs]
    ext x
    simp only [Set.mem_range, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i <;> simp
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  have hxs : y ∈ convexHull ℝ (s : Set Plane) := by
    rw [← hrange]; exact hy
  have hle : ∀ v ∈ s, wallFun T k v ≤ 0 := by
    intro v hv
    have hvmem : v ∈ Set.range T.pts := by rw [hrange]; exact hv
    obtain ⟨i, rfl⟩ := hvmem
    exact wallFun_le T k (subset_convexHull ℝ _ (Set.mem_range_self i))
  have hmax := mem_convexHull_max_affine (wallFun T k) 0 s hle hxs hgy
  have hbT : ∀ i : Fin 3, (T.basis : Fin 3 → Plane) i = T.pts i := fun i => rfl
  have hcoord_eq0 : ∀ i : Fin 3, T.basis.coord i (T.pts i) = 1 := fun i => by
    rw [← hbT i, AffineBasis.coord_apply_eq]
  have hwall_ne : ∀ i : Fin 3, wallFun T i (T.pts (i+2)) ≠ 0 := by
    intro i
    show -(T.basis.coord (i+2)) (T.pts (i+2)) ≠ 0
    rw [hcoord_eq0]
    norm_num
  have hfilter : s.filter (fun v => wallFun T k v = 0) = {T.pts k, T.pts (k+1)} := by
    rw [hs]
    ext v
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hv, hgv⟩
      rcases hv with rfl | rfl | rfl <;> fin_cases k <;>
        first
          | (left; rfl) | (right; rfl)
          | (exact absurd hgv (hwall_ne _))
    · rintro (rfl | rfl)
      · refine ⟨?_, wallFun_eq_zero T k (left_mem_segment ℝ _ _)⟩
        fin_cases k <;> simp
      · refine ⟨?_, wallFun_eq_zero T k (right_mem_segment ℝ _ _)⟩
        fin_cases k <;> simp
  rw [hfilter] at hmax
  rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair] at hmax
  exact hmax
end PackMod_25_04

section PackMod_25_05
open scoped BigOperators
open Finset

namespace Erdos634.LemmaSR1p

open DirichletCharacter
open Erdos634.LemmaSC (bracket)
open Erdos634.LemmaSElim (classSum)
open Erdos634.LemmaSFC (fullPts card_N)
open Erdos634.LemmaSN (pred_dvd)
open Erdos634.LemmaSGprime (Sp tau Sp_pp)
open Erdos634.LemmaSGpp (SpPP)

theorem modEq_of_components {m : ℕ} (hm : m ≠ 0) {z : ℤ}
    (h : ∀ q ∈ m.primeFactors, z ≡ 1 [ZMOD (q : ℤ) ^ m.factorization q]) : z ≡ 1 [ZMOD m] := by
  rw [Int.modEq_iff_dvd, Int.natCast_dvd]
  by_cases hN : (1 - z).natAbs = 0
  · rw [hN]; exact dvd_zero _
  rw [← Nat.factorization_le_iff_dvd hm hN, Finsupp.le_def]
  intro q
  by_cases hq : q ∈ m.primeFactors
  · have hqp := Nat.prime_of_mem_primeFactors hq
    have h1 := Int.ModEq.dvd (h q hq)
    rw [show ((q : ℤ) ^ m.factorization q) = ((q ^ m.factorization q : ℕ) : ℤ) by push_cast; rfl,
      Int.natCast_dvd] at h1
    exact (hqp.pow_dvd_iff_le_factorization hN).1 h1
  · rw [Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])]; exact Nat.zero_le _

section R1p
variable {p r m : ℕ} [hp : Fact p.Prime] [NeZero m]

theorem lemmaR1prime (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) (hm4 : (HMod.hMod (m) (4)) ≠ 2)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℕ) (e : ι → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0)
    (x y t : ℕ) (himg : univ.image a = {x, y, t}) (hsum : x + y + t = p ^ r * m)
    (htpos : 0 < t) (hpx : ¬ p ∣ x) (hpy : ¬ p ∣ y) (hpt : p ∣ t) (hxm : x.Coprime m)
    (hym : y.Coprime m) (hxy : x ≠ y) (hβ : (y : ZMod (p ^ r)) = -(x : ZMod (p ^ r))) :
    classSum a e x = 0 ∧ classSum a e y = 0 := by
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hmem : ∀ w, w ∈ univ.image a ↔ w = x ∨ w = y ∨ w = t := by
    intro w; rw [himg]; simp
  have hx : x ∈ fullPts p m a := mem_filter.2 ⟨(hmem x).2 (Or.inl rfl), hpx, hxm⟩
  have hy : y ∈ fullPts p m a := mem_filter.2 ⟨(hmem y).2 (Or.inr (Or.inl rfl)), hpy, hym⟩
  have hsub : ∀ w ∈ fullPts p m a, w = x ∨ w = y := by
    intro w hw
    have hwf := mem_filter.1 hw
    rcases (hmem w).1 hwf.1 with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · subst h; exact absurd hpt hwf.2.1
  have hsep : ∀ w ∈ fullPts p m a, w ≠ x → w ≠ y → classSum a e w ≠ 0 →
      (w : ZMod (p ^ r)) ≠ x ∧ (w : ZMod (p ^ r)) ≠ -x := by
    intro w hw hwx hwy; rcases hsub w hw with h | h <;> contradiction
  have hN : 2 * ((fullPts p m a).image (fun y : ℕ => (y : ZMod (p ^ r)))).card <
      (univ.filter (fun v : (ZMod (p ^ r))ˣ => ZMod.unitsMap (pred_dvd p r) v = 1)).card := by
    have hc : ((fullPts p m a).image (fun y : ℕ => (y : ZMod (p ^ r)))).card ≤ 2 := by
      refine (card_le_card (?_ : _ ⊆ ({(x : ZMod (p ^ r)), -(x : ZMod (p ^ r))} : Finset _))).trans
        ((card_insert_le _ _).trans (by simp))
      intro u hu
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hu
      rcases hsub w hw with rfl | rfl <;> simp [hβ]
    rw [card_N hr]; split_ifs <;> omega
  have hdie : ∀ w ∈ univ.image a, w ≠ x → w ≠ y → ¬ p ∣ w → classSum a e w ≠ 0 → False := by
    intro w hw hwx hwy hpw _
    rcases (hmem w).1 hw with h | h | h
    · exact hwx h
    · exact hwy h
    · exact hpw (h ▸ hpt)
  
  set z : ℤ := ((((x : ZMod m) * ((-1 : ZMod m) * (y : ZMod m))⁻¹)).val : ℤ)
  have hsyu : IsUnit ((-1 : ZMod m) * (y : ZMod m)) :=
    isUnit_one.neg.mul ((ZMod.isUnit_iff_coprime y m).2 hym)
  have hz : z * (-1 * y) ≡ x [ZMOD m] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simp only [z, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_neg, Int.cast_one]
    rw [mul_assoc, ZMod.inv_mul_of_unit _ hsyu, mul_one]
  have hkey := Erdos634.LemmaSL.fc_key hp7 hr hpm a e hP x y hx hy hxy (-1) (Or.inr rfl)
    (by rw [hβ]; push_cast; ring) hsep hN
  rcases Erdos634.LemmaSL.rel_Gprime hm4 _ _ x y hxm hym (-1) (Or.inr rfl) z hz hkey with h | ⟨hSp, -⟩
  · exact h
  
  have hg1 : ¬ z ≡ 1 [ZMOD m] := by
    intro h1
    have hxy0 : ((x + y : ℕ) : ZMod m) = 0 := by
      have := (ZMod.intCast_eq_intCast_iff _ _ _).2 (h1.mul_right (-1 * (y : ℤ)) |>.symm.trans hz)
      push_cast at this; push_cast; linear_combination -this
    have hxyP : ((x + y : ℕ) : ZMod (p ^ r)) = 0 := by push_cast; rw [hβ]; ring
    rw [ZMod.natCast_eq_zero_iff] at hxy0 hxyP
    have hn : p ^ r * m ∣ x + y :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd (Erdos634.LemmaSPhi.cop_pr hpm) hxyP hxy0
    have := Nat.le_of_dvd (by
      rcases Nat.eq_zero_or_pos x with h | h
      · exact absurd (h ▸ dvd_zero p) hpx
      · omega) hn
    omega
  obtain ⟨q, hq, hbad⟩ : ∃ q ∈ m.primeFactors, ¬ z ≡ 1 [ZMOD (q : ℤ) ^ m.factorization q] := by
    by_contra hno; push Not at hno
    exact hg1 (modEq_of_components (NeZero.ne m) hno)
  have hqp := Nat.prime_of_mem_primeFactors hq
  set v := m.factorization q
  have hv : 1 ≤ v := (hqp.dvd_iff_one_le_factorization (NeZero.ne m)).1 (Nat.dvd_of_mem_primeFactors hq)
  have hspp : SpPP q v z := hSp q hq
  set m' := m / q ^ v
  have hmm' : m = q ^ v * m' := (Nat.ordProj_mul_ordCompl_eq_self m q).symm
  have hqm' : ¬ q ∣ m' := Nat.not_dvd_ordCompl hqp (NeZero.ne m)
  rcases hspp with h | ⟨rfl, hv1, -⟩ | ⟨rfl, hv2, -⟩
  · exact absurd h hbad
  · exact Erdos634.LemmaSL.lemmaL hp7 hr hpm (q := 3) (v := v) (v' := 0) (m' := m') (Or.inr rfl) hv
      hqm' hmm' hm4 (Or.inl rfl) a e hP x y hx hy hxy (-1) (Or.inr rfl) (by rw [hβ]; push_cast; ring)
      hsep hN z hz hbad (fun w hw h1 h2 h3 h4 _ => hdie w hw h1 h2 h3 h4)
  · rcases Nat.lt_or_ge v 3 with h3 | h3
    · exact Erdos634.LemmaSL.lemmaL hp7 hr hpm (q := 2) (v := v) (v' := 0) (m' := m') (Or.inl rfl) hv
        hqm' hmm' hm4 (Or.inl rfl) a e hP x y hx hy hxy (-1) (Or.inr rfl)
        (by rw [hβ]; push_cast; ring) hsep hN z hz hbad (fun w hw h1 h2 h3 h4 _ => hdie w hw h1 h2 h3 h4)
    · exact Erdos634.LemmaSL.lemmaL hp7 hr hpm (q := 2) (v := v) (v' := v - 1) (m' := m') (Or.inl rfl)
        hv hqm' hmm' hm4 (Or.inr ⟨rfl, rfl, h3⟩) a e hP x y hx hy hxy (-1) (Or.inr rfl)
        (by rw [hβ]; push_cast; ring) hsep hN z hz hbad (fun w hw h1 h2 h3 h4 _ => hdie w hw h1 h2 h3 h4)

end R1p

theorem consequence_R1p_105 (e : Fin 3 → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (7 ^ 1 * 15), χ.Odd → 7 ^ 1 ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ ((![2, 68, 35] : Fin 3 → ℕ) j) = 0) :
    classSum ![2, 68, 35] e 2 = 0 ∧ classSum ![2, 68, 35] e 68 = 0 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact lemmaR1prime (p := 7) (r := 1) (m := 15) (by norm_num) le_rfl (by norm_num) (by norm_num)
    _ e hP 2 68 35 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by decide)

end Erdos634.LemmaSR1p
end PackMod_25_05

section PackMod_25_06
open scoped Classical

namespace Erdos634.Geometry

variable {N : ℕ}

set_option maxHeartbeats 4000000 in
theorem Row13.setup (D : CongruentDissection N) {α β a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = α + β) (hP1 : D.target.angleAt 1 = α + β) :
    ∃ (s : ℝ) (K : ℤ), 0 < s ∧ s < 1 ∧ 0 < c ∧ a = s * c ∧ b = (1 - s ^ 2) * c ∧
      D.target.oppLen 1 = D.target.oppLen 0 ∧ D.target.oppLen 2 = s * D.target.oppLen 0 ∧
      (K : ℝ) * c * (1 - s) = D.target.oppLen 0 ∧
      (N : ℝ) * (1 + s) = (K : ℝ) ^ 2 * (1 - s) := by
  have hP2 : D.target.angleAt 2 = α := by
    have := D.target.angleAt_sum; rw [hP0, hP1] at this; linarith
  obtain ⟨K, M, -, -, -, -, hK, hM⟩ := Row13.boundary D hα hrel h hP0 hP1 hP2
  obtain ⟨σ, h0, o0, h1, o1, h2, o2⟩ := h
  obtain ⟨tγ, tα, tβ, -⟩ := threeAlpha_sin_table hrel
  have ls1 := D.model.lawSin (σ 0) (σ 2)
  have ls2 := D.model.lawSin (σ 1) (σ 2)
  rw [h0, o2, h2, o0, tα, tγ] at ls1
  rw [h1, o2, h2, o1, tβ, tγ] at ls2
  have hαpos : 0 < α := h0 ▸ D.model.angleAt_pos' (σ 0)
  have hβpos : 0 < β := h1 ▸ D.model.angleAt_pos' (σ 1)
  have hπ := Real.pi_pos
  have hAB : Real.sin (α + β) = Real.cos (α / 2) := by
    rw [show α + β = Real.pi - (2 * α + β) by linarith, Real.sin_pi_sub, tγ]
  have lt0 := D.target.lawSin 0 2
  have lt1 := D.target.lawSin 1 2
  rw [hP0, hP2, hAB, tα] at lt0
  rw [hP1, hP2, hAB, tα] at lt1
  have hco : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hs0 : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hs1 : Real.sin (α / 2) < 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hc : 0 < c := o2 ▸ D.model.oppLen_pos (σ 2)
  have hX : 0 < D.target.oppLen 0 := D.target.oppLen_pos 0
  set u := Real.sin (α / 2) with hudef
  set co := Real.cos (α / 2) with hcodef
  set X := D.target.oppLen 0 with hXdef
  set X₁ := D.target.oppLen 1 with hX1def
  set Y := D.target.oppLen 2 with hYdef
  have ha : a = 2 * u * c := mul_left_cancel₀ hco.ne' (by linear_combination (-1 : ℝ) * ls1)
  have hb : b = (1 - 4 * u ^ 2) * c := mul_left_cancel₀ hco.ne' (by linear_combination (-1 : ℝ) * ls2)
  
  have hY : Y = 2 * u * X := mul_left_cancel₀ hco.ne' (by linear_combination lt0)
  have hY1 : Y = 2 * u * X₁ := mul_left_cancel₀ hco.ne' (by linear_combination lt1)
  have hX1 : X₁ = X := mul_left_cancel₀ (mul_pos two_pos hs0).ne' (by linear_combination hY - hY1)
  rw [hX1, hY, ha, hb] at hK hM
  
  have hKc : (K : ℝ) * c * (1 - 2 * u) = X := by
    have e : (2 + 2 * u) * ((K : ℝ) * c * (1 - 2 * u) - X) = 0 := by linear_combination hK
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by linarith))
  have hMc : (M : ℝ) * c * (1 + 2 * u) = X := by
    have e : (2 - 2 * u) * ((M : ℝ) * c * (1 + 2 * u) - X) = 0 := by linear_combination hM
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by linarith))
  
  have hKpos : (0 : ℝ) < K := by
    by_contra hn; push Not at hn
    have := mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hn hc.le)
      (by linarith : (0 : ℝ) ≤ 1 - 2 * u)
    linarith
  have hXpos : 0 < X := hX
  have hA := D.abs_detTri_target
  have hsq : Erdos634.AreaDet.detTri D.target ^ 2
      = (N : ℝ) ^ 2 * Erdos634.AreaDet.detTri D.model ^ 2 := by
    rw [← sq_abs (Erdos634.AreaDet.detTri D.target), hA, mul_pow, sq_abs]
  have hT := D.target.four_detTri_sq_symm
  have hMo := D.model.four_detTri_sq_symm
  rw [Tri.sum_pow_perm' D.model 2 σ, Tri.sum_pow_perm' D.model 4 σ, o0, o1, o2] at hMo
  rw [Fin.sum_univ_three, Fin.sum_univ_three, ← hXdef, ← hX1def, ← hYdef, hX1, hY] at hT
  rw [ha, hb] at hMo
  have hs0' : 0 < 2 * u := by linarith
  have hs1' : 2 * u < 1 := by linarith
  have hkey : (2 * u) ^ 2 * (4 - (2 * u) ^ 2) *
      ((X ^ 2 - N * c ^ 2 * (1 - (2 * u) ^ 2)) * (X ^ 2 + N * c ^ 2 * (1 - (2 * u) ^ 2))) = 0 := by
    linear_combination (-1 : ℝ) * hT + (N : ℝ) ^ 2 * hMo + 4 * hsq
  have hlt1 : (2 * u) ^ 2 < 1 := pow_lt_one₀ hs0'.le hs1' (by norm_num)
  have hG : 0 < (2 * u) ^ 2 * (4 - (2 * u) ^ 2) :=
    mul_pos (pow_pos hs0' 2) (by linarith)
  have hpos2 : 0 < X ^ 2 + N * c ^ 2 * (1 - (2 * u) ^ 2) := add_pos_of_pos_of_nonneg (pow_pos hXpos 2)
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg c)) (by linarith))
  have hArea : X ^ 2 = N * c ^ 2 * (1 - (2 * u) ^ 2) := by
    rcases mul_eq_zero.mp hkey with e | e
    · exact absurd e hG.ne'
    · rcases mul_eq_zero.mp e with e' | e'
      · linarith
      · exact absurd e' hpos2.ne'
  have hfin : c ^ 2 * (1 - 2 * u) * ((N : ℝ) * (1 + 2 * u) - (K : ℝ) ^ 2 * (1 - 2 * u)) = 0 := by
    have : ((K : ℝ) * c * (1 - 2 * u)) ^ 2 = N * c ^ 2 * (1 - (2 * u) ^ 2) := by rw [hKc]; exact hArea
    linear_combination (-1 : ℝ) * this
  have hne : c ^ 2 * (1 - 2 * u) ≠ 0 := by
    have : 0 < 1 - 2 * u := by linarith
    exact (mul_pos (pow_pos hc 2) this).ne'
  refine ⟨2 * u, K, hs0', hs1', hc, ha, by rw [hb]; ring, hX1, hY, hKc, ?_⟩
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfin).resolve_left hne)

end Erdos634.Geometry
end PackMod_25_06

section PackMod_25_07
namespace Erdos634.Geometry

open Erdos634

private lemma fin3_add3_eq (k : Fin 3) : k + 3 = k := by fin_cases k <;> decide
private lemma fin3_kp2_add1_eq (k : Fin 3) : k + 2 + 1 = k + 3 := by fin_cases k <;> decide
private lemma fin3_kp3_eq (k : Fin 3) : k + 2 + 1 = k := by fin_cases k <;> decide

theorem tri_adjacent_edges_inter_vertex (T : Tri) (k : Fin 3) {X : Plane}
    (hek : X ∈ T.edge k) (hek1 : X ∈ T.edge (k + 1)) :
    X = T.pts (k + 1) := by
  
  have hc_kp2 : T.basis.coord (k + 2) X = 0 := by
    have := Erdos634.SideWall.wallFun_eq_zero T k hek
    simp [Erdos634.SideWall.wallFun] at this
    linarith
  
  
  have hc_k : T.basis.coord k X = 0 := by
    have h := Erdos634.SideWall.wallFun_eq_zero T (k + 1) hek1
    simp [Erdos634.SideWall.wallFun] at h
    
    have heq : ((k : Fin 3) + 1 + 2 : Fin 3) = k := by fin_cases k <;> decide
    rw [← heq]; linarith
  
  have hsum : ∑ i, T.basis.coord i X = 1 := T.basis.sum_coord_apply_eq_one X
  have hc_kp1 : T.basis.coord (k + 1) X = 1 := by
    rw [Fin.sum_univ_three] at hsum
    
    
    fin_cases k <;> simp_all
  
  have hrec : ∑ i, T.basis.coord i X • T.pts i = X :=
    T.basis.linear_combination_coord_eq_self X
  rw [← hrec, Fin.sum_univ_three]
  fin_cases k <;> simp_all [zero_smul, one_smul, zero_add, add_zero]

end Erdos634.Geometry
end PackMod_25_07

