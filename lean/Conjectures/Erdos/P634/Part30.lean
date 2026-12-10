import Mathlib
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Conjectures.Erdos.P634.Part07
import Conjectures.Erdos.P634.Part12
import Conjectures.Erdos.P634.Part13
import Conjectures.Erdos.P634.Part15
import Conjectures.Erdos.P634.Part19
import Conjectures.Erdos.P634.Part25
import Conjectures.Erdos.P634.Part26
import Conjectures.Erdos.P634.Part27
import Conjectures.Erdos.P634.Part28
import Conjectures.Erdos.P634.Part29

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

section PackMod_30_01
open Erdos634.Geometry

namespace Erdos634.Geometry

theorem Tri.Congruent.cornerAngle_perm {T U : Tri} (h : T.Congruent U) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ k : Fin 3,
      cornerAngle (U.pts (σ k + 1)) (U.pts (σ k)) (U.pts (σ k + 2))
        = cornerAngle (T.pts (k + 1)) (T.pts k) (T.pts (k + 2)) := by
  obtain ⟨f, σ, hf⟩ := h
  refine ⟨σ, fun k => ?_⟩
  
  have hmap : cornerAngle (U.pts (σ (k + 1))) (U.pts (σ k)) (U.pts (σ (k + 2)))
      = cornerAngle (T.pts (k + 1)) (T.pts k) (T.pts (k + 2)) := by
    rw [← hf (k + 1), ← hf k, ← hf (k + 2)]
    rw [Erdos634.Geometry.cornerAngle, Erdos634.Geometry.cornerAngle]
    rw [show (f : Plane → Plane) = f.toRealAffineIsometryEquiv from
      (IsometryEquiv.coeFn_toRealAffineIsometryEquiv f).symm]
    exact f.toRealAffineIsometryEquiv.toAffineIsometry.angle_map _ _ _
  
  have hidx : ∀ x y z : Fin 3, x ≠ y → x ≠ z → y ≠ z →
      (y = x + 1 ∧ z = x + 2) ∨ (y = x + 2 ∧ z = x + 1) := by decide
  have hne : ∀ x : Fin 3, x ≠ x + 1 ∧ x ≠ x + 2 ∧ x + 1 ≠ x + 2 := by decide
  obtain ⟨h1, h2, h12⟩ := hne k
  rcases hidx (σ k) (σ (k + 1)) (σ (k + 2))
      (fun he => h1 (σ.injective he)) (fun he => h2 (σ.injective he))
      (fun he => h12 (σ.injective he)) with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · rw [← ha, ← hb]; exact hmap
  · rw [← ha, ← hb]
    rw [Erdos634.Geometry.cornerAngle, EuclideanGeometry.angle_comm]
    exact hmap

theorem Tri.Congruent.corner_count_eq_one {T U : Tri} (h : T.Congruent U)
    (hdist : ∀ k l : Fin 3,
      cornerAngle (T.pts (k + 1)) (T.pts k) (T.pts (k + 2))
        = cornerAngle (T.pts (l + 1)) (T.pts l) (T.pts (l + 2)) → k = l)
    (k : Fin 3) :
    ({j | cornerAngle (U.pts (j + 1)) (U.pts j) (U.pts (j + 2))
        = cornerAngle (T.pts (k + 1)) (T.pts k) (T.pts (k + 2))} : Finset (Fin 3)).card = 1 := by
  classical
  obtain ⟨σ, hperm⟩ := h.cornerAngle_perm
  refine Finset.card_eq_one.mpr ⟨σ k, ?_⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro hj
    have hm := hperm (σ.symm j)
    rw [Equiv.apply_symm_apply] at hm
    have : cornerAngle (T.pts (σ.symm j + 1)) (T.pts (σ.symm j)) (T.pts (σ.symm j + 2))
        = cornerAngle (T.pts (k + 1)) (T.pts k) (T.pts (k + 2)) := by rw [← hm]; exact hj
    have hk := hdist _ _ this
    rw [← hk, Equiv.apply_symm_apply]
  · intro hj; subst hj; exact hperm k

theorem congruentDissection_corner_total {N : ℕ} (D : CongruentDissection N)
    (hdist : ∀ k l : Fin 3,
      cornerAngle (D.model.pts (k + 1)) (D.model.pts k) (D.model.pts (k + 2))
        = cornerAngle (D.model.pts (l + 1)) (D.model.pts l) (D.model.pts (l + 2)) → k = l)
    (k : Fin 3) :
    ∑ i : Fin N, ({j | cornerAngle ((D.tile i).pts (j + 1)) ((D.tile i).pts j)
          ((D.tile i).pts (j + 2))
        = cornerAngle (D.model.pts (k + 1)) (D.model.pts k) (D.model.pts (k + 2))}
        : Finset (Fin 3)).card = N := by
  classical
  rw [Finset.sum_congr rfl (fun i _ => ((D.tiles_congruent i).symm).corner_count_eq_one hdist k)]
  simp

open Classical in

noncomputable def cornerPts {N : ℕ} (D : Dissection N) : Finset Plane :=
  Finset.univ.biUnion (fun i : Fin N => Finset.univ.image (fun j : Fin 3 => (D.tile i).pts j))

theorem mem_cornerPts {N : ℕ} (D : Dissection N) (i : Fin N) (j : Fin 3) :
    (D.tile i).pts j ∈ cornerPts D := by
  classical
  refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ?_⟩
  exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩

theorem tile_corner_card {N : ℕ} (D : Dissection N) (i : Fin N) (θ : ℝ)
    (h0 : θ ≠ 0) (hpi : θ ≠ Real.pi) (h2pi : θ ≠ 2 * Real.pi) :
    ({j | cornerAngle ((D.tile i).pts (j + 1)) ((D.tile i).pts j) ((D.tile i).pts (j + 2)) = θ}
        : Finset (Fin 3)).card
      = ({v ∈ cornerPts D | (D.tile i).localAngle v = θ} : Finset Plane).card := by
  classical
  have himg : ({v ∈ cornerPts D | (D.tile i).localAngle v = θ} : Finset Plane)
      = ({j | cornerAngle ((D.tile i).pts (j + 1)) ((D.tile i).pts j) ((D.tile i).pts (j + 2)) = θ}
          : Finset (Fin 3)).image (D.tile i).pts := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, hang⟩
      rcases Erdos634.PinPlumbing.localAngle_cases (D.tile i) v with
        ⟨j, hj, hval⟩ | h | h | h
      · exact ⟨j, by rw [← hval]; exact hang, hj.symm⟩
      · exact absurd (h ▸ hang) (Ne.symm h2pi)
      · exact absurd (h ▸ hang) (Ne.symm hpi)
      · exact absurd (h ▸ hang) (Ne.symm h0)
    · rintro ⟨j, hj, rfl⟩
      exact ⟨mem_cornerPts D i j, by rw [Erdos634.Geometry.Tri.localAngle_vertex]; exact hj⟩
  rw [himg, Finset.card_image_of_injective _ (D.tile i).indep.injective]

theorem corner_double_count {N : ℕ} (D : Dissection N) (θ : ℝ)
    (h0 : θ ≠ 0) (hpi : θ ≠ Real.pi) (h2pi : θ ≠ 2 * Real.pi) :
    ∑ i : Fin N,
        ({j | cornerAngle ((D.tile i).pts (j + 1)) ((D.tile i).pts j) ((D.tile i).pts (j + 2)) = θ}
          : Finset (Fin 3)).card
      = ∑ v ∈ cornerPts D, ({i | (D.tile i).localAngle v = θ} : Finset (Fin N)).card := by
  classical
  rw [Finset.sum_congr rfl (fun i _ => tile_corner_card D i θ h0 hpi h2pi)]
  simp only [Finset.card_filter]
  exact Finset.sum_comm

theorem congruentDissection_corner_balance {N : ℕ} (D : CongruentDissection N)
    (hdist : ∀ k l : Fin 3,
      cornerAngle (D.model.pts (k + 1)) (D.model.pts k) (D.model.pts (k + 2))
        = cornerAngle (D.model.pts (l + 1)) (D.model.pts l) (D.model.pts (l + 2)) → k = l)
    (k : Fin 3)
    (h0 : cornerAngle (D.model.pts (k + 1)) (D.model.pts k) (D.model.pts (k + 2)) ≠ 0)
    (hpi : cornerAngle (D.model.pts (k + 1)) (D.model.pts k) (D.model.pts (k + 2)) ≠ Real.pi)
    (h2pi : cornerAngle (D.model.pts (k + 1)) (D.model.pts k) (D.model.pts (k + 2))
      ≠ 2 * Real.pi) :
    ∑ v ∈ cornerPts D.toDissection,
        ({i | (D.tile i).localAngle v
          = cornerAngle (D.model.pts (k + 1)) (D.model.pts k) (D.model.pts (k + 2))}
          : Finset (Fin N)).card = N := by
  classical
  rw [← corner_double_count D.toDissection _ h0 hpi h2pi]
  exact congruentDissection_corner_total D hdist k

theorem congruentDissection_localAngle_mem_all {N : ℕ} (D : CongruentDissection N) (α β γ : ℝ)
    (hα : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (v : Plane) (i : Fin N) :
    (D.tile i).localAngle v ∈ ({α, β, γ, Real.pi, 2 * Real.pi, 0} : Finset ℝ) := by
  classical
  rcases Erdos634.PinPlumbing.localAngle_cases (D.tile i) v with
    ⟨j, -, hval⟩ | h2pi | hpi | h0
  · obtain ⟨k, hk⟩ := congruent_corner_angles (D.tiles_congruent i).symm j
    rw [hval, hk]
    have hall : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2 := by decide
    have hk3 := hall k
    rcases hk3 with rfl | rfl | rfl
    · rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, hα]; simp
    · rw [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, hβ]; simp
    · rw [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, hγ]; simp
  · rw [h2pi]; simp
  · rw [hpi]; simp
  · rw [h0]; simp

theorem congruentDissection_interior_figure_cases {N : ℕ} (D : CongruentDissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα2π : α ≠ 2 * Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ2π : β ≠ 2 * Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ2π : γ ≠ 2 * Real.pi) (hγ0 : γ ≠ 0)
    (hπ2π : Real.pi ≠ 2 * Real.pi) (hπ0 : Real.pi ≠ 0) (h2π0 : 2 * Real.pi ≠ 0)
    (hmα : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hmβ : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hmγ : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {v : Plane} (hv : v ∈ interior D.target.carrier) :
    (({i | (D.tile i).localAngle v = 2 * Real.pi} : Finset (Fin N)).card = 1 ∧
      ({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 0 ∧
      ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 0 ∧
      ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 0 ∧
      ({i | (D.tile i).localAngle v = Real.pi} : Finset (Fin N)).card = 0) ∨
    (({i | (D.tile i).localAngle v = 2 * Real.pi} : Finset (Fin N)).card = 0 ∧
      ({i | (D.tile i).localAngle v = Real.pi} : Finset (Fin N)).card = 2 ∧
      ({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 0 ∧
      ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 0 ∧
      ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 0) ∨
    (({i | (D.tile i).localAngle v = 2 * Real.pi} : Finset (Fin N)).card = 0 ∧
      ({i | (D.tile i).localAngle v = Real.pi} : Finset (Fin N)).card = 1 ∧
      ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 3 ∧
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 2 ∧
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 0) ∨
       (({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 1 ∧
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 1 ∧
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 1))) ∨
    (({i | (D.tile i).localAngle v = 2 * Real.pi} : Finset (Fin N)).card = 0 ∧
      ({i | (D.tile i).localAngle v = Real.pi} : Finset (Fin N)).card = 0 ∧
      ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 6 ∧
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 4 ∧
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 0) ∨
       (({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 4 ∧
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 3 ∧
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 1) ∨
       (({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 2 ∧
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 2 ∧
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 2) ∨
       (({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 0 ∧
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 1 ∧
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 3))) := by
  classical
  have hvals : ∀ i, (D.tile i).localAngle v ∈ ({α, β, γ, Real.pi, 2 * Real.pi, 0} : Finset ℝ) :=
    fun i => congruentDissection_localAngle_mem_all D α β γ hmα hmβ hmγ v i
  have hsum := Erdos634.VertexFigureReal.interior_multiplicities_cards D.toDissection α β γ
    hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0 hγπ hγ2π hγ0 hπ2π hπ0 h2π0 hv hvals
  exact Erdos634.VertexFigureReal.interior_figure_cases_gen hγdef hrel hirr _ _ _ _ _ hsum

theorem congruentDissection_localAngle_mem_at_corner {N : ℕ} (D : CongruentDissection N)
    (α β γ : ℝ)
    (hmα : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hmβ : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hmγ : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    {v : Plane} (j : Fin N) (m : Fin 3) (hvj : (D.tile j).pts m = v) (i : Fin N) :
    (D.tile i).localAngle v ∈ ({α, β, γ, Real.pi, 0} : Finset ℝ) := by
  classical
  have hmemj : v ∈ (D.tile j).carrier := by
    rw [← hvj, Erdos634.Geometry.Tri.carrier]; exact subset_convexHull ℝ _ ⟨m, rfl⟩
  have hnotint : v ∉ interior (D.tile i).carrier := by
    by_cases hij : i = j
    · subst hij; rw [← hvj]; exact Erdos634.Geometry.Dissection.target_vertex_not_interior _ m
    · exact fun hint =>
        Erdos634.RouteOne.Dissection.not_mem_interior_of_mem D.toDissection (Ne.symm hij) hmemj hint
  have h2pi := Erdos634.Geometry.Dissection.localAngle_ne_two_pi_of_not_mem_interior hnotint
  have hmem := congruentDissection_localAngle_mem_all D α β γ hmα hmβ hmγ v i
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
  rcases hmem with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact absurd h h2pi
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

theorem frontier_junction_is_vertex {N : ℕ} (D : Dissection N) {v : Plane}
    (hv : v ∈ frontier D.target.carrier)
    (hns : ({i | (D.tile i).localAngle v = Real.pi} : Finset (Fin N)).card = 0) :
    ∃ (j : Fin N) (m : Fin 3), (D.tile j).pts m = v := by
  classical
  have hvt : v ∈ D.target.carrier := (D.target.isCompact.isClosed.closure_eq ▸ hv.1)
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (show v ∈ ⋃ i, (D.tile i).carrier by rw [D.covers]; exact hvt)
  rcases Erdos634.PinPlumbing.localAngle_cases (D.tile j) v with
    ⟨m, hm, -⟩ | h2pi | hpi | h0
  · exact ⟨j, m, hm.symm⟩
  · exfalso
    have hint : v ∈ interior (D.tile j).carrier := by
      rw [Erdos634.Geometry.Tri.localAngle] at h2pi
      split at h2pi
      · rename_i hvx
        have hle := EuclideanGeometry.angle_le_pi ((D.tile j).pts (hvx.choose + 1))
          ((D.tile j).pts hvx.choose) ((D.tile j).pts (hvx.choose + 2))
        rw [Erdos634.Geometry.cornerAngle] at h2pi
        rw [h2pi] at hle; linarith [Real.pi_pos]
      · split at h2pi
        · rename_i hpos
          exact (D.tile j).mem_interior_iff_coord_pos v |>.mpr hpos
        · split at h2pi
          · have := Real.pi_pos; linarith
          · have := Real.pi_pos; linarith
    exact hv.2 (interior_mono (tile_subset_target D j) hint)
  · exfalso
    have : j ∈ ({i | (D.tile i).localAngle v = Real.pi} : Finset (Fin N)) := by simp [hpi]
    rw [Finset.card_eq_zero] at hns
    simp [hns] at this
  · exact absurd h0 (Erdos634.MarchFlank.localAngle_ne_zero_of_mem _ hj)

theorem congruentDissection_junction_dichotomy {N : ℕ} (D : CongruentDissection N) {α β γ : ℝ}
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hmα : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hmβ : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hmγ : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {v : Plane} (hv : v ∈ frontier D.target.carrier) (hnv : v ∉ Set.range D.target.pts)
    (hns : ({i | (D.tile i).localAngle v = Real.pi} : Finset (Fin N)).card = 0) :
    (({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 3 ∧
     ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 2 ∧
     ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 0)
    ∨
    (({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 1 ∧
     ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 1 ∧
     ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 1) := by
  classical
  obtain ⟨j, m, hjm⟩ := frontier_junction_is_vertex D.toDissection hv hns
  exact Erdos634.MarchRun.junction_dichotomy D.toDissection hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0
    hπ0 hγdef hrel hirr hv hnv
    (fun i => congruentDissection_localAngle_mem_at_corner D α β γ hmα hmβ hmγ j m hjm i) hns

theorem vertex_of_localAngle_corner (T : Tri) {v : Plane} {θ : ℝ} (h : T.localAngle v = θ)
    (h0 : θ ≠ 0) (hpi : θ ≠ Real.pi) (h2pi : θ ≠ 2 * Real.pi) :
    ∃ m : Fin 3, T.pts m = v := by
  classical
  rcases Erdos634.PinPlumbing.localAngle_cases T v with ⟨m, hm, -⟩ | hb | hb | hb
  · exact ⟨m, hm.symm⟩
  · exact absurd (h.symm.trans hb) h2pi
  · exact absurd (h.symm.trans hb) hpi
  · exact absurd (h.symm.trans hb) h0

theorem congruentDissection_march_junction_real {N : ℕ} (D : CongruentDissection N)
    (o : Orientation ℝ Plane (Fin 2)) {α β γ : ℝ}
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hγ2π : γ ≠ 2 * Real.pi) (hπ0 : Real.pi ≠ 0)
    (hmα : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hmβ : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hmγ : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hβpos : 0 < β) (hαpos : 0 < α)
    {v : Plane} (hv : v ∈ frontier D.target.carrier) (hnv : v ∉ Set.range D.target.pts)
    (iγ : Fin N) (hiγ : (D.tile iγ).localAngle v = γ)
    {P Q u : Plane} {φ ψ : ℝ}
    (hu : u ≠ 0) (hP : P - v ≠ 0) (hQ : Q - v ≠ 0)
    (hφ : (o.oangle u (P - v)).toReal = φ) (hψ : (o.oangle u (Q - v)).toReal = ψ)
    (hφm : φ ∈ Set.Icc (0:ℝ) α) (hψm : ψ ∈ Set.Icc (0:ℝ) α)
    (hcorner : cornerAngle P v Q = α) :
    (({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 1 ∧
     ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 1 ∧
     ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 1 ∧
     ({i | (D.tile i).localAngle v = Real.pi} : Finset (Fin N)).card = 0)
    ∧ ((φ = 0 ∧ ψ = α) ∨ (φ = α ∧ ψ = 0)) := by
  classical
  obtain ⟨m, hm⟩ := vertex_of_localAngle_corner (D.tile iγ) hiγ hγ0 hγπ hγ2π
  exact Erdos634.JunctionWedge.march_junction_real D.toDissection o hαβ hαγ hαπ hα0 hβγ hβπ hβ0
    hγπ hγ0 hπ0 hγdef hrel hirr hβpos hαpos hv hnv
    (fun i => congruentDissection_localAngle_mem_at_corner D α β γ hmα hmβ hmγ iγ m hm i)
    iγ hiγ hu hP hQ hφ hψ hφm hψm hcorner

theorem congruentDissection_interior_figure_at_corner {N : ℕ} (D : CongruentDissection N)
    (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα2π : α ≠ 2 * Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ2π : β ≠ 2 * Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ2π : γ ≠ 2 * Real.pi) (hγ0 : γ ≠ 0)
    (hπ2π : Real.pi ≠ 2 * Real.pi) (hπ0 : Real.pi ≠ 0) (h2π0 : 2 * Real.pi ≠ 0)
    (hmα : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hmβ : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hmγ : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {v : Plane} (hv : v ∈ interior D.target.carrier)
    (j : Fin N) (m : Fin 3) (hjm : (D.tile j).pts m = v) :
    (({i | (D.tile i).localAngle v = Real.pi} : Finset (Fin N)).card = 1 ∧
      ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 3 ∧
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 2 ∧
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 0) ∨
       (({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 1 ∧
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 1 ∧
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 1))) ∨
    (({i | (D.tile i).localAngle v = Real.pi} : Finset (Fin N)).card = 0 ∧
      ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 6 ∧
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 4 ∧
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 0) ∨
       (({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 4 ∧
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 3 ∧
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 1) ∨
       (({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 2 ∧
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 2 ∧
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 2) ∨
       (({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 0 ∧
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 1 ∧
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 3))) := by
  classical
  
  have hjne : (D.tile j).localAngle v ≠ Real.pi := by
    rw [← hjm, Erdos634.Geometry.Tri.localAngle_vertex]
    obtain ⟨k, hk⟩ := congruent_corner_angles (D.tiles_congruent j).symm m
    rw [hk]
    have hall : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
    rcases hall k with rfl | rfl | rfl
    · rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, hmα]; exact hαπ
    · rw [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, hmβ]; exact hβπ
    · rw [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, hmγ]; exact hγπ
  rcases congruentDissection_interior_figure_cases D α β γ hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0
    hγπ hγ2π hγ0 hπ2π hπ0 h2π0 hmα hmβ hmγ hγdef hrel hirr hv with
    ⟨hu, -, -, -, -⟩ | ⟨-, hs2, -, -, -⟩ | ⟨-, hs1, hcase⟩ | ⟨-, hs0, hcase⟩
  · 
    exfalso
    have hpos : 0 < ({i | (D.tile i).localAngle v = 2 * Real.pi} : Finset (Fin N)).card := by
      rw [hu]; norm_num
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hmem := congruentDissection_localAngle_mem_at_corner D α β γ hmα hmβ hmγ j m hjm i
    rw [hi] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h | h | h | h
    · exact hα2π h.symm
    · exact hβ2π h.symm
    · exact hγ2π h.symm
    · exact hπ2π h.symm
    · exact h2π0 h
  · 
    exfalso
    have hlt : 1 < ({i | (D.tile i).localAngle v = Real.pi} : Finset (Fin N)).card := by
      rw [hs2]; norm_num
    obtain ⟨i, hi, i', hi', hii'⟩ := Finset.one_lt_card.mp hlt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    have hmemj : v ∈ (D.tile j).carrier := by
      rw [← hjm, Erdos634.Geometry.Tri.carrier]; exact subset_convexHull ℝ _ ⟨m, rfl⟩
    exact Erdos634.RouteOne.two_through_excludes_mem D.toDissection hv i i' j hii'
      (fun h => hjne (h ▸ hi)) (fun h => hjne (h ▸ hi')) hi hi' hmemj
  · exact Or.inl ⟨hs1, hcase⟩
  · exact Or.inr ⟨hs0, hcase⟩

theorem localAngle_at_own_vertex_mem {N : ℕ} (D : CongruentDissection N) (α β γ : ℝ)
    (hmα : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hmβ : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hmγ : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (j : Fin N) (m : Fin 3) :
    (D.tile j).localAngle ((D.tile j).pts m) = α ∨
    (D.tile j).localAngle ((D.tile j).pts m) = β ∨
    (D.tile j).localAngle ((D.tile j).pts m) = γ := by
  rw [Erdos634.Geometry.Tri.localAngle_vertex]
  obtain ⟨k, hk⟩ := congruent_corner_angles (D.tiles_congruent j).symm m
  rw [hk]
  have hall : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases hall k with rfl | rfl | rfl
  · left
    rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl]
    exact hmα
  · right; left
    rw [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl]
    exact hmβ
  · right; right
    rw [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    exact hmγ

theorem congruentDissection_boundary_figure_at_corner {N : ℕ} (D : CongruentDissection N)
    (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hmα : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hmβ : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hmγ : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    {v : Plane} (hv : v ∈ frontier D.target.carrier) (hnv : v ∉ Set.range D.target.pts)
    (j : Fin N) (m : Fin 3) (hjm : (D.tile j).pts m = v) :
    (({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 3 ∧
      ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 2 ∧
      ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 0) ∨
    (({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 1 ∧
      ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 1 ∧
      ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 1) := by
  classical
  rcases Erdos634.Geometry.Dissection.congruentDissection_boundary_figure_cases D α β γ
    hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0 hγdef hrel hirr hmα hmβ hmγ hv hnv with
    ⟨-, hα0', hβ0', hγ0'⟩ | h2 | h3
  · exfalso
    have hj := localAngle_at_own_vertex_mem D α β γ hmα hmβ hmγ j m
    rw [hjm] at hj
    rcases hj with h | h | h
    · have : j ∈ ({i | (D.tile i).localAngle v = α} : Finset (Fin N)) := by simp [h]
      rw [Finset.card_eq_zero] at hα0'; simp [hα0'] at this
    · have : j ∈ ({i | (D.tile i).localAngle v = β} : Finset (Fin N)) := by simp [h]
      rw [Finset.card_eq_zero] at hβ0'; simp [hβ0'] at this
    · have : j ∈ ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)) := by simp [h]
      rw [Finset.card_eq_zero] at hγ0'; simp [hγ0'] at this
  · exact Or.inl h2
  · exact Or.inr h3

theorem cornerPts_trichotomy {N : ℕ} (D : Dissection N) {v : Plane} (hv : v ∈ cornerPts D) :
    v ∈ Set.range D.target.pts ∨
    (v ∈ frontier D.target.carrier ∧ v ∉ Set.range D.target.pts) ∨
    v ∈ interior D.target.carrier := by
  classical
  
  have hvt : v ∈ D.target.carrier := by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨m, -, hm⟩ := Finset.mem_image.mp hi
    refine tile_subset_target D i ?_
    rw [← hm, Erdos634.Geometry.Tri.carrier]; exact subset_convexHull ℝ _ ⟨m, rfl⟩
  by_cases hint : v ∈ interior D.target.carrier
  · exact Or.inr (Or.inr hint)
  · have hfr : v ∈ frontier D.target.carrier := by
      rw [(D.target.isCompact.isClosed).frontier_eq]
      exact ⟨hvt, hint⟩
    by_cases hcorner : v ∈ Set.range D.target.pts
    · exact Or.inl hcorner
    · exact Or.inr (Or.inl ⟨hfr, hcorner⟩)

end Erdos634.Geometry
end PackMod_30_01

section PackMod_30_02
namespace Erdos634.Row14F4

open Erdos634.Geometry Erdos634.Geometry.Dissection Erdos634.TilePlacement
open Erdos634.WallEndpoints Erdos634.Placement Erdos634.BaseChain
open Erdos634.ChainInstance Erdos634.OrientBridge
open Erdos634.GammaCascade Erdos634.SideWall Erdos634.Row14Bridge

variable {N : ℕ}

theorem gammatrap_of_no_corner_gamma (hN : 0 < N) (D : CongruentDissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hscalene : ∀ m m' : Fin 3, m ≠ m' → sideOpp D.model m ≠ sideOpp D.model m')
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (k : Fin 3) (dir : Plane →ₗ[ℝ] ℝ)
    (hker : ∀ v : Plane, (wallFun D.target k).linear v = 0 → dir v = 0 → v = 0)
    (hdirab : dir (D.target.pts k) ≤ dir (D.target.pts (k + 1)))
    (hthird : ∀ p ∈ wallList D.toDissection (wallFun D.target k) 0,
      wallFun D.target k ((D.tile p.1).pts (p.2 + 2)) < 0)
    (hA0 : ∀ i : Fin N, (D.tile i).localAngle (D.target.pts k) ≠ γ)
    (hA1 : ∀ i : Fin N, (D.tile i).localAngle (D.target.pts (k + 1)) ≠ γ) :
    ∃ p ∈ wallList D.toDissection (wallFun D.target k) 0,
      dist ((D.tile p.1).pts p.2) ((D.tile p.1).pts (p.2 + 1)) = sideOpp D.model 2 := by
  classical
  by_contra hcon
  push_neg at hcon
  set g := wallFun D.target k with hgdef
  set n := (wallList D.toDissection g 0).length with hndef
  have hab : D.target.pts k ≠ D.target.pts (k + 1) := by
    have h : ∀ x : Fin 3, x ≠ x + 1 := by decide
    exact Erdos634.TilePlacement.pts_ne D.target (h k)
  have hwall : ∀ y ∈ D.target.carrier, g y ≤ 0 := fun y hy => wallFun_le D.target k hy
  have hbase : segment ℝ (D.target.pts k) (D.target.pts (k+1)) ⊆ frontier D.target.carrier := by
    intro y hy
    exact edge_subset_frontier D.target k (by rw [Tri.edge]; exact hy)
  have hline : ∀ y ∈ segment ℝ (D.target.pts k) (D.target.pts (k+1)), g y = 0 := by
    intro y hy
    exact wallFun_eq_zero D.target k (by rw [Tri.edge]; exact hy)
  have hface : ∀ y ∈ D.target.carrier, g y = 0 →
      y ∈ segment ℝ (D.target.pts k) (D.target.pts (k+1)) := by
    intro y hy h0
    have := wallFun_face D.target k hy h0
    rw [Tri.edge] at this
    exact this
  obtain ⟨E, n2, hneq, hn0, hwest, heast, hinternal, hmem, hEinj, hstrictlo, hstricthi, hnondeg, _hsurj⟩ :=
    chain_endpoints hN D.toDissection g 0 dir hker hwall (D.target.pts k) (D.target.pts (k+1))
      hab hdirab hbase hline hface hthird
  rw [← hndef] at hneq
  subst hneq
  
  have hnoc : ∀ m, m < n →
      dist ((D.tile (E m).1).pts (E m).2) ((D.tile (E m).1).pts ((E m).2 + 1)) ≠ sideOpp D.model 2 :=
    fun m hm heq => hcon (E m) (hmem m hm) heq
  have hgamma : ∀ m, m < n →
      (angleAt (D.tile (E m).1) (E m).2 = γ ∧ angleAt (D.tile (E m).1) ((E m).2 + 1) ≠ γ) ∨
      (angleAt (D.tile (E m).1) ((E m).2 + 1) = γ ∧ angleAt (D.tile (E m).1) (E m).2 ≠ γ) := by
    intro m hm
    obtain ⟨j, hj⟩ := exists_matching_side D (E m).1 (E m).2
    refine gamma_at_one_endpoint D α β γ hα' hβ' hγ' hscalene hαγ hβγ (E m).1 (E m).2 j ?_ hj
    intro h2; rw [h2] at hj; exact hnoc m hm hj
  have hgamma' : ∀ m, m < n →
      ((D.tile (E m).1).localAngle (edgeWest D.toDissection dir (E m)) = γ ∧
          (D.tile (E m).1).localAngle (edgeEast D.toDissection dir (E m)) ≠ γ) ∨
      ((D.tile (E m).1).localAngle (edgeEast D.toDissection dir (E m)) = γ ∧
          (D.tile (E m).1).localAngle (edgeWest D.toDissection dir (E m)) ≠ γ) := by
    intro m hm
    rcases localAngle_edgeWest_edgeEast D.toDissection dir (E m).1 (E m).2 with ⟨hW, hE⟩ | ⟨hW, hE⟩
    · rcases hgamma m hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · left; rw [hW, hE]; exact ⟨h1, h2⟩
      · right; rw [hW, hE]; exact ⟨h1, h2⟩
    · rcases hgamma m hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · right; rw [hW, hE]; exact ⟨h1, h2⟩
      · left; rw [hW, hE]; exact ⟨h1, h2⟩
  
  set place : ℕ → ℕ := fun i =>
    if (D.tile (E (i - 1)).1).localAngle (edgeWest D.toDissection dir (E (i - 1))) = γ
      then i - 1 else i with hplace_def
  have hplace : ∀ i, 1 ≤ i → i ≤ n → place i = i - 1 ∨ place i = i := by
    intro i _ _; simp only [hplace_def]; split
    · left; rfl
    · right; rfl
  have hplace_west : ∀ i, (D.tile (E (i - 1)).1).localAngle
      (edgeWest D.toDissection dir (E (i - 1))) = γ → place i = i - 1 := by
    intro i hW; simp only [hplace_def, if_pos hW]
  have hplace_east : ∀ i, (D.tile (E (i - 1)).1).localAngle
      (edgeWest D.toDissection dir (E (i - 1))) ≠ γ → place i = i := by
    intro i hW; simp only [hplace_def, if_neg hW]
  
  have hends : ∀ i, 1 ≤ i → i ≤ n → place i ≠ 0 ∧ place i ≠ n := by
    intro i hi1 hin
    rcases hplace i hi1 hin with hpe | hpe
    · refine ⟨?_, by omega⟩
      intro h0
      have hi1eq : i = 1 := by omega
      subst hi1eq
      have hW : (D.tile (E 0).1).localAngle (edgeWest D.toDissection dir (E 0)) = γ := by
        by_contra hne
        have := hplace_east 1 hne
        omega
      rw [hwest] at hW
      exact hA0 _ hW
    · refine ⟨by omega, ?_⟩
      intro hn'
      have hieq : i = n := by omega
      subst hieq
      have hWn : ¬ (D.tile (E (n - 1)).1).localAngle
          (edgeWest D.toDissection dir (E (n - 1))) = γ := by
        intro hcontra
        have := hplace_west n hcontra
        omega
      have hEn : (D.tile (E (n - 1)).1).localAngle
          (edgeEast D.toDissection dir (E (n - 1))) = γ := by
        rcases hgamma' (n - 1) (by omega) with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact absurd h1 hWn
        · exact h1
      rw [heast] at hEn
      exact hA1 _ hEn
  
  have hinj : ∀ i j, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → i ≠ j → place i ≠ place j := by
    intro i j hi1 hin hj1 hjn hij heq
    wlog hlt : i < j generalizing i j
    · exact this j i hj1 hjn hi1 hin hij.symm heq.symm (by omega)
    have hpi0 := hplace i hi1 hin
    have hpj0 := hplace j hj1 hjn
    have hjeq : j = i + 1 := by rcases hpi0 with hpi0 | hpi0 <;> rcases hpj0 with hpj0 | hpj0 <;> omega
    subst hjeq
    have hji : place i = i ∧ place (i + 1) = i := by
      rcases hpi0 with hpi0 | hpi0 <;> rcases hpj0 with hpj0 | hpj0 <;> omega
    have hWi_east : (D.tile (E (i - 1)).1).localAngle
        (edgeEast D.toDissection dir (E (i - 1))) = γ := by
      rcases hgamma' (i - 1) (by omega) with ⟨h1, _⟩ | ⟨h1, _⟩
      · have := hplace_west i h1
        omega
      · exact h1
    have hWi1_west : (D.tile (E i).1).localAngle
        (edgeWest D.toDissection dir (E i)) = γ := by
      by_contra hne
      have := hplace_east (i + 1) hne
      omega
    have hshared : edgeEast D.toDissection dir (E (i - 1)) = edgeWest D.toDissection dir (E i) := by
      have := hinternal (i - 1) (show i - 1 + 1 < n by omega)
      rwa [show i - 1 + 1 = i by omega] at this
    have hwi := (mem_wallList D.toDissection g 0 (E (i - 1))).mp (hmem (i - 1) (by omega))
    have hwi1 := (mem_wallList D.toDissection g 0 (E i)).mp (hmem i (by omega))
    have htne : (E (i - 1)).1 ≠ (E i).1 := by
      intro h
      have hne0 : E (i - 1) ≠ E i := fun h' => by
        have := hEinj (i - 1) i (by omega) (by omega) h'; omega
      exact WallSide.wall_edges_same_tile D.toDissection g 0
        ⟨(D.tile (E (i-1)).1).pts ((E (i-1)).2 + 2),
          ne_of_lt (hthird (E (i-1)) (hmem (i-1) (by omega)))⟩
        (E (i - 1)) (E i) hne0 h hwi hwi1
    
    set v := edgeEast D.toDissection dir (E (i - 1)) with hvdef
    have hvtile : v ∈ (D.tile (E (i-1)).1).carrier := by
      rw [hvdef, Placement.edgeEast]
      split <;> exact subset_convexHull ℝ _ (Set.mem_range_self _)
    have hp : v ∈ D.target.carrier := Erdos634.BaseSelection.tile_subset_target
      D.toDissection (E (i-1)).1 hvtile
    have hgp : g v = 0 := (Erdos634.BridgeC.g_ends D.toDissection g 0 dir (E (i-1)) hwi).2
    have hdv : dir v = edgeEnd D.toDissection dir (E (i-1)) := (dir_edgeEast D.toDissection dir
      (E (i-1)))
    have hstrict1 : dir (D.target.pts k) < dir v := by
      rw [hdv]
      rcases Nat.eq_zero_or_pos (i - 1) with h0 | hpos
      · have hposi : edgePos D.toDissection dir (E (i-1)) < edgeEnd D.toDissection dir (E (i-1)) :=
          hnondeg (i-1) (by omega)
        have heqpos : edgePos D.toDissection dir (E (i-1)) = dir (D.target.pts k) := by
          rw [h0] at hposi ⊢
          rw [← dir_edgeWest D.toDissection dir (E 0), hwest]
        linarith [hposi, heqpos]
      · calc dir (D.target.pts k) < edgePos D.toDissection dir (E (i-1)) := hstrictlo (i-1) hpos (by omega)
          _ < edgeEnd D.toDissection dir (E (i-1)) := hnondeg (i-1) (by omega)
    have hstrict2 : dir v < dir (D.target.pts (k+1)) := by
      rw [hdv]; exact hstricthi (i-1) (by omega)
    have hnv := side_junction_frontier_nonvertex D.toDissection k dir hp hgp
      ⟨lt_of_le_of_lt (min_le_left _ _) hstrict1, lt_of_lt_of_le hstrict2 (le_max_right _ _)⟩
    have hWi1_west' : (D.tile (E i).1).localAngle v = γ := by
      rw [hshared]; exact hWi1_west
    exact congruentDissection_no_double_gamma D α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0
      hγdef hrel hirr hα' hβ' hγ' hnv.1 hnv.2 (E (i-1)).1 (E i).1 htne hWi_east hWi1_west'
  
  
  exact cascade n hn0 place hplace hinj hends

theorem side_word_of_no_corner_gamma (hN : 0 < N) (D : CongruentDissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hscalenef : ∀ m m' : Fin 3, m ≠ m' → sideOpp D.model m ≠ sideOpp D.model m')
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (k : Fin 3) (dir : Plane →ₗ[ℝ] ℝ)
    (hker : ∀ v : Plane, (wallFun D.target k).linear v = 0 → dir v = 0 → v = 0)
    (hdirab : dir (D.target.pts k) ≤ dir (D.target.pts (k + 1)))
    (hthird : ∀ p ∈ wallList D.toDissection (wallFun D.target k) 0,
      wallFun D.target k ((D.tile p.1).pts (p.2 + 2)) < 0)
    (hA0 : ∀ i : Fin N, (D.tile i).localAngle (D.target.pts k) ≠ γ)
    (hA1 : ∀ i : Fin N, (D.tile i).localAngle (D.target.pts (k + 1)) ≠ γ)
    (hiso : ∀ p q : Plane, (wallFun D.target k) p = 0 → (wallFun D.target k) q = 0 →
      dist p q = |dir p - dir q|) :
    ∃ Pc Qc Rc : ℕ, 1 ≤ Rc ∧
      dist (D.target.pts k) (D.target.pts (k + 1))
        = Pc * sideOpp D.model 0 + Qc * sideOpp D.model 1 + Rc * sideOpp D.model 2 := by
  classical
  set g := wallFun D.target k with hgdef
  set a := D.target.pts k with hadef
  set b := D.target.pts (k + 1) with hbdef
  have hab : a ≠ b := by
    have h : ∀ x : Fin 3, x ≠ x + 1 := by decide
    exact Erdos634.TilePlacement.pts_ne D.target (h k)
  have hwall : ∀ y ∈ D.target.carrier, g y ≤ 0 := fun y hy => wallFun_le D.target k hy
  have hbase : segment ℝ a b ⊆ frontier D.target.carrier := by
    intro y hy
    exact edge_subset_frontier D.target k (by rw [Tri.edge]; exact hy)
  have hline : ∀ y ∈ segment ℝ a b, g y = 0 := by
    intro y hy
    exact wallFun_eq_zero D.target k (by rw [Tri.edge]; exact hy)
  have hface : ∀ y ∈ D.target.carrier, g y = 0 → y ∈ segment ℝ a b := by
    intro y hy h0
    have := wallFun_face D.target k hy h0
    rw [Tri.edge] at this
    exact this
  obtain ⟨pc, hpcmem, hpceq⟩ := gammatrap_of_no_corner_gamma hN D α β γ hαβ hαγ hαπ hα0 hβγ hβπ
    hβ0 hγπ hγ0 hπ0 hγdef hrel hirr hscalenef hα' hβ' hγ' k dir hker hdirab hthird hA0 hA1
  obtain ⟨E, n, hneq, hn0, hwest0, heastlast, hjunc, hmem, hinj, hlba, hlbend, hnondeg, hsurj⟩ :=
    chain_endpoints hN D.toDissection g 0 dir hker hwall a b hab hdirab hbase hline hface hthird
  set L : ℕ → ℝ := fun m => Erdos634.OrientBridge.edgePos D.toDissection dir (E m) with hLdef
  set R : ℕ → ℝ := fun m => Erdos634.ChainInstance.edgeEnd D.toDissection dir (E m) with hRdef
  have hdistm : ∀ m, m < n →
      dist ((D.tile (E m).1).pts (E m).2) ((D.tile (E m).1).pts ((E m).2 + 1)) = R m - L m := by
    intro m hm
    have hwm := (Erdos634.BaseChain.mem_wallList D.toDissection g 0 (E m)).mp (hmem m hm)
    rw [hiso _ _ hwm.1 hwm.2]
    show |dir ((D.tile (E m).1).pts (E m).2) - dir ((D.tile (E m).1).pts ((E m).2 + 1))|
      = Erdos634.ChainInstance.edgeEnd D.toDissection dir (E m)
        - Erdos634.OrientBridge.edgePos D.toDissection dir (E m)
    rw [show Erdos634.OrientBridge.edgePos D.toDissection dir (E m)
          = min (dir ((D.tile (E m).1).pts (E m).2)) (dir ((D.tile (E m).1).pts ((E m).2 + 1)))
        from rfl,
      show Erdos634.ChainInstance.edgeEnd D.toDissection dir (E m)
          = max (dir ((D.tile (E m).1).pts (E m).2)) (dir ((D.tile (E m).1).pts ((E m).2 + 1)))
        from rfl]
    rcases le_total (dir ((D.tile (E m).1).pts (E m).2))
        (dir ((D.tile (E m).1).pts ((E m).2 + 1))) with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
  have hRL : ∀ m, m < n → R m - L m = sideOpp D.model 0 ∨ R m - L m = sideOpp D.model 1 ∨
      R m - L m = sideOpp D.model 2 := by
    intro m hm
    obtain ⟨j, hj⟩ := exists_matching_side D (E m).1 (E m).2
    rw [← hdistm m hm, hj]
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hscalene : sideOpp D.model 0 ≠ sideOpp D.model 1 ∧ sideOpp D.model 0 ≠ sideOpp D.model 2 ∧
      sideOpp D.model 1 ≠ sideOpp D.model 2 :=
    ⟨hscalenef 0 1 (by decide), hscalenef 0 2 (by decide), hscalenef 1 2 (by decide)⟩
  have hchain := Erdos634.ChainWalk.chain_walk n hn0 L R (sideOpp D.model 0) (sideOpp D.model 1)
    (sideOpp D.model 2) hscalene.1 hscalene.2.1 hscalene.2.2
    (fun j hj => by
      show Erdos634.ChainInstance.edgeEnd D.toDissection dir (E j)
        = Erdos634.OrientBridge.edgePos D.toDissection dir (E (j + 1))
      rw [← dir_edgeEast, ← dir_edgeWest, hjunc j hj])
    (fun m hm => by
      rw [Finset.mem_range] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hRL m hm)
  refine ⟨((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 0)).card,
    ((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 1)).card,
    ((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 2)).card, ?_, ?_⟩
  · obtain ⟨ic, hiclt, hiceq⟩ := hsurj pc hpcmem
    subst hiceq
    apply Erdos634.ChainWalk.count_pos n (fun j => R j - L j) (sideOpp D.model 2) ic
      (Finset.mem_range.mpr hiclt)
    show R ic - L ic = sideOpp D.model 2
    rw [← hdistm ic hiclt, hpceq]
  · have hRb : R (n - 1) = dir b := by
      show Erdos634.ChainInstance.edgeEnd D.toDissection dir (E (n - 1)) = dir b
      rw [← dir_edgeEast, heastlast]
    have hL0 : L 0 = dir a := by
      show Erdos634.OrientBridge.edgePos D.toDissection dir (E 0) = dir a
      rw [← dir_edgeWest, hwest0]
    rw [hiso a b (hline a (left_mem_segment ℝ a b)) (hline b (right_mem_segment ℝ a b))]
    rw [abs_of_nonpos (by linarith)]
    rw [← hchain, hRb, hL0]
    ring

theorem row14_corner_no_gamma (D : CongruentDissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (k : Fin 3)
    (hcorner : cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) = 2 * α ∨
      cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) = α + β) :
    ∀ i : Fin N, (D.tile i).localAngle (D.target.pts k) ≠ γ := by
  classical
  intro i hi
  have hcard : ({i | (D.tile i).localAngle (D.target.pts k) = γ} : Finset (Fin N)).card = 0 := by
    rcases hcorner with h | h
    · exact (congruentDissection_row14_2alpha_counts D α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0
        hπ0 hγdef hrel hirr hα' hβ' hγ' k h).2.2.1
    · exact (congruentDissection_row14_alphabeta_counts D α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ
        hγ0 hπ0 hγdef hrel hirr hα' hβ' hγ' k h).2.2.1
  have hmem : i ∈ ({i | (D.tile i).localAngle (D.target.pts k) = γ} : Finset (Fin N)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hi
  rw [Finset.card_eq_zero.mp hcard] at hmem
  simp at hmem

theorem row14_side_word (hN : 0 < N) (D : CongruentDissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hscalenef : ∀ m m' : Fin 3, m ≠ m' → sideOpp D.model m ≠ sideOpp D.model m')
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (k : Fin 3) (dir : Plane →ₗ[ℝ] ℝ)
    (hker : ∀ v : Plane, (wallFun D.target k).linear v = 0 → dir v = 0 → v = 0)
    (hdirab : dir (D.target.pts k) ≤ dir (D.target.pts (k + 1)))
    (hthird : ∀ p ∈ wallList D.toDissection (wallFun D.target k) 0,
      wallFun D.target k ((D.tile p.1).pts (p.2 + 2)) < 0)
    (hc0 : cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) = 2 * α ∨
      cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) = α + β)
    (hc1 : cornerAngle (D.target.pts (k + 1 + 1)) (D.target.pts (k + 1)) (D.target.pts (k + 1 + 2))
        = 2 * α ∨
      cornerAngle (D.target.pts (k + 1 + 1)) (D.target.pts (k + 1)) (D.target.pts (k + 1 + 2))
        = α + β)
    (hiso : ∀ p q : Plane, (wallFun D.target k) p = 0 → (wallFun D.target k) q = 0 →
      dist p q = |dir p - dir q|) :
    ∃ Pc Qc Rc : ℕ, 1 ≤ Rc ∧
      dist (D.target.pts k) (D.target.pts (k + 1))
        = Pc * sideOpp D.model 0 + Qc * sideOpp D.model 1 + Rc * sideOpp D.model 2 :=
  side_word_of_no_corner_gamma hN D α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0 hγdef hrel hirr
    hscalenef hα' hβ' hγ' k dir hker hdirab hthird
    (row14_corner_no_gamma D α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0 hγdef hrel hirr
      hα' hβ' hγ' k hc0)
    (row14_corner_no_gamma D α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0 hγdef hrel hirr
      hα' hβ' hγ' (k + 1) hc1)
    hiso

end Erdos634.Row14F4
end PackMod_30_02

section PackMod_30_03
open scoped Classical

namespace Erdos634.Geometry

open Real

variable {N : ℕ}

theorem Row2.fin3_ne_add_two : ∀ m k : Fin 3, m ≠ k + 2 → m = k ∨ m = k + 1 := by decide

theorem Tri.vertex_mem_edge (T : Tri) {m k : Fin 3} (h : T.pts m ∈ T.edge k) :
    m = k ∨ m = k + 1 := by
  have h0 := T.coord_eq_zero_of_mem_edge k h
  have hb : T.pts m = (T.basis : Fin 3 → Plane) m := rfl
  rw [hb, AffineBasis.coord_apply] at h0
  refine Row2.fin3_ne_add_two m k fun hmk => ?_
  rw [if_pos hmk.symm] at h0
  exact one_ne_zero h0

theorem Dissection.eLen_eq_oppLen (D : Dissection N) (e : Fin N × Fin 3) :
    D.eLen e = (D.tile e.1).oppLen (e.2 + 2) := by
  have h : ∀ k : Fin 3, k + 2 + 1 = k ∧ k + 2 + 2 = k + 1 := by decide
  unfold Dissection.eLen Tri.oppLen
  rw [(h e.2).1, (h e.2).2]

theorem Dissection.exists_sideEdge_mem (D : Dissection N) (j : Fin 3) {y : Plane}
    (hy : y ∈ D.target.edge j) : ∃ e ∈ D.sideEdges j, y ∈ D.eSet e := by
  obtain ⟨part, hpart⟩ := hasEdgeChains_edge D j
  have hy' := (Set.ext_iff.mp hpart y).mpr hy
  obtain ⟨e, he, hye⟩ := Set.mem_iUnion₂.mp hy'
  refine ⟨e, ?_, hye⟩
  unfold Dissection.sideEdges
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, fun z hz => ?_⟩
  exact (Set.ext_iff.mp hpart z).mp (Set.mem_iUnion₂.mpr ⟨e, he, hz⟩)

theorem Row2.sideCount_pos (D : CongruentDissection N) {i k : Fin 3} {e : Fin N × Fin 3}
    (he : e ∈ D.sideEdges (i + 1)) (hl : D.eLen e = D.model.oppLen k) : 0 < D.sideCount i k :=
  Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hl⟩⟩

theorem Row2.corner_edges (D : CongruentDissection N) (t m0 : Fin 3)
    (hdist : ∀ i j : Fin 3, i ≠ j → D.model.angleAt i ≠ D.model.angleAt j)
    (i0 : Fin N) (hi0 : (D.tile i0).localAngle (D.target.pts t) = D.model.angleAt m0)
    (hother : ∀ i, i ≠ i0 → (D.tile i).localAngle (D.target.pts t) = 0) :
    ∃ k1 k2 : Fin 3, k1 ≠ m0 ∧ k2 ≠ m0 ∧ k1 ≠ k2 ∧
      (∃ e ∈ D.sideEdges t, D.eLen e = D.model.oppLen k1) ∧
      (∃ e ∈ D.sideEdges (t + 2), D.eLen e = D.model.oppLen k2) := by
  have hθ0 : 0 < D.model.angleAt m0 := D.model.angleAt_pos' m0
  have hθπ : D.model.angleAt m0 < π := by
    have hne : m0 ≠ m0 + 1 := by
      have : ∀ a : Fin 3, a ≠ a + 1 := by decide
      exact this m0
    have := D.model.angleAt_add_lt hne
    linarith [D.model.angleAt_pos' (m0 + 1)]
  
  obtain ⟨jv, hjv, hang⟩ : ∃ jv : Fin 3, D.target.pts t = (D.tile i0).pts jv ∧
      (D.tile i0).angleAt jv = D.model.angleAt m0 := by
    rcases Erdos634.PinPlumbing.localAngle_cases (D.tile i0) (D.target.pts t) with
      ⟨j, hj, hjl⟩ | h | h | h
    · exact ⟨j, hj, by rw [← hi0, hjl]; rfl⟩
    · rw [hi0] at h; linarith [Real.pi_pos]
    · rw [hi0] at h; linarith
    · rw [hi0] at h; linarith
  obtain ⟨σ, hσ⟩ := (D.tiles_congruent i0).exists_perm
  have hσjv : σ jv = m0 := by
    by_contra hne
    exact hdist _ _ hne (by rw [← (hσ jv).1, hang])
  
  have side : ∀ j : Fin 3, D.target.pts t ∈ D.target.edge j → ∃ e ∈ D.sideEdges j,
      D.eLen e = D.model.oppLen (σ (e.2 + 2)) ∧ e.1 = i0 ∧ e.2 + 2 ≠ jv := by
    intro j hPj
    obtain ⟨e, he, hPe⟩ := D.toDissection.exists_sideEdge_mem j hPj
    have hcar : D.target.pts t ∈ (D.tile e.1).carrier :=
      (D.tile e.1).edge_subset_carrier e.2 hPe
    have he1 : e.1 = i0 := by
      by_contra hne
      exact Erdos634.MarchFlank.localAngle_ne_zero_of_mem _ hcar (hother e.1 hne)
    refine ⟨e, he, ?_, he1, ?_⟩
    · rw [D.toDissection.eLen_eq_oppLen e, he1, (hσ _).2]
    · have hmem : (D.tile i0).pts jv ∈ (D.tile i0).edge e.2 := by
        rw [← hjv, ← he1]; exact hPe
      intro h2
      rcases (D.tile i0).vertex_mem_edge hmem with h | h
      · have : ∀ a : Fin 3, a + 2 ≠ a := by decide
        exact this e.2 (h2.trans h)
      · have : ∀ a : Fin 3, a + 2 ≠ a + 1 := by decide
        exact this e.2 (h2.trans h)
  have hPt : D.target.pts t ∈ D.target.edge t := left_mem_segment ℝ _ _
  have hPt2 : D.target.pts t ∈ D.target.edge (t + 2) := by
    have h : ∀ a : Fin 3, a + 2 + 1 = a := by decide
    show D.target.pts t ∈ segment ℝ (D.target.pts (t + 2)) (D.target.pts (t + 2 + 1))
    rw [h t]; exact right_mem_segment ℝ _ _
  obtain ⟨e, he, hel, he1, he2⟩ := side t hPt
  obtain ⟨e', he', hel', he1', he2'⟩ := side (t + 2) hPt2
  have hee : e ≠ e' := by
    intro h
    have htt : t ≠ t + 2 := by
      have : ∀ a : Fin 3, a ≠ a + 2 := by decide
      exact this t
    exact Finset.disjoint_left.mp (D.toDissection.sideEdges_disjoint htt) he (by rw [h]; exact he')
  have h22 : e.2 ≠ e'.2 := fun h => hee (Prod.ext (he1.trans he1'.symm) h)
  refine ⟨σ (e.2 + 2), σ (e'.2 + 2), ?_, ?_, ?_, ⟨e, he, hel⟩, ⟨e', he', hel'⟩⟩
  · intro h; exact he2 (σ.injective (h.trans hσjv.symm))
  · intro h; exact he2' (σ.injective (h.trans hσjv.symm))
  · intro h; exact h22 (add_right_cancel (σ.injective h))

theorem Row2.others_zero (f : Fin N → ℝ) (hnn : ∀ i, 0 ≤ f i) {i0 : Fin N}
    (h : f i0 = ∑ i, f i) : ∀ i, i ≠ i0 → f i = 0 := by
  intro i hi
  have h2 : f i0 + f i ≤ ∑ j, f j := by
    rw [← Finset.sum_pair hi.symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hnn j)
  linarith [hnn i]

theorem Row2.fill_min (f : Fin N → ℝ) (φ : ℝ) (hnn : ∀ i, 0 ≤ f i) (hsum : ∑ i, f i = φ)
    (hφ : 0 < φ) (hge : ∀ i, f i ≠ 0 → φ ≤ f i) :
    ∃ i0, f i0 = φ ∧ ∀ i, i ≠ i0 → f i = 0 := by
  obtain ⟨i0, -, hi0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := f)
    (by rw [hsum]; exact hφ.ne')
  have hle : f i0 ≤ φ := by
    rw [← hsum]; exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i0)
  have heq : f i0 = φ := le_antisymm hle (hge i0 hi0)
  exact ⟨i0, heq, Row2.others_zero f hnn (heq.trans hsum.symm)⟩

theorem Row2.fill_mid (f : Fin N → ℝ) {α β γ : ℝ}
    (hvals : ∀ i, f i ∈ ({α, β, γ, π, 0} : Finset ℝ))
    (hα : 0 < α) (hαβ : α < β) (hβγ : β < γ) (hγπ : γ < π) (hsum : ∑ i, f i = β)
    (hmult : ∀ k : ℕ, β ≠ k * α) : ∃ i0, f i0 = β ∧ ∀ i, i ≠ i0 → f i = 0 := by
  have hnn : ∀ i, 0 ≤ f i := by
    intro i
    have hv := hvals i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h | h | h | h | h <;> rw [h] <;> linarith [Real.pi_pos]
  by_cases hex : ∃ i0, f i0 = β
  · obtain ⟨i0, hi0⟩ := hex
    exact ⟨i0, hi0, Row2.others_zero f hnn (hi0.trans hsum.symm)⟩
  · exfalso
    push Not at hex
    have hle : ∀ i, f i ≤ β := fun i => by
      rw [← hsum]; exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
    have hsplit : ∀ i, f i = if f i = α then α else 0 := by
      intro i
      have hv := hvals i
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      have hi := hle i
      rcases hv with h | h | h | h | h
      · rw [if_pos h, h]
      · exact absurd h (hex i)
      · rw [h] at hi; linarith
      · rw [h] at hi; linarith
      · rw [if_neg (by rw [h]; exact hα.ne), h]
    have hcount : ∑ i, f i = ((Finset.univ.filter (fun i => f i = α)).card : ℝ) * α := by
      rw [Finset.sum_congr rfl (fun i _ => hsplit i), ← Finset.sum_filter, Finset.sum_const,
        nsmul_eq_mul]
    exact hmult _ (hsum.symm.trans hcount)

theorem Row2.corner_sum (D : CongruentDissection N) (t : Fin 3) :
    ∑ i, (D.tile i).localAngle (D.target.pts t) = D.target.angleAt t :=
  (D.toDissection.sum_localAngle_eq _).trans (D.target.localAngle_vertex t)

theorem Row2.corner_vals (D : CongruentDissection N) (t : Fin 3) (i : Fin N) :
    (D.tile i).localAngle (D.target.pts t) ∈
      ({D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2, π, 0} : Finset ℝ) :=
  Dissection.congruentDissection_localAngle_mem D _ _ _ rfl rfl rfl t i

theorem Row2.dist_of_lt (T : Tri) (h01 : T.angleAt 0 < T.angleAt 1)
    (h12 : T.angleAt 1 < T.angleAt 2) : ∀ i j : Fin 3, i ≠ j → T.angleAt i ≠ T.angleAt j := by
  intro i j hij h
  rcases Row2.fin3_pairs i j hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> linarith

theorem Row2.angle2_lt_pi (T : Tri) : T.angleAt 2 < π := by
  have := T.angleAt_add_lt (show (2 : Fin 3) ≠ 0 by decide)
  linarith [T.angleAt_pos' 0]

theorem Row2.fin3_others0 : ∀ k1 k2 : Fin 3, k1 ≠ 0 → k2 ≠ 0 → k1 ≠ k2 →
    (k1 = 1 ∧ k2 = 2) ∨ (k1 = 2 ∧ k2 = 1) := by decide

theorem Row2.fin3_others1 : ∀ k1 k2 : Fin 3, k1 ≠ 1 → k2 ≠ 1 → k1 ≠ k2 →
    (k1 = 0 ∧ k2 = 2) ∨ (k1 = 2 ∧ k2 = 0) := by decide

theorem Row2.cornerA (D : CongruentDissection N)
    (hang : ∀ k, D.target.angleAt k = D.model.angleAt k)
    (h01 : D.model.angleAt 0 < D.model.angleAt 1) (h12 : D.model.angleAt 1 < D.model.angleAt 2) :
    (0 < D.sideCount 2 1 ∧ 0 < D.sideCount 1 2) ∨ (0 < D.sideCount 2 2 ∧ 0 < D.sideCount 1 1) := by
  have hdist := Row2.dist_of_lt D.model h01 h12
  have h2π := Row2.angle2_lt_pi D.model
  have hge : ∀ i, (D.tile i).localAngle (D.target.pts 0) ≠ 0 →
      D.model.angleAt 0 ≤ (D.tile i).localAngle (D.target.pts 0) := by
    intro i hi
    have hv := Row2.corner_vals D 0 i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h | h | h | h | h
    · rw [h]
    · rw [h]; linarith
    · rw [h]; linarith
    · rw [h]; linarith
    · exact absurd h hi
  obtain ⟨i0, hi0, hoth⟩ := Row2.fill_min (fun i => (D.tile i).localAngle (D.target.pts 0))
    (D.model.angleAt 0) (fun i => (D.tile i).localAngle_nonneg _)
    (by rw [← hang 0]; exact Row2.corner_sum D 0) (D.model.angleAt_pos' 0) hge
  obtain ⟨k1, k2, hk1, hk2, hk12, ⟨e, he, hel⟩, ⟨e', he', hel'⟩⟩ :=
    Row2.corner_edges D 0 0 hdist i0 hi0 hoth
  have c1 : 0 < D.sideCount 2 k1 := Row2.sideCount_pos D (i := 2) he hel
  have c2 : 0 < D.sideCount 1 k2 := Row2.sideCount_pos D (i := 1) he' hel'
  rcases Row2.fin3_others0 k1 k2 hk1 hk2 hk12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨c1, c2⟩
  · exact Or.inr ⟨c1, c2⟩

theorem Row2.cornerB (D : CongruentDissection N)
    (hang : ∀ k, D.target.angleAt k = D.model.angleAt k)
    (h01 : D.model.angleAt 0 < D.model.angleAt 1) (h12 : D.model.angleAt 1 < D.model.angleAt 2)
    (hmult : ∀ k : ℕ, D.model.angleAt 1 ≠ k * D.model.angleAt 0) :
    (0 < D.sideCount 2 0 ∧ 0 < D.sideCount 0 2) ∨ (0 < D.sideCount 2 2 ∧ 0 < D.sideCount 0 0) := by
  have hdist := Row2.dist_of_lt D.model h01 h12
  obtain ⟨i0, hi0, hoth⟩ := Row2.fill_mid (fun i => (D.tile i).localAngle (D.target.pts 1))
    (Row2.corner_vals D 1) (D.model.angleAt_pos' 0) h01 h12 (Row2.angle2_lt_pi D.model)
    (by rw [← hang 1]; exact Row2.corner_sum D 1) hmult
  obtain ⟨k1, k2, hk1, hk2, hk12, ⟨e, he, hel⟩, ⟨e', he', hel'⟩⟩ :=
    Row2.corner_edges D 1 1 hdist i0 hi0 hoth
  have c1 : 0 < D.sideCount 0 k1 := Row2.sideCount_pos D (i := 0) he hel
  have c2 : 0 < D.sideCount 2 k2 := Row2.sideCount_pos D (i := 2) he' hel'
  rcases Row2.fin3_others1 k1 k2 hk1 hk2 hk12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr ⟨c2, c1⟩
  · exact Or.inl ⟨c2, c1⟩

end Erdos634.Geometry
end PackMod_30_03

section PackMod_30_04
open scoped BigOperators
open Finset

namespace Erdos634.LemmaSFCOdd

open DirichletCharacter
open Erdos634.LemmaSC (bracket)
open Erdos634.LemmaSElim (classSum)
open Erdos634.LemmaSFC (fullPts)
open Erdos634.LemmaSR3 (kX_ne small_cop)

theorem third (i j : Fin 3) (hij : i ≠ j) :
    ∃ k : Fin 3, (∀ a : Fin 3 → ℕ, a i + a j + a k = a 0 + a 1 + a 2) ∧
      (∀ t : Fin 3, t = i ∨ t = j ∨ t = k) := by
  fin_cases i <;> fin_cases j
  all_goals first
    | exact absurd rfl hij
    | exact ⟨0, fun a => by (try simp) <;> ring, by decide⟩
    | exact ⟨1, fun a => by (try simp) <;> ring, by decide⟩
    | exact ⟨2, fun a => by (try simp) <;> ring, by decide⟩

section FC
variable {p r m : ℕ} [hp : Fact p.Prime] [NeZero m]

theorem fcOdd (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) (hm4 : (HMod.hMod (m) (4)) ≠ 2)
    (a : Fin 3 → ℕ) (hex : p = 7 → r = 1 → (m = 3 ∨ m = 4) → (fullPts p m a).card ≤ 2)
    (ha : ∀ j, 0 < a j) (hsum : a 0 + a 1 + a 2 = p ^ r * m) (e : Fin 3 → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0) :
    ∀ x ∈ fullPts p m a, classSum a e x = 0 := by
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  haveI : Fact (1 < p ^ r) := ⟨Nat.one_lt_pow (by omega) (by omega)⟩
  intro x hx
  have hxf := mem_filter.1 hx
  have hX : IsUnit ((x : ℕ) : ZMod (p ^ r)) := (ZMod.isUnit_iff_coprime x _).2
    (Nat.Coprime.pow_right r ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hxf.2.1).symm)
  have c1 := kX_ne hX 1 (small_cop (by norm_num) (by norm_num) hp7)
  have c2 := kX_ne hX 2 (small_cop (by norm_num) (by norm_num) hp7)
  have c3 := kX_ne hX 3 (small_cop (by norm_num) (by norm_num) hp7)
  push_cast at c1 c2 c3
  by_cases hiso : ∀ y ∈ fullPts p m a, y ≠ x → classSum a e y ≠ 0 →
      (y : ZMod (p ^ r)) ≠ x ∧ (y : ZMod (p ^ r)) ≠ -x
  · refine Erdos634.LemmaSFC.fc_generic hp7 hr hpm hm4 a e hP ?_ x hx hiso
    by_cases h11 : 11 ≤ p
    · exact Or.inl h11
    by_cases hr2 : 2 ≤ r
    · exact Or.inr (Or.inl hr2)
    have hp7' : p = 7 := by
      have hpp := hp.out
      interval_cases p <;> first | rfl | (exfalso; norm_num at hpp)
    have hr1 : r = 1 := by omega
    by_cases h34 : m = 3 ∨ m = 4
    · exact Or.inr (Or.inr (Or.inl (hex hp7' hr1 h34)))
    · push Not at h34
      exact Or.inr (Or.inr (Or.inr ⟨hr1, h34.1, h34.2⟩))
  push Not at hiso
  obtain ⟨y, hy, hyx, hEy, hrel⟩ := hiso
  have hyf := mem_filter.1 hy
  obtain ⟨i, -, rfl⟩ := mem_image.1 hxf.1
  obtain ⟨j, -, rfl⟩ := mem_image.1 hyf.1
  have hij : i ≠ j := fun h => hyx (by rw [h])
  obtain ⟨k, hk, hall⟩ := third i j hij
  have himg : univ.image a = {a i, a j, a k} := by
    ext w; simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · rintro ⟨t, rfl⟩; rcases hall t with rfl | rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
  have hsum' : a i + a j + a k = p ^ r * m := by rw [hk a, hsum]
  have hs0 : ((a i : ℕ) : ZMod (p ^ r)) + (a j : ZMod (p ^ r)) + (a k : ZMod (p ^ r)) = 0 := by
    have : ((a i + a j + a k : ℕ) : ZMod (p ^ r)) = 0 := by
      rw [hsum', Nat.cast_mul, ZMod.natCast_self, zero_mul]
    push_cast at this; exact this
  by_cases hneg : ((a j : ℕ) : ZMod (p ^ r)) = -(a i : ZMod (p ^ r))
  · 
    have hpk : p ∣ a k := by
      have hk0 : ((a k : ℕ) : ZMod (p ^ r)) = 0 := by linear_combination hs0 - hneg
      rw [ZMod.natCast_eq_zero_iff] at hk0
      exact dvd_trans (dvd_pow_self p (by omega)) hk0
    exact (Erdos634.LemmaSR1p.lemmaR1prime hp7 hr hpm hm4 a e hP (a i) (a j) (a k) himg hsum' (ha k)
      hxf.2.1 hyf.2.1 hpk hxf.2.2 hyf.2.2 (Ne.symm hyx) hneg).1
  
  have hsame : ((a j : ℕ) : ZMod (p ^ r)) = (a i : ZMod (p ^ r)) := by
    by_contra h; exact hneg (hrel h)
  have hl : ((a k : ℕ) : ZMod (p ^ r)) = -2 * (a i : ZMod (p ^ r)) := by
    linear_combination hs0 - hsame
  have hpl : ¬ p ∣ a k := by
    intro h
    have hPk : ((a k : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 h
    have hcast := congrArg (ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p)) hl
    rw [map_natCast, map_mul, map_neg, map_ofNat, map_natCast, hPk] at hcast
    have h2x : ((2 * a i : ℕ) : ZMod p) = 0 := by push_cast; linear_combination hcast
    rw [ZMod.natCast_eq_zero_iff] at h2x
    rcases (Nat.Prime.dvd_mul hp.out).1 h2x with h2 | h2
    · exact absurd (Nat.le_of_dvd (by norm_num) h2) (by omega)
    · exact hxf.2.1 h2
  by_cases hlc : (a k).Coprime m
  · 
    have hlfull : a k ∈ fullPts p m a := mem_filter.2 ⟨mem_image_of_mem a (mem_univ k), hpl, hlc⟩
    have hxl : a i ≠ a k := fun h => c3 (by
      have : ((a k : ℕ) : ZMod (p ^ r)) = (a i : ZMod (p ^ r)) := by rw [h]
      linear_combination hl - this)
    have hyl : a j ≠ a k := fun h => c3 (by
      have : ((a k : ℕ) : ZMod (p ^ r)) = (a i : ZMod (p ^ r)) := by rw [← h, hsame]
      linear_combination hl - this)
    exact (Erdos634.LemmaSF3.lemmaF3same hp7 hr hpm hm4 a e hP (a i) (a j) (a k) himg hsum' hx hy
      hlfull (Ne.symm hyx) hxl hyl hsame
      ⟨fun h => c3 (by linear_combination hl - h), fun h => c1 (by linear_combination hl - h)⟩).1
  · 
    exact (Erdos634.LemmaSR1F2.lemmaR1F2 hp7 hr hpm hm4 a e hP (a i) (a j) (a k) himg hsum' hx hy
      hpl hlc (Ne.symm hyx) hsame).1

end FC

theorem instance_105 (e : Fin 3 → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (7 ^ 1 * 15), χ.Odd → 7 ^ 1 ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ ((![2, 68, 35] : Fin 3 → ℕ) j) = 0) :
    ∀ x ∈ fullPts 7 15 (![2, 68, 35] : Fin 3 → ℕ), classSum ![2, 68, 35] e x = 0 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact fcOdd (p := 7) (r := 1) (m := 15) (by norm_num) le_rfl (by norm_num) (by norm_num)
    _ (fun _ _ h => by omega) (by decide) (by decide) e hP

theorem instance_35 (e : Fin 3 → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (7 ^ 1 * 5), χ.Odd → 7 ^ 1 ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ ((![1, 8, 26] : Fin 3 → ℕ) j) = 0) :
    ∀ x ∈ fullPts 7 5 (![1, 8, 26] : Fin 3 → ℕ), classSum ![1, 8, 26] e x = 0 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact fcOdd (p := 7) (r := 1) (m := 5) (by norm_num) le_rfl (by norm_num) (by norm_num)
    _ (fun _ _ h => by omega) (by decide) (by decide) e hP

end Erdos634.LemmaSFCOdd
end PackMod_30_04

section PackMod_30_05
namespace Erdos634.RouteOne

open Erdos634.Geometry

theorem flank_propagates {N : ℕ} (D : Dissection N) (i i' : Fin N) (V E : Plane) (m : Fin 3)
    (hii' : i' ≠ i)
    (hV : (D.tile i).pts m = V)
    (hE : (D.tile i).pts (m + 1) = E ∨ (D.tile i).pts (m + 2) = E)
    (hEy : (E - V) 1 = 0) (hEx : 0 < (E - V) 0)
    (hne0 : (D.tile i').localAngle E ≠ 0)
    (hne2pi : (D.tile i').localAngle E ≠ 2 * Real.pi)
    (habovei' : ∀ q : Plane, q ∈ (D.tile i').carrier → 0 ≤ (q - E) 1)
    (habovei : ∀ q : Plane, q ∈ (D.tile i).carrier → 0 ≤ (q - E) 1)
    (hserve : ∀ δ : ℝ, 0 < δ → ∃ q : Plane, q ∈ (D.tile i').carrier ∧
      0 < (q - E) 0 ∧ (q - E) 1 ≤ δ * ((q - E) 0))
    (hEint : E ∈ interior D.target.carrier) (hVint : V ∈ interior D.target.carrier) :
    ∃ m' : Fin 3, (D.tile i').pts m' = E ∧
      ((((D.tile i').pts (m' + 1) - E) 1 = 0 ∧ 0 < ((D.tile i').pts (m' + 1) - E) 0) ∨
       (((D.tile i').pts (m' + 2) - E) 1 = 0 ∧ 0 < ((D.tile i').pts (m' + 2) - E) 0)) := by
  have hVy : (V - E) 1 = 0 := by
    have h := hEy; simp only [PiLp.sub_apply] at h ⊢; linarith
  have hVx : (V - E) 0 < 0 := by
    have h := hEx; simp only [PiLp.sub_apply] at h ⊢; linarith
  have hidx : ∀ x : Fin 3, (x + 2) + 1 = x ∧ (x + 2) + 2 = x + 1
      ∧ (x + 1) + 1 = x + 2 ∧ (x + 1) + 2 = x := by decide
  obtain ⟨a1, a2, b1, b2⟩ := hidx m
  rcases hE with hE1 | hE2
  · refine route_one_flank_from_configuration D i' i E V hii' hne0 hne2pi habovei' habovei hserve
      (m + 2) ?_ hVy hVx hEint (interior_subset hVint)
    intro W hW
    rw [a1, a2, hV, hE1, openSegment_symm]
    exact hW
  · refine route_one_flank_from_configuration D i' i E V hii' hne0 hne2pi habovei' habovei hserve
      (m + 1) ?_ hVy hVx hEint (interior_subset hVint)
    intro W hW
    rw [b1, b2, hV, hE2]
    exact hW

theorem height_eq_coord_combo (T : Tri) (V q : Plane) :
    (q - V) 1 = ∑ j, T.basis.coord j q * ((T.pts j - V) 1) := by
  have hq : ∑ j, T.basis.coord j q • T.pts j = q := T.basis.linear_combination_coord_eq_self q
  have hs : ∑ j, T.basis.coord j q = 1 := T.basis.sum_coord_apply_eq_one q
  have hqy : q 1 = ∑ j, T.basis.coord j q * (T.pts j) 1 := by
    conv_lhs => rw [← hq]
    simp
  have key : ∑ j, T.basis.coord j q * ((T.pts j - V) 1)
      = (∑ j, T.basis.coord j q * (T.pts j) 1) - (∑ j, T.basis.coord j q) * (V 1) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by simp only [PiLp.sub_apply]; ring)
  rw [key, hs, one_mul, ← hqy]
  simp only [PiLp.sub_apply]

theorem carrier_above_of_vertices (T : Tri) (V : Plane)
    (h : ∀ j, 0 ≤ (T.pts j - V) 1) : ∀ q : Plane, q ∈ T.carrier → 0 ≤ (q - V) 1 := by
  intro q hq
  have hnn : ∀ j, 0 ≤ T.basis.coord j q := by
    rw [Erdos634.Geometry.Tri.carrier_eq_nonneg_coord] at hq; exact hq
  rw [height_eq_coord_combo T V q]
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (hnn j) (h j))

theorem route_one_flank_of_vertices {N : ℕ} (D : Dissection N) (i j : Fin N) (V A : Plane)
    (hij : i ≠ j)
    (hne0 : (D.tile i).localAngle V ≠ 0)
    (hne2pi : (D.tile i).localAngle V ≠ 2 * Real.pi)
    (hvi : ∀ m : Fin 3, 0 ≤ ((D.tile i).pts m - V) 1)
    (hvj : ∀ m : Fin 3, 0 ≤ ((D.tile j).pts m - V) 1)
    (hserve : ∀ δ : ℝ, 0 < δ → ∃ q : Plane, q ∈ (D.tile i).carrier ∧
      0 < (q - V) 0 ∧ (q - V) 1 ≤ δ * ((q - V) 0))
    (mj : Fin 3)
    (hjseg : openSegment ℝ V A
      ⊆ openSegment ℝ ((D.tile j).pts (mj + 1)) ((D.tile j).pts (mj + 2)))
    (hAy : (A - V) 1 = 0) (hAx : (A - V) 0 < 0)
    (hVint : V ∈ interior D.target.carrier) (hAcar : A ∈ D.target.carrier) :
    ∃ m : Fin 3, (D.tile i).pts m = V ∧
      ((((D.tile i).pts (m + 1) - V) 1 = 0 ∧ 0 < ((D.tile i).pts (m + 1) - V) 0) ∨
       (((D.tile i).pts (m + 2) - V) 1 = 0 ∧ 0 < ((D.tile i).pts (m + 2) - V) 0)) :=
  route_one_flank_from_configuration D i j V A hij hne0 hne2pi
    (carrier_above_of_vertices (D.tile i) V hvi)
    (carrier_above_of_vertices (D.tile j) V hvj) hserve mj hjseg hAy hAx hVint hAcar

end Erdos634.RouteOne
end PackMod_30_05

section PackMod_30_06
namespace Erdos634.ApexEdgesReal

open Erdos634.Geometry Erdos634.Geometry.Dissection Erdos634.TilePlacement
open Erdos634.CornerBaseEdgesReal

theorem isVertex_of_localAngle_ne (T : Tri) {p : Plane} {v : ℝ}
    (hv2π : v ≠ 2 * Real.pi) (hvπ : v ≠ Real.pi) (hv0 : v ≠ 0)
    (hangle : T.localAngle p = v) : ∃ j : Fin 3, p = T.pts j := by
  classical
  by_contra hcon
  push_neg at hcon
  rw [Erdos634.Geometry.Tri.localAngle] at hangle
  simp only [hcon, exists_false, dif_neg, not_false_eq_true] at hangle
  split at hangle
  · exact hv2π hangle.symm
  · split at hangle
    · exact hvπ hangle.symm
    · exact hv0 hangle.symm

theorem congruentDissection_apex_edges {N : ℕ} (D : CongruentDissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0) (hα2π : α ≠ 2 * Real.pi)
    (hβγ : β ≠ γ)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (hc : sideOpp D.model 0 ≠ 0)
    (k : Fin 3)
    (hcorner : cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2))
      = 3 * α)
    (i : Fin N) (hi : (D.tile i).localAngle (D.target.pts k) = α) :
    ∃ j : Fin 3, D.target.pts k = (D.tile i).pts j ∧
      ((dist ((D.tile i).pts j) ((D.tile i).pts (j+1)) = sideOpp D.model 1 ∧
        dist ((D.tile i).pts (j+2)) ((D.tile i).pts j) = sideOpp D.model 2) ∨
       (dist ((D.tile i).pts j) ((D.tile i).pts (j+1)) = sideOpp D.model 2 ∧
        dist ((D.tile i).pts (j+2)) ((D.tile i).pts j) = sideOpp D.model 1)) := by
  classical
  obtain ⟨j, hij⟩ := isVertex_of_localAngle_ne (D.tile i) (v := α) hα2π hαπ hα0 hi
  refine ⟨j, hij, ?_⟩
  have hcorner_tile : cornerAngle ((D.tile i).pts (j+1)) ((D.tile i).pts j) ((D.tile i).pts (j+2))
      = α := by rw [← Tri.localAngle_vertex, ← hij]; exact hi
  obtain ⟨k0, hk0angle, hk0side⟩ :=
    congruent_opposite_side (D.tiles_congruent i).symm j
  rw [hcorner_tile] at hk0angle
  have hk0eq : k0 = 0 := by
    fin_cases k0
    · rfl
    · exact absurd (hk0angle.trans hβ') hαβ
    · exact absurd (hk0angle.trans hγ') hαγ
  subst hk0eq
  have hopp : dist ((D.tile i).pts (j+1)) ((D.tile i).pts (j+2)) = sideOpp D.model 0 := by
    rw [← hk0side]; unfold sideOpp; norm_num
  have hmulti := (D.tiles_congruent i).sideMultiset_eq
  have hshift := Tri.sideMultiset_shift (D.tile i) j
  have hmul : ({dist ((D.tile i).pts j) ((D.tile i).pts (j+1)),
      dist ((D.tile i).pts (j+2)) ((D.tile i).pts j),
      dist ((D.tile i).pts (j+1)) ((D.tile i).pts (j+2))} : Multiset ℝ)
      = {sideOpp D.model 1, sideOpp D.model 0, sideOpp D.model 2} := by
    rw [hshift, hmulti]
    simp only [sideOpp, show (2:Fin 3)+1=0 from rfl, show (2:Fin 3)+2=1 from rfl,
      show (0:Fin 3)+1=1 from rfl, show (0:Fin 3)+2=2 from rfl,
      show (1:Fin 3)+1=2 from rfl, show (1:Fin 3)+2=0 from rfl]
    show ({_,_,_}:Multiset ℝ) = {_,_,_}
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    simp only [add_comm, add_assoc, add_left_comm]
  rcases corner_tile_edges (D.tile i) j (sideOpp D.model 1) (sideOpp D.model 0) (sideOpp D.model 2)
      hc hopp hmul with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩

end Erdos634.ApexEdgesReal
end PackMod_30_06

section PackMod_30_07
open Erdos634.Geometry Erdos634.Geometry.Dissection Erdos634.SideWall Erdos634.TilePlacement
open Erdos634.SideWalk

theorem hiso_wallFun' (T : Tri) (k : Fin 3) (p q : Plane)
    (hp : wallFun T k p = 0) (hq : wallFun T k q = 0) :
    dist p q = |(dirFun T k).linear p - (dirFun T k).linear q| := by
  rw [hiso_wallFun T k hp hq]
  congr 1
  have h1 : (dirFun T k).linear (p -ᵥ q) = (dirFun T k) p -ᵥ (dirFun T k) q :=
    AffineMap.linearMap_vsub _ p q
  have h2 : (dirFun T k).linear (p -ᵥ q) = (dirFun T k).linear p - (dirFun T k).linear q := by
    rw [vsub_eq_sub]; exact map_sub _ p q
  rw [← h2, h1, vsub_eq_sub]

theorem base_walk_pos_general {N : ℕ} (hN : 0 < N) (D : CongruentDissection N)
    (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (hscalene : ∀ m m' : Fin 3, m ≠ m' → sideOpp D.model m ≠ sideOpp D.model m')
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (k : Fin 3)
    (hdirab : (dirFun D.target k).linear (D.target.pts k)
      ≤ (dirFun D.target k).linear (D.target.pts (k + 1)))
    (hcornerbase : cornerAngle (D.target.pts (k + 1)) (D.target.pts k)
      (D.target.pts (k + 2)) = β)
    (hcornerapex : cornerAngle (D.target.pts (k + 1 + 1)) (D.target.pts (k + 1))
      (D.target.pts (k + 1 + 2)) = 3 * α) :
    ∃ Pc Qc Rc : ℕ, 1 ≤ Rc ∧
      dist (D.target.pts k) (D.target.pts (k+1))
        = Pc * sideOpp D.model 0 + Qc * sideOpp D.model 1 + Rc * sideOpp D.model 2 := by
  have hne : k ≠ k + 1 := by fin_cases k <;> decide
  have hab : D.target.pts k ≠ D.target.pts (k+1) := Erdos634.TilePlacement.pts_ne D.target hne
  have hthirdD : ∀ p ∈ Erdos634.BaseChain.wallList D.toDissection (wallFun D.target k) 0,
      wallFun D.target k ((D.tile p.1).pts (p.2 + 2)) < 0 :=
    hthird_general D.toDissection (wallFun D.target k) 0 (wallFun_linear_ne_zero D.target k)
      (fun y hy => by simpa using wallFun_le D.target k hy)
  have hgtrap := Erdos634.Geometry.Dissection.congruentDissection_gammatrap hN D α β γ hαβ hαγ
    hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0 hγdef hrel hirr hscalene hα' hβ' hγ' k
    (dirFun D.target k).linear (hker_wallFun D.target k) hdirab hthirdD hcornerbase hcornerapex
  obtain ⟨p0, hp0, hp0len⟩ := hgtrap
  exact side_walk_pos2_of_dissection D (wallFun D.target k) 0 (dirFun D.target k).linear
    (hker_wallFun D.target k) (fun y hy => wallFun_le D.target k hy) (D.target.pts k)
    (D.target.pts (k+1)) hab hdirab (edge_subset_frontier D.target k)
    (fun y hy => wallFun_eq_zero D.target k hy) (hface_wallFun D.target k) hthirdD
    (hiso_wallFun' D.target k)
    ⟨hscalene 0 1 (by decide), hscalene 0 2 (by decide), hscalene 1 2 (by decide)⟩
    hN p0 hp0 hp0len
end PackMod_30_07

