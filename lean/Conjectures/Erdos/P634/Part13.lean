import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic
import Conjectures.Erdos.P634.Part01
import Conjectures.Erdos.P634.Part03
import Conjectures.Erdos.P634.Part10
import Conjectures.Erdos.P634.Part11
import Conjectures.Erdos.P634.Part12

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

section PackMod_13_01
namespace Erdos634.VertexFigureReal

open Erdos634.Geometry Finset

theorem sum_by_value {N : ℕ} (S : Finset ℝ) (f : Fin N → ℝ) (h : ∀ i, f i ∈ S) :
    ∑ i, f i = ∑ v ∈ S, (({i | f i = v} : Finset (Fin N)).card : ℝ) * v := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (fun i _ => h i) f]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.sum_const,
    nsmul_eq_mul]

theorem vertex_multiplicities_real {N : ℕ} (D : Dissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    {v : Plane} (hv : v ∈ frontier D.target.carrier) (hnv : v ∉ Set.range D.target.pts)
    (hvals : ∀ i, (D.tile i).localAngle v ∈ ({α, β, γ, Real.pi, 0} : Finset ℝ)) :
    ∃ p q r s : ℕ, (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * γ + (s : ℝ) * Real.pi = Real.pi := by
  classical
  have hsum := Erdos634.PinPlumbing.pin_angle_sum D hv hnv
  rw [sum_by_value ({α, β, γ, Real.pi, 0} : Finset ℝ) _ hvals] at hsum
  refine ⟨({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card,
    ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card,
    ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card,
    ({i | (D.tile i).localAngle v = Real.pi} : Finset (Fin N)).card, ?_⟩
  rw [show ({α, β, γ, Real.pi, 0} : Finset ℝ)
      = insert α (insert β (insert γ (insert Real.pi {0}))) from rfl] at hsum
  rw [Finset.sum_insert (by simp [hαβ, hαγ, hαπ, hα0]),
      Finset.sum_insert (by simp [hβγ, hβπ, hβ0]),
      Finset.sum_insert (by simp [hγπ, hγ0]),
      Finset.sum_insert (by simp [hπ0]), Finset.sum_singleton] at hsum
  push_cast at hsum ⊢
  linarith [hsum]

theorem localAngle_mem {N : ℕ} (D : Dissection N) (α β γ : ℝ)
    {v : Plane} (hv : v ∈ frontier D.target.carrier) (hnv : v ∉ Set.range D.target.pts)
    (hcorners : ∀ (i : Fin N) (j : Fin 3),
      cornerAngle ((D.tile i).pts (j + 1)) ((D.tile i).pts j) ((D.tile i).pts (j + 2))
        ∈ ({α, β, γ} : Finset ℝ))
    (i : Fin N) : (D.tile i).localAngle v ∈ ({α, β, γ, Real.pi, 0} : Finset ℝ) := by
  classical
  rcases Erdos634.PinPlumbing.localAngle_cases (D.tile i) v with ⟨j, _, hval⟩ | h2 | hpi | h0
  · have := hcorners i j
    rw [hval]
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    tauto
  · exact absurd (Erdos634.PinPlumbing.no_interior_tile_at_pin D hv hnv i h2) (by simp)
  · simp [hpi]
  · simp [h0]

theorem boundary_figure {α β γ : ℝ} (hγ : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (p q r s : ℕ)
    (hsum : (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * γ + (s : ℝ) * Real.pi = Real.pi) :
    ((p : ℤ) + 2 * r = 3 * (1 - s) ∧ (q : ℤ) + r = 2 * (1 - s)) := by
  have hπ : Real.pi = 3 * α + 2 * β := hrel.symm
  have h : (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * (2 * α + β)
      = ((3 * (1 - (s : ℤ)) : ℤ) : ℝ) * α + ((2 * (1 - (s : ℤ)) : ℤ) : ℝ) * β := by
    rw [← hγ]
    push_cast
    nlinarith [hsum, hπ]
  exact Erdos634.Geometry.vertex_multiplicities hrel hirr p q r _ _ h

theorem boundary_figure_cases {α β γ : ℝ} (hγ : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (p q r s : ℕ)
    (hsum : (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * γ + (s : ℝ) * Real.pi = Real.pi) :
    (s = 1 ∧ p = 0 ∧ q = 0 ∧ r = 0) ∨
      (s = 0 ∧ ((p = 3 ∧ q = 2 ∧ r = 0) ∨ (p = 1 ∧ q = 1 ∧ r = 1))) := by
  obtain ⟨h1, h2⟩ := boundary_figure hγ hrel hirr p q r s hsum
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · right; refine ⟨rfl, ?_⟩; omega
  · left
    have hs1 : s = 1 := by omega
    subst hs1
    omega

theorem interior_localAngle_mem {N : ℕ} (D : Dissection N) (α β γ : ℝ)
    (hcorners : ∀ (i : Fin N) (j : Fin 3),
      cornerAngle ((D.tile i).pts (j + 1)) ((D.tile i).pts j) ((D.tile i).pts (j + 2))
        ∈ ({α, β, γ} : Finset ℝ))
    (v : Plane) (i : Fin N) :
    (D.tile i).localAngle v ∈ ({α, β, γ, Real.pi, 2 * Real.pi, 0} : Finset ℝ) := by
  classical
  rcases Erdos634.PinPlumbing.localAngle_cases (D.tile i) v with ⟨j, _, hval⟩ | h2 | hpi | h0
  · have := hcorners i j
    rw [hval]
    simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    tauto
  · simp [h2]
  · simp [hpi]
  · simp [h0]

theorem interior_multiplicities_real {N : ℕ} (D : Dissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα2π : α ≠ 2 * Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ2π : β ≠ 2 * Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ2π : γ ≠ 2 * Real.pi) (hγ0 : γ ≠ 0)
    (hπ2π : Real.pi ≠ 2 * Real.pi) (hπ0 : Real.pi ≠ 0) (h2π0 : 2 * Real.pi ≠ 0)
    {v : Plane} (hv : v ∈ interior D.target.carrier)
    (hvals : ∀ i, (D.tile i).localAngle v ∈ ({α, β, γ, Real.pi, 2 * Real.pi, 0} : Finset ℝ)) :
    ∃ p q r s u : ℕ,
      (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * γ + (s : ℝ) * Real.pi + (u : ℝ) * (2 * Real.pi)
        = 2 * Real.pi := by
  classical
  have hsum := Erdos634.PinPlumbing.pin_angle_sum_interior D hv
  rw [sum_by_value ({α, β, γ, Real.pi, 2 * Real.pi, 0} : Finset ℝ) _ hvals] at hsum
  refine ⟨({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card,
    ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card,
    ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card,
    ({i | (D.tile i).localAngle v = Real.pi} : Finset (Fin N)).card,
    ({i | (D.tile i).localAngle v = 2 * Real.pi} : Finset (Fin N)).card, ?_⟩
  rw [Finset.sum_insert (by simp [hαβ, hαγ, hαπ, hα2π, hα0]),
      Finset.sum_insert (by simp [hβγ, hβπ, hβ2π, hβ0]),
      Finset.sum_insert (by simp [hγπ, hγ2π, hγ0]),
      Finset.sum_insert (by simp [hπ2π, hπ0]),
      Finset.sum_insert (by simp [h2π0]), Finset.sum_singleton] at hsum
  push_cast at hsum ⊢
  linarith [hsum]

theorem interior_figure_cases {α β γ : ℝ} (hγ : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (p q r : ℕ)
    (hsum : (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * γ = 2 * Real.pi) :
    (p = 6 ∧ q = 4 ∧ r = 0) ∨ (p = 4 ∧ q = 3 ∧ r = 1) ∨ (p = 2 ∧ q = 2 ∧ r = 2) ∨
      (p = 0 ∧ q = 1 ∧ r = 3) := by
  have h : (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * (2 * α + β)
      = ((6 : ℤ) : ℝ) * α + ((4 : ℤ) : ℝ) * β := by
    rw [← hγ]; push_cast; nlinarith [hsum, hrel]
  obtain ⟨h1, h2⟩ := Erdos634.Geometry.vertex_multiplicities hrel hirr p q r 6 4 h
  omega

theorem interior_figure_cases_gen {α β γ : ℝ} (hγ : γ = 2 * α + β)
    (hrel : 3 * α + 2 * β = Real.pi) (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (p q r s u : ℕ)
    (hsum : (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * γ + (s : ℝ) * Real.pi
      + (u : ℝ) * (2 * Real.pi) = 2 * Real.pi) :
    (u = 1 ∧ p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0) ∨
    (u = 0 ∧ s = 2 ∧ p = 0 ∧ q = 0 ∧ r = 0) ∨
    (u = 0 ∧ s = 1 ∧ ((p = 3 ∧ q = 2 ∧ r = 0) ∨ (p = 1 ∧ q = 1 ∧ r = 1))) ∨
    (u = 0 ∧ s = 0 ∧ ((p = 6 ∧ q = 4 ∧ r = 0) ∨ (p = 4 ∧ q = 3 ∧ r = 1) ∨
      (p = 2 ∧ q = 2 ∧ r = 2) ∨ (p = 0 ∧ q = 1 ∧ r = 3))) := by
  have h : (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * (2 * α + β)
      = ((6 - 3 * (s : ℤ) - 6 * (u : ℤ) : ℤ) : ℝ) * α
        + ((4 - 2 * (s : ℤ) - 4 * (u : ℤ) : ℤ) : ℝ) * β := by
    rw [← hγ]; push_cast; nlinarith [hsum, hrel]
  obtain ⟨h1, h2⟩ := Erdos634.Geometry.vertex_multiplicities hrel hirr p q r _ _ h
  have hu : u ≤ 1 := by omega
  have hs : s ≤ 2 := by omega
  interval_cases u <;> interval_cases s <;> omega

theorem interior_multiplicities_cards {N : ℕ} (D : Dissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα2π : α ≠ 2 * Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ2π : β ≠ 2 * Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ2π : γ ≠ 2 * Real.pi) (hγ0 : γ ≠ 0)
    (hπ2π : Real.pi ≠ 2 * Real.pi) (hπ0 : Real.pi ≠ 0) (h2π0 : 2 * Real.pi ≠ 0)
    {v : Plane} (hv : v ∈ interior D.target.carrier)
    (hvals : ∀ i, (D.tile i).localAngle v ∈ ({α, β, γ, Real.pi, 2 * Real.pi, 0} : Finset ℝ)) :
    ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card : ℝ)) * α
      + ((({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card : ℝ)) * β
      + ((({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card : ℝ)) * γ
      + ((({i | (D.tile i).localAngle v = Real.pi} : Finset (Fin N)).card : ℝ)) * Real.pi
      + ((({i | (D.tile i).localAngle v = 2 * Real.pi} : Finset (Fin N)).card : ℝ))
          * (2 * Real.pi) = 2 * Real.pi := by
  classical
  have hsum := Erdos634.PinPlumbing.pin_angle_sum_interior D hv
  rw [sum_by_value ({α, β, γ, Real.pi, 2 * Real.pi, 0} : Finset ℝ) _ hvals] at hsum
  rw [Finset.sum_insert (by simp [hαβ, hαγ, hαπ, hα2π, hα0]),
      Finset.sum_insert (by simp [hβγ, hβπ, hβ2π, hβ0]),
      Finset.sum_insert (by simp [hγπ, hγ2π, hγ0]),
      Finset.sum_insert (by simp [hπ2π, hπ0]),
      Finset.sum_insert (by simp [h2π0]), Finset.sum_singleton] at hsum
  push_cast at hsum ⊢
  linarith [hsum]

theorem one_gamma {α β γ : ℝ} (hγ : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (p q r s u : ℕ)
    (hsum : (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * γ + (s : ℝ) * Real.pi
      + (u : ℝ) * (2 * Real.pi) = 2 * Real.pi)
    (hr : 1 ≤ r) (hs : 1 ≤ s) :
    p = 1 ∧ q = 1 ∧ r = 1 ∧ s = 1 ∧ u = 0 := by
  rcases interior_figure_cases_gen hγ hrel hirr p q r s u hsum with
    ⟨_, _, _, hr0, _⟩ | ⟨_, _, _, _, hr0⟩ | ⟨_, hs1, hcase⟩ | ⟨_, hs0, _⟩
  · omega
  · omega
  · rcases hcase with ⟨_, _, hr0⟩ | ⟨hp, hq, hrr⟩
    · omega
    · exact ⟨hp, hq, hrr, hs1, by omega⟩
  · omega

theorem one_gamma_real {N : ℕ} (D : Dissection N) {α β γ : ℝ}
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα2π : α ≠ 2 * Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ2π : β ≠ 2 * Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ2π : γ ≠ 2 * Real.pi) (hγ0 : γ ≠ 0)
    (hπ2π : Real.pi ≠ 2 * Real.pi) (hπ0 : Real.pi ≠ 0) (h2π0 : 2 * Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {v : Plane} (hv : v ∈ interior D.target.carrier)
    (hvals : ∀ i, (D.tile i).localAngle v ∈ ({α, β, γ, Real.pi, 2 * Real.pi, 0} : Finset ℝ))
    (iγ : Fin N) (hiγ : (D.tile iγ).localAngle v = γ)
    (iπ : Fin N) (hiπ : (D.tile iπ).localAngle v = Real.pi) :
    ({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 1 ∧
    ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 1 ∧
    ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 1 ∧
    ({i | (D.tile i).localAngle v = Real.pi} : Finset (Fin N)).card = 1 ∧
    ({i | (D.tile i).localAngle v = 2 * Real.pi} : Finset (Fin N)).card = 0 := by
  classical
  have hsum := interior_multiplicities_cards D α β γ hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0
    hγπ hγ2π hγ0 hπ2π hπ0 h2π0 hv hvals
  have hrpos : 1 ≤ ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card :=
    Finset.card_pos.mpr ⟨iγ, by simp [hiγ]⟩
  have hspos : 1 ≤ ({i | (D.tile i).localAngle v = Real.pi} : Finset (Fin N)).card :=
    Finset.card_pos.mpr ⟨iπ, by simp [hiπ]⟩
  exact one_gamma hγdef hrel hirr _ _ _ _ _ hsum hrpos hspos

theorem boundary_multiplicities_cards {N : ℕ} (D : Dissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    {v : Plane} (hv : v ∈ frontier D.target.carrier) (hnv : v ∉ Set.range D.target.pts)
    (hvals : ∀ i, (D.tile i).localAngle v ∈ ({α, β, γ, Real.pi, 0} : Finset ℝ)) :
    ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card : ℝ)) * α
      + ((({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card : ℝ)) * β
      + ((({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card : ℝ)) * γ
      + ((({i | (D.tile i).localAngle v = Real.pi} : Finset (Fin N)).card : ℝ)) * Real.pi
      = Real.pi := by
  classical
  have hsum := Erdos634.PinPlumbing.pin_angle_sum D hv hnv
  rw [sum_by_value ({α, β, γ, Real.pi, 0} : Finset ℝ) _ hvals] at hsum
  rw [show ({α, β, γ, Real.pi, 0} : Finset ℝ)
      = insert α (insert β (insert γ (insert Real.pi {0}))) from rfl] at hsum
  rw [Finset.sum_insert (by simp [hαβ, hαγ, hαπ, hα0]),
      Finset.sum_insert (by simp [hβγ, hβπ, hβ0]),
      Finset.sum_insert (by simp [hγπ, hγ0]),
      Finset.sum_insert (by simp [hπ0]), Finset.sum_singleton] at hsum
  push_cast at hsum ⊢
  linarith [hsum]

theorem gamma_boundary_figure_real {N : ℕ} (D : Dissection N) {α β γ : ℝ}
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ0 : γ ≠ 0) (hπ0 : Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {v : Plane} (hv : v ∈ frontier D.target.carrier) (hnv : v ∉ Set.range D.target.pts)
    (hvals : ∀ i, (D.tile i).localAngle v ∈ ({α, β, γ, Real.pi, 0} : Finset ℝ))
    (iγ : Fin N) (hiγ : (D.tile iγ).localAngle v = γ) :
    ({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 1 ∧
    ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 1 ∧
    ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 1 ∧
    ({i | (D.tile i).localAngle v = Real.pi} : Finset (Fin N)).card = 0 := by
  classical
  have hsum := boundary_multiplicities_cards D α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0
    hv hnv hvals
  have hrpos : 1 ≤ ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card :=
    Finset.card_pos.mpr ⟨iγ, by simp [hiγ]⟩
  rcases boundary_figure_cases hγdef hrel hirr _ _ _ _ hsum with
    ⟨hs, hp, hq, hr⟩ | ⟨hs, hcase⟩
  · omega
  · rcases hcase with ⟨hp, hq, hr⟩ | ⟨hp, hq, hr⟩
    · omega
    · exact ⟨hp, hq, hr, hs⟩

theorem corner_angle_sum {N : ℕ} (D : Dissection N) (k : Fin 3) :
    ∑ i, (D.tile i).localAngle (D.target.pts k)
      = cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) := by
  rw [D.sum_localAngle_eq (D.target.pts k), D.target.localAngle_vertex k]

theorem base_corner_figure {α β γ : ℝ} (hγ : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (p q r : ℕ)
    (hsum : (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * γ = β) :
    p = 0 ∧ q = 1 ∧ r = 0 := by
  have h : (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * (2 * α + β)
      = ((0 : ℤ) : ℝ) * α + ((1 : ℤ) : ℝ) * β := by
    rw [← hγ]; push_cast; linarith [hsum]
  obtain ⟨h1, h2⟩ := Erdos634.Geometry.vertex_multiplicities hrel hirr p q r 0 1 h
  omega

theorem apex_figure_real {α β γ : ℝ} (hγ : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (p q r : ℕ)
    (hsum : (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * γ = 3 * α) :
    p = 3 ∧ q = 0 ∧ r = 0 := by
  have h : (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * (2 * α + β)
      = ((3 : ℤ) : ℝ) * α + ((0 : ℤ) : ℝ) * β := by
    rw [← hγ]; push_cast; linarith [hsum]
  obtain ⟨h1, h2⟩ := Erdos634.Geometry.vertex_multiplicities hrel hirr p q r 3 0 h
  omega

end Erdos634.VertexFigureReal
end PackMod_13_01

section PackMod_13_02
open scoped BigOperators
open Finset

namespace Erdos634.LemmaSG2Avoid

open Erdos634.LemmaSN (pred_dvd isPrimitive_iff_not_factorsThrough)

theorem card_mul_card_triv {n : ℕ} [NeZero n] (H : Subgroup (ZMod n)ˣ) [DecidablePred (· ∈ H)] :
    Fintype.card H *
      (univ.filter (fun χ : DirichletCharacter ℂ n => ∀ h ∈ H, χ (h : ZMod n) = 1)).card
      = n.totient := by
  classical
  set K := univ.filter (fun χ : DirichletCharacter ℂ n => ∀ h ∈ H, χ (h : ZMod n) = 1) with hK
  have hsum : ∀ χ : DirichletCharacter ℂ n, ∑ h : H, χ ((h : (ZMod n)ˣ) : ZMod n)
      = if χ ∈ K then (Fintype.card H : ℂ) else 0 := by
    intro χ
    split_ifs with hχ
    · have hK' := (mem_filter.1 hχ).2
      rw [sum_congr rfl (fun h _ => hK' h.1 h.property), sum_const, card_univ, nsmul_eq_mul, mul_one]
    · simp only [hK, mem_filter, mem_univ, true_and, not_forall] at hχ
      obtain ⟨h0, hh0, hne⟩ := hχ
      set S := ∑ h : H, χ ((h : (ZMod n)ˣ) : ZMod n) with hS
      have hSS : S = χ (h0 : ZMod n) * S := by
        rw [hS]
        conv_lhs => rw [← Equiv.sum_comp (Equiv.mulLeft (⟨h0, hh0⟩ : H))]
        rw [mul_sum]
        refine sum_congr rfl (fun h _ => ?_)
        simp only [Equiv.coe_mulLeft, Subgroup.coe_mul, Units.val_mul, map_mul]
      have : (1 - χ (h0 : ZMod n)) * S = 0 := by rw [sub_mul, one_mul, ← hSS, sub_self]
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hne))
  have htot : ∑ χ : DirichletCharacter ℂ n, ∑ h : H, χ ((h : (ZMod n)ˣ) : ZMod n)
      = (n.totient : ℂ) := by
    rw [sum_comm]
    simp_rw [DirichletCharacter.sum_characters_eq ℂ]
    rw [sum_eq_single (1 : H)]
    · simp
    · intro h _ hne
      rw [if_neg]
      intro h1
      exact hne (Subtype.ext (Units.ext (by simpa using h1)))
    · intro h; exact absurd (mem_univ _) h
  simp_rw [hsum] at htot
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul] at htot
  have : ((Fintype.card H * K.card : ℕ) : ℂ) = (n.totient : ℂ) := by push_cast; rw [← htot]; ring
  exact_mod_cast this

theorem not_dvd_small {p r : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (hr : 1 ≤ r) (d : ℤ) (hd0 : d ≠ 0)
    (hdb : d.natAbs ≤ 18) (h7 : ¬ (7 : ℤ) ∣ d) (h11 : ¬ (11 : ℤ) ∣ d) (h13 : ¬ (13 : ℤ) ∣ d)
    (h17 : ¬ (17 : ℤ) ∣ d) : ¬ ((p ^ r : ℕ) : ℤ) ∣ d := by
  intro h
  have hpd : (p : ℤ) ∣ d :=
    dvd_trans (by exact_mod_cast dvd_pow_self p (by omega : r ≠ 0)) h
  have hle : p ≤ d.natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 hd0) (Int.natCast_dvd.1 hpd)
  have hp18 : p ≤ 18 := le_trans hle hdb
  interval_cases p <;> first | exact h7 (by exact_mod_cast hpd) | exact h11 (by exact_mod_cast hpd) | exact h13 (by exact_mod_cast hpd) | exact h17 (by exact_mod_cast hpd) | (exfalso; norm_num at hp)

theorem six_le_card {p r : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hr : 1 ≤ r) (c : ℤ)
    (hc : c = 2 ∨ c = 3) (u : (ZMod (p ^ r))ˣ) (hu : (u : ZMod (p ^ r)) = (c : ZMod (p ^ r)))
    (H : Subgroup (ZMod (p ^ r))ˣ) [DecidablePred (· ∈ H)] (huH : u ∈ H) (hmH : (-1 : (ZMod (p ^ r))ˣ) ∈ H) :
    6 ≤ Fintype.card H := by
  classical
  set L : List (ZMod (p ^ r))ˣ := [1, u, u * u, -1, -u, -(u * u)] with hL
  have hvals : L.map (fun v : (ZMod (p ^ r))ˣ => (v : ZMod (p ^ r)))
      = ([1, c, c * c, -1, -c, -(c * c)] : List ℤ).map (fun z : ℤ => (z : ZMod (p ^ r))) := by
    simp [hL, hu]
  have hinj : ∀ x ∈ ([1, c, c * c, -1, -c, -(c * c)] : List ℤ),
      ∀ y ∈ ([1, c, c * c, -1, -c, -(c * c)] : List ℤ),
      (x : ZMod (p ^ r)) = (y : ZMod (p ^ r)) → x = y := by
    intro x hx y hy hxy
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hxy
    by_contra hne
    have hd0 : y - x ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hc with rfl | rfl <;>
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
      | exact hne rfl
      | exact not_dvd_small hp.out hp7 hr _ hd0 (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) hxy
  have hndZ : ([1, c, c * c, -1, -c, -(c * c)] : List ℤ).Nodup := by
    rcases hc with rfl | rfl <;> decide
  have hnd : L.Nodup := by
    have h1 := List.Nodup.map_on hinj hndZ
    have h2 : (L.map (fun v : (ZMod (p ^ r))ˣ => (v : ZMod (p ^ r)))).Nodup := by
      rw [hvals]; exact h1
    exact List.Nodup.of_map _ h2
  have hsub : L.toFinset ⊆ univ.filter (· ∈ H) := by
    intro v hv
    rw [List.mem_toFinset] at hv
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have hmu : -u ∈ H := by rw [← neg_one_mul]; exact H.mul_mem hmH huH
    have hmuu : -(u * u) ∈ H := by rw [← neg_one_mul]; exact H.mul_mem hmH (H.mul_mem huH huH)
    simp only [hL, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact H.one_mem
    · exact huH
    · exact H.mul_mem huH huH
    · exact hmH
    · exact hmu
    · exact hmuu
  have := card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd] at this
  rw [Fintype.card_subtype]
  simpa [hL] using this

theorem coprime_small {p r : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) (c : ℕ) (hc : c = 2 ∨ c = 3) :
    c.Coprime (p ^ r) := by
  apply Nat.Coprime.pow_right
  rcases hc with rfl | rfl
  · exact (Nat.coprime_primes Nat.prime_two hp).2 (by omega)
  · exact (Nat.coprime_primes Nat.prime_three hp).2 (by omega)

theorem card_fixed_le {p r : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hr : 1 ≤ r) (c : ℕ)
    (hc : c = 2 ∨ c = 3) (S : Finset (DirichletCharacter ℂ (p ^ r))) (z : ℂ)
    (hS : ∀ ψ ∈ S, ψ (-1) = -1 ∧ ψ (c : ZMod (p ^ r)) = z) :
    6 * S.card ≤ (p ^ r).totient := by
  classical
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  rcases S.eq_empty_or_nonempty with h | ⟨ψ0, hψ0⟩
  · rw [h]; simp
  set u : (ZMod (p ^ r))ˣ := ZMod.unitOfCoprime c (coprime_small hp.out hp7 c hc) with hu
  have hucoe : (u : ZMod (p ^ r)) = (c : ZMod (p ^ r)) := ZMod.coe_unitOfCoprime _ _
  set H := Subgroup.closure ({u, -1} : Set (ZMod (p ^ r))ˣ) with hH
  have huH : u ∈ H := Subgroup.subset_closure (by simp)
  have hmH : (-1 : (ZMod (p ^ r))ˣ) ∈ H := Subgroup.subset_closure (by simp)
  have h6 : 6 ≤ Fintype.card H := by
    refine six_le_card hp7 hr (c : ℤ) (by rcases hc with rfl | rfl <;> simp) u
      (by rw [hucoe]; simp) H huH hmH
  set K := univ.filter (fun χ : DirichletCharacter ℂ (p ^ r) => ∀ h ∈ H, χ (h : ZMod (p ^ r)) = 1)
  have hHK := card_mul_card_triv H
  
  have hSK : S.card ≤ K.card := by
    refine card_le_card_of_injOn (fun ψ => ψ * ψ0⁻¹) ?_ ?_
    · intro ψ hψ
      rw [Finset.mem_coe, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      intro h hh
      have hle : H ≤ (ψ * ψ0⁻¹).toUnitHom.ker := by
        rw [hH, Subgroup.closure_le]
        intro v hv
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
        rw [SetLike.mem_coe, MonoidHom.mem_ker]
        apply Units.ext
        rw [MulChar.coe_toUnitHom, Units.val_one]
        obtain ⟨h1, h2⟩ := hS ψ hψ
        obtain ⟨h1', h2'⟩ := hS ψ0 hψ0
        have hz : z ≠ 0 := by
          rw [← h2', ← hucoe]
          intro h0
          have := ψ0.unit_norm_eq_one u
          rw [h0, norm_zero] at this
          exact zero_ne_one this
        rcases hv with rfl | rfl
        · show ψ (u : ZMod (p ^ r)) * ψ0⁻¹ (u : ZMod (p ^ r)) = 1
          rw [MulChar.inv_apply_eq_inv', hucoe, h2, h2', mul_inv_cancel₀ hz]
        · show ψ ((-1 : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) * ψ0⁻¹ ((-1 : (ZMod (p ^ r))ˣ) : ZMod (p ^ r)) = 1
          rw [MulChar.inv_apply_eq_inv', Units.val_neg, Units.val_one, h1, h1']; norm_num
      have := hle hh
      rw [MonoidHom.mem_ker] at this
      have := congrArg Units.val this
      rwa [MulChar.coe_toUnitHom, Units.val_one] at this
    · intro x _ y _ hxy
      exact mul_right_cancel hxy
  have : 6 * K.card ≤ (p ^ r).totient := by rw [← hHK]; exact Nat.mul_le_mul_right _ h6
  omega

theorem changeLevel_neg_one' {m n : ℕ} [NeZero n] (h : m ∣ n) (ψ : DirichletCharacter ℂ m) :
    DirichletCharacter.changeLevel h ψ (-1) = ψ (-1) := by
  have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ h (-1)
  simp only [Units.val_neg, Units.val_one] at h1
  rw [h1, ZMod.cast_neg h, ZMod.cast_one h]

open Classical in

theorem card_odd_prim_lower {p r : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hr : 1 ≤ r) :
    (p ^ r).totient ≤
      2 * ((univ.filter (fun ψ : DirichletCharacter ℂ (p ^ r) => ψ (-1) = -1)).filter
        (fun ψ => ψ.IsPrimitive)).card + (p ^ (r - 1)).totient := by
  classical
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  haveI : NeZero (p ^ (r - 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hq7 : 7 ≤ p ^ r := le_trans hp7 (Nat.le_self_pow (by omega) p)
  haveI : Fact (2 < p ^ r) := ⟨by omega⟩
  have hm1 : (-1 : ZMod (p ^ r)) ≠ 1 := ZMod.neg_one_ne_one
  have hd := pred_dvd p r
  set X := univ.filter (fun ψ : DirichletCharacter ℂ (p ^ r) => ψ (-1) = -1) with hX
  set X' := univ.filter (fun ψ : DirichletCharacter ℂ (p ^ (r - 1)) => ψ (-1) = -1) with hX'
  
  have hP := Erdos634.LemmaSG.parity_sum (-1) (Or.inr rfl) (1 : ZMod (p ^ r))
  rw [DirichletCharacter.sum_characters_eq ℂ, DirichletCharacter.sum_characters_eq ℂ, if_pos rfl,
    if_neg hm1, mul_zero, add_zero, ← hX] at hP
  simp only [MulChar.map_one, mul_one, sum_const, nsmul_eq_mul] at hP
  have hXc : 2 * X.card = (p ^ r).totient := by
    have : ((2 * X.card : ℕ) : ℂ) = ((p ^ r).totient : ℂ) := by push_cast; rw [← hP]; ring
    exact_mod_cast this
  
  have hP' := Erdos634.LemmaSG.parity_sum (-1) (Or.inr rfl) (1 : ZMod (p ^ (r - 1)))
  rw [DirichletCharacter.sum_characters_eq ℂ, DirichletCharacter.sum_characters_eq ℂ, if_pos rfl,
    ← hX'] at hP'
  simp only [MulChar.map_one, mul_one, sum_const, nsmul_eq_mul] at hP'
  have hX'c : 2 * X'.card ≤ (p ^ (r - 1)).totient := by
    by_cases h1 : (-1 : ZMod (p ^ (r - 1))) = 1
    · rw [if_pos h1] at hP'
      have : ((2 * X'.card : ℕ) : ℂ) = 0 := by push_cast; linear_combination hP'
      have : 2 * X'.card = 0 := by exact_mod_cast this
      omega
    · rw [if_neg h1, mul_zero, add_zero] at hP'
      have : ((2 * X'.card : ℕ) : ℂ) = ((p ^ (r - 1)).totient : ℂ) := by
        push_cast; linear_combination hP'
      have : 2 * X'.card = (p ^ (r - 1)).totient := by exact_mod_cast this
      omega
  
  have hsub : X.filter (fun ψ => ¬ ψ.IsPrimitive) ⊆ X'.image (DirichletCharacter.changeLevel hd) := by
    intro ψ hψ
    obtain ⟨hψX, hnp⟩ := mem_filter.1 hψ
    have hpar := (mem_filter.1 hψX).2
    have hf : ψ.FactorsThrough (p ^ (r - 1)) :=
      not_not.1 (fun h' => hnp ((isPrimitive_iff_not_factorsThrough hr ψ).2 h'))
    have heq := hf.eq_changeLevel
    rw [mem_image]
    refine ⟨hf.χ₀, mem_filter.2 ⟨mem_univ _, ?_⟩, heq.symm⟩
    rw [← changeLevel_neg_one' hd, ← heq]; exact hpar
  have hc1 := card_le_card hsub
  have hc2 := card_image_le (s := X') (f := DirichletCharacter.changeLevel hd)
  have hsplit := card_filter_add_card_filter_not (s := X) (fun ψ => ψ.IsPrimitive)
  omega

theorem totient_pred_le {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    (p - 1) * (p ^ (r - 1)).totient ≤ (p ^ r).totient := by
  rcases Nat.lt_or_ge r 2 with h | h
  · obtain rfl : r = 1 := by omega
    simp [Nat.totient_prime hp]
  · have htot : (p ^ r).totient = p * (p ^ (r - 1)).totient := by
      rw [show p ^ r = p * p ^ (r - 1) by rw [← pow_succ']; congr 1; omega]
      exact Nat.totient_mul_of_dvd (dvd_pow_self p (by omega))
    rw [htot]
    exact Nat.mul_le_mul_right _ (Nat.sub_le p 1)

theorem lemmaG2 {p r : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hr : 1 ≤ r) (a b : ℂ)
    (_ha : a ≠ 0) (_hb : b ≠ 0) :
    ∃ ψ : DirichletCharacter ℂ (p ^ r), ψ.IsPrimitive ∧ ψ.Odd ∧
      ψ (2 : ZMod (p ^ r)) ≠ a ∧ ψ (3 : ZMod (p ^ r)) ≠ b := by
  classical
  set O := (univ.filter (fun ψ : DirichletCharacter ℂ (p ^ r) => ψ (-1) = -1)).filter
    (fun ψ => ψ.IsPrimitive) with hO
  set B2 := O.filter (fun ψ => ψ (2 : ZMod (p ^ r)) = a) with hB2
  set B3 := O.filter (fun ψ => ψ (3 : ZMod (p ^ r)) = b) with hB3
  have hmemO : ∀ ψ ∈ O, ψ (-1) = -1 ∧ ψ.IsPrimitive := by
    intro ψ hψ
    obtain ⟨h1, h2⟩ := mem_filter.1 hψ
    exact ⟨(mem_filter.1 h1).2, h2⟩
  have h2 : 6 * B2.card ≤ (p ^ r).totient := by
    refine card_fixed_le hp7 hr 2 (Or.inl rfl) B2 a (fun ψ hψ => ?_)
    obtain ⟨hψO, hψa⟩ := mem_filter.1 hψ
    exact ⟨(hmemO ψ hψO).1, by simpa using hψa⟩
  have h3 : 6 * B3.card ≤ (p ^ r).totient := by
    refine card_fixed_le hp7 hr 3 (Or.inr rfl) B3 b (fun ψ hψ => ?_)
    obtain ⟨hψO, hψb⟩ := mem_filter.1 hψ
    exact ⟨(hmemO ψ hψO).1, by simpa using hψb⟩
  have hlow := card_odd_prim_lower (p := p) hp7 hr
  rw [← hO] at hlow
  have hpred := totient_pred_le hp.out hr
  have hφ : 0 < (p ^ r).totient := Nat.totient_pos.2 (pow_pos hp.out.pos r)
  have hlt : (B2 ∪ B3).card < O.card := by
    refine lt_of_le_of_lt (card_union_le B2 B3) ?_
    by_contra hge
    push Not at hge
    
    have h4 : (p ^ r).totient ≤ 3 * (p ^ (r - 1)).totient := by omega
    have h5 : (p - 1) * (p ^ r).totient ≤ 3 * (p ^ r).totient := by
      calc (p - 1) * (p ^ r).totient ≤ (p - 1) * (3 * (p ^ (r - 1)).totient) :=
            Nat.mul_le_mul_left _ h4
        _ = 3 * ((p - 1) * (p ^ (r - 1)).totient) := by ring
        _ ≤ 3 * (p ^ r).totient := Nat.mul_le_mul_left _ hpred
    have := Nat.le_of_mul_le_mul_right h5 hφ
    omega
  obtain ⟨ψ, hψO, hψn⟩ := exists_mem_notMem_of_card_lt_card hlt
  obtain ⟨hodd, hprim⟩ := hmemO ψ hψO
  refine ⟨ψ, hprim, hodd, fun h => hψn (mem_union_left _ (mem_filter.2 ⟨hψO, h⟩)),
    fun h => hψn (mem_union_right _ (mem_filter.2 ⟨hψO, h⟩))⟩

theorem lemmaG2_witness : ∃ ψ : DirichletCharacter ℂ (7 ^ 2), ψ.IsPrimitive ∧ ψ.Odd ∧
    ψ (2 : ZMod (7 ^ 2)) ≠ 1 ∧ ψ (3 : ZMod (7 ^ 2)) ≠ 1 :=
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  lemmaG2 (p := 7) (r := 2) le_rfl (by norm_num) 1 1 one_ne_zero one_ne_zero

end Erdos634.LemmaSG2Avoid
end PackMod_13_02

section PackMod_13_03
open scoped Classical

namespace Erdos634.Geometry

variable {N : ℕ}

theorem Tri.pi_sub_angleAt_mem (G : GridChar ℝ) (T : Tri)
    (h : ∀ k, ((T.angleAt k : ℝ) : Real.Angle) ∈ G.L) (k : Fin 3) :
    ((Real.pi - T.angleAt k : ℝ) : Real.Angle) ∈ G.L := by
  rw [Real.Angle.coe_sub]
  exact G.L.sub_mem G.pi_mem (h k)

theorem Tri.flux_grid_of_pos (G : GridChar ℝ) (T : Tri) (hT : 0 < T.det)
    (h : ∀ k, ((T.angleAt k : ℝ) : Real.Angle) ∈ G.L) :
    T.flux G.weight = G.weight (T.leftUnit 0) *
      (T.oppLen 2 + G.chi ((Real.pi - T.angleAt 1 : ℝ) : Real.Angle) * T.oppLen 0
        + G.chi ((Real.pi - T.angleAt 1 : ℝ) : Real.Angle)
          * G.chi ((Real.pi - T.angleAt 2 : ℝ) : Real.Angle) * T.oppLen 1) := by
  have t1 := T.leftUnit_turn_of_pos hT 0
  have t2 := T.leftUnit_turn_of_pos hT 1
  simp only [show (0:Fin 3) + 1 = 1 from rfl, show (1:Fin 3) + 1 = 2 from rfl] at t1 t2
  have w1 : G.weight (T.leftUnit 1)
      = G.chi ((Real.pi - T.angleAt 1 : ℝ) : Real.Angle) * G.weight (T.leftUnit 0) := by
    unfold GridChar.weight
    rw [t1, G.val_add _ (T.pi_sub_angleAt_mem G h 1)]
  have w2 : G.weight (T.leftUnit 2)
      = G.chi ((Real.pi - T.angleAt 2 : ℝ) : Real.Angle) * G.weight (T.leftUnit 1) := by
    unfold GridChar.weight
    rw [t2, G.val_add _ (T.pi_sub_angleAt_mem G h 2)]
  unfold Tri.flux Tri.oppLen
  rw [Fin.sum_univ_three]
  simp only [show (0:Fin 3) + 1 = 1 from rfl, show (1:Fin 3) + 1 = 2 from rfl,
    show (2:Fin 3) + 1 = 0 from rfl, show (0:Fin 3) + 2 = 2 from rfl,
    show (1:Fin 3) + 2 = 0 from rfl, show (2:Fin 3) + 2 = 1 from rfl, smul_eq_mul]
  rw [w2, w1]
  ring

theorem Tri.flux_grid_of_neg (G : GridChar ℝ) (T : Tri) (hT : T.det < 0)
    (h : ∀ k, ((T.angleAt k : ℝ) : Real.Angle) ∈ G.L) :
    T.flux G.weight = G.weight (T.leftUnit 2) *
      (T.oppLen 1 + G.chi ((Real.pi - T.angleAt 2 : ℝ) : Real.Angle) * T.oppLen 0
        + G.chi ((Real.pi - T.angleAt 2 : ℝ) : Real.Angle)
          * G.chi ((Real.pi - T.angleAt 1 : ℝ) : Real.Angle) * T.oppLen 2) := by
  have t0 := T.leftUnit_turn_of_neg hT 0
  have t1 := T.leftUnit_turn_of_neg hT 1
  simp only [show (0:Fin 3) + 1 = 1 from rfl, show (1:Fin 3) + 1 = 2 from rfl] at t0 t1
  have w1 : G.weight (T.leftUnit 1)
      = G.chi ((Real.pi - T.angleAt 2 : ℝ) : Real.Angle) * G.weight (T.leftUnit 2) := by
    unfold GridChar.weight
    rw [t1, G.val_add _ (T.pi_sub_angleAt_mem G h 2)]
  have w0 : G.weight (T.leftUnit 0)
      = G.chi ((Real.pi - T.angleAt 1 : ℝ) : Real.Angle) * G.weight (T.leftUnit 1) := by
    unfold GridChar.weight
    rw [t0, G.val_add _ (T.pi_sub_angleAt_mem G h 1)]
  unfold Tri.flux Tri.oppLen
  rw [Fin.sum_univ_three]
  simp only [show (0:Fin 3) + 1 = 1 from rfl, show (1:Fin 3) + 1 = 2 from rfl,
    show (2:Fin 3) + 1 = 0 from rfl, show (0:Fin 3) + 2 = 2 from rfl,
    show (1:Fin 3) + 2 = 0 from rfl, show (2:Fin 3) + 2 = 1 from rfl, smul_eq_mul]
  rw [w0, w1]
  ring

noncomputable def GridChar.tileValue (G : GridChar ℝ) (T : Tri) : ℝ :=
  ∑ k : Fin 3, G.chi ((Real.pi - T.angleAt k : ℝ) : Real.Angle) * T.oppLen k

theorem Tri.chi_prod (G : GridChar ℝ) (T : Tri)
    (h : ∀ k, ((T.angleAt k : ℝ) : Real.Angle) ∈ G.L) :
    G.chi ((Real.pi - T.angleAt 0 : ℝ) : Real.Angle)
      * G.chi ((Real.pi - T.angleAt 1 : ℝ) : Real.Angle)
      * G.chi ((Real.pi - T.angleAt 2 : ℝ) : Real.Angle) = 1 := by
  have m0 := T.pi_sub_angleAt_mem G h 0
  have m1 := T.pi_sub_angleAt_mem G h 1
  have m2 := T.pi_sub_angleAt_mem G h 2
  rw [← G.chi_add m0 m1, ← G.chi_add (G.L.add_mem m0 m1) m2, ← Real.Angle.coe_add,
    ← Real.Angle.coe_add]
  have hs : (Real.pi - T.angleAt 0) + (Real.pi - T.angleAt 1) + (Real.pi - T.angleAt 2)
      = 2 * Real.pi := by linarith [T.angleAt_sum]
  rw [hs, Real.Angle.coe_two_pi, G.chi_zero]

theorem Tri.flux_grid_pm (G : GridChar ℝ) (hsq : ∀ l ∈ G.L, G.chi l * G.chi l = 1) (T : Tri)
    (h : ∀ k, ((T.angleAt k : ℝ) : Real.Angle) ∈ G.L) :
    T.flux G.weight = G.tileValue T ∨ T.flux G.weight = - G.tileValue T := by
  have hc0 := hsq _ (T.pi_sub_angleAt_mem G h 0)
  have hc1 := hsq _ (T.pi_sub_angleAt_mem G h 1)
  have hc2 := hsq _ (T.pi_sub_angleAt_mem G h 2)
  have hprod := T.chi_prod G h
  have hK : G.tileValue T
      = G.chi ((Real.pi - T.angleAt 0 : ℝ) : Real.Angle) * T.oppLen 0
        + G.chi ((Real.pi - T.angleAt 1 : ℝ) : Real.Angle) * T.oppLen 1
        + G.chi ((Real.pi - T.angleAt 2 : ℝ) : Real.Angle) * T.oppLen 2 := by
    unfold GridChar.tileValue
    rw [Fin.sum_univ_three]
  set c0 := G.chi ((Real.pi - T.angleAt 0 : ℝ) : Real.Angle) with hc0def
  set c1 := G.chi ((Real.pi - T.angleAt 1 : ℝ) : Real.Angle) with hc1def
  set c2 := G.chi ((Real.pi - T.angleAt 2 : ℝ) : Real.Angle) with hc2def
  rcases T.det_pos_or_neg with hT | hT
  · rw [T.flux_grid_of_pos G hT h, hK]
    set w := G.weight (T.leftUnit 0) with hwdef
    have hw : w * w = 1 := G.val_sq hsq _
    have e1 : c0 * c2 = c1 := by linear_combination c1 * hprod - (c0 * c2) * hc1
    have key : w * (T.oppLen 2 + c1 * T.oppLen 0 + c1 * c2 * T.oppLen 1)
        = (w * c2) * (c0 * T.oppLen 0 + c1 * T.oppLen 1 + c2 * T.oppLen 2) := by
      linear_combination (-(w * T.oppLen 0)) * e1 - (w * T.oppLen 2) * hc2
    have hs : (w * c2) * (w * c2) = 1 := by linear_combination c2 * c2 * hw + hc2
    rw [key]
    rcases mul_self_eq_one_iff.mp hs with h1 | h1
    · left; rw [h1, one_mul]
    · right; rw [h1, neg_one_mul]
  · rw [T.flux_grid_of_neg G hT h, hK]
    set w := G.weight (T.leftUnit 2) with hwdef
    have hw : w * w = 1 := G.val_sq hsq _
    have e2 : c0 * c1 = c2 := by linear_combination c2 * hprod - (c0 * c1) * hc2
    have key : w * (T.oppLen 1 + c2 * T.oppLen 0 + c2 * c1 * T.oppLen 2)
        = (w * c1) * (c0 * T.oppLen 0 + c1 * T.oppLen 1 + c2 * T.oppLen 2) := by
      linear_combination (-(w * T.oppLen 0)) * e2 - (w * T.oppLen 1) * hc1
    have hs : (w * c1) * (w * c1) = 1 := by linear_combination c1 * c1 * hw + hc1
    rw [key]
    rcases mul_self_eq_one_iff.mp hs with h1 | h1
    · left; rw [h1, one_mul]
    · right; rw [h1, neg_one_mul]

theorem Tri.Congruent.exists_perm {T U : Tri} (h : T.Congruent U) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ k, T.angleAt k = U.angleAt (σ k) ∧ T.oppLen k = U.oppLen (σ k) := by
  obtain ⟨σ, hd⟩ := h.dist_eq
  refine ⟨σ, fun k => ?_⟩
  have hne1 : k + 1 ≠ k := by fin_cases k <;> decide
  have hne2 : k + 2 ≠ k := by fin_cases k <;> decide
  have hne12 : k + 1 ≠ k + 2 := by fin_cases k <;> decide
  have hT1 : T.pts (k + 1) ≠ T.pts k := fun hh => hne1 (T.indep.injective hh)
  have hT2 : T.pts (k + 2) ≠ T.pts k := fun hh => hne2 (T.indep.injective hh)
  have hs1 : σ (k + 1) ≠ σ k := fun hh => hne1 (σ.injective hh)
  have hs2 : σ (k + 2) ≠ σ k := fun hh => hne2 (σ.injective hh)
  have hs12 : σ (k + 1) ≠ σ (k + 2) := fun hh => hne12 (σ.injective hh)
  have hang : T.angleAt k = cornerAngle (U.pts (σ (k + 1))) (U.pts (σ k)) (U.pts (σ (k + 2))) := by
    unfold Tri.angleAt cornerAngle
    exact angle_of_sss (hd (k + 1) k) (hd k (k + 2)) (hd (k + 1) (k + 2)) hT1 hT2
  have hopp : T.oppLen k = dist (U.pts (σ (k + 1))) (U.pts (σ (k + 2))) := hd (k + 1) (k + 2)
  have hsum : σ k + 1 ≠ σ k + 2 := by
    intro hh
    have := add_left_cancel hh
    exact absurd this (by decide)
  rcases fin3_cases _ _ hs1 with ha | ha
  · rcases fin3_cases _ _ hs2 with hb | hb
    · exact absurd (ha.trans hb.symm) hs12
    · refine ⟨?_, ?_⟩
      · rw [hang, ha, hb]; rfl
      · rw [hopp, ha, hb]; rfl
  · rcases fin3_cases _ _ hs2 with hb | hb
    · refine ⟨?_, ?_⟩
      · rw [hang, ha, hb]
        unfold Tri.angleAt cornerAngle
        exact EuclideanGeometry.angle_comm _ _ _
      · rw [hopp, ha, hb, dist_comm]; rfl
    · exact absurd (ha.trans hb.symm) hs12

theorem GridChar.tileValue_congr (G : GridChar ℝ) {T U : Tri} (h : T.Congruent U) :
    G.tileValue T = G.tileValue U := by
  obtain ⟨σ, hσ⟩ := h.exists_perm
  unfold GridChar.tileValue
  rw [← Equiv.sum_comp σ
    (fun j => G.chi ((Real.pi - U.angleAt j : ℝ) : Real.Angle) * U.oppLen j)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [(hσ k).1, (hσ k).2]

theorem CongruentDissection.target_flux_signs (D : CongruentDissection N) (G : GridChar ℝ)
    (hsq : ∀ l ∈ G.L, G.chi l * G.chi l = 1)
    (h : ∀ k, ((D.model.angleAt k : ℝ) : Real.Angle) ∈ G.L) :
    ∃ S : ℤ, (2 : ℤ) ∣ S - N ∧ |S| ≤ N ∧
      D.target.flux G.weight = (S : ℝ) * G.tileValue D.model := by
  set K := G.tileValue D.model with hKdef
  have htile : ∀ i, (D.tile i).flux G.weight = K ∨ (D.tile i).flux G.weight = -K := by
    intro i
    obtain ⟨σ, hσ⟩ := (D.tiles_congruent i).exists_perm
    have hi : ∀ k, (((D.tile i).angleAt k : ℝ) : Real.Angle) ∈ G.L := fun k => by
      rw [(hσ k).1]; exact h _
    rw [hKdef, ← G.tileValue_congr (D.tiles_congruent i)]
    exact (D.tile i).flux_grid_pm G hsq hi
  let ε : Fin N → ℤ := fun i => if (D.tile i).flux G.weight = K then 1 else -1
  have hε : ∀ i, ε i = 1 ∨ ε i = -1 := by
    intro i
    by_cases hi : (D.tile i).flux G.weight = K
    · left; exact if_pos hi
    · right; exact if_neg hi
  have hεval : ∀ i, (D.tile i).flux G.weight = (ε i : ℝ) * K := by
    intro i
    by_cases hi : (D.tile i).flux G.weight = K
    · rw [show ε i = 1 from if_pos hi]; push_cast; rw [one_mul, hi]
    · rw [show ε i = -1 from if_neg hi]; push_cast
      rcases htile i with h1 | h1
      · exact absurd h1 hi
      · rw [h1, neg_one_mul]
  refine ⟨∑ i, ε i, InvariantCore.integrality_parity N ε hε, ?_, ?_⟩
  · calc |∑ i, ε i| ≤ ∑ i, |ε i| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ _i : Fin N, (1 : ℤ) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rcases hε i with h1 | h1 <;> rw [h1] <;> rfl
      _ = N := by simp
  · rw [← D.flux_cancel G.weight G.weight_odd]
    rw [Finset.sum_congr rfl fun i _ => hεval i, ← Finset.sum_mul]
    push_cast
    rfl

end Erdos634.Geometry
end PackMod_13_03

section PackMod_13_04
open scoped BigOperators
open Finset
open scoped Classical

namespace Erdos634.LemmaSGpp

open Erdos634.LemmaSN (pred_dvd isPrimitive_iff_not_factorsThrough)

def SpPP (q k : ℕ) (z : ℤ) : Prop :=
  z ≡ 1 [ZMOD (q : ℤ) ^ k] ∨ (q = 3 ∧ k = 1 ∧ z ≡ -1 [ZMOD 3]) ∨
    (q = 2 ∧ 2 ≤ k ∧ z ≡ 1 + 2 ^ (k - 1) [ZMOD 2 ^ k])

section PP
variable {q v : ℕ} [hq : Fact q.Prime]

theorem sum_prim (hv : 1 ≤ v) (g : (ZMod (q ^ v))ˣ) :
    ∑ χ ∈ univ.filter (fun χ : DirichletCharacter ℂ (q ^ v) => χ.IsPrimitive), χ (g : ZMod (q ^ v))
      = (if (g : ZMod (q ^ v)) = 1 then (((q ^ v).totient : ℕ) : ℂ) else 0) -
        (if ((g : ZMod (q ^ v)).cast : ZMod (q ^ (v - 1))) = 1
          then (((q ^ (v - 1)).totient : ℕ) : ℂ) else 0) := by
  classical
  haveI : NeZero (q ^ v) := ⟨pow_ne_zero _ hq.out.ne_zero⟩
  haveI : NeZero (q ^ (v - 1)) := ⟨pow_ne_zero _ hq.out.ne_zero⟩
  have hd := pred_dvd q v
  have hall := DirichletCharacter.sum_characters_eq ℂ (g : ZMod (q ^ v))
  have hall' := DirichletCharacter.sum_characters_eq ℂ
    (((g : ZMod (q ^ v)).cast : ZMod (q ^ (v - 1))))
  rw [← sum_filter_add_sum_filter_not univ (fun χ : DirichletCharacter ℂ (q ^ v) => χ.IsPrimitive)]
    at hall
  have hY : univ.filter (fun χ : DirichletCharacter ℂ (q ^ v) => ¬ χ.IsPrimitive)
      = univ.map ⟨DirichletCharacter.changeLevel hd, DirichletCharacter.changeLevel_injective hd⟩ := by
    ext ψ
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · intro hnp
      have hf : ψ.FactorsThrough (q ^ (v - 1)) :=
        not_not.1 (fun h' => hnp ((isPrimitive_iff_not_factorsThrough hv ψ).2 h'))
      exact ⟨hf.χ₀, hf.eq_changeLevel.symm⟩
    · rintro ⟨ψ', rfl⟩ hprim
      exact (isPrimitive_iff_not_factorsThrough hv _).1 hprim ⟨hd, ψ', rfl⟩
  rw [hY, sum_map] at hall
  simp only [Function.Embedding.coeFn_mk, DirichletCharacter.changeLevel_eq_cast_of_dvd] at hall
  rw [hall'] at hall
  linear_combination hall

theorem totient_lt (hv : 1 ≤ v) (h2 : q ^ v ≠ 2) : (q ^ (v - 1)).totient < (q ^ v).totient := by
  have hq2 := hq.out.two_le
  rcases Nat.lt_or_ge v 2 with h | h
  · obtain rfl : v = 1 := by omega
    simp only [pow_one, Nat.sub_self, pow_zero, Nat.totient_one] at h2 ⊢
    rw [Nat.totient_prime hq.out]; omega
  · have htot : (q ^ v).totient = q * (q ^ (v - 1)).totient := by
      rw [show q ^ v = q * q ^ (v - 1) by rw [← pow_succ']; congr 1; omega]
      exact Nat.totient_mul_of_dvd (dvd_pow_self q (by omega))
    have : 0 < (q ^ (v - 1)).totient := Nat.totient_pos.2 (by positivity)
    rw [htot]; nlinarith

theorem card_prim (hv : 1 ≤ v) :
    (univ.filter (fun χ : DirichletCharacter ℂ (q ^ v) => χ.IsPrimitive)).card +
      (q ^ (v - 1)).totient = (q ^ v).totient := by
  classical
  have h := sum_prim hv (1 : (ZMod (q ^ v))ˣ)
  haveI : NeZero (q ^ v) := ⟨pow_ne_zero _ hq.out.ne_zero⟩
  rw [if_pos Units.val_one, if_pos (by rw [Units.val_one]; exact ZMod.cast_one (pred_dvd q v))] at h
  simp only [Units.val_one, MulChar.map_one, sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast (show (((univ.filter (fun χ : DirichletCharacter ℂ (q ^ v) => χ.IsPrimitive)).card
    + (q ^ (v - 1)).totient : ℕ) : ℂ) = (q ^ v).totient by push_cast; rw [h]; ring)

theorem exists_primitive_pp (hv : 1 ≤ v) (h2 : q ^ v ≠ 2) :
    ∃ χ : DirichletCharacter ℂ (q ^ v), χ.IsPrimitive := by
  classical
  have hc := card_prim (q := q) hv
  have hl := totient_lt (q := q) hv h2
  obtain ⟨χ, hχ⟩ := card_pos.1 (show 0 < (univ.filter
    (fun χ : DirichletCharacter ℂ (q ^ v) => χ.IsPrimitive)).card by omega)
  exact ⟨χ, (mem_filter.1 hχ).2⟩

theorem all_neg_one {ι : Type*} (s : Finset ι) (w : ι → ℂ) (hn : ∀ i ∈ s, ‖w i‖ = 1)
    (hs : ∑ i ∈ s, w i = -(s.card : ℂ)) : ∀ i ∈ s, w i = -1 := by
  have hre : ∑ i ∈ s, (1 + (w i).re) = 0 := by
    have := congrArg Complex.re hs
    rw [Complex.re_sum] at this
    simp only [Complex.neg_re, Complex.natCast_re] at this
    rw [sum_add_distrib, this]; simp
  have hnn : ∀ i ∈ s, 0 ≤ 1 + (w i).re := by
    intro i hi
    have := Complex.abs_re_le_norm (w i)
    rw [hn i hi] at this
    linarith [neg_abs_le (w i).re]
  intro i hi
  have h1 := (sum_eq_zero_iff_of_nonneg hnn).1 hre i hi
  have hsq := Complex.sq_norm (w i)
  rw [hn i hi, Complex.normSq_apply] at hsq
  have hr : (w i).re = -1 := by linarith
  have him : (w i).im = 0 := by nlinarith
  exact Complex.ext (by simp [hr]) (by simp [him])

theorem lemmaGpp (hv : 1 ≤ v) (h2 : q ^ v ≠ 2) (g : (ZMod (q ^ v))ˣ) (z : ℤ)
    (hz : ((z : ℤ) : ZMod (q ^ v)) = g) :
    ((∃ c : ℂ, ∀ χ : DirichletCharacter ℂ (q ^ v), χ.IsPrimitive → χ (g : ZMod (q ^ v)) = c) ↔
      SpPP q v z) ∧
    (SpPP q v z → ∀ χ : DirichletCharacter ℂ (q ^ v), χ.IsPrimitive →
      χ (g : ZMod (q ^ v)) = if z ≡ 1 [ZMOD (q : ℤ) ^ v] then 1 else -1) := by
  classical
  haveI : NeZero (q ^ v) := ⟨pow_ne_zero _ hq.out.ne_zero⟩
  have hq2 := hq.out.two_le
  have hS := sum_prim hv g
  have hcard := card_prim (q := q) hv
  have hlt := totient_lt (q := q) hv h2
  set Pr := univ.filter (fun χ : DirichletCharacter ℂ (q ^ v) => χ.IsPrimitive) with hPr
  set T := (q ^ v).totient
  set D := (q ^ (v - 1)).totient
  
  have e1 : (g : ZMod (q ^ v)) = 1 ↔ z ≡ 1 [ZMOD (q : ℤ) ^ v] := by
    rw [← hz, ← Int.cast_one, ZMod.intCast_eq_intCast_iff]; push_cast; rfl
  have e0 : ((g : ZMod (q ^ v)).cast : ZMod (q ^ (v - 1))) = 1 ↔
      z ≡ 1 [ZMOD (q : ℤ) ^ (v - 1)] := by
    rw [← hz, ZMod.cast_intCast (pred_dvd q v), ← Int.cast_one, ZMod.intCast_eq_intCast_iff]
    push_cast; rfl
  
  have hT2 : T = 2 * D ↔ (q = 2 ∧ 2 ≤ v) ∨ (q = 3 ∧ v = 1) := by
    rcases Nat.lt_or_ge v 2 with h | h
    · obtain rfl : v = 1 := by omega
      show (q ^ 1).totient = 2 * (q ^ 0).totient ↔ _
      rw [pow_zero, pow_one, Nat.totient_one, Nat.totient_prime hq.out]
      omega
    · have htot : T = q * D := by
        simp only [T, D]
        rw [show q ^ v = q * q ^ (v - 1) by rw [← pow_succ']; congr 1; omega]
        exact Nat.totient_mul_of_dvd (dvd_pow_self q (by omega))
      have : 0 < D := Nat.totient_pos.2 (by positivity)
      rw [htot]
      constructor
      · intro e; left; exact ⟨Nat.eq_of_mul_eq_mul_right this (by linarith), h⟩
      · rintro (⟨rfl, -⟩ | ⟨-, h'⟩)
        · rfl
        · omega
  have hnorm : ∀ χ ∈ Pr, ‖χ (g : ZMod (q ^ v))‖ = 1 := fun χ _ => χ.unit_norm_eq_one g
  
  have hexc : SpPP q v z → ¬ z ≡ 1 [ZMOD (q : ℤ) ^ v] →
      z ≡ 1 [ZMOD (q : ℤ) ^ (v - 1)] ∧ T = 2 * D := by
    rintro (h | ⟨rfl, rfl, h⟩ | ⟨rfl, hk, h⟩) hn
    · exact absurd h hn
    · exact ⟨by simp [Int.modEq_one], hT2.2 (Or.inr ⟨rfl, rfl⟩)⟩
    · refine ⟨?_, hT2.2 (Or.inl ⟨rfl, hk⟩)⟩
      have hp : (2 : ℤ) ^ v = 2 ^ (v - 1) * 2 := by rw [← pow_succ]; congr 1; omega
      have hdv : (2 : ℤ) ^ (v - 1) ∣ 2 ^ v := ⟨2, hp⟩
      have h' := h.of_dvd hdv
      show z ≡ 1 [ZMOD ((2 : ℕ) : ℤ) ^ (v - 1)]
      push_cast
      refine h'.trans ?_
      rw [Int.modEq_iff_dvd]; exact ⟨-1, by ring⟩
  have hval : SpPP q v z → ∀ χ : DirichletCharacter ℂ (q ^ v), χ.IsPrimitive →
      χ (g : ZMod (q ^ v)) = if z ≡ 1 [ZMOD (q : ℤ) ^ v] then 1 else -1 := by
    intro hsp χ hχ
    by_cases h1 : z ≡ 1 [ZMOD (q : ℤ) ^ v]
    · rw [if_pos h1, e1.2 h1, map_one]
    · rw [if_neg h1]
      obtain ⟨h0, hT⟩ := hexc hsp h1
      rw [if_neg (fun h => h1 (e1.1 h)), if_pos (e0.2 h0), zero_sub] at hS
      refine all_neg_one Pr _ hnorm ?_ χ (mem_filter.2 ⟨mem_univ _, hχ⟩)
      rw [hS]; congr 1; exact_mod_cast (show D = Pr.card by omega)
  refine ⟨⟨?_, ?_⟩, hval⟩
  · rintro ⟨c, hc⟩
    by_cases h1 : z ≡ 1 [ZMOD (q : ℤ) ^ v]
    · exact Or.inl h1
    obtain ⟨χ0, hχ0⟩ := card_pos.1 (show 0 < Pr.card by omega)
    have hcn : ‖c‖ = 1 := by rw [← hc χ0 (mem_filter.1 hχ0).2]; exact hnorm χ0 hχ0
    rw [sum_congr rfl (fun χ hχ => hc χ (mem_filter.1 hχ).2), sum_const, nsmul_eq_mul,
      if_neg (fun h => h1 (e1.1 h)), zero_sub] at hS
    by_cases h0 : z ≡ 1 [ZMOD (q : ℤ) ^ (v - 1)]
    · rw [if_pos (e0.2 h0)] at hS
      have hPD : Pr.card = D := by
        have := congrArg norm hS
        rw [norm_mul, hcn, mul_one, norm_neg] at this
        simp only [Complex.norm_natCast] at this
        exact_mod_cast this
      have hT : T = 2 * D := by omega
      rcases hT2.1 hT with ⟨rfl, hk⟩ | ⟨rfl, rfl⟩
      · right; right; refine ⟨rfl, hk, ?_⟩
        have hp : (2 : ℤ) ^ v = 2 ^ (v - 1) * 2 := by rw [← pow_succ]; congr 1; omega
        push_cast at h0 h1
        obtain ⟨k, hk'⟩ := (Int.modEq_iff_dvd.1 h0)
        rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact absurd (Int.modEq_iff_dvd.2 ⟨j, by rw [hp]; linear_combination hk'⟩) h1
        · rw [Int.modEq_iff_dvd]; exact ⟨j + 1, by rw [hp]; linear_combination hk'⟩
      · right; left; refine ⟨rfl, rfl, ?_⟩
        have hu : (z : ZMod 3) ≠ 0 := by
          rw [show ((z : ℤ) : ZMod 3) = (g : ZMod (3 ^ 1)) from hz]; exact g.ne_zero
        rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd] at hu
        simp only [Int.ModEq, pow_one, Nat.cast_ofNat] at h1 ⊢
        push_cast at hu
        omega
    · rw [if_neg (fun h => h0 (e0.1 h)), neg_zero] at hS
      have : (Pr.card : ℂ) ≠ 0 := by exact_mod_cast (show Pr.card ≠ 0 by omega)
      rcases mul_eq_zero.1 hS with h | h
      · exact absurd h this
      · rw [h, norm_zero] at hcn; exact absurd hcn zero_ne_one
  · intro hsp; exact ⟨_, hval hsp⟩

end PP

end Erdos634.LemmaSGpp
end PackMod_13_04

section PackMod_13_05
namespace Erdos634.Realizable

open Erdos634.Geometry Erdos634.Subdivision Erdos634.Ladder

theorem Tri.ext' {T U : Tri} (h : T.pts = U.pts) : T = U := by
  cases T; cases U; simp_all

theorem Tri.eta (T : Tri) :
    (⟨![T.pts 0, T.pts 1, T.pts 2], by
        have h : (![T.pts 0, T.pts 1, T.pts 2] : Fin 3 → Plane) = T.pts := by
          funext x; fin_cases x <;> rfl
        rw [h]; exact T.indep⟩ : Tri) = T := by
  refine Tri.ext' ?_
  funext x; fin_cases x <;> rfl

noncomputable def scaleTri (r : ℝ) (hr : r ≠ 0) (T : Tri) : Tri where
  pts := (bigMap (T.pts 0) r) ∘ T.pts
  indep := T.indep.map' _ (bigMap_injective (T.pts 0) hr)

@[simp] theorem scaleTri_pts (r : ℝ) (hr : r ≠ 0) (T : Tri) (i : Fin 3) :
    (scaleTri r hr T).pts i = AffineMap.homothety (T.pts 0) r (T.pts i) := rfl

@[simp] theorem scaleTri_pts0 (r : ℝ) (hr : r ≠ 0) (T : Tri) :
    (scaleTri r hr T).pts 0 = T.pts 0 := by
  simp [scaleTri, bigMap, AffineMap.homothety_apply]

theorem scaleTri_scaleTri (r s : ℝ) (hr : r ≠ 0) (hs : s ≠ 0) (hrs : r * s ≠ 0) (T : Tri) :
    scaleTri r hr (scaleTri s hs T) = scaleTri (r * s) hrs T := by
  refine Tri.ext' ?_
  funext i
  simp only [scaleTri_pts, scaleTri_pts0, bigMap, AffineMap.homothety_apply, vsub_eq_sub,
    vadd_eq_add, scaleTri]
  simp only [Function.comp_apply, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
  module

noncomputable def scaleN (k : ℕ) (hk : 0 < k) (T : Tri) : Tri :=
  scaleTri (k : ℝ) (by exact_mod_cast hk.ne') T

theorem scaleN_scaleN (k m : ℕ) (hk : 0 < k) (hm : 0 < m) (T : Tri) :
    scaleN k hk (scaleN m hm T) = scaleN (k * m) (Nat.mul_pos hk hm) T := by
  refine (scaleTri_scaleTri _ _ _ _ (by positivity) T).trans ?_
  simp only [scaleN, scaleTri]
  congr 1
  push_cast
  ring

theorem scaleN_eq_bigTri (A B C : Plane) (hindep : AffineIndependent ℝ ![A, B, C])
    (k : ℕ) (hk : 0 < k) :
    scaleN k hk (⟨![A, B, C], hindep⟩ : Tri) = bigTri A B C hindep k hk := by
  refine Tri.ext' ?_
  funext x
  have htri : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
  rcases htri x with rfl | rfl | rfl <;>
    simp [scaleN, scaleTri, bigMap, bigTri, P, AffineMap.homothety_apply] <;>
    module

def Cut (T t : Tri) (N : ℕ) : Prop :=
  ∃ D : CongruentDissection N, D.target = T ∧ D.model = t

theorem cut_scale {T t : Tri} {N : ℕ} (h : Cut T t N) (k : ℕ) (hk : 0 < k) :
    Cut (scaleN k hk T) t (k * k * N) := by
  obtain ⟨D, hTgt, hMod⟩ := h
  
  have hindep : AffineIndependent ℝ ![T.pts 0, T.pts 1, T.pts 2] := by
    have h : (![T.pts 0, T.pts 1, T.pts 2] : Fin 3 → Plane) = T.pts := by
      funext x; fin_cases x <;> rfl
    rw [h]; exact T.indep
  have hT : D.target = (⟨![T.pts 0, T.pts 1, T.pts 2], hindep⟩ : Tri) := by
    rw [hTgt]; exact (Tri.eta T).symm
  obtain ⟨E, hEt, hEm⟩ := ladder _ _ _ hindep D hT k hk
  refine ⟨E, ?_, by rw [hEm, hMod]⟩
  rw [hEt, ← scaleN_eq_bigTri]
  congr 1
  exact Tri.eta T

theorem cut_scale_mul (T t : Tri) (N₀ m k : ℕ) (hm : 0 < m) (hk : 0 < k)
    (h : Cut (scaleN m hm T) t (m * m * N₀)) :
    Cut (scaleN (k * m) (Nat.mul_pos hk hm) T) t ((k * m) * (k * m) * N₀) := by
  have hstep := cut_scale h k hk
  rw [scaleN_scaleN] at hstep
  have harith : k * k * (m * m * N₀) = k * m * (k * m) * N₀ := by ring
  rwa [harith] at hstep

def realizableSet (T t : Tri) (N₀ : ℕ) : Set ℕ :=
  {m | ∃ hm : 0 < m, Cut (scaleN m hm T) t (m * m * N₀)}

theorem mem_realizableSet_mul (T t : Tri) (N₀ : ℕ) {m : ℕ} (hmem : m ∈ realizableSet T t N₀)
    (k : ℕ) (hk : 0 < k) : k * m ∈ realizableSet T t N₀ := by
  obtain ⟨hm, h⟩ := hmem
  exact ⟨Nat.mul_pos hk hm, cut_scale_mul T t N₀ m k hm hk h⟩

def IsMinimal (T t : Tri) (N₀ d : ℕ) : Prop :=
  d ∈ realizableSet T t N₀ ∧ ∀ e ∈ realizableSet T t N₀, e ∣ d → e = d

theorem pos_of_mem {T t : Tri} {N₀ m : ℕ} (h : m ∈ realizableSet T t N₀) : 0 < m := h.1

theorem isMinimal_of_prime_of_one_not_mem (T t : Tri) (N₀ p : ℕ) (hp : Nat.Prime p)
    (h1 : (1:ℕ) ∉ realizableSet T t N₀) (hpmem : p ∈ realizableSet T t N₀) :
    IsMinimal T t N₀ p := by
  refine ⟨hpmem, ?_⟩
  intro e he hdvd
  rcases hp.eq_one_or_self_of_dvd e hdvd with h1' | h2'
  · exact absurd (h1' ▸ he) h1
  · exact h2'

theorem exists_minimal_divisor (T t : Tri) (N₀ : ℕ) :
    ∀ m ∈ realizableSet T t N₀, ∃ d, IsMinimal T t N₀ d ∧ d ∣ m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    by_cases hmin : ∀ e ∈ realizableSet T t N₀, e ∣ m → e = m
    · exact ⟨m, ⟨hm, hmin⟩, dvd_refl m⟩
    · push_neg at hmin
      obtain ⟨e, he, hdvd, hne⟩ := hmin
      have hlt : e < m := lt_of_le_of_ne (Nat.le_of_dvd (pos_of_mem hm) hdvd) hne
      obtain ⟨d, hd, hdve⟩ := ih e hlt he
      exact ⟨d, hd, hdve.trans hdvd⟩

theorem realizableSet_eq_multiples (T t : Tri) (N₀ : ℕ) :
    realizableSet T t N₀ = {m | ∃ d, IsMinimal T t N₀ d ∧ ∃ k, 0 < k ∧ m = k * d} := by
  ext m
  constructor
  · intro hm
    obtain ⟨d, hd, k, hk⟩ := exists_minimal_divisor T t N₀ m hm
    refine ⟨d, hd, k, ?_, by rw [hk, Nat.mul_comm]⟩
    rcases Nat.eq_zero_or_pos k with rfl | h
    · simp at hk; exact absurd hk.symm (pos_of_mem hm).ne
    · exact h
  · rintro ⟨d, hd, k, hk, rfl⟩
    exact mem_realizableSet_mul T t N₀ hd.1 k hk

noncomputable def homothetyEquiv (p : Plane) (r : ℝ) (hr : r ≠ 0) : Plane ≃ᵃ[ℝ] Plane :=
  AffineEquiv.homothetyUnitsMulHom p (Units.mk0 r hr)

theorem homothetyEquiv_apply (p : Plane) (r : ℝ) (hr : r ≠ 0) (x : Plane) :
    homothetyEquiv p r hr x = AffineMap.homothety p r x := by
  show (AffineEquiv.homothetyUnitsMulHom p (Units.mk0 r hr) : Plane → Plane) x = _
  rw [AffineEquiv.coe_homothetyUnitsMulHom_apply]
  norm_num

theorem homothetyEquiv_symm_apply (p : Plane) (r : ℝ) (hr : r ≠ 0) (x : Plane) :
    (homothetyEquiv p r hr).symm x = AffineMap.homothety p r⁻¹ x := by
  show ((AffineEquiv.homothetyUnitsMulHom p (Units.mk0 r hr)).symm : Plane → Plane) x = _
  rw [AffineEquiv.coe_homothetyUnitsMulHom_apply_symm]
  norm_num

theorem dist_homothety (p : Plane) (r : ℝ) (x y : Plane) :
    dist (AffineMap.homothety p r x) (AffineMap.homothety p r y) = |r| * dist x y := by
  rw [dist_eq_norm_vsub Plane, dist_eq_norm_vsub Plane, AffineMap.homothety_apply,
    AffineMap.homothety_apply]
  rw [show (r • (x -ᵥ p) +ᵥ p) -ᵥ (r • (y -ᵥ p) +ᵥ p) = r • (x -ᵥ y) by
    simp; module]
  rw [norm_smul]
  simp [Real.norm_eq_abs]

theorem homothetyEquiv_dist (p : Plane) (r : ℝ) (hr : r ≠ 0) (x y : Plane) :
    dist (homothetyEquiv p r hr x) (homothetyEquiv p r hr y) = |r| * dist x y := by
  rw [homothetyEquiv_apply, homothetyEquiv_apply, dist_homothety]

theorem homothetyEquiv_symm_dist (p : Plane) (r : ℝ) (hr : r ≠ 0) (x y : Plane) :
    dist ((homothetyEquiv p r hr).symm x) ((homothetyEquiv p r hr).symm y) = |r|⁻¹ * dist x y := by
  rw [homothetyEquiv_symm_apply, homothetyEquiv_symm_apply, dist_homothety, abs_inv]

noncomputable def conjIsometry (p : Plane) (r : ℝ) (hr : r ≠ 0) (f : Plane ≃ᵢ Plane) :
    Plane ≃ᵢ Plane :=
  IsometryEquiv.mk ((homothetyEquiv p r hr).toEquiv.symm.trans
      (f.toEquiv.trans (homothetyEquiv p r hr).toEquiv))
    (Isometry.of_dist_eq (fun x y => by
      show dist (homothetyEquiv p r hr (f (homothetyEquiv p r hr |>.symm x)))
          (homothetyEquiv p r hr (f (homothetyEquiv p r hr |>.symm y))) = dist x y
      rw [homothetyEquiv_dist, f.dist_eq, homothetyEquiv_symm_dist]
      rw [← mul_assoc, show |r| * |r|⁻¹ = 1 by field_simp, one_mul]))

theorem conjIsometry_apply (p : Plane) (r : ℝ) (hr : r ≠ 0) (f : Plane ≃ᵢ Plane) (x : Plane) :
    conjIsometry p r hr f x = homothetyEquiv p r hr (f ((homothetyEquiv p r hr).symm x)) := rfl

theorem mapTri_congruent (p : Plane) (r : ℝ) (hr : r ≠ 0) {T U : Tri} (h : T.Congruent U) :
    (Erdos634.DissectionMap.mapTri (homothetyEquiv p r hr) T).Congruent
      (Erdos634.DissectionMap.mapTri (homothetyEquiv p r hr) U) := by
  obtain ⟨f, σ, hf⟩ := h
  refine ⟨conjIsometry p r hr f, σ, fun k => ?_⟩
  show conjIsometry p r hr f ((homothetyEquiv p r hr) (T.pts k))
    = (homothetyEquiv p r hr) (U.pts (σ k))
  rw [conjIsometry_apply, (homothetyEquiv p r hr).symm_apply_apply, hf k]

noncomputable def scaleDissection {N : ℕ} (p : Plane) (r : ℝ) (hr : r ≠ 0)
    (D : CongruentDissection N) : CongruentDissection N where
  toDissection := Erdos634.DissectionMap.mapDissection (homothetyEquiv p r hr) D.toDissection
  model := Erdos634.DissectionMap.mapTri (homothetyEquiv p r hr) D.model
  tiles_congruent := fun i => by
    rw [Erdos634.DissectionMap.mapDissection_tile]
    exact mapTri_congruent p r hr (D.tiles_congruent i)

theorem scaleDissection_target_pts {N : ℕ} (p : Plane) (r : ℝ) (hr : r ≠ 0)
    (D : CongruentDissection N) (k : Fin 3) :
    (scaleDissection p r hr D).target.pts k = (homothetyEquiv p r hr) (D.target.pts k) := rfl

theorem scaleDissection_model_pts {N : ℕ} (p : Plane) (r : ℝ) (hr : r ≠ 0)
    (D : CongruentDissection N) (k : Fin 3) :
    (scaleDissection p r hr D).model.pts k = (homothetyEquiv p r hr) (D.model.pts k) := rfl

end Erdos634.Realizable
end PackMod_13_05

section PackMod_13_06
open scoped BigOperators
open Finset

namespace Erdos634.LemmaSG2

open Erdos634.LemmaSN (pred_dvd isPrimitive_iff_not_factorsThrough)

theorem changeLevel_neg_one {m n : ℕ} [NeZero n] (h : m ∣ n) (ψ : DirichletCharacter ℂ m) :
    DirichletCharacter.changeLevel h ψ (-1) = ψ (-1) := by
  have h1 := DirichletCharacter.changeLevel_eq_cast_of_dvd ψ h (-1)
  simp only [Units.val_neg, Units.val_one] at h1
  rw [h1, ZMod.cast_neg h, ZMod.cast_one h]

theorem lemmaG_pow {p r : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hr : 2 ≤ r) {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1) (g : (ZMod (p ^ r))ˣ) (c : ℂ)
    (hc : ∀ ψ : DirichletCharacter ℂ (p ^ r), ψ.IsPrimitive → ψ (-1) = ε →
      ψ (g : ZMod (p ^ r)) = c) :
    (g : ZMod (p ^ r)) = 1 ∨ (g : ZMod (p ^ r)) = -1 := by
  classical
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  haveI : NeZero (p ^ (r - 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hq'7 : 7 ≤ p ^ (r - 1) := le_trans hp7 (Nat.le_self_pow (by omega) p)
  have hq7 : 7 ≤ p ^ r := le_trans hp7 (Nat.le_self_pow (by omega) p)
  haveI : Fact (2 < p ^ (r - 1)) := ⟨by omega⟩
  haveI : Fact (2 < p ^ r) := ⟨by omega⟩
  have hm1 : (-1 : ZMod (p ^ r)) ≠ 1 := ZMod.neg_one_ne_one
  have hm1' : (-1 : ZMod (p ^ (r - 1))) ≠ 1 := ZMod.neg_one_ne_one
  have hd := pred_dvd p r
  
  have htot : (p ^ r).totient = p * (p ^ (r - 1)).totient := by
    rw [show p ^ r = p * p ^ (r - 1) by rw [← pow_succ']; congr 1; omega]
    exact Nat.totient_mul_of_dvd (dvd_pow_self p (by omega))
  have hT0 : 0 < (p ^ (r - 1)).totient := Nat.totient_pos.2 (by positivity)
  by_contra hne
  push Not at hne
  set X := univ.filter (fun ψ : DirichletCharacter ℂ (p ^ r) => ψ (-1) = ε) with hX
  set X' := univ.filter (fun ψ : DirichletCharacter ℂ (p ^ (r - 1)) => ψ (-1) = ε) with hX'
  set Xp := X.filter (fun ψ => ψ.IsPrimitive) with hXp
  have hsplit : ∀ F : DirichletCharacter ℂ (p ^ r) → ℂ,
      ∑ ψ ∈ X, F ψ = ∑ ψ ∈ Xp, F ψ + ∑ ψ' ∈ X', F (DirichletCharacter.changeLevel hd ψ') := by
    intro F
    rw [← sum_filter_add_sum_filter_not X (fun ψ => ψ.IsPrimitive) F]
    congr 1
    have hY : X.filter (fun ψ => ¬ ψ.IsPrimitive)
        = X'.map ⟨DirichletCharacter.changeLevel hd, DirichletCharacter.changeLevel_injective hd⟩ := by
      ext ψ
      simp only [hX, hX', mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hpar, hnp⟩
        have hf : ψ.FactorsThrough (p ^ (r - 1)) :=
          not_not.1 (fun h' => hnp ((isPrimitive_iff_not_factorsThrough (by omega) ψ).2 h'))
        have heq := hf.eq_changeLevel
        refine ⟨hf.χ₀, ?_, heq.symm⟩
        rw [← changeLevel_neg_one hd, ← heq]; exact hpar
      · rintro ⟨ψ', hpar, rfl⟩
        refine ⟨by rw [changeLevel_neg_one]; exact hpar, fun hprim => ?_⟩
        exact (isPrimitive_iff_not_factorsThrough (by omega) _).1 hprim ⟨hd, ψ', rfl⟩
    rw [hY, sum_map]
    rfl
  have hval : ∀ (ψ' : DirichletCharacter ℂ (p ^ (r - 1))) (u : (ZMod (p ^ r))ˣ),
      DirichletCharacter.changeLevel hd ψ' (u : ZMod (p ^ r))
        = ψ' ((ZMod.unitsMap hd u : (ZMod (p ^ (r - 1)))ˣ) : ZMod (p ^ (r - 1))) := by
    intro ψ' u
    rw [DirichletCharacter.changeLevel_eq_cast_of_dvd, ZMod.unitsMap_val]
  have hXpval : ∀ u : (ZMod (p ^ r))ˣ, (∀ ψ ∈ Xp, ψ (u : ZMod (p ^ r)) = c) →
      ∑ ψ ∈ Xp, 2 * ψ (u : ZMod (p ^ r)) = 2 * (Xp.card : ℂ) * c := by
    intro u hu
    rw [sum_congr rfl (fun ψ hψ => by rw [hu ψ hψ]), sum_const, nsmul_eq_mul]; ring
  have hcXp : ∀ ψ ∈ Xp, ψ (g : ZMod (p ^ r)) = c := by
    intro ψ hψ
    obtain ⟨h1, h2⟩ := mem_filter.1 hψ
    exact hc ψ h2 (mem_filter.1 h1).2
  
  have hP1 := Erdos634.LemmaSG.parity_sum ε hε (1 : ZMod (p ^ r))
  rw [DirichletCharacter.sum_characters_eq ℂ, DirichletCharacter.sum_characters_eq ℂ, if_pos rfl,
    if_neg hm1, mul_zero, add_zero] at hP1
  rw [← hX, hsplit (fun ψ => 2 * ψ 1)] at hP1
  simp only [MulChar.map_one, mul_one, sum_const, nsmul_eq_mul] at hP1
  have hP1' := Erdos634.LemmaSG.parity_sum ε hε (1 : ZMod (p ^ (r - 1)))
  rw [DirichletCharacter.sum_characters_eq ℂ, DirichletCharacter.sum_characters_eq ℂ, if_pos rfl,
    if_neg hm1', mul_zero, add_zero] at hP1'
  rw [← hX'] at hP1'
  simp only [MulChar.map_one, mul_one, sum_const, nsmul_eq_mul] at hP1'
  
  have hcount : 2 * Xp.card + (p ^ (r - 1)).totient = (p ^ r).totient := by
    have : ((2 * Xp.card + (p ^ (r - 1)).totient : ℕ) : ℂ) = ((p ^ r).totient : ℂ) := by
      push_cast; rw [← hP1, ← hP1']; ring
    exact_mod_cast this
  
  have hPg := Erdos634.LemmaSG.parity_sum ε hε (g : ZMod (p ^ r))
  rw [DirichletCharacter.sum_characters_eq ℂ, DirichletCharacter.sum_characters_eq ℂ, if_neg hne.1,
    if_neg (fun h => hne.2 (by rw [← neg_neg (g : ZMod (p ^ r)), h])), mul_zero, add_zero] at hPg
  rw [← hX, hsplit (fun ψ => 2 * ψ (g : ZMod (p ^ r))), hXpval g hcXp] at hPg
  simp only [hval] at hPg
  set gb : ZMod (p ^ (r - 1)) := ((ZMod.unitsMap hd g : (ZMod (p ^ (r - 1)))ˣ) : ZMod (p ^ (r - 1)))
  have hPg' := Erdos634.LemmaSG.parity_sum ε hε gb
  rw [← hX'] at hPg'
  rw [hPg', DirichletCharacter.sum_characters_eq ℂ, DirichletCharacter.sum_characters_eq ℂ] at hPg
  
  have hXpos : 0 < Xp.card := by
    have : 0 < 2 * Xp.card := by
      have h2 := htot; nlinarith [hcount, hT0, hp7]
    omega
  obtain ⟨ψ0, hψ0⟩ := card_pos.1 hXpos
  have hcn : ‖c‖ = 1 := by rw [← hcXp ψ0 hψ0]; exact ψ0.unit_norm_eq_one g
  have hεn : ‖ε‖ = 1 := by rcases hε with rfl | rfl <;> simp
  have hind : ∀ x : ZMod (p ^ (r - 1)),
      ‖(if x = 1 then (((p ^ (r - 1)).totient : ℕ) : ℂ) else 0)‖ ≤ (p ^ (r - 1)).totient := by
    intro x; split_ifs <;> simp
  have hnorm : ((2 * Xp.card : ℕ) : ℝ) ≤ 2 * (p ^ (r - 1)).totient := by
    have heq : 2 * (Xp.card : ℂ) * c = -((if gb = 1 then (((p ^ (r - 1)).totient : ℕ) : ℂ) else 0)
        + ε * (if -gb = 1 then (((p ^ (r - 1)).totient : ℕ) : ℂ) else 0)) := by
      linear_combination hPg
    have := congrArg norm heq
    rw [norm_neg, norm_mul, norm_mul, hcn, mul_one] at this
    have hle := norm_add_le (if gb = 1 then (((p ^ (r - 1)).totient : ℕ) : ℂ) else 0)
      (ε * (if -gb = 1 then (((p ^ (r - 1)).totient : ℕ) : ℂ) else 0))
    rw [norm_mul, hεn, one_mul] at hle
    have h1 := hind gb
    have h2 := hind (-gb)
    push_cast
    have : ‖(2 : ℂ)‖ * ‖(Xp.card : ℂ)‖ = 2 * (Xp.card : ℝ) := by simp
    linarith
  have hnat : 2 * Xp.card ≤ 2 * (p ^ (r - 1)).totient := by exact_mod_cast hnorm
  
  have : p * (p ^ (r - 1)).totient ≤ 3 * (p ^ (r - 1)).totient := by rw [← htot]; omega
  have := Nat.le_of_mul_le_mul_right this hT0
  omega

theorem isPrimitive_of_ne_one {p : ℕ} [hp : Fact p.Prime] {ψ : DirichletCharacter ℂ (p ^ 1)}
    (h : ψ ≠ 1) : ψ.IsPrimitive := by
  refine (isPrimitive_iff_not_factorsThrough le_rfl ψ).2 (fun hf => h ?_)
  haveI : NeZero (p ^ 1) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  exact (DirichletCharacter.factorsThrough_one_iff ψ).1 hf

theorem lemmaG {p r : ℕ} [hp : Fact p.Prime] (hp7 : 7 ≤ p) (hr : 1 ≤ r) {ε : ℂ}
    (hε : ε = 1 ∨ ε = -1) (g : (ZMod (p ^ r))ˣ) (c : ℂ)
    (hc : ∀ ψ : DirichletCharacter ℂ (p ^ r), ψ.IsPrimitive → ψ (-1) = ε →
      ψ (g : ZMod (p ^ r)) = c) :
    (g : ZMod (p ^ r)) = 1 ∨ (g : ZMod (p ^ r)) = -1 := by
  rcases Nat.lt_or_ge r 2 with h | h
  · obtain rfl : r = 1 := by omega
    haveI : NeZero (p ^ 1) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    haveI : Fact (2 < p ^ 1) := ⟨by rw [pow_one]; omega⟩
    have hm1 : (-1 : ZMod (p ^ 1)) ≠ 1 := ZMod.neg_one_ne_one
    rcases hε with rfl | rfl
    · refine Erdos634.LemmaSG.lemmaG_even_general hm1 ?_ g.isUnit c
        (fun χ he hne => hc χ (isPrimitive_of_ne_one hne) he)
      rw [pow_one, Nat.totient_prime hp.out]; omega
    · exact Erdos634.LemmaSG.lemmaG_odd_general hm1 g.isUnit c
        (fun χ ho => hc χ (isPrimitive_of_ne_one (Erdos634.LemmaSB1.ne_one_of_odd ho)) ho)
  · exact lemmaG_pow hp7 h hε g c hc

theorem lemmaG_witness : ∀ ψ : DirichletCharacter ℂ (7 ^ 2), ψ.IsPrimitive → ψ (-1) = 1 →
    ψ ((1 : (ZMod (7 ^ 2))ˣ) : ZMod (7 ^ 2)) = 1 := by
  intro ψ _ _; simp

end Erdos634.LemmaSG2
end PackMod_13_06

section PackMod_13_07
namespace Erdos634.OrientBridge

open Erdos634.Geometry

theorem no_two_gamma_at_boundary_junction {N : ℕ} (D : Dissection N) {p : Plane}
    (hp : p ∈ frontier D.target.carrier) (hv : p ∉ Set.range D.target.pts)
    (α β γ : ℝ) (hα : 0 < α) (hγ : γ = 2 * α + β) (hπ : 3 * α + 2 * β = Real.pi)
    (i j : Fin N) (hij : i ≠ j)
    (hi : (D.tile i).localAngle p = γ) (hj : (D.tile j).localAngle p = γ) : False := by
  have hsum := PinPlumbing.pin_angle_sum D hp hv
  have hpair : (D.tile i).localAngle p + (D.tile j).localAngle p
      ≤ ∑ m, (D.tile m).localAngle p := by
    have hsub : ({i, j} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
    have hle : ∑ m ∈ ({i, j} : Finset (Fin N)), (D.tile m).localAngle p
        ≤ ∑ m, (D.tile m).localAngle p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun m _ _ => (D.tile m).localAngle_nonneg p)
    rwa [Finset.sum_insert (by simp [hij]), Finset.sum_singleton] at hle
  rw [hi, hj, hsum, hγ] at hpair
  linarith

theorem two_gamma_interior_ok (α β γ : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hγ : γ = 2 * α + β) (hπ : 3 * α + 2 * β = Real.pi) :
    2 * γ < 2 * Real.pi := by
  rw [hγ]; linarith

theorem interior_residue (α β γ : ℝ) (hγ : γ = 2 * α + β) (hπ : 3 * α + 2 * β = Real.pi) :
    2 * Real.pi - γ - β = Real.pi + α := by
  rw [hγ]; linarith

open Erdos634.Inflation in

theorem adjacent_admissible {N : ℕ} (D : Dissection N) {p : Plane}
    (hp : p ∈ frontier D.target.carrier) (hv : p ∉ Set.range D.target.pts)
    (α β γ : ℝ) (hα : 0 < α) (hγ : γ = 2 * α + β) (hπ : 3 * α + 2 * β = Real.pi)
    (i j : Fin N) (hij : i ≠ j) (oi oj : Orient)
    (hi : oi = Orient.BG → (D.tile i).localAngle p = γ)
    (hj : oj = Orient.GB → (D.tile j).localAngle p = γ) :
    admissiblePair oi oj = true := by
  cases oi <;> cases oj
  · rfl
  · exact absurd (no_two_gamma_at_boundary_junction D hp hv α β γ hα hγ hπ i j hij
      (hi rfl) (hj rfl)) (by simp)
  · rfl
  · rfl

open Erdos634.Inflation in

noncomputable def tileOrient {N : ℕ} (D : Dissection N) (β : ℝ) (i : Fin N) (west : Plane) :
    Orient :=
  open Classical in
  if (D.tile i).localAngle west = β then Orient.BG else Orient.GB

theorem orient_reading {N : ℕ} (D : Dissection N) (i : Fin N) (west east : Plane) (β γ : ℝ)
    (hbg : β ≠ γ)
    (hw : (D.tile i).localAngle west = β ∨ (D.tile i).localAngle west = γ)
    (he : (D.tile i).localAngle east = β ∨ (D.tile i).localAngle east = γ)
    (hne : (D.tile i).localAngle west ≠ (D.tile i).localAngle east) :
    (D.tile i).localAngle west = β ↔ (D.tile i).localAngle east = γ := by
  constructor
  · intro hwb
    rcases he with h | h
    · exact absurd (hwb.trans h.symm) hne
    · exact h
  · intro heg
    rcases hw with h | h
    · exact h
    · exact absurd (h.trans heg.symm) hne

open Erdos634.Inflation in

theorem orient_BG_east_gamma {N : ℕ} (D : Dissection N) (i : Fin N) (west east : Plane) (β γ : ℝ)
    (hbg : β ≠ γ)
    (hw : (D.tile i).localAngle west = β ∨ (D.tile i).localAngle west = γ)
    (he : (D.tile i).localAngle east = β ∨ (D.tile i).localAngle east = γ)
    (hne : (D.tile i).localAngle west ≠ (D.tile i).localAngle east)
    (h : tileOrient D β i west = Orient.BG) :
    (D.tile i).localAngle east = γ := by
  classical
  have hwb : (D.tile i).localAngle west = β := by
    by_contra hcon
    rw [tileOrient, if_neg hcon] at h
    exact absurd h (by simp)
  exact (orient_reading D i west east β γ hbg hw he hne).mp hwb

open Erdos634.Inflation in

theorem orient_GB_west_gamma {N : ℕ} (D : Dissection N) (i : Fin N) (west : Plane) (β γ : ℝ)
    (hw : (D.tile i).localAngle west = β ∨ (D.tile i).localAngle west = γ)
    (h : tileOrient D β i west = Orient.GB) :
    (D.tile i).localAngle west = γ := by
  classical
  by_cases hcon : (D.tile i).localAngle west = β
  · rw [tileOrient, if_pos hcon] at h; exact absurd h (by simp)
  · exact hw.resolve_left hcon

theorem endpoints_avoid_alpha (x y α β γ : ℝ)
    (hmul : ({x, y, α} : Multiset ℝ) = {α, β, γ})
    (hxa : x ≠ α) (hya : y ≠ α) :
    (x = β ∨ x = γ) ∧ (y = β ∨ y = γ) := by
  classical
  have hx : x ∈ ({α, β, γ} : Multiset ℝ) := by rw [← hmul]; simp
  have hy : y ∈ ({α, β, γ} : Multiset ℝ) := by rw [← hmul]; simp
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx hy
  exact ⟨hx.resolve_left hxa, hy.resolve_left hya⟩

theorem sides_strict (f : ℕ) (hf : 2 ≤ f) : f < f ^ 2 - 1 ∧ f ^ 2 - 1 < f ^ 2 := by
  constructor
  · nlinarith [Nat.sub_add_cancel (show 1 ≤ f ^ 2 by nlinarith)]
  · have : 1 ≤ f ^ 2 := by nlinarith
    omega

theorem cos_gt_of_side_lt (a b c cA cB : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (htri : c < a + b) (hab : a < b)
    (hcA : 2 * b * c * cA = b ^ 2 + c ^ 2 - a ^ 2)
    (hcB : 2 * a * c * cB = a ^ 2 + c ^ 2 - b ^ 2) : cB < cA := by
  have hkey : 2 * a * b * c * (cA - cB) = (b - a) * ((a + b) ^ 2 - c ^ 2) := by nlinarith
  have hpos : 0 < (b - a) * ((a + b) ^ 2 - c ^ 2) := by
    have h1 : 0 < b - a := by linarith
    have h2 : 0 < (a + b) ^ 2 - c ^ 2 := by nlinarith
    positivity
  have habc : (0:ℝ) < 2 * a * b * c := by positivity
  have hprod : 0 < 2 * a * b * c * (cA - cB) := by rw [hkey]; exact hpos
  nlinarith [habc, hprod]

theorem angle_lt_of_cos_gt {A B : ℝ} (hA : A ∈ Set.Icc 0 Real.pi) (hB : B ∈ Set.Icc 0 Real.pi)
    (h : Real.cos B < Real.cos A) : A < B := by
  by_contra hcon
  push_neg at hcon
  rcases eq_or_lt_of_le hcon with heq | hlt
  · rw [heq] at h; exact lt_irrefl _ h
  · exact absurd (Real.strictAntiOn_cos hB hA hlt) (not_lt.mpr (le_of_lt h))

theorem smallest_angle_opposite_shortest_side (a b c A B : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (htri : c < a + b) (hab : a < b)
    (hA : A ∈ Set.Icc 0 Real.pi) (hB : B ∈ Set.Icc 0 Real.pi)
    (hcA : 2 * b * c * Real.cos A = b ^ 2 + c ^ 2 - a ^ 2)
    (hcB : 2 * a * c * Real.cos B = a ^ 2 + c ^ 2 - b ^ 2) : A < B :=
  angle_lt_of_cos_gt hA hB (cos_gt_of_side_lt a b c _ _ ha hb hc htri hab hcA hcB)

noncomputable def edgePos {N : ℕ} (D : Dissection N) (dir : Plane →ₗ[ℝ] ℝ)
    (e : Fin N × Fin 3) : ℝ :=
  min (dir ((D.tile e.1).pts e.2)) (dir ((D.tile e.1).pts (e.2 + 1)))

theorem edgePos_le_both {N : ℕ} (D : Dissection N) (dir : Plane →ₗ[ℝ] ℝ) (e : Fin N × Fin 3) :
    edgePos D dir e ≤ dir ((D.tile e.1).pts e.2) ∧
    edgePos D dir e ≤ dir ((D.tile e.1).pts (e.2 + 1)) :=
  ⟨min_le_left _ _, min_le_right _ _⟩

theorem edgePos_injOn_of_disjoint {N : ℕ} (D : Dissection N) (dir : Plane →ₗ[ℝ] ℝ)
    (chain : Finset (Fin N × Fin 3)) (hi : Fin N × Fin 3 → ℝ)
    (hdisj : ∀ e ∈ chain, ∀ e' ∈ chain, e ≠ e' →
      edgePos D dir e < hi e' ∨ edgePos D dir e' < hi e →
      Set.Ioo (edgePos D dir e) (hi e) ∩ Set.Ioo (edgePos D dir e') (hi e') = ∅)
    (hnd : ∀ e ∈ chain, edgePos D dir e < hi e)
    : Set.InjOn (edgePos D dir) chain := by
  intro e he e' he' heq
  by_contra hne
  have h := hdisj e he e' he' hne (Or.inl (heq ▸ hnd e' he'))
  exact Erdos634.Contiguity.distinct_left_endpoints (hnd e he) (hnd e' he') h heq

end Erdos634.OrientBridge
end PackMod_13_07

section PackMod_13_08
open scoped Classical

namespace Erdos634.Geometry.Row3

theorem grid_unique {α : ℝ} (hα : Irrational (α / Real.pi)) (k k' j j' m : ℤ)
    (heq : (k : ℝ) * α + (j : ℝ) * (Real.pi / 2)
         = (k' : ℝ) * α + (j' : ℝ) * (Real.pi / 2) + (m : ℝ) * (2 * Real.pi)) :
    k = k' ∧ (4 : ℤ) ∣ (j - j') := by
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  
  have hlin : (2 * (k - k') : ℝ) * α = ((j' - j) + 4 * m : ℝ) * Real.pi := by
    have h2 : (2:ℝ) * ((k : ℝ) * α + (j : ℝ) * (Real.pi / 2))
        = 2 * ((k' : ℝ) * α + (j' : ℝ) * (Real.pi / 2) + (m : ℝ) * (2 * Real.pi)) := by
      rw [heq]
    push_cast
    push_cast at h2
    ring_nf
    ring_nf at h2
    linarith
  have hkk' : k = k' := by
    by_contra hne
    have hne' : (2 * (k - k') : ℤ) ≠ 0 := by
      intro h0
      apply hne
      rcases mul_eq_zero.mp h0 with h | h
      · norm_num at h
      · omega
    have hd : ((2 * (k - k') : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hne'
    have hd' : (2 * ((k:ℝ) - (k':ℝ)) : ℝ) ≠ 0 := by
      have : ((2 * (k - k') : ℤ) : ℝ) = 2 * ((k:ℝ) - (k':ℝ)) := by push_cast; ring
      rwa [this] at hd
    apply hα
    refine ⟨(((j' - j) + 4 * m : ℤ) : ℚ) / ((2 * (k - k') : ℤ) : ℚ), ?_⟩
    rw [Rat.cast_div]
    push_cast
    rw [div_eq_div_iff hd' hpi]
    linarith [hlin]
  refine ⟨hkk', ?_⟩
  subst hkk'
  have h0 : ((j' - j : ℝ) + 4 * m) * Real.pi = 0 := by
    have := hlin
    simp only [sub_self, mul_zero, zero_mul] at this
    linarith [this]
  have h1 : (j' - j : ℝ) + 4 * m = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact h
    · exact absurd h hpi
  have h2 : (j' : ℤ) - j + 4 * m = 0 := by exact_mod_cast h1
  exact ⟨m, by omega⟩

theorem grid_unique_witness : Irrational ((Real.sqrt 2 * Real.pi) / Real.pi) := by
  rw [mul_div_assoc, div_self Real.pi_ne_zero, mul_one]
  exact irrational_sqrt_two

theorem even_of_two_mul_sq_eq (N : ℕ) (p q : ℤ) (hq : q ≠ 0) (h : (N : ℤ) * q ^ 2 = 2 * p ^ 2) :
    Even N := by
  set P := p.natAbs with hP
  set Q := q.natAbs with hQ
  have hQ0 : Q ≠ 0 := by simp [hQ, hq]
  have hPQ : N * Q ^ 2 = 2 * P ^ 2 := by
    have e1 : (p:ℤ) ^ 2 = (P:ℤ) ^ 2 := by rw [hP, Int.natAbs_sq]
    have e2 : (q:ℤ) ^ 2 = (Q:ℤ) ^ 2 := by rw [hQ, Int.natAbs_sq]
    have : (N:ℤ) * (Q:ℤ) ^ 2 = 2 * (P:ℤ) ^ 2 := by rw [← e1, ← e2]; exact h
    exact_mod_cast this
  clear h hP hQ
  
  set g := Nat.gcd P Q with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_right P (Nat.pos_of_ne_zero hQ0)
  obtain ⟨P', hP'⟩ := Nat.gcd_dvd_left P Q
  obtain ⟨Q', hQ'⟩ := Nat.gcd_dvd_right P Q
  have hcop : Nat.Coprime P' Q' := by
    have := Nat.coprime_div_gcd_div_gcd (m := P) (n := Q) hgpos
    have eP : P / g = P' := by rw [hP']; exact Nat.mul_div_cancel_left _ hgpos
    have eQ : Q / g = Q' := by rw [hQ']; exact Nat.mul_div_cancel_left _ hgpos
    rwa [eP, eQ] at this
  have hQ'0 : Q' ≠ 0 := by
    intro h0; apply hQ0; rw [hQ', h0, mul_zero]
  have hred : 2 * P' ^ 2 = N * Q' ^ 2 := by
    have hmain : N * (g * Q') ^ 2 = 2 * (g * P') ^ 2 := by rw [← hP', ← hQ']; exact hPQ
    have h1 : (g * Q') ^ 2 = g ^ 2 * Q' ^ 2 := by ring
    have h2 : (g * P') ^ 2 = g ^ 2 * P' ^ 2 := by ring
    rw [h1, h2] at hmain
    have hg2 : g ^ 2 ≠ 0 := pow_ne_zero 2 hgpos.ne'
    have heq2 : g ^ 2 * (N * Q' ^ 2) = g ^ 2 * (2 * P' ^ 2) := by
      rw [show g ^ 2 * (N * Q' ^ 2) = N * (g ^ 2 * Q' ^ 2) by ring,
          show g ^ 2 * (2 * P' ^ 2) = 2 * (g ^ 2 * P' ^ 2) by ring]
      exact hmain
    exact (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg2) heq2).symm
  have hdvd : Q' ^ 2 ∣ 2 * P' ^ 2 := ⟨N, by rw [hred]; ring⟩
  have hcopsq : Nat.Coprime (Q' ^ 2) (P' ^ 2) := (hcop.symm.pow_left 2).pow_right 2
  have hdvd2 : Q' ^ 2 ∣ 2 := (Nat.Coprime.dvd_of_dvd_mul_right hcopsq hdvd)
  have hle : Q' ^ 2 ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
  have hub : Q' ≤ 2 := by nlinarith
  have hQ'1 : Q' = 1 := by
    interval_cases Q'
    · exact absurd rfl hQ'0
    · rfl
    · exfalso; norm_num at hle
  rw [hQ'1] at hred
  simp only [one_pow, mul_one] at hred
  exact ⟨P' ^ 2, by omega⟩

theorem step7_even (N : ℕ) (a b c d : ℤ) (lam : ℝ) (hN : (N : ℝ) = 2 * lam ^ 2)
    (heq : (lam:ℂ) ^ 2 + ((a:ℂ) + (b:ℂ) * Complex.I) * (lam:ℂ) + ((c:ℂ) + (d:ℂ) * Complex.I) = 0) :
    Even N := by
  have hre : lam ^ 2 + (a:ℝ) * lam + (c:ℝ) = 0 := by
    have h1 := congrArg Complex.re heq
    simp only [pow_two, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im, Complex.zero_re] at h1
    linarith [h1]
  have him : (b:ℝ) * lam + (d:ℝ) = 0 := by
    have h1 := congrArg Complex.im heq
    simp only [pow_two, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im, Complex.zero_im] at h1
    linarith [h1]
  have heq1 : 2 * (a:ℝ) * lam = -(N:ℝ) - 2 * (c:ℝ) := by rw [hN]; nlinarith [hre]
  by_cases hb : b = 0
  · subst hb
    have hd0 : (d:ℝ) = 0 := by simpa using him
    have hd0' : d = 0 := by exact_mod_cast hd0
    by_cases ha : a = 0
    · subst ha
      have h0 : -(N:ℝ) - 2 * (c:ℝ) = 0 := by simpa using heq1.symm
      have hNc' : (N:ℝ) = -2 * (c:ℝ) := by linarith
      have hNc : (N:ℤ) = -2 * c := by exact_mod_cast hNc'
      exact ⟨(-c).toNat, by omega⟩
    · have haR : (a:ℝ) ≠ 0 := by exact_mod_cast ha
      apply even_of_two_mul_sq_eq N (N + 2*c) (2*a) (by
        intro h0; apply ha; omega)
      have hlam : lam = -((N:ℝ) + 2*c) / (2*a) := by
        field_simp
        linarith [heq1]
      have hsq : lam ^ 2 = ((N:ℝ) + 2*c) ^ 2 / (2*a) ^ 2 := by
        rw [hlam]; ring
      have hkey : (N:ℝ) * (2*a) ^ 2 = 2 * ((N:ℝ) + 2*c) ^ 2 := by
        have h2a2 : ((2:ℝ)*a) ^ 2 ≠ 0 := by positivity
        have hN' := hN
        rw [hsq] at hN'
        field_simp at hN'
        linarith [hN']
      have hcast : ((N:ℤ):ℝ) * (((2*a:ℤ)):ℝ) ^ 2 = 2 * (((N + 2*c:ℤ)):ℝ) ^ 2 := by
        push_cast; linarith [hkey]
      exact_mod_cast hcast
  · have hbR : (b:ℝ) ≠ 0 := by exact_mod_cast hb
    apply even_of_two_mul_sq_eq N d b hb
    have hlam : lam = -(d:ℝ) / b := by field_simp; linarith [him]
    have : (N:ℝ) * (b:ℝ) ^ 2 = 2 * (d:ℝ) ^ 2 := by
      have hb2 : (b:ℝ) ^ 2 ≠ 0 := by positivity
      have hsq : lam ^ 2 = (d:ℝ) ^ 2 / (b:ℝ) ^ 2 := by rw [hlam]; ring
      rw [hsq] at hN
      field_simp at hN
      linarith [hN]
    exact_mod_cast this

theorem step7_even_witness_N2 : Even (2 : ℕ) := by
  apply step7_even 2 0 0 (-1) 0 (1:ℝ) (by norm_num)
  push_cast
  ring

theorem step7_even_witness_N2' : Even (2 : ℕ) := by
  apply step7_even 2 1 0 0 0 (-1:ℝ) (by norm_num)
  push_cast
  ring

end Erdos634.Geometry.Row3
end PackMod_13_08

section PackMod_13_09
namespace Erdos634.CertCoord

open Erdos634.Geometry

noncomputable def mkPt (x y : ℝ) : Plane := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

@[simp] theorem mkPt_zero (x y : ℝ) : mkPt x y 0 = x := by simp [mkPt, EuclideanSpace.equiv]
@[simp] theorem mkPt_one (x y : ℝ) : mkPt x y 1 = y := by simp [mkPt, EuclideanSpace.equiv]

theorem dist_sq_mkPt (x₁ y₁ x₂ y₂ : ℝ) :
    dist (mkPt x₁ y₁) (mkPt x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.dist_eq]
  rw [Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

def det3 (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) : ℝ := (x₁ - x₀) * (y₂ - y₀) - (x₂ - x₀) * (y₁ - y₀)

theorem not_collinear_of_det {x₀ y₀ x₁ y₁ x₂ y₂ : ℝ} (hdet : det3 x₀ y₀ x₁ y₁ x₂ y₂ ≠ 0) :
    ¬ Collinear ℝ ({mkPt x₀ y₀, mkPt x₁ y₁, mkPt x₂ y₂} : Set Plane) := by
  intro hc
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hc
  obtain ⟨q, v, hv⟩ := hc
  obtain ⟨r₀, h₀⟩ := hv (mkPt x₀ y₀) (by simp)
  obtain ⟨r₁, h₁⟩ := hv (mkPt x₁ y₁) (by simp)
  obtain ⟨r₂, h₂⟩ := hv (mkPt x₂ y₂) (by simp)
  have hx : ∀ (a b : ℝ) (r : ℝ), mkPt a b = r • v +ᵥ q → a = r * v 0 + q 0 := by
    intro a b r h
    have := congrArg (fun pt : Plane => pt 0) h
    simpa [mkPt, EuclideanSpace.equiv] using this
  have hy : ∀ (a b : ℝ) (r : ℝ), mkPt a b = r • v +ᵥ q → b = r * v 1 + q 1 := by
    intro a b r h
    have := congrArg (fun pt : Plane => pt 1) h
    simpa [mkPt, EuclideanSpace.equiv] using this
  have e₀ := hx _ _ _ h₀; have f₀ := hy _ _ _ h₀
  have e₁ := hx _ _ _ h₁; have f₁ := hy _ _ _ h₁
  have e₂ := hx _ _ _ h₂; have f₂ := hy _ _ _ h₂
  apply hdet
  rw [det3, e₀, e₁, e₂, f₀, f₁, f₂]
  ring

noncomputable def mkTri (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) (hdet : det3 x₀ y₀ x₁ y₁ x₂ y₂ ≠ 0) : Tri where
  pts := ![mkPt x₀ y₀, mkPt x₁ y₁, mkPt x₂ y₂]
  indep := (affineIndependent_iff_not_collinear_of_ne
    (show (0 : Fin 3) ≠ 1 by decide) (show (0 : Fin 3) ≠ 2 by decide)
    (show (1 : Fin 3) ≠ 2 by decide)).mpr (not_collinear_of_det hdet)

@[simp] theorem mkTri_pts (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) (hdet : det3 x₀ y₀ x₁ y₁ x₂ y₂ ≠ 0) :
    (mkTri x₀ y₀ x₁ y₁ x₂ y₂ hdet).pts = ![mkPt x₀ y₀, mkPt x₁ y₁, mkPt x₂ y₂] := rfl

theorem detTri_mkTri (x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) (hdet : det3 x₀ y₀ x₁ y₁ x₂ y₂ ≠ 0) :
    Erdos634.AreaDet.detTri (mkTri x₀ y₀ x₁ y₁ x₂ y₂ hdet) = det3 x₀ y₀ x₁ y₁ x₂ y₂ := by
  rw [Erdos634.AreaDet.detTri_eq, det3]
  show (mkPt x₁ y₁ - mkPt x₀ y₀) 0 * (mkPt x₂ y₂ - mkPt x₀ y₀) 1
      - (mkPt x₂ y₂ - mkPt x₀ y₀) 0 * (mkPt x₁ y₁ - mkPt x₀ y₀) 1 = _
  simp only [PiLp.sub_apply, mkPt_zero, mkPt_one]

theorem det3_split (x₀ y₀ x₁ y₁ x₂ y₂ a b : ℝ) :
    det3 a b x₁ y₁ x₂ y₂ + det3 x₀ y₀ a b x₂ y₂ + det3 x₀ y₀ x₁ y₁ a b
      = det3 x₀ y₀ x₁ y₁ x₂ y₂ := by
  simp only [det3]; ring

theorem mem_carrier_of_dets {x₀ y₀ x₁ y₁ x₂ y₂ a b : ℝ}
    (hD : 0 < det3 x₀ y₀ x₁ y₁ x₂ y₂)
    (h₀ : 0 ≤ det3 a b x₁ y₁ x₂ y₂)
    (h₁ : 0 ≤ det3 x₀ y₀ a b x₂ y₂)
    (h₂ : 0 ≤ det3 x₀ y₀ x₁ y₁ a b) :
    mkPt a b ∈ (mkTri x₀ y₀ x₁ y₁ x₂ y₂ hD.ne').carrier := by
  set D := det3 x₀ y₀ x₁ y₁ x₂ y₂ with hDdef
  refine Erdos634.CertGeom.mem_carrier_of_combo _ _
    ![det3 a b x₁ y₁ x₂ y₂ / D, det3 x₀ y₀ a b x₂ y₂ / D, det3 x₀ y₀ x₁ y₁ a b / D] ?_ ?_ ?_
  · show _ / D + _ / D + _ / D = 1
    rw [← add_div, ← add_div, det3_split, hDdef]
    exact div_self hD.ne'
  · intro k
    have htri : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
    rcases htri k with rfl | rfl | rfl
    · exact div_nonneg h₀ hD.le
    · exact div_nonneg h₁ hD.le
    · exact div_nonneg h₂ hD.le
  · show mkPt a b = _ • (mkTri x₀ y₀ x₁ y₁ x₂ y₂ hD.ne').pts 0
        + _ • (mkTri x₀ y₀ x₁ y₁ x₂ y₂ hD.ne').pts 1
        + _ • (mkTri x₀ y₀ x₁ y₁ x₂ y₂ hD.ne').pts 2
    have hpts : ∀ (i : Fin 3), (mkTri x₀ y₀ x₁ y₁ x₂ y₂ hD.ne').pts i
        = ![mkPt x₀ y₀, mkPt x₁ y₁, mkPt x₂ y₂] i := fun _ => rfl
    rw [hpts 0, hpts 1, hpts 2]
    have hD' : D ≠ 0 := hD.ne'
    refine PiLp.ext ?_
    intro i
    have hi : i = 0 ∨ i = 1 := by omega
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
    rcases hi with rfl | rfl
    · simp only [mkPt_zero]
      field_simp
      simp only [hDdef, det3]
      ring
    · simp only [mkPt_one]
      field_simp
      simp only [hDdef, det3]
      ring

end Erdos634.CertCoord
end PackMod_13_09

section PackMod_13_10
open MeasureTheory Set MvPolynomial

namespace Erdos634.KMoment

open Erdos634.Geometry Erdos634.AreaDet

section Alg

variable {R S : Type*} [Field R] [CharZero R] [Field S] [CharZero S]

noncomputable def Lf (c : Fin 3 → Fin 2 → R) (v : Fin 2) : MvPolynomial (Fin 2) R :=
  C (c 0 v) + X 0 * C (c 1 v - c 0 v) + X 1 * C (c 2 v - c 0 v)

noncomputable def Qm (c : Fin 3 → Fin 2 → R) (i j : ℕ) : MvPolynomial (Fin 2) R :=
  Lf c 0 ^ i * Lf c 1 ^ j

noncomputable def Λ (Q : MvPolynomial (Fin 2) R) : R :=
  ∑ m ∈ Q.support, Q.coeff m * ((qstd (m 0) (m 1) : ℚ) : R)

def detc (c : Fin 3 → Fin 2 → R) : R :=
  (c 1 0 - c 0 0) * (c 2 1 - c 0 1) - (c 1 1 - c 0 1) * (c 2 0 - c 0 0)

noncomputable def Mom (c : Fin 3 → Fin 2 → R) (i j : ℕ) : R := detc c * Λ (Qm c i j)

theorem map_Qm (φ : R →+* S) (c : Fin 3 → Fin 2 → R) (i j : ℕ) :
    map φ (Qm c i j) = Qm (fun k v => φ (c k v)) i j := by
  simp [Qm, Lf, map_mul, map_pow, map_add, map_C, map_X, map_sub]

theorem map_Λ (φ : R →+* S) (Q : MvPolynomial (Fin 2) R) : φ (Λ Q) = Λ (map φ Q) := by
  unfold Λ
  rw [support_map_of_injective Q φ.injective, map_sum]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [map_mul, coeff_map, map_ratCast]

theorem map_detc (φ : R →+* S) (c : Fin 3 → Fin 2 → R) :
    φ (detc c) = detc (fun k v => φ (c k v)) := by
  simp [detc, map_sub, map_mul]

theorem map_Mom (φ : R →+* S) (c : Fin 3 → Fin 2 → R) (i j : ℕ) :
    φ (Mom c i j) = Mom (fun k v => φ (c k v)) i j := by
  rw [Mom, map_mul, map_detc, map_Λ, map_Qm]; rfl

end Alg

def cT (T : Tri) : Fin 3 → Fin 2 → ℝ := fun k v => T.pts k v

theorem detc_cT (T : Tri) : detc (cT T) = T.det := by
  simp [detc, cT, Tri.det]

theorem integral_std_poly (Q : MvPolynomial (Fin 2) ℝ) :
    ∫ x in stdCarrier, eval (fun v => x v) Q = Λ Q := by
  simp_rw [eval_eq']
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl (fun m _ => ?_)
    simp_rw [Fin.prod_univ_two]
    rw [integral_const_mul, integral_std]
  · intro m _
    apply ContinuousOn.integrableOn_compact (isCompact_stdCarrier)
    apply Continuous.continuousOn
    simp_rw [Fin.prod_univ_two]
    exact continuous_const.mul (((PiLp.continuous_apply 2 _ 0).pow _).mul ((PiLp.continuous_apply 2 _ 1).pow _))

theorem edgeMap_apply' (T : Tri) (x : Plane) :
    edgeMap T x = x 0 • (T.pts 1 - T.pts 0) + x 1 • (T.pts 2 - T.pts 0) := by
  rw [edgeMap, Module.Basis.constr_apply, Finsupp.sum_fintype _ _ (fun i => by simp),
    Fin.sum_univ_two, pb_repr, pb_repr]
  rfl

theorem place_coord (T : Tri) (x : Plane) (v : Fin 2) :
    (T.pts 0 + edgeMap T x) v = eval (fun w => x w) (Lf (cT T) v) := by
  rw [edgeMap_apply']
  simp [Lf, cT]
  ring

theorem integral_tri (T : Tri) (i j : ℕ) :
    ∫ x in T.carrier, (x 0) ^ i * (x 1) ^ j = |T.det| * Λ (Qm (cT T) i j) := by
  set L := (edgeMap T).toContinuousLinearMap with hL
  set f : Plane → Plane := fun x => T.pts 0 + L x with hf
  have himg : f '' stdCarrier = T.carrier := by
    rw [← placeMap_stdCarrier T]
    congr 1
  have hdet0 : LinearMap.det (edgeMap T) = T.det := by
    have := detTri_eq T
    rw [detTri] at this
    rw [this, Tri.det]; ring
  have hdet : L.det = T.det := by rw [hL, LinearMap.det_toContinuousLinearMap, hdet0]
  have hne : LinearMap.det (edgeMap T) ≠ 0 := by rw [hdet0]; exact T.det_ne_zero
  have hinj : Function.Injective L := fun x y h =>
    (LinearMap.equivOfDetNeZero _ hne).injective h
  rw [← himg, integral_image_eq_integral_abs_det_fderiv_smul volume (f' := fun _ => L)
    isCompact_stdCarrier.measurableSet
    (fun x _ => (L.hasFDerivAt.const_add (T.pts 0)).hasFDerivWithinAt)
    (fun x _ y _ h => hinj (add_left_cancel h))]
  simp only [hdet, smul_eq_mul]
  rw [integral_const_mul, ← integral_std_poly]
  congr 1
  refine setIntegral_congr_fun isCompact_stdCarrier.measurableSet (fun x _ => ?_)
  simp only [hL, LinearMap.coe_toContinuousLinearMap']
  rw [place_coord, place_coord, Qm, map_mul, map_pow, map_pow]

end Erdos634.KMoment
end PackMod_13_10

section PackMod_13_11
open scoped Classical

namespace Erdos634.Geometry

noncomputable def rank2Map (θ : ℝ) : ℤ × ℤ →+ Real.Angle where
  toFun p := p.1 • ((Real.pi : ℝ) : Real.Angle) + p.2 • ((θ : ℝ) : Real.Angle)
  map_zero' := by simp
  map_add' := by
    intro p q
    simp only [Prod.fst_add, Prod.snd_add, add_zsmul]
    abel

theorem rank2Map_apply (θ : ℝ) (j k : ℤ) :
    rank2Map θ (j, k) = (((j : ℝ) * Real.pi + (k : ℝ) * θ : ℝ) : Real.Angle) := by
  show j • ((Real.pi : ℝ) : Real.Angle) + k • ((θ : ℝ) : Real.Angle) = _
  rw [Real.Angle.coe_add, ← Real.Angle.coe_zsmul, ← Real.Angle.coe_zsmul, zsmul_eq_mul,
    zsmul_eq_mul]

def rank2Par (b : ZMod 2) : ℤ × ℤ →+ ZMod 2 where
  toFun p := (p.1 : ZMod 2) + b * (p.2 : ZMod 2)
  map_zero' := by simp
  map_add' := by
    intro p q
    simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring

theorem rank2_ker (θ : ℝ) (hθ : ¬ ∃ r : ℚ, θ = (r : ℝ) * Real.pi) (b : ZMod 2) (p : ℤ × ℤ)
    (hp : rank2Map θ p = 0) : rank2Par b p = 0 := by
  obtain ⟨j, k⟩ := p
  rw [rank2Map_apply, Real.Angle.coe_eq_zero_iff] at hp
  obtain ⟨m, hm⟩ := hp
  rw [zsmul_eq_mul] at hm
  by_cases hk : k = 0
  · subst hk
    have h2 : ((j : ℝ) - 2 * m) * Real.pi = 0 := by
      push_cast at hm
      linear_combination (-1 : ℝ) * hm
    have h3 : (j : ℝ) - 2 * m = 0 := (mul_eq_zero.mp h2).resolve_right Real.pi_ne_zero
    have hj : j = 2 * m := by exact_mod_cast (sub_eq_zero.mp h3)
    show (j : ZMod 2) + b * ((0 : ℤ) : ZMod 2) = 0
    rw [hj]
    push_cast
    have h20 : (2 : ZMod 2) = 0 := by decide
    rw [h20]
    ring
  · exfalso
    apply hθ
    have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have h1 : (k : ℝ) * θ = (2 * m - j) * Real.pi := by
      linear_combination (-1 : ℝ) * hm
    refine ⟨((2 * m - j : ℤ) : ℚ) / (k : ℚ), ?_⟩
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff hk']
    linear_combination h1

noncomputable def GridChar.rank2 (θ : ℝ) (hθ : ¬ ∃ r : ℚ, θ = (r : ℝ) * Real.pi) (b : ZMod 2)
    (anchor : Real.Angle) : GridChar ℝ :=
  GridChar.ofHom (rank2Map θ) (rank2Par b) (rank2_ker θ hθ b) (1, 0)
    (by rw [rank2Map_apply]; push_cast; rw [one_mul, zero_mul, add_zero])
    (by show ((1 : ℤ) : ZMod 2) + b * ((0 : ℤ) : ZMod 2) = 1; push_cast; ring)
    anchor

theorem GridChar.rank2_mem (θ : ℝ) (hθ : ¬ ∃ r : ℚ, θ = (r : ℝ) * Real.pi) (b : ZMod 2)
    (anchor : Real.Angle) (j k : ℤ) :
    (((j : ℝ) * Real.pi + (k : ℝ) * θ : ℝ) : Real.Angle) ∈ (GridChar.rank2 θ hθ b anchor).L := by
  rw [← rank2Map_apply]
  exact AddMonoidHom.mem_range.mpr ⟨(j, k), rfl⟩

theorem GridChar.rank2_chi (θ : ℝ) (hθ : ¬ ∃ r : ℚ, θ = (r : ℝ) * Real.pi) (b : ZMod 2)
    (anchor : Real.Angle) (j k : ℤ) :
    (GridChar.rank2 θ hθ b anchor).chi (((j : ℝ) * Real.pi + (k : ℝ) * θ : ℝ) : Real.Angle)
      = if (j : ZMod 2) + b * (k : ZMod 2) = 0 then 1 else -1 := by
  rw [← rank2Map_apply]
  exact GridChar.ofHom_chi _ _ _ _ _ _ _ (j, k)

theorem GridChar.rank2_sq (θ : ℝ) (hθ : ¬ ∃ r : ℚ, θ = (r : ℝ) * Real.pi) (b : ZMod 2)
    (anchor : Real.Angle) :
    ∀ l ∈ (GridChar.rank2 θ hθ b anchor).L,
      (GridChar.rank2 θ hθ b anchor).chi l * (GridChar.rank2 θ hθ b anchor).chi l = 1 :=
  GridChar.ofHom_sq _ _ _ _ _ _ _

end Erdos634.Geometry
end PackMod_13_11

