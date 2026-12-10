import Mathlib
import Conjectures.Erdos.P634.Part04
import Conjectures.Erdos.P634.Part05
import Conjectures.Erdos.P634.Part07
import Conjectures.Erdos.P634.Part08
import Conjectures.Erdos.P634.Part10
import Conjectures.Erdos.P634.Part11
import Conjectures.Erdos.P634.Part12
import Conjectures.Erdos.P634.Part13
import Conjectures.Erdos.P634.Part15
import Conjectures.Erdos.P634.Part17
import Conjectures.Erdos.P634.Part18
import Conjectures.Erdos.P634.Part19
import Conjectures.Erdos.P634.Part20
import Conjectures.Erdos.P634.Part21
import Conjectures.Erdos.P634.Part28
import Conjectures.Erdos.P634.Part30
import Conjectures.Erdos.P634.Part31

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

section PackMod_32_01
namespace Erdos634.Geometry

theorem cornerAngle_sum_indexed (T : Tri) (a : Fin 3) :
    cornerAngle (T.pts (a + 1)) (T.pts a) (T.pts (a + 2))
      + cornerAngle (T.pts (a + 1 + 1)) (T.pts (a + 1)) (T.pts (a + 1 + 2))
      + cornerAngle (T.pts (a + 2 + 1)) (T.pts (a + 2)) (T.pts (a + 2 + 2)) = Real.pi := by
  have hsum := Erdos634.Geometry.cornerAngle_sum T
  have hall : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases hall a with rfl | rfl | rfl <;>
    simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] <;>
    linarith [hsum]

theorem htarget_of_isosceles (T : Tri) {α β : ℝ} (hrel : 3 * α + 2 * β = Real.pi) (a : Fin 3)
    (h₁ : cornerAngle (T.pts (a + 1 + 1)) (T.pts (a + 1)) (T.pts (a + 1 + 2)) = β)
    (h₂ : cornerAngle (T.pts (a + 2 + 1)) (T.pts (a + 2)) (T.pts (a + 2 + 2)) = β) :
    ∀ k : Fin 3, cornerAngle (T.pts (k + 1)) (T.pts k) (T.pts (k + 2)) = 3 * α ∨
      cornerAngle (T.pts (k + 1)) (T.pts k) (T.pts (k + 2)) = β := by
  have hsum := cornerAngle_sum_indexed T a
  rw [h₁, h₂] at hsum
  have hidx : ∀ x : Fin 3, ∀ k : Fin 3, k = x ∨ k = x + 1 ∨ k = x + 2 := by decide
  intro k
  rcases hidx a k with rfl | rfl | rfl
  · exact Or.inl (by linarith)
  · exact Or.inr h₁
  · exact Or.inr h₂

theorem third_corner_of_base_apex (T : Tri) {α β : ℝ} (hrel : 3 * α + 2 * β = Real.pi) (k : Fin 3)
    (hbase : cornerAngle (T.pts (k + 1)) (T.pts k) (T.pts (k + 2)) = β)
    (hapex : cornerAngle (T.pts (k + 1 + 1)) (T.pts (k + 1)) (T.pts (k + 1 + 2)) = 3 * α) :
    cornerAngle (T.pts (k + 2 + 1)) (T.pts (k + 2)) (T.pts (k + 2 + 2)) = β := by
  have hsum := cornerAngle_sum_indexed T k
  rw [hbase, hapex] at hsum
  linarith

theorem congruentDissection_vertex_census_isosceles {N : ℕ} (D : CongruentDissection N)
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
    (a : Fin 3)
    (hbase₁ : cornerAngle (D.target.pts (a + 1 + 1)) (D.target.pts (a + 1))
      (D.target.pts (a + 1 + 2)) = β)
    (hbase₂ : cornerAngle (D.target.pts (a + 2 + 1)) (D.target.pts (a + 2))
      (D.target.pts (a + 2 + 2)) = β) :
    ((cornerPts D.toDissection).filter (fun v =>
      ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card) : ℕ × ℕ × ℕ)
        = (0, 1, 3))).card
      = 1 + ((cornerPts D.toDissection).filter (fun v =>
      ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card) : ℕ × ℕ × ℕ)
        = (3, 2, 0))).card
        + ((cornerPts D.toDissection).filter (fun v =>
      ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card) : ℕ × ℕ × ℕ)
        = (4, 3, 1))).card
        + 2 * ((cornerPts D.toDissection).filter (fun v =>
      ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card) : ℕ × ℕ × ℕ)
        = (6, 4, 0))).card :=
  congruentDissection_vertex_census D α β γ hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0 hγπ hγ2π hγ0
    hπ2π hπ0 h2π0 hmα hmβ hmγ hγdef hrel hirr
    (htarget_of_isosceles D.target hrel a hbase₁ hbase₂)

theorem target_apex_angle (T : Tri) {α β : ℝ} (hrel : 3 * α + 2 * β = Real.pi) (a : Fin 3)
    (h₁ : cornerAngle (T.pts (a + 1 + 1)) (T.pts (a + 1)) (T.pts (a + 1 + 2)) = β)
    (h₂ : cornerAngle (T.pts (a + 2 + 1)) (T.pts (a + 2)) (T.pts (a + 2 + 2)) = β) :
    cornerAngle (T.pts (a + 1)) (T.pts a) (T.pts (a + 2)) = 3 * α := by
  have hsum := cornerAngle_sum_indexed T a
  rw [h₁, h₂] at hsum
  linarith

theorem congruentDissection_straight_parity {N : ℕ} (D : CongruentDissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα2π : α ≠ 2 * Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ2π : β ≠ 2 * Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ2π : γ ≠ 2 * Real.pi) (hγ0 : γ ≠ 0)
    (hπ2π : Real.pi ≠ 2 * Real.pi) (hπ0 : Real.pi ≠ 0) (h2π0 : 2 * Real.pi ≠ 0)
    (hmα : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hmβ : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hmγ : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (htarget : ∀ k : Fin 3,
      cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) = 3 * α ∨
      cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) = β) :
    (HMod.hMod ((((cornerPts D.toDissection).filter (fun v =>
      ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card) : ℕ × ℕ × ℕ)
        = (1, 1, 1))).card
      + ((cornerPts D.toDissection).filter (fun v =>
      ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card) : ℕ × ℕ × ℕ)
        = (3, 2, 0))).card + N)) (2)) = 1 := by
  classical
  have ha := census_alpha_sum D α β γ hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0 hγπ hγ2π hγ0
      hπ2π hπ0 h2π0 hmα hmβ hmγ hγdef hrel hirr htarget
  have hap := apex_fibre_card D α β γ hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0 hγπ hγ2π hγ0
      hπ2π hπ0 h2π0 hmα hmβ hmγ hγdef hrel hirr htarget
  have hba := base_fibre_card D α β γ hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0 hγπ hγ2π hγ0
      hπ2π hπ0 h2π0 hmα hmβ hmγ hγdef hrel hirr htarget
  simp only [censusLabels, Prod.mk.injEq] at ha ⊢
  simp only [Prod.mk.injEq] at hap hba
  norm_num at ha hap hba ⊢
  omega

theorem congruentDissection_straight_parity_isosceles {N : ℕ} (D : CongruentDissection N)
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
    (a : Fin 3)
    (hbase₁ : cornerAngle (D.target.pts (a + 1 + 1)) (D.target.pts (a + 1))
      (D.target.pts (a + 1 + 2)) = β)
    (hbase₂ : cornerAngle (D.target.pts (a + 2 + 1)) (D.target.pts (a + 2))
      (D.target.pts (a + 2 + 2)) = β) :
    (HMod.hMod ((((cornerPts D.toDissection).filter (fun v =>
      ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card) : ℕ × ℕ × ℕ)
        = (1, 1, 1))).card
      + ((cornerPts D.toDissection).filter (fun v =>
      ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card) : ℕ × ℕ × ℕ)
        = (3, 2, 0))).card + N)) (2)) = 1 :=
  congruentDissection_straight_parity D α β γ hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0 hγπ hγ2π hγ0
    hπ2π hπ0 h2π0 hmα hmβ hmγ hγdef hrel hirr
    (htarget_of_isosceles D.target hrel a hbase₁ hbase₂)

theorem congruentDissection_census_isosceles {N : ℕ} (D : CongruentDissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα2π : α ≠ 2 * Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ2π : β ≠ 2 * Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ2π : γ ≠ 2 * Real.pi) (hγ0 : γ ≠ 0)
    (hπ2π : Real.pi ≠ 2 * Real.pi) (hπ0 : Real.pi ≠ 0) (h2π0 : 2 * Real.pi ≠ 0)
    (hmα : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hmβ : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hmγ : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (a : Fin 3)
    (hbase₁ : cornerAngle (D.target.pts (a + 1 + 1)) (D.target.pts (a + 1))
      (D.target.pts (a + 1 + 2)) = β)
    (hbase₂ : cornerAngle (D.target.pts (a + 2 + 1)) (D.target.pts (a + 2))
      (D.target.pts (a + 2 + 2)) = β) :
    (({i | (D.tile i).localAngle (D.target.pts a) = α} : Finset (Fin N)).card = 3 ∧
      ({i | (D.tile i).localAngle (D.target.pts a) = β} : Finset (Fin N)).card = 0 ∧
      ({i | (D.tile i).localAngle (D.target.pts a) = γ} : Finset (Fin N)).card = 0) ∧
    (({i | (D.tile i).localAngle (D.target.pts (a + 1)) = α} : Finset (Fin N)).card = 0 ∧
      ({i | (D.tile i).localAngle (D.target.pts (a + 1)) = β} : Finset (Fin N)).card = 1 ∧
      ({i | (D.tile i).localAngle (D.target.pts (a + 1)) = γ} : Finset (Fin N)).card = 0) ∧
    (({i | (D.tile i).localAngle (D.target.pts (a + 2)) = α} : Finset (Fin N)).card = 0 ∧
      ({i | (D.tile i).localAngle (D.target.pts (a + 2)) = β} : Finset (Fin N)).card = 1 ∧
      ({i | (D.tile i).localAngle (D.target.pts (a + 2)) = γ} : Finset (Fin N)).card = 0) ∧
    ((cornerPts D.toDissection).filter (fun v =>
      ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card) : ℕ × ℕ × ℕ)
        = (0, 1, 3))).card = 1 + ((cornerPts D.toDissection).filter (fun v =>
      ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card) : ℕ × ℕ × ℕ)
        = (3, 2, 0))).card + ((cornerPts D.toDissection).filter (fun v =>
      ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card) : ℕ × ℕ × ℕ)
        = (4, 3, 1))).card + 2 * ((cornerPts D.toDissection).filter (fun v =>
      ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card) : ℕ × ℕ × ℕ)
        = (6, 4, 0))).card ∧
    1 ≤ ((cornerPts D.toDissection).filter (fun v =>
      ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card) : ℕ × ℕ × ℕ)
        = (0, 1, 3))).card := by
  have htarget := htarget_of_isosceles D.target hrel a hbase₁ hbase₂
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, -⟩ :=
      Erdos634.Geometry.Dissection.congruentDissection_apex_counts D α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0
        hγπ hγ0 hπ0 hγdef hrel hirr hmα hmβ hmγ a (target_apex_angle D.target hrel a hbase₁ hbase₂)
    exact ⟨h1, h2, h3⟩
  · obtain ⟨h1, h2, h3, -⟩ :=
      Erdos634.Geometry.Dissection.congruentDissection_base_corner_counts D α β γ hαβ hαγ hαπ hα0 hβγ
        hβπ hβ0 hγπ hγ0 hπ0 hγdef hrel hirr hmα hmβ hmγ (a + 1) hbase₁
    exact ⟨h1, h2, h3⟩
  · obtain ⟨h1, h2, h3, -⟩ :=
      Erdos634.Geometry.Dissection.congruentDissection_base_corner_counts D α β γ hαβ hαγ hαπ hα0 hβγ
        hβπ hβ0 hγπ hγ0 hπ0 hγdef hrel hirr hmα hmβ hmγ (a + 2) hbase₂
    exact ⟨h1, h2, h3⟩
  · exact congruentDissection_vertex_census D α β γ hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0 hγπ hγ2π hγ0
      hπ2π hπ0 h2π0 hmα hmβ hmγ hγdef hrel hirr htarget
  · exact congruentDissection_climber_mandatory D α β γ hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0 hγπ hγ2π hγ0
      hπ2π hπ0 h2π0 hmα hmβ hmγ hγdef hrel hirr htarget

end Erdos634.Geometry
end PackMod_32_01

section PackMod_32_02
open scoped Classical
open Erdos634.Geometry

namespace Erdos634.Draft.LemmaCFigures

theorem vertex_figure_sum {N : ℕ} (D : CongruentDissection N) (α β γ : ℝ)
    (hmα : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hmβ : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hmγ : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (hα0 : 0 < α) (hβ0 : 0 < β) (hγ0 : 0 < γ)
    (hαπ : α < Real.pi) (hβπ : β < Real.pi) (hγπ : γ < Real.pi)
    {v : Plane} (hv : v ∈ cornerPts D.toDissection) (hnc : v ∉ Set.range D.target.pts) :
    ∃ k : ℕ, (k = 1 ∨ k = 2) ∧
      (({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card : ℝ) * α
      + (({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card : ℝ) * β
      + (({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card : ℝ) * γ
      = (k : ℝ) * Real.pi := by
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨m, -, hm⟩ := Finset.mem_image.mp hj
  have hvals : ∀ i, (D.tile i).localAngle v ∈ ({α, β, γ, Real.pi, 0} : Finset ℝ) :=
    fun i => congruentDissection_localAngle_mem_at_corner D α β γ hmα hmβ hmγ j m hm i
  have hpi := Real.pi_pos
  have hsumv := VertexFigureReal.sum_by_value ({α, β, γ, Real.pi, 0} : Finset ℝ)
    (fun i => (D.tile i).localAngle v) hvals
  rw [show ({α, β, γ, Real.pi, 0} : Finset ℝ)
      = insert α (insert β (insert γ (insert Real.pi {0}))) from rfl] at hsumv
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hαβ, hαγ, hαπ.ne, hα0.ne'⟩),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hβγ, hβπ.ne, hβ0.ne'⟩),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hγπ.ne, hγ0.ne'⟩),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; exact hpi.ne'),
      Finset.sum_singleton] at hsumv
  beta_reduce at hsumv
  set cα := (({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card : ℝ) with hcα
  set cβ := (({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card : ℝ) with hcβ
  set cγ := (({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card : ℝ) with hcγ
  set cπ := ({i | (D.tile i).localAngle v = Real.pi} : Finset (Fin N)).card with hcπ
  
  have hown : cα ≠ 0 ∨ cβ ≠ 0 ∨ cγ ≠ 0 := by
    have h := localAngle_at_own_vertex_mem D α β γ hmα hmβ hmγ j m
    rw [hm] at h
    have hne : ∀ c : Finset (Fin N), j ∈ c → (c.card : ℝ) ≠ 0 := fun c hc => by
      have := Finset.card_pos.mpr ⟨j, hc⟩; positivity
    rcases h with h | h | h
    · exact Or.inl (hne _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
    · exact Or.inr (Or.inl (hne _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
    · exact Or.inr (Or.inr (hne _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)))
  have hc0 : 0 ≤ cα := Nat.cast_nonneg _
  have hc1 : 0 ≤ cβ := Nat.cast_nonneg _
  have hc2 : 0 ≤ cγ := Nat.cast_nonneg _
  have hcp : 0 ≤ (cπ : ℝ) := Nat.cast_nonneg _
  have hFpos : 0 < cα * α + cβ * β + cγ * γ := by
    have p0 := mul_nonneg hc0 hα0.le
    have p1 := mul_nonneg hc1 hβ0.le
    have p2 := mul_nonneg hc2 hγ0.le
    rcases hown with h | h | h
    · have := mul_pos (lt_of_le_of_ne hc0 (Ne.symm h)) hα0; linarith
    · have := mul_pos (lt_of_le_of_ne hc1 (Ne.symm h)) hβ0; linarith
    · have := mul_pos (lt_of_le_of_ne hc2 (Ne.symm h)) hγ0; linarith
  rcases Erdos634.Geometry.cornerPts_trichotomy D.toDissection hv with h | ⟨hfr, -⟩ | hint
  · exact absurd h hnc
  · have htot := Erdos634.PinPlumbing.pin_angle_sum D.toDissection hfr hnc
    rw [hsumv] at htot
    have : (cπ : ℝ) < 1 := by nlinarith
    have hz : cπ = 0 := by exact_mod_cast (by exact_mod_cast this : cπ < 1) |> Nat.lt_one_iff.mp
    refine ⟨1, Or.inl rfl, ?_⟩
    rw [hz] at htot; push_cast at htot ⊢; linarith
  · have htot := Erdos634.PinPlumbing.pin_angle_sum_interior D.toDissection hint
    rw [hsumv] at htot
    have : (cπ : ℝ) < 2 := by nlinarith
    have hle : cπ ≤ 1 := by
      have : cπ < 2 := by exact_mod_cast this
      omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with hz | hz
    · refine ⟨2, Or.inr rfl, ?_⟩
      rw [hz] at htot; push_cast at htot ⊢; linarith
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [hz] at htot; push_cast at htot ⊢; linarith

theorem count_sum {N : ℕ} (la : Fin N → ℝ) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (hα0 : 0 < α) (hβ0 : 0 < β) (hγ0 : 0 < γ)
    (hαπ : α < Real.pi) (hβπ : β < Real.pi) (hγπ : γ < Real.pi)
    (hvals : ∀ i, la i ∈ ({α, β, γ, Real.pi, 0} : Finset ℝ)) :
    ∑ i, la i = (({i | la i = α} : Finset (Fin N)).card : ℝ) * α
      + (({i | la i = β} : Finset (Fin N)).card : ℝ) * β
      + (({i | la i = γ} : Finset (Fin N)).card : ℝ) * γ
      + (({i | la i = Real.pi} : Finset (Fin N)).card : ℝ) * Real.pi := by
  have hpi := Real.pi_pos
  have hsumv := VertexFigureReal.sum_by_value ({α, β, γ, Real.pi, 0} : Finset ℝ) la hvals
  rw [show ({α, β, γ, Real.pi, 0} : Finset ℝ)
      = insert α (insert β (insert γ (insert Real.pi {0}))) from rfl] at hsumv
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hαβ, hαγ, hαπ.ne, hα0.ne'⟩),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hβγ, hβπ.ne, hβ0.ne'⟩),
      Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hγπ.ne, hγ0.ne'⟩),
      Finset.sum_insert (by simp only [Finset.mem_singleton]; exact hpi.ne'),
      Finset.sum_singleton] at hsumv
  rw [hsumv]; ring

theorem corner_figure {N : ℕ} (D : CongruentDissection N) (α β γ : ℝ)
    (hmα : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hmβ : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hmγ : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (hα0 : 0 < α) (hβ0 : 0 < β) (hγ0 : 0 < γ)
    (hαπ : α < Real.pi) (hβπ : β < Real.pi) (hγπ : γ < Real.pi) (k : Fin 3) :
    D.target.pts k ∈ cornerPts D.toDissection ∧
    (({i | (D.tile i).localAngle (D.target.pts k) = α} : Finset (Fin N)).card : ℝ) * α
      + (({i | (D.tile i).localAngle (D.target.pts k) = β} : Finset (Fin N)).card : ℝ) * β
      + (({i | (D.tile i).localAngle (D.target.pts k) = γ} : Finset (Fin N)).card : ℝ) * γ
      = cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) ∧
    1 ≤ ({i | (D.tile i).localAngle (D.target.pts k) = α} : Finset (Fin N)).card
      + ({i | (D.tile i).localAngle (D.target.pts k) = β} : Finset (Fin N)).card
      + ({i | (D.tile i).localAngle (D.target.pts k) = γ} : Finset (Fin N)).card := by
  have hpi := Real.pi_pos
  have hvals : ∀ i, (D.tile i).localAngle (D.target.pts k) ∈ ({α, β, γ, Real.pi, 0} : Finset ℝ) := by
    intro i
    have hmem := congruentDissection_localAngle_mem_all D α β γ hmα hmβ hmγ (D.target.pts k) i
    have h2 := Erdos634.Geometry.Dissection.localAngle_ne_two_pi_of_not_mem_interior
      (D.toDissection.target_vertex_not_interior_tile k i)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
    rcases hmem with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact absurd h h2
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have hcs := count_sum (fun i => (D.tile i).localAngle (D.target.pts k)) α β γ hαβ hαγ hβγ
    hα0 hβ0 hγ0 hαπ hβπ hγπ hvals
  have hθ := Erdos634.VertexFigureReal.corner_angle_sum D.toDissection k
  have hθlt := Erdos634.RouteOneVertexKill.cornerAngle_lt_pi D.target k
  have hθpos := Erdos634.MarchFlank.cornerAngle_pos D.target k
  beta_reduce at hcs
  set cα := (({i | (D.tile i).localAngle (D.target.pts k) = α} : Finset (Fin N)).card : ℝ)
  set cβ := (({i | (D.tile i).localAngle (D.target.pts k) = β} : Finset (Fin N)).card : ℝ)
  set cγ := (({i | (D.tile i).localAngle (D.target.pts k) = γ} : Finset (Fin N)).card : ℝ)
  set cπ := (({i | (D.tile i).localAngle (D.target.pts k) = Real.pi} : Finset (Fin N)).card : ℝ)
  have hc0 : 0 ≤ cα := Nat.cast_nonneg _
  have hc1 : 0 ≤ cβ := Nat.cast_nonneg _
  have hc2 : 0 ≤ cγ := Nat.cast_nonneg _
  have hcp : 0 ≤ cπ := Nat.cast_nonneg _
  have hcπ0 : cπ = 0 := by
    by_contra hne
    have : 1 ≤ cπ := by
      have : (({i | (D.tile i).localAngle (D.target.pts k) = Real.pi} : Finset (Fin N)).card) ≠ 0 := by
        intro h; apply hne; simp [cπ, h]
      exact Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr this)
    nlinarith [mul_nonneg hc0 hα0.le, mul_nonneg hc1 hβ0.le, mul_nonneg hc2 hγ0.le]
  rw [hcπ0] at hcs
  have hF : cα * α + cβ * β + cγ * γ = cornerAngle (D.target.pts (k + 1)) (D.target.pts k)
      (D.target.pts (k + 2)) := by linarith
  have hFpos : 0 < cα * α + cβ * β + cγ * γ := by rw [hF]; exact hθpos
  have hsum1 : 1 ≤ ({i | (D.tile i).localAngle (D.target.pts k) = α} : Finset (Fin N)).card
      + ({i | (D.tile i).localAngle (D.target.pts k) = β} : Finset (Fin N)).card
      + ({i | (D.tile i).localAngle (D.target.pts k) = γ} : Finset (Fin N)).card := by
    by_contra hlt
    have h0 : ({i | (D.tile i).localAngle (D.target.pts k) = α} : Finset (Fin N)).card = 0 := by omega
    have h1 : ({i | (D.tile i).localAngle (D.target.pts k) = β} : Finset (Fin N)).card = 0 := by omega
    have h2 : ({i | (D.tile i).localAngle (D.target.pts k) = γ} : Finset (Fin N)).card = 0 := by omega
    have e0 : cα = 0 := by simp [cα, h0]
    have e1 : cβ = 0 := by simp [cβ, h1]
    have e2 : cγ = 0 := by simp [cγ, h2]
    rw [e0, e1, e2] at hFpos; simp at hFpos
  refine ⟨?_, hF, hsum1⟩
  have : ∃ i, (D.tile i).localAngle (D.target.pts k) = α ∨ (D.tile i).localAngle (D.target.pts k) = β
      ∨ (D.tile i).localAngle (D.target.pts k) = γ := by
    by_contra hno
    push Not at hno
    have hz : ∀ (θ : ℝ), (∀ i, (D.tile i).localAngle (D.target.pts k) ≠ θ) →
        ({i | (D.tile i).localAngle (D.target.pts k) = θ} : Finset (Fin N)).card = 0 := by
      intro θ h; simp [Finset.card_eq_zero, Finset.filter_eq_empty_iff, h]
    have := hz α (fun i => (hno i).1)
    have := hz β (fun i => (hno i).2.1)
    have := hz γ (fun i => (hno i).2.2)
    omega
  obtain ⟨i, hi⟩ := this
  have hne : ∀ θ, (D.tile i).localAngle (D.target.pts k) = θ → 0 < θ → θ < Real.pi →
      D.target.pts k ∈ cornerPts D.toDissection := by
    intro θ h h0 hpi'
    obtain ⟨m, hm⟩ := vertex_of_localAngle_corner (D.tile i) h h0.ne' hpi'.ne (by linarith)
    rw [← hm]; exact mem_cornerPts D.toDissection i m
  rcases hi with h | h | h
  · exact hne α h hα0 hαπ
  · exact hne β h hβ0 hβπ
  · exact hne γ h hγ0 hγπ

end Erdos634.Draft.LemmaCFigures
end PackMod_32_02

section PackMod_32_03
namespace Erdos634.RouteOneApproach

open Erdos634.Geometry

noncomputable def disp (t s : ℝ) : Plane :=
  t • (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) + s • (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

@[simp] theorem disp_zero (t s : ℝ) : (disp t s) 0 = t := by
  simp [disp]

@[simp] theorem disp_one (t s : ℝ) : (disp t s) 1 = s := by
  simp [disp]

theorem norm_disp_le (t s : ℝ) : ‖disp t s‖ ≤ |t| + |s| := by
  refine le_trans (norm_add_le _ _) ?_
  simp [norm_smul, Real.norm_eq_abs]

theorem dist_disp (V : Plane) (t s : ℝ) : dist (V + disp t s) V = ‖disp t s‖ := by
  rw [dist_eq_norm]; congr 1; abel

noncomputable def step (ρ : ℝ) (n : ℕ) : ℝ := min ρ (1 / (n + 1 : ℝ)) / 4

theorem step_pos {ρ : ℝ} (hρ : 0 < ρ) (n : ℕ) : 0 < step ρ n := by
  have h : (0:ℝ) < 1 / (n + 1 : ℝ) := by positivity
  have : (0:ℝ) < min ρ (1 / (n + 1 : ℝ)) := lt_min hρ h
  unfold step; linarith

theorem step_le_rho {ρ : ℝ} (n : ℕ) : step ρ n ≤ min ρ (1 / (n + 1 : ℝ)) / 4 := le_of_eq rfl

theorem exists_approach_sequence {N : ℕ} (D : Dissection N) {V : Plane}
    (hV : V ∈ interior D.target.carrier) (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀) :
    ∃ (pick : ℕ → Plane) (g : ℕ → Fin N),
      (∀ n, pick n ∈ (D.tile (g n)).carrier) ∧
      (∀ n, 0 < (pick n - V) 0) ∧
      (∀ n, (pick n - V) 1 ≤ (1 / (n + 1 : ℝ)) * ((pick n - V) 0)) ∧
      (∀ n, dist (pick n) V < 1 / (n + 1 : ℝ)) ∧
      (∀ n, 0 < (pick n - V) 1) ∧
      (∀ n, dist (pick n) V < ρ₀) := by
  classical
  obtain ⟨ρbig, hρbig, hcovbig⟩ := Erdos634.RouteOne.approach_covered D hV
  set ρ : ℝ := min ρbig ρ₀ with hρdef
  have hρ : 0 < ρ := lt_min hρbig hρ₀
  have hcov : ∀ q : Plane, dist q V < ρ → ∃ i : Fin N, q ∈ (D.tile i).carrier :=
    fun q hq => hcovbig q (lt_of_lt_of_le hq (min_le_left _ _))
  set pick : ℕ → Plane := fun n => V + disp (step ρ n) (step ρ n / (2 * (n + 1 : ℝ))) with hpick
  
  have hsub : ∀ n, pick n - V = disp (step ρ n) (step ρ n / (2 * (n + 1 : ℝ))) := by
    intro n; rw [hpick]; simp only; abel
  have hx : ∀ n, (pick n - V) 0 = step ρ n := by intro n; rw [hsub n]; simp
  have hy : ∀ n, (pick n - V) 1 = step ρ n / (2 * (n + 1 : ℝ)) := by intro n; rw [hsub n]; simp
  
  have hd : ∀ n, dist (pick n) V < min ρ (1 / (n + 1 : ℝ)) := by
    intro n
    have hs := step_pos hρ n
    have hn1 : (0:ℝ) < 2 * (n + 1 : ℝ) := by positivity
    have hbnd : ‖disp (step ρ n) (step ρ n / (2 * (n + 1 : ℝ)))‖
        ≤ |step ρ n| + |step ρ n / (2 * (n + 1 : ℝ))| := norm_disp_le _ _
    rw [hpick]; simp only
    rw [dist_disp]
    refine lt_of_le_of_lt hbnd ?_
    rw [abs_of_pos hs, abs_of_pos (by positivity)]
    have hhalf : step ρ n / (2 * (n + 1 : ℝ)) ≤ step ρ n / 2 := by
      apply div_le_div_of_nonneg_left hs.le (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    have hm : (0:ℝ) < min ρ (1 / (n + 1 : ℝ)) := lt_min hρ (by positivity)
    have : step ρ n = min ρ (1 / (n + 1 : ℝ)) / 4 := rfl
    linarith
  
  have hmem : ∀ n, ∃ i : Fin N, pick n ∈ (D.tile i).carrier := by
    intro n
    exact hcov (pick n) (lt_of_lt_of_le (hd n) (min_le_left _ _))
  choose g hg using hmem
  refine ⟨pick, g, hg, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; rw [hx n]; exact step_pos hρ n
  · intro n
    rw [hx n, hy n]
    have hs := step_pos hρ n
    have hn1 : (0:ℝ) < (n + 1 : ℝ) := by positivity
    have hrw : (1 / (n + 1 : ℝ)) * step ρ n = step ρ n / (n + 1 : ℝ) := by ring
    rw [hrw]
    exact div_le_div_of_nonneg_left hs.le hn1 (by linarith)
  · intro n; exact lt_of_lt_of_le (hd n) (min_le_right _ _)
  · intro n; rw [hy n]; exact div_pos (step_pos hρ n) (by positivity)
  · intro n
    have hle : ρ ≤ ρ₀ := by rw [hρdef]; exact min_le_right _ _
    exact lt_of_lt_of_le (lt_of_lt_of_le (hd n) (min_le_left _ _)) hle

theorem EscapeData.ofInterior {N : ℕ} (D : Dissection N) (V : Plane) (b : Fin N)
    (hV : V ∈ interior D.target.carrier)
    (hVb : V ∈ (D.tile b).carrier)
    (hb : (D.tile b).localAngle V = Real.pi)
    (hcard : ({j | (D.tile j).localAngle V = Real.pi} : Finset (Fin N)).card = 1)
    (hbelow : ∀ q : Plane, q ∈ (D.tile b).carrier → (q - V) 1 ≤ 0)
    (hwall : ∃ ρ : ℝ, 0 < ρ ∧ ∀ j : Fin N,
      (∃ q : Plane, q ∈ (D.tile j).carrier ∧ 0 < (q - V) 0 ∧ 0 < (q - V) 1 ∧ dist q V < ρ) →
      (j = b ∨ ∀ q : Plane, q ∈ (D.tile j).carrier → 0 ≤ (q - V) 1)) :
    Nonempty (Erdos634.RouteOne.EscapeData D) := by
  obtain ⟨ρ, hρ, hw⟩ := hwall
  obtain ⟨pick, g, hg, hx, hslope, hnear, hpos, hin⟩ := exists_approach_sequence D hV ρ hρ
  refine Erdos634.RouteOne.EscapeData.ofWall D V b hV hVb hb hcard hbelow pick g hg hx hslope
    hnear hpos ?_
  intro n q hq
  rcases hw (g n) ⟨pick n, hg n, hx n, hpos n, hin n⟩ with h | h
  · exact Or.inr h
  · exact Or.inl (h q hq)

theorem EscapeData.ofInterior_vertex {N : ℕ} (D : Dissection N) {α β γ : ℝ}
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα2π : α ≠ 2 * Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ2π : β ≠ 2 * Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ2π : γ ≠ 2 * Real.pi) (hγ0 : γ ≠ 0)
    (hπ2π : Real.pi ≠ 2 * Real.pi) (hπ0 : Real.pi ≠ 0) (h2π0 : 2 * Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (V : Plane) (b : Fin N)
    (hV : V ∈ interior D.target.carrier)
    (hvals : ∀ i, (D.tile i).localAngle V ∈ ({α, β, γ, Real.pi, 2 * Real.pi, 0} : Finset ℝ))
    (jc : Fin N) (hjc : ∃ k : Fin 3, (D.tile jc).pts k = V)
    (hVb : V ∈ (D.tile b).carrier)
    (hb : (D.tile b).localAngle V = Real.pi)
    (hbelow : ∀ q : Plane, q ∈ (D.tile b).carrier → (q - V) 1 ≤ 0)
    (hwall : ∃ ρ : ℝ, 0 < ρ ∧ ∀ j : Fin N,
      (∃ q : Plane, q ∈ (D.tile j).carrier ∧ 0 < (q - V) 0 ∧ 0 < (q - V) 1 ∧ dist q V < ρ) →
      (j = b ∨ ∀ q : Plane, q ∈ (D.tile j).carrier → 0 ≤ (q - V) 1)) :
    Nonempty (Erdos634.RouteOne.EscapeData D) := by
  obtain ⟨hcard, -⟩ := Erdos634.RouteOneVertexKill.card_straight_eq_one_of_vertex D
    hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0 hγπ hγ2π hγ0 hπ2π hπ0 h2π0 hγdef hrel hirr
    hV hvals jc hjc b hb
  exact EscapeData.ofInterior D V b hV hVb hb hcard hbelow hwall

theorem route_one_given_wall {N : ℕ} (D : Dissection N) {α β γ : ℝ}
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα2π : α ≠ 2 * Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ2π : β ≠ 2 * Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ2π : γ ≠ 2 * Real.pi) (hγ0 : γ ≠ 0)
    (hπ2π : Real.pi ≠ 2 * Real.pi) (hπ0 : Real.pi ≠ 0) (h2π0 : 2 * Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (V : Plane) (b : Fin N)
    (hV : V ∈ interior D.target.carrier)
    (hvals : ∀ i, (D.tile i).localAngle V ∈ ({α, β, γ, Real.pi, 2 * Real.pi, 0} : Finset ℝ))
    (jc : Fin N) (hjc : ∃ k : Fin 3, (D.tile jc).pts k = V)
    (hVb : V ∈ (D.tile b).carrier)
    (hb : (D.tile b).localAngle V = Real.pi)
    (hbelow : ∀ q : Plane, q ∈ (D.tile b).carrier → (q - V) 1 ≤ 0)
    (hwall : ∃ ρ : ℝ, 0 < ρ ∧ ∀ j : Fin N,
      (∃ q : Plane, q ∈ (D.tile j).carrier ∧ 0 < (q - V) 0 ∧ 0 < (q - V) 1 ∧ dist q V < ρ) →
      (j = b ∨ ∀ q : Plane, q ∈ (D.tile j).carrier → 0 ≤ (q - V) 1)) :
    ∃ (E : Erdos634.RouteOne.EscapeData D) (k : Fin 3), (D.tile E.i).pts k = E.V :=
  Erdos634.RouteOne.route_one_given_attachment D
    (EscapeData.ofInterior_vertex D hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0 hγπ hγ2π hγ0
      hπ2π hπ0 h2π0 hγdef hrel hirr V b hV hvals jc hjc hVb hb hbelow hwall)

theorem below_no_upper_point {N : ℕ} (D : Dissection N) (V : Plane) (b : Fin N) (ρ : ℝ)
    (hbelow : ∀ q : Plane, q ∈ (D.tile b).carrier → (q - V) 1 ≤ 0) :
    ¬ ∃ q : Plane, q ∈ (D.tile b).carrier ∧ 0 < (q - V) 0 ∧ 0 < (q - V) 1 ∧ dist q V < ρ := by
  rintro ⟨q, hq, -, hpos, -⟩
  exact absurd (hbelow q hq) (not_le.mpr hpos)

theorem hwall_disjunct_iff {N : ℕ} (D : Dissection N) (V : Plane) (b : Fin N) (ρ : ℝ)
    (hbelow : ∀ q : Plane, q ∈ (D.tile b).carrier → (q - V) 1 ≤ 0) :
    (∀ j : Fin N,
      (∃ q : Plane, q ∈ (D.tile j).carrier ∧ 0 < (q - V) 0 ∧ 0 < (q - V) 1 ∧ dist q V < ρ) →
      (j = b ∨ ∀ q : Plane, q ∈ (D.tile j).carrier → 0 ≤ (q - V) 1)) ↔
    (∀ j : Fin N,
      (∃ q : Plane, q ∈ (D.tile j).carrier ∧ 0 < (q - V) 0 ∧ 0 < (q - V) 1 ∧ dist q V < ρ) →
      ∀ q : Plane, q ∈ (D.tile j).carrier → 0 ≤ (q - V) 1) := by
  constructor
  · intro h j hj
    rcases h j hj with heq | h'
    · rw [heq] at hj; exact absurd hj (below_no_upper_point D V b ρ hbelow)
    · exact h'
  · intro h j hj; exact Or.inr (h j hj)

theorem EscapeData.ofInterior_plain {N : ℕ} (D : Dissection N) (V : Plane) (b : Fin N)
    (hV : V ∈ interior D.target.carrier)
    (hVb : V ∈ (D.tile b).carrier)
    (hb : (D.tile b).localAngle V = Real.pi)
    (hcard : ({j | (D.tile j).localAngle V = Real.pi} : Finset (Fin N)).card = 1)
    (hbelow : ∀ q : Plane, q ∈ (D.tile b).carrier → (q - V) 1 ≤ 0)
    (hwall : ∃ ρ : ℝ, 0 < ρ ∧ ∀ j : Fin N,
      (∃ q : Plane, q ∈ (D.tile j).carrier ∧ 0 < (q - V) 0 ∧ 0 < (q - V) 1 ∧ dist q V < ρ) →
      ∀ q : Plane, q ∈ (D.tile j).carrier → 0 ≤ (q - V) 1) :
    Nonempty (Erdos634.RouteOne.EscapeData D) := by
  obtain ⟨ρ, hρ, hw⟩ := hwall
  exact EscapeData.ofInterior D V b hV hVb hb hcard hbelow
    ⟨ρ, hρ, (hwall_disjunct_iff D V b ρ hbelow).mpr hw⟩

theorem approach_witness :
    step 1 0 = 1 / 4 ∧ step 1 0 / (2 * (0 + 1 : ℝ)) = 1 / 8 ∧
      (1 / 8 : ℝ) ≤ (1 / (0 + 1 : ℝ)) * (1 / 4) ∧ (0 : ℝ) < 1 / 8 := by
  refine ⟨by norm_num [step], by norm_num [step], by norm_num, by norm_num⟩

end Erdos634.RouteOneApproach
end PackMod_32_03

section PackMod_32_04
namespace Erdos634.Geometry.CaseA.LemmaV

open Erdos634.Geometry

theorem angle_pos (T : Tri) (k : Fin 3) : 0 < T.angleAt k := Erdos634.MarchFlank.cornerAngle_pos T k

theorem angle_lt_pi (T : Tri) (k : Fin 3) : T.angleAt k < Real.pi :=
  Erdos634.RouteOneVertexKill.cornerAngle_lt_pi T k

theorem law_sines (T : Tri) (j : Fin 3) :
    Real.sin (T.angleAt (j + 1)) * T.oppLen j = Real.sin (T.angleAt j) * T.oppLen (j + 1) :=
  Erdos634.TriLawSin.sin_angleAt_mul_sideOpp T j

theorem nat_bounds {n : ℕ} (hn : 0 < n) {u : ℕ} {x : ℝ} (hx : x = u * Real.pi / n) (h0 : 0 < x)
    (hπ : x < Real.pi) : 0 < u ∧ u < n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := Real.pi_pos
  rw [hx] at h0 hπ
  constructor
  · have : (0 : ℝ) < u := by
      by_contra hc; push Not at hc
      have : (u : ℝ) * Real.pi / n ≤ 0 := div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hc hp.le) hn'.le
      linarith
    exact_mod_cast this
  · rw [div_lt_iff₀ hn'] at hπ
    have : (u : ℝ) < n := by nlinarith
    exact_mod_cast this

theorem target_angle_nat {N : ℕ} (D : CongruentDissection N) {n : ℕ} (hn : 0 < n) (a : Fin 3 → ℕ)
    (ha : ∀ k, D.model.angleAt k = a k * Real.pi / n) (k : Fin 3) :
    ∃ u : ℕ, D.target.angleAt k = u * Real.pi / n := by
  classical
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hcorners : ∀ (i : Fin N) (j : Fin 3),
      cornerAngle ((D.tile i).pts (j + 1)) ((D.tile i).pts j) ((D.tile i).pts (j + 2))
        ∈ ({D.model.angleAt 0, D.model.angleAt 1, D.model.angleAt 2} : Finset ℝ) := by
    intro i j
    obtain ⟨k', hk'⟩ := congruent_corner_angles (D.tiles_congruent i).symm j
    rw [hk']
    show D.model.angleAt k' ∈ _
    fin_cases k' <;> simp
  have hval : ∀ i, ∃ u : ℕ, (D.tile i).localAngle (D.target.pts k) = u * Real.pi / n := by
    intro i
    have hm := Erdos634.VertexFigureReal.interior_localAngle_mem D.toDissection _ _ _ hcorners
      (D.target.pts k) i
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | h | h | h | h <;> rw [h]
    · exact ⟨a 0, ha 0⟩
    · exact ⟨a 1, ha 1⟩
    · exact ⟨a 2, ha 2⟩
    · exact ⟨n, by field_simp⟩
    · exact ⟨2 * n, by push_cast; field_simp⟩
    · exact ⟨0, by simp⟩
  choose u hu using hval
  refine ⟨∑ i, u i, ?_⟩
  have hs := D.toDissection.sum_localAngle_eq (D.target.pts k)
  rw [D.target.localAngle_vertex k] at hs
  show cornerAngle _ _ _ = _
  rw [← hs, Finset.sum_congr rfl (fun i _ => hu i)]
  push_cast
  rw [Finset.sum_mul, Finset.sum_div]

theorem star {N : ℕ} (D : CongruentDissection N) :
    ∃ c : Fin 3 → ℕ,
      (N : ℝ) * Real.sin (D.model.angleAt 0) * Real.sin (D.model.angleAt 1) *
        Real.sin (D.model.angleAt 2) * Real.sin (D.target.angleAt 0)
      = (∑ k, (c k : ℝ) * Real.sin (D.model.angleAt k)) ^ 2 *
        Real.sin (D.target.angleAt 1) * Real.sin (D.target.angleAt 2) := by
  obtain ⟨c, hc⟩ := D.oppLen_word 0
  refine ⟨c, ?_⟩
  set M := D.model; set T := D.target
  have sp : ∀ (U : Tri) k, 0 < Real.sin (U.angleAt k) := fun U k =>
    Real.sin_pos_of_pos_of_lt_pi (angle_pos U k) (angle_lt_pi U k)
  have hM0 := law_sines M 0; have hM1 := law_sines M 1
  have hT0 := law_sines T 0; have hT1 := law_sines T 1
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl] at hM0 hM1 hT0 hT1
  have harea := Row3.RP.abs_det_target D
  rw [Row3.RP.abs_det_eq, Row3.RP.abs_det_eq] at harea
  rw [Fin.sum_univ_three] at hc ⊢
  set a0 := Real.sin (M.angleAt 0); set a1 := Real.sin (M.angleAt 1)
  set a2 := Real.sin (M.angleAt 2)
  set b0 := Real.sin (T.angleAt 0); set b1 := Real.sin (T.angleAt 1)
  set b2 := Real.sin (T.angleAt 2)
  have ha1 : 0 < a1 := sp M 1
  have hb0 : 0 < b0 := sp T 0; have hb1 : 0 < b1 := sp T 1
  set m0 := M.oppLen 0; set m1 := M.oppLen 1; set m2 := M.oppLen 2
  set t0 := T.oppLen 0; set t1 := T.oppLen 1; set t2 := T.oppLen 2
  set X := (c 0 : ℝ) * a0 + c 1 * a1 + c 2 * a2 with hX
  have hm0 : 0 < m0 := Row3.RP.oppLen_pos M 0
  have f1 : a2 * m0 = a0 * m2 := by
    apply mul_left_cancel₀ ha1.ne'
    linear_combination a2 * hM0 + a0 * hM1
  have g2 : b2 * t0 = b0 * t2 := by
    apply mul_left_cancel₀ hb1.ne'
    linear_combination b2 * hT0 + b0 * hT1
  have f2 : m0 * X = a0 * t0 := by
    rw [hX, hc]; linear_combination (c 1 : ℝ) * hM0 + (c 2 : ℝ) * f1
  have key : (m0 ^ 2 * b0) * ((N : ℝ) * a0 * a1 * a2 * b0 - X ^ 2 * b1 * b2) = 0 := by
    linear_combination (-(X * m0 + a0 * t0) * b1 * b2 * b0) * f2
      - (a0 ^ 2 * b0 * b2 * t0) * hT0 - (a0 ^ 2 * b0 * b0 * t1) * g2
      - (a0 ^ 2 * b0 ^ 2) * harea + ((N : ℝ) * a0 * b0 ^ 2 * a0 * m2) * hM0
      + ((N : ℝ) * a0 * b0 ^ 2 * a1 * m0) * f1
  have := (mul_eq_zero.mp key).resolve_left (by positivity)
  linarith

theorem lemmaV {N : ℕ} (D : CongruentDissection N) {n : ℕ} (hn : 0 < n) (a : Fin 3 → ℕ)
    (ha : ∀ k, D.model.angleAt k = a k * Real.pi / n) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓ2 : ¬ ℓ ∣ 2 * n) : Even (multiplicity ℓ N) := by
  choose b hb using target_angle_nat D hn a ha
  obtain ⟨c, hc⟩ := star D
  have hN : N ≠ 0 := D.toDissection.pos.ne'
  have hA := fun k => nat_bounds hn (ha k) (angle_pos _ k) (angle_lt_pi _ k)
  have hB := fun k => nat_bounds hn (hb k) (angle_pos _ k) (angle_lt_pi _ k)
  refine even_of_sine_identity hn hℓ hℓ2 hN a (fun k => (hA k).1) (fun k => (hA k).2)
    b (fun k => (hB k).1) (fun k => (hB k).2) c ?_
  simp only [ha, hb] at hc
  exact hc

theorem lemmaV_prime {N : ℕ} (D : CongruentDissection N) {n : ℕ} (hn : 0 < n) (a : Fin 3 → ℕ)
    (ha : ∀ k, D.model.angleAt k = a k * Real.pi / n) (hp : N.Prime) (h2 : N ≠ 2) : N ∣ n := by
  by_contra hd
  have hd2 : ¬ N ∣ 2 * n := by
    intro h
    rcases (Nat.Prime.dvd_mul hp).mp h with h' | h'
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h')
    · exact hd h'
  have hev := lemmaV D hn a ha hp hd2
  haveI : Fact N.Prime := ⟨hp⟩
  rw [Nat.Prime.multiplicity_self] at hev
  exact Nat.not_even_one hev

end Erdos634.Geometry.CaseA.LemmaV
end PackMod_32_04

section PackMod_32_05
open scoped BigOperators
open Finset

namespace Erdos634.LemmaSOddAll

open Erdos634.LemmaS (relSpace trivSpace mem_relSpace_Z sawZ trivSpace_le)
open Erdos634.LemmaSFC (fullPts)

def L21 : List (ℕ × ℕ) :=
  [(1, 4), (1, 16), (4, 1), (4, 16), (16, 1), (16, 4), (2, 8), (2, 11), (8, 2), (8, 11), (11, 2),
    (11, 8)]

def ok21 (x y : ℕ) : Bool :=
  !(decide (x + y ≤ 21) && HMod.hMod x 3 != 0 && HMod.hMod x 7 != 0 && HMod.hMod y 3 != 0 && HMod.hMod y 7 != 0 &&
    HMod.hMod (21 - x - y) 3 != 0 && HMod.hMod (21 - x - y) 7 != 0 && x != y && x != 21 - x - y && y != 21 - x - y)
  || decide ((x, y) ∈ L21)

theorem chk21 : (List.range 22).all (fun x => (List.range 22).all (fun y => ok21 x y)) = true := by
  decide

theorem enum21 (x y z : ℕ) (hx : (HMod.hMod (x) (3)) ≠ 0 ∧ (HMod.hMod (x) (7)) ≠ 0) (hy : (HMod.hMod (y) (3)) ≠ 0 ∧ (HMod.hMod (y) (7)) ≠ 0)
    (hz : (HMod.hMod (z) (3)) ≠ 0 ∧ (HMod.hMod (z) (7)) ≠ 0) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hs : x + y + z = 21) : (x, y) ∈ L21 := by
  have hz' : z = 21 - x - y := by omega
  subst hz'
  have h := List.all_eq_true.1 (List.all_eq_true.1 chk21 x (List.mem_range.2 (by omega))) y
    (List.mem_range.2 (by omega))
  simp only [ok21, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with h | h
  · exfalso
    simp [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2, hxy, hxz, hyz, show x + y ≤ 21 by omega] at h
  · exact h

theorem rel21 (a : Fin 3 → ℕ) (h : (a 0, a 1) ∈ L21) (hs : a 0 + a 1 + a 2 = 21) :
    relSpace 21 a = trivSpace 21 a := by
  refine le_antisymm (fun e he => ?_) (trivSpace_le 21 a)
  have h1 := (mem_relSpace_Z (n := 21) (by norm_num)).1 he 1 (by norm_num)
  have h2 := (mem_relSpace_Z (n := 21) (by norm_num)).1 he 2 (by norm_num)
  have h5 := (mem_relSpace_Z (n := 21) (by norm_num)).1 he 5 (by norm_num)
  simp only [L21, List.mem_cons, Prod.mk.injEq, List.mem_nil_iff, or_false] at h
  have hz : e = 0 := by
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ |
      ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    · have hc : a 2 = 21 - a 0 - a 1 := by omega
      rw [ha, hb] at hc
      norm_num at hc
      rw [ha, hb, hc] at h1 h2 h5
      simp only [sawZ] at h1 h2 h5
      norm_num at h1 h2 h5
      funext i
      fin_cases i <;> simp <;> linarith
  rw [hz]; exact zero_mem _

theorem lemmaS_oddAll {p r m : ℕ} [hp : Fact p.Prime] [NeZero m] (hp7 : 7 ≤ p) (hr : 1 ≤ r)
    (hpm : ¬ p ∣ m) (hm4 : (HMod.hMod (m) (4)) ≠ 2)
    (a : Fin 3 → ℕ) (hpos : ∀ i, 0 < a i) (hsum : ∑ i, a i = p ^ r * m)
    (hgcd : Nat.gcd (a 0) (Nat.gcd (a 1) (a 2)) = 1) :
    relSpace (p ^ r * m) a = trivSpace (p ^ r * m) a := by
  by_cases hE : p = 7 ∧ r = 1 ∧ (m = 3 ∨ m = 4) ∧ ¬ (fullPts p m a).card ≤ 2
  · obtain ⟨rfl, rfl, hm34, hc⟩ := hE
    have himg3 : (univ.image a).card ≤ 3 := card_image_le.trans (by simp)
    have hsub : fullPts 7 m a ⊆ univ.image a := filter_subset _ _
    have hfc := card_le_card hsub
    have heq : fullPts 7 m a = univ.image a := eq_of_subset_of_card_le hsub (by omega)
    have hall : ∀ i, a i ∈ fullPts 7 m a := fun i => heq ▸ mem_image_of_mem a (mem_univ i)
    have hinj : Set.InjOn a (univ : Finset (Fin 3)) :=
      card_image_iff.1 (by rw [card_univ, Fintype.card_fin]; omega)
    have hne : ∀ i j : Fin 3, i ≠ j → a i ≠ a j :=
      fun i j hij h => hij (hinj (mem_coe.2 (mem_univ i)) (mem_coe.2 (mem_univ j)) h)
    have hcond : ∀ i, ¬ 7 ∣ a i ∧ (a i).Coprime m := fun i => (mem_filter.1 (hall i)).2
    have hsum3 : a 0 + a 1 + a 2 = 7 ^ 1 * m := by rw [← hsum, Fin.sum_univ_three]
    rcases hm34 with rfl | rfl
    · 
      have hmod : ∀ i, (HMod.hMod (a i) (3)) ≠ 0 ∧ (HMod.hMod (a i) (7)) ≠ 0 := by
        intro i
        obtain ⟨h7, h3⟩ := hcond i
        refine ⟨fun h => ?_, fun h => h7 (Nat.dvd_of_mod_eq_zero h)⟩
        have := Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero h) (dvd_refl 3)
        rw [h3.gcd_eq_one] at this; omega
      have hs21 : a 0 + a 1 + a 2 = 21 := by rw [hsum3]; norm_num
      have := enum21 (a 0) (a 1) (a 2) (hmod 0) (hmod 1) (hmod 2) (hne 0 1 (by intro h; have := congrArg Fin.val h; norm_num at this))
        (hne 0 2 (by intro h; have := congrArg Fin.val h; norm_num at this)) (hne 1 2 (by intro h; have := congrArg Fin.val h; norm_num at this)) hs21
      show relSpace 21 a = trivSpace 21 a
      exact rel21 a this hs21
    · 
      exfalso
      have hodd : ∀ i, (HMod.hMod (a i) (2)) = 1 := by
        intro i
        by_contra h
        have h2 : 2 ∣ a i := by omega
        have := Nat.dvd_gcd h2 (show 2 ∣ 4 by norm_num)
        rw [(hcond i).2.gcd_eq_one] at this; omega
      have := hodd 0; have := hodd 1; have := hodd 2
      omega
  · exact Erdos634.LemmaSOdd.lemmaS_odd hp7 hr hpm hm4 a
      (fun h1 h2 h3 => by by_contra hc; exact hE ⟨h1, h2, h3, hc⟩) hpos hsum hgcd

theorem instance_1_4_16 : relSpace (7 ^ 1 * 3) ![1, 4, 16] = trivSpace (7 ^ 1 * 3) ![1, 4, 16] := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact lemmaS_oddAll (p := 7) (r := 1) (m := 3) (by norm_num) le_rfl (by norm_num) (by norm_num)
    _ (by decide) (by decide) (by decide)

theorem instance_1_4_16_trivial : trivSpace 21 ![1, 4, 16] = ⊥ := by
  rw [eq_bot_iff, trivSpace, Submodule.span_le]
  rintro v (⟨i, j, hij, h, rfl⟩ | ⟨i, h, rfl⟩)
  · fin_cases i <;> fin_cases j <;> simp at hij h
  · fin_cases i <;> simp at h

end Erdos634.LemmaSOddAll
end PackMod_32_05

section PackMod_32_06
namespace Erdos634.BaseBetaTargetCoord

open Erdos634.Geometry Erdos634.CertCoord

def Nq (e f : ℝ) : ℝ := 3 * f ^ 2 - e ^ 2

def baseLen (e f : ℝ) : ℝ := e * Nq e f

def Dr (e f : ℝ) : ℝ := 4 * f ^ 2 - e ^ 2

noncomputable def height (e f : ℝ) : ℝ := (f ^ 2 - e ^ 2) * Real.sqrt (Dr e f) / 2

theorem Dr_pos {e f : ℝ} (he : 0 < e) (hef : e < f) : 0 < Dr e f := by
  have hf : 0 < f := lt_trans he hef
  have : e ^ 2 < f ^ 2 := by nlinarith
  unfold Dr; nlinarith

theorem sqrtD_pos {e f : ℝ} (he : 0 < e) (hef : e < f) : 0 < Real.sqrt (Dr e f) :=
  Real.sqrt_pos.mpr (Dr_pos he hef)

theorem sq_sqrtD {e f : ℝ} (he : 0 < e) (hef : e < f) :
    Real.sqrt (Dr e f) ^ 2 = Dr e f :=
  Real.sq_sqrt (le_of_lt (Dr_pos he hef))

theorem baseLen_pos {e f : ℝ} (he : 0 < e) (hef : e < f) : 0 < baseLen e f := by
  have hf : 0 < f := lt_trans he hef
  have : e ^ 2 < f ^ 2 := by nlinarith
  unfold baseLen Nq; nlinarith

theorem height_pos {e f : ℝ} (he : 0 < e) (hef : e < f) : 0 < height e f := by
  have hf : 0 < f := lt_trans he hef
  have h2 : e ^ 2 < f ^ 2 := by nlinarith
  have := sqrtD_pos he hef
  unfold height; positivity

theorem xi_norm_identity (e f : ℝ) :
    e ^ 2 * Nq e f ^ 2 + (f ^ 2 - e ^ 2) ^ 2 * Dr e f = 4 * f ^ 6 := by
  unfold Nq Dr; ring

theorem target_det_pos {e f : ℝ} (he : 0 < e) (hef : e < f) :
    0 < det3 0 0 (baseLen e f) 0 (baseLen e f / 2) (height e f) := by
  have hL := baseLen_pos he hef
  have hH := height_pos he hef
  have : det3 0 0 (baseLen e f) 0 (baseLen e f / 2) (height e f) = baseLen e f * height e f := by
    unfold det3; ring
  rw [this]; positivity

noncomputable def baseBetaTarget (e f : ℝ) (he : 0 < e) (hef : e < f) : Tri :=
  mkTri 0 0 (baseLen e f) 0 (baseLen e f / 2) (height e f) (target_det_pos he hef).ne'

@[simp] theorem baseBetaTarget_pts₀ {e f : ℝ} (he : 0 < e) (hef : e < f) :
    (baseBetaTarget e f he hef).pts 0 = mkPt 0 0 := rfl

@[simp] theorem baseBetaTarget_pts₁ {e f : ℝ} (he : 0 < e) (hef : e < f) :
    (baseBetaTarget e f he hef).pts 1 = mkPt (baseLen e f) 0 := rfl

@[simp] theorem baseBetaTarget_pts₂ {e f : ℝ} (he : 0 < e) (hef : e < f) :
    (baseBetaTarget e f he hef).pts 2 = mkPt (baseLen e f / 2) (height e f) := rfl

theorem dist_base {e f : ℝ} (he : 0 < e) (hef : e < f) :
    dist (mkPt (0:ℝ) 0) (mkPt (baseLen e f) 0) = baseLen e f := by
  have hL := baseLen_pos he hef
  have hsq : dist (mkPt (0:ℝ) 0) (mkPt (baseLen e f) 0) ^ 2 = baseLen e f ^ 2 := by
    rw [dist_sq_mkPt]; ring
  have hnn : 0 ≤ dist (mkPt (0:ℝ) 0) (mkPt (baseLen e f) 0) := dist_nonneg
  nlinarith [hsq, hnn, hL]

theorem dist_leg₀ {e f : ℝ} (he : 0 < e) (hef : e < f) :
    dist (mkPt (0:ℝ) 0) (mkPt (baseLen e f / 2) (height e f)) = f ^ 3 := by
  have hf : 0 < f := lt_trans he hef
  have hD := sq_sqrtD he hef
  have hsq : dist (mkPt (0:ℝ) 0) (mkPt (baseLen e f / 2) (height e f)) ^ 2 = (f ^ 3) ^ 2 := by
    rw [dist_sq_mkPt]
    have : (0 - baseLen e f / 2) ^ 2 + (0 - height e f) ^ 2
        = (baseLen e f ^ 2 + (f ^ 2 - e ^ 2) ^ 2 * Real.sqrt (Dr e f) ^ 2) / 4 := by
      unfold height; ring
    rw [this, hD]
    have hid := xi_norm_identity e f
    unfold baseLen
    field_simp
    nlinarith [hid]
  have hnn : 0 ≤ dist (mkPt (0:ℝ) 0) (mkPt (baseLen e f / 2) (height e f)) := dist_nonneg
  nlinarith [hsq, hnn, pow_pos hf 3]

theorem dist_leg₁ {e f : ℝ} (he : 0 < e) (hef : e < f) :
    dist (mkPt (baseLen e f) 0) (mkPt (baseLen e f / 2) (height e f)) = f ^ 3 := by
  have hf : 0 < f := lt_trans he hef
  have hD := sq_sqrtD he hef
  have hsq : dist (mkPt (baseLen e f) 0) (mkPt (baseLen e f / 2) (height e f)) ^ 2
      = (f ^ 3) ^ 2 := by
    rw [dist_sq_mkPt]
    have : (baseLen e f - baseLen e f / 2) ^ 2 + (0 - height e f) ^ 2
        = (baseLen e f ^ 2 + (f ^ 2 - e ^ 2) ^ 2 * Real.sqrt (Dr e f) ^ 2) / 4 := by
      unfold height; ring
    rw [this, hD]
    have hid := xi_norm_identity e f
    unfold baseLen
    field_simp
    nlinarith [hid]
  have hnn : 0 ≤ dist (mkPt (baseLen e f) 0) (mkPt (baseLen e f / 2) (height e f)) := dist_nonneg
  nlinarith [hsq, hnn, pow_pos hf 3]

theorem baseBetaTarget_dist_base {e f : ℝ} (he : 0 < e) (hef : e < f) :
    dist ((baseBetaTarget e f he hef).pts 0) ((baseBetaTarget e f he hef).pts 1)
      = e * (3 * f ^ 2 - e ^ 2) := dist_base he hef

theorem baseBetaTarget_dist_leg₀ {e f : ℝ} (he : 0 < e) (hef : e < f) :
    dist ((baseBetaTarget e f he hef).pts 0) ((baseBetaTarget e f he hef).pts 2) = f ^ 3 :=
  dist_leg₀ he hef

theorem baseBetaTarget_dist_leg₁ {e f : ℝ} (he : 0 < e) (hef : e < f) :
    dist ((baseBetaTarget e f he hef).pts 1) ((baseBetaTarget e f he hef).pts 2) = f ^ 3 :=
  dist_leg₁ he hef

theorem baseBetaTarget_leg_is_xi {e f : ℝ} (he : 0 < e) (hef : e < f) :
    baseLen e f / 2 = f ^ 3 * (e * (3 * f ^ 2 - e ^ 2) / (2 * f ^ 3)) ∧
    height e f = f ^ 3 * ((f ^ 2 - e ^ 2) / (2 * f ^ 3) * Real.sqrt (Dr e f)) := by
  have hf : 0 < f := lt_trans he hef
  have hf3 : (f : ℝ) ^ 3 ≠ 0 := by positivity
  constructor
  · unfold baseLen Nq; field_simp
  · unfold height; field_simp

noncomputable def modelBeta (e f : ℝ) : ℝ := Real.arccos (baseLen e f / (2 * f ^ 3))

noncomputable def modelAlpha (e f : ℝ) : ℝ := (Real.pi - 2 * modelBeta e f) / 3

theorem modelAngle_rel (e f : ℝ) : 3 * modelAlpha e f + 2 * modelBeta e f = Real.pi := by
  unfold modelAlpha; ring

theorem baseLen_lt {e f : ℝ} (he : 0 < e) (hef : e < f) : baseLen e f < 2 * f ^ 3 := by
  have hf : 0 < f := lt_trans he hef
  have hfac : 2 * f ^ 3 - baseLen e f = (f - e) ^ 2 * (e + 2 * f) := by
    unfold baseLen Nq; ring
  nlinarith [sq_nonneg (f - e), hfac, mul_pos (sub_pos.mpr hef) (sub_pos.mpr hef)]

theorem cosBeta_mem {e f : ℝ} (he : 0 < e) (hef : e < f) :
    0 < baseLen e f / (2 * f ^ 3) ∧ baseLen e f / (2 * f ^ 3) < 1 := by
  have hf : 0 < f := lt_trans he hef
  have h2 : (0:ℝ) < 2 * f ^ 3 := by positivity
  refine ⟨div_pos (baseLen_pos he hef) h2, ?_⟩
  rw [div_lt_one h2]; exact baseLen_lt he hef

theorem cos_modelBeta {e f : ℝ} (he : 0 < e) (hef : e < f) :
    Real.cos (modelBeta e f) = baseLen e f / (2 * f ^ 3) := by
  obtain ⟨h1, h2⟩ := cosBeta_mem he hef
  exact Real.cos_arccos (by linarith) (le_of_lt h2)

theorem modelBeta_mem {e f : ℝ} (he : 0 < e) (hef : e < f) :
    0 < modelBeta e f ∧ modelBeta e f < Real.pi / 2 := by
  obtain ⟨h1, h2⟩ := cosBeta_mem he hef
  constructor
  · exact Real.arccos_pos.mpr h2
  · have := Real.arccos_lt_pi_div_two (x := baseLen e f / (2 * f ^ 3))
    exact this.mpr h1

theorem cos_cornerAngle_base₀ {e f : ℝ} (he : 0 < e) (hef : e < f) :
    Real.cos (cornerAngle ((baseBetaTarget e f he hef).pts 1) ((baseBetaTarget e f he hef).pts 0)
      ((baseBetaTarget e f he hef).pts 2)) = baseLen e f / (2 * f ^ 3) := by
  have hf : 0 < f := lt_trans he hef
  set T := baseBetaTarget e f he hef with hT
  have d10 : dist (T.pts 1) (T.pts 0) = baseLen e f := by
    rw [dist_comm]; exact baseBetaTarget_dist_base he hef
  have d20 : dist (T.pts 2) (T.pts 0) = f ^ 3 := by
    rw [dist_comm]; exact baseBetaTarget_dist_leg₀ he hef
  have d12 : dist (T.pts 1) (T.pts 2) = f ^ 3 := baseBetaTarget_dist_leg₁ he hef
  rw [Erdos634.AngleThreshold.cos_of_sides _ _ _ (by rw [d10]; exact (baseLen_pos he hef).ne')
    (by rw [d20]; positivity), d10, d20, d12]
  have hL := (baseLen_pos he hef).ne'
  field_simp
  ring

theorem cos_cornerAngle_base₁ {e f : ℝ} (he : 0 < e) (hef : e < f) :
    Real.cos (cornerAngle ((baseBetaTarget e f he hef).pts 2) ((baseBetaTarget e f he hef).pts 1)
      ((baseBetaTarget e f he hef).pts 0)) = baseLen e f / (2 * f ^ 3) := by
  have hf : 0 < f := lt_trans he hef
  set T := baseBetaTarget e f he hef with hT
  have d21 : dist (T.pts 2) (T.pts 1) = f ^ 3 := by
    rw [dist_comm]; exact baseBetaTarget_dist_leg₁ he hef
  have d01 : dist (T.pts 0) (T.pts 1) = baseLen e f := baseBetaTarget_dist_base he hef
  have d20 : dist (T.pts 2) (T.pts 0) = f ^ 3 := by
    rw [dist_comm]; exact baseBetaTarget_dist_leg₀ he hef
  rw [Erdos634.AngleThreshold.cos_of_sides _ _ _ (by rw [d21]; positivity)
    (by rw [d01]; exact (baseLen_pos he hef).ne'), d21, d01, d20]
  have hL := (baseLen_pos he hef).ne'
  field_simp
  ring

theorem cornerAngle_base₀ {e f : ℝ} (he : 0 < e) (hef : e < f) :
    cornerAngle ((baseBetaTarget e f he hef).pts 1) ((baseBetaTarget e f he hef).pts 0)
      ((baseBetaTarget e f he hef).pts 2) = modelBeta e f := by
  have hc := cos_cornerAngle_base₀ he hef
  have hb := cos_modelBeta he hef
  have h1 : cornerAngle ((baseBetaTarget e f he hef).pts 1) ((baseBetaTarget e f he hef).pts 0)
      ((baseBetaTarget e f he hef).pts 2) ∈ Set.Icc 0 Real.pi :=
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
  have h2 : modelBeta e f ∈ Set.Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  exact Real.injOn_cos h1 h2 (by rw [hc, hb])

theorem cornerAngle_base₁ {e f : ℝ} (he : 0 < e) (hef : e < f) :
    cornerAngle ((baseBetaTarget e f he hef).pts 2) ((baseBetaTarget e f he hef).pts 1)
      ((baseBetaTarget e f he hef).pts 0) = modelBeta e f := by
  have hc := cos_cornerAngle_base₁ he hef
  have hb := cos_modelBeta he hef
  have h1 : cornerAngle ((baseBetaTarget e f he hef).pts 2) ((baseBetaTarget e f he hef).pts 1)
      ((baseBetaTarget e f he hef).pts 0) ∈ Set.Icc 0 Real.pi :=
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
  have h2 : modelBeta e f ∈ Set.Icc 0 Real.pi :=
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  exact Real.injOn_cos h1 h2 (by rw [hc, hb])

theorem cornerAngle_apex {e f : ℝ} (he : 0 < e) (hef : e < f) :
    cornerAngle ((baseBetaTarget e f he hef).pts 0) ((baseBetaTarget e f he hef).pts 2)
      ((baseBetaTarget e f he hef).pts 1) = 3 * modelAlpha e f := by
  have hsum := Erdos634.Geometry.cornerAngle_sum (baseBetaTarget e f he hef)
  rw [cornerAngle_base₀ he hef, cornerAngle_base₁ he hef] at hsum
  have := modelAngle_rel e f
  linarith

theorem baseBetaTarget_htarget {e f : ℝ} (he : 0 < e) (hef : e < f) :
    ∀ k : Fin 3,
      cornerAngle ((baseBetaTarget e f he hef).pts (k + 1)) ((baseBetaTarget e f he hef).pts k)
        ((baseBetaTarget e f he hef).pts (k + 2)) = 3 * modelAlpha e f ∨
      cornerAngle ((baseBetaTarget e f he hef).pts (k + 1)) ((baseBetaTarget e f he hef).pts k)
        ((baseBetaTarget e f he hef).pts (k + 2)) = modelBeta e f := by
  refine Erdos634.Geometry.htarget_of_isosceles _ (modelAngle_rel e f) 2 ?_ ?_
  · have h : ((2 : Fin 3) + 1) = 0 := by decide
    rw [h]
    simpa [show ((0:Fin 3) + 1) = 1 from rfl, show ((0:Fin 3) + 2) = 2 from rfl] using
      cornerAngle_base₀ he hef
  · have h : ((2 : Fin 3) + 2) = 1 := by decide
    rw [h]
    simpa [show ((1:Fin 3) + 1) = 2 from rfl, show ((1:Fin 3) + 2) = 0 from rfl] using
      cornerAngle_base₁ he hef

theorem triple_angle_identity {e f : ℝ} (hf : 0 < f) :
    4 * ((2 * f ^ 2 - e ^ 2) / (2 * f ^ 2)) ^ 3 - 3 * ((2 * f ^ 2 - e ^ 2) / (2 * f ^ 2))
      = 1 - 2 * (baseLen e f / (2 * f ^ 3)) ^ 2 := by
  have h2 : (f : ℝ) ≠ 0 := ne_of_gt hf
  unfold baseLen Nq
  field_simp
  ring

theorem cos_modelAlpha {e f : ℝ} (he : 0 < e) (hef : e < f) :
    Real.cos (modelAlpha e f) = (2 * f ^ 2 - e ^ 2) / (2 * f ^ 2) := by
  have hf : 0 < f := lt_trans he hef
  obtain ⟨hb0, hb2⟩ := modelBeta_mem he hef
  set C : ℝ := (2 * f ^ 2 - e ^ 2) / (2 * f ^ 2) with hC
  
  have h3a : 3 * modelAlpha e f = Real.pi - 2 * modelBeta e f := by
    unfold modelAlpha; ring
  have hcos3 : Real.cos (3 * modelAlpha e f) = 1 - 2 * (baseLen e f / (2 * f ^ 3)) ^ 2 := by
    rw [h3a, Real.cos_pi_sub, Real.cos_two_mul, cos_modelBeta he hef]
    ring
  
  have hexp : Real.cos (3 * modelAlpha e f)
      = 4 * Real.cos (modelAlpha e f) ^ 3 - 3 * Real.cos (modelAlpha e f) := by
    have := Real.cos_three_mul (modelAlpha e f); linarith [this]
  have hCid := triple_angle_identity (e := e) hf
  have hkey : 4 * Real.cos (modelAlpha e f) ^ 3 - 3 * Real.cos (modelAlpha e f)
      = 4 * C ^ 3 - 3 * C := by rw [← hexp, hcos3, hC, hCid]
  
  have hCbound : 0 < C ∧ C < 1 := by
    have h1 : (0:ℝ) < 2 * f ^ 2 := by positivity
    constructor
    · apply div_pos _ h1; nlinarith
    · rw [div_lt_one h1]; nlinarith [mul_pos he he]
  have harccos : Real.cos (Real.arccos C) = C :=
    Real.cos_arccos (by linarith [hCbound.1]) (le_of_lt hCbound.2)
  
  have halpha_mem : modelAlpha e f ∈ Set.Icc 0 Real.pi := by
    constructor
    · unfold modelAlpha; have := Real.pi_pos; nlinarith
    · unfold modelAlpha; have := Real.pi_pos; linarith
  have harc_mem : Real.arccos C ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  
  have h3alpha : 3 * modelAlpha e f ∈ Set.Icc 0 Real.pi := by
    rw [h3a]
    refine ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have h3arc : 3 * Real.arccos C ∈ Set.Icc 0 Real.pi := by
    constructor
    · have := Real.arccos_nonneg C; linarith
    · 
      have hhalf : (1:ℝ) / 2 ≤ C := by
        rw [hC, le_div_iff₀ (by positivity : (0:ℝ) < 2 * f ^ 2)]
        nlinarith
      have hmono : Real.arccos C ≤ Real.arccos (1/2 : ℝ) :=
        Real.arccos_le_arccos hhalf
      have : Real.arccos (1/2 : ℝ) = Real.pi / 3 := by
        rw [show (1/2 : ℝ) = Real.cos (Real.pi / 3) by rw [Real.cos_pi_div_three]]
        exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
      rw [this] at hmono; linarith
  have hcos3arc : Real.cos (3 * Real.arccos C) = 4 * C ^ 3 - 3 * C := by
    rw [Real.cos_three_mul, harccos]
  have heq3 : 3 * modelAlpha e f = 3 * Real.arccos C :=
    Real.injOn_cos h3alpha h3arc (by rw [hexp, hkey, hcos3arc])
  have : modelAlpha e f = Real.arccos C := by linarith
  rw [this, harccos]

noncomputable def escapeV (e f : ℝ) : ℝ × ℝ :=
  (baseLen e f / (2 * f) + f ^ 2, height e f / f)

theorem escapeV_eq_c_smul_u {e f : ℝ} (he : 0 < e) (hef : e < f) :
    (escapeV e f).1 = f ^ 2 * (baseLen e f / (2 * f ^ 3)) + f ^ 2 ∧
    (escapeV e f).2 = f ^ 2 * ((f ^ 2 - e ^ 2) / (2 * f ^ 3) * Real.sqrt (Dr e f)) := by
  have hf : 0 < f := lt_trans he hef
  have hf0 : (f : ℝ) ≠ 0 := ne_of_gt hf
  constructor
  · unfold escapeV; field_simp
  · unfold escapeV height; field_simp

theorem right_side_margin_pos {e f : ℝ} (he : 1 ≤ e) (hef : e < f) (hf2 : 2 ≤ f) :
    0 < baseLen e f * (f - 1) - f ^ 3 := by
  have hf1 : (1:ℝ) < f := lt_of_le_of_lt he hef
  have hf : (0:ℝ) < f := by linarith
  
  have hmono : 3 * f ^ 2 - 1 ≤ baseLen e f := by
    unfold baseLen Nq
    nlinarith [mul_pos (sub_pos.mpr hef) (sub_pos.mpr hef), sq_nonneg (e - 1), sq_nonneg (e + 1),
      mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr he)]
  have hbase : 0 < (3 * f ^ 2 - 1) * (f - 1) - f ^ 3 := by
    nlinarith [sq_nonneg (f - 2), mul_nonneg (mul_nonneg (sub_nonneg.mpr hf2) (sub_nonneg.mpr hf2))
      (sub_nonneg.mpr hf2), sub_nonneg.mpr hf2]
  nlinarith [hmono, sub_pos.mpr hf1]

theorem det_left {e f : ℝ} (he : 0 < e) (hef : e < f) :
    det3 0 0 (escapeV e f).1 (escapeV e f).2 (baseLen e f / 2) (height e f)
      = f ^ 2 * height e f := by
  have hf : 0 < f := lt_trans he hef
  have hf0 : (f : ℝ) ≠ 0 := ne_of_gt hf
  unfold det3 escapeV
  field_simp
  ring

theorem det_bottom (e f : ℝ) :
    det3 0 0 (baseLen e f) 0 (escapeV e f).1 (escapeV e f).2
      = baseLen e f * height e f / f := by
  unfold det3 escapeV
  ring

theorem det_right {e f : ℝ} (he : 0 < e) (hef : e < f) :
    2 * f ^ 2 * det3 (escapeV e f).1 (escapeV e f).2 (baseLen e f) 0
        (baseLen e f / 2) (height e f)
      = 2 * f * height e f * (baseLen e f * (f - 1) - f ^ 3) := by
  have hf : 0 < f := lt_trans he hef
  have hf0 : (f : ℝ) ≠ 0 := ne_of_gt hf
  unfold det3 escapeV
  field_simp
  ring

theorem escapeV_mem_interior {e f : ℝ} (he : 1 ≤ e) (hef : e < f) (hf2 : 2 ≤ f) :
    mkPt (escapeV e f).1 (escapeV e f).2 ∈ interior (baseBetaTarget e f (by linarith) hef).carrier
    := by
  have he0 : (0:ℝ) < e := by linarith
  have hf : (0:ℝ) < f := lt_trans he0 hef
  have hH := height_pos he0 hef
  have hL := baseLen_pos he0 hef
  refine Erdos634.ChordChartPlanar.mem_interior_carrier_of_dets_pos
    (target_det_pos he0 hef) ?_ ?_ ?_
  · 
    have hm := right_side_margin_pos he hef hf2
    have hd := det_right he0 hef
    nlinarith [hd, hm, hH, hf, mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hf) hH,
      mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) hf) hH]
  · rw [det_left he0 hef]; positivity
  · rw [det_bottom e f]; positivity

theorem escapeV_mem_interior_of_target {N : ℕ} (D : Dissection N) {e f : ℝ}
    (he : 1 ≤ e) (hef : e < f) (hf2 : 2 ≤ f)
    (htgt : D.target = baseBetaTarget e f (by linarith) hef) :
    mkPt (escapeV e f).1 (escapeV e f).2 ∈ interior D.target.carrier := by
  rw [htgt]; exact escapeV_mem_interior he hef hf2

noncomputable def sideA (e f : ℝ) : ℝ × ℝ := (baseLen e f / (2 * f), height e f / f)

theorem escapeV_eq_A_shift (e f : ℝ) :
    (escapeV e f).1 = (sideA e f).1 + f ^ 2 ∧ (escapeV e f).2 = (sideA e f).2 := by
  unfold escapeV sideA; exact ⟨rfl, rfl⟩

theorem leftFunctional_carrier {e f : ℝ} (he : 0 < e) (hef : e < f) :
    ∀ q : Plane, q ∈ (baseBetaTarget e f he hef).carrier →
      0 ≤ q 0 * height e f - baseLen e f / 2 * q 1 := by
  have hH := height_pos he hef
  have hL := baseLen_pos he hef
  have hconv : Convex ℝ {q : Plane | 0 ≤ q 0 * height e f - baseLen e f / 2 * q 1} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    have hx0 : (a • x + b • y) 0 = a * x 0 + b * y 0 := by simp
    have hx1 : (a • x + b • y) 1 = a * x 1 + b * y 1 := by simp
    rw [hx0, hx1]
    nlinarith [mul_nonneg ha hx, mul_nonneg hb hy]
  have hsub : (baseBetaTarget e f he hef).carrier
      ⊆ {q : Plane | 0 ≤ q 0 * height e f - baseLen e f / 2 * q 1} := by
    refine convexHull_min ?_ hconv
    rintro _ ⟨k, rfl⟩
    fin_cases k <;>
      simp [baseBetaTarget, mkTri_pts, mkPt_zero, mkPt_one] <;> nlinarith
  exact fun q hq => hsub hq

theorem sideA_not_mem_interior {e f : ℝ} (he : 0 < e) (hef : e < f) :
    mkPt (sideA e f).1 (sideA e f).2 ∉ interior (baseBetaTarget e f he hef).carrier := by
  have hf : (0:ℝ) < f := lt_trans he hef
  have hH := height_pos he hef
  have hL := baseLen_pos he hef
  intro hmem
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hmem
  
  set q : Plane := mkPt ((sideA e f).1 - r / 2) (sideA e f).2 with hq
  have hdist : dist q (mkPt (sideA e f).1 (sideA e f).2) = r / 2 := by
    have := dist_sq_mkPt ((sideA e f).1 - r / 2) (sideA e f).2 (sideA e f).1 (sideA e f).2
    have hnn : 0 ≤ dist q (mkPt (sideA e f).1 (sideA e f).2) := dist_nonneg
    nlinarith [this, hnn, hr]
  have hin : q ∈ (baseBetaTarget e f he hef).carrier :=
    interior_subset (hball (Metric.mem_ball.mpr (by rw [hdist]; linarith)))
  have hg := leftFunctional_carrier he hef q hin
  rw [hq] at hg
  simp only [mkPt_zero, mkPt_one] at hg
  have hzero : (sideA e f).1 * height e f - baseLen e f / 2 * (sideA e f).2 = 0 := by
    unfold sideA
    field_simp
    ring
  nlinarith [hg, hzero, hr, hH]

end Erdos634.BaseBetaTargetCoord
end PackMod_32_06

section PackMod_32_07
namespace Erdos634.Geometry.CaseA.LemmaK1

open Erdos634.Geometry Complex Erdos634.Geometry.CaseA.LemmaV Erdos634.LemmaKStar

theorem exists_sigma {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k.Coprime (4 * n)) :
    ∃ σ : Kf n →ₐ[ℚ] ℂ,
      σ (IntermediateField.AdjoinSimple.gen ℚ (zeta n)) = zeta n ^ k := by
  have hζ := zeta_prim hn
  have hint : IsIntegral ℚ (zeta n) := (hζ.isIntegral (by omega)).tower_top
  have hroot : zeta n ^ k ∈ (minpoly ℚ (zeta n)).aroots ℂ := by
    rw [Polynomial.mem_aroots]
    refine ⟨minpoly.ne_zero hint, ?_⟩
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ (by omega)]
    have h := (Polynomial.isRoot_cyclotomic_iff_charZero (R := ℂ) (by omega : 0 < 4 * n)).mpr
      (hζ.pow_of_coprime k hk)
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
    exact h
  exact ⟨(IntermediateField.algHomAdjoinIntegralEquiv ℚ hint).symm ⟨_, hroot⟩,
    IntermediateField.algHomAdjoinIntegralEquiv_symm_apply_gen ℚ hint _⟩

noncomputable def eS (n j : ℕ) : Kf n :=
  let g := IntermediateField.AdjoinSimple.gen ℚ (zeta n)
  g ^ (3 * n) * g ^ (4 * n - 2 * j) * (g ^ (4 * j) - 1)

theorem coe_eS {n : ℕ} (hn : 0 < n) {j : ℕ} (hj : 2 * j ≤ 4 * n) :
    ((eS n j : Kf n) : ℂ) = ((2 * Real.sin ((j : ℝ) * Real.pi / n) : ℝ) : ℂ) := by
  rw [two_sin_eq hn hj, eS]
  simp

theorem conj_core {n : ℕ} (hn : 0 < n) (k : ℕ) {j : ℕ} (hj : 2 * j ≤ 4 * n) :
    (zeta n ^ k) ^ (4 * n - 2 * j) * ((zeta n ^ k) ^ (4 * j) - 1)
      = I * ((2 * Real.sin (((j * k : ℕ) : ℝ) * Real.pi / n) : ℝ) : ℂ) := by
  set θ : ℝ := ((j * k : ℕ) : ℝ) * Real.pi / n
  have hE : (zeta n ^ k) ^ (2 * j) = Complex.exp ((θ : ℂ) * I) := by
    rw [← pow_mul, show k * (2 * j) = 2 * (j * k) by ring, zeta_pow_two_mul hn]
  have h1 : (zeta n ^ k) ^ (4 * n - 2 * j) * (zeta n ^ k) ^ (2 * j) = 1 := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← mul_add, Nat.sub_add_cancel hj, pow_mul',
      (zeta_prim hn).pow_eq_one, one_pow]
  rw [hE] at h1
  have h4 : (zeta n ^ k) ^ (4 * j) = Complex.exp ((θ : ℂ) * I) ^ 2 := by
    rw [← hE, ← pow_mul]; ring_nf
  have h2 : Complex.exp (-(θ : ℂ) * I) * Complex.exp ((θ : ℂ) * I) = 1 := by
    rw [← Complex.exp_add]; simp
  have hW : (zeta n ^ k) ^ (4 * n - 2 * j) = Complex.exp (-(θ : ℂ) * I) :=
    mul_right_cancel₀ (Complex.exp_ne_zero _) (h1.trans h2.symm)
  rw [h4, hW]
  push_cast
  rw [Complex.sin]
  have hI : I * I = -1 := Complex.I_mul_I
  linear_combination (Complex.exp ((θ : ℂ) * I)) * h2
    + (-(Complex.exp (-(θ : ℂ) * I)) + Complex.exp ((θ : ℂ) * I)) * hI

theorem sigma_eS {n : ℕ} (hn : 0 < n) {k : ℕ} (σ : Kf n →ₐ[ℚ] ℂ)
    (hσ : σ (IntermediateField.AdjoinSimple.gen ℚ (zeta n)) = zeta n ^ k) {j : ℕ}
    (hj : 2 * j ≤ 4 * n) :
    σ (eS n j) = ((zeta n ^ k) ^ (3 * n) * I)
      * ((2 * Real.sin (((j * k : ℕ) : ℝ) * Real.pi / n) : ℝ) : ℂ) := by
  simp only [eS, map_mul, map_pow, map_sub, map_one, hσ]
  rw [mul_assoc, conj_core hn k hj]; ring

def Ψ {R : Type*} [CommRing R] (N : ℕ) (c : Fin 3 → ℕ) (s t : Fin 3 → R) : R :=
  (N : R) * s 0 * s 1 * s 2 * t 0 - (∑ k, (c k : R) * s k) ^ 2 * t 1 * t 2

theorem Ψ_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (N : ℕ) (c : Fin 3 → ℕ)
    (s t : Fin 3 → R) : f (Ψ N c s t) = Ψ N c (fun i => f (s i)) (fun i => f (t i)) := by
  simp [Ψ, map_sub, map_mul, map_pow, map_sum, map_natCast]

theorem Ψ_smul {R : Type*} [CommRing R] (N : ℕ) (c : Fin 3 → ℕ) (u : R) (s t : Fin 3 → R) :
    Ψ N c (fun i => u * s i) (fun i => u * t i) = u ^ 4 * Ψ N c s t := by
  simp only [Ψ, Fin.sum_univ_three]; ring

theorem conj_star {n : ℕ} (hn : 0 < n) {N : ℕ} (c a b : Fin 3 → ℕ) (ha : ∀ i, a i < n)
    (hb : ∀ i, b i < n)
    (h : (N : ℝ) * Real.sin (a 0 * Real.pi / n) * Real.sin (a 1 * Real.pi / n) *
        Real.sin (a 2 * Real.pi / n) * Real.sin (b 0 * Real.pi / n)
      = (∑ k, (c k : ℝ) * Real.sin (a k * Real.pi / n)) ^ 2 *
        Real.sin (b 1 * Real.pi / n) * Real.sin (b 2 * Real.pi / n))
    {k : ℕ} (hk : k.Coprime (4 * n)) :
    Ψ N c (fun i => 2 * Real.sin (((a i * k : ℕ) : ℝ) * Real.pi / n))
      (fun i => 2 * Real.sin (((b i * k : ℕ) : ℝ) * Real.pi / n)) = 0 := by
  obtain ⟨σ, hσ⟩ := exists_sigma hn hk
  have hle : ∀ {j : ℕ}, j < n → 2 * j ≤ 4 * n := fun h => by omega
  
  have hR : Ψ N c (fun i => 2 * Real.sin ((a i : ℝ) * Real.pi / n))
      (fun i => 2 * Real.sin ((b i : ℝ) * Real.pi / n)) = 0 := by
    simp only [Ψ, Fin.sum_univ_three] at h ⊢
    linear_combination 16 * h
  
  have hK : Ψ N c (fun i => eS n (a i)) (fun i => eS n (b i)) = 0 := by
    apply (algebraMap (Kf n) ℂ).injective
    rw [Ψ_map, map_zero]
    have e1 : (fun i => algebraMap (Kf n) ℂ (eS n (a i)))
        = fun i => Complex.ofRealHom (2 * Real.sin ((a i : ℝ) * Real.pi / n)) := by
      funext i; exact coe_eS hn (hle (ha i))
    have e2 : (fun i => algebraMap (Kf n) ℂ (eS n (b i)))
        = fun i => Complex.ofRealHom (2 * Real.sin ((b i : ℝ) * Real.pi / n)) := by
      funext i; exact coe_eS hn (hle (hb i))
    have hm := Ψ_map Complex.ofRealHom N c (fun i => 2 * Real.sin ((a i : ℝ) * Real.pi / n))
      (fun i => 2 * Real.sin ((b i : ℝ) * Real.pi / n))
    rw [e1, e2, ← hm, hR, map_zero]
  have hC := congrArg σ.toRingHom hK
  rw [Ψ_map, map_zero] at hC
  have e3 : (fun i => σ.toRingHom (eS n (a i))) = fun i => ((zeta n ^ k) ^ (3 * n) * I) *
      Complex.ofRealHom (2 * Real.sin (((a i * k : ℕ) : ℝ) * Real.pi / n)) := by
    funext i; exact sigma_eS hn σ hσ (hle (ha i))
  have e4 : (fun i => σ.toRingHom (eS n (b i))) = fun i => ((zeta n ^ k) ^ (3 * n) * I) *
      Complex.ofRealHom (2 * Real.sin (((b i * k : ℕ) : ℝ) * Real.pi / n)) := by
    funext i; exact sigma_eS hn σ hσ (hle (hb i))
  have hm := Ψ_map Complex.ofRealHom N c
    (fun i => 2 * Real.sin (((a i * k : ℕ) : ℝ) * Real.pi / n))
    (fun i => 2 * Real.sin (((b i * k : ℕ) : ℝ) * Real.pi / n))
  rw [e3, e4, Ψ_smul, ← hm] at hC
  have hc : ((zeta n ^ k) ^ (3 * n) * I) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (Complex.exp_ne_zero _))) Complex.I_ne_zero
  have := (mul_eq_zero.mp hC).resolve_left (pow_ne_zero _ hc)
  exact Complex.ofReal_eq_zero.mp this

theorem two_sin_sign {n : ℕ} (hn : 0 < n) (m : ℤ) :
    2 * Real.sin ((m : ℝ) * Real.pi / n)
      = (-1 : ℝ) ^ ⌊((m : ℚ) / n)⌋ * (2 * Real.sin (((Int.fract ((m : ℚ) / n) : ℚ) : ℝ) * Real.pi)) := by
  have hq := Int.fract_add_floor ((m : ℚ) / n)
  have hr : (m : ℝ) / n = ((Int.fract ((m : ℚ) / n) : ℚ) : ℝ) + ((⌊((m : ℚ) / n)⌋ : ℤ) : ℝ) := by
    have := congrArg (fun q : ℚ => (q : ℝ)) hq
    simp only [Rat.cast_add, Rat.cast_intCast, Rat.cast_div, Rat.cast_natCast] at this
    exact this.symm
  have : (m : ℝ) * Real.pi / n = ((Int.fract ((m : ℚ) / n) : ℚ) : ℝ) * Real.pi
      + ((⌊((m : ℚ) / n)⌋ : ℤ) : ℝ) * Real.pi := by
    rw [mul_div_right_comm, hr]; ring
  rw [this, Real.sin_add_int_mul_pi]; ring

theorem sin_fract_pos {q : ℚ} (h : Int.fract q ≠ 0) :
    0 < 2 * Real.sin (((Int.fract q : ℚ) : ℝ) * Real.pi) := by
  have h0 : (0 : ℝ) < ((Int.fract q : ℚ) : ℝ) := by
    exact_mod_cast lt_of_le_of_ne (Int.fract_nonneg q) (Ne.symm h)
  have h1 : ((Int.fract q : ℚ) : ℝ) < 1 := by exact_mod_cast Int.fract_lt_one q
  have := Real.sin_pos_of_pos_of_lt_pi (mul_pos h0 Real.pi_pos) (by nlinarith [Real.pi_pos])
  linarith

variable {n : ℕ} {a : Fin 3 → ℕ}

theorem yv_congr {k k' : ℤ} (h : (n : ℤ) ∣ k' - k) (hn : 0 < n) (i : Fin 3) :
    yv n a k' i = yv n a k i := by
  obtain ⟨t, ht⟩ := h
  unfold yv
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have : (((k' * (a i : ℤ) : ℤ) : ℚ) / n) = (((k * (a i : ℤ) : ℤ) : ℚ) / n) + ((t * a i : ℤ) : ℚ) := by
    have hk' : k' = k + n * t := by linarith
    rw [hk']; push_cast; field_simp
  rw [this, Int.fract_add_intCast]

theorem floor_sum (hsum : ∑ i, a i = n) (hn : 0 < n) (k : ℤ) :
    ((∑ i, ⌊(((k * (a i : ℤ) : ℤ) : ℚ) / n)⌋ : ℤ) : ℚ) = k - sT n a k := by
  have h := sum_raw hsum hn k
  unfold sT yv
  have e : ∀ i, ((⌊(((k * (a i : ℤ) : ℤ) : ℚ) / n)⌋ : ℤ) : ℚ)
      = (((k * (a i : ℤ) : ℤ) : ℚ) / n) - Int.fract ((((k * (a i : ℤ) : ℤ) : ℚ) / n)) :=
    fun i => (Int.self_sub_fract _).symm
  rw [Int.cast_sum, Finset.sum_congr rfl (fun i _ => e i), Finset.sum_sub_distrib, h]

theorem exists_lift (hn : 0 < n) {k : ℤ} (hk : Int.gcd k n = 1) :
    ∃ k' : ℕ, k'.Coprime (4 * n) ∧ (n : ℤ) ∣ (k' : ℤ) - k := by
  classical
  set k0 : ℤ := k + 2 * n * (|k| + 1) + (if Even k then (n : ℤ) else 0) with hk0
  have hn1 : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hpos : 0 ≤ k0 := by
    have habs := neg_abs_le k
    have : (0 : ℤ) ≤ (if Even k then (n : ℤ) else 0) := by split_ifs <;> omega
    nlinarith [abs_nonneg k, neg_abs_le k, mul_nonneg (sub_nonneg.mpr hn1) (abs_nonneg k)]
  have hodd : Odd k0 := by
    by_cases he : Even k
    · simp only [hk0, he, if_true]
      have hno : Odd (n : ℤ) := by
        rcases Int.even_or_odd (n : ℤ) with h | h
        · exfalso
          have h2k : (2 : ℤ) ∣ k := he.two_dvd
          have h2n : (2 : ℤ) ∣ (n : ℤ) := h.two_dvd
          have := Int.dvd_gcd h2k h2n
          rw [hk] at this; norm_num at this
        · exact h
      have : Even (k + 2 * n * (|k| + 1)) := he.add (by exact ⟨n * (|k| + 1), by ring⟩)
      exact this.add_odd hno
    · simp only [hk0, he, if_false, add_zero]
      rw [Int.not_even_iff_odd] at he
      exact he.add_even ⟨n * (|k| + 1), by ring⟩
  refine ⟨k0.toNat, ?_, ?_⟩
  · have hc : ((k0.toNat : ℕ) : ℤ) = k0 := Int.toNat_of_nonneg hpos
    have hoddN : Odd k0.toNat := by rw [← Int.odd_coe_nat, hc]; exact hodd
    have h4 : k0.toNat.Coprime 4 := by
      have : k0.toNat.Coprime 2 := Nat.coprime_two_right.mpr hoddN
      simpa using Nat.Coprime.pow_right 2 this
    have hcn : k0.toNat.Coprime n := by
      rw [← Nat.isCoprime_iff_coprime, hc]
      have hcop : IsCoprime k (n : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr hk
      have := hcop.add_mul_left_left (2 * (|k| + 1) + (if Even k then 1 else 0))
      convert this using 1
      rw [hk0]; split_ifs <;> ring
    exact Nat.Coprime.mul_right h4 hcn
  · rw [Int.toNat_of_nonneg hpos, hk0]
    refine ⟨2 * (|k| + 1) + (if Even k then 1 else 0), ?_⟩
    split_ifs <;> ring

theorem sT_eq_of_star {N : ℕ} (hN : N ≠ 0) (hn : 0 < n) (c b : Fin 3 → ℕ)
    (ha1 : ∀ i, 1 ≤ a i) (hsa : ∑ i, a i = n) (hb1 : ∀ i, 1 ≤ b i) (hsb : ∑ i, b i = n)
    (h : (N : ℝ) * Real.sin (a 0 * Real.pi / n) * Real.sin (a 1 * Real.pi / n) *
        Real.sin (a 2 * Real.pi / n) * Real.sin (b 0 * Real.pi / n)
      = (∑ k, (c k : ℝ) * Real.sin (a k * Real.pi / n)) ^ 2 *
        Real.sin (b 1 * Real.pi / n) * Real.sin (b 2 * Real.pi / n))
    {k : ℤ} (hk : Int.gcd k n = 1) : sT n a k = sT n b k := by
  obtain ⟨k', hk'c, hk'd⟩ := exists_lift hn hk
  have hΨ := conj_star hn c a b (fun i => a_lt hsa ha1 i) (fun i => a_lt hsb hb1 i) h hk'c
  
  have hcast : ∀ j : ℕ, (((j * k' : ℕ) : ℝ)) = (((k' : ℤ) * (j : ℤ) : ℤ) : ℝ) := by
    intro j; push_cast; ring
  set fa : Fin 3 → ℤ := fun i => ⌊((((k' : ℤ) * (a i : ℤ) : ℤ) : ℚ) / n)⌋
  set fb : Fin 3 → ℤ := fun i => ⌊((((k' : ℤ) * (b i : ℤ) : ℤ) : ℚ) / n)⌋
  set pa : Fin 3 → ℝ := fun i => 2 * Real.sin (((yv n a k i : ℚ) : ℝ) * Real.pi)
  set pb : Fin 3 → ℝ := fun i => 2 * Real.sin (((yv n b k i : ℚ) : ℝ) * Real.pi)
  have hSa : ∀ i, 2 * Real.sin ((((a i * k' : ℕ)) : ℝ) * Real.pi / n) = (-1 : ℝ) ^ fa i * pa i := by
    intro i
    rw [hcast, two_sin_sign hn]
    have h' := yv_congr (a := a) hk'd hn i
    unfold yv at h'
    rw [h']
    rfl
  have hSb : ∀ i, 2 * Real.sin ((((b i * k' : ℕ)) : ℝ) * Real.pi / n) = (-1 : ℝ) ^ fb i * pb i := by
    intro i
    rw [hcast, two_sin_sign hn]
    have h' := yv_congr (a := b) hk'd hn i
    unfold yv at h'
    rw [h']
    rfl
  have hpa : ∀ i, 0 < pa i := fun i => sin_fract_pos (yv_ne hsa ha1 hk i)
  have hpb : ∀ i, 0 < pb i := fun i => sin_fract_pos (yv_ne hsb hb1 hk i)
  unfold Ψ at hΨ
  simp only [hSa, hSb] at hΨ
  
  set Y := ∑ j, (c j : ℝ) * ((-1 : ℝ) ^ fa j * pa j)
  set sgn : ℝ := (-1 : ℝ) ^ (fa 0 + fa 1 + fa 2 + fb 0 + fb 1 + fb 2) with hsgn_def
  have hsgn : sgn * (pa 0 * pa 1 * pa 2 * pb 0 * pb 1 * pb 2) * N
      = (Y * ((-1 : ℝ) ^ fb 1 * pb 1) * ((-1 : ℝ) ^ fb 2 * pb 2)) ^ 2 := by
    have hz : ∀ x y : ℤ, (-1 : ℝ) ^ (x + y) = (-1 : ℝ) ^ x * (-1 : ℝ) ^ y :=
      fun x y => zpow_add₀ (by norm_num) x y
    rw [hsgn_def]
    simp only [hz]
    linear_combination ((-1 : ℝ) ^ fb 1 * pb 1 * ((-1 : ℝ) ^ fb 2 * pb 2)) * hΨ
  have hP : 0 < pa 0 * pa 1 * pa 2 * pb 0 * pb 1 * pb 2 * N := by
    have : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    have := hpa 0; have := hpa 1; have := hpa 2; have := hpb 0; have := hpb 1; have := hpb 2
    positivity
  have hsgn_nn : 0 ≤ sgn := by
    by_contra hneg; push Not at hneg
    have : sgn * (pa 0 * pa 1 * pa 2 * pb 0 * pb 1 * pb 2 * N) < 0 := mul_neg_of_neg_of_pos hneg hP
    nlinarith [sq_nonneg (Y * ((-1 : ℝ) ^ fb 1 * pb 1) * ((-1 : ℝ) ^ fb 2 * pb 2))]
  
  have hFa := floor_sum hsa hn (k' : ℤ)
  have hFb := floor_sum hsb hn (k' : ℤ)
  have hTa : sT n a (k' : ℤ) = sT n a k := by
    unfold sT; exact Finset.sum_congr rfl (fun i _ => yv_congr hk'd hn i)
  have hTb : sT n b (k' : ℤ) = sT n b k := by
    unfold sT; exact Finset.sum_congr rfl (fun i _ => yv_congr hk'd hn i)
  rw [hTa] at hFa; rw [hTb] at hFb
  rw [Fin.sum_univ_three] at hFa hFb
  rcases sT_12 hsa ha1 hk with h1 | h1 <;> rcases sT_12 hsb hb1 hk with h2 | h2
  · rw [h1, h2]
  · exfalso
    rw [h1] at hFa; rw [h2] at hFb
    have hA : fa 0 + fa 1 + fa 2 = (k' : ℤ) - 1 := by
      have t : ((fa 0 + fa 1 + fa 2 : ℤ) : ℚ) = ((k' : ℤ) : ℚ) - 1 := hFa
      apply Int.cast_injective (α := ℚ); rw [t]; push_cast; ring
    have hB : fb 0 + fb 1 + fb 2 = (k' : ℤ) - 2 := by
      have t : ((fb 0 + fb 1 + fb 2 : ℤ) : ℚ) = ((k' : ℤ) : ℚ) - 2 := hFb
      apply Int.cast_injective (α := ℚ); rw [t]; push_cast; ring
    have hodd : Odd (fa 0 + fa 1 + fa 2 + fb 0 + fb 1 + fb 2) :=
      ⟨(k' : ℤ) - 2, by linarith⟩
    have : sgn = -1 := hodd.neg_one_zpow
    linarith
  · exfalso
    rw [h1] at hFa; rw [h2] at hFb
    have hA : fa 0 + fa 1 + fa 2 = (k' : ℤ) - 2 := by
      have t : ((fa 0 + fa 1 + fa 2 : ℤ) : ℚ) = ((k' : ℤ) : ℚ) - 2 := hFa
      apply Int.cast_injective (α := ℚ); rw [t]; push_cast; ring
    have hB : fb 0 + fb 1 + fb 2 = (k' : ℤ) - 1 := by
      have t : ((fb 0 + fb 1 + fb 2 : ℤ) : ℚ) = ((k' : ℤ) : ℚ) - 1 := hFb
      apply Int.cast_injective (α := ℚ); rw [t]; push_cast; ring
    have hodd : Odd (fa 0 + fa 1 + fa 2 + fb 0 + fb 1 + fb 2) :=
      ⟨(k' : ℤ) - 2, by linarith⟩
    have : sgn = -1 := hodd.neg_one_zpow
    linarith
  · rw [h1, h2]

theorem lemmaK_K1 {N : ℕ} (D : CongruentDissection N) (hn : 0 < n) (a : Fin 3 → ℕ)
    (ha : ∀ i, D.model.angleAt i = a i * Real.pi / n) (f : Fin 3 → Fin 3 → ℕ)
    (hf : ∀ j, D.target.angleAt j = (uu a f j : ℕ) * Real.pi / n)
    {k : ℤ} (hk : Int.gcd k n = 1) : K1 n a f k := by
  obtain ⟨c, hc⟩ := star D
  have hN : N ≠ 0 := D.toDissection.pos.ne'
  have hA := fun i => nat_bounds hn (ha i) (angle_pos _ i) (angle_lt_pi _ i)
  have hB := fun j => nat_bounds hn (hf j) (angle_pos _ j) (angle_lt_pi _ j)
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have sum_of : ∀ (T : Tri) (b : Fin 3 → ℕ), (∀ i, T.angleAt i = b i * Real.pi / n) →
      ∑ i, b i = n := by
    intro T b hb
    have hs := T.angleAt_sum
    rw [hb 0, hb 1, hb 2] at hs
    have hnn : (n : ℝ) * (Real.pi / n) = Real.pi := by field_simp
    have key : (((b 0 + b 1 + b 2 : ℕ) : ℝ) - n) * (Real.pi / n) = 0 := by
      push_cast; linear_combination hs - hnn
    have hpn : Real.pi / n ≠ 0 := div_ne_zero Real.pi_ne_zero hn'
    have := sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right hpn)
    rw [Fin.sum_univ_three]; exact_mod_cast this
  have hsa := sum_of _ a ha
  have hsb := sum_of _ (uu a f) hf
  simp only [ha, hf] at hc
  exact sT_eq_of_star hN hn c (uu a f) (fun i => (hA i).1) hsa (fun j => (hB j).1) hsb hc hk

end Erdos634.Geometry.CaseA.LemmaK1
end PackMod_32_07

section PackMod_32_08
namespace Erdos634.RouteOneWallOnly

open Erdos634.Geometry

theorem serving_ne_two_pi_of_above (T : Tri) (V : Plane)
    (habove : ∀ q : Plane, q ∈ T.carrier → 0 ≤ (q - V) 1) :
    T.localAngle V ≠ 2 * Real.pi := by
  classical
  intro h2
  rw [Erdos634.Geometry.Tri.localAngle] at h2
  split at h2
  · rename_i hv
    have hle := EuclideanGeometry.angle_le_pi (T.pts (hv.choose + 1)) (T.pts hv.choose)
      (T.pts (hv.choose + 2))
    have hpi := Real.pi_pos
    rw [Erdos634.Geometry.cornerAngle] at h2
    rw [h2] at hle; linarith
  · split at h2
    · rename_i hpos
      obtain ⟨r, hr, hsub⟩ := T.ball_subset_of_pos hpos
      
      set q : Plane := V + (r / 2) • Erdos634.RouteOne.downVec with hq
      have hdist : dist q V = r / 2 := by
        rw [hq, dist_eq_norm, show V + (r / 2) • Erdos634.RouteOne.downVec - V
              = (r / 2) • Erdos634.RouteOne.downVec by abel,
          norm_smul, Erdos634.RouteOne.norm_downVec, mul_one, Real.norm_eq_abs,
          abs_of_pos (by linarith)]
      have hmem : q ∈ T.carrier := hsub (Metric.mem_ball.mpr (by rw [hdist]; linarith))
      have hy : (q - V) 1 = -(r / 2) := by
        rw [hq, show V + (r / 2) • Erdos634.RouteOne.downVec - V
              = (r / 2) • Erdos634.RouteOne.downVec by abel]
        simp only [PiLp.smul_apply, smul_eq_mul, Erdos634.RouteOne.downVec_one]
        ring
      have := habove q hmem
      rw [hy] at this
      linarith
    · split at h2
      · have := Real.pi_pos; linarith
      · have := Real.pi_pos; linarith

theorem abscissa_eq_coord_combo (T : Tri) (V q : Plane) :
    (q - V) 0 = ∑ j, T.basis.coord j q * ((T.pts j - V) 0) := by
  have hq : ∑ j, T.basis.coord j q • T.pts j = q := T.basis.linear_combination_coord_eq_self q
  have hs : ∑ j, T.basis.coord j q = 1 := T.basis.sum_coord_apply_eq_one q
  have hqy : q 0 = ∑ j, T.basis.coord j q * (T.pts j) 0 := by
    conv_lhs => rw [← hq]
    simp
  have key : ∑ j, T.basis.coord j q * ((T.pts j - V) 0)
      = (∑ j, T.basis.coord j q * (T.pts j) 0) - (∑ j, T.basis.coord j q) * (V 0) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => by simp only [PiLp.sub_apply]; ring)
  rw [key, hs, one_mul, ← hqy]
  simp only [PiLp.sub_apply]

theorem carrier_left_of_vertices (T : Tri) (V : Plane)
    (h : ∀ j, (T.pts j - V) 0 ≤ 0) : ∀ q : Plane, q ∈ T.carrier → (q - V) 0 ≤ 0 := by
  intro q hq
  have hnn : ∀ j, 0 ≤ T.basis.coord j q := by
    rw [Erdos634.Geometry.Tri.carrier_eq_nonneg_coord] at hq; exact hq
  rw [abscissa_eq_coord_combo T V q]
  exact Finset.sum_nonpos (fun j _ => mul_nonpos_of_nonneg_of_nonpos (hnn j) (h j))

theorem flank_from_wall_only {N : ℕ} (D : Dissection N) (V A : Plane) (j : Fin N) (mj : Fin 3)
    (hV : V ∈ interior D.target.carrier) (hAcar : A ∈ D.target.carrier)
    (hjseg : openSegment ℝ V A
      ⊆ openSegment ℝ ((D.tile j).pts (mj + 1)) ((D.tile j).pts (mj + 2)))
    (hAy : (A - V) 1 = 0) (hAx : (A - V) 0 < 0)
    (habovej : ∀ q : Plane, q ∈ (D.tile j).carrier → 0 ≤ (q - V) 1)
    (hjleft : ∀ q : Plane, q ∈ (D.tile j).carrier → (q - V) 0 ≤ 0)
    (hwall : ∃ ρ : ℝ, 0 < ρ ∧ ∀ k : Fin N,
      (∃ q : Plane, q ∈ (D.tile k).carrier ∧ 0 < (q - V) 0 ∧ 0 < (q - V) 1 ∧ dist q V < ρ) →
      ∀ q : Plane, q ∈ (D.tile k).carrier → 0 ≤ (q - V) 1) :
    ∃ (i : Fin N) (m : Fin 3), (D.tile i).pts m = V ∧
      ((((D.tile i).pts (m + 1) - V) 1 = 0 ∧ 0 < ((D.tile i).pts (m + 1) - V) 0) ∨
       (((D.tile i).pts (m + 2) - V) 1 = 0 ∧ 0 < ((D.tile i).pts (m + 2) - V) 0)) := by
  classical
  obtain ⟨ρ, hρ, hw⟩ := hwall
  obtain ⟨pick, g, hg, hx, hslope, hnear, hpos, hin⟩ :=
    Erdos634.RouteOneApproach.exists_approach_sequence D hV ρ hρ
  obtain ⟨i, hserve, hclose, -, n0, hn0⟩ :=
    Erdos634.RouteOne.pigeonhole_wall D V pick g hg hx hslope hnear hpos
  
  have habovei : ∀ q : Plane, q ∈ (D.tile i).carrier → 0 ≤ (q - V) 1 := by
    refine hw i ⟨pick n0, ?_, hx n0, hpos n0, hin n0⟩
    rw [← hn0]; exact hg n0
  
  have hij : i ≠ j := by
    obtain ⟨q, hq, hqx, -⟩ := hserve 1 one_pos
    intro h
    rw [h] at hq
    exact absurd (hjleft q hq) (not_le.mpr hqx)
  obtain ⟨m, hm, hflank⟩ :=
    Erdos634.RouteOne.route_one_flank_from_configuration D i j V A hij
      (Erdos634.RouteOne.serving_ne_zero D i hclose)
      (serving_ne_two_pi_of_above (D.tile i) V habovei)
      habovei habovej hserve mj hjseg hAy hAx hV hAcar
  exact ⟨i, m, hm, hflank⟩

theorem flank_from_wall_only_of_vertices {N : ℕ} (D : Dissection N) (V A : Plane) (j : Fin N)
    (mj : Fin 3)
    (hV : V ∈ interior D.target.carrier) (hAcar : A ∈ D.target.carrier)
    (hjseg : openSegment ℝ V A
      ⊆ openSegment ℝ ((D.tile j).pts (mj + 1)) ((D.tile j).pts (mj + 2)))
    (hAy : (A - V) 1 = 0) (hAx : (A - V) 0 < 0)
    (hvj : ∀ m : Fin 3, 0 ≤ ((D.tile j).pts m - V) 1)
    (hlj : ∀ m : Fin 3, ((D.tile j).pts m - V) 0 ≤ 0)
    (hwall : ∃ ρ : ℝ, 0 < ρ ∧ ∀ k : Fin N,
      (∃ q : Plane, q ∈ (D.tile k).carrier ∧ 0 < (q - V) 0 ∧ 0 < (q - V) 1 ∧ dist q V < ρ) →
      ∀ q : Plane, q ∈ (D.tile k).carrier → 0 ≤ (q - V) 1) :
    ∃ (i : Fin N) (m : Fin 3), (D.tile i).pts m = V ∧
      ((((D.tile i).pts (m + 1) - V) 1 = 0 ∧ 0 < ((D.tile i).pts (m + 1) - V) 0) ∨
       (((D.tile i).pts (m + 2) - V) 1 = 0 ∧ 0 < ((D.tile i).pts (m + 2) - V) 0)) := by
  exact flank_from_wall_only D V A j mj hV hAcar hjseg hAy hAx
    (Erdos634.RouteOne.carrier_above_of_vertices (D.tile j) V hvj)
    (carrier_left_of_vertices (D.tile j) V hlj) hwall

theorem alpha_tile_witness :
    ∃ (T : Tri) (V A : Plane) (m : Fin 3),
      openSegment ℝ V A ⊆ openSegment ℝ (T.pts (m + 1)) (T.pts (m + 2)) ∧
      (A - V) 1 = 0 ∧ (A - V) 0 < 0 ∧
      (∀ q : Plane, q ∈ T.carrier → 0 ≤ (q - V) 1) ∧
      (∀ q : Plane, q ∈ T.carrier → (q - V) 0 ≤ 0) := by
  have hdet : Erdos634.CertCoord.det3 0 0 (-1) 0 (-1) 1 ≠ 0 := by
    simp [Erdos634.CertCoord.det3]
  set T : Tri := Erdos634.CertCoord.mkTri 0 0 (-1) 0 (-1) 1 hdet with hT
  have h20 : (2 : Fin 3) + 1 = 0 := by decide
  have h21 : (2 : Fin 3) + 2 = 1 := by decide
  refine ⟨T, T.pts 0, T.pts 1, 2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h20, h21]
  · rw [hT]
    simp [Erdos634.CertCoord.mkTri_pts, Erdos634.CertCoord.mkPt_one]
  · rw [hT]
    simp [Erdos634.CertCoord.mkTri_pts, Erdos634.CertCoord.mkPt_zero]
  · 
    refine Erdos634.RouteOne.carrier_above_of_vertices T (T.pts 0) (fun k => ?_)
    fin_cases k <;>
      simp [hT, Erdos634.CertCoord.mkTri_pts, Erdos634.CertCoord.mkPt_one]
  · 
    refine carrier_left_of_vertices T (T.pts 0) (fun k => ?_)
    fin_cases k <;>
      simp [hT, Erdos634.CertCoord.mkTri_pts, Erdos634.CertCoord.mkPt_zero]

end Erdos634.RouteOneWallOnly
end PackMod_32_08

