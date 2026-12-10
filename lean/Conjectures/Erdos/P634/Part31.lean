import Mathlib
import Conjectures.Erdos.P634.Part03
import Conjectures.Erdos.P634.Part05
import Conjectures.Erdos.P634.Part19
import Conjectures.Erdos.P634.Part24
import Conjectures.Erdos.P634.Part30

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

section PackMod_31_01
namespace Erdos634.Geometry

theorem sum_over_fibers_const {ι κ : Type*} [DecidableEq κ] (s : Finset ι) (t : Finset κ)
    (f : ι → κ) (hmaps : ∀ x ∈ s, f x ∈ t) (g : ι → ℕ) (c : κ → ℕ)
    (hconst : ∀ x ∈ s, g x = c (f x)) :
    ∑ x ∈ s, g x = ∑ y ∈ t, c y * (s.filter (fun x => f x = y)).card := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to hmaps g]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have : ∀ x ∈ s.filter (fun x => f x = y), g x = c y := by
    intro x hx
    obtain ⟨hxs, hxy⟩ := Finset.mem_filter.mp hx
    rw [hconst x hxs, hxy]
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, Nat.mul_comm]

noncomputable def figureVec {N : ℕ} (D : Dissection N) (α β γ : ℝ) (v : Plane) : ℕ × ℕ × ℕ := by
  classical
  exact (({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card,
    ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card,
    ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card)

def censusLabels : Finset (ℕ × ℕ × ℕ) :=
  {(3, 0, 0), (0, 1, 0), (1, 1, 1), (3, 2, 0), (0, 1, 3), (2, 2, 2), (4, 3, 1), (6, 4, 0)}

theorem censusLabels_card : censusLabels.card = 8 := by decide

theorem figureVec_mem_censusLabels {N : ℕ} (D : CongruentDissection N) (α β γ : ℝ)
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
      cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) = β)
    {v : Plane} (hv : v ∈ cornerPts D.toDissection) :
    ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card,
      ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card,
      ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card) : ℕ × ℕ × ℕ)
      ∈ censusLabels := by
  classical
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨m, -, hm⟩ := Finset.mem_image.mp hj
  rcases cornerPts_trichotomy D.toDissection hv with hc | ⟨hfr, hnv⟩ | hint
  · obtain ⟨k, hk⟩ := hc
    subst hk
    rcases htarget k with h3 | hb
    · obtain ⟨ha, hb', hc', -⟩ := Erdos634.Geometry.Dissection.congruentDissection_apex_counts D
        α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0 hγdef hrel hirr hmα hmβ hmγ k h3
      simp [censusLabels, ha, hb', hc']
    · obtain ⟨ha, hb', hc', -⟩ :=
        Erdos634.Geometry.Dissection.congruentDissection_base_corner_counts D
        α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0 hγdef hrel hirr hmα hmβ hmγ k hb
      simp [censusLabels, ha, hb', hc']
  · rcases congruentDissection_boundary_figure_at_corner D α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0
      hγπ hγ0 hπ0 hγdef hrel hirr hmα hmβ hmγ hfr hnv j m hm with
      ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
    · simp [censusLabels, ha, hb, hc]
    · simp [censusLabels, ha, hb, hc]
  · rcases congruentDissection_interior_figure_at_corner D α β γ hαβ hαγ hαπ hα2π hα0 hβγ hβπ
      hβ2π hβ0 hγπ hγ2π hγ0 hπ2π hπ0 h2π0 hmα hmβ hmγ hγdef hrel hirr hint j m hm with
      ⟨-, hcase⟩ | ⟨-, hcase⟩
    · rcases hcase with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;> simp [censusLabels, ha, hb, hc]
    · rcases hcase with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ <;>
        simp [censusLabels, ha, hb, hc]

theorem model_corner_dist {N : ℕ} (D : CongruentDissection N) {α β γ : ℝ}
    (hmα : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hmβ : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hmγ : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ) :
    ∀ k l : Fin 3,
      cornerAngle (D.model.pts (k + 1)) (D.model.pts k) (D.model.pts (k + 2))
        = cornerAngle (D.model.pts (l + 1)) (D.model.pts l) (D.model.pts (l + 2)) → k = l := by
  have e0 : (0 : Fin 3) + 1 = 1 := rfl
  have e0' : (0 : Fin 3) + 2 = 2 := rfl
  have e1 : (1 : Fin 3) + 1 = 2 := rfl
  have e1' : (1 : Fin 3) + 2 = 0 := rfl
  have e2 : (2 : Fin 3) + 1 = 0 := rfl
  have e2' : (2 : Fin 3) + 2 = 1 := rfl
  have hall : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  intro k l h
  rcases hall k with rfl | rfl | rfl <;> rcases hall l with rfl | rfl | rfl <;>
    simp only [e0, e0', e1, e1', e2, e2', hmα, hmβ, hmγ] at h <;>
    first
      | rfl
      | exact absurd h hαβ
      | exact absurd h hαγ
      | exact absurd h hβγ
      | exact absurd h.symm hαβ
      | exact absurd h.symm hαγ
      | exact absurd h.symm hβγ

theorem census_alpha_sum {N : ℕ} (D : CongruentDissection N) (α β γ : ℝ)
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
    ∑ y ∈ censusLabels, y.1 *
        ((cornerPts D.toDissection).filter (fun v =>
          ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card,
            ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card,
            ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card) : ℕ × ℕ × ℕ) = y)).card
      = N := by
  classical
  rw [← sum_over_fibers_const (cornerPts D.toDissection) censusLabels _
    (fun v hv => figureVec_mem_censusLabels D α β γ hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0
      hγπ hγ2π hγ0 hπ2π hπ0 h2π0 hmα hmβ hmγ hγdef hrel hirr htarget hv)
    (fun v => ({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card)
    (fun y => y.1) (fun _ _ => rfl)]
  have hbal := congruentDissection_corner_balance D
    (model_corner_dist D hmα hmβ hmγ hαβ hαγ hβγ) 0
    (by rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, hmα]; exact hα0)
    (by rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, hmα]; exact hαπ)
    (by rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, hmα]; exact hα2π)
  rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, hmα] at hbal
  exact hbal

theorem target_corner_counts {N : ℕ} (D : CongruentDissection N) {α β : ℝ}
    (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    (htarget : ∀ k : Fin 3,
      cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) = 3 * α ∨
      cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) = β) :
    ({k | cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) = 3 * α}
      : Finset (Fin 3)).card = 1 := by
  classical
  have hne : β ≠ 3 * α := by
    intro h
    exact hirr ⟨1/9, by rw [h] at hrel; push_cast; linarith⟩
  have hnine : α ≠ (1/9 : ℝ) * Real.pi := by
    intro h; exact hirr ⟨1/9, by push_cast; exact h⟩
  have hsum := Erdos634.Geometry.cornerAngle_sum D.target
  have e0 : (0 : Fin 3) + 1 = 1 := rfl
  have e0' : (0 : Fin 3) + 2 = 2 := rfl
  have e1 : (1 : Fin 3) + 1 = 2 := rfl
  have e1' : (1 : Fin 3) + 2 = 0 := rfl
  have e2 : (2 : Fin 3) + 1 = 0 := rfl
  have e2' : (2 : Fin 3) + 2 = 1 := rfl
  have h0 := htarget 0
  have h1 := htarget 1
  have h2 := htarget 2
  simp only [e0, e0', e1, e1', e2, e2'] at h0 h1 h2
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    rw [h0, h1, h2] at hsum
  all_goals (
    first
      | (exfalso; apply hnine; linarith)
      | (rw [Finset.card_eq_one]
         refine ⟨0, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
         · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
           rw [e0, e0']; exact h0
         · intro k hk
           simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
           have hall : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
           rcases hall k with rfl | rfl | rfl
           · rfl
           · rw [e1, e1'] at hk; rw [h1] at hk; exact absurd hk hne
           · rw [e2, e2'] at hk; rw [h2] at hk; exact absurd hk hne)
      | (rw [Finset.card_eq_one]
         refine ⟨1, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
         · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
           rw [e1, e1']; exact h1
         · intro k hk
           simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
           have hall : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
           rcases hall k with rfl | rfl | rfl
           · rw [e0, e0'] at hk; rw [h0] at hk; exact absurd hk hne
           · rfl
           · rw [e2, e2'] at hk; rw [h2] at hk; exact absurd hk hne)
      | (rw [Finset.card_eq_one]
         refine ⟨2, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
         · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
           rw [e2, e2']; exact h2
         · intro k hk
           simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
           have hall : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
           rcases hall k with rfl | rfl | rfl
           · rw [e0, e0'] at hk; rw [h0] at hk; exact absurd hk hne
           · rw [e1, e1'] at hk; rw [h1] at hk; exact absurd hk hne
           · rfl))

theorem beta_free_is_apex {N : ℕ} (D : CongruentDissection N) (α β γ : ℝ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα2π : α ≠ 2 * Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ2π : β ≠ 2 * Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ2π : γ ≠ 2 * Real.pi) (hγ0 : γ ≠ 0)
    (hπ2π : Real.pi ≠ 2 * Real.pi) (hπ0 : Real.pi ≠ 0) (h2π0 : 2 * Real.pi ≠ 0)
    (hmα : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hmβ : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hmγ : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {v : Plane} (hv : v ∈ cornerPts D.toDissection)
    (hβcount : ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 0) :
    ∃ k : Fin 3, D.target.pts k = v ∧
      cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) ≠ β := by
  classical
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hv
  obtain ⟨m, -, hm⟩ := Finset.mem_image.mp hj
  rcases cornerPts_trichotomy D.toDissection hv with hc | ⟨hfr, hnv⟩ | hint
  · obtain ⟨k, hk⟩ := hc
    refine ⟨k, hk, ?_⟩
    intro hβcorner
    obtain ⟨-, hb, -, -⟩ := Erdos634.Geometry.Dissection.congruentDissection_base_corner_counts D
      α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0 hγdef hrel hirr hmα hmβ hmγ k hβcorner
    rw [hk] at hb
    omega
  · exfalso
    rcases congruentDissection_boundary_figure_at_corner D α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0
      hγπ hγ0 hπ0 hγdef hrel hirr hmα hmβ hmγ hfr hnv j m hm with
      ⟨-, hb, -⟩ | ⟨-, hb, -⟩ <;> omega
  · exfalso
    rcases congruentDissection_interior_figure_at_corner D α β γ hαβ hαγ hαπ hα2π hα0 hβγ hβπ
      hβ2π hβ0 hγπ hγ2π hγ0 hπ2π hπ0 h2π0 hmα hmβ hmγ hγdef hrel hirr hint j m hm with
      ⟨-, hcase⟩ | ⟨-, hcase⟩
    · rcases hcase with ⟨-, hb, -⟩ | ⟨-, hb, -⟩ <;> omega
    · rcases hcase with ⟨-, hb, -⟩ | ⟨-, hb, -⟩ | ⟨-, hb, -⟩ | ⟨-, hb, -⟩ <;> omega

theorem apex_fibre_card {N : ℕ} (D : CongruentDissection N) (α β γ : ℝ)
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
    ((cornerPts D.toDissection).filter (fun v =>
      ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card) : ℕ × ℕ × ℕ)
        = (3, 0, 0))).card = 1 := by
  classical
  obtain ⟨k₀, hk₀⟩ := Finset.card_eq_one.mp (target_corner_counts D hrel hirr htarget)
  have hmem₀ : cornerAngle (D.target.pts (k₀ + 1)) (D.target.pts k₀) (D.target.pts (k₀ + 2))
      = 3 * α := by
    have : k₀ ∈ ({k | cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2))
        = 3 * α} : Finset (Fin 3)) := by rw [hk₀]; exact Finset.mem_singleton_self k₀
    simpa using this
  obtain ⟨ha, hb, hc, -⟩ := Erdos634.Geometry.Dissection.congruentDissection_apex_counts D
    α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0 hγdef hrel hirr hmα hmβ hmγ k₀ hmem₀
  
  have hapexmem : D.target.pts k₀ ∈ cornerPts D.toDissection := by
    have hpos : 0 < ({i | (D.tile i).localAngle (D.target.pts k₀) = α} : Finset (Fin N)).card := by
      rw [ha]; norm_num
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    obtain ⟨m, hm⟩ := vertex_of_localAngle_corner (D.tile i) hi hα0 hαπ hα2π
    rw [← hm]; exact mem_cornerPts D.toDissection i m
  refine Finset.card_eq_one.mpr ⟨D.target.pts k₀, Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
  · simp only [Finset.mem_filter]
    exact ⟨hapexmem, by rw [ha, hb, hc]⟩
  · intro v hv
    obtain ⟨hvmem, hvlab⟩ := Finset.mem_filter.mp hv
    have hβ0' : ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card = 0 := by
      have := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) hvlab
      simpa using this
    obtain ⟨k, hk, hkne⟩ := beta_free_is_apex D α β γ hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0
      hγπ hγ2π hγ0 hπ2π hπ0 h2π0 hmα hmβ hmγ hγdef hrel hirr hvmem hβ0'
    have hk3 : cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2)) = 3 * α :=
      (htarget k).resolve_right hkne
    have : k ∈ ({k | cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2))
        = 3 * α} : Finset (Fin 3)) := by simpa using hk3
    rw [hk₀, Finset.mem_singleton] at this
    rw [← hk, this]

theorem base_fibre_card {N : ℕ} (D : CongruentDissection N) (α β γ : ℝ)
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
    ((cornerPts D.toDissection).filter (fun v =>
      ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card) : ℕ × ℕ × ℕ)
        = (0, 1, 0))).card = 2 := by
  classical
  have hne : β ≠ 3 * α := fun h => hirr ⟨1/9, by rw [h] at hrel; push_cast; linarith⟩
  
  have hsplit : ({k | cornerAngle (D.target.pts (k + 1)) (D.target.pts k)
      (D.target.pts (k + 2)) = β} : Finset (Fin 3)).card = 2 := by
    have hfil : ({k | cornerAngle (D.target.pts (k + 1)) (D.target.pts k)
        (D.target.pts (k + 2)) = β} : Finset (Fin 3))
        = Finset.univ.filter (fun k => ¬ (cornerAngle (D.target.pts (k + 1)) (D.target.pts k)
          (D.target.pts (k + 2)) = 3 * α)) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h h3; exact hne (h ▸ h3)
      · intro h; exact (htarget k).resolve_left h
    have hcard := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 3)))
      (p := fun k => cornerAngle (D.target.pts (k + 1)) (D.target.pts k)
        (D.target.pts (k + 2)) = 3 * α)
    rw [hfil]
    have h1 := target_corner_counts D hrel hirr htarget
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  
  have himg : ((cornerPts D.toDissection).filter (fun v =>
      ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card) : ℕ × ℕ × ℕ) = (0, 1, 0)))
      = ({k | cornerAngle (D.target.pts (k + 1)) (D.target.pts k)
          (D.target.pts (k + 2)) = β} : Finset (Fin 3)).image D.target.pts := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hvmem, hvlab⟩
      have hαc : ({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card = 0 := by
        have := congrArg (fun p : ℕ × ℕ × ℕ => p.1) hvlab; simpa using this
      have hγc : ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card = 0 := by
        have := congrArg (fun p : ℕ × ℕ × ℕ => p.2.2) hvlab; simpa using this
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hvmem
      obtain ⟨m, -, hm⟩ := Finset.mem_image.mp hj
      rcases cornerPts_trichotomy D.toDissection hvmem with hc | ⟨hfr, hnv⟩ | hint
      · obtain ⟨k, hk⟩ := hc
        refine ⟨k, ?_, hk⟩
        rcases htarget k with h3 | hb
        · exfalso
          obtain ⟨ha, -, -, -⟩ := Erdos634.Geometry.Dissection.congruentDissection_apex_counts D
            α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0 hγdef hrel hirr hmα hmβ hmγ k h3
          rw [hk] at ha; omega
        · exact hb
      · exfalso
        rcases congruentDissection_boundary_figure_at_corner D α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0
          hγπ hγ0 hπ0 hγdef hrel hirr hmα hmβ hmγ hfr hnv j m hm with
          ⟨ha, -, -⟩ | ⟨ha, -, -⟩ <;> omega
      · exfalso
        rcases congruentDissection_interior_figure_at_corner D α β γ hαβ hαγ hαπ hα2π hα0 hβγ hβπ
          hβ2π hβ0 hγπ hγ2π hγ0 hπ2π hπ0 h2π0 hmα hmβ hmγ hγdef hrel hirr hint j m hm with
          ⟨-, hcase⟩ | ⟨-, hcase⟩
        · rcases hcase with ⟨ha, -, -⟩ | ⟨ha, -, -⟩ <;> omega
        · rcases hcase with ⟨ha, -, hc⟩ | ⟨ha, -, hc⟩ | ⟨ha, -, hc⟩ | ⟨ha, -, hc⟩ <;> omega
    · rintro ⟨k, hkβ, rfl⟩
      obtain ⟨ha, hb, hc, -⟩ :=
        Erdos634.Geometry.Dissection.congruentDissection_base_corner_counts D
        α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0 hγdef hrel hirr hmα hmβ hmγ k
        (by simpa using hkβ)
      refine ⟨?_, by rw [ha, hb, hc]⟩
      have hpos : 0 < ({i | (D.tile i).localAngle (D.target.pts k) = β} : Finset (Fin N)).card := by
        rw [hb]; norm_num
      obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      obtain ⟨m', hm'⟩ := vertex_of_localAngle_corner (D.tile i) hi hβ0 hβπ hβ2π
      rw [← hm']; exact mem_cornerPts D.toDissection i m'
  rw [himg, Finset.card_image_of_injective _ D.target.indep.injective, hsplit]

theorem census_beta_sum {N : ℕ} (D : CongruentDissection N) (α β γ : ℝ)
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
    ∑ y ∈ censusLabels, y.2.1 *
        ((cornerPts D.toDissection).filter (fun v =>
          ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card,
            ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card,
            ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card) : ℕ × ℕ × ℕ) = y)).card
      = N := by
  classical
  rw [← sum_over_fibers_const (cornerPts D.toDissection) censusLabels _
    (fun v hv => figureVec_mem_censusLabels D α β γ hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0
      hγπ hγ2π hγ0 hπ2π hπ0 h2π0 hmα hmβ hmγ hγdef hrel hirr htarget hv)
    (fun v => ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card)
    (fun y => y.2.1) (fun _ _ => rfl)]
  have hbal := congruentDissection_corner_balance D
    (model_corner_dist D hmα hmβ hmγ hαβ hαγ hβγ) 1
    (by rw [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, hmβ]
        exact hβ0)
    (by rw [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, hmβ]
        exact hβπ)
    (by rw [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, hmβ]
        exact hβ2π)
  rw [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, hmβ] at hbal
  exact hbal

theorem census_gamma_sum {N : ℕ} (D : CongruentDissection N) (α β γ : ℝ)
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
    ∑ y ∈ censusLabels, y.2.2 *
        ((cornerPts D.toDissection).filter (fun v =>
          ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card,
            ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card,
            ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card) : ℕ × ℕ × ℕ) = y)).card
      = N := by
  classical
  rw [← sum_over_fibers_const (cornerPts D.toDissection) censusLabels _
    (fun v hv => figureVec_mem_censusLabels D α β γ hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0
      hγπ hγ2π hγ0 hπ2π hπ0 h2π0 hmα hmβ hmγ hγdef hrel hirr htarget hv)
    (fun v => ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card)
    (fun y => y.2.2) (fun _ _ => rfl)]
  have hbal := congruentDissection_corner_balance D
    (model_corner_dist D hmα hmβ hmγ hαβ hαγ hβγ) 2
    (by rw [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, hmγ]
        exact hγ0)
    (by rw [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, hmγ]
        exact hγπ)
    (by rw [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, hmγ]
        exact hγ2π)
  rw [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, hmγ] at hbal
  exact hbal

theorem congruentDissection_vertex_census {N : ℕ} (D : CongruentDissection N) (α β γ : ℝ)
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
        = (6, 4, 0))).card := by
  classical
  have ha := census_alpha_sum D α β γ hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0 hγπ hγ2π hγ0
    hπ2π hπ0 h2π0 hmα hmβ hmγ hγdef hrel hirr htarget
  have hb := census_beta_sum D α β γ hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0 hγπ hγ2π hγ0
    hπ2π hπ0 h2π0 hmα hmβ hmγ hγdef hrel hirr htarget
  have hg := census_gamma_sum D α β γ hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0 hγπ hγ2π hγ0
    hπ2π hπ0 h2π0 hmα hmβ hmγ hγdef hrel hirr htarget
  have hap := apex_fibre_card D α β γ hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0 hγπ hγ2π hγ0
    hπ2π hπ0 h2π0 hmα hmβ hmγ hγdef hrel hirr htarget
  have hba := base_fibre_card D α β γ hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0 hγπ hγ2π hγ0
    hπ2π hπ0 h2π0 hmα hmβ hmγ hγdef hrel hirr htarget
  simp only [censusLabels, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
    Finset.sum_singleton, Prod.mk.injEq] at ha hb hg ⊢
  simp only [Prod.mk.injEq] at hap hba
  norm_num at ha hb hg hap hba ⊢
  omega

theorem congruentDissection_climber_mandatory {N : ℕ} (D : CongruentDissection N) (α β γ : ℝ)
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
    1 ≤ ((cornerPts D.toDissection).filter (fun v =>
      ((({i | (D.tile i).localAngle v = α} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = β} : Finset (Fin N)).card,
        ({i | (D.tile i).localAngle v = γ} : Finset (Fin N)).card) : ℕ × ℕ × ℕ)
        = (0, 1, 3))).card := by
  have h := congruentDissection_vertex_census D α β γ hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0
    hγπ hγ2π hγ0 hπ2π hπ0 h2π0 hmα hmβ hmγ hγdef hrel hirr htarget
  omega

end Erdos634.Geometry
end PackMod_31_01

section PackMod_31_02
open scoped Classical

namespace Erdos634.Geometry

open Real

variable {N : ℕ}

noncomputable def Row2.tau (T : Tri) (x : Plane) : ℝ := T.basis.coord 1 x

theorem Row2.tau_A (T : Tri) : Row2.tau T (T.pts 0) = 0 :=
  T.basis.coord_apply_ne (show (1 : Fin 3) ≠ 0 by decide)

theorem Row2.tau_B (T : Tri) : Row2.tau T (T.pts 1) = 1 := T.basis.coord_apply_eq 1

theorem Row2.edge0_coord (T : Tri) {x : Plane} (hx : x ∈ T.edge 0) :
    T.basis.coord 2 x = 0 ∧ 0 ≤ T.basis.coord 0 x ∧ 0 ≤ Row2.tau T x ∧
      T.basis.coord 0 x + Row2.tau T x = 1 := by
  have h2 : T.basis.coord 2 x = 0 := T.coord_eq_zero_of_mem_edge 0 hx
  have hc := T.edge_subset_carrier 0 hx
  rw [T.carrier_eq_nonneg_coord] at hc
  have hs := T.basis.sum_coord_apply_eq_one x
  rw [Fin.sum_univ_three, h2] at hs
  exact ⟨h2, hc 0, hc 1, by unfold Row2.tau; linarith⟩

theorem Row2.tau_inj (T : Tri) {x y : Plane} (hx : x ∈ T.edge 0) (hy : y ∈ T.edge 0)
    (h : Row2.tau T x = Row2.tau T y) : x = y := by
  obtain ⟨hx2, -, -, hx1⟩ := Row2.edge0_coord T hx
  obtain ⟨hy2, -, -, hy1⟩ := Row2.edge0_coord T hy
  unfold Row2.tau at h hx1 hy1
  apply T.basis.ext_elem
  intro i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by fin_cases i <;> simp) with rfl | rfl | rfl
  · linarith
  · exact h
  · rw [hx2, hy2]

theorem Row2.tau_surj (T : Tri) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ∃ x ∈ T.edge 0, Row2.tau T x = s := by
  refine ⟨AffineMap.lineMap (T.pts 0) (T.pts 1) s, ?_, ?_⟩
  · show _ ∈ segment ℝ (T.pts 0) (T.pts (0 + 1))
    rw [segment_eq_image_lineMap]
    exact ⟨s, ⟨h0, h1⟩, rfl⟩
  · unfold Row2.tau
    rw [AffineMap.apply_lineMap]
    rw [show T.basis.coord 1 (T.pts 0) = 0 from Row2.tau_A T,
      show T.basis.coord 1 (T.pts 1) = 1 from Row2.tau_B T]
    simp [AffineMap.lineMap_apply]

theorem Row2.tau_image_segment (T : Tri) (X Y : Plane) :
    Row2.tau T '' segment ℝ X Y = Set.uIcc (Row2.tau T X) (Row2.tau T Y) := by
  rw [← segment_eq_uIcc]
  exact image_segment (f := T.basis.coord 1) (a := X) (b := Y)

theorem Row2.mem_seg_iff (T : Tri) {X Y z : Plane} (hseg : segment ℝ X Y ⊆ T.edge 0)
    (hz : z ∈ T.edge 0) :
    z ∈ segment ℝ X Y ↔ Row2.tau T z ∈ Set.uIcc (Row2.tau T X) (Row2.tau T Y) := by
  rw [← Row2.tau_image_segment]
  constructor
  · intro h; exact ⟨z, h, rfl⟩
  · rintro ⟨w, hw, hwz⟩
    rw [← Row2.tau_inj T (hseg hw) hz hwz]; exact hw

theorem Row2.sideEdge_sub (D : Dissection N) {j : Fin 3} {e : Fin N × Fin 3}
    (he : e ∈ D.sideEdges j) : D.eSet e ⊆ D.target.edge j := by
  unfold Dissection.sideEdges at he
  exact (Finset.mem_filter.mp he).2

noncomputable def Row2.lo (D : Dissection N) (e : Fin N × Fin 3) : ℝ :=
  Row2.tau D.target ((D.tile e.1).pts e.2) ⊓ Row2.tau D.target ((D.tile e.1).pts (e.2 + 1))

noncomputable def Row2.hi (D : Dissection N) (e : Fin N × Fin 3) : ℝ :=
  Row2.tau D.target ((D.tile e.1).pts e.2) ⊔ Row2.tau D.target ((D.tile e.1).pts (e.2 + 1))

theorem Row2.mem_eSet_iff (D : Dissection N) {e : Fin N × Fin 3} (he : e ∈ D.sideEdges 0)
    {z : Plane} (hz : z ∈ D.target.edge 0) :
    z ∈ D.eSet e ↔ Row2.lo D e ≤ Row2.tau D.target z ∧ Row2.tau D.target z ≤ Row2.hi D e := by
  have h := Row2.mem_seg_iff D.target (X := (D.tile e.1).pts e.2)
    (Y := (D.tile e.1).pts (e.2 + 1)) (Row2.sideEdge_sub D he) hz
  rw [Set.uIcc, Set.mem_Icc] at h
  exact h

theorem Row2.endpoints_mem (D : Dissection N) {e : Fin N × Fin 3} (he : e ∈ D.sideEdges 0) :
    (D.tile e.1).pts e.2 ∈ D.target.edge 0 ∧ (D.tile e.1).pts (e.2 + 1) ∈ D.target.edge 0 :=
  ⟨Row2.sideEdge_sub D he (left_mem_segment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))),
    Row2.sideEdge_sub D he (right_mem_segment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)))⟩

theorem Row2.lo_hi_bounds (D : Dissection N) {e : Fin N × Fin 3} (he : e ∈ D.sideEdges 0) :
    0 ≤ Row2.lo D e ∧ Row2.hi D e ≤ 1 := by
  obtain ⟨h1, h2⟩ := Row2.endpoints_mem D he
  obtain ⟨-, a0, a1, a2⟩ := Row2.edge0_coord D.target h1
  obtain ⟨-, b0, b1, b2⟩ := Row2.edge0_coord D.target h2
  exact ⟨le_inf a1 b1, sup_le (by linarith) (by linarith)⟩

theorem Row2.lo_lt_hi (D : Dissection N) {e : Fin N × Fin 3} (he : e ∈ D.sideEdges 0) :
    Row2.lo D e < Row2.hi D e := by
  obtain ⟨h1, h2⟩ := Row2.endpoints_mem D he
  have hne : Row2.tau D.target ((D.tile e.1).pts e.2)
      ≠ Row2.tau D.target ((D.tile e.1).pts (e.2 + 1)) := by
    intro h
    have := Row2.tau_inj D.target h1 h2 h
    have hsucc : ∀ i : Fin 3, i ≠ i + 1 := by decide
    exact hsucc e.2 ((D.tile e.1).indep.injective this)
  unfold Row2.lo Row2.hi
  rcases lt_or_gt_of_ne hne with h | h
  · rw [inf_of_le_left h.le, sup_of_le_right h.le]; exact h
  · rw [inf_of_le_right h.le, sup_of_le_left h.le]; exact h

theorem Row2.eq_inf_or_sup (a b : ℝ) : (a = a ⊓ b ∨ a = a ⊔ b) ∧ (b = a ⊓ b ∨ b = a ⊔ b) := by
  rcases le_total a b with h | h
  · exact ⟨Or.inl (inf_of_le_left h).symm, Or.inr (sup_of_le_right h).symm⟩
  · exact ⟨Or.inr (sup_of_le_left h).symm, Or.inl (inf_of_le_right h).symm⟩

theorem Row2.sideEdges_inter_subsingleton (D : Dissection N) (j : Fin 3) {e₁ e₂ : Fin N × Fin 3}
    (h₁ : e₁ ∈ D.sideEdges j) (h₂ : e₂ ∈ D.sideEdges j) (hne : e₁ ≠ e₂) :
    (D.eSet e₁ ∩ D.eSet e₂).Subsingleton := by
  obtain ⟨g, c, hg, hle, hj, hj1, hj2⟩ := exists_supporting D.target j
  have hS : {x ∈ D.target.carrier | g x = c} = D.target.edge j :=
    target_contact_side D.target g c hle hj hj1 hj2
  have hon : ∀ e ∈ D.sideEdges j, ∀ y ∈ (D.tile e.1).edge e.2, g y = c := by
    intro e he y hy
    have hy' : y ∈ {x ∈ D.target.carrier | g x = c} := by
      rw [hS]; exact Row2.sideEdge_sub D he hy
    exact hy'.2
  have hleT : ∀ e : Fin N × Fin 3, ∀ y ∈ (D.tile e.1).carrier, g y ≤ c :=
    fun e y hy => hle y (tile_subset_target D e.1 hy)
  exact D.sameside_edges_subsingleton g c hg hne (hleT e₁) (hleT e₂) (hon e₁ h₁) (hon e₂ h₂)

theorem Row2.interiors_disjoint (D : Dissection N) {e e' : Fin N × Fin 3}
    (he : e ∈ D.sideEdges 0) (he' : e' ∈ D.sideEdges 0) (hne : e ≠ e') {s : ℝ}
    (h1 : Row2.lo D e < s) (h2 : s < Row2.hi D e) (h3 : Row2.lo D e' < s) (h4 : s < Row2.hi D e') :
    False := by
  obtain ⟨hl0, hh1⟩ := Row2.lo_hi_bounds D he
  have hu : max (Row2.lo D e) (Row2.lo D e') < s := max_lt h1 h3
  have hm1 := le_max_left (Row2.lo D e) (Row2.lo D e')
  have hm2 := le_max_right (Row2.lo D e) (Row2.lo D e')
  obtain ⟨z1, hz1, hz1t⟩ := Row2.tau_surj D.target
    (s := (max (Row2.lo D e) (Row2.lo D e') + s) / 2) (by linarith) (by linarith)
  obtain ⟨z, hz, hzt⟩ := Row2.tau_surj D.target (s := s) (by linarith) (by linarith)
  have m1 : z1 ∈ D.eSet e := (Row2.mem_eSet_iff D he hz1).mpr ⟨by linarith, by linarith⟩
  have m1' : z1 ∈ D.eSet e' := (Row2.mem_eSet_iff D he' hz1).mpr ⟨by linarith, by linarith⟩
  have m2 : z ∈ D.eSet e := (Row2.mem_eSet_iff D he hz).mpr ⟨by linarith, by linarith⟩
  have m2' : z ∈ D.eSet e' := (Row2.mem_eSet_iff D he' hz).mpr ⟨by linarith, by linarith⟩
  have := Row2.sideEdges_inter_subsingleton D 0 he he' hne ⟨m1, m1'⟩ ⟨m2, m2'⟩
  rw [this] at hz1t
  linarith

theorem Row2.distinct_tiles (D : Dissection N) {e e' : Fin N × Fin 3}
    (he : e ∈ D.sideEdges 0) (he' : e' ∈ D.sideEdges 0) (hne : e ≠ e') : e.1 ≠ e'.1 := by
  intro h1
  have h2 : e.2 ≠ e'.2 := fun h2 => hne (Prod.ext h1 h2)
  have hcov : ∀ a b m : Fin 3, a ≠ b → m = a ∨ m = a + 1 ∨ m = b ∨ m = b + 1 := by decide
  have hall : ∀ m : Fin 3, (D.tile e.1).pts m ∈ D.target.edge 0 := by
    intro m
    obtain ⟨p1, p2⟩ := Row2.endpoints_mem D he
    obtain ⟨q1, q2⟩ := Row2.endpoints_mem D he'
    rw [← h1] at q1 q2
    rcases hcov e.2 e'.2 m h2 with rfl | rfl | rfl | rfl
    · exact p1
    · exact p2
    · exact q1
    · exact q2
  have hline : ∀ m, (D.tile e.1).pts m ∈ line[ℝ, D.target.pts 0, D.target.pts 1] := fun m =>
    (mem_segment_iff_wbtw.mp (hall m)).mem_affineSpan
  have hcol : Collinear ℝ (Set.range (D.tile e.1).pts) := by
    rw [(D.tile e.1).range_pts_eq' 0]
    refine (collinear_insert_insert_insert_of_mem_affineSpan_pair (hline (0 + 1)) (hline 0)
      (hline (0 + 2))).subset ?_
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    tauto
  exact (affineIndependent_iff_not_collinear.mp (D.tile e.1).indep) hcol

theorem Row2.gamma_endpoint (D : CongruentDissection N) {e : Fin N × Fin 3}
    (hl : D.eLen e ≠ D.model.oppLen 2) :
    ∃ k, (D.tile e.1).angleAt k = D.model.angleAt 2 ∧ (k = e.2 ∨ k = e.2 + 1) := by
  obtain ⟨σ, hσ⟩ := (D.tiles_congruent e.1).exists_perm
  refine ⟨σ.symm 2, by rw [(hσ _).1, Equiv.apply_symm_apply],
    Row2.fin3_ne_add_two _ _ fun h => hl ?_⟩
  rw [D.toDissection.eLen_eq_oppLen e, ← h, (hσ _).2, Equiv.apply_symm_apply]

theorem Row2.no_gamma_corner (D : CongruentDissection N) (t : Fin 3) (i : Fin N) (k : Fin 3)
    (hk : (D.tile i).angleAt k = D.model.angleAt 2) (hlt : D.target.angleAt t < D.model.angleAt 2) :
    (D.tile i).pts k ≠ D.target.pts t := by
  intro h
  have hloc : (D.tile i).localAngle (D.target.pts t) = D.model.angleAt 2 := by
    rw [← h, (D.tile i).localAngle_vertex k]; exact hk
  have hle : (D.tile i).localAngle (D.target.pts t) ≤ ∑ j, (D.tile j).localAngle (D.target.pts t) :=
    Finset.single_le_sum (fun j _ => (D.tile j).localAngle_nonneg _) (Finset.mem_univ i)
  rw [Row2.corner_sum D t, hloc] at hle
  linarith

theorem Row2.two_gamma (f : Fin N → ℝ) {θ0 θ1 θ2 : ℝ} (hnn : ∀ i, 0 ≤ f i)
    (hge : ∀ i, f i ≠ 0 → θ0 ≤ f i) (hsum : ∑ i, f i = π) (hθ : θ0 + θ1 + θ2 = π)
    (h12 : θ1 < θ2) {i1 i2 : Fin N} (hne : i1 ≠ i2) (h1 : f i1 = θ2) (h2 : f i2 = θ2) :
    2 * θ2 = π := by
  have hi2 : i2 ∈ Finset.univ.erase i1 := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  have hsplit : ∑ i, f i = f i1 + (f i2 + ∑ i ∈ (Finset.univ.erase i1).erase i2, f i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i1), ← Finset.add_sum_erase _ _ hi2]
  have hS0 : 0 ≤ ∑ i ∈ (Finset.univ.erase i1).erase i2, f i := Finset.sum_nonneg (fun i _ => hnn i)
  by_contra hne2
  have hSpos : ∑ i ∈ (Finset.univ.erase i1).erase i2, f i ≠ 0 := by
    intro h; apply hne2; rw [hsplit, h1, h2, h] at hsum; linarith
  obtain ⟨i3, hi3, hf3⟩ := Finset.exists_ne_zero_of_sum_ne_zero hSpos
  have h3 : f i3 ≤ ∑ i ∈ (Finset.univ.erase i1).erase i2, f i :=
    Finset.single_le_sum (fun i _ => hnn i) hi3
  have := hge i3 hf3
  rw [hsplit, h1, h2] at hsum
  linarith

theorem Row2.lemmaR (D : CongruentDissection N)
    (hang : ∀ k, D.target.angleAt k = D.model.angleAt k)
    (h01 : D.model.angleAt 0 < D.model.angleAt 1) (h12 : D.model.angleAt 1 < D.model.angleAt 2)
    (hnoc : ∀ e ∈ D.sideEdges 0, D.eLen e ≠ D.model.oppLen 2) :
    2 * D.model.angleAt 2 = π := by
  classical
  have A_mem : D.target.pts 0 ∈ D.target.edge 0 := left_mem_segment ℝ _ _
  have B_mem : D.target.pts 1 ∈ D.target.edge 0 := right_mem_segment ℝ _ _
  have hnA : ∀ i k, (D.tile i).angleAt k = D.model.angleAt 2 →
      (D.tile i).pts k ≠ D.target.pts 0 :=
    fun i k hk => Row2.no_gamma_corner D 0 i k hk (by rw [hang 0]; linarith)
  have hnB : ∀ i k, (D.tile i).angleAt k = D.model.angleAt 2 →
      (D.tile i).pts k ≠ D.target.pts 1 :=
    fun i k hk => Row2.no_gamma_corner D 1 i k hk (by rw [hang 1]; exact h12)
  
  have tau_lt : ∀ i k, (D.tile i).angleAt k = D.model.angleAt 2 →
      (D.tile i).pts k ∈ D.target.edge 0 →
      0 < Row2.tau D.target ((D.tile i).pts k) ∧ Row2.tau D.target ((D.tile i).pts k) < 1 := by
    intro i k hk hmem
    obtain ⟨-, h0, h1, h2⟩ := Row2.edge0_coord D.target hmem
    constructor
    · rcases h1.lt_or_eq with h | h
      · exact h
      · exact absurd (Row2.tau_inj D.target hmem A_mem (h.symm.trans (Row2.tau_A D.target).symm))
          (hnA i k hk)
    · rcases (show Row2.tau D.target ((D.tile i).pts k) ≤ 1 by linarith).lt_or_eq with h | h
      · exact h
      · exact absurd (Row2.tau_inj D.target hmem B_mem (h.trans (Row2.tau_B D.target).symm))
          (hnB i k hk)
  
  have gend : ∀ e ∈ D.sideEdges 0, ∃ k, (D.tile e.1).angleAt k = D.model.angleAt 2 ∧
      (D.tile e.1).pts k ∈ D.eSet e ∧
      (Row2.tau D.target ((D.tile e.1).pts k) = Row2.lo D.toDissection e ∨
        Row2.tau D.target ((D.tile e.1).pts k) = Row2.hi D.toDissection e) := by
    intro e he
    obtain ⟨k, hk, hke⟩ := Row2.gamma_endpoint D (hnoc e he)
    obtain ⟨hX, hY⟩ := Row2.eq_inf_or_sup (Row2.tau D.target ((D.tile e.1).pts e.2))
      (Row2.tau D.target ((D.tile e.1).pts (e.2 + 1)))
    rcases hke with rfl | rfl
    · exact ⟨_, hk, left_mem_segment ℝ _ _, hX⟩
    · exact ⟨_, hk, right_mem_segment ℝ _ _, hY⟩
  
  obtain ⟨R, hR⟩ : ∃ R : Finset (Fin N × Fin 3), R = (D.sideEdges 0).filter (fun e =>
      ∃ k, (D.tile e.1).angleAt k = D.model.angleAt 2 ∧ (D.tile e.1).pts k ∈ D.eSet e ∧
        Row2.tau D.target ((D.tile e.1).pts k) = Row2.hi D.toDissection e) := ⟨_, rfl⟩
  obtain ⟨eA, heA, hAe⟩ := D.toDissection.exists_sideEdge_mem 0 A_mem
  have hReA : eA ∈ R := by
    obtain ⟨k, hk, hkm, hlh⟩ := gend eA heA
    have hpos := (tau_lt _ _ hk (Row2.sideEdge_sub D.toDissection heA hkm)).1
    have hlo : Row2.lo D.toDissection eA ≤ 0 := by
      have := ((Row2.mem_eSet_iff D.toDissection heA A_mem).mp hAe).1
      rwa [Row2.tau_A] at this
    rw [hR, Finset.mem_filter]
    refine ⟨heA, k, hk, hkm, ?_⟩
    rcases hlh with h | h
    · exfalso; linarith
    · exact h
  obtain ⟨eS, heSR, hmax⟩ := R.exists_max_image (Row2.hi D.toDissection) ⟨eA, hReA⟩
  rw [hR, Finset.mem_filter] at heSR
  obtain ⟨heS, kS, hkS, hkSm, hkSt⟩ := heSR
  obtain ⟨s, hs⟩ : ∃ s, s = Row2.hi D.toDissection eS := ⟨_, rfl⟩
  have hkSedge := Row2.sideEdge_sub D.toDissection heS hkSm
  have hs1 : s < 1 := by rw [hs, ← hkSt]; exact (tau_lt _ _ hkS hkSedge).2
  have hs0 : 0 < s := by rw [hs, ← hkSt]; exact (tau_lt _ _ hkS hkSedge).1
  
  obtain ⟨F, hF⟩ : ∃ F : Finset (Fin N × Fin 3),
      F = (D.sideEdges 0).filter (fun e => s < Row2.hi D.toDissection e) := ⟨_, rfl⟩
  obtain ⟨eB, heB, hBe⟩ := D.toDissection.exists_sideEdge_mem 0 B_mem
  have hFB : eB ∈ F := by
    rw [hF, Finset.mem_filter]
    refine ⟨heB, ?_⟩
    have := ((Row2.mem_eSet_iff D.toDissection heB B_mem).mp hBe).2
    rw [Row2.tau_B] at this
    linarith
  obtain ⟨e', he'F, hmin⟩ := F.exists_min_image (Row2.lo D.toDissection) ⟨eB, hFB⟩
  have he'F' := he'F
  rw [hF, Finset.mem_filter] at he'F'
  obtain ⟨he', he's⟩ := he'F'
  
  have hlo' : Row2.lo D.toDissection e' ≤ s := by
    by_contra hc
    push Not at hc
    obtain ⟨-, hhi1⟩ := Row2.lo_hi_bounds D.toDissection he'
    have hlohi := Row2.lo_lt_hi D.toDissection he'
    obtain ⟨z, hz, hzw⟩ := Row2.tau_surj D.target (s := (s + Row2.lo D.toDissection e') / 2)
      (by linarith) (by linarith)
    obtain ⟨e'', he'', hze''⟩ := D.toDissection.exists_sideEdge_mem 0 hz
    have hz'' := (Row2.mem_eSet_iff D.toDissection he'' hz).mp hze''
    rw [hzw] at hz''
    have he''F : e'' ∈ F := by
      rw [hF, Finset.mem_filter]; exact ⟨he'', by linarith [hz''.2]⟩
    have := hmin e'' he''F
    linarith [hz''.1]
  have hne : e' ≠ eS := by
    intro h; rw [h, ← hs] at he's; exact lt_irrefl _ he's
  
  have hlo'eq : Row2.lo D.toDissection e' = s := by
    by_contra hc
    have hlt : Row2.lo D.toDissection e' < s := lt_of_le_of_ne hlo' hc
    have hSlo := Row2.lo_lt_hi D.toDissection heS
    rw [← hs] at hSlo
    have hm1 := le_max_left (Row2.lo D.toDissection eS) (Row2.lo D.toDissection e')
    have hm2 := le_max_right (Row2.lo D.toDissection eS) (Row2.lo D.toDissection e')
    have hus : max (Row2.lo D.toDissection eS) (Row2.lo D.toDissection e') < s := max_lt hSlo hlt
    exact Row2.interiors_disjoint D.toDissection heS he' hne.symm
      (s := (max (Row2.lo D.toDissection eS) (Row2.lo D.toDissection e') + s) / 2)
      (by linarith) (by rw [← hs]; linarith) (by linarith) (by linarith)
  
  obtain ⟨k', hk', hk'm, hk't⟩ := gend e' he'
  have hk's : Row2.tau D.target ((D.tile e'.1).pts k') = s := by
    rcases hk't with h | h
    · rw [h, hlo'eq]
    · exfalso
      have he'R : e' ∈ R := by
        rw [hR, Finset.mem_filter]; exact ⟨he', k', hk', hk'm, h⟩
      have := hmax e' he'R
      rw [← hs] at this
      linarith
  
  have hk'edge := Row2.sideEdge_sub D.toDissection he' hk'm
  have hP : (D.tile e'.1).pts k' = (D.tile eS.1).pts kS :=
    Row2.tau_inj D.target hk'edge hkSedge (hk's.trans (hs.trans hkSt.symm))
  have htiles : eS.1 ≠ e'.1 := Row2.distinct_tiles D.toDissection heS he' hne.symm
  
  have hPfr : (D.tile eS.1).pts kS ∈ frontier D.target.carrier :=
    Erdos634.SideWall.edge_subset_frontier D.target 0 hkSedge
  have hPnv : (D.tile eS.1).pts kS ∉ Set.range D.target.pts := by
    rintro ⟨m, hm⟩
    have hsP : Row2.tau D.target ((D.tile eS.1).pts kS) = s := hkSt.trans hs.symm
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 by fin_cases m <;> simp) with rfl | rfl | rfl
    · rw [← hm, Row2.tau_A] at hsP; linarith
    · rw [← hm, Row2.tau_B] at hsP; linarith
    · have h2 := (Row2.edge0_coord D.target hkSedge).1
      rw [← hm] at h2
      have h1 : D.target.basis.coord 2 (D.target.pts 2) = 1 := D.target.basis.coord_apply_eq 2
      rw [h1] at h2; exact one_ne_zero h2
  have hsum := Erdos634.PinPlumbing.pin_angle_sum D.toDissection hPfr hPnv
  have hS : (D.tile eS.1).localAngle ((D.tile eS.1).pts kS) = D.model.angleAt 2 := by
    rw [(D.tile eS.1).localAngle_vertex kS]; exact hkS
  have h' : (D.tile e'.1).localAngle ((D.tile eS.1).pts kS) = D.model.angleAt 2 := by
    rw [← hP, (D.tile e'.1).localAngle_vertex k']; exact hk'
  have h2π := Row2.angle2_lt_pi D.model
  refine Row2.two_gamma (fun i => (D.tile i).localAngle ((D.tile eS.1).pts kS))
    (θ0 := D.model.angleAt 0) (θ1 := D.model.angleAt 1)
    (fun i => (D.tile i).localAngle_nonneg _) ?_ hsum D.model.angleAt_sum h12 htiles hS h'
  intro i hi
  have hi' : (D.tile i).localAngle ((D.tile eS.1).pts kS) ≠ 0 := hi
  show D.model.angleAt 0 ≤ (D.tile i).localAngle ((D.tile eS.1).pts kS)
  have hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = D.model.angleAt 0 := rfl
  have hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = D.model.angleAt 1 := rfl
  have hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = D.model.angleAt 2 := rfl
  have hv := Dissection.congruentDissection_localAngle_mem_boundary D
    (D.model.angleAt 0) (D.model.angleAt 1) (D.model.angleAt 2) hα' hβ' hγ' hPfr hPnv i
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with h | h | h | h | h
  · rw [h]
  · rw [h]; linarith
  · rw [h]; linarith
  · rw [h]; linarith
  · exact absurd h hi'

theorem Row2.noc_of_sideCount (D : CongruentDissection N) (h : D.sideCount 2 2 = 0) :
    ∀ e ∈ D.sideEdges 0, D.eLen e ≠ D.model.oppLen 2 := by
  intro e he hl
  have : 0 < D.sideCount 2 2 := Row2.sideCount_pos D (i := 2) he hl
  omega

end Erdos634.Geometry
end PackMod_31_02

section PackMod_31_03
namespace Erdos634.RouteOneVertexKill

open Erdos634.Geometry

theorem straight_dichotomy {α β γ : ℝ} (hγ : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (p q r s u : ℕ)
    (hsum : (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * γ + (s : ℝ) * Real.pi
      + (u : ℝ) * (2 * Real.pi) = 2 * Real.pi)
    (hs : 1 ≤ s) :
    (s = 2 ∧ p = 0 ∧ q = 0 ∧ r = 0 ∧ u = 0) ∨ (s = 1 ∧ u = 0 ∧ 1 ≤ p + q + r) := by
  rcases Erdos634.VertexFigureReal.interior_figure_cases_gen hγ hrel hirr p q r s u hsum with
    ⟨-, -, -, -, hs0⟩ | ⟨hu, hs2, hp0, hq0, hr0⟩ | ⟨hu, hs1, hcase⟩ | ⟨-, hs0, -⟩
  · omega
  · exact Or.inl ⟨hs2, hp0, hq0, hr0, hu⟩
  · exact Or.inr ⟨hs1, hu, by rcases hcase with ⟨h, -, -⟩ | ⟨h, -, -⟩ <;> omega⟩
  · omega

theorem straight_two_iff_no_corner {α β γ : ℝ} (hγ : γ = 2 * α + β)
    (hrel : 3 * α + 2 * β = Real.pi) (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (p q r s u : ℕ)
    (hsum : (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * γ + (s : ℝ) * Real.pi
      + (u : ℝ) * (2 * Real.pi) = 2 * Real.pi)
    (hs : 1 ≤ s) :
    s = 2 ↔ p + q + r = 0 := by
  constructor
  · intro h2
    rcases straight_dichotomy hγ hrel hirr p q r s u hsum hs with ⟨-, hp, hq, hr, -⟩ | ⟨h1, -, -⟩
    · omega
    · omega
  · intro h0
    rcases straight_dichotomy hγ hrel hirr p q r s u hsum hs with ⟨h2, -, -, -, -⟩ | ⟨-, -, hge⟩
    · exact h2
    · omega

theorem unique_straight_of_corner {α β γ : ℝ} (hγ : γ = 2 * α + β)
    (hrel : 3 * α + 2 * β = Real.pi) (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (p q r s u : ℕ)
    (hsum : (p : ℝ) * α + (q : ℝ) * β + (r : ℝ) * γ + (s : ℝ) * Real.pi
      + (u : ℝ) * (2 * Real.pi) = 2 * Real.pi)
    (hs : 1 ≤ s) (hcorner : 1 ≤ p + q + r) :
    s = 1 ∧ u = 0 := by
  rcases straight_dichotomy hγ hrel hirr p q r s u hsum hs with ⟨-, hp, hq, hr, -⟩ | ⟨h1, hu, -⟩
  · omega
  · exact ⟨h1, hu⟩

theorem sum_witness_two_straight {α β γ : ℝ} :
    ((0 : ℕ) : ℝ) * α + ((0 : ℕ) : ℝ) * β + ((0 : ℕ) : ℝ) * γ + ((2 : ℕ) : ℝ) * Real.pi
      + ((0 : ℕ) : ℝ) * (2 * Real.pi) = 2 * Real.pi := by
  push_cast; ring

theorem sum_witness_one_each {α β γ : ℝ} (hγ : γ = 2 * α + β)
    (hrel : 3 * α + 2 * β = Real.pi) :
    ((1 : ℕ) : ℝ) * α + ((1 : ℕ) : ℝ) * β + ((1 : ℕ) : ℝ) * γ + ((1 : ℕ) : ℝ) * Real.pi
      + ((0 : ℕ) : ℝ) * (2 * Real.pi) = 2 * Real.pi := by
  subst hγ; push_cast; linarith

theorem sum_witness_three_two {α β γ : ℝ} (hrel : 3 * α + 2 * β = Real.pi) :
    ((3 : ℕ) : ℝ) * α + ((2 : ℕ) : ℝ) * β + ((0 : ℕ) : ℝ) * γ + ((1 : ℕ) : ℝ) * Real.pi
      + ((0 : ℕ) : ℝ) * (2 * Real.pi) = 2 * Real.pi := by
  push_cast; linarith

theorem straight_dichotomy_nonvacuous :
    ∃ α β γ : ℝ, γ = 2 * α + β ∧ 3 * α + 2 * β = Real.pi ∧
      (¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) ∧
      (((0 : ℕ) : ℝ) * α + ((0 : ℕ) : ℝ) * β + ((0 : ℕ) : ℝ) * γ + ((2 : ℕ) : ℝ) * Real.pi
        + ((0 : ℕ) : ℝ) * (2 * Real.pi) = 2 * Real.pi) ∧
      (((1 : ℕ) : ℝ) * α + ((1 : ℕ) : ℝ) * β + ((1 : ℕ) : ℝ) * γ + ((1 : ℕ) : ℝ) * Real.pi
        + ((0 : ℕ) : ℝ) * (2 * Real.pi) = 2 * Real.pi) := by
  refine ⟨2 * Real.arcsin (1 / 4), (Real.pi - 3 * (2 * Real.arcsin (1 / 4))) / 2,
    2 * (2 * Real.arcsin (1 / 4)) + (Real.pi - 3 * (2 * Real.arcsin (1 / 4))) / 2,
    rfl, by ring, ?_, sum_witness_two_straight, sum_witness_one_each rfl (by ring)⟩
  have hsin : Real.sin ((2 * Real.arcsin (1 / 4)) / 2) = ((1 : ℕ) : ℝ) / (2 * ((2 : ℕ) : ℝ)) := by
    have h : (2 * Real.arcsin (1 / 4)) / 2 = Real.arcsin (1 / 4) := by ring
    rw [h, Real.sin_arcsin (by norm_num) (by norm_num)]
    norm_num
  exact Erdos634.BaseBetaE1.tile_alpha_irrational 1 2 (by norm_num) (by norm_num) _ hsin

theorem cornerAngle_lt_pi (T : Tri) (j : Fin 3) :
    cornerAngle (T.pts (j + 1)) (T.pts j) (T.pts (j + 2)) < Real.pi := by
  rw [Erdos634.Geometry.cornerAngle]
  rcases lt_or_eq_of_le (EuclideanGeometry.angle_le_pi
    (T.pts (j + 1)) (T.pts j) (T.pts (j + 2))) with h | h
  · exact h
  · exfalso
    have hcol : Collinear ℝ ({T.pts (j + 1), T.pts j, T.pts (j + 2)} : Set Plane) :=
      EuclideanGeometry.collinear_of_angle_eq_pi h
    have hidx : ∀ i j : Fin 3, i = j ∨ i = j + 1 ∨ i = j + 2 := by decide
    have hsub : Set.range T.pts ⊆ ({T.pts (j + 1), T.pts j, T.pts (j + 2)} : Set Plane) := by
      rintro _ ⟨i, rfl⟩
      have := hidx i j
      rcases this with rfl | rfl | rfl <;> simp
    have hrange : Collinear ℝ (Set.range T.pts) := hcol.subset hsub
    exact (affineIndependent_iff_not_collinear.mp T.indep) hrange

theorem localAngle_mem_of_vertex {N : ℕ} (D : Dissection N) {α β γ : ℝ} {V : Plane} (j : Fin N)
    (hvals : (D.tile j).localAngle V ∈ ({α, β, γ, Real.pi, 2 * Real.pi, 0} : Finset ℝ))
    (hvert : ∃ k : Fin 3, (D.tile j).pts k = V) :
    (D.tile j).localAngle V = α ∨ (D.tile j).localAngle V = β ∨ (D.tile j).localAngle V = γ := by
  classical
  obtain ⟨k, hk⟩ := hvert
  have hex : ∃ m : Fin 3, V = (D.tile j).pts m := ⟨k, hk.symm⟩
  have hcorner : (D.tile j).localAngle V
      = cornerAngle ((D.tile j).pts (hex.choose + 1)) ((D.tile j).pts hex.choose)
        ((D.tile j).pts (hex.choose + 2)) := by
    rw [Erdos634.Geometry.Tri.localAngle, dif_pos hex]
  have hpos : 0 < (D.tile j).localAngle V := by
    rw [hcorner]; exact Erdos634.MarchFlank.cornerAngle_pos _ _
  have hlt : (D.tile j).localAngle V < Real.pi := by
    rw [hcorner]; exact cornerAngle_lt_pi _ _
  have hpi := Real.pi_pos
  simp only [Finset.mem_insert, Finset.mem_singleton] at hvals
  rcases hvals with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · exact absurd h (ne_of_lt hlt)
  · exact absurd h (by intro hc; rw [hc] at hlt; linarith)
  · exact absurd h (by intro hc; rw [hc] at hpos; linarith)

theorem card_straight_eq_one_of_corner {N : ℕ} (D : Dissection N) {α β γ : ℝ}
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα2π : α ≠ 2 * Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ2π : β ≠ 2 * Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ2π : γ ≠ 2 * Real.pi) (hγ0 : γ ≠ 0)
    (hπ2π : Real.pi ≠ 2 * Real.pi) (hπ0 : Real.pi ≠ 0) (h2π0 : 2 * Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {V : Plane} (hV : V ∈ interior D.target.carrier)
    (hvals : ∀ i, (D.tile i).localAngle V ∈ ({α, β, γ, Real.pi, 2 * Real.pi, 0} : Finset ℝ))
    (jc : Fin N) (hjc : (D.tile jc).localAngle V = α ∨ (D.tile jc).localAngle V = β ∨
      (D.tile jc).localAngle V = γ)
    (iπ : Fin N) (hiπ : (D.tile iπ).localAngle V = Real.pi) :
    ({i | (D.tile i).localAngle V = Real.pi} : Finset (Fin N)).card = 1 ∧
    ({i | (D.tile i).localAngle V = 2 * Real.pi} : Finset (Fin N)).card = 0 := by
  classical
  have hsum := Erdos634.VertexFigureReal.interior_multiplicities_cards D α β γ
    hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0 hγπ hγ2π hγ0 hπ2π hπ0 h2π0 hV hvals
  have hspos : 1 ≤ ({i | (D.tile i).localAngle V = Real.pi} : Finset (Fin N)).card :=
    Finset.card_pos.mpr ⟨iπ, by simp [hiπ]⟩
  have hcorner : 1 ≤ ({i | (D.tile i).localAngle V = α} : Finset (Fin N)).card
      + ({i | (D.tile i).localAngle V = β} : Finset (Fin N)).card
      + ({i | (D.tile i).localAngle V = γ} : Finset (Fin N)).card := by
    rcases hjc with h | h | h
    · have : 1 ≤ ({i | (D.tile i).localAngle V = α} : Finset (Fin N)).card :=
        Finset.card_pos.mpr ⟨jc, by simp [h]⟩
      omega
    · have : 1 ≤ ({i | (D.tile i).localAngle V = β} : Finset (Fin N)).card :=
        Finset.card_pos.mpr ⟨jc, by simp [h]⟩
      omega
    · have : 1 ≤ ({i | (D.tile i).localAngle V = γ} : Finset (Fin N)).card :=
        Finset.card_pos.mpr ⟨jc, by simp [h]⟩
      omega
  obtain ⟨hs, hu⟩ := unique_straight_of_corner hγdef hrel hirr _ _ _ _ _ hsum hspos hcorner
  exact ⟨hs, hu⟩

theorem card_straight_eq_one_of_vertex {N : ℕ} (D : Dissection N) {α β γ : ℝ}
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα2π : α ≠ 2 * Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ2π : β ≠ 2 * Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ2π : γ ≠ 2 * Real.pi) (hγ0 : γ ≠ 0)
    (hπ2π : Real.pi ≠ 2 * Real.pi) (hπ0 : Real.pi ≠ 0) (h2π0 : 2 * Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {V : Plane} (hV : V ∈ interior D.target.carrier)
    (hvals : ∀ i, (D.tile i).localAngle V ∈ ({α, β, γ, Real.pi, 2 * Real.pi, 0} : Finset ℝ))
    (jc : Fin N) (hjc : ∃ k : Fin 3, (D.tile jc).pts k = V)
    (iπ : Fin N) (hiπ : (D.tile iπ).localAngle V = Real.pi) :
    ({i | (D.tile i).localAngle V = Real.pi} : Finset (Fin N)).card = 1 ∧
    ({i | (D.tile i).localAngle V = 2 * Real.pi} : Finset (Fin N)).card = 0 :=
  card_straight_eq_one_of_corner D hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0 hγπ hγ2π hγ0
    hπ2π hπ0 h2π0 hγdef hrel hirr hV hvals jc
    (localAngle_mem_of_vertex D jc (hvals jc) hjc) iπ hiπ

theorem serving_vertex_of_any_corner {N : ℕ} (D : Dissection N) {α β γ : ℝ}
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα2π : α ≠ 2 * Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ2π : β ≠ 2 * Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ2π : γ ≠ 2 * Real.pi) (hγ0 : γ ≠ 0)
    (hπ2π : Real.pi ≠ 2 * Real.pi) (hπ0 : Real.pi ≠ 0) (h2π0 : 2 * Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {V : Plane} (hV : V ∈ interior D.target.carrier)
    (hvals : ∀ i, (D.tile i).localAngle V ∈ ({α, β, γ, Real.pi, 2 * Real.pi, 0} : Finset ℝ))
    (jc : Fin N) (hjc : ∃ k : Fin 3, (D.tile jc).pts k = V)
    (i b : Fin N) (hib : i ≠ b) (hb : (D.tile b).localAngle V = Real.pi)
    (hVb : V ∈ (D.tile b).carrier)
    (hclose : ∀ r : ℝ, 0 < r → ∃ q : Plane, q ∈ (D.tile i).carrier ∧ dist q V < r) :
    ∃ k : Fin 3, (D.tile i).pts k = V := by
  obtain ⟨hcard, -⟩ := card_straight_eq_one_of_vertex D hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0
    hγπ hγ2π hγ0 hπ2π hπ0 h2π0 hγdef hrel hirr hV hvals jc hjc b hb
  exact Erdos634.RouteOne.serving_has_vertex D i V
    (Erdos634.RouteOne.serving_ne_zero D i hclose)
    (Erdos634.RouteOne.serving_ne_two_pi D hib hVb)
    (Erdos634.RouteOne.not_straight_of_unique D V hcard b hb i hib)

theorem escape_flank_of_corner {N : ℕ} (D : Dissection N) {α β γ : ℝ}
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα2π : α ≠ 2 * Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ2π : β ≠ 2 * Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ2π : γ ≠ 2 * Real.pi) (hγ0 : γ ≠ 0)
    (hπ2π : Real.pi ≠ 2 * Real.pi) (hπ0 : Real.pi ≠ 0) (h2π0 : 2 * Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {V : Plane} (hV : V ∈ interior D.target.carrier)
    (hvals : ∀ i, (D.tile i).localAngle V ∈ ({α, β, γ, Real.pi, 2 * Real.pi, 0} : Finset ℝ))
    (jc : Fin N) (hjc : ∃ k : Fin 3, (D.tile jc).pts k = V)
    (i b : Fin N) (hib : i ≠ b) (hb : (D.tile b).localAngle V = Real.pi)
    (hVb : V ∈ (D.tile b).carrier)
    (hclose : ∀ r : ℝ, 0 < r → ∃ q : Plane, q ∈ (D.tile i).carrier ∧ dist q V < r)
    (hserve : ∀ δ : ℝ, 0 < δ → ∃ q : Plane, q ∈ (D.tile i).carrier ∧
      0 < (q - V) 0 ∧ (q - V) 1 ≤ δ * ((q - V) 0))
    (habove : ∀ q : Plane, q ∈ (D.tile i).carrier → 0 ≤ (q - V) 1) :
    ∃ k : Fin 3, (D.tile i).pts k = V ∧
      ((((D.tile i).pts (k + 1) - V) 1 = 0 ∧ 0 < ((D.tile i).pts (k + 1) - V) 0) ∨
       (((D.tile i).pts (k + 2) - V) 1 = 0 ∧ 0 < ((D.tile i).pts (k + 2) - V) 0)) := by
  obtain ⟨hcard, -⟩ := card_straight_eq_one_of_vertex D hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0
    hγπ hγ2π hγ0 hπ2π hπ0 h2π0 hγdef hrel hirr hV hvals jc hjc b hb
  exact Erdos634.RouteOne.route_one_flank_composed D V i b hib hcard hb
    (Erdos634.RouteOne.serving_ne_zero D i hclose)
    (Erdos634.RouteOne.serving_ne_two_pi D hib hVb) hserve habove

theorem serving_vertex_or_two_straight {N : ℕ} (D : Dissection N) {α β γ : ℝ}
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα2π : α ≠ 2 * Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ2π : β ≠ 2 * Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ2π : γ ≠ 2 * Real.pi) (hγ0 : γ ≠ 0)
    (hπ2π : Real.pi ≠ 2 * Real.pi) (hπ0 : Real.pi ≠ 0) (h2π0 : 2 * Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {V : Plane} (hV : V ∈ interior D.target.carrier)
    (hvals : ∀ i, (D.tile i).localAngle V ∈ ({α, β, γ, Real.pi, 2 * Real.pi, 0} : Finset ℝ))
    (i b : Fin N) (hib : i ≠ b) (hb : (D.tile b).localAngle V = Real.pi)
    (hVb : V ∈ (D.tile b).carrier)
    (hclose : ∀ r : ℝ, 0 < r → ∃ q : Plane, q ∈ (D.tile i).carrier ∧ dist q V < r) :
    (∃ k : Fin 3, (D.tile i).pts k = V) ∨
      (({j | (D.tile j).localAngle V = Real.pi} : Finset (Fin N)).card = 2 ∧
       ({j | (D.tile j).localAngle V = α} : Finset (Fin N)).card = 0 ∧
       ({j | (D.tile j).localAngle V = β} : Finset (Fin N)).card = 0 ∧
       ({j | (D.tile j).localAngle V = γ} : Finset (Fin N)).card = 0 ∧
       ({j | (D.tile j).localAngle V = 2 * Real.pi} : Finset (Fin N)).card = 0) := by
  classical
  have hsum := Erdos634.VertexFigureReal.interior_multiplicities_cards D α β γ
    hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0 hγπ hγ2π hγ0 hπ2π hπ0 h2π0 hV hvals
  have hspos : 1 ≤ ({j | (D.tile j).localAngle V = Real.pi} : Finset (Fin N)).card :=
    Finset.card_pos.mpr ⟨b, by simp [hb]⟩
  rcases straight_dichotomy hγdef hrel hirr _ _ _ _ _ hsum hspos with
    ⟨hs2, hp, hq, hr, hu⟩ | ⟨hs1, -, -⟩
  · exact Or.inr ⟨hs2, hp, hq, hr, hu⟩
  · exact Or.inl (Erdos634.RouteOne.serving_has_vertex D i V
      (Erdos634.RouteOne.serving_ne_zero D i hclose)
      (Erdos634.RouteOne.serving_ne_two_pi D hib hVb)
      (Erdos634.RouteOne.not_straight_of_unique D V hs1 b hb i hib))

theorem congruentDissection_serving_vertex {N : ℕ} (D : CongruentDissection N) {α β γ : ℝ}
    (hmα : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hmβ : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hmγ : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hαπ : α ≠ Real.pi) (hα2π : α ≠ 2 * Real.pi) (hα0 : α ≠ 0)
    (hβγ : β ≠ γ) (hβπ : β ≠ Real.pi) (hβ2π : β ≠ 2 * Real.pi) (hβ0 : β ≠ 0)
    (hγπ : γ ≠ Real.pi) (hγ2π : γ ≠ 2 * Real.pi) (hγ0 : γ ≠ 0)
    (hπ2π : Real.pi ≠ 2 * Real.pi) (hπ0 : Real.pi ≠ 0) (h2π0 : 2 * Real.pi ≠ 0)
    (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {V : Plane} (hV : V ∈ interior D.target.carrier)
    (jc : Fin N) (hjc : ∃ k : Fin 3, (D.tile jc).pts k = V)
    (i b : Fin N) (hib : i ≠ b) (hb : (D.tile b).localAngle V = Real.pi)
    (hVb : V ∈ (D.tile b).carrier)
    (hclose : ∀ r : ℝ, 0 < r → ∃ q : Plane, q ∈ (D.tile i).carrier ∧ dist q V < r) :
    ∃ k : Fin 3, (D.tile i).pts k = V :=
  serving_vertex_of_any_corner D.toDissection hαβ hαγ hαπ hα2π hα0 hβγ hβπ hβ2π hβ0
    hγπ hγ2π hγ0 hπ2π hπ0 h2π0 hγdef hrel hirr hV
    (fun j => Erdos634.Geometry.congruentDissection_localAngle_mem_all D α β γ
      hmα hmβ hmγ V j)
    jc hjc i b hib hb hVb hclose

theorem straight_above_forces_horizontal (P Q V : Plane) (lam : ℝ)
    (h0 : 0 < lam) (h1 : lam < 1) (hV : V = lam • P + (1 - lam) • Q)
    (hP : 0 ≤ (P - V) 1) (hQ : 0 ≤ (Q - V) 1) (hPV : (P - V) 0 ≠ 0) :
    (P - V) 1 = 0 ∧ (Q - V) 1 = 0 ∧
      ((P - V) 0 < 0 ∧ 0 < (Q - V) 0 ∨ 0 < (P - V) 0 ∧ (Q - V) 0 < 0) := by
  have key : ∀ c : Fin 2, lam * (P - V) c + (1 - lam) * (Q - V) c = 0 := by
    intro c
    have : (lam • P + (1 - lam) • Q) c = lam * P c + (1 - lam) * Q c := by simp
    have hVc : V c = lam * P c + (1 - lam) * Q c := by rw [hV]; exact this
    simp only [PiLp.sub_apply]
    rw [hVc]; ring
  have h1' := key 1
  have hPy : (P - V) 1 = 0 := by nlinarith [hP, hQ]
  have hQy : (Q - V) 1 = 0 := by nlinarith [hP, hQ, hPy]
  refine ⟨hPy, hQy, ?_⟩
  have h0' := key 0
  rcases lt_or_gt_of_ne hPV with hneg | hpos
  · left; constructor
    · exact hneg
    · nlinarith
  · right; constructor
    · exact hpos
    · nlinarith

end Erdos634.RouteOneVertexKill
end PackMod_31_03

section PackMod_31_04
open scoped BigOperators
open Finset

namespace Erdos634.LemmaSOdd

open Erdos634.LemmaS (relSpace trivSpace)
open Erdos634.LemmaSElim (classSum lemmaElim)
open Erdos634.LemmaSFC (fullPts dm_eq_iff)
open Erdos634.LemmaSPhi (dm)
open Erdos634.LemmaSIso (fpc)

theorem lemmaS_odd {p r m : ℕ} [hp : Fact p.Prime] [NeZero m] (hp7 : 7 ≤ p) (hr : 1 ≤ r)
    (hpm : ¬ p ∣ m) (hm4 : (HMod.hMod (m) (4)) ≠ 2)
    (a : Fin 3 → ℕ) (hex : p = 7 → r = 1 → (m = 3 ∨ m = 4) → (fullPts p m a).card ≤ 2) (hpos : ∀ i, 0 < a i) (hsum : ∑ i, a i = p ^ r * m)
    (hgcd : Nat.gcd (a 0) (Nat.gcd (a 1) (a 2)) = 1) :
    relSpace (p ^ r * m) a = trivSpace (p ^ r * m) a := by
  haveI : NeZero (p ^ r * m) := ⟨Nat.mul_ne_zero (pow_ne_zero _ hp.out.ne_zero) (NeZero.ne m)⟩
  have hsum3 : a 0 + a 1 + a 2 = p ^ r * m := by rw [← hsum, Fin.sum_univ_three]
  have hgcd' : univ.gcd a = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← hgcd]
    exact Nat.dvd_gcd (Finset.gcd_dvd (mem_univ 0))
      (Nat.dvd_gcd (Finset.gcd_dvd (mem_univ 1)) (Finset.gcd_dvd (mem_univ 2)))
  refine Erdos634.LemmaSR.lemmaR a hpos hsum hgcd hp.out
    (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) m) (fun e he j hpj => ?_)
  have hcrit := (Erdos634.LemmaSC.mem_relSpace_iff_odd a e).1 he
  have hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * Erdos634.LemmaSC.bracket χ (a j) = 0 := fun χ ho _ => hcrit χ ho
  have hfpc : fpc m = m := by unfold fpc; rw [if_neg hm4]
  have hall := lemmaElim hp7 hr hpm a e hsum3 hgcd' hP (fun x hx hpx hfull => by
    rw [hfpc] at hfull
    have hdm : dm m x = m := Nat.dvd_antisymm (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m x)) hfull
    exact Erdos634.LemmaSFCOdd.fcOdd hp7 hr hpm hm4 a hex hpos hsum3 e hP x
      (mem_filter.2 ⟨hx, hpx, (dm_eq_iff x).1 hdm⟩)) (a j) (mem_image_of_mem a (mem_univ j)) hpj
  unfold classSum at hall
  rw [filter_filter]
  rw [← hall]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext k
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h; exact ⟨by rw [h]; exact hpj, h⟩

theorem instance_35 : relSpace (7 ^ 1 * 5) ![1, 8, 26] = trivSpace (7 ^ 1 * 5) ![1, 8, 26] := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  exact lemmaS_odd (p := 7) (r := 1) (m := 5) (by norm_num) le_rfl (by norm_num) (by norm_num)
    _ (fun _ _ h => by omega) (by decide) (by decide) (by decide)

end Erdos634.LemmaSOdd
end PackMod_31_04

