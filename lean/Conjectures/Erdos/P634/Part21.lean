import Mathlib
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Conjectures.Erdos.P634.Part07
import Conjectures.Erdos.P634.Part08
import Conjectures.Erdos.P634.Part10
import Conjectures.Erdos.P634.Part12
import Conjectures.Erdos.P634.Part13
import Conjectures.Erdos.P634.Part14
import Conjectures.Erdos.P634.Part15
import Conjectures.Erdos.P634.Part17
import Conjectures.Erdos.P634.Part19
import Conjectures.Erdos.P634.Part20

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

section PackMod_21_01
namespace Erdos634.Geometry

open Erdos634.TilePlacement

variable {N : ℕ}

private theorem third_index (x y : Fin 3) (hxy : x ≠ y) : ∃ j, j ≠ x ∧ j ≠ y := by
  revert x y hxy; decide

private theorem opp_eq_of_ne (x y j : Fin 3) (hxj : j ≠ x) (hyj : j ≠ y) (hxy : x ≠ y) :
    j + 1 = x ∧ j + 2 = y ∨ j + 1 = y ∧ j + 2 = x := by
  revert x y j hxj hyj hxy; decide

theorem exists_matching_side (D : CongruentDissection N) (i : Fin N) (k : Fin 3) :
    ∃ j : Fin 3, dist ((D.tile i).pts k) ((D.tile i).pts (k + 1)) = sideOpp D.model j := by
  obtain ⟨σ, hσ⟩ := (D.tiles_congruent i).dist_eq
  have hne : σ k ≠ σ (k + 1) := by
    intro h
    have := σ.injective h
    have hk : ∀ x : Fin 3, x ≠ x + 1 := by decide
    exact hk k this
  obtain ⟨j, hj1, hj2⟩ := third_index (σ k) (σ (k + 1)) hne
  refine ⟨j, ?_⟩
  rw [hσ k (k + 1)]
  unfold sideOpp
  rcases opp_eq_of_ne (σ k) (σ (k + 1)) j hj1 hj2 hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, dist_comm]

private theorem cornerAngle_swap_any (T : Tri) (m p r : Fin 3) (hp : p ≠ m) (hr : r ≠ m)
    (hpr : p ≠ r) :
    cornerAngle (T.pts p) (T.pts m) (T.pts r)
      = cornerAngle (T.pts (m + 1)) (T.pts m) (T.pts (m + 2)) := by
  rcases fin3_cases p m hp with hp1 | hp2
  · have hr2 : r = m + 2 := by
      rcases fin3_cases r m hr with hr1 | hr2
      · exact absurd (hp1.trans hr1.symm) hpr
      · exact hr2
    rw [hp1, hr2]
  · have hr1 : r = m + 1 := by
      rcases fin3_cases r m hr with hr1 | hr2
      · exact hr1
      · exact absurd (hp2.trans hr2.symm) hpr
    rw [hp2, hr1, Erdos634.Geometry.cornerAngle, Erdos634.Geometry.cornerAngle,
      EuclideanGeometry.angle_comm]

theorem gamma_at_one_endpoint (D : CongruentDissection N) (α β γ : ℝ)
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (hscalene : ∀ m m' : Fin 3, m ≠ m' → sideOpp D.model m ≠ sideOpp D.model m')
    (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (i : Fin N) (k : Fin 3) (j : Fin 3) (hj : j ≠ 2)
    (hlen : dist ((D.tile i).pts k) ((D.tile i).pts (k + 1)) = sideOpp D.model j) :
    (TilePlacement.angleAt (D.tile i) k = γ ∧
        TilePlacement.angleAt (D.tile i) (k + 1) ≠ γ) ∨
    (TilePlacement.angleAt (D.tile i) (k + 1) = γ ∧
        TilePlacement.angleAt (D.tile i) k ≠ γ) := by
  obtain ⟨σ, hd⟩ := (D.tiles_congruent i).dist_eq
  have hpq : ∀ x y : Fin 3, x ≠ y → (D.tile i).pts x ≠ (D.tile i).pts y := by
    intro x y hxy heq; exact hxy ((D.tile i).indep.injective heq)
  have hnek1 : (k + 1 : Fin 3) ≠ k := (by decide : ∀ x : Fin 3, x + 1 ≠ x) k
  have hnek2 : (k + 2 : Fin 3) ≠ k := (by decide : ∀ x : Fin 3, x + 2 ≠ x) k
  have hnek1' : (k + 1 + 1 : Fin 3) ≠ k + 1 := (by decide : ∀ x : Fin 3, x + 1 + 1 ≠ x + 1) k
  have hangk : TilePlacement.angleAt (D.tile i) k
      = cornerAngle (D.model.pts (σ (k + 1))) (D.model.pts (σ k)) (D.model.pts (σ (k + 2))) := by
    unfold TilePlacement.angleAt
    exact angle_of_sss (hd (k + 1) k) (hd k (k + 2)) (hd (k + 1) (k + 2))
      (hpq (k + 1) k hnek1) (hpq (k + 2) k hnek2)
  have hangk1raw : TilePlacement.angleAt (D.tile i) (k + 1)
      = cornerAngle (D.model.pts (σ (k + 1 + 1))) (D.model.pts (σ (k + 1)))
          (D.model.pts (σ (k + 1 + 2))) := by
    unfold TilePlacement.angleAt
    exact angle_of_sss (hd (k + 1 + 1) (k + 1)) (hd (k + 1) (k + 1 + 2))
      (hd (k + 1 + 1) (k + 1 + 2)) (hpq (k + 1 + 1) (k + 1) hnek1') (by
        have h2 : (k + 1 + 2 : Fin 3) ≠ k + 1 := (by decide : ∀ x : Fin 3, x + 1 + 2 ≠ x + 1) k
        exact hpq (k + 1 + 2) (k + 1) h2)
  have hshift1 : (k + 1 + 1 : Fin 3) = k + 2 := (by decide : ∀ x : Fin 3, x + 1 + 1 = x + 2) k
  have hshift2 : (k + 1 + 2 : Fin 3) = k := (by decide : ∀ x : Fin 3, x + 1 + 2 = x) k
  have hangk1 : TilePlacement.angleAt (D.tile i) (k + 1)
      = cornerAngle (D.model.pts (σ (k + 2))) (D.model.pts (σ (k + 1))) (D.model.pts (σ k)) := by
    rw [hangk1raw, hshift1, hshift2]
  have hne01 : σ k ≠ σ (k + 1) := fun h => hnek1 (σ.injective h.symm)
  have hne02 : σ k ≠ σ (k + 2) := fun h => hnek2 (σ.injective h.symm)
  have hne12 : σ (k + 1) ≠ σ (k + 2) := by
    intro h; exact (by decide : ∀ x : Fin 3, x + 1 ≠ x + 2) k (σ.injective h)
  have hangval : ∀ m : Fin 3, cornerAngle (D.model.pts (m + 1)) (D.model.pts m)
      (D.model.pts (m + 2)) = (if m = 0 then α else if m = 1 then β else γ) := by
    intro m; fin_cases m
    · simpa using hα'
    · simpa using hβ'
    · simpa using hγ'
  have hangk' : TilePlacement.angleAt (D.tile i) k
      = (if σ k = 0 then α else if σ k = 1 then β else γ) := by
    rw [hangk, cornerAngle_swap_any D.model (σ k) (σ (k + 1)) (σ (k + 2))
      hne01.symm hne02.symm hne12, hangval]
  have hangk1' : TilePlacement.angleAt (D.tile i) (k + 1)
      = (if σ (k + 1) = 0 then α else if σ (k + 1) = 1 then β else γ) := by
    rw [hangk1, cornerAngle_swap_any D.model (σ (k + 1)) (σ (k + 2)) (σ k)
      hne12.symm hne01 hne02.symm, hangval]
  obtain ⟨j0, hj0k, hj0k1⟩ := third_index (σ k) (σ (k + 1)) hne01
  have hlen' : dist ((D.tile i).pts k) ((D.tile i).pts (k + 1))
      = dist (D.model.pts (σ k)) (D.model.pts (σ (k + 1))) := hd k (k + 1)
  have hj0eq : sideOpp D.model j0 = dist (D.model.pts (σ k)) (D.model.pts (σ (k + 1))) := by
    unfold sideOpp
    rcases opp_eq_of_ne (σ k) (σ (k + 1)) j0 hj0k hj0k1 hne01 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, dist_comm]
  have hjeq : j = j0 := by
    by_contra hne
    exact hscalene j j0 hne ((hlen.symm.trans hlen').trans hj0eq.symm)
  have hj0ne2 : j0 ≠ 2 := hjeq ▸ hj
  have htri : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hthird_is_two : ∀ x y z : Fin 3, x ≠ y → z ≠ x → z ≠ y → x ≠ 2 → y ≠ 2 → z = 2 := by decide
  rcases htri (σ k) with hk0 | hk0 | hk0
  · rcases htri (σ (k + 1)) with hk10 | hk10 | hk10
    · exact absurd (hk0.trans hk10.symm) hne01
    · exact absurd (hthird_is_two (σ k) (σ (k + 1)) j0 hne01 hj0k hj0k1
        (by rw [hk0]; decide) (by rw [hk10]; decide)) hj0ne2
    · right
      rw [hangk', hangk1', hk0, hk10]
      refine ⟨by rw [if_neg (by decide : ¬ ((2:Fin 3) = 0)), if_neg (by decide : ¬ ((2:Fin 3) = 1))],
        ?_⟩
      rw [if_pos (rfl : (0:Fin 3) = 0)]
      exact hαγ
  · rcases htri (σ (k + 1)) with hk10 | hk10 | hk10
    · exact absurd (hthird_is_two (σ k) (σ (k + 1)) j0 hne01 hj0k hj0k1
        (by rw [hk0]; decide) (by rw [hk10]; decide)) hj0ne2
    · exact absurd (hk0.trans hk10.symm) hne01
    · right
      rw [hangk', hangk1', hk0, hk10]
      refine ⟨by rw [if_neg (by decide : ¬ ((2:Fin 3) = 0)), if_neg (by decide : ¬ ((2:Fin 3) = 1))],
        ?_⟩
      rw [if_neg (by decide : ¬ ((1:Fin 3) = 0)), if_pos (rfl : (1:Fin 3) = 1)]
      exact hβγ
  · rcases htri (σ (k + 1)) with hk10 | hk10 | hk10
    · left
      rw [hangk', hangk1', hk0, hk10]
      refine ⟨?_, ?_⟩
      · rw [if_neg (by decide : ¬ ((2:Fin 3) = 0)), if_neg (by decide : ¬ ((2:Fin 3) = 1))]
      · rw [if_pos (rfl : (0:Fin 3) = 0)]; exact hαγ
    · left
      rw [hangk', hangk1', hk0, hk10]
      refine ⟨?_, ?_⟩
      · rw [if_neg (by decide : ¬ ((2:Fin 3) = 0)), if_neg (by decide : ¬ ((2:Fin 3) = 1))]
      · rw [if_neg (by decide : ¬ ((1:Fin 3) = 0)), if_pos (rfl : (1:Fin 3) = 1)]; exact hβγ
    · exact absurd (hk0.trans hk10.symm) hne01

theorem localAngle_edgeWest_edgeEast {N : ℕ} (D : Dissection N) (dir : Plane →ₗ[ℝ] ℝ)
    (i : Fin N) (k : Fin 3) :
    ((D.tile i).localAngle (Erdos634.Placement.edgeWest D dir (i, k)) = TilePlacement.angleAt
      (D.tile i) k ∧
      (D.tile i).localAngle (Erdos634.Placement.edgeEast D dir (i, k))
        = TilePlacement.angleAt (D.tile i) (k + 1)) ∨
    ((D.tile i).localAngle (Erdos634.Placement.edgeWest D dir (i, k)) = TilePlacement.angleAt
      (D.tile i) (k + 1) ∧
      (D.tile i).localAngle (Erdos634.Placement.edgeEast D dir (i, k))
        = TilePlacement.angleAt (D.tile i) k) := by
  unfold Erdos634.Placement.edgeWest Erdos634.Placement.edgeEast TilePlacement.angleAt
  split
  · left; exact ⟨Tri.localAngle_vertex (D.tile i) k, Tri.localAngle_vertex (D.tile i) (k + 1)⟩
  · right; exact ⟨Tri.localAngle_vertex (D.tile i) (k + 1), Tri.localAngle_vertex (D.tile i) k⟩

theorem edge_excludes_own_angle (D : CongruentDissection N) (α β γ : ℝ)
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (hscalene : ∀ m m' : Fin 3, m ≠ m' → sideOpp D.model m ≠ sideOpp D.model m')
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (i : Fin N) (k : Fin 3) (j : Fin 3) (own : ℝ)
    (hown : own = (if j = 0 then α else if j = 1 then β else γ))
    (hlen : dist ((D.tile i).pts k) ((D.tile i).pts (k + 1)) = sideOpp D.model j) :
    TilePlacement.angleAt (D.tile i) k ≠ own ∧ TilePlacement.angleAt (D.tile i) (k + 1) ≠ own := by
  obtain ⟨σ, hd⟩ := (D.tiles_congruent i).dist_eq
  have hpq : ∀ x y : Fin 3, x ≠ y → (D.tile i).pts x ≠ (D.tile i).pts y := by
    intro x y hxy heq; exact hxy ((D.tile i).indep.injective heq)
  have hnek1 : (k + 1 : Fin 3) ≠ k := (by decide : ∀ x : Fin 3, x + 1 ≠ x) k
  have hnek2 : (k + 2 : Fin 3) ≠ k := (by decide : ∀ x : Fin 3, x + 2 ≠ x) k
  have hnek1' : (k + 1 + 1 : Fin 3) ≠ k + 1 := (by decide : ∀ x : Fin 3, x + 1 + 1 ≠ x + 1) k
  have hangk : TilePlacement.angleAt (D.tile i) k
      = cornerAngle (D.model.pts (σ (k + 1))) (D.model.pts (σ k)) (D.model.pts (σ (k + 2))) := by
    unfold TilePlacement.angleAt
    exact angle_of_sss (hd (k + 1) k) (hd k (k + 2)) (hd (k + 1) (k + 2))
      (hpq (k + 1) k hnek1) (hpq (k + 2) k hnek2)
  have hangk1raw : TilePlacement.angleAt (D.tile i) (k + 1)
      = cornerAngle (D.model.pts (σ (k + 1 + 1))) (D.model.pts (σ (k + 1)))
          (D.model.pts (σ (k + 1 + 2))) := by
    unfold TilePlacement.angleAt
    exact angle_of_sss (hd (k + 1 + 1) (k + 1)) (hd (k + 1) (k + 1 + 2))
      (hd (k + 1 + 1) (k + 1 + 2)) (hpq (k + 1 + 1) (k + 1) hnek1') (by
        have h2 : (k + 1 + 2 : Fin 3) ≠ k + 1 := (by decide : ∀ x : Fin 3, x + 1 + 2 ≠ x + 1) k
        exact hpq (k + 1 + 2) (k + 1) h2)
  have hshift1 : (k + 1 + 1 : Fin 3) = k + 2 := (by decide : ∀ x : Fin 3, x + 1 + 1 = x + 2) k
  have hshift2 : (k + 1 + 2 : Fin 3) = k := (by decide : ∀ x : Fin 3, x + 1 + 2 = x) k
  have hangk1 : TilePlacement.angleAt (D.tile i) (k + 1)
      = cornerAngle (D.model.pts (σ (k + 2))) (D.model.pts (σ (k + 1))) (D.model.pts (σ k)) := by
    rw [hangk1raw, hshift1, hshift2]
  have hne01 : σ k ≠ σ (k + 1) := fun h => hnek1 (σ.injective h.symm)
  have hne02 : σ k ≠ σ (k + 2) := fun h => hnek2 (σ.injective h.symm)
  have hne12 : σ (k + 1) ≠ σ (k + 2) := by
    intro h; exact (by decide : ∀ x : Fin 3, x + 1 ≠ x + 2) k (σ.injective h)
  have hangval : ∀ m : Fin 3, cornerAngle (D.model.pts (m + 1)) (D.model.pts m)
      (D.model.pts (m + 2)) = (if m = 0 then α else if m = 1 then β else γ) := by
    intro m; fin_cases m
    · simpa using hα'
    · simpa using hβ'
    · simpa using hγ'
  have hangk' : TilePlacement.angleAt (D.tile i) k
      = (if σ k = 0 then α else if σ k = 1 then β else γ) := by
    rw [hangk, cornerAngle_swap_any D.model (σ k) (σ (k + 1)) (σ (k + 2))
      hne01.symm hne02.symm hne12, hangval]
  have hangk1' : TilePlacement.angleAt (D.tile i) (k + 1)
      = (if σ (k + 1) = 0 then α else if σ (k + 1) = 1 then β else γ) := by
    rw [hangk1, cornerAngle_swap_any D.model (σ (k + 1)) (σ (k + 2)) (σ k)
      hne12.symm hne01 hne02.symm, hangval]
  obtain ⟨j0, hj0k, hj0k1⟩ := third_index (σ k) (σ (k + 1)) hne01
  have hlen' : dist ((D.tile i).pts k) ((D.tile i).pts (k + 1))
      = dist (D.model.pts (σ k)) (D.model.pts (σ (k + 1))) := hd k (k + 1)
  have hj0eq' : sideOpp D.model j0 = dist (D.model.pts (σ k)) (D.model.pts (σ (k + 1))) := by
    unfold sideOpp
    rcases opp_eq_of_ne (σ k) (σ (k + 1)) j0 hj0k hj0k1 hne01 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, dist_comm]
  have hjeq : j = j0 := by
    by_contra hne
    exact hscalene j j0 hne ((hlen.symm.trans hlen').trans hj0eq'.symm)
  subst hjeq
  
  have htri3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hval_inj : ∀ x y : Fin 3, x ≠ y →
      (if x = 0 then α else if x = 1 then β else γ) ≠
        (if y = 0 then α else if y = 1 then β else γ) := by
    intro x y hxy
    rcases htri3 x with hx | hx | hx <;> rcases htri3 y with hy | hy | hy <;>
      subst hx <;> subst hy <;> simp at hxy ⊢ <;>
      first | (exact absurd rfl hxy) | exact hαβ | exact hαγ | exact hβγ | exact hαβ.symm | exact hαγ.symm | exact hβγ.symm
  refine ⟨?_, ?_⟩
  · rw [hangk', hown]; exact hval_inj (σ k) j (Ne.symm hj0k)
  · rw [hangk1', hown]; exact hval_inj (σ (k + 1)) j (Ne.symm hj0k1)

theorem a_edge_endpoints (D : CongruentDissection N) (α β γ : ℝ)
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (hscalene : ∀ m m' : Fin 3, m ≠ m' → sideOpp D.model m ≠ sideOpp D.model m')
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (i : Fin N) (k : Fin 3)
    (hlen : dist ((D.tile i).pts k) ((D.tile i).pts (k + 1)) = sideOpp D.model 0) :
    (TilePlacement.angleAt (D.tile i) k = β ∨ TilePlacement.angleAt (D.tile i) k = γ) ∧
    (TilePlacement.angleAt (D.tile i) (k + 1) = β ∨
      TilePlacement.angleAt (D.tile i) (k + 1) = γ) ∧
    TilePlacement.angleAt (D.tile i) k ≠ TilePlacement.angleAt (D.tile i) (k + 1) := by
  obtain ⟨σ, hd⟩ := (D.tiles_congruent i).dist_eq
  have hpq : ∀ x y : Fin 3, x ≠ y → (D.tile i).pts x ≠ (D.tile i).pts y := by
    intro x y hxy heq; exact hxy ((D.tile i).indep.injective heq)
  have hnek1 : (k + 1 : Fin 3) ≠ k := (by decide : ∀ x : Fin 3, x + 1 ≠ x) k
  have hnek2 : (k + 2 : Fin 3) ≠ k := (by decide : ∀ x : Fin 3, x + 2 ≠ x) k
  have hnek1' : (k + 1 + 1 : Fin 3) ≠ k + 1 := (by decide : ∀ x : Fin 3, x + 1 + 1 ≠ x + 1) k
  have hangk : TilePlacement.angleAt (D.tile i) k
      = cornerAngle (D.model.pts (σ (k + 1))) (D.model.pts (σ k)) (D.model.pts (σ (k + 2))) := by
    unfold TilePlacement.angleAt
    exact angle_of_sss (hd (k + 1) k) (hd k (k + 2)) (hd (k + 1) (k + 2))
      (hpq (k + 1) k hnek1) (hpq (k + 2) k hnek2)
  have hangk1raw : TilePlacement.angleAt (D.tile i) (k + 1)
      = cornerAngle (D.model.pts (σ (k + 1 + 1))) (D.model.pts (σ (k + 1)))
          (D.model.pts (σ (k + 1 + 2))) := by
    unfold TilePlacement.angleAt
    exact angle_of_sss (hd (k + 1 + 1) (k + 1)) (hd (k + 1) (k + 1 + 2))
      (hd (k + 1 + 1) (k + 1 + 2)) (hpq (k + 1 + 1) (k + 1) hnek1') (by
        have h2 : (k + 1 + 2 : Fin 3) ≠ k + 1 := (by decide : ∀ x : Fin 3, x + 1 + 2 ≠ x + 1) k
        exact hpq (k + 1 + 2) (k + 1) h2)
  have hshift1 : (k + 1 + 1 : Fin 3) = k + 2 := (by decide : ∀ x : Fin 3, x + 1 + 1 = x + 2) k
  have hshift2 : (k + 1 + 2 : Fin 3) = k := (by decide : ∀ x : Fin 3, x + 1 + 2 = x) k
  have hangk1 : TilePlacement.angleAt (D.tile i) (k + 1)
      = cornerAngle (D.model.pts (σ (k + 2))) (D.model.pts (σ (k + 1))) (D.model.pts (σ k)) := by
    rw [hangk1raw, hshift1, hshift2]
  have hne01 : σ k ≠ σ (k + 1) := fun h => hnek1 (σ.injective h.symm)
  have hne02 : σ k ≠ σ (k + 2) := fun h => hnek2 (σ.injective h.symm)
  have hne12 : σ (k + 1) ≠ σ (k + 2) := by
    intro h; exact (by decide : ∀ x : Fin 3, x + 1 ≠ x + 2) k (σ.injective h)
  have hangval : ∀ m : Fin 3, cornerAngle (D.model.pts (m + 1)) (D.model.pts m)
      (D.model.pts (m + 2)) = (if m = 0 then α else if m = 1 then β else γ) := by
    intro m; fin_cases m
    · simpa using hα'
    · simpa using hβ'
    · simpa using hγ'
  have hangk' : TilePlacement.angleAt (D.tile i) k
      = (if σ k = 0 then α else if σ k = 1 then β else γ) := by
    rw [hangk, cornerAngle_swap_any D.model (σ k) (σ (k + 1)) (σ (k + 2))
      hne01.symm hne02.symm hne12, hangval]
  have hangk1' : TilePlacement.angleAt (D.tile i) (k + 1)
      = (if σ (k + 1) = 0 then α else if σ (k + 1) = 1 then β else γ) := by
    rw [hangk1, cornerAngle_swap_any D.model (σ (k + 1)) (σ (k + 2)) (σ k)
      hne12.symm hne01 hne02.symm, hangval]
  obtain ⟨j0, hj0k, hj0k1⟩ := third_index (σ k) (σ (k + 1)) hne01
  have hlen' : dist ((D.tile i).pts k) ((D.tile i).pts (k + 1))
      = dist (D.model.pts (σ k)) (D.model.pts (σ (k + 1))) := hd k (k + 1)
  have hj0eq' : sideOpp D.model j0 = dist (D.model.pts (σ k)) (D.model.pts (σ (k + 1))) := by
    unfold sideOpp
    rcases opp_eq_of_ne (σ k) (σ (k + 1)) j0 hj0k hj0k1 hne01 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, dist_comm]
  have hjeq : (0 : Fin 3) = j0 := by
    by_contra hne
    exact hscalene 0 j0 hne ((hlen.symm.trans hlen').trans hj0eq'.symm)
  rw [← hjeq] at hj0k hj0k1
  have htri3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hval_inj : ∀ x y : Fin 3, x ≠ y →
      (if x = 0 then α else if x = 1 then β else γ) ≠
        (if y = 0 then α else if y = 1 then β else γ) := by
    intro x y hxy
    rcases htri3 x with hx | hx | hx <;> rcases htri3 y with hy | hy | hy <;>
      subst hx <;> subst hy <;> simp at hxy ⊢ <;>
      first | (exact absurd rfl hxy) | exact hαβ | exact hαγ | exact hβγ | exact hαβ.symm | exact hαγ.symm | exact hβγ.symm
  have hkne : TilePlacement.angleAt (D.tile i) k ≠ α := by
    rw [hangk']; exact hval_inj (σ k) 0 (Ne.symm hj0k)
  have hk1ne : TilePlacement.angleAt (D.tile i) (k + 1) ≠ α := by
    rw [hangk1']; exact hval_inj (σ (k + 1)) 0 (Ne.symm hj0k1)
  have hktri : TilePlacement.angleAt (D.tile i) k = α ∨ TilePlacement.angleAt (D.tile i) k = β ∨
      TilePlacement.angleAt (D.tile i) k = γ := by
    rw [hangk']; rcases htri3 (σ k) with h | h | h <;> rw [h] <;> simp
  have hk1tri : TilePlacement.angleAt (D.tile i) (k + 1) = α ∨
      TilePlacement.angleAt (D.tile i) (k + 1) = β ∨
      TilePlacement.angleAt (D.tile i) (k + 1) = γ := by
    rw [hangk1']; rcases htri3 (σ (k + 1)) with h | h | h <;> rw [h] <;> simp
  refine ⟨hktri.resolve_left hkne, hk1tri.resolve_left hk1ne, ?_⟩
  rw [hangk', hangk1']
  exact hval_inj (σ k) (σ (k + 1)) hne01

theorem b_edge_endpoints (D : CongruentDissection N) (α β γ : ℝ)
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (hscalene : ∀ m m' : Fin 3, m ≠ m' → sideOpp D.model m ≠ sideOpp D.model m')
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (i : Fin N) (k : Fin 3)
    (hlen : dist ((D.tile i).pts k) ((D.tile i).pts (k + 1)) = sideOpp D.model 1) :
    (TilePlacement.angleAt (D.tile i) k = α ∨ TilePlacement.angleAt (D.tile i) k = γ) ∧
    (TilePlacement.angleAt (D.tile i) (k + 1) = α ∨
      TilePlacement.angleAt (D.tile i) (k + 1) = γ) ∧
    TilePlacement.angleAt (D.tile i) k ≠ TilePlacement.angleAt (D.tile i) (k + 1) := by
  obtain ⟨σ, hd⟩ := (D.tiles_congruent i).dist_eq
  have hpq : ∀ x y : Fin 3, x ≠ y → (D.tile i).pts x ≠ (D.tile i).pts y := by
    intro x y hxy heq; exact hxy ((D.tile i).indep.injective heq)
  have hnek1 : (k + 1 : Fin 3) ≠ k := (by decide : ∀ x : Fin 3, x + 1 ≠ x) k
  have hnek2 : (k + 2 : Fin 3) ≠ k := (by decide : ∀ x : Fin 3, x + 2 ≠ x) k
  have hnek1' : (k + 1 + 1 : Fin 3) ≠ k + 1 := (by decide : ∀ x : Fin 3, x + 1 + 1 ≠ x + 1) k
  have hangk : TilePlacement.angleAt (D.tile i) k
      = cornerAngle (D.model.pts (σ (k + 1))) (D.model.pts (σ k)) (D.model.pts (σ (k + 2))) := by
    unfold TilePlacement.angleAt
    exact angle_of_sss (hd (k + 1) k) (hd k (k + 2)) (hd (k + 1) (k + 2))
      (hpq (k + 1) k hnek1) (hpq (k + 2) k hnek2)
  have hangk1raw : TilePlacement.angleAt (D.tile i) (k + 1)
      = cornerAngle (D.model.pts (σ (k + 1 + 1))) (D.model.pts (σ (k + 1)))
          (D.model.pts (σ (k + 1 + 2))) := by
    unfold TilePlacement.angleAt
    exact angle_of_sss (hd (k + 1 + 1) (k + 1)) (hd (k + 1) (k + 1 + 2))
      (hd (k + 1 + 1) (k + 1 + 2)) (hpq (k + 1 + 1) (k + 1) hnek1') (by
        have h2 : (k + 1 + 2 : Fin 3) ≠ k + 1 := (by decide : ∀ x : Fin 3, x + 1 + 2 ≠ x + 1) k
        exact hpq (k + 1 + 2) (k + 1) h2)
  have hshift1 : (k + 1 + 1 : Fin 3) = k + 2 := (by decide : ∀ x : Fin 3, x + 1 + 1 = x + 2) k
  have hshift2 : (k + 1 + 2 : Fin 3) = k := (by decide : ∀ x : Fin 3, x + 1 + 2 = x) k
  have hangk1 : TilePlacement.angleAt (D.tile i) (k + 1)
      = cornerAngle (D.model.pts (σ (k + 2))) (D.model.pts (σ (k + 1))) (D.model.pts (σ k)) := by
    rw [hangk1raw, hshift1, hshift2]
  have hne01 : σ k ≠ σ (k + 1) := fun h => hnek1 (σ.injective h.symm)
  have hne02 : σ k ≠ σ (k + 2) := fun h => hnek2 (σ.injective h.symm)
  have hne12 : σ (k + 1) ≠ σ (k + 2) := by
    intro h; exact (by decide : ∀ x : Fin 3, x + 1 ≠ x + 2) k (σ.injective h)
  have hangval : ∀ m : Fin 3, cornerAngle (D.model.pts (m + 1)) (D.model.pts m)
      (D.model.pts (m + 2)) = (if m = 0 then α else if m = 1 then β else γ) := by
    intro m; fin_cases m
    · simpa using hα'
    · simpa using hβ'
    · simpa using hγ'
  have hangk' : TilePlacement.angleAt (D.tile i) k
      = (if σ k = 0 then α else if σ k = 1 then β else γ) := by
    rw [hangk, cornerAngle_swap_any D.model (σ k) (σ (k + 1)) (σ (k + 2))
      hne01.symm hne02.symm hne12, hangval]
  have hangk1' : TilePlacement.angleAt (D.tile i) (k + 1)
      = (if σ (k + 1) = 0 then α else if σ (k + 1) = 1 then β else γ) := by
    rw [hangk1, cornerAngle_swap_any D.model (σ (k + 1)) (σ (k + 2)) (σ k)
      hne12.symm hne01 hne02.symm, hangval]
  obtain ⟨j0, hj0k, hj0k1⟩ := third_index (σ k) (σ (k + 1)) hne01
  have hlen' : dist ((D.tile i).pts k) ((D.tile i).pts (k + 1))
      = dist (D.model.pts (σ k)) (D.model.pts (σ (k + 1))) := hd k (k + 1)
  have hj0eq' : sideOpp D.model j0 = dist (D.model.pts (σ k)) (D.model.pts (σ (k + 1))) := by
    unfold sideOpp
    rcases opp_eq_of_ne (σ k) (σ (k + 1)) j0 hj0k hj0k1 hne01 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, dist_comm]
  have hjeq : (1 : Fin 3) = j0 := by
    by_contra hne
    exact hscalene 1 j0 hne ((hlen.symm.trans hlen').trans hj0eq'.symm)
  rw [← hjeq] at hj0k hj0k1
  have htri3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hval_inj : ∀ x y : Fin 3, x ≠ y →
      (if x = 0 then α else if x = 1 then β else γ) ≠
        (if y = 0 then α else if y = 1 then β else γ) := by
    intro x y hxy
    rcases htri3 x with hx | hx | hx <;> rcases htri3 y with hy | hy | hy <;>
      subst hx <;> subst hy <;> simp at hxy ⊢ <;>
      first | (exact absurd rfl hxy) | exact hαβ | exact hαγ | exact hβγ | exact hαβ.symm | exact hαγ.symm | exact hβγ.symm
  have hkne : TilePlacement.angleAt (D.tile i) k ≠ β := by
    rw [hangk']; exact hval_inj (σ k) 1 (Ne.symm hj0k)
  have hk1ne : TilePlacement.angleAt (D.tile i) (k + 1) ≠ β := by
    rw [hangk1']; exact hval_inj (σ (k + 1)) 1 (Ne.symm hj0k1)
  have hktri : TilePlacement.angleAt (D.tile i) k = α ∨ TilePlacement.angleAt (D.tile i) k = β ∨
      TilePlacement.angleAt (D.tile i) k = γ := by
    rw [hangk']; rcases htri3 (σ k) with h | h | h <;> rw [h] <;> simp
  have hk1tri : TilePlacement.angleAt (D.tile i) (k + 1) = α ∨
      TilePlacement.angleAt (D.tile i) (k + 1) = β ∨
      TilePlacement.angleAt (D.tile i) (k + 1) = γ := by
    rw [hangk1']; rcases htri3 (σ (k + 1)) with h | h | h <;> rw [h] <;> simp
  refine ⟨?_, ?_, ?_⟩
  · rcases hktri with h | h | h
    · exact Or.inl h
    · exact absurd h hkne
    · exact Or.inr h
  · rcases hk1tri with h | h | h
    · exact Or.inl h
    · exact absurd h hk1ne
    · exact Or.inr h
  · rw [hangk', hangk1']
    exact hval_inj (σ k) (σ (k + 1)) hne01

theorem c_edge_endpoints (D : CongruentDissection N) (α β γ : ℝ)
    (hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (hscalene : ∀ m m' : Fin 3, m ≠ m' → sideOpp D.model m ≠ sideOpp D.model m')
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (i : Fin N) (k : Fin 3)
    (hlen : dist ((D.tile i).pts k) ((D.tile i).pts (k + 1)) = sideOpp D.model 2) :
    (TilePlacement.angleAt (D.tile i) k = α ∨ TilePlacement.angleAt (D.tile i) k = β) ∧
    (TilePlacement.angleAt (D.tile i) (k + 1) = α ∨
      TilePlacement.angleAt (D.tile i) (k + 1) = β) ∧
    TilePlacement.angleAt (D.tile i) k ≠ TilePlacement.angleAt (D.tile i) (k + 1) := by
  obtain ⟨σ, hd⟩ := (D.tiles_congruent i).dist_eq
  have hpq : ∀ x y : Fin 3, x ≠ y → (D.tile i).pts x ≠ (D.tile i).pts y := by
    intro x y hxy heq; exact hxy ((D.tile i).indep.injective heq)
  have hnek1 : (k + 1 : Fin 3) ≠ k := (by decide : ∀ x : Fin 3, x + 1 ≠ x) k
  have hnek2 : (k + 2 : Fin 3) ≠ k := (by decide : ∀ x : Fin 3, x + 2 ≠ x) k
  have hnek1' : (k + 1 + 1 : Fin 3) ≠ k + 1 := (by decide : ∀ x : Fin 3, x + 1 + 1 ≠ x + 1) k
  have hangk : TilePlacement.angleAt (D.tile i) k
      = cornerAngle (D.model.pts (σ (k + 1))) (D.model.pts (σ k)) (D.model.pts (σ (k + 2))) := by
    unfold TilePlacement.angleAt
    exact angle_of_sss (hd (k + 1) k) (hd k (k + 2)) (hd (k + 1) (k + 2))
      (hpq (k + 1) k hnek1) (hpq (k + 2) k hnek2)
  have hangk1raw : TilePlacement.angleAt (D.tile i) (k + 1)
      = cornerAngle (D.model.pts (σ (k + 1 + 1))) (D.model.pts (σ (k + 1)))
          (D.model.pts (σ (k + 1 + 2))) := by
    unfold TilePlacement.angleAt
    exact angle_of_sss (hd (k + 1 + 1) (k + 1)) (hd (k + 1) (k + 1 + 2))
      (hd (k + 1 + 1) (k + 1 + 2)) (hpq (k + 1 + 1) (k + 1) hnek1') (by
        have h2 : (k + 1 + 2 : Fin 3) ≠ k + 1 := (by decide : ∀ x : Fin 3, x + 1 + 2 ≠ x + 1) k
        exact hpq (k + 1 + 2) (k + 1) h2)
  have hshift1 : (k + 1 + 1 : Fin 3) = k + 2 := (by decide : ∀ x : Fin 3, x + 1 + 1 = x + 2) k
  have hshift2 : (k + 1 + 2 : Fin 3) = k := (by decide : ∀ x : Fin 3, x + 1 + 2 = x) k
  have hangk1 : TilePlacement.angleAt (D.tile i) (k + 1)
      = cornerAngle (D.model.pts (σ (k + 2))) (D.model.pts (σ (k + 1))) (D.model.pts (σ k)) := by
    rw [hangk1raw, hshift1, hshift2]
  have hne01 : σ k ≠ σ (k + 1) := fun h => hnek1 (σ.injective h.symm)
  have hne02 : σ k ≠ σ (k + 2) := fun h => hnek2 (σ.injective h.symm)
  have hne12 : σ (k + 1) ≠ σ (k + 2) := by
    intro h; exact (by decide : ∀ x : Fin 3, x + 1 ≠ x + 2) k (σ.injective h)
  have hangval : ∀ m : Fin 3, cornerAngle (D.model.pts (m + 1)) (D.model.pts m)
      (D.model.pts (m + 2)) = (if m = 0 then α else if m = 1 then β else γ) := by
    intro m; fin_cases m
    · simpa using hα'
    · simpa using hβ'
    · simpa using hγ'
  have hangk' : TilePlacement.angleAt (D.tile i) k
      = (if σ k = 0 then α else if σ k = 1 then β else γ) := by
    rw [hangk, cornerAngle_swap_any D.model (σ k) (σ (k + 1)) (σ (k + 2))
      hne01.symm hne02.symm hne12, hangval]
  have hangk1' : TilePlacement.angleAt (D.tile i) (k + 1)
      = (if σ (k + 1) = 0 then α else if σ (k + 1) = 1 then β else γ) := by
    rw [hangk1, cornerAngle_swap_any D.model (σ (k + 1)) (σ (k + 2)) (σ k)
      hne12.symm hne01 hne02.symm, hangval]
  obtain ⟨j0, hj0k, hj0k1⟩ := third_index (σ k) (σ (k + 1)) hne01
  have hlen' : dist ((D.tile i).pts k) ((D.tile i).pts (k + 1))
      = dist (D.model.pts (σ k)) (D.model.pts (σ (k + 1))) := hd k (k + 1)
  have hj0eq' : sideOpp D.model j0 = dist (D.model.pts (σ k)) (D.model.pts (σ (k + 1))) := by
    unfold sideOpp
    rcases opp_eq_of_ne (σ k) (σ (k + 1)) j0 hj0k hj0k1 hne01 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, dist_comm]
  have hjeq : (2 : Fin 3) = j0 := by
    by_contra hne
    exact hscalene 2 j0 hne ((hlen.symm.trans hlen').trans hj0eq'.symm)
  rw [← hjeq] at hj0k hj0k1
  have htri3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  have hval_inj : ∀ x y : Fin 3, x ≠ y →
      (if x = 0 then α else if x = 1 then β else γ) ≠
        (if y = 0 then α else if y = 1 then β else γ) := by
    intro x y hxy
    rcases htri3 x with hx | hx | hx <;> rcases htri3 y with hy | hy | hy <;>
      subst hx <;> subst hy <;> simp at hxy ⊢ <;>
      first | (exact absurd rfl hxy) | exact hαβ | exact hαγ | exact hβγ | exact hαβ.symm | exact hαγ.symm | exact hβγ.symm
  have hkne : TilePlacement.angleAt (D.tile i) k ≠ γ := by
    rw [hangk']; exact hval_inj (σ k) 2 (Ne.symm hj0k)
  have hk1ne : TilePlacement.angleAt (D.tile i) (k + 1) ≠ γ := by
    rw [hangk1']; exact hval_inj (σ (k + 1)) 2 (Ne.symm hj0k1)
  have hktri : TilePlacement.angleAt (D.tile i) k = α ∨ TilePlacement.angleAt (D.tile i) k = β ∨
      TilePlacement.angleAt (D.tile i) k = γ := by
    rw [hangk']; rcases htri3 (σ k) with h | h | h <;> rw [h] <;> simp
  have hk1tri : TilePlacement.angleAt (D.tile i) (k + 1) = α ∨
      TilePlacement.angleAt (D.tile i) (k + 1) = β ∨
      TilePlacement.angleAt (D.tile i) (k + 1) = γ := by
    rw [hangk1']; rcases htri3 (σ (k + 1)) with h | h | h <;> rw [h] <;> simp
  refine ⟨?_, ?_, ?_⟩
  · rcases hktri with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hkne
  · rcases hk1tri with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hk1ne
  · rw [hangk', hangk1']
    exact hval_inj (σ k) (σ (k + 1)) hne01

end Erdos634.Geometry
end PackMod_21_01

section PackMod_21_02
open Erdos634.Geometry Erdos634.CertCoord Erdos634.TranslateDissection Erdos634.CertGeom
open Erdos634.DissectionMap

noncomputable def yFun : Plane →ₗ[ℝ] ℝ where
  toFun p := p 1
  map_add' p q := by simp [PiLp.add_apply]
  map_smul' c p := by simp [PiLp.smul_apply]

theorem yFun_mkPt (x y : ℝ) : yFun (mkPt x y) = y := by
  show mkPt x y 1 = y
  exact mkPt_one x y

theorem yFun_ne_zero : yFun ≠ 0 := by
  intro h
  have h2 : yFun (mkPt 0 1) = 1 := yFun_mkPt 0 1
  rw [h] at h2
  simp at h2

noncomputable def yAff : Plane →ᵃ[ℝ] ℝ := yFun.toAffineMap

theorem yAff_linear_ne_zero : yAff.linear ≠ 0 := yFun_ne_zero

theorem yAff_mkPt (x y : ℝ) : yAff (mkPt x y) = y := yFun_mkPt x y

theorem carrier_yAff_ge (T : Tri) (c : ℝ) (h : ∀ i, c ≤ yAff (T.pts i)) :
    ∀ y ∈ T.carrier, c ≤ yAff y := by
  have hg : ∀ i, 0 ≤ (yAff - AffineMap.const ℝ Plane c) (T.pts i) := by
    intro i
    show 0 ≤ yAff (T.pts i) - c
    linarith [h i]
  have hsub := Tri.carrier_subset_halfplane_affine T (yAff - AffineMap.const ℝ Plane c) hg
  intro y hy
  have h2 : 0 ≤ yAff y - c := hsub y hy
  linarith

theorem carrier_yAff_le (T : Tri) (c : ℝ) (h : ∀ i, yAff (T.pts i) ≤ c) :
    ∀ y ∈ T.carrier, yAff y ≤ c := by
  have hg : ∀ i, 0 ≤ (AffineMap.const ℝ Plane c - yAff) (T.pts i) := by
    intro i
    show 0 ≤ c - yAff (T.pts i)
    linarith [h i]
  have hsub := Tri.carrier_subset_halfplane_affine T (AffineMap.const ℝ Plane c - yAff) hg
  intro y hy
  have h2 : 0 ≤ c - yAff y := hsub y hy
  linarith

theorem apex_corner_disjoint :
    Disjoint (interior (translateCongruentDissection (mkPt 88 (24 * Real.sqrt 15))
        Erdos634.Tiling44Bridge.dissection).target.carrier)
      (interior (translateCongruentDissection (mkPt 176 0)
        Erdos634.Tiling44Bridge.dissection).target.carrier) := by
  refine (interiors_disjoint_of_separating yAff yAff_linear_ne_zero (24 * Real.sqrt 15) ?_ ?_).symm
  · 
    apply carrier_yAff_le _ (24 * Real.sqrt 15)
    intro i
    fin_cases i
    · show yAff ((translateCongruentDissection (mkPt 176 0)
          Erdos634.Tiling44Bridge.dissection).target.pts 0) ≤ _
      rw [corner_copy_pts.1, yAff_mkPt]; norm_num
    · show yAff ((translateCongruentDissection (mkPt 176 0)
          Erdos634.Tiling44Bridge.dissection).target.pts 1) ≤ _
      rw [corner_copy_pts.2.1, yAff_mkPt]; norm_num
    · show yAff ((translateCongruentDissection (mkPt 176 0)
          Erdos634.Tiling44Bridge.dissection).target.pts 2) ≤ _
      rw [corner_copy_pts.2.2, yAff_mkPt]
  · 
    apply carrier_yAff_ge _ (24 * Real.sqrt 15)
    intro i
    fin_cases i
    · show _ ≤ yAff ((translateCongruentDissection (mkPt 88 (24 * Real.sqrt 15))
          Erdos634.Tiling44Bridge.dissection).target.pts 0)
      rw [apex_copy_pts.1, yAff_mkPt]
    · show _ ≤ yAff ((translateCongruentDissection (mkPt 88 (24 * Real.sqrt 15))
          Erdos634.Tiling44Bridge.dissection).target.pts 1)
      rw [apex_copy_pts.2.1, yAff_mkPt]
    · show _ ≤ yAff ((translateCongruentDissection (mkPt 88 (24 * Real.sqrt 15))
          Erdos634.Tiling44Bridge.dissection).target.pts 2)
      rw [apex_copy_pts.2.2, yAff_mkPt]; nlinarith [Real.sqrt_nonneg (15:ℝ)]

theorem v_ycoords :
    yAff Erdos634.PgramTiling22Bridge.v1 = 0 ∧
    yAff Erdos634.PgramTiling22Bridge.v2 = 0 ∧
    yAff Erdos634.PgramTiling22Bridge.v3 = 6 * Real.sqrt 15 ∧
    yAff Erdos634.PgramTiling22Bridge.v4 = 6 * Real.sqrt 15 := by
  have key : ∀ (q : PgramTiling22.Pt) (b : ℤ),
      Erdos634.Z15Real.zy (q : Erdos634.Z15Real.ZPt) = (0, b) →
      yAff (mkPt (Erdos634.Z15Real.toR (Erdos634.Z15Real.zx (q : Erdos634.Z15Real.ZPt)))
          (Erdos634.Z15Real.toR (Erdos634.Z15Real.zy (q : Erdos634.Z15Real.ZPt))))
        = (b:ℝ) * Real.sqrt 15 := by
    intro q b hy
    rw [hy, yAff_mkPt]
    simp only [Erdos634.Z15Real.toR]
    push_cast
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := key PgramTiling22.q1 0 (by decide)
    unfold Erdos634.PgramTiling22Bridge.v1 Erdos634.PgramTiling22Bridge.toZPt
    rw [this]; norm_num
  · have := key PgramTiling22.q2 0 (by decide)
    unfold Erdos634.PgramTiling22Bridge.v2 Erdos634.PgramTiling22Bridge.toZPt
    rw [this]; norm_num
  · have := key PgramTiling22.q3 6 (by decide)
    unfold Erdos634.PgramTiling22Bridge.v3 Erdos634.PgramTiling22Bridge.toZPt
    rw [this]; norm_num
  · have := key PgramTiling22.q4 6 (by decide)
    unfold Erdos634.PgramTiling22Bridge.v4 Erdos634.PgramTiling22Bridge.toZPt
    rw [this]; norm_num

theorem carrier_yBound :
    ∀ p ∈ Erdos634.PgramTiling22Bridge.carrier, 0 ≤ yAff p ∧ yAff p ≤ 6 * Real.sqrt 15 := by
  have hconv : Convex ℝ {p : Plane | 0 ≤ yAff p ∧ yAff p ≤ 6 * Real.sqrt 15} := by
    have heq : {p : Plane | 0 ≤ yAff p ∧ yAff p ≤ 6 * Real.sqrt 15} =
        {p : Plane | 0 ≤ yAff p} ∩ {p : Plane | yAff p ≤ 6 * Real.sqrt 15} := by
      ext p; simp [Set.mem_inter_iff]
    rw [heq]
    apply Convex.inter
    · exact (convex_Ici (0:ℝ)).affine_preimage yAff
    · exact (convex_Iic (6 * Real.sqrt 15)).affine_preimage yAff
  have hsub : ({Erdos634.PgramTiling22Bridge.v1, Erdos634.PgramTiling22Bridge.v2,
      Erdos634.PgramTiling22Bridge.v3, Erdos634.PgramTiling22Bridge.v4} : Set Plane)
      ⊆ {p : Plane | 0 ≤ yAff p ∧ yAff p ≤ 6 * Real.sqrt 15} := by
    have h1 := v_ycoords.1
    have h2 := v_ycoords.2.1
    have h3 := v_ycoords.2.2.1
    have h4 := v_ycoords.2.2.2
    have hpos : (0:ℝ) ≤ 6 * Real.sqrt 15 := by positivity
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨h1.ge, by rw [h1]; exact hpos⟩
    · exact ⟨h2.ge, by rw [h2]; exact hpos⟩
    · exact ⟨by rw [h3]; exact hpos, h3.le⟩
    · exact ⟨by rw [h4]; exact hpos, h4.le⟩
  exact convexHull_min hsub hconv

theorem piece_yBound {t : PgramTiling22.Tri} (ht : t ∈ PgramTiling22.tiles) (i : Fin 3) :
    0 ≤ yAff ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts i) ∧
    yAff ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts i) ≤ 6 * Real.sqrt 15 := by
  apply carrier_yBound
  apply Erdos634.PgramTiling22Bridge.pieceTri_subset_carrier ht
  exact subset_convexHull ℝ _ (Set.mem_range_self i)

theorem yAff_homothety (v p : Plane) (r : ℝ) :
    yAff (AffineMap.homothety v r p) = r * yAff p + (1 - r) * yAff v := by
  rw [AffineMap.homothety_apply, AffineMap.map_vadd, vadd_eq_add]
  have h1 : yAff.linear (r • (p -ᵥ v)) = r * yAff p - r * yAff v := by
    rw [map_smul]
    show r * yFun (p -ᵥ v) = _
    have h2 : yFun (p -ᵥ v) = yAff p - yAff v := by
      show yFun (p - v) = _
      rw [map_sub]
      rfl
    rw [h2]
    ring
  rw [h1]
  ring

theorem yAff_vadd (p w : Plane) : yAff (w +ᵥ p) = yAff w + yAff p := by
  rw [AffineMap.map_vadd, vadd_eq_add]
  rfl

theorem scaledPiece_yBound {t : PgramTiling22.Tri} (ht : t ∈ PgramTiling22.tiles) (i : Fin 3) :
    0 ≤ yAff (Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num)
        ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts i)) ∧
    yAff (Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num)
        ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts i)) ≤ 12 * Real.sqrt 15 := by
  rw [Erdos634.Realizable.homothetyEquiv_apply, yAff_homothety, yAff_mkPt]
  have hb := piece_yBound ht i
  constructor <;> nlinarith [hb.1, hb.2]

theorem column_piece_apex_disjoint {t : PgramTiling22.Tri} (ht : t ∈ PgramTiling22.tiles)
    (w : Plane) (hw : yAff w = 0 ∨ yAff w = 12 * Real.sqrt 15) :
    Disjoint
      (interior (mapTri (AffineEquiv.constVAdd ℝ Plane w)
        (mapTri (Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num))
          (Erdos634.PgramTiling22Bridge.pieceTri ht))).carrier)
      (interior (translateCongruentDissection (mkPt 88 (24 * Real.sqrt 15))
        Erdos634.Tiling44Bridge.dissection).target.carrier) := by
  refine interiors_disjoint_of_separating yAff yAff_linear_ne_zero (24 * Real.sqrt 15) ?_ ?_
  · apply carrier_yAff_le _ (24 * Real.sqrt 15)
    intro i
    show yAff (AffineEquiv.constVAdd ℝ Plane w
      ((Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num))
        ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts i))) ≤ _
    show yAff (w +ᵥ Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num)
        ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts i)) ≤ _
    rw [yAff_vadd]
    have hb := scaledPiece_yBound ht i
    rcases hw with hw | hw <;> rw [hw] <;> linarith [hb.2]
  · apply carrier_yAff_ge _ (24 * Real.sqrt 15)
    intro i
    fin_cases i
    · show _ ≤ yAff ((translateCongruentDissection (mkPt 88 (24 * Real.sqrt 15))
          Erdos634.Tiling44Bridge.dissection).target.pts 0)
      rw [apex_copy_pts.1, yAff_mkPt]
    · show _ ≤ yAff ((translateCongruentDissection (mkPt 88 (24 * Real.sqrt 15))
          Erdos634.Tiling44Bridge.dissection).target.pts 1)
      rw [apex_copy_pts.2.1, yAff_mkPt]
    · show _ ≤ yAff ((translateCongruentDissection (mkPt 88 (24 * Real.sqrt 15))
          Erdos634.Tiling44Bridge.dissection).target.pts 2)
      rw [apex_copy_pts.2.2, yAff_mkPt]; nlinarith [Real.sqrt_nonneg (15:ℝ)]

theorem placed_pieces_interiors_disjoint {A B : PgramTiling22.Tri}
    (hA : A ∈ PgramTiling22.tiles) (hB : B ∈ PgramTiling22.tiles) (hne : A ≠ B) (w : Plane) :
    Disjoint
      (interior (mapTri (AffineEquiv.constVAdd ℝ Plane w)
        (mapTri (Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num))
          (Erdos634.PgramTiling22Bridge.pieceTri hA))).carrier)
      (interior (mapTri (AffineEquiv.constVAdd ℝ Plane w)
        (mapTri (Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num))
          (Erdos634.PgramTiling22Bridge.pieceTri hB))).carrier) :=
  mapTri_mapTri_interiors_disjoint _ _
    (Erdos634.PgramTiling22Bridge.pieces_interiors_disjoint hA hB hne)

theorem translated_tiling44_interiors_disjoint (v : Plane)
    {i j : Fin Tiling44.tiles.length} (hij : i ≠ j) :
    Disjoint (interior ((translateCongruentDissection v
        Erdos634.Tiling44Bridge.dissection).tile i).carrier)
      (interior ((translateCongruentDissection v
        Erdos634.Tiling44Bridge.dissection).tile j).carrier) := by
  simp only [translateCongruentDissection_tile]
  exact mapTri_interiors_disjoint _ (Erdos634.Tiling44Bridge.dissection.interiors_disjoint hij)

noncomputable def xFun : Plane →ₗ[ℝ] ℝ where
  toFun p := p 0
  map_add' p q := by simp [PiLp.add_apply]
  map_smul' c p := by simp [PiLp.smul_apply]

theorem xFun_mkPt (x y : ℝ) : xFun (mkPt x y) = x := by
  show mkPt x y 0 = x
  exact mkPt_zero x y

noncomputable def gFun : Plane →ₗ[ℝ] ℝ := (24 * Real.sqrt 15) • xFun - (88:ℝ) • yFun

theorem gFun_mkPt (x y : ℝ) : gFun (mkPt x y) = 24 * Real.sqrt 15 * x - 88 * y := by
  simp only [gFun, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, xFun_mkPt, yFun_mkPt]

theorem gFun_ne_zero : gFun ≠ 0 := by
  intro h
  have h2 : gFun (mkPt 1 0) = 24 * Real.sqrt 15 := by rw [gFun_mkPt]; ring
  rw [h] at h2
  simp only [LinearMap.zero_apply] at h2
  have hpos : (0:ℝ) < 24 * Real.sqrt 15 := by positivity
  linarith

noncomputable def gAff : Plane →ᵃ[ℝ] ℝ := gFun.toAffineMap

theorem gAff_linear_ne_zero : gAff.linear ≠ 0 := gFun_ne_zero

theorem gAff_mkPt (x y : ℝ) : gAff (mkPt x y) = 24 * Real.sqrt 15 * x - 88 * y := gFun_mkPt x y

theorem gAff_homothety (v p : Plane) (r : ℝ) :
    gAff (AffineMap.homothety v r p) = r * gAff p + (1 - r) * gAff v := by
  rw [AffineMap.homothety_apply, AffineMap.map_vadd, vadd_eq_add]
  have h1 : gAff.linear (r • (p -ᵥ v)) = r * gAff p - r * gAff v := by
    rw [map_smul]
    show r * gFun (p -ᵥ v) = _
    have h2 : gFun (p -ᵥ v) = gAff p - gAff v := by
      show gFun (p - v) = _
      rw [map_sub]
      rfl
    rw [h2]
    ring
  rw [h1]
  ring

theorem gAff_vadd (p w : Plane) : gAff (w +ᵥ p) = gAff w + gAff p := by
  rw [AffineMap.map_vadd, vadd_eq_add]
  rfl

theorem v_gcoords :
    gAff Erdos634.PgramTiling22Bridge.v1 = 0 ∧
    gAff Erdos634.PgramTiling22Bridge.v2 = 1056 * Real.sqrt 15 ∧
    gAff Erdos634.PgramTiling22Bridge.v3 = 1056 * Real.sqrt 15 ∧
    gAff Erdos634.PgramTiling22Bridge.v4 = 0 := by
  have key : ∀ (q : PgramTiling22.Pt) (a b : ℤ),
      Erdos634.Z15Real.zx (q : Erdos634.Z15Real.ZPt) = (a, 0) →
      Erdos634.Z15Real.zy (q : Erdos634.Z15Real.ZPt) = (0, b) →
      gAff (mkPt (Erdos634.Z15Real.toR (Erdos634.Z15Real.zx (q : Erdos634.Z15Real.ZPt)))
          (Erdos634.Z15Real.toR (Erdos634.Z15Real.zy (q : Erdos634.Z15Real.ZPt))))
        = 24 * (a:ℝ) * Real.sqrt 15 - 88 * (b:ℝ) * Real.sqrt 15 := by
    intro q a b hx hy
    rw [hx, hy, gAff_mkPt]
    simp only [Erdos634.Z15Real.toR]
    push_cast
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := key PgramTiling22.q1 0 0 (by decide) (by decide)
    unfold Erdos634.PgramTiling22Bridge.v1 Erdos634.PgramTiling22Bridge.toZPt
    rw [this]; ring
  · have := key PgramTiling22.q2 44 0 (by decide) (by decide)
    unfold Erdos634.PgramTiling22Bridge.v2 Erdos634.PgramTiling22Bridge.toZPt
    rw [this]; ring
  · have := key PgramTiling22.q3 66 6 (by decide) (by decide)
    unfold Erdos634.PgramTiling22Bridge.v3 Erdos634.PgramTiling22Bridge.toZPt
    rw [this]; ring
  · have := key PgramTiling22.q4 22 6 (by decide) (by decide)
    unfold Erdos634.PgramTiling22Bridge.v4 Erdos634.PgramTiling22Bridge.toZPt
    rw [this]; ring

theorem carrier_gBound :
    ∀ p ∈ Erdos634.PgramTiling22Bridge.carrier, 0 ≤ gAff p ∧ gAff p ≤ 1056 * Real.sqrt 15 := by
  have hconv : Convex ℝ {p : Plane | 0 ≤ gAff p ∧ gAff p ≤ 1056 * Real.sqrt 15} := by
    have heq : {p : Plane | 0 ≤ gAff p ∧ gAff p ≤ 1056 * Real.sqrt 15} =
        {p : Plane | 0 ≤ gAff p} ∩ {p : Plane | gAff p ≤ 1056 * Real.sqrt 15} := by
      ext p; simp [Set.mem_inter_iff]
    rw [heq]
    apply Convex.inter
    · exact (convex_Ici (0:ℝ)).affine_preimage gAff
    · exact (convex_Iic (1056 * Real.sqrt 15)).affine_preimage gAff
  have hsub : ({Erdos634.PgramTiling22Bridge.v1, Erdos634.PgramTiling22Bridge.v2,
      Erdos634.PgramTiling22Bridge.v3, Erdos634.PgramTiling22Bridge.v4} : Set Plane)
      ⊆ {p : Plane | 0 ≤ gAff p ∧ gAff p ≤ 1056 * Real.sqrt 15} := by
    have h1 := v_gcoords.1
    have h2 := v_gcoords.2.1
    have h3 := v_gcoords.2.2.1
    have h4 := v_gcoords.2.2.2
    have hpos : (0:ℝ) ≤ 1056 * Real.sqrt 15 := by positivity
    intro p hp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · exact ⟨h1.ge, by rw [h1]; exact hpos⟩
    · exact ⟨by rw [h2]; exact hpos, h2.le⟩
    · exact ⟨by rw [h3]; exact hpos, h3.le⟩
    · exact ⟨h4.ge, by rw [h4]; exact hpos⟩
  exact convexHull_min hsub hconv

theorem piece_gBound {t : PgramTiling22.Tri} (ht : t ∈ PgramTiling22.tiles) (i : Fin 3) :
    0 ≤ gAff ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts i) ∧
    gAff ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts i) ≤ 1056 * Real.sqrt 15 := by
  apply carrier_gBound
  apply Erdos634.PgramTiling22Bridge.pieceTri_subset_carrier ht
  exact subset_convexHull ℝ _ (Set.mem_range_self i)

theorem scaledPiece_gBound {t : PgramTiling22.Tri} (ht : t ∈ PgramTiling22.tiles) (i : Fin 3) :
    0 ≤ gAff (Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num)
        ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts i)) ∧
    gAff (Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num)
        ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts i)) ≤ 2112 * Real.sqrt 15 := by
  rw [Erdos634.Realizable.homothetyEquiv_apply, gAff_homothety, gAff_mkPt]
  have hb := piece_gBound ht i
  constructor <;> nlinarith [hb.1, hb.2]

theorem carrier_gAff_ge (T : Tri) (c : ℝ) (h : ∀ i, c ≤ gAff (T.pts i)) :
    ∀ y ∈ T.carrier, c ≤ gAff y := by
  have hg : ∀ i, 0 ≤ (gAff - AffineMap.const ℝ Plane c) (T.pts i) := by
    intro i
    show 0 ≤ gAff (T.pts i) - c
    linarith [h i]
  have hsub := Tri.carrier_subset_halfplane_affine T (gAff - AffineMap.const ℝ Plane c) hg
  intro y hy
  have h2 : 0 ≤ gAff y - c := hsub y hy
  linarith

theorem carrier_gAff_le (T : Tri) (c : ℝ) (h : ∀ i, gAff (T.pts i) ≤ c) :
    ∀ y ∈ T.carrier, gAff y ≤ c := by
  have hg : ∀ i, 0 ≤ (AffineMap.const ℝ Plane c - gAff) (T.pts i) := by
    intro i
    show 0 ≤ c - gAff (T.pts i)
    linarith [h i]
  have hsub := Tri.carrier_subset_halfplane_affine T (AffineMap.const ℝ Plane c - gAff) hg
  intro y hy
  have h2 : 0 ≤ c - gAff y := hsub y hy
  linarith

theorem column_piece_corner_disjoint {t : PgramTiling22.Tri} (ht : t ∈ PgramTiling22.tiles)
    (w : Plane) (hw : gAff w = 0 ∨ gAff w = 2112 * Real.sqrt 15) :
    Disjoint
      (interior (mapTri (AffineEquiv.constVAdd ℝ Plane w)
        (mapTri (Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num))
          (Erdos634.PgramTiling22Bridge.pieceTri ht))).carrier)
      (interior (translateCongruentDissection (mkPt 176 0)
        Erdos634.Tiling44Bridge.dissection).target.carrier) := by
  refine interiors_disjoint_of_separating gAff gAff_linear_ne_zero (4224 * Real.sqrt 15) ?_ ?_
  · apply carrier_gAff_le _ (4224 * Real.sqrt 15)
    intro i
    show gAff (AffineEquiv.constVAdd ℝ Plane w
      ((Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num))
        ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts i))) ≤ _
    show gAff (w +ᵥ Erdos634.Realizable.homothetyEquiv (mkPt 0 0) 2 (by norm_num)
        ((Erdos634.PgramTiling22Bridge.pieceTri ht).pts i)) ≤ _
    rw [gAff_vadd]
    have hb := scaledPiece_gBound ht i
    rcases hw with hw | hw <;> rw [hw] <;> linarith [hb.2]
  · apply carrier_gAff_ge _ (4224 * Real.sqrt 15)
    intro i
    have key : ∀ (k : Fin 3) (a b : ℤ),
        (Erdos634.Z15Real.zx (Erdos634.Tiling44Bridge.toZPt
            (![Tiling44.t1 Tiling44.target, Tiling44.t2 Tiling44.target,
              Tiling44.t3 Tiling44.target] k)) = (a, 0) ∧
         Erdos634.Z15Real.zy (Erdos634.Tiling44Bridge.toZPt
            (![Tiling44.t1 Tiling44.target, Tiling44.t2 Tiling44.target,
              Tiling44.t3 Tiling44.target] k)) = (0, b)) →
        gAff ((translateCongruentDissection (mkPt 176 0)
          Erdos634.Tiling44Bridge.dissection).target.pts k)
          = 4224 * Real.sqrt 15 + (24 * (a:ℝ) * Real.sqrt 15 - 88 * (b:ℝ) * Real.sqrt 15) := by
      intro k a b ⟨hx, hy⟩
      show gAff ((translateCongruentDissection (mkPt 176 0)
        Erdos634.Tiling44Bridge.dissection).target.pts k) = _
      have hshow : (translateCongruentDissection (mkPt 176 0)
          Erdos634.Tiling44Bridge.dissection).target.pts k
          = (transEquiv (mkPt 176 0)).toAffineEquiv (Erdos634.Tiling44Bridge.targetTri.pts k) := rfl
      rw [hshow, Erdos634.Tiling44Bridge.targetTri_pts_eq k, hx, hy]
      show gAff (mkPt 176 0 + mkPt (Erdos634.Z15Real.toR (a,0)) (Erdos634.Z15Real.toR (0,b))) = _
      have hadd : mkPt (176:ℝ) 0 + mkPt (Erdos634.Z15Real.toR (a,0)) (Erdos634.Z15Real.toR (0,b))
          = mkPt (176 + Erdos634.Z15Real.toR (a,0)) (Erdos634.Z15Real.toR (0,b)) := by
        ext j; fin_cases j <;> simp [PiLp.add_apply, mkPt_zero, mkPt_one]
      rw [hadd, gAff_mkPt]
      simp only [Erdos634.Z15Real.toR]
      push_cast
      ring
    fin_cases i
    · show 4224 * Real.sqrt 15 ≤ gAff ((translateCongruentDissection (mkPt 176 0)
          Erdos634.Tiling44Bridge.dissection).target.pts 0)
      have := key 0 0 0 (by constructor <;> decide); rw [this]; push_cast; nlinarith [Real.sqrt_nonneg (15:ℝ)]
    · show 4224 * Real.sqrt 15 ≤ gAff ((translateCongruentDissection (mkPt 176 0)
          Erdos634.Tiling44Bridge.dissection).target.pts 1)
      have := key 1 176 0 (by constructor <;> decide); rw [this]; push_cast; nlinarith [Real.sqrt_nonneg (15:ℝ)]
    · show 4224 * Real.sqrt 15 ≤ gAff ((translateCongruentDissection (mkPt 176 0)
          Erdos634.Tiling44Bridge.dissection).target.pts 2)
      have := key 2 88 24 (by constructor <;> decide); rw [this]; push_cast; nlinarith [Real.sqrt_nonneg (15:ℝ)]
end PackMod_21_02

section PackMod_21_03
open scoped Classical
open Finset

namespace Erdos634.Geometry

theorem sq16_cases (x k : ℤ) (h : x ^ 2 - 16 = k ^ 2) :
    x = 5 ∨ x = 4 ∨ x = -4 ∨ x = -5 := by
  have hfact : (x - k) * (x + k) = 16 := by linear_combination h
  have hu : (x - k) ∣ (16 : ℤ) := ⟨x + k, hfact.symm⟩
  have hub : x - k ≤ 16 := Int.le_of_dvd (by norm_num) hu
  have hlb : -16 ≤ x - k := by
    have h2 : -(x - k) ≤ 16 := Int.le_of_dvd (by norm_num) (neg_dvd.mpr hu)
    linarith
  set d := x - k with hd
  interval_cases d <;> omega

theorem not_sq_Np1Np9 (N : ℤ) (hN : 1 ≤ N) (k : ℤ) : (N + 1) * (N + 9) ≠ k ^ 2 := by
  intro hk
  have heq : (N + 5) ^ 2 - 16 = k ^ 2 := by
    have e : (N + 5) ^ 2 - 16 = (N + 1) * (N + 9) := by ring
    rw [e, hk]
  rcases sq16_cases (N + 5) k heq with h1 | h2 | h3 | h4 <;> omega

theorem sq_Nm1Nm9_cases (N : ℤ) (hN : 1 ≤ N) (k : ℤ) (h : (N - 1) * (N - 9) = k ^ 2) :
    N = 1 ∨ N = 9 ∨ N = 10 := by
  have heq : (N - 5) ^ 2 - 16 = k ^ 2 := by
    have e : (N - 5) ^ 2 - 16 = (N - 1) * (N - 9) := by ring
    rw [e, h]
  rcases sq16_cases (N - 5) k heq with h1 | h2 | h3 | h4 <;> omega

theorem not_isSquare_nat_Np1Np9 (N : ℕ) (hN : 1 ≤ N) : ¬ IsSquare ((N + 1) * (N + 9)) := by
  rintro ⟨k, hk⟩
  have hZ : ((N : ℤ) + 1) * ((N : ℤ) + 9) = (k : ℤ) ^ 2 := by
    have hk' : ((N + 1) * (N + 9) : ℤ) = (k : ℤ) * (k : ℤ) := by exact_mod_cast hk
    rw [hk']; ring
  exact not_sq_Np1Np9 (N : ℤ) (by exact_mod_cast hN) (k : ℤ) hZ

example : ¬ IsSquare ((11 + 1) * (11 + 9)) := not_isSquare_nat_Np1Np9 11 (by norm_num)

example : (9:ℤ) = 1 ∨ (9:ℤ) = 9 ∨ (9:ℤ) = 10 :=
  sq_Nm1Nm9_cases 9 (by norm_num) 0 (by norm_num)

theorem uniform_sign_pos {N : ℕ} (ε : Fin N → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hsum : ∑ i, ε i = (N : ℤ)) : ∀ i, ε i = 1 := by
  intro i0
  by_contra hcon
  have hi0' : ε i0 = -1 := (hε i0).resolve_left hcon
  have hle : ∀ i ∈ (univ : Finset (Fin N)), ε i ≤ (1 : ℤ) :=
    fun i _ => (hε i).elim le_of_eq (fun h => by omega)
  have hlt : ∑ i, ε i < ∑ _i : Fin N, (1 : ℤ) :=
    Finset.sum_lt_sum hle ⟨i0, mem_univ _, by omega⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    at hlt
  omega

theorem uniform_sign_neg {N : ℕ} (ε : Fin N → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1)
    (hsum : ∑ i, ε i = -(N : ℤ)) : ∀ i, ε i = -1 := by
  intro i0
  by_contra hcon
  have hi0' : ε i0 = 1 := (hε i0).resolve_right hcon
  have hle : ∀ i ∈ (univ : Finset (Fin N)), (-1 : ℤ) ≤ ε i :=
    fun i _ => (hε i).elim (fun h => by omega) ge_of_eq
  have hlt : ∑ _i : Fin N, (-1 : ℤ) < ∑ i, ε i :=
    Finset.sum_lt_sum hle ⟨i0, mem_univ _, by omega⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    neg_mul] at hlt
  omega

example : ∀ i : Fin 3, (fun _ => (1:ℤ)) i = 1 :=
  uniform_sign_pos (N := 3) (fun _ => 1) (fun _ => Or.inl rfl) (by decide)

section ClosedForms

variable {N : ℕ}

theorem Row5.twoPiThree_closedForms (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.TwoPiThreeData α a b c)
    (hP : ∀ k, D.target.angleAt k = Real.pi / 3) (hNp : N.Prime) :
    2 * (N : ℝ) * c = D.target.oppLen 0 * ((N : ℝ) + 3) ∧
      (2 * (N : ℝ) * (a - b) = D.target.oppLen 0 * ((N : ℝ) - 3)
        ∨ 2 * (N : ℝ) * (a - b) = D.target.oppLen 0 * (3 - (N : ℝ))) ∧
      4 * (N : ℝ) ^ 2 * (a + b) ^ 2
        = D.target.oppLen 0 ^ 2 * ((N : ℝ) + 1) * ((N : ℝ) + 9) := by
  obtain ⟨s, t, -, -, hs1, hsN, ht1, htN, hSeq1, hSeq2, harea, hst, hpin⟩ :=
    Row5.theoremE_twoPiThree D hα h hP
  set S := D.target.oppLen 0
  rcases hpin hNp with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · subst hs; subst ht
    have eq1 : c + a - b = S := by
      have h := hSeq1; push_cast at h; linarith
    have eq2 : (N : ℝ) * (c + b - a) = 3 * S := by exact_mod_cast hSeq2
    have hc2 : 2 * (N : ℝ) * c = S * ((N : ℝ) + 3) := by linear_combination (N : ℝ) * eq1 + eq2
    have hD : 2 * (N : ℝ) * (a - b) = S * ((N : ℝ) - 3) := by linear_combination (N : ℝ) * eq1 - eq2
    have hD2 : 4 * (N : ℝ) ^ 2 * (a - b) ^ 2 = S ^ 2 * ((N : ℝ) - 3) ^ 2 := by
      rw [show (4 * (N : ℝ) ^ 2 * (a - b) ^ 2) = (2 * (N : ℝ) * (a - b)) ^ 2 by ring,
        show S ^ 2 * ((N : ℝ) - 3) ^ 2 = (S * ((N : ℝ) - 3)) ^ 2 by ring, hD]
    exact ⟨hc2, Or.inl hD, by linear_combination hD2 - 16 * (N : ℝ) * harea⟩
  · subst hs; subst ht
    have eq1 : (N : ℝ) * (c + a - b) = 3 * S := by exact_mod_cast hSeq1
    have eq2 : c + b - a = S := by
      have h := hSeq2; push_cast at h; linarith
    have hc2 : 2 * (N : ℝ) * c = S * ((N : ℝ) + 3) := by linear_combination eq1 + (N : ℝ) * eq2
    have hD : 2 * (N : ℝ) * (a - b) = S * (3 - (N : ℝ)) := by linear_combination eq1 - (N : ℝ) * eq2
    have hD2 : 4 * (N : ℝ) ^ 2 * (a - b) ^ 2 = S ^ 2 * ((N : ℝ) - 3) ^ 2 := by
      rw [show (4 * (N : ℝ) ^ 2 * (a - b) ^ 2) = (2 * (N : ℝ) * (a - b)) ^ 2 by ring,
        show S ^ 2 * ((N : ℝ) - 3) ^ 2 = (S * (3 - (N : ℝ))) ^ 2 by ring, hD]
    exact ⟨hc2, Or.inr hD, by linear_combination hD2 - 16 * (N : ℝ) * harea⟩

theorem Row5.sixty_closedForms (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.SixtyData α a b c)
    (hP : ∀ k, D.target.angleAt k = Real.pi / 3) (hNp : N.Prime) (hN3 : 3 < N) :
    2 * (N : ℝ) * (a + b) = D.target.oppLen 0 * ((N : ℝ) + 3) ∧
      2 * (N : ℝ) * c = D.target.oppLen 0 * ((N : ℝ) - 3) ∧
      4 * (N : ℝ) ^ 2 * (a - b) ^ 2
        = D.target.oppLen 0 ^ 2 * ((N : ℝ) - 1) * ((N : ℝ) - 9) := by
  obtain ⟨m₁, m₂, -, -, hm1, hm1N, hm2, hm2N, hSeq1, hSeq2, harea, hprod, hlt, hpin⟩ :=
    Row5.theoremE_sixty D hα h hP
  set S := D.target.oppLen 0
  obtain ⟨ha, hb⟩ := hpin hNp hN3
  subst ha; subst hb
  have eq1 : (N : ℝ) * (a + b - c) = 3 * S := by exact_mod_cast hSeq1
  have eq2 : a + b + c = S := by
    have h := hSeq2; push_cast at h; linarith
  have hc2 : 2 * (N : ℝ) * c = S * ((N : ℝ) - 3) := by linear_combination (N : ℝ) * eq2 - eq1
  have hab2 : 2 * (N : ℝ) * (a + b) = S * ((N : ℝ) + 3) := by
    linear_combination 2 * (N : ℝ) * eq2 - hc2
  have hab_sq : 4 * (N : ℝ) ^ 2 * (a + b) ^ 2 = S ^ 2 * ((N : ℝ) + 3) ^ 2 := by
    rw [show (4 * (N : ℝ) ^ 2 * (a + b) ^ 2) = (2 * (N : ℝ) * (a + b)) ^ 2 by ring,
      show S ^ 2 * ((N : ℝ) + 3) ^ 2 = (S * ((N : ℝ) + 3)) ^ 2 by ring, hab2]
  exact ⟨hab2, hc2, by linear_combination hab_sq + 16 * (N : ℝ) * harea⟩

end ClosedForms

theorem Row5.twoPiThree_forces_le_three {N : ℕ} {a b c S : ℝ} (hNp : N.Prime)
    (hc2 : 2 * (N : ℝ) * c = S * ((N : ℝ) + 3))
    (hD : 2 * (N : ℝ) * (a - b) = S * ((N : ℝ) - 3)
      ∨ 2 * (N : ℝ) * (a - b) = S * (3 - (N : ℝ)))
    (hab2 : 4 * (N : ℝ) ^ 2 * (a + b) ^ 2 = S ^ 2 * ((N : ℝ) + 1) * ((N : ℝ) + 9))
    (hS0 : 0 < S) (haPos : 0 < a) (hbPos : 0 < b) (p q r : ℤ)
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hside : S = p * a + q * b + r * c) : N ≤ 3 := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNp.pos
  have hSne : S ≠ 0 := ne_of_gt hS0
  
  have hxirr : Irrational (2 * (N : ℝ) * (a + b) / S) := by
    have hnotsq : ¬ IsSquare ((N + 1) * (N + 9)) := not_isSquare_nat_Np1Np9 N hNp.pos
    have hirr0 : Irrational (Real.sqrt (((N + 1) * (N + 9) : ℕ) : ℝ)) :=
      irrational_sqrt_natCast_iff.mpr hnotsq
    have hxsq : (2 * (N : ℝ) * (a + b) / S) ^ 2 = (((N + 1) * (N + 9) : ℕ) : ℝ) := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hSne)]
      push_cast
      linear_combination hab2
    have hxnn : 0 ≤ 2 * (N : ℝ) * (a + b) / S := by positivity
    have hxeq : 2 * (N : ℝ) * (a + b) / S = Real.sqrt (((N + 1) * (N + 9) : ℕ) : ℝ) := by
      rw [← Real.sqrt_sq hxnn, hxsq]
    rwa [hxeq]
  
  
  have hpq0 : p + q = 0 := by
    rcases hD with hD | hD
    · set M : ℤ := 4 * (N : ℤ) - (p - q) * ((N : ℤ) - 3) - 2 * r * ((N : ℤ) + 3) with hMdef
      have heqM : ((p : ℝ) + q) * (2 * (N : ℝ) * (a + b)) = S * (M : ℝ) := by
        have hMcast : (M : ℝ) = 4 * (N : ℝ) - ((p : ℝ) - q) * ((N : ℝ) - 3)
            - 2 * (r : ℝ) * ((N : ℝ) + 3) := by rw [hMdef]; push_cast; ring
        rw [hMcast]
        linear_combination (-4 * (N : ℝ)) * hside - ((p : ℝ) - q) * hD - 2 * (r : ℝ) * hc2
      by_contra hne
      have hnz : ((p : ℝ) + q) ≠ 0 := by exact_mod_cast hne
      apply hxirr
      refine ⟨(M : ℚ) / ((p : ℚ) + q), ?_⟩
      push_cast
      rw [div_eq_div_iff hnz hSne]
      linear_combination -heqM
    · set M : ℤ := 4 * (N : ℤ) - (q - p) * ((N : ℤ) - 3) - 2 * r * ((N : ℤ) + 3) with hMdef
      have heqM : ((p : ℝ) + q) * (2 * (N : ℝ) * (a + b)) = S * (M : ℝ) := by
        have hMcast : (M : ℝ) = 4 * (N : ℝ) - ((q : ℝ) - p) * ((N : ℝ) - 3)
            - 2 * (r : ℝ) * ((N : ℝ) + 3) := by rw [hMdef]; push_cast; ring
        rw [hMcast]
        linear_combination (-4 * (N : ℝ)) * hside + ((q : ℝ) - p) * hD - 2 * (r : ℝ) * hc2
      by_contra hne
      have hnz : ((p : ℝ) + q) ≠ 0 := by exact_mod_cast hne
      apply hxirr
      refine ⟨(M : ℚ) / ((p : ℚ) + q), ?_⟩
      push_cast
      rw [div_eq_div_iff hnz hSne]
      linear_combination -heqM
  have hp0' : p = 0 := by omega
  have hq0' : q = 0 := by omega
  subst hp0'; subst hq0'
  have hrS : S = r * c := by rw [hside]; push_cast; ring
  have hr0 : r ≠ 0 := by
    rintro h0; rw [h0] at hrS; simp at hrS; linarith
  have hcne : c ≠ 0 := by rintro h0; rw [h0, mul_zero] at hrS; exact hSne hrS
  
  have hc2' : 2 * (N : ℝ) * c = ((r : ℝ) * c) * ((N : ℝ) + 3) := by rw [hrS] at hc2; exact hc2
  have hc2'' : (2 * (N : ℝ)) * c = ((r : ℝ) * ((N : ℝ) + 3)) * c := by linear_combination hc2'
  have hrform : 2 * (N : ℝ) = (r : ℝ) * ((N : ℝ) + 3) := mul_right_cancel₀ hcne hc2''
  have hrZ : 2 * (N : ℤ) = r * ((N : ℤ) + 3) := by exact_mod_cast hrform
  have hdvd : ((N : ℤ) + 3) ∣ 6 := ⟨2 - r, by linear_combination -hrZ⟩
  have hle : (N : ℤ) + 3 ≤ 6 := Int.le_of_dvd (by norm_num) hdvd
  omega

theorem Row5.sixty_forces_not_gt_three {N : ℕ} {a b c S : ℝ} (hNp : N.Prime) (hN3 : 3 < N)
    (hab2 : 2 * (N : ℝ) * (a + b) = S * ((N : ℝ) + 3))
    (hfin2 : 4 * (N : ℝ) ^ 2 * (a - b) ^ 2 = S ^ 2 * ((N : ℝ) - 1) * ((N : ℝ) - 9))
    (hS0 : 0 < S) (p q r : ℤ) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hside : S = p * a + q * b + r * c) (hr0 : r = 0) : False := by
  subst hr0
  have hside2 : S = p * a + q * b := by rw [hside]; push_cast; ring
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNp.pos
  have hSne : S ≠ 0 := ne_of_gt hS0
  
  have hnn : (0 : ℝ) ≤ ((N : ℝ) - 1) * ((N : ℝ) - 9) := by
    have h1 : (0 : ℝ) ≤ 4 * (N : ℝ) ^ 2 * (a - b) ^ 2 := by positivity
    have h2 : (0 : ℝ) ≤ S ^ 2 * (((N : ℝ) - 1) * ((N : ℝ) - 9)) := by
      have := hfin2; nlinarith [h1]
    have hS2 : 0 < S ^ 2 := by positivity
    by_contra hcon
    push_neg at hcon
    have : S ^ 2 * (((N : ℝ) - 1) * ((N : ℝ) - 9)) < 0 := mul_neg_of_pos_of_neg hS2 hcon
    linarith
  have hnnZ : (0 : ℤ) ≤ ((N : ℤ) - 1) * ((N : ℤ) - 9) := by exact_mod_cast hnn
  have hN9 : N ≠ 9 := by rintro rfl; exact absurd hNp (by decide)
  have hN10 : N ≠ 10 := by rintro rfl; exact absurd hNp (by decide)
  have hN11 : 11 ≤ N := by
    by_contra hcon
    push_neg at hcon
    have hle10 : (N : ℤ) ≤ 10 := by exact_mod_cast Nat.lt_succ_iff.mp hcon
    have hNge : 3 < (N : ℤ) := by exact_mod_cast hN3
    interval_cases N <;> omega
  have h1N : (1 : ℕ) ≤ N := by omega
  have h9N : (9 : ℕ) ≤ N := by omega
  
  have hxirr : Irrational (2 * (N : ℝ) * (a - b) / S) := by
    have hcases : ¬ ((N : ℤ) = 1 ∨ (N : ℤ) = 9 ∨ (N : ℤ) = 10) := by omega
    have hnotsq : ¬ IsSquare ((N - 1) * (N - 9)) := by
      rintro ⟨k, hk⟩
      have hZ : ((N : ℤ) - 1) * ((N : ℤ) - 9) = (k : ℤ) ^ 2 := by
        have hk' : (((N - 1) * (N - 9) : ℕ) : ℤ) = (k : ℤ) * (k : ℤ) := by exact_mod_cast hk
        have hNsub : (((N - 1) * (N - 9) : ℕ) : ℤ) = ((N : ℤ) - 1) * ((N : ℤ) - 9) := by
          rw [Nat.cast_mul, Nat.cast_sub h1N, Nat.cast_sub h9N]; push_cast; ring
        rw [← hNsub, hk']; ring
      exact hcases (sq_Nm1Nm9_cases (N : ℤ) (by omega) (k : ℤ) hZ)
    have hirr0 : Irrational (Real.sqrt (((N - 1) * (N - 9) : ℕ) : ℝ)) :=
      irrational_sqrt_natCast_iff.mpr hnotsq
    have hcast : (((N - 1) * (N - 9) : ℕ) : ℝ) = ((N : ℝ) - 1) * ((N : ℝ) - 9) := by
      rw [Nat.cast_mul, Nat.cast_sub h1N, Nat.cast_sub h9N]; push_cast; ring
    have hxsq : (2 * (N : ℝ) * (a - b) / S) ^ 2 = (((N - 1) * (N - 9) : ℕ) : ℝ) := by
      rw [div_pow, div_eq_iff (pow_ne_zero 2 hSne), hcast]
      linear_combination hfin2
    have hxabs : |2 * (N : ℝ) * (a - b) / S| = Real.sqrt (((N - 1) * (N - 9) : ℕ) : ℝ) := by
      rw [← Real.sqrt_sq_eq_abs, hxsq]
    have hxabsirr : Irrational |2 * (N : ℝ) * (a - b) / S| := hxabs ▸ hirr0
    rcases abs_choice (2 * (N : ℝ) * (a - b) / S) with heq | heq
    · rwa [heq] at hxabsirr
    · rw [heq] at hxabsirr
      have hneg := hxabsirr.neg
      simpa using hneg
  
  set M' : ℤ := 4 * (N : ℤ) - (p + q) * ((N : ℤ) + 3) with hMdef
  have heqM : ((p : ℝ) - q) * (2 * (N : ℝ) * (a - b)) = S * (M' : ℝ) := by
    have hMcast : (M' : ℝ) = 4 * (N : ℝ) - ((p : ℝ) + q) * ((N : ℝ) + 3) := by
      rw [hMdef]; push_cast; ring
    rw [hMcast]
    linear_combination (-4 * (N : ℝ)) * hside2 - ((p : ℝ) + q) * hab2
  have hpq0 : p = q := by
    by_contra hne
    have hnz : ((p : ℝ) - q) ≠ 0 := by
      intro h0
      apply hne
      have hpq : (p : ℝ) = q := by linarith
      exact_mod_cast hpq
    apply hxirr
    refine ⟨(M' : ℚ) / ((p : ℚ) - q), ?_⟩
    push_cast
    rw [div_eq_div_iff hnz hSne]
    linear_combination -heqM
  subst hpq0
  have hM'0 : M' = 0 := by
    have hz : ((p : ℝ) - p) * (2 * (N : ℝ) * (a - b)) = 0 := by ring
    rw [hz] at heqM
    rcases mul_eq_zero.mp heqM.symm with h | h
    · exact absurd h hSne
    · exact_mod_cast h
  have hpN3 : p * ((N : ℤ) + 3) = 2 * (N : ℤ) := by
    have hm : 4 * (N : ℤ) - (p + p) * ((N : ℤ) + 3) = 0 := hMdef ▸ hM'0
    linarith
  have hdvd : ((N : ℤ) + 3) ∣ 6 := ⟨2 - p, by linear_combination hpN3⟩
  have hle : (N : ℤ) + 3 ≤ 6 := Int.le_of_dvd (by norm_num) hdvd
  have hN3le : (N : ℤ) ≤ 3 := by omega
  have hNge : 3 < (N : ℤ) := by exact_mod_cast hN3
  omega

end Erdos634.Geometry
end PackMod_21_03

section PackMod_21_04
open scoped BigOperators
open Finset

namespace Erdos634.LemmaSFCPair

open DirichletCharacter
open Erdos634.LemmaSC (bracket)
open Erdos634.LemmaSElim (classSum)
open Erdos634.LemmaSFC (fullPts PhiF fc_symm)
open Erdos634.LemmaSN (pred_dvd)
open Erdos634.LemmaSGprime (Sp tau lemmaG')

section Pair
variable {p r m : ℕ} [hp : Fact p.Prime] [NeZero m]

theorem fc_pair (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) (hm4 : (HMod.hMod (m) (4)) ≠ 2) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (a : ι → ℕ) (e : ι → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0)
    (x y : ℕ) (hx : x ∈ fullPts p m a) (hy : y ∈ fullPts p m a) (hxy : x ≠ y)
    (hβ : (y : ZMod (p ^ r)) = x)
    (hsep : ∀ w ∈ fullPts p m a, w ≠ x → w ≠ y → classSum a e w ≠ 0 →
      (w : ZMod (p ^ r)) ≠ x ∧ (w : ZMod (p ^ r)) ≠ -x)
    (hN : 2 * (fullPts p m a).card <
      (univ.filter (fun v : (ZMod (p ^ r))ˣ => ZMod.unitsMap (pred_dvd p r) v = 1)).card)
    (z : ℤ) (hz : z * y ≡ x [ZMOD m]) :
    (classSum a e x = 0 ∧ classSum a e y = 0) ∨
      (Sp m z ∧ classSum a e y = -(-1) ^ tau m z * classSum a e x) := by
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hxf := mem_filter.1 hx
  have hyf := mem_filter.1 hy
  have hxP : x.Coprime (p ^ r) :=
    Nat.Coprime.pow_right r ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hxf.2.1).symm
  set ux : (ZMod (p ^ r))ˣ := ZMod.unitOfCoprime x hxP
  have hux : (ux : ZMod (p ^ r)) = x := ZMod.coe_unitOfCoprime x hxP
  have hxx : (x : ZMod (p ^ r)) ≠ -x := by
    intro h
    have h2 : ((2 * x : ℕ) : ZMod (p ^ r)) = 0 := by push_cast; linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := (Nat.Prime.dvd_mul hp.out).1 (dvd_trans (dvd_pow_self p (by omega)) h2)
    rcases this with h | h
    · exact absurd (Nat.le_of_dvd (by norm_num) h) (by omega)
    · exact hxf.2.1 h
  
  have key : ∀ η : DirichletCharacter ℂ m, η.IsPrimitive →
      ((classSum a e x : ℚ) : ℂ) * η (x : ZMod m) + ((classSum a e y : ℚ) : ℂ) * η (y : ZMod m) = 0 := by
    intro η hη
    have hs := fc_symm hr hpm a e hP hη
      (lt_of_le_of_lt (Nat.mul_le_mul_left 2 card_image_le) hN) ux
    have h1 : PhiF p r m η a e ux =
        ((classSum a e x : ℚ) : ℂ) * η (x : ZMod m) + ((classSum a e y : ℚ) : ℂ) * η (y : ZMod m) := by
      unfold PhiF
      rw [sum_eq_add_of_mem x y hx hy hxy]
      · rw [if_pos hux, if_pos (by rw [hux, hβ])]
      · intro w hw ⟨hwx, hwy⟩
        by_cases hE : classSum a e w = 0
        · split_ifs <;> simp [hE]
        · rw [if_neg]; rw [hux]; exact fun h => (hsep w hw hwx hwy hE).1 h.symm
    have h2 : PhiF p r m η a e (-ux) = 0 := by
      unfold PhiF
      refine sum_eq_zero (fun w hw => ?_)
      rw [Units.val_neg, hux]
      by_cases hwx : w = x
      · subst hwx; rw [if_neg (fun h => hxx h.symm)]
      by_cases hwy : w = y
      · subst hwy; rw [if_neg (fun h => hxx (by rw [h, hβ]))]
      by_cases hE : classSum a e w = 0
      · split_ifs <;> simp [hE]
      · rw [if_neg]; exact fun h => (hsep w hw hwx hwy hE).2 h.symm
    rw [h1, h2, mul_zero] at hs
    exact hs
  obtain ⟨η0, hη0⟩ := Erdos634.LemmaSGprime.exists_primitive (NeZero.ne m) hm4
  set gx : (ZMod m)ˣ := ZMod.unitOfCoprime x hxf.2.2
  set gy : (ZMod m)ˣ := ZMod.unitOfCoprime y hyf.2.2
  have hgx : (gx : ZMod m) = x := ZMod.coe_unitOfCoprime x hxf.2.2
  have hgy : (gy : ZMod m) = y := ZMod.coe_unitOfCoprime y hyf.2.2
  by_cases hEx : classSum a e x = 0
  · left
    refine ⟨hEx, ?_⟩
    have := key η0 hη0
    rw [hEx, Rat.cast_zero, zero_mul, zero_add] at this
    have hηy : η0 (y : ZMod m) ≠ 0 := by
      rw [← hgy]; exact Erdos634.DirichletCRT.unit_val_ne_zero _ _
    exact_mod_cast (mul_eq_zero.1 this).resolve_right hηy
  · right
    set g : (ZMod m)ˣ := gx * gy⁻¹
    have hzg : ((z : ℤ) : ZMod m) = g := by
      have h1 : ((z : ℤ) : ZMod m) * (y : ZMod m) = x := by
        have := (ZMod.intCast_eq_intCast_iff (z * y) x m).2 hz
        push_cast at this; exact this
      have hyy : (y : ZMod m) * ((gy⁻¹ : (ZMod m)ˣ) : ZMod m) = 1 := by
        rw [← hgy, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc ((z : ℤ) : ZMod m) = ((z : ℤ) : ZMod m) * (y : ZMod m) * ((gy⁻¹ : (ZMod m)ˣ) : ZMod m) := by
            rw [mul_assoc, hyy, mul_one]
        _ = _ := by rw [h1, ← hgx, ← Units.val_mul]
    have hval : ∀ η : DirichletCharacter ℂ m, η.IsPrimitive →
        η (g : ZMod m) = -((classSum a e y : ℚ) : ℂ) / ((classSum a e x : ℚ) : ℂ) := by
      intro η hη
      have hk := key η hη
      have hEx' : ((classSum a e x : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hEx
      have hηy : η (y : ZMod m) ≠ 0 := by
        rw [← hgy]; exact Erdos634.DirichletCRT.unit_val_ne_zero _ _
      have hinv : η ((gy⁻¹ : (ZMod m)ˣ) : ZMod m) * η (y : ZMod m) = 1 := by
        rw [← hgy, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      rw [eq_div_iff hEx']
      simp only [g, Units.val_mul, map_mul, hgx]
      calc η (x : ZMod m) * η ((gy⁻¹ : (ZMod m)ˣ) : ZMod m) * ((classSum a e x : ℚ) : ℂ)
          = (((classSum a e x : ℚ) : ℂ) * η (x : ZMod m)) * η ((gy⁻¹ : (ZMod m)ˣ) : ZMod m) := by ring
        _ = (-(((classSum a e y : ℚ) : ℂ) * η (y : ZMod m))) * η ((gy⁻¹ : (ZMod m)ˣ) : ZMod m) := by
            rw [show ((classSum a e x : ℚ) : ℂ) * η (x : ZMod m)
              = -(((classSum a e y : ℚ) : ℂ) * η (y : ZMod m)) by linear_combination hk]
        _ = -((classSum a e y : ℚ) : ℂ) := by linear_combination (-((classSum a e y : ℚ) : ℂ)) * hinv
    obtain ⟨G1, G2⟩ := lemmaG' (NeZero.ne m) hm4 g z hzg
    have hSp : Sp m z := G1.1 ⟨_, hval⟩
    refine ⟨hSp, ?_⟩
    have := G2 hSp η0 hη0
    rw [hval η0 hη0] at this
    have hEx' : ((classSum a e x : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hEx
    rw [div_eq_iff hEx'] at this
    have : ((classSum a e y : ℚ) : ℂ) = (((-(-1) ^ tau m z * classSum a e x : ℚ)) : ℂ) := by
      push_cast; linear_combination -this
    exact_mod_cast this

end Pair

theorem consequence_63 (e : Fin 3 → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (7 ^ 1 * 9), χ.Odd → 7 ^ 1 ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ ((![1, 8, 54] : Fin 3 → ℕ) j) = 0) :
    classSum ![1, 8, 54] e 1 = 0 ∧ classSum ![1, 8, 54] e 8 = 0 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hfp : fullPts 7 9 (![1, 8, 54] : Fin 3 → ℕ) = {1, 8} := by decide
  have hN : 2 * (fullPts 7 9 (![1, 8, 54] : Fin 3 → ℕ)).card <
      (univ.filter (fun v : (ZMod (7 ^ 1))ˣ => ZMod.unitsMap (pred_dvd 7 1) v = 1)).card := by
    rw [Erdos634.LemmaSFC.card_N le_rfl, hfp]; decide
  rcases fc_pair (p := 7) (r := 1) (m := 9) (by norm_num) le_rfl (by norm_num) (by norm_num) _ e hP
    1 8 (by rw [hfp]; decide) (by rw [hfp]; decide) (by norm_num) (by decide)
    (fun w hw hw1 hw8 _ => by rw [hfp] at hw; simp at hw; omega) hN 8 (by decide) with h | ⟨hS, -⟩
  · exact h
  · exfalso
    have := (Erdos634.LemmaSGprime.Sp_pp (p := 3) (n := 2) Nat.prime_three (by norm_num) 8).1
      (by simpa using hS)
    rcases this with h | ⟨-, h, -⟩ | ⟨h, -⟩
    · exact absurd h (by decide)
    · exact absurd h (by norm_num)
    · exact absurd h (by norm_num)

end Erdos634.LemmaSFCPair
end PackMod_21_04

section PackMod_21_05
namespace Erdos634.WallSide

open Erdos634.Geometry

theorem slack_eq_coord (T : Tri) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ) (k : Fin 3)
    (h1 : g (T.pts (k + 1)) = c) (h2 : g (T.pts (k + 2)) = c) (y : Plane) :
    c - g y = (c - g (T.pts k)) * T.basis.coord k y := by
  have hb := Erdos634.WallFace.affine_barycentric T g y
  have hw : T.basis.coord 0 y + T.basis.coord 1 y + T.basis.coord 2 y = 1 := by
    have := T.basis.sum_coord_apply_eq_one (k := ℝ) y
    rwa [Fin.sum_univ_three] at this
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl
  · simp only [show ((0:Fin 3)+1) = 1 from rfl, show ((0:Fin 3)+2) = 2 from rfl] at h1 h2
    rw [hb, h1, h2]; linear_combination (-c) * hw
  · simp only [show ((1:Fin 3)+1) = 2 from rfl, show ((1:Fin 3)+2) = 0 from rfl] at h1 h2
    rw [hb, h1, h2]; linear_combination (-c) * hw
  · simp only [show ((2:Fin 3)+1) = 0 from rfl, show ((2:Fin 3)+2) = 1 from rfl] at h1 h2
    rw [hb, h1, h2]; linear_combination (-c) * hw

theorem coord_pos_iff (T : Tri) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ) (k : Fin 3)
    (h1 : g (T.pts (k + 1)) = c) (h2 : g (T.pts (k + 2)) = c) (h3 : g (T.pts k) < c) (y : Plane) :
    0 < T.basis.coord k y ↔ g y < c := by
  have hs := slack_eq_coord T g c k h1 h2 y
  have hpos : 0 < c - g (T.pts k) := by linarith
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

theorem same_side (T S : Tri) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ) (k l : Fin 3)
    (hT1 : g (T.pts (k + 1)) = c) (hT2 : g (T.pts (k + 2)) = c) (hT3 : g (T.pts k) < c)
    (hS1 : g (S.pts (l + 1)) = c) (hS2 : g (S.pts (l + 2)) = c) (hS3 : g (S.pts l) < c) :
    ∀ y : Plane, 0 < T.basis.coord k y ↔ 0 < S.basis.coord l y := by
  intro y
  rw [coord_pos_iff T g c k hT1 hT2 hT3 y, coord_pos_iff S g c l hS1 hS2 hS3 y]

theorem no_wall_contact {N : ℕ} (D : Dissection N) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ)
    (i j : Fin N) (hij : i ≠ j) (k l : Fin 3) (x : Plane)
    (hxT : x ∈ (D.tile i).carrier) (hxS : x ∈ (D.tile j).carrier)
    (hT1 : g ((D.tile i).pts (k + 1)) = c) (hT2 : g ((D.tile i).pts (k + 2)) = c)
    (hT3 : g ((D.tile i).pts k) < c)
    (hS1 : g ((D.tile j).pts (l + 1)) = c) (hS2 : g ((D.tile j).pts (l + 2)) = c)
    (hS3 : g ((D.tile j).pts l) < c)
    (hTp1 : 0 < (D.tile i).basis.coord (k + 1) x) (hTp2 : 0 < (D.tile i).basis.coord (k + 2) x)
    (hSp1 : 0 < (D.tile j).basis.coord (l + 1) x) (hSp2 : 0 < (D.tile j).basis.coord (l + 2) x) :
    False :=
  Erdos634.EdgeDisjoint.no_same_side_contact D i j hij k l x hxT hxS hTp1 hTp2 hSp1 hSp2
    (same_side (D.tile i) (D.tile j) g c k l hT1 hT2 hT3 hS1 hS2 hS3)

theorem no_two_wall_edges (T : Tri) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ) (hlin : ∃ y, g y ≠ c)
    (k l : Fin 3) (hkl : k ≠ l)
    (hk : g (T.pts k) = c ∧ g (T.pts (k + 1)) = c)
    (hl : g (T.pts l) = c ∧ g (T.pts (l + 1)) = c) : False := by
  have hall : ∀ j : Fin 3, g (T.pts j) = c := by
    intro j
    have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    have hl3 : l = 0 ∨ l = 1 ∨ l = 2 := by fin_cases l <;> simp
    have hj3 : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
    rcases hk3 with rfl | rfl | rfl <;> rcases hl3 with rfl | rfl | rfl <;>
      rcases hj3 with rfl | rfl | rfl <;>
      simp_all [show ((0:Fin 3)+1) = 1 from rfl, show ((1:Fin 3)+1) = 2 from rfl,
        show ((2:Fin 3)+1) = 0 from rfl]
  exact Erdos634.Placement.no_double_wall_tile T g c hlin (hall 0) (hall 1) (hall 2)

theorem wall_edges_same_tile {N : ℕ} (D : Dissection N) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ)
    (hlin : ∃ y, g y ≠ c) (e f : Fin N × Fin 3) (hef : e ≠ f) (htile : e.1 = f.1)
    (he : g ((D.tile e.1).pts e.2) = c ∧ g ((D.tile e.1).pts (e.2 + 1)) = c)
    (hf : g ((D.tile f.1).pts f.2) = c ∧ g ((D.tile f.1).pts (f.2 + 1)) = c) : False := by
  have hne : e.2 ≠ f.2 := by
    intro h; exact hef (Prod.ext htile h)
  rw [← htile] at hf
  exact no_two_wall_edges (D.tile e.1) g c hlin e.2 f.2 hne he hf

end Erdos634.WallSide
end PackMod_21_05

section PackMod_21_06
open scoped Classical

namespace Erdos634.Draft.ThmIso

open Erdos634.Geometry Erdos634.AreaDet

private lemma twoPiThree_c_sq {α a b c : ℝ} (T : Tri) (h : T.TwoPiThreeData α a b c) :
    c ^ 2 = a ^ 2 + a * b + b ^ 2 := by
  obtain ⟨σ, -, ha, -, hb, hγ, hc⟩ := h
  have hlc := T.lawCos_perm σ
  rw [ha, hb, hc, hγ,
      show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 from by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three] at hlc
  linarith

theorem model_four_det_sq {α a b c : ℝ} (T : Tri) (h : T.TwoPiThreeData α a b c) :
    4 * Erdos634.AreaDet.detTri T ^ 2 = 3 * a ^ 2 * b ^ 2 := by
  have hc2 := twoPiThree_c_sq T h
  obtain ⟨σ, -, ha, -, hb, -, hc⟩ := h
  have hM := T.four_detTri_sq_sym
  rw [T.sum_perm 2 σ, T.sum_perm 4 σ, ha, hb, hc] at hM
  
  
  linear_combination hM + (a ^ 2 - a * b + b ^ 2 - c ^ 2) * hc2

theorem target_four_det_sq {α a b c μ : ℝ} (T : Tri) (h : T.BaseAlphaData α a b c μ)
    (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2) :
    4 * Erdos634.AreaDet.detTri T ^ 2 = 3 * μ ^ 4 * a ^ 2 * (a + 2 * b) ^ 2 := by
  obtain ⟨-, hgrid⟩ := h
  obtain ⟨σ, -, o0, -, o1, -, o2⟩ := hgrid
  have hM := T.four_detTri_sq_sym
  rw [T.sum_perm 2 σ, T.sum_perm 4 σ, o0, o1, o2] at hM
  
  
  linear_combination hM + 4 * μ ^ 4 * (a + 2 * b) ^ 2 * hc2

theorem base_alpha_area_identity {N : ℕ} (D : CongruentDissection N) {α a b c μ : ℝ}
    (hm : D.model.TwoPiThreeData α a b c)
    (ht : D.target.BaseAlphaData α a b c μ)
    (ha : 0 < a) (hb : 0 < b) (hμ : 0 < μ) :
    (N : ℝ) * b = μ ^ 2 * (a + 2 * b) := by
  have hc2 := twoPiThree_c_sq D.model hm
  have hdet := D.abs_detTri_target
  
  have hdet_sq : Erdos634.AreaDet.detTri D.target ^ 2
      = (N : ℝ) ^ 2 * Erdos634.AreaDet.detTri D.model ^ 2 := by
    have h := congrArg (fun x : ℝ => x ^ 2) hdet
    simp only [mul_pow, sq_abs] at h
    exact h
  have hmod_det := model_four_det_sq D.model hm
  have htgt_det := target_four_det_sq D.target ht hc2
  
  have key : 3 * μ ^ 4 * a ^ 2 * (a + 2 * b) ^ 2 = 3 * (N : ℝ) ^ 2 * a ^ 2 * b ^ 2 := by
    linear_combination -htgt_det + (N : ℝ) ^ 2 * hmod_det + 4 * hdet_sq
  
  have hμ4_eq : μ ^ 4 * (a + 2 * b) ^ 2 = (N : ℝ) ^ 2 * b ^ 2 :=
    mul_left_cancel₀ (by positivity : (3 : ℝ) * a ^ 2 ≠ 0) (by linear_combination key)
  
  have h_sq_eq : (μ ^ 2 * (a + 2 * b)) ^ 2 = ((N : ℝ) * b) ^ 2 := by
    have : (μ ^ 2 * (a + 2 * b)) ^ 2 = μ ^ 4 * (a + 2 * b) ^ 2 := by ring
    rw [this, hμ4_eq]; ring
  
  have hLpos : (0 : ℝ) ≤ μ ^ 2 * (a + 2 * b) := by positivity
  have hRpos : (0 : ℝ) ≤ (N : ℝ) * b := mul_nonneg (Nat.cast_nonneg N) hb.le
  exact ((pow_left_inj₀ hLpos hRpos two_ne_zero).mp h_sq_eq).symm

end Erdos634.Draft.ThmIso
end PackMod_21_06

section PackMod_21_07
open scoped Classical

namespace Erdos634.Geometry

variable {N : ℕ}

theorem CongruentDissection.sideLen_eq_oppLen (D : CongruentDissection N) (i : Fin 3) :
    Erdos634.EdgeWordConversion.sideLen D i = D.model.oppLen (i + 2) := by
  unfold Erdos634.EdgeWordConversion.sideLen Tri.oppLen
  fin_cases i <;> rfl

theorem CongruentDissection.oppLen_word (D : CongruentDissection N) (j : Fin 3) :
    ∃ n : Fin 3 → ℕ, D.target.oppLen j = ∑ k, (n k : ℝ) * D.model.oppLen k := by
  obtain ⟨P, Q, R, h, -⟩ := Erdos634.EdgeWordConversion.side_walk_congruent D (j + 1)
  rw [D.sideLen_eq_oppLen, D.sideLen_eq_oppLen, D.sideLen_eq_oppLen] at h
  refine ⟨![Q, R, P], ?_⟩
  have hj : D.target.oppLen j = dist (D.target.pts (j + 1)) (D.target.pts (j + 1 + 1)) := by
    unfold Tri.oppLen
    rw [show j + 1 + 1 = j + 2 by fin_cases j <;> rfl]
  rw [hj, ← h, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl]
  ring

theorem CongruentDissection.side_word (D : CongruentDissection N) (σ : Equiv.Perm (Fin 3))
    {a b c : ℝ} (ha : D.model.oppLen (σ 0) = a) (hb : D.model.oppLen (σ 1) = b)
    (hc : D.model.oppLen (σ 2) = c) (j : Fin 3) :
    ∃ na nb nc : ℕ, D.target.oppLen j = na * a + nb * b + nc * c := by
  obtain ⟨n, hn⟩ := D.oppLen_word j
  refine ⟨n (σ 0), n (σ 1), n (σ 2), ?_⟩
  rw [hn, ← Equiv.sum_comp σ (fun k => (n k : ℝ) * D.model.oppLen k), Fin.sum_univ_three, ha, hb,
    hc]

theorem CongruentDissection.side_word_threeAlpha (D : CongruentDissection N) {α β a b c : ℝ}
    (h : D.model.ThreeAlphaData α β a b c) (j : Fin 3) :
    ∃ na nb nc : ℕ, D.target.oppLen j = na * a + nb * b + nc * c := by
  obtain ⟨σ, -, ha, -, hb, -, hc⟩ := h
  exact D.side_word σ ha hb hc j

theorem CongruentDissection.side_word_twoAlpha (D : CongruentDissection N) {α a b c : ℝ}
    (h : D.model.TwoAlphaData α a b c) (j : Fin 3) :
    ∃ na nb nc : ℕ, D.target.oppLen j = na * a + nb * b + nc * c := by
  obtain ⟨σ, -, ha, -, hb, -, hc⟩ := h
  exact D.side_word σ ha hb hc j

end Erdos634.Geometry
end PackMod_21_07

section PackMod_21_08
namespace Erdos634.ChainEnum

open List

theorem exists_sorted_enum {ι : Type*} [Inhabited ι] (l : List ι) (pos : ι → ℝ)
    (hnodup : l.Nodup) :
    ∃ E : ℕ → ι,
      (∀ i j, i ≤ j → j < l.length → pos (E i) ≤ pos (E j)) ∧
      (∀ i < l.length, E i ∈ l) ∧
      (∀ x ∈ l, ∃ i < l.length, E i = x) ∧
      (∀ i j, i < l.length → j < l.length → E i = E j → i = j) := by
  classical
  set L := l.mergeSort (fun a b => decide (pos a ≤ pos b)) with hL
  have hperm : L.Perm l := List.mergeSort_perm l _
  have hlen : L.length = l.length := hperm.length_eq
  have hp : List.Pairwise (fun a b => (decide (pos a ≤ pos b)) = true) L :=
    List.pairwise_mergeSort (by intro a b c hab hbc; simp_all; linarith)
      (by intro a b; simp; rcases le_total (pos a) (pos b) with h | h <;> simp [h]) l
  have hs : L.Pairwise (fun a b => pos a ≤ pos b) := hp.imp (by intro a b h; simpa using h)
  have hLnd : L.Nodup := hperm.nodup_iff.mpr hnodup
  refine ⟨fun i => L.getD i default, ?_, ?_, ?_, ?_⟩
  · intro i j hij hj
    simp only
    rw [← hlen] at hj
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_refl _
    · have hi : i < L.length := lt_trans hlt hj
      rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      exact List.pairwise_iff_getElem.mp hs i j hi hj hlt
  · intro i hi
    simp only
    rw [← hlen] at hi
    rw [List.getD_eq_getElem _ _ hi]
    exact hperm.mem_iff.mp (List.getElem_mem hi)
  · intro x hx
    obtain ⟨i, hi, hix⟩ : ∃ i, ∃ h : i < L.length, L[i] = x := by
      have : x ∈ L := hperm.mem_iff.mpr hx
      obtain ⟨i, hi, h⟩ := List.getElem_of_mem this
      exact ⟨i, hi, h⟩
    refine ⟨i, by rwa [hlen] at hi, ?_⟩
    simp only
    rw [List.getD_eq_getElem _ _ hi]; exact hix
  · intro i j hi hj hij
    rw [← hlen] at hi hj
    simp only at hij
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hij
    exact (List.Nodup.getElem_inj_iff hLnd).mp hij

end Erdos634.ChainEnum
end PackMod_21_08

