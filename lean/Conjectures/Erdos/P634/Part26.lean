import Mathlib
import Conjectures.Erdos.P634.Part04
import Conjectures.Erdos.P634.Part07
import Conjectures.Erdos.P634.Part11
import Conjectures.Erdos.P634.Part13
import Conjectures.Erdos.P634.Part21
import Conjectures.Erdos.P634.Part24
import Conjectures.Erdos.P634.Part25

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

section PackMod_26_01
namespace Erdos634.Geometry.Dissection

open Erdos634.TilePlacement Erdos634.WallEndpoints Erdos634.Placement Erdos634.BaseChain
open Erdos634.ChainInstance Erdos634.OrientBridge
open Erdos634.GammaCascade Erdos634.SideWall

variable {N : ℕ}

theorem congruentDissection_gammatrap (hN : 0 < N) (D : CongruentDissection N) (α β γ : ℝ)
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
    (hcornerbase : cornerAngle (D.target.pts (k + 1)) (D.target.pts k)
      (D.target.pts (k + 2)) = β)
    (hcornerapex : cornerAngle (D.target.pts (k + 1 + 1)) (D.target.pts (k + 1))
      (D.target.pts (k + 1 + 2)) = 3 * α) :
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
  obtain ⟨hbβ, hbα⟩ := congruentDissection_endpoints_of_chain D α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0
    hγπ hγ0 hπ0 hγdef hrel hirr hα' hβ' hγ' k (k + 1) dir hcornerbase hcornerapex E n hwest heast
  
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
      exact hβγ (hW ▸ hbβ).symm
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
      exact hαγ (hEn ▸ hbα).symm
  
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

theorem congruentDissection_gammatrap_base (hN : 0 < N) (D : CongruentDissection N) (α β γ : ℝ)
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
    (hcornerbase : cornerAngle (D.target.pts (k + 1)) (D.target.pts k)
      (D.target.pts (k + 2)) = β)
    (hcornerapex : cornerAngle (D.target.pts (k + 1 + 1)) (D.target.pts (k + 1))
      (D.target.pts (k + 1 + 2)) = β) :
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
  
  have hbβ : (D.tile (E 0).1).localAngle (D.target.pts k) = β := by
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, D.target.pts k = (D.tile (E 0).1).pts j := by
      unfold edgeWest at hwest
      split at hwest
      · exact ⟨(E 0).2, hwest.symm⟩
      · exact ⟨(E 0).2 + 1, hwest.symm⟩
    have hval : (D.tile (E 0).1).localAngle (D.target.pts k)
        = cornerAngle ((D.tile (E 0).1).pts (j + 1)) ((D.tile (E 0).1).pts j)
          ((D.tile (E 0).1).pts (j + 2)) := by rw [hj, Tri.localAngle_vertex]
    obtain ⟨m, hm⟩ := congruent_corner_angles (D.tiles_congruent (E 0).1).symm j
    rw [hval, hm]
    have h := congruentDissection_base_corner_counts D α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0
      hγπ hγ0 hπ0 hγdef hrel hirr hα' hβ' hγ' k hcornerbase
    have hcard : ({i | (D.tile i).localAngle (D.target.pts k)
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
  
  have hbβ2 : (D.tile (E (n - 1)).1).localAngle (D.target.pts (k + 1)) = β := by
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, D.target.pts (k + 1) = (D.tile (E (n - 1)).1).pts j := by
      unfold edgeEast at heast
      split at heast
      · exact ⟨(E (n - 1)).2 + 1, heast.symm⟩
      · exact ⟨(E (n - 1)).2, heast.symm⟩
    have hval : (D.tile (E (n - 1)).1).localAngle (D.target.pts (k + 1))
        = cornerAngle ((D.tile (E (n - 1)).1).pts (j + 1)) ((D.tile (E (n - 1)).1).pts j)
          ((D.tile (E (n - 1)).1).pts (j + 2)) := by rw [hj, Tri.localAngle_vertex]
    obtain ⟨m, hm⟩ := congruent_corner_angles (D.tiles_congruent (E (n - 1)).1).symm j
    rw [hval, hm]
    have h := congruentDissection_base_corner_counts D α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0
      hγπ hγ0 hπ0 hγdef hrel hirr hα' hβ' hγ' (k + 1) hcornerapex
    have hcard : ({i | (D.tile i).localAngle (D.target.pts (k + 1))
        = cornerAngle (D.model.pts (m + 1)) (D.model.pts m) (D.model.pts (m + 2))} :
        Finset (Fin N)).card ≠ 0 := by
      refine Finset.card_ne_zero_of_mem (a := (E (n - 1)).1) ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      rw [hval, hm]
    fin_cases m
    · exact absurd (show cornerAngle (D.model.pts (0 + 1)) (D.model.pts 0)
        (D.model.pts (0 + 2)) = α from hα') (fun heq => hcard (heq ▸ h.1))
    · exact hβ'
    · exact absurd (show cornerAngle (D.model.pts (2 + 1)) (D.model.pts 2)
        (D.model.pts (2 + 2)) = γ from hγ') (fun heq => hcard (heq ▸ h.2.2.1))
  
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
      exact hβγ (hW ▸ hbβ).symm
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
      exact hβγ (hEn ▸ hbβ2).symm  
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

theorem congruentDissection_gammatrap_apexstart (hN : 0 < N) (D : CongruentDissection N) (α β γ : ℝ)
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
    (hcornerbase : cornerAngle (D.target.pts (k + 1)) (D.target.pts k)
      (D.target.pts (k + 2)) = 3 * α)
    (hcornerapex : cornerAngle (D.target.pts (k + 1 + 1)) (D.target.pts (k + 1))
      (D.target.pts (k + 1 + 2)) = β) :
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
  
  have hbα : (D.tile (E 0).1).localAngle (D.target.pts k) = α := by
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, D.target.pts k = (D.tile (E 0).1).pts j := by
      unfold edgeWest at hwest
      split at hwest
      · exact ⟨(E 0).2, hwest.symm⟩
      · exact ⟨(E 0).2 + 1, hwest.symm⟩
    have hval : (D.tile (E 0).1).localAngle (D.target.pts k)
        = cornerAngle ((D.tile (E 0).1).pts (j + 1)) ((D.tile (E 0).1).pts j)
          ((D.tile (E 0).1).pts (j + 2)) := by rw [hj, Tri.localAngle_vertex]
    obtain ⟨m, hm⟩ := congruent_corner_angles (D.tiles_congruent (E 0).1).symm j
    rw [hval, hm]
    have h := congruentDissection_apex_counts D α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0
      hγπ hγ0 hπ0 hγdef hrel hirr hα' hβ' hγ' k hcornerbase
    have hcard : ({i | (D.tile i).localAngle (D.target.pts k)
        = cornerAngle (D.model.pts (m + 1)) (D.model.pts m) (D.model.pts (m + 2))} :
        Finset (Fin N)).card ≠ 0 := by
      refine Finset.card_ne_zero_of_mem (a := (E 0).1) ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      rw [hval, hm]
    fin_cases m
    · exact hα'
    · exact absurd (show cornerAngle (D.model.pts (1 + 1)) (D.model.pts 1)
        (D.model.pts (1 + 2)) = β from hβ') (fun heq => hcard (heq ▸ h.2.1))
    · exact absurd (show cornerAngle (D.model.pts (2 + 1)) (D.model.pts 2)
        (D.model.pts (2 + 2)) = γ from hγ') (fun heq => hcard (heq ▸ h.2.2.1))
  
  have hbβ : (D.tile (E (n - 1)).1).localAngle (D.target.pts (k + 1)) = β := by
    obtain ⟨j, hj⟩ : ∃ j : Fin 3, D.target.pts (k + 1) = (D.tile (E (n - 1)).1).pts j := by
      unfold edgeEast at heast
      split at heast
      · exact ⟨(E (n - 1)).2 + 1, heast.symm⟩
      · exact ⟨(E (n - 1)).2, heast.symm⟩
    have hval : (D.tile (E (n - 1)).1).localAngle (D.target.pts (k + 1))
        = cornerAngle ((D.tile (E (n - 1)).1).pts (j + 1)) ((D.tile (E (n - 1)).1).pts j)
          ((D.tile (E (n - 1)).1).pts (j + 2)) := by rw [hj, Tri.localAngle_vertex]
    obtain ⟨m, hm⟩ := congruent_corner_angles (D.tiles_congruent (E (n - 1)).1).symm j
    rw [hval, hm]
    have h := congruentDissection_base_corner_counts D α β γ hαβ hαγ hαπ hα0 hβγ hβπ hβ0
      hγπ hγ0 hπ0 hγdef hrel hirr hα' hβ' hγ' (k + 1) hcornerapex
    have hcard : ({i | (D.tile i).localAngle (D.target.pts (k + 1))
        = cornerAngle (D.model.pts (m + 1)) (D.model.pts m) (D.model.pts (m + 2))} :
        Finset (Fin N)).card ≠ 0 := by
      refine Finset.card_ne_zero_of_mem (a := (E (n - 1)).1) ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      rw [hval, hm]
    fin_cases m
    · exact absurd (show cornerAngle (D.model.pts (0 + 1)) (D.model.pts 0)
        (D.model.pts (0 + 2)) = α from hα') (fun heq => hcard (heq ▸ h.1))
    · exact hβ'
    · exact absurd (show cornerAngle (D.model.pts (2 + 1)) (D.model.pts 2)
        (D.model.pts (2 + 2)) = γ from hγ') (fun heq => hcard (heq ▸ h.2.2.1))
  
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
      exact hαγ (hW ▸ hbα).symm  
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
      exact hβγ (hEn ▸ hbβ).symm  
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

end Erdos634.Geometry.Dissection
end PackMod_26_01

section PackMod_26_02
open scoped BigOperators
open Finset

namespace Erdos634.LemmaSEvenD

open DirichletCharacter
open Erdos634.LemmaSC (bracket eulerPrimes)
open Erdos634.LemmaSPhi (chi dm conductor_chi bracket_p_dvd bracket_unit sum_indicator)
open Erdos634.LemmaSN (pred_dvd lemmaN_b)
open Erdos634.LemmaSIso (conductor_changeLevel_of_isPrimitive)
open Erdos634.LemmaSGprime (Sp tau)
open Erdos634.LemmaSEvenT (nek small_units)
open Erdos634.LemmaSEvenComp
open Erdos634.LemmaSEvenTop

theorem sp_odd {d : ℕ} (hd0 : d ≠ 0) (hd : (HMod.hMod (d) (2)) = 1) {z : ℤ} (hSp : Sp d z)
    (hz1 : ¬ z ≡ 1 [ZMOD d]) :
    d.factorization 3 = 1 ∧ z ≡ -1 [ZMOD 3] ∧ z ≡ 1 [ZMOD ((d / 3 : ℕ) : ℤ)] ∧ tau d z = 1 := by
  classical
  obtain ⟨q, hq, hbad⟩ : ∃ q ∈ d.primeFactors, ¬ z ≡ 1 [ZMOD (q : ℤ) ^ d.factorization q] := by
    by_contra hno; push Not at hno
    exact hz1 (Erdos634.LemmaSR1p.modEq_of_components hd0 hno)
  have h2d : ¬ 2 ∣ d := by omega
  obtain ⟨rfl, hv3, hz3⟩ : q = 3 ∧ d.factorization 3 = 1 ∧ z ≡ -1 [ZMOD 3] := by
    rcases hSp q hq with h | ⟨h1, h2, h3⟩ | ⟨h1, -, -⟩
    · exact absurd h hbad
    · subst h1; exact ⟨rfl, h2, h3⟩
    · subst h1; exact absurd (Nat.dvd_of_mem_primeFactors hq) h2d
  refine ⟨hv3, hz3, ?_, ?_⟩
  · have hd3 : d / 3 = d / 3 ^ d.factorization 3 := by rw [hv3, pow_one]
    rw [hd3]
    have hm'0 : d / 3 ^ d.factorization 3 ≠ 0 := (Nat.ordCompl_pos 3 hd0).ne'
    have hm'm : d / 3 ^ d.factorization 3 ∣ d := Nat.ordCompl_dvd d 3
    refine Erdos634.LemmaSR1p.modEq_of_components hm'0 (fun ℓ hℓ => ?_)
    have hℓp := Nat.prime_of_mem_primeFactors hℓ
    have hℓm : ℓ ∈ d.primeFactors :=
      Nat.mem_primeFactors.2 ⟨hℓp, dvd_trans (Nat.dvd_of_mem_primeFactors hℓ) hm'm, hd0⟩
    have hℓ3 : ℓ ≠ 3 := by
      rintro rfl; exact Nat.not_dvd_ordCompl Nat.prime_three hd0 (Nat.dvd_of_mem_primeFactors hℓ)
    have hfac : (d / 3 ^ d.factorization 3).factorization ℓ = d.factorization ℓ := by
      simp only [Nat.factorization_ordCompl, Finsupp.erase_ne hℓ3]
    rw [hfac]
    rcases hSp ℓ hℓm with h | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
    · exact h
    · exact absurd h1 hℓ3
    · subst h1; exact absurd (Nat.dvd_of_mem_primeFactors hℓm) h2d
  · unfold tau
    rw [card_eq_one]
    refine ⟨3, ?_⟩
    ext q'
    simp only [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hq', hb⟩
      rcases hSp q' hq' with h | ⟨h1, -, -⟩ | ⟨h1, -, -⟩
      · exact absurd h hb
      · exact h1
      · subst h1; exact absurd (Nat.dvd_of_mem_primeFactors hq') h2d
    · rintro rfl; exact ⟨hq, hbad⟩

theorem zrep {d : ℕ} [NeZero d] (x y : ℕ) (hy : y.Coprime d) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ z : ℤ, z * (σ * y) ≡ x [ZMOD d] := by
  set u : ZMod d := ((σ * y : ℤ) : ZMod d) with hu_def
  have hu : IsUnit u := by
    have hy' := (ZMod.isUnit_iff_coprime y d).2 hy
    rcases hσ with rfl | rfl
    · rw [hu_def]; push_cast; rw [one_mul]; exact hy'
    · rw [hu_def]; push_cast; rw [neg_one_mul]; exact hy'.neg
  refine ⟨(((x : ZMod d) * u⁻¹).val : ℤ), ?_⟩
  rw [← ZMod.intCast_eq_intCast_iff, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
    ← hu_def, Int.cast_natCast, mul_assoc, ZMod.inv_mul_of_unit _ hu, mul_one]

section D
variable {p r m m' : ℕ} [hp : Fact p.Prime] [NeZero m] [NeZero m']

theorem descent_term (hpm : ¬ p ∣ m) (hm : m = 2 * m') (hodd : (HMod.hMod (m') (2)) = 1) {f : ℕ} [NeZero f]
    (hmf : m' = 3 * f) (h3f : ¬ 3 ∣ f) (hdvd : f ∣ m) {ψ : DirichletCharacter ℂ (p ^ r)}
    (hψ : ψ.IsPrimitive) {η : DirichletCharacter ℂ f} (hη : η.IsPrimitive) (a : ℕ)
    (hpa : ¬ p ∣ a) (ha : (HMod.hMod (a) (2)) = 1) (hcop : a.Coprime m') :
    bracket (chi ψ (changeLevel hdvd η)) a = ψ (a : ZMod (p ^ r)) * η (a : ZMod f) *
      (1 - ψ⁻¹ 2 * (η 2)⁻¹) * (1 - ψ⁻¹ 3 * (η 3)⁻¹) := by
  set η' := changeLevel hdvd η
  have hc : η'.conductor = f := conductor_changeLevel_of_isPrimitive hdvd hη
  rw [bracket_unit hpm hψ η' a hpa]
  have hfodd : (HMod.hMod (f) (2)) = 1 := by omega
  have h2f : (2 : ℕ).Coprime f := Nat.coprime_two_left.2 (Nat.odd_iff.2 hfodd)
  have h3f' : (3 : ℕ).Coprime f := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3f
  have haf : a.Coprime f := hcop.coprime_dvd_right (Dvd.intro_left 3 hmf.symm)
  have hg : m.gcd a = 1 := by
    rw [hm, Nat.gcd_comm]
    exact Nat.Coprime.mul_right (Nat.coprime_two_right.2 (Nat.odd_iff.2 ha)) hcop
  have hdm : dm m a = m := by simp [dm, hg]
  rw [if_pos (by rw [hc, hdm]; exact hdvd)]
  have hE : eulerPrimes (dm m a) η'.conductor = {2, 3} := by
    rw [hdm, hc]
    ext ℓ; simp only [eulerPrimes, mem_filter, Nat.mem_primeFactors, mem_insert, mem_singleton]
    constructor
    · rintro ⟨⟨hl, hlm, -⟩, hlf⟩
      rw [hm, hmf] at hlm
      rcases (Nat.Prime.dvd_mul hl).1 hlm with h2 | h2
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).1 h2)
      · rcases (Nat.Prime.dvd_mul hl).1 h2 with h3 | h3
        · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_three).1 h3)
        · exact absurd h3 hlf
    · rintro (rfl | rfl)
      · exact ⟨⟨Nat.prime_two, by rw [hm]; exact dvd_mul_right 2 m', NeZero.ne m⟩,
          fun h => by omega⟩
      · exact ⟨⟨Nat.prime_three, by rw [hm, hmf]; exact Dvd.intro_left (2 * f) (by ring),
          NeZero.ne m⟩, h3f⟩
  have hT : (m.totient : ℂ) / (dm m a).totient = 1 := by
    rw [hdm]; exact div_self (by exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne m))).ne')
  rw [hE, prod_insert (by decide), prod_singleton, hT, hg, Nat.div_one,
    primChar_lift' hdvd η a haf]
  simp only [MulChar.inv_apply_eq_inv']
  rw [primChar_lift' hdvd η 2 h2f, primChar_lift' hdvd η 3 h3f']
  simp only [Nat.cast_ofNat]
  ring

theorem descent_term_six (hpm : ¬ p ∣ m) (hm : m = 2 * m') (hodd : (HMod.hMod (m') (2)) = 1) {f : ℕ} [NeZero f]
    (hmf : m' = 3 * f) (h3f : ¬ 3 ∣ f) (hdvd : f ∣ m) {ψ : DirichletCharacter ℂ (p ^ r)}
    (hψ : ψ.IsPrimitive) {η : DirichletCharacter ℂ f} (hη : η.IsPrimitive) (v : ℕ)
    (hpv : ¬ p ∣ v) (hg : m.gcd v = 6) :
    bracket (chi ψ (changeLevel hdvd η)) v =
      2 * (ψ ((v / 6 : ℕ) : ZMod (p ^ r)) * η ((v / 6 : ℕ) : ZMod f)) := by
  set η' := changeLevel hdvd η
  have hc : η'.conductor = f := conductor_changeLevel_of_isPrimitive hdvd hη
  rw [bracket_unit hpm hψ η' v hpv]
  have hm6 : m = 6 * f := by rw [hm, hmf]; ring
  have hf0 : 0 < f := Nat.pos_of_ne_zero (NeZero.ne f)
  have hfodd : (HMod.hMod (f) (2)) = 1 := by omega
  have h6f : (6 : ℕ).Coprime f := by
    have h2f : (2 : ℕ).Coprime f := Nat.coprime_two_left.2 (Nat.odd_iff.2 hfodd)
    have h3f' : (3 : ℕ).Coprime f := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3f
    exact Nat.Coprime.mul_left h2f h3f'
  have hdm : dm m v = f := by
    unfold dm; rw [hg, hm6, Nat.mul_div_cancel_left f (by norm_num)]
  rw [if_pos (by rw [hc, hdm])]
  have hE : eulerPrimes (dm m v) η'.conductor = ∅ := by
    rw [hdm, hc]
    ext ℓ; simp only [eulerPrimes, mem_filter, Nat.mem_primeFactors, Finset.notMem_empty, iff_false]
    rintro ⟨⟨-, h, -⟩, h'⟩; exact h' h
  have hT : (m.totient : ℂ) / (dm m v).totient = 2 := by
    rw [hdm, hm6, Nat.totient_mul h6f]
    have : (Nat.totient 6 : ℂ) = 2 := by
      have : Nat.totient 6 = 2 := by decide
      rw [this]; norm_num
    rw [Nat.cast_mul, this]
    field_simp [(by exact_mod_cast (Nat.totient_pos.2 hf0).ne' : ((f.totient : ℕ) : ℂ) ≠ 0)]
  have hb : (v / 6).Coprime f := by
    have h6v : 6 ∣ v := hg ▸ Nat.gcd_dvd_right m v
    have hv : v = 6 * (v / 6) := (Nat.mul_div_cancel' h6v).symm
    have : m.gcd v = 6 * f.gcd (v / 6) := by rw [hm6, hv, Nat.gcd_mul_left, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hg] at this
    have h1 : f.gcd (v / 6) = 1 := by omega
    exact Nat.coprime_comm.1 h1
  rw [hE, prod_empty, hT, hg, primChar_lift' hdvd η (v / 6) hb]
  ring

noncomputable def PhiD1 {R : Type*} [CommRing R] [DecidableEq R] (A B b2 b3 : ℂ) (w : R)
    (u : R) : ℂ :=
  (if u = 6 * w then A else 0) + (if u = 3 * w then -b2 * A else 0) +
    (if u = 2 * w then -b3 * A else 0) + (if u = w then b2 * b3 * A else 0) +
    (if u = -2 * w then B else 0)

theorem psi_PhiD1 {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) (A B b2 b3 : ℂ) (w : ZMod N) :
    ∑ u : (ZMod N)ˣ, ψ (u : ZMod N) * PhiD1 A B b2 b3 w (u : ZMod N) =
      A * ψ (6 * w) - b2 * A * ψ (3 * w) - b3 * A * ψ (2 * w) + b2 * b3 * A * ψ w +
        B * ψ (-2 * w) := by
  have key : ∀ (X : ZMod N) (c : ℂ),
      ∑ u : (ZMod N)ˣ, ψ (u : ZMod N) * (if (u : ZMod N) = X then c else 0) = c * ψ X := by
    intro X c
    have := sum_indicator ψ 1 X isUnit_one
    simp only [mul_one, map_one, inv_one] at this
    rw [← this, mul_sum]
    refine sum_congr rfl (fun u _ => ?_)
    split_ifs <;> ring
  unfold PhiD1
  simp only [mul_add, sum_add_distrib, key]
  ring

theorem PhiD1_supp {R : Type*} [CommRing R] [DecidableEq R] {A B b2 b3 : ℂ} {w u : R}
    (h : PhiD1 A B b2 b3 w u ≠ 0) :
    u = 6 * w ∨ u = 3 * w ∨ u = 2 * w ∨ u = w ∨ u = -2 * w := by
  by_contra hno
  push Not at hno
  apply h
  unfold PhiD1
  rw [if_neg hno.1, if_neg hno.2.1, if_neg hno.2.2.1, if_neg hno.2.2.2.1, if_neg hno.2.2.2.2]
  ring

end D

theorem f_facts {m' : ℕ} (hm'0 : m' ≠ 0) (hv3 : m'.factorization 3 = 1) :
    m' = 3 * (m' / 3) ∧ ¬ 3 ∣ m' / 3 := by
  have h3 : 3 ∣ m' := by have := Nat.ordProj_dvd m' 3; rw [hv3, pow_one] at this; exact this
  refine ⟨(Nat.mul_div_cancel' h3).symm, ?_⟩
  intro h9
  have h9' : 3 ^ 2 ∣ m' := by
    obtain ⟨t, ht⟩ := h9
    exact ⟨t, by rw [← Nat.mul_div_cancel' h3, ht]; ring⟩
  have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hm'0).1 h9'
  omega

theorem sum3_nat (a : Fin 3 → ℕ) (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    a i + a j + a k = a 0 + a 1 + a 2 := by
  fin_cases i <;> fin_cases j <;> fin_cases k
  all_goals first
    | exact absurd rfl hij | exact absurd rfl hik | exact absurd rfl hjk
    | omega
    | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega)

section D2
variable {p r m m' : ℕ} [hp : Fact p.Prime] [NeZero m] [NeZero m']

theorem no_wrap (hpm : ¬ p ∣ m) (hm : m = 2 * m') (hodd : (HMod.hMod (m') (2)) = 1) (a : Fin 3 → ℕ)
    (hpos : ∀ t, 0 < a t) (hsum : a 0 + a 1 + a 2 = p ^ r * m) (i j k : Fin 3) (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (hpd : p ^ r ∣ a i + a j) (hm'd : m' ∣ a i + a j)
    (h2d : 2 ∣ a i + a j) : False := by
  have h2m' : (2 : ℕ).Coprime m' := Nat.coprime_two_left.2 (Nat.odd_iff.2 hodd)
  have hmd : m ∣ a i + a j := hm ▸ Nat.Coprime.mul_dvd_of_dvd_of_dvd h2m' h2d hm'd
  have hn : p ^ r * m ∣ a i + a j :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (Erdos634.LemmaSPhi.cop_pr hpm) hpd hmd
  have h3 := sum3_nat a i j k hij hik hjk
  have := Nat.le_of_dvd (by have := hpos i; omega) hn
  have := hpos k
  omega

theorem lemmaD2 (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) (hm : m = 2 * m')
    (hodd : (HMod.hMod (m') (2)) = 1) (hdvd : m' ∣ m) (a : Fin 3 → ℕ) (e : Fin 3 → ℚ) (hpos : ∀ t, 0 < a t)
    (hsum : a 0 + a 1 + a 2 = p ^ r * m)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : (HMod.hMod (a i) (2)) = 1)
    (hj : (HMod.hMod (a j) (2)) = 1) (hk : (HMod.hMod (a k) (2)) = 0)
    (hfi : ¬ p ∣ a i ∧ (a i).Coprime m') (hfj : ¬ p ∣ a j ∧ (a j).Coprime m')
    (hβ : (a j : ZMod (p ^ r)) = -(a i : ZMod (p ^ r))) :
    e i = 0 ∧ e j = 0 := by
  have rel := top_rel_all hp7 hr hpm hm hodd hdvd a e hsum hP i j k hij hik hjk hi hj hk hfi hfj
    (-1) (Or.inr rfl) (by rw [hβ]; push_cast; ring)
  obtain ⟨z, hz⟩ := zrep (d := m') (a i) (a j) hfj.2 (-1) (Or.inr rfl)
  rcases Erdos634.LemmaSL.rel_Gprime (d := m') (by omega) (e i) (e j) (a i) (a j) hfi.2 hfj.2 (-1)
    (Or.inr rfl) z hz rel with h | ⟨hSp, hE⟩
  · exact h
  have hzm : ((z : ℤ) : ZMod m') * (-(a j : ZMod m')) = a i := by
    have := (ZMod.intCast_eq_intCast_iff _ _ _).2 hz
    push_cast at this; linear_combination this
  have hz1 : ¬ z ≡ 1 [ZMOD m'] := by
    intro h1
    have hz1' : ((z : ℤ) : ZMod m') = 1 := by
      have := (ZMod.intCast_eq_intCast_iff z 1 m').2 h1; simpa using this
    rw [hz1'] at hzm
    refine no_wrap hpm hm hodd a hpos hsum i j k hij hik hjk ?_ ?_ (by omega)
    · rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [hβ]; ring
    · rw [← ZMod.natCast_eq_zero_iff]; push_cast; linear_combination -hzm
  obtain ⟨hv3, hz3, hzf, htau⟩ := sp_odd (NeZero.ne m') hodd hSp hz1
  rw [htau] at hE
  have hE' : e j = -e i := by rw [hE]; push_cast; ring
  obtain ⟨hmf, h3f⟩ := f_facts (NeZero.ne m') hv3
  set f := m' / 3 with hf_def
  haveI : NeZero f := ⟨fun h0 => NeZero.ne m' (by omega)⟩
  have hfm' : f ∣ m' := Dvd.intro_left 3 hmf.symm
  have hfm : f ∣ m := dvd_trans hfm' hdvd
  have hfodd : (HMod.hMod (f) (2)) = 1 := by omega
  obtain ⟨η₂, hη₂, hev⟩ := (Erdos634.LemmaSParity.exists_even_primitive_iff (NeZero.ne f)
    (by omega)).2 ⟨fun h => h3f (by omega), by omega⟩
  have hunitf : ∀ b : ℕ, b.Coprime f → η₂ (b : ZMod f) ≠ 0 := by
    intro b hb
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime b f).2 hb
    rw [← hu]; exact Erdos634.DirichletCRT.unit_val_ne_zero _ _
  have h2f : (2 : ℕ).Coprime f := Nat.coprime_two_left.2 (Nat.odd_iff.2 hfodd)
  have h3f' : (3 : ℕ).Coprime f := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3f
  have hη2 : η₂ 2 ≠ 0 := by have := hunitf 2 h2f; rwa [Nat.cast_ofNat] at this
  have hη3 : η₂ 3 ≠ 0 := by have := hunitf 3 h3f'; rwa [Nat.cast_ofNat] at this
  obtain ⟨ψ, hψ, hψodd, hψ2, hψ3⟩ :=
    Erdos634.LemmaSG2Avoid.lemmaG2 hp7 hr (η₂ 2)⁻¹ (η₂ 3)⁻¹ (inv_ne_zero hη2) (inv_ne_zero hη3)
  have hodd' : (chi ψ (changeLevel hfm η₂)).Odd := by
    show (chi ψ (changeLevel hfm η₂)) (-1) = -1
    rw [MulChar.coeToFun_mul, Pi.mul_apply,
      Erdos634.LemmaSG2.changeLevel_neg_one (Nat.dvd_mul_right (p ^ r) m) ψ,
      Erdos634.LemmaSG2.changeLevel_neg_one (Nat.dvd_mul_left m (p ^ r)) (changeLevel hfm η₂),
      Erdos634.LemmaSG2.changeLevel_neg_one hfm η₂, show ψ (-1) = -1 from hψodd,
      show η₂ (-1) = 1 from hev, mul_one]
  have hS := hP _ hodd' (by rw [conductor_chi hpm hψ]; exact Nat.dvd_mul_right _ _)
  rw [sum3 _ i j k hij hik hjk] at hS
  have hpk : p ∣ a k := by
    have h3 := sum3_zmod (m := m) a hsum i j k hij hik hjk
    rw [hβ] at h3
    have h0 : ((a k : ℕ) : ZMod (p ^ r)) = 0 := by linear_combination h3
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact dvd_trans (dvd_pow_self p (by omega)) h0
  rw [bracket_p_dvd hr hpm hψ _ _ hpk,
    descent_term hpm hm hodd hmf h3f hfm hψ hη₂ (a i) hfi.1 hi hfi.2,
    descent_term hpm hm hodd hmf h3f hfm hψ hη₂ (a j) hfj.1 hj hfj.2] at hS
  have hψj : ψ (a j : ZMod (p ^ r)) = -ψ (a i : ZMod (p ^ r)) := by
    rw [hβ, show -(a i : ZMod (p ^ r)) = (-1) * a i by ring, map_mul, show ψ (-1) = -1 from hψodd]
    ring
  have hηj : η₂ (a j : ZMod f) = η₂ (a i : ZMod f) := by
    have hc := congrArg (ZMod.castHom hfm' (ZMod f)) hzm
    rw [map_mul, map_neg, map_intCast, map_natCast, map_natCast] at hc
    have hzf' : ((z : ℤ) : ZMod f) = 1 := by
      have := (ZMod.intCast_eq_intCast_iff z 1 f).2 hzf; simpa using this
    rw [hzf'] at hc
    rw [show (a j : ZMod f) = (-1) * a i by linear_combination -hc, map_mul,
      show η₂ (-1) = 1 from hev, one_mul]
  rw [hψj, hηj] at hS
  have hF2 : (1 - ψ⁻¹ 2 * (η₂ 2)⁻¹) ≠ 0 := by
    intro h0
    apply hψ2
    rw [MulChar.inv_apply_eq_inv'] at h0
    apply eq_inv_of_mul_eq_one_left
    have hψ2' : ψ 2 ≠ 0 := by
      have := isUnit_small (r := r) hp.out (k := 2) (by norm_num) (by norm_num) hp7
      rw [Nat.cast_ofNat] at this
      obtain ⟨u, hu⟩ := this; rw [← hu]; exact Erdos634.DirichletCRT.unit_val_ne_zero _ _
    field_simp at h0
    linear_combination h0
  have hF3 : (1 - ψ⁻¹ 3 * (η₂ 3)⁻¹) ≠ 0 := by
    intro h0
    apply hψ3
    rw [MulChar.inv_apply_eq_inv'] at h0
    apply eq_inv_of_mul_eq_one_left
    have hψ3' : ψ 3 ≠ 0 := by
      have := isUnit_small (r := r) hp.out (k := 3) (by norm_num) (by norm_num) hp7
      rw [Nat.cast_ofNat] at this
      obtain ⟨u, hu⟩ := this; rw [← hu]; exact Erdos634.DirichletCRT.unit_val_ne_zero _ _
    field_simp at h0
    linear_combination h0
  have hψi : ψ (a i : ZMod (p ^ r)) ≠ 0 := by
    haveI : Fact (1 < p ^ r) := ⟨Nat.one_lt_pow (by omega) hp.out.one_lt⟩
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime (a i) (p ^ r)).2
      (Nat.Coprime.pow_right r ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hfi.1).symm)
    rw [← hu]; exact Erdos634.DirichletCRT.unit_val_ne_zero _ _
  have hηi : η₂ (a i : ZMod f) ≠ 0 := hunitf _ (hfi.2.coprime_dvd_right hfm')
  have hprod : ψ (a i : ZMod (p ^ r)) * η₂ (a i : ZMod f) * (1 - ψ⁻¹ 2 * (η₂ 2)⁻¹) *
      (1 - ψ⁻¹ 3 * (η₂ 3)⁻¹) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hψi hηi) hF2) hF3
  have key : (((e i : ℚ) : ℂ) - (e j : ℚ)) * (ψ (a i : ZMod (p ^ r)) * η₂ (a i : ZMod f) *
      (1 - ψ⁻¹ 2 * (η₂ 2)⁻¹) * (1 - ψ⁻¹ 3 * (η₂ 3)⁻¹)) = 0 := by linear_combination hS
  have heq : e i = e j := by
    have := (mul_eq_zero.1 key).resolve_right hprod
    exact_mod_cast sub_eq_zero.1 this
  constructor <;> linarith

end D2

section D1
variable {p r m m' : ℕ} [hp : Fact p.Prime] [NeZero m] [NeZero m']

set_option maxHeartbeats 1000000 in

theorem lemmaD1 (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) (hm : m = 2 * m')
    (hodd : (HMod.hMod (m') (2)) = 1) (hdvd : m' ∣ m) (a : Fin 3 → ℕ) (e : Fin 3 → ℚ) (hpos : ∀ t, 0 < a t)
    (hsum : a 0 + a 1 + a 2 = p ^ r * m)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0)
    (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hi : (HMod.hMod (a i) (2)) = 1)
    (hj : (HMod.hMod (a j) (2)) = 1) (hk : (HMod.hMod (a k) (2)) = 0)
    (hfi : ¬ p ∣ a i ∧ (a i).Coprime m') (hfj : ¬ p ∣ a j ∧ (a j).Coprime m')
    (hβ : (a j : ZMod (p ^ r)) = (a i : ZMod (p ^ r))) (hne : a i ≠ a j) :
    e i = 0 ∧ e j = 0 := by
  haveI : Fact (1 < p ^ r) := ⟨Nat.one_lt_pow (by omega) hp.out.one_lt⟩
  have rel := top_rel_all hp7 hr hpm hm hodd hdvd a e hsum hP i j k hij hik hjk hi hj hk hfi hfj
    1 (Or.inl rfl) (by rw [hβ]; push_cast; ring)
  obtain ⟨z, hz⟩ := zrep (d := m') (a i) (a j) hfj.2 1 (Or.inl rfl)
  rcases Erdos634.LemmaSL.rel_Gprime (d := m') (by omega) (e i) (e j) (a i) (a j) hfi.2 hfj.2 1
    (Or.inl rfl) z hz rel with h | ⟨hSp, hE⟩
  · exact h
  have hzm : ((z : ℤ) : ZMod m') * (a j : ZMod m') = a i := by
    have := (ZMod.intCast_eq_intCast_iff _ _ _).2 hz
    push_cast at this; linear_combination this
  have h3n := sum3_nat a i j k hij hik hjk
  have hz1 : ¬ z ≡ 1 [ZMOD m'] := by
    intro h1
    have hz1' : ((z : ℤ) : ZMod m') = 1 := by
      have := (ZMod.intCast_eq_intCast_iff z 1 m').2 h1; simpa using this
    rw [hz1', one_mul] at hzm
    have h2m' : (2 : ℕ).Coprime m' := Nat.coprime_two_left.2 (Nat.odd_iff.2 hodd)
    have hA : a i ≡ a j [MOD 2] := by unfold Nat.ModEq; omega
    have hB : a i ≡ a j [MOD m'] := (ZMod.natCast_eq_natCast_iff _ _ _).1 hzm.symm
    have hC := (Nat.modEq_and_modEq_iff_modEq_mul h2m').1 ⟨hA, hB⟩
    have hD : a i ≡ a j [MOD p ^ r] := (ZMod.natCast_eq_natCast_iff _ _ _).1 hβ.symm
    have hF := (Nat.modEq_and_modEq_iff_modEq_mul
      (hm ▸ Erdos634.LemmaSPhi.cop_pr (r := r) hpm)).1 ⟨hD, hC⟩
    have := hpos i; have := hpos j; have := hpos k
    exact hne (Nat.ModEq.eq_of_lt_of_lt hF (by rw [← hm]; omega) (by rw [← hm]; omega))
  obtain ⟨hv3, hz3, hzf, htau⟩ := sp_odd (NeZero.ne m') hodd hSp hz1
  rw [htau] at hE
  have hE' : e j = e i := by rw [hE]; push_cast; ring
  obtain ⟨hmf, h3f⟩ := f_facts (NeZero.ne m') hv3
  set f := m' / 3 with hf_def
  haveI : NeZero f := ⟨fun h0 => NeZero.ne m' (by omega)⟩
  have hfm' : f ∣ m' := Dvd.intro_left 3 hmf.symm
  have hfm : f ∣ m := dvd_trans hfm' hdvd
  have h3m' : 3 ∣ m' := Dvd.intro f hmf.symm
  have hfodd : (HMod.hMod (f) (2)) = 1 := by omega
  have h2f : (2 : ℕ).Coprime f := Nat.coprime_two_left.2 (Nat.odd_iff.2 hfodd)
  have h3f' : (3 : ℕ).Coprime f := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 h3f
  
  have hijf : (a j : ZMod f) = a i := by
    have hc := congrArg (ZMod.castHom hfm' (ZMod f)) hzm
    rw [map_mul, map_intCast, map_natCast, map_natCast] at hc
    have hzf' : ((z : ℤ) : ZMod f) = 1 := by
      have := (ZMod.intCast_eq_intCast_iff z 1 f).2 hzf; simpa using this
    rw [hzf', one_mul] at hc; exact hc
  have hsumf : ∀ d : ℕ, d ∣ m → ((a i : ℕ) : ZMod d) + a j + a k = 0 := by
    intro d hd
    have : ((a i + a j + a k : ℕ) : ZMod d) = 0 := by
      rw [h3n, hsum, Nat.cast_mul, (ZMod.natCast_eq_zero_iff _ _).2 hd, mul_zero]
    push_cast at this; exact this
  have hk3 : 3 ∣ a k := by
    have hc := congrArg (ZMod.castHom h3m' (ZMod 3)) hzm
    rw [map_mul, map_intCast, map_natCast, map_natCast] at hc
    have hz3' : ((z : ℤ) : ZMod 3) = -1 := by
      have := (ZMod.intCast_eq_intCast_iff z (-1) 3).2 hz3; simpa using this
    rw [hz3'] at hc
    have hs3 := hsumf 3 (dvd_trans h3m' hdvd)
    rw [← ZMod.natCast_eq_zero_iff]; linear_combination hs3 + hc
  have hkf : (a k).Coprime f := by
    have hs := hsumf f hfm
    rw [hijf] at hs
    have hu : IsUnit ((a k : ℕ) : ZMod f) := by
      have hai : IsUnit ((a i : ℕ) : ZMod f) :=
        (ZMod.isUnit_iff_coprime _ _).2 (hfi.2.coprime_dvd_right hfm')
      have h2u : IsUnit ((2 : ℕ) : ZMod f) := (ZMod.isUnit_iff_coprime _ _).2 h2f
      rw [show ((a k : ℕ) : ZMod f) = -(((2 : ℕ) : ZMod f) * a i) by push_cast; linear_combination hs]
      exact (h2u.mul hai).neg
    exact (ZMod.isUnit_iff_coprime _ _).1 hu
  have hai : IsUnit ((a i : ℕ) : ZMod (p ^ r)) := (ZMod.isUnit_iff_coprime _ _).2
    (Nat.Coprime.pow_right r ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hfi.1).symm)
  have hsP := sum3_zmod (m := m) a hsum i j k hij hik hjk
  rw [hβ] at hsP
  have hkP : IsUnit ((a k : ℕ) : ZMod (p ^ r)) := by
    have h2u := isUnit_small (r := r) hp.out (k := 2) (by norm_num) (by norm_num) hp7
    rw [show ((a k : ℕ) : ZMod (p ^ r)) = -(((2 : ℕ) : ZMod (p ^ r)) * a i) by
      push_cast; linear_combination hsP]
    exact (h2u.mul hai).neg
  have hpk : ¬ p ∣ a k := by
    intro hd
    have hc := (ZMod.isUnit_iff_coprime _ _).1 hkP
    have : p ∣ Nat.gcd (a k) (p ^ r) := Nat.dvd_gcd hd (dvd_pow_self p (by omega))
    rw [Nat.Coprime.gcd_eq_one hc] at this; exact hp.out.one_lt.ne' (Nat.dvd_one.1 this)
  have h6k : 6 ∣ a k := by omega
  have hm6 : m = 6 * f := by rw [hm, hmf]; ring
  have h6f : (6 : ℕ).Coprime f := Nat.Coprime.mul_left h2f h3f'
  have hg6 : m.gcd (a k) = 6 := by
    rw [hm6, Nat.gcd_comm, Nat.Coprime.gcd_mul (a k) h6f, Nat.gcd_eq_right h6k,
      Nat.Coprime.gcd_eq_one hkf]
  obtain ⟨η₂, hη₂, hev⟩ := (Erdos634.LemmaSParity.exists_even_primitive_iff (NeZero.ne f)
    (by omega)).2 ⟨fun h => h3f (by omega), by omega⟩
  have hunitf : ∀ b : ℕ, b.Coprime f → η₂ (b : ZMod f) ≠ 0 := by
    intro b hb
    obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime b f).2 hb
    rw [← hu]; exact Erdos634.DirichletCRT.unit_val_ne_zero _ _
  have hη2 : η₂ 2 ≠ 0 := by have := hunitf 2 h2f; rwa [Nat.cast_ofNat] at this
  have hη3 : η₂ 3 ≠ 0 := by have := hunitf 3 h3f'; rwa [Nat.cast_ofNat] at this
  have hηi : η₂ (a i : ZMod f) ≠ 0 := hunitf _ (hfi.2.coprime_dvd_right hfm')
  
  have u2 : IsUnit (2 : ZMod (p ^ r)) := by
    have := isUnit_small (r := r) hp.out (k := 2) (by norm_num) (by norm_num) hp7
    rwa [Nat.cast_ofNat] at this
  have u3 : IsUnit (3 : ZMod (p ^ r)) := by
    have := isUnit_small (r := r) hp.out (k := 3) (by norm_num) (by norm_num) hp7
    rwa [Nat.cast_ofNat] at this
  have u5 : IsUnit (5 : ZMod (p ^ r)) := by
    have := isUnit_small (r := r) hp.out (k := 5) (by norm_num) (by norm_num) hp7
    rwa [Nat.cast_ofNat] at this
  obtain ⟨k4, k6, k8, k9, k10, k12⟩ := small_units u2 u3 u5
  have k2 := u2; have k3 := u3; have k5 := u5
  set w := (6 : ZMod (p ^ r))⁻¹ * (a i : ZMod (p ^ r)) with hw_def
  have h66 : (6 : ZMod (p ^ r)) * (6 : ZMod (p ^ r))⁻¹ = 1 := ZMod.mul_inv_of_unit _ k6
  have h6w : (6 : ZMod (p ^ r)) * w = a i := by rw [hw_def, ← mul_assoc, h66, one_mul]
  have hw : IsUnit w := (IsUnit.of_mul_eq_one_right _ h66).mul hai
  have hk6 : ((a k / 6 : ℕ) : ZMod (p ^ r)) = -2 * w := by
    apply k6.mul_left_cancel
    have : (6 : ZMod (p ^ r)) * ((a k / 6 : ℕ) : ZMod (p ^ r)) = a k := by
      rw [show (6 : ZMod (p ^ r)) = ((6 : ℕ) : ZMod (p ^ r)) by norm_num, ← Nat.cast_mul,
        Nat.mul_div_cancel' h6k]
    rw [this]; linear_combination hsP + 2 * h6w
  set A : ℂ := (((e i : ℚ) : ℂ) + (e j : ℚ)) * η₂ (a i : ZMod f) with hA
  set B : ℂ := 2 * ((e k : ℚ) : ℂ) * η₂ ((a k / 6 : ℕ) : ZMod f) with hB
  set b2 : ℂ := (η₂ 2)⁻¹
  set b3 : ℂ := (η₂ 3)⁻¹
  have hvanD : ∀ ψ : DirichletCharacter ℂ (p ^ r), ψ.IsPrimitive → ψ (-1) = -1 →
      ∑ u : (ZMod (p ^ r))ˣ, ψ (u : ZMod (p ^ r)) * PhiD1 A B b2 b3 w (u : ZMod (p ^ r)) = 0 := by
    intro ψ hψ hψodd
    have hodd' : (chi ψ (changeLevel hfm η₂)).Odd := by
      show (chi ψ (changeLevel hfm η₂)) (-1) = -1
      rw [MulChar.coeToFun_mul, Pi.mul_apply,
        Erdos634.LemmaSG2.changeLevel_neg_one (Nat.dvd_mul_right (p ^ r) m) ψ,
        Erdos634.LemmaSG2.changeLevel_neg_one (Nat.dvd_mul_left m (p ^ r)) (changeLevel hfm η₂),
        Erdos634.LemmaSG2.changeLevel_neg_one hfm η₂, hψodd, show η₂ (-1) = 1 from hev, mul_one]
    have hS := hP _ hodd' (by rw [conductor_chi hpm hψ]; exact Nat.dvd_mul_right _ _)
    rw [sum3 _ i j k hij hik hjk,
      descent_term hpm hm hodd hmf h3f hfm hψ hη₂ (a i) hfi.1 hi hfi.2,
      descent_term hpm hm hodd hmf h3f hfm hψ hη₂ (a j) hfj.1 hj hfj.2,
      descent_term_six hpm hm hodd hmf h3f hfm hψ hη₂ (a k) hpk hg6, hβ, hijf] at hS
    rw [psi_PhiD1]
    have hψ2 : ψ 2 ≠ 0 := by obtain ⟨u, hu⟩ := u2; rw [← hu]; exact Erdos634.DirichletCRT.unit_val_ne_zero _ _
    have hψ3 : ψ 3 ≠ 0 := by obtain ⟨u, hu⟩ := u3; rw [← hu]; exact Erdos634.DirichletCRT.unit_val_ne_zero _ _
    have e6 : ψ (6 * w) = ψ (a i : ZMod (p ^ r)) := by rw [h6w]
    have e3 : ψ (3 * w) = ψ (a i : ZMod (p ^ r)) * ψ⁻¹ 2 := by
      rw [MulChar.inv_apply_eq_inv', ← h6w, show (6 : ZMod (p ^ r)) * w = 2 * (3 * w) by ring,
        map_mul ψ 2 (3 * w)]; field_simp
    have e2 : ψ (2 * w) = ψ (a i : ZMod (p ^ r)) * ψ⁻¹ 3 := by
      rw [MulChar.inv_apply_eq_inv', ← h6w, show (6 : ZMod (p ^ r)) * w = 3 * (2 * w) by ring,
        map_mul ψ 3 (2 * w)]; field_simp
    have e1 : ψ w = ψ (a i : ZMod (p ^ r)) * ψ⁻¹ 2 * ψ⁻¹ 3 := by
      rw [MulChar.inv_apply_eq_inv', MulChar.inv_apply_eq_inv', ← h6w,
        show (6 : ZMod (p ^ r)) * w = 2 * (3 * w) by ring, map_mul ψ 2 (3 * w), map_mul ψ 3 w]
      field_simp
    have em : ψ (-2 * w) = ψ ((a k / 6 : ℕ) : ZMod (p ^ r)) := by rw [hk6]
    rw [e6, e3, e2, e1, em]
    linear_combination hS
  set Φ : (ZMod (p ^ r))ˣ → ℂ := fun v => PhiD1 A B b2 b3 w (v : ZMod (p ^ r)) with hΦ
  have hsymD : ∀ v : (ZMod (p ^ r))ˣ, Φ v = Φ (-v) := by
    rcases Nat.lt_or_ge r 2 with hr1 | hr2
    · obtain rfl : r = 1 := by omega
      exact lemmaN_b Φ hvanD
    · let T : Fin 2 → Finset (ZMod (p ^ r)) := ![G w [6, -6, 3, -3, 2, -2], G w [1, -1]]
      have hsupp : ∀ v : (ZMod (p ^ r))ˣ, Φ v ≠ 0 ∨ Φ (-v) ≠ 0 →
          ∃ t, (v : ZMod (p ^ r)) ∈ T t := by
        intro v hv
        rcases hv with hv | hv
        · rcases PhiD1_supp hv with h1 | h1 | h1 | h1 | h1
          · exact ⟨0, mem_G 6 (by simp) (by rw [h1]; push_cast; ring)⟩
          · exact ⟨0, mem_G 3 (by simp) (by rw [h1]; push_cast; ring)⟩
          · exact ⟨0, mem_G 2 (by simp) (by rw [h1]; push_cast; ring)⟩
          · exact ⟨1, mem_G 1 (by simp) (by rw [h1]; push_cast; ring)⟩
          · exact ⟨0, mem_G (-2) (by simp) (by rw [h1]; push_cast; ring)⟩
        · simp only [Φ, Units.val_neg] at hv
          rcases PhiD1_supp hv with h1 | h1 | h1 | h1 | h1
          · exact ⟨0, mem_G (-6) (by simp) (by rw [← neg_neg (v : ZMod (p ^ r)), h1]; push_cast; ring)⟩
          · exact ⟨0, mem_G (-3) (by simp) (by rw [← neg_neg (v : ZMod (p ^ r)), h1]; push_cast; ring)⟩
          · exact ⟨0, mem_G (-2) (by simp) (by rw [← neg_neg (v : ZMod (p ^ r)), h1]; push_cast; ring)⟩
          · exact ⟨1, mem_G (-1) (by simp) (by rw [← neg_neg (v : ZMod (p ^ r)), h1]; push_cast; ring)⟩
          · exact ⟨0, mem_G 2 (by simp) (by rw [← neg_neg (v : ZMod (p ^ r)), h1]; push_cast; ring)⟩
      have hinj : ∀ t, ∀ x ∈ T t, ∀ y ∈ T t, IsUnit x → IsUnit y →
          ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) x =
            ZMod.castHom (dvd_pow_self p (by omega : r ≠ 0)) (ZMod p) y → x = y := by
        intro t
        fin_cases t
        · exact inj_group hp7 (by omega) [6, -6, 3, -3, 2, -2] (by decide) w
        · exact inj_group hp7 (by omega) [1, -1] (by decide) w
      intro v
      have := lemmaN_groups hr2 Φ (ε := -1) (Or.inr rfl) hvanD (k := 2) (by omega) T hsupp hinj v
      rw [this]; ring
  obtain ⟨U, hU⟩ := u3.mul hw
  have E := hsymD U
  simp only [Φ, Units.val_neg, hU] at E
  simp (disch := first | ring1 | (first | exact nek hw isUnit_one (by ring1) | exact nek hw isUnit_one.neg (by ring1) | exact nek hw k2 (by ring1) | exact nek hw k2.neg (by ring1) | exact nek hw k3 (by ring1) | exact nek hw k3.neg (by ring1) | exact nek hw k4 (by ring1) | exact nek hw k4.neg (by ring1) | exact nek hw k5 (by ring1) | exact nek hw k5.neg (by ring1) | exact nek hw k6 (by ring1) | exact nek hw k6.neg (by ring1) | exact nek hw k8 (by ring1) | exact nek hw k8.neg (by ring1) | exact nek hw k9 (by ring1) | exact nek hw k9.neg (by ring1) | exact nek hw k10 (by ring1) | exact nek hw k10.neg (by ring1) | exact nek hw k12 (by ring1) | exact nek hw k12.neg (by ring1)) | assumption) only [PhiD1, if_pos, if_neg, ↓reduceIte] at E
  have hA0 : A = 0 := by
    have : b2 * A = 0 := by linear_combination -E
    exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero hη2)
  have hsum0 : (((e i : ℚ) : ℂ) + (e j : ℚ)) = 0 := (mul_eq_zero.1 hA0).resolve_right hηi
  have : e i + e j = 0 := by exact_mod_cast hsum0
  constructor <;> linarith

end D1

end Erdos634.LemmaSEvenD
end PackMod_26_02

section PackMod_26_03
namespace Erdos634.PlacementCompleteness

open Erdos634.Geometry Erdos634.Geometry.Dissection Set MeasureTheory

def LexLE (v p : Plane) : Prop := v 1 < p 1 ∨ (v 1 = p 1 ∧ v 0 ≤ p 0)

def unfilled {N : ℕ} (D : Dissection N) (S : Finset (Fin N)) : Set Plane :=
  D.target.carrier \ ⋃ i ∈ S, (D.tile i).carrier

noncomputable def perp (d : Plane) : Plane := Erdos634.CertCoord.mkPt (-(d 1)) (d 0)

@[simp] theorem perp_zero (d : Plane) : perp d 0 = -(d 1) := by simp [perp]
@[simp] theorem perp_one (d : Plane) : perp d 1 = d 0 := by simp [perp]

theorem plane_ext {p q : Plane} (h0 : p 0 = q 0) (h1 : p 1 = q 1) : p = q := by
  refine PiLp.ext ?_
  intro i
  fin_cases i
  · exact h0
  · exact h1

theorem dist_sq_coord (x y : Plane) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

theorem not_isOpen_subset_frontiers {N : ℕ} (D : Dissection N) (S : Finset (Fin N))
    {W : Set Plane} (hW : IsOpen W) (hne : W.Nonempty)
    (hsub : W ⊆ ⋃ i ∈ S, frontier (D.tile i).carrier) : False := by
  have hpos : 0 < volume W := hW.measure_pos volume hne
  have hnull : volume (⋃ i ∈ S, frontier (D.tile i).carrier) = 0 := by
    have h := (measure_biUnion_null_iff (μ := volume) (I := (S : Set (Fin N)))
      S.countable_toSet (s := fun i => frontier (D.tile i).carrier)).mpr
      (fun i _ => (D.tile i).volume_frontier)
    simpa using h
  exact absurd (measure_mono_null hsub hnull) hpos.ne'

theorem mem_frontier_of_mem_interior_unplaced {N : ℕ} (D : Dissection N) (S : Finset (Fin N))
    {j : Fin N} (hj : j ∉ S) {p : Plane} (hp : p ∈ interior (D.tile j).carrier)
    (hpl : p ∈ ⋃ i ∈ S, (D.tile i).carrier) :
    p ∈ ⋃ i ∈ S, frontier (D.tile i).carrier := by
  rw [Set.mem_iUnion₂] at hpl ⊢
  obtain ⟨i, hi, hpi⟩ := hpl
  refine ⟨i, hi, subset_closure hpi, ?_⟩
  intro hint
  have hij : i ≠ j := fun h => hj (h ▸ hi)
  exact Set.disjoint_left.mp (D.interiors_disjoint hij) hint hp

theorem exists_unplaced_of_mem_unfilled {N : ℕ} (D : Dissection N) (S : Finset (Fin N))
    {p : Plane} (hp : p ∈ unfilled D S) : ∃ j, j ∉ S ∧ p ∈ (D.tile j).carrier := by
  obtain ⟨hpt, hnot⟩ := hp
  obtain ⟨j, hj⟩ := D.exists_tile_mem hpt
  refine ⟨j, ?_, hj⟩
  intro hjS
  exact hnot (Set.mem_iUnion₂.mpr ⟨j, hjS, hj⟩)

theorem exists_unplaced_of_mem_closure {N : ℕ} (D : Dissection N) (S : Finset (Fin N))
    {p : Plane} (hp : p ∈ closure (unfilled D S)) : ∃ j, j ∉ S ∧ p ∈ (D.tile j).carrier := by
  classical
  have hsub : unfilled D S ⊆ ⋃ j ∈ (Finset.univ.filter fun j => j ∉ S), (D.tile j).carrier := by
    intro q hq
    obtain ⟨j, hj, hqj⟩ := exists_unplaced_of_mem_unfilled D S hq
    exact Set.mem_iUnion₂.mpr ⟨j, by simp [hj], hqj⟩
  have hcl : IsClosed (⋃ j ∈ (Finset.univ.filter fun j => j ∉ S), (D.tile j).carrier) :=
    isClosed_biUnion_finset fun j _ => (D.tile j).isCompact.isClosed
  have := closure_minimal hsub hcl hp
  obtain ⟨j, hj, hpj⟩ := Set.mem_iUnion₂.mp this
  exact ⟨j, by simpa using hj, hpj⟩

theorem carrier_subset_closure_unfilled {N : ℕ} (D : Dissection N) (S : Finset (Fin N))
    {j : Fin N} (hj : j ∉ S) : (D.tile j).carrier ⊆ closure (unfilled D S) := by
  have hint : interior (D.tile j).carrier ⊆ closure (unfilled D S) := by
    intro x hx
    rw [mem_closure_iff]
    intro o ho hxo
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hW : IsOpen (o ∩ interior (D.tile j).carrier) := ho.inter isOpen_interior
    have hne : (o ∩ interior (D.tile j).carrier).Nonempty := ⟨x, hxo, hx⟩
    refine not_isOpen_subset_frontiers D S hW hne ?_
    intro y ⟨hyo, hyi⟩
    have hyt : y ∈ D.target.carrier :=
      Erdos634.BaseSelection.tile_subset_target D j (interior_subset hyi)
    have hyU : y ∉ unfilled D S := fun h => by
      have : y ∈ o ∩ unfilled D S := ⟨hyo, h⟩
      rw [hemp] at this; exact this
    have hpl : y ∈ ⋃ i ∈ S, (D.tile i).carrier := by
      by_contra hn; exact hyU ⟨hyt, hn⟩
    exact mem_frontier_of_mem_interior_unplaced D S hj hyi hpl
  have h1 : closure (interior (D.tile j).carrier) = closure (D.tile j).carrier :=
    (D.tile j).convex.closure_interior_eq_closure_of_nonempty_interior
      (D.tile j).interior_nonempty
  have h2 : closure (D.tile j).carrier = (D.tile j).carrier :=
    (D.tile j).isCompact.isClosed.closure_eq
  calc (D.tile j).carrier = closure (interior (D.tile j).carrier) := by rw [h1, h2]
    _ ⊆ closure (closure (unfilled D S)) := closure_mono hint
    _ = closure (unfilled D S) := closure_closure

theorem lexmin_carrier_is_vertex (T : Tri) {v : Plane} (hv : v ∈ T.carrier)
    (hlex : ∀ p ∈ T.carrier, LexLE v p) : ∃ k, T.pts k = v := by
  classical
  set s : Finset Plane := Finset.univ.image T.pts with hs
  have hcar : T.carrier = convexHull ℝ (s : Set Plane) := by
    rw [Tri.carrier, hs, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hmem : ∀ w ∈ s, w ∈ T.carrier := fun w hw => by
    rw [hcar]; exact subset_convexHull ℝ _ hw
  
  set f₁ : Plane →ₗ[ℝ] ℝ := crossL (Erdos634.CertCoord.mkPt (-1) 0) with hf₁
  have hf₁v : ∀ w : Plane, f₁ w = -(w 1) := fun w => by simp [hf₁, cross]
  have hle₁ : ∀ w ∈ s, f₁ w ≤ f₁ v := by
    intro w hw
    rw [hf₁v, hf₁v]
    rcases hlex w (hmem w hw) with h | ⟨h, _⟩ <;> linarith
  have hv₁ : v ∈ convexHull ℝ (s : Set Plane) := by rw [← hcar]; exact hv
  have hstep₁ := Erdos634.SupportFace.mem_convexHull_max f₁ (f₁ v) s hle₁ hv₁ rfl
  set s₁ := s.filter (fun w => f₁ w = f₁ v) with hs₁
  have hs₁mem : ∀ w ∈ s₁, w ∈ s ∧ w 1 = v 1 := fun w hw => by
    rw [hs₁, Finset.mem_filter] at hw
    refine ⟨hw.1, ?_⟩
    have := hw.2; rw [hf₁v, hf₁v] at this; linarith
  
  set f₂ : Plane →ₗ[ℝ] ℝ := crossL (Erdos634.CertCoord.mkPt 0 1) with hf₂
  have hf₂v : ∀ w : Plane, f₂ w = -(w 0) := fun w => by simp [hf₂, cross]
  have hle₂ : ∀ w ∈ s₁, f₂ w ≤ f₂ v := by
    intro w hw
    obtain ⟨hws, hw1⟩ := hs₁mem w hw
    rw [hf₂v, hf₂v]
    rcases hlex w (hmem w hws) with h | ⟨_, h⟩
    · linarith
    · linarith
  have hstep₂ := Erdos634.SupportFace.mem_convexHull_max f₂ (f₂ v) s₁ hle₂ hstep₁ rfl
  set s₂ := s₁.filter (fun w => f₂ w = f₂ v) with hs₂
  have hs₂mem : ∀ w ∈ s₂, w ∈ s ∧ w = v := fun w hw => by
    rw [hs₂, Finset.mem_filter] at hw
    obtain ⟨hws, hw1⟩ := hs₁mem w hw.1
    have hw0 : w 0 = v 0 := by
      have := hw.2; rw [hf₂v, hf₂v] at this; linarith
    exact ⟨hws, plane_ext hw0 hw1⟩
  
  have hne : s₂.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at hstep₂
    simp at hstep₂
  obtain ⟨w, hw⟩ := hne
  obtain ⟨hws, hwv⟩ := hs₂mem w hw
  rw [hs, Finset.mem_image] at hws
  obtain ⟨k, _, hk⟩ := hws
  exact ⟨k, hk.trans hwv⟩

theorem unplaced_corner_at_lexmin {N : ℕ} (D : Dissection N) (S : Finset (Fin N)) {v : Plane}
    (hlex : ∀ p ∈ closure (unfilled D S), LexLE v p)
    {j : Fin N} (hj : j ∉ S) (hv : v ∈ (D.tile j).carrier) : ∃ k, (D.tile j).pts k = v :=
  lexmin_carrier_is_vertex (D.tile j) hv
    (fun p hp => hlex p (carrier_subset_closure_unfilled D S hj hp))

theorem coord_edge_combo (T : Tri) (a b : ℝ) :
    T.basis.coord 0 (T.pts 0 + a • (T.pts 1 - T.pts 0) + b • (T.pts 2 - T.pts 0)) = 1 - a - b ∧
    T.basis.coord 1 (T.pts 0 + a • (T.pts 1 - T.pts 0) + b • (T.pts 2 - T.pts 0)) = a ∧
    T.basis.coord 2 (T.pts 0 + a • (T.pts 1 - T.pts 0) + b • (T.pts 2 - T.pts 0)) = b := by
  have hx : T.pts 0 + a • (T.pts 1 - T.pts 0) + b • (T.pts 2 - T.pts 0)
      = (![1 - a - b, a, b] : Fin 3 → ℝ) 0 • T.pts 0 + (![1 - a - b, a, b] : Fin 3 → ℝ) 1 • T.pts 1
        + (![1 - a - b, a, b] : Fin 3 → ℝ) 2 • T.pts 2 := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons]
    module
  have hsum : (![1 - a - b, a, b] : Fin 3 → ℝ) 0 + (![1 - a - b, a, b] : Fin 3 → ℝ) 1
      + (![1 - a - b, a, b] : Fin 3 → ℝ) 2 = 1 := by simp; ring
  refine ⟨?_, ?_, ?_⟩
  · have := Erdos634.Subdivision.Tri.coord_eq_of_combo T _ _ hsum hx 0; simpa using this
  · have := Erdos634.Subdivision.Tri.coord_eq_of_combo T _ _ hsum hx 1; simpa using this
  · have := Erdos634.Subdivision.Tri.coord_eq_of_combo T _ _ hsum hx 2; simpa using this

theorem edge_combo_mem_iff (T : Tri) (a b : ℝ) :
    (T.pts 0 + a • (T.pts 1 - T.pts 0) + b • (T.pts 2 - T.pts 0) ∈ T.carrier ↔
      0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ 1) ∧
    (T.pts 0 + a • (T.pts 1 - T.pts 0) + b • (T.pts 2 - T.pts 0) ∈ interior T.carrier ↔
      0 < a ∧ 0 < b ∧ a + b < 1) := by
  obtain ⟨h0, h1, h2⟩ := coord_edge_combo T a b
  constructor
  · rw [T.carrier_eq_nonneg_coord]
    simp only [Set.mem_setOf_eq]
    constructor
    · intro h
      have := h 0; have := h 1; have := h 2
      rw [h0] at *; rw [h1] at *; rw [h2] at *
      refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨ha, hb, hab⟩ k
      fin_cases k
      · simp only [Fin.zero_eta]; rw [h0]; linarith
      · simp only [Fin.mk_one]; rw [h1]; linarith
      · rw [show (⟨2, by norm_num⟩ : Fin 3) = 2 from rfl, h2]; linarith
  · rw [T.mem_interior_iff_coord_pos]
    constructor
    · intro h
      have := h 0; have := h 1; have := h 2
      rw [h0] at *; rw [h1] at *; rw [h2] at *
      refine ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨ha, hb, hab⟩ k
      fin_cases k
      · simp only [Fin.zero_eta]; rw [h0]; linarith
      · simp only [Fin.mk_one]; rw [h1]; linarith
      · rw [show (⟨2, by norm_num⟩ : Fin 3) = 2 from rfl, h2]; linarith

end Erdos634.PlacementCompleteness

namespace Erdos634.PlacementCompleteness

open Erdos634.Geometry Erdos634.Geometry.Dissection Set MeasureTheory

theorem decompose_edge_frame (T : Tri) (u : Plane) :
    u = (cross u (T.pts 2 - T.pts 0) / T.det) • (T.pts 1 - T.pts 0)
        + (cross (T.pts 1 - T.pts 0) u / T.det) • (T.pts 2 - T.pts 0) := by
  have hΔ := T.det_ne_zero
  refine plane_ext ?_ ?_
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hΔ]
    simp only [cross, Tri.det, PiLp.sub_apply]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hΔ]
    simp only [cross, Tri.det, PiLp.sub_apply]; ring

theorem coords_of_decomp (T : Tri) {u : Plane} {a b : ℝ}
    (h : u = a • (T.pts 1 - T.pts 0) + b • (T.pts 2 - T.pts 0)) :
    u 0 = a * (T.pts 1 - T.pts 0) 0 + b * (T.pts 2 - T.pts 0) 0 ∧
    u 1 = a * (T.pts 1 - T.pts 0) 1 + b * (T.pts 2 - T.pts 0) 1 := by
  constructor
  · have := congrArg (fun p : Plane => p 0) h; simpa using this
  · have := congrArg (fun p : Plane => p 1) h; simpa using this

theorem exists_delta_lin (a a' : ℝ) (h : 0 < a ∨ (a = 0 ∧ a' < 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : ℝ, 0 < s → s < δ → 0 < a - s * a' := by
  rcases h with ha | ⟨ha, ha'⟩
  · refine ⟨a / (|a'| + 1), by positivity, fun s hs hsδ => ?_⟩
    have h1 : s * (|a'| + 1) < a := by
      rwa [lt_div_iff₀ (by positivity)] at hsδ
    have h2 : s * a' ≤ s * |a'| := mul_le_mul_of_nonneg_left (le_abs_self a') hs.le
    nlinarith
  · exact ⟨1, one_pos, fun s hs _ => by rw [ha]; nlinarith⟩

theorem wedge_interior (T : Tri) (d n : Plane) (a b a' b' : ℝ)
    (hd : d = a • (T.pts 1 - T.pts 0) + b • (T.pts 2 - T.pts 0))
    (hn : n = a' • (T.pts 1 - T.pts 0) + b' • (T.pts 2 - T.pts 0))
    (ha : 0 < a ∨ (a = 0 ∧ a' < 0)) (hb : 0 < b ∨ (b = 0 ∧ b' < 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t s : ℝ, 0 < t → t < δ → 0 < s → s < δ →
      T.pts 0 + t • (d - s • n) ∈ interior T.carrier := by
  obtain ⟨δa, hδa, ha'⟩ := exists_delta_lin a a' ha
  obtain ⟨δb, hδb, hb'⟩ := exists_delta_lin b b' hb
  set M : ℝ := |a| + |b| + |a'| + |b'| + 1 with hM
  have hMpos : 0 < M := by positivity
  refine ⟨min δa (min δb (min 1 (1 / M))), by positivity, fun t s ht htδ hs hsδ => ?_⟩
  have hsa : s < δa := lt_of_lt_of_le hsδ (min_le_left _ _)
  have hsb : s < δb := lt_of_lt_of_le hsδ ((min_le_right _ _).trans (min_le_left _ _))
  have hs1 : s < 1 := lt_of_lt_of_le hsδ
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have htM : t < 1 / M := lt_of_lt_of_le htδ
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hpt : T.pts 0 + t • (d - s • n)
      = T.pts 0 + (t * (a - s * a')) • (T.pts 1 - T.pts 0)
        + (t * (b - s * b')) • (T.pts 2 - T.pts 0) := by
    rw [hd, hn]; module
  rw [hpt, (edge_combo_mem_iff T _ _).2]
  have h1 := ha' s hs hsa
  have h2 := hb' s hs hsb
  refine ⟨mul_pos ht h1, mul_pos ht h2, ?_⟩
  have hsa' : -(s * a') ≤ s * |a'| := by
    have := mul_le_mul_of_nonneg_left (neg_le_abs a') hs.le; linarith
  have hsb' : -(s * b') ≤ s * |b'| := by
    have := mul_le_mul_of_nonneg_left (neg_le_abs b') hs.le; linarith
  have hsa1 : s * |a'| ≤ |a'| := mul_le_of_le_one_left (abs_nonneg a') hs1.le
  have hsb1 : s * |b'| ≤ |b'| := mul_le_of_le_one_left (abs_nonneg b') hs1.le
  have hsum : (a - s * a') + (b - s * b') ≤ M := by
    rw [hM]; linarith [le_abs_self a, le_abs_self b]
  have htM' : t * M < 1 := by rwa [lt_div_iff₀ hMpos] at htM
  calc t * (a - s * a') + t * (b - s * b') = t * ((a - s * a') + (b - s * b')) := by ring
    _ ≤ t * M := mul_le_mul_of_nonneg_left hsum ht.le
    _ < 1 := htM'

theorem wedge_exclusion (T : Tri) (d n : Plane) (a b a' b' : ℝ)
    (hd : d = a • (T.pts 1 - T.pts 0) + b • (T.pts 2 - T.pts 0))
    (hn : n = a' • (T.pts 1 - T.pts 0) + b' • (T.pts 2 - T.pts 0))
    (h : a < 0 ∨ b < 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t s : ℝ, 0 < t → t < δ → 0 < s → s < δ →
      T.pts 0 + t • (d + s • n) ∉ T.carrier := by
  have hpt : ∀ t s : ℝ, T.pts 0 + t • (d + s • n)
      = T.pts 0 + (t * (a + s * a')) • (T.pts 1 - T.pts 0)
        + (t * (b + s * b')) • (T.pts 2 - T.pts 0) := by
    intro t s; rw [hd, hn]; module
  rcases h with ha | hb
  · refine ⟨-a / (|a'| + 1), div_pos (neg_pos.mpr ha) (by positivity), fun t s ht htδ hs hsδ => ?_⟩
    rw [hpt, (edge_combo_mem_iff T _ _).1]
    rintro ⟨h1, -, -⟩
    have h2 : s * (|a'| + 1) < -a := by rwa [lt_div_iff₀ (by positivity)] at hsδ
    have h3 : s * a' ≤ s * |a'| := mul_le_mul_of_nonneg_left (le_abs_self a') hs.le
    have h4 : a + s * a' < 0 := by nlinarith
    have : t * (a + s * a') < 0 := mul_neg_of_pos_of_neg ht h4
    linarith
  · refine ⟨-b / (|b'| + 1), div_pos (neg_pos.mpr hb) (by positivity), fun t s ht htδ hs hsδ => ?_⟩
    rw [hpt, (edge_combo_mem_iff T _ _).1]
    rintro ⟨-, h1, -⟩
    have h2 : s * (|b'| + 1) < -b := by rwa [lt_div_iff₀ (by positivity)] at hsδ
    have h3 : s * b' ≤ s * |b'| := mul_le_mul_of_nonneg_left (le_abs_self b') hs.le
    have h4 : b + s * b' < 0 := by nlinarith
    have : t * (b + s * b') < 0 := mul_neg_of_pos_of_neg ht h4
    linarith

theorem cross_anticomm (u w : Plane) : cross u w = -(cross w u) := by
  simp only [cross]; ring

theorem norm_sq_pos_of_det (T : Tri) :
    0 < (T.pts 1 - T.pts 0) 0 ^ 2 + (T.pts 1 - T.pts 0) 1 ^ 2 ∧
    0 < (T.pts 2 - T.pts 0) 0 ^ 2 + (T.pts 2 - T.pts 0) 1 ^ 2 := by
  have hΔ := T.det_ne_zero
  have hΔe : T.det = (T.pts 1 - T.pts 0) 0 * (T.pts 2 - T.pts 0) 1
      - (T.pts 1 - T.pts 0) 1 * (T.pts 2 - T.pts 0) 0 := rfl
  constructor
  · by_contra hcon
    push_neg at hcon
    have h0 : (T.pts 1 - T.pts 0) 0 = 0 := by nlinarith [sq_nonneg ((T.pts 1 - T.pts 0) 0), sq_nonneg ((T.pts 1 - T.pts 0) 1)]
    have h1 : (T.pts 1 - T.pts 0) 1 = 0 := by nlinarith [sq_nonneg ((T.pts 1 - T.pts 0) 0), sq_nonneg ((T.pts 1 - T.pts 0) 1)]
    apply hΔ; rw [hΔe, h0, h1]; ring
  · by_contra hcon
    push_neg at hcon
    have h0 : (T.pts 2 - T.pts 0) 0 = 0 := by nlinarith [sq_nonneg ((T.pts 2 - T.pts 0) 0), sq_nonneg ((T.pts 2 - T.pts 0) 1)]
    have h1 : (T.pts 2 - T.pts 0) 1 = 0 := by nlinarith [sq_nonneg ((T.pts 2 - T.pts 0) 0), sq_nonneg ((T.pts 2 - T.pts 0) 1)]
    apply hΔ; rw [hΔe, h0, h1]; ring

theorem corner_edge_dichotomy (T : Tri) (d : Plane) (hunit : d 0 ^ 2 + d 1 ^ 2 = 1)
    (hCW : ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ t s : ℝ, 0 < t → t < δ → 0 < s → s < δ →
      T.pts 0 + t • (d - s • perp d) ∈ interior T.carrier) :
    (∃ δ : ℝ, 0 < δ ∧ ∀ t s : ℝ, 0 < t → t < δ → 0 < s → s < δ →
        T.pts 0 + t • (d + s • perp d) ∉ T.carrier) ∨
    (∃ k₁ k₂ : Fin 3, k₁ ≠ 0 ∧ k₂ ≠ 0 ∧ k₁ ≠ k₂ ∧
        (∃ c : ℝ, 0 < c ∧ T.pts k₁ = T.pts 0 + c • d) ∧
        0 < cross d (T.pts k₂ - T.pts 0)) := by
  have hΔ := T.det_ne_zero
  obtain ⟨he₁, he₂⟩ := norm_sq_pos_of_det T
  set A := cross d (T.pts 2 - T.pts 0) / T.det with hA
  set B := cross (T.pts 1 - T.pts 0) d / T.det with hB
  set A' := cross (perp d) (T.pts 2 - T.pts 0) / T.det with hA'
  set B' := cross (T.pts 1 - T.pts 0) (perp d) / T.det with hB'
  have hd : d = A • (T.pts 1 - T.pts 0) + B • (T.pts 2 - T.pts 0) := decompose_edge_frame T d
  have hn : perp d = A' • (T.pts 1 - T.pts 0) + B' • (T.pts 2 - T.pts 0) :=
    decompose_edge_frame T (perp d)
  obtain ⟨hd0, hd1⟩ := coords_of_decomp T hd
  have hAΔ : A * T.det = cross d (T.pts 2 - T.pts 0) := by rw [hA]; field_simp
  have hBΔ : B * T.det = cross (T.pts 1 - T.pts 0) d := by rw [hB]; field_simp
  have hA'Δ : A' * T.det = cross (perp d) (T.pts 2 - T.pts 0) := by rw [hA']; field_simp
  have hB'Δ : B' * T.det = cross (T.pts 1 - T.pts 0) (perp d) := by rw [hB']; field_simp
  rcases lt_trichotomy A 0 with hAn | hA0 | hAp
  · exact Or.inl (wedge_exclusion T d (perp d) A B A' B' hd hn (Or.inl hAn))
  · rcases lt_trichotomy B 0 with hBn | hB0 | hBp
    · exact Or.inl (wedge_exclusion T d (perp d) A B A' B' hd hn (Or.inr hBn))
    · exfalso
      rw [hA0, hB0] at hd0 hd1
      simp only [zero_mul, add_zero] at hd0 hd1
      rw [hd0, hd1] at hunit; norm_num at hunit
    · by_cases hA'n : A' < 0
      · exact absurd (wedge_interior T d (perp d) A B A' B' hd hn (Or.inr ⟨hA0, hA'n⟩)
          (Or.inl hBp)) hCW
      · push_neg at hA'n
        rw [hA0] at hd0 hd1
        simp only [zero_mul, zero_add] at hd0 hd1
        have hcr : cross (perp d) (T.pts 2 - T.pts 0)
            = -(B * ((T.pts 2 - T.pts 0) 0 ^ 2 + (T.pts 2 - T.pts 0) 1 ^ 2)) := by
          simp only [cross, perp_zero, perp_one]
          rw [hd0, hd1]; ring
        have hΔneg : T.det < 0 := by
          have h1 : cross (perp d) (T.pts 2 - T.pts 0) < 0 := by
            rw [hcr]; nlinarith
          rw [← hA'Δ] at h1
          by_contra hge; push_neg at hge
          have := mul_nonneg hA'n hge; linarith
        refine Or.inr ⟨2, 1, by decide, by decide, by decide, ⟨1 / B, by positivity, ?_⟩, ?_⟩
        · have hdB : d = B • (T.pts 2 - T.pts 0) := by rw [hd, hA0, zero_smul, zero_add]
          have : (1 / B) • d = T.pts 2 - T.pts 0 := by
            rw [hdB, smul_smul, one_div_mul_cancel hBp.ne', one_smul]
          rw [this]; abel
        · rw [cross_anticomm, ← hBΔ]
          have := mul_neg_of_pos_of_neg hBp hΔneg; linarith
  · rcases lt_trichotomy B 0 with hBn | hB0 | hBp
    · exact Or.inl (wedge_exclusion T d (perp d) A B A' B' hd hn (Or.inr hBn))
    · by_cases hB'n : B' < 0
      · exact absurd (wedge_interior T d (perp d) A B A' B' hd hn (Or.inl hAp)
          (Or.inr ⟨hB0, hB'n⟩)) hCW
      · push_neg at hB'n
        rw [hB0] at hd0 hd1
        simp only [zero_mul, add_zero] at hd0 hd1
        have hcr : cross (T.pts 1 - T.pts 0) (perp d)
            = A * ((T.pts 1 - T.pts 0) 0 ^ 2 + (T.pts 1 - T.pts 0) 1 ^ 2) := by
          simp only [cross, perp_zero, perp_one]
          rw [hd0, hd1]; ring
        have hΔpos : 0 < T.det := by
          have h1 : 0 < cross (T.pts 1 - T.pts 0) (perp d) := by rw [hcr]; positivity
          rw [← hB'Δ] at h1
          by_contra hge; push_neg at hge
          have := mul_nonpos_of_nonneg_of_nonpos hB'n hge; linarith
        refine Or.inr ⟨1, 2, by decide, by decide, by decide, ⟨1 / A, by positivity, ?_⟩, ?_⟩
        · have hdA : d = A • (T.pts 1 - T.pts 0) := by rw [hd, hB0, zero_smul, add_zero]
          have : (1 / A) • d = T.pts 1 - T.pts 0 := by
            rw [hdA, smul_smul, one_div_mul_cancel hAp.ne', one_smul]
          rw [this]; abel
        · rw [← hAΔ]; positivity
    · exact absurd (wedge_interior T d (perp d) A B A' B' hd hn (Or.inl hAp) (Or.inl hBp)) hCW

theorem exists_uniform_delta {ι : Type*} (F : Finset ι) (P : ι → ℝ → Prop)
    (hmono : ∀ i (δ δ' : ℝ), δ' ≤ δ → P i δ → P i δ')
    (h : ∀ i ∈ F, ∃ δ : ℝ, 0 < δ ∧ P i δ) : ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ F, P i δ := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert a F _ ih =>
    obtain ⟨δ₁, hδ₁, hP₁⟩ := h a (Finset.mem_insert_self a F)
    obtain ⟨δ₂, hδ₂, hP₂⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hmono _ _ _ (min_le_left _ _) hP₁
    · exact hmono _ _ _ (min_le_right _ _) (hP₂ i hi)

theorem relabel_carrier (T : Tri) (τ : Equiv.Perm (Fin 3)) : (T.relabel τ).carrier = T.carrier := by
  show convexHull ℝ (Set.range (T.pts ∘ τ)) = convexHull ℝ (Set.range T.pts)
  rw [τ.surjective.range_comp T.pts]

theorem not_cw_wedge_interior {N : ℕ} (D : Dissection N) (S : Finset (Fin N)) {v d : Plane}
    (hunit : d 0 ^ 2 + d 1 ^ 2 = 1)
    (hblocked : ∃ δ : ℝ, 0 < δ ∧ ∀ t s : ℝ, 0 < t → t < δ → 0 < s → s < δ →
      v + t • (d - s • perp d) ∉ unfilled D S)
    {j : Fin N} (hj : j ∉ S) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ ∀ t s : ℝ, 0 < t → t < δ → 0 < s → s < δ →
      v + t • (d - s • perp d) ∈ interior (D.tile j).carrier := by
  rintro ⟨δ₁, hδ₁, hint⟩
  obtain ⟨δ₂, hδ₂, hbl⟩ := hblocked
  set δ := min δ₁ δ₂ with hδdef
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hδ1 : δ ≤ δ₁ := min_le_left _ _
  have hδ2 : δ ≤ δ₂ := min_le_right _ _
  
  set f₁ : Plane → ℝ := fun p => d 0 * (p 0 - v 0) + d 1 * (p 1 - v 1) with hf₁
  set f₂ : Plane → ℝ := fun p => d 0 * (p 1 - v 1) - d 1 * (p 0 - v 0) with hf₂
  have h0 : Continuous fun q : Plane => q 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous
  have h1 : Continuous fun q : Plane => q 1 :=
    (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).continuous
  have hc₁ : Continuous f₁ := by rw [hf₁]; fun_prop
  have hc₂ : Continuous f₂ := by rw [hf₂]; fun_prop
  set W : Set Plane := {p | 0 < f₁ p} ∩ {p | f₁ p < δ} ∩ {p | -δ * f₁ p < f₂ p} ∩ {p | f₂ p < 0}
    with hW
  have hWopen : IsOpen W :=
    (((isOpen_lt continuous_const hc₁).inter (isOpen_lt hc₁ continuous_const)).inter
      (isOpen_lt (continuous_const.mul hc₁) hc₂)).inter (isOpen_lt hc₂ continuous_const)
  have hWne : W.Nonempty := by
    refine ⟨v + (δ / 2) • (d - (δ / 2) • perp d), ?_⟩
    have e1 : f₁ (v + (δ / 2) • (d - (δ / 2) • perp d)) = δ / 2 := by
      simp only [hf₁, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, perp_zero,
        perp_one]
      linear_combination (δ / 2) * hunit
    have e2 : f₂ (v + (δ / 2) • (d - (δ / 2) • perp d)) = -(δ / 2) ^ 2 := by
      simp only [hf₂, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, perp_zero,
        perp_one]
      linear_combination (-(δ / 2) ^ 2) * hunit
    simp only [hW, Set.mem_inter_iff, Set.mem_setOf_eq, e1, e2]
    refine ⟨⟨⟨by positivity, by linarith⟩, by nlinarith⟩, by nlinarith⟩
  refine not_isOpen_subset_frontiers D S hWopen hWne ?_
  intro p hp
  simp only [hW, Set.mem_inter_iff, Set.mem_setOf_eq] at hp
  obtain ⟨⟨⟨ht0, htδ⟩, hu1⟩, hu2⟩ := hp
  set t := f₁ p with ht
  set u := f₂ p with hu
  have hs0 : 0 < -u / t := div_pos (by linarith) ht0
  have hsδ : -u / t < δ := by rw [div_lt_iff₀ ht0]; linarith
  have htu : t * (-u / t) = -u := by field_simp
  have hpt : p = v + t • (d - (-u / t) • perp d) := by
    refine plane_ext ?_ ?_
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, perp_zero, perp_one]
      have e : t * (d 0 - (-u / t) * (-(d 1))) = t * d 0 - u * d 1 := by
        field_simp
      rw [e]
      simp only [ht, hu, hf₁, hf₂]
      linear_combination (-(p 0 - v 0)) * hunit
    · simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, perp_zero, perp_one]
      have e : t * (d 1 - (-u / t) * d 0) = t * d 1 + u * d 0 := by
        field_simp; ring
      rw [e]
      simp only [ht, hu, hf₁, hf₂]
      linear_combination (-(p 1 - v 1)) * hunit
  have hpint : p ∈ interior (D.tile j).carrier := by
    rw [hpt]; exact hint t (-u / t) ht0 (by linarith) hs0 (by linarith)
  have hpU : p ∉ unfilled D S := by
    rw [hpt]; exact hbl t (-u / t) ht0 (by linarith) hs0 (by linarith)
  have hpt' : p ∈ D.target.carrier :=
    Erdos634.BaseSelection.tile_subset_target D j (interior_subset hpint)
  have hpl : p ∈ ⋃ i ∈ S, (D.tile i).carrier := by
    by_contra hn; exact hpU ⟨hpt', hn⟩
  exact mem_frontier_of_mem_interior_unplaced D S hj hpint hpl

theorem placement_completeness {N : ℕ} (D : Dissection N) (S : Finset (Fin N)) (v d : Plane)
    (hunit : d 0 ^ 2 + d 1 ^ 2 = 1)
    (hlex : ∀ p ∈ closure (unfilled D S), LexLE v p)
    (hfree : ∀ ε : ℝ, 0 < ε → ∃ t s : ℝ, 0 < t ∧ t < ε ∧ 0 < s ∧ s < ε ∧
      v + t • (d + s • perp d) ∈ unfilled D S)
    (hblocked : ∃ δ : ℝ, 0 < δ ∧ ∀ t s : ℝ, 0 < t → t < δ → 0 < s → s < δ →
      v + t • (d - s • perp d) ∉ unfilled D S) :
    ∃ j, j ∉ S ∧ ∃ k₀ k₁ k₂ : Fin 3, k₀ ≠ k₁ ∧ k₀ ≠ k₂ ∧ k₁ ≠ k₂ ∧
      (D.tile j).pts k₀ = v ∧
      (∃ c : ℝ, 0 < c ∧ (D.tile j).pts k₁ = v + c • d) ∧
      0 < cross d ((D.tile j).pts k₂ - v) := by
  classical
  by_contra hcon
  
  have hexcl : ∀ j ∈ (Finset.univ.filter fun j => j ∉ S), ∃ δ : ℝ, 0 < δ ∧
      ∀ t s : ℝ, 0 < t → t < δ → 0 < s → s < δ →
        v + t • (d + s • perp d) ∉ (D.tile j).carrier := by
    intro j hj
    have hj : j ∉ S := by simpa using hj
    by_cases hvj : v ∈ (D.tile j).carrier
    · obtain ⟨k, hk⟩ := unplaced_corner_at_lexmin D S hlex hj hvj
      set T := (D.tile j).relabel (Equiv.addRight k) with hT
      have hT0 : T.pts 0 = v := by rw [hT, Tri.relabel_pts]; simpa using hk
      have hTc : T.carrier = (D.tile j).carrier := relabel_carrier _ _
      have hCW := not_cw_wedge_interior D S hunit hblocked hj
      rw [← hT0, ← hTc] at hCW
      rcases corner_edge_dichotomy T d hunit hCW with ⟨δ, hδ, hex⟩ |
        ⟨k₁, k₂, h1, h2, h12, ⟨c, hc, hk₁⟩, hk₂⟩
      · refine ⟨δ, hδ, fun t s ht htδ hs hsδ => ?_⟩
        have := hex t s ht htδ hs hsδ
        rwa [hT0, hTc] at this
      · exfalso
        apply hcon
        refine ⟨j, hj, (Equiv.addRight k) 0, (Equiv.addRight k) k₁, (Equiv.addRight k) k₂,
          (Equiv.addRight k).injective.ne (Ne.symm h1),
          (Equiv.addRight k).injective.ne (Ne.symm h2),
          (Equiv.addRight k).injective.ne h12, ?_, ⟨c, hc, ?_⟩, ?_⟩
        · exact hT0
        · rw [← hT0]; exact hk₁
        · rw [← hT0]; exact hk₂
    · obtain ⟨ρ, hρ, hball⟩ :=
        Metric.isOpen_iff.mp (D.tile j).isCompact.isClosed.isOpen_compl v hvj
      refine ⟨min 1 (ρ / 2), by positivity, fun t s ht htδ hs hsδ => ?_⟩
      have ht1 : t < ρ / 2 := lt_of_lt_of_le htδ (min_le_right _ _)
      have hs1 : s < 1 := lt_of_lt_of_le hsδ (min_le_left _ _)
      have hdist : dist (v + t • (d + s • perp d)) v < ρ := by
        have hsq : dist (v + t • (d + s • perp d)) v ^ 2 = t ^ 2 * (1 + s ^ 2) := by
          rw [dist_sq_coord]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, perp_zero, perp_one]
          linear_combination (t ^ 2 * (1 + s ^ 2)) * hunit
        have hlt : dist (v + t • (d + s • perp d)) v ^ 2 < ρ ^ 2 := by
          rw [hsq]
          have h1 : t ^ 2 < (ρ / 2) ^ 2 := by nlinarith
          have h2 : s ^ 2 < 1 := by nlinarith
          have h3 : t ^ 2 * (1 + s ^ 2) < t ^ 2 * 2 :=
            mul_lt_mul_of_pos_left (by linarith) (by positivity)
          nlinarith
        nlinarith [dist_nonneg (x := v + t • (d + s • perp d)) (y := v)]
      exact hball (Metric.mem_ball.mpr hdist)
  obtain ⟨δ, hδ, hall⟩ := exists_uniform_delta (Finset.univ.filter fun j => j ∉ S)
    (fun j δ => ∀ t s : ℝ, 0 < t → t < δ → 0 < s → s < δ →
      v + t • (d + s • perp d) ∉ (D.tile j).carrier)
    (fun j δ δ' hle h t s ht htδ hs hsδ => h t s ht (lt_of_lt_of_le htδ hle) hs
      (lt_of_lt_of_le hsδ hle))
    hexcl
  obtain ⟨t, s, ht, htδ, hs, hsδ, hq⟩ := hfree δ hδ
  obtain ⟨j, hj, hqj⟩ := exists_unplaced_of_mem_unfilled D S hq
  exact hall j (by simp [hj]) t s ht htδ hs hsδ hqj

end Erdos634.PlacementCompleteness
end PackMod_26_03

section PackMod_26_04
open scoped BigOperators
open Finset

namespace Erdos634.LemmaSF3

open DirichletCharacter
open Erdos634.LemmaSC (bracket)
open Erdos634.LemmaSElim (classSum)
open Erdos634.LemmaSFC (fullPts card_N fc_isolated_img)
open Erdos634.LemmaSN (pred_dvd)
open Erdos634.LemmaSGprime (Sp tau)
open Erdos634.LemmaSGpp (SpPP)

section F3
variable {p r m : ℕ} [hp : Fact p.Prime] [NeZero m]

theorem lemmaF3same (hp7 : 7 ≤ p) (hr : 1 ≤ r) (hpm : ¬ p ∣ m) (hm4 : (HMod.hMod (m) (4)) ≠ 2)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℕ) (e : ι → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (p ^ r * m), χ.Odd → p ^ r ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ (a j) = 0)
    (x y l : ℕ) (himg : univ.image a = {x, y, l}) (hsum : x + y + l = p ^ r * m)
    (hx : x ∈ fullPts p m a) (hy : y ∈ fullPts p m a) (hl : l ∈ fullPts p m a)
    (hxy : x ≠ y) (hxl : x ≠ l) (hyl : y ≠ l)
    (hβ : (y : ZMod (p ^ r)) = x) (hlβ : (l : ZMod (p ^ r)) ≠ x ∧ (l : ZMod (p ^ r)) ≠ -x) :
    classSum a e x = 0 ∧ classSum a e y = 0 ∧ classSum a e l = 0 := by
  haveI : NeZero (p ^ r) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hxf := mem_filter.1 hx
  have hyf := mem_filter.1 hy
  have hlf := mem_filter.1 hl
  have hmem : ∀ w, w ∈ univ.image a ↔ w = x ∨ w = y ∨ w = l := by
    intro w; rw [himg]; simp
  have hsub : ∀ w ∈ fullPts p m a, w = x ∨ w = y ∨ w = l := fun w hw => (hmem w).1 (mem_filter.1 hw).1
  have hN : 2 * ((fullPts p m a).image (fun y : ℕ => (y : ZMod (p ^ r)))).card <
      (univ.filter (fun v : (ZMod (p ^ r))ˣ => ZMod.unitsMap (pred_dvd p r) v = 1)).card := by
    have hc : ((fullPts p m a).image (fun y : ℕ => (y : ZMod (p ^ r)))).card ≤ 2 := by
      refine (card_le_card (?_ : _ ⊆ ({(x : ZMod (p ^ r)), (l : ZMod (p ^ r))} : Finset _))).trans
        ((card_insert_le _ _).trans (by simp))
      intro u hu
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hu
      rcases hsub w hw with rfl | rfl | rfl <;> simp [hβ]
    rw [card_N hr]; split_ifs <;> omega
  
  have hEl : classSum a e l = 0 := by
    refine fc_isolated_img hp7 hr hpm hm4 a e hP l hl (fun w hw hwl _ => ?_) hN
    rcases hsub w hw with rfl | rfl | rfl
    · exact ⟨fun h => hlβ.1 h.symm, fun h => hlβ.2 (by rw [h]; ring)⟩
    · rw [hβ]; exact ⟨fun h => hlβ.1 h.symm, fun h => hlβ.2 (by rw [h]; ring)⟩
    · exact absurd rfl hwl
  refine ⟨?_, ?_, hEl⟩ <;> [skip; skip]
  all_goals
    have hsep : ∀ w ∈ fullPts p m a, w ≠ x → w ≠ y → classSum a e w ≠ 0 →
        (w : ZMod (p ^ r)) ≠ x ∧ (w : ZMod (p ^ r)) ≠ -x := by
      intro w hw hwx hwy hE
      rcases hsub w hw with h | h | h
      · exact absurd h hwx
      · exact absurd h hwy
      · subst h; exact absurd hEl hE
    set z : ℤ := ((((x : ZMod m) * (y : ZMod m)⁻¹)).val : ℤ)
    have hzm : ((z : ℤ) : ZMod m) * (y : ZMod m) = x := by
      simp only [z, Int.cast_natCast, ZMod.natCast_zmod_val, mul_assoc]
      rw [mul_comm ((y : ZMod m))⁻¹, ZMod.coe_mul_inv_eq_one y hyf.2.2, mul_one]
    have hz : z * (1 * y) ≡ x [ZMOD m] := by
      rw [← ZMod.intCast_eq_intCast_iff]; push_cast; rw [one_mul]; exact hzm
    have hkey := Erdos634.LemmaSL.fc_key hp7 hr hpm a e hP x y hx hy hxy 1 (Or.inl rfl)
      (by rw [hβ]; push_cast; ring) hsep hN
    rcases Erdos634.LemmaSL.rel_Gprime hm4 _ _ x y hxf.2.2 hyf.2.2 1 (Or.inl rfl) z hz hkey with
      h | ⟨hSp, -⟩
    · first | exact h.1 | exact h.2
    exfalso
    
    have hg1 : ¬ z ≡ 1 [ZMOD m] := by
      intro h1
      have hxym : ((x : ℕ) : ZMod m) = y := by
        have := (ZMod.intCast_eq_intCast_iff _ _ _).2 h1
        rw [Int.cast_one] at this; rw [← hzm, this, one_mul]
      rw [ZMod.natCast_eq_natCast_iff] at hxym
      have hxyP : x ≡ y [MOD p ^ r] := ((ZMod.natCast_eq_natCast_iff _ _ _).1 hβ).symm
      have hn := (Nat.modEq_and_modEq_iff_modEq_mul (Erdos634.LemmaSPhi.cop_pr hpm)).1 ⟨hxyP, hxym⟩
      have hl0 : 0 < l := Nat.pos_of_ne_zero (fun h => hlf.2.1 (h ▸ dvd_zero p))
      have hy0 : 0 < y := Nat.pos_of_ne_zero (fun h => hyf.2.1 (h ▸ dvd_zero p))
      have hx0 : 0 < x := Nat.pos_of_ne_zero (fun h => hxf.2.1 (h ▸ dvd_zero p))
      exact hxy (Nat.ModEq.eq_of_lt_of_lt hn (by omega) (by omega))
    obtain ⟨q, hq, hbad⟩ : ∃ q ∈ m.primeFactors, ¬ z ≡ 1 [ZMOD (q : ℤ) ^ m.factorization q] := by
      by_contra hno; push Not at hno
      exact hg1 (Erdos634.LemmaSR1p.modEq_of_components (NeZero.ne m) hno)
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqm : q ∣ m := Nat.dvd_of_mem_primeFactors hq
    
    have hlm : ((l : ℕ) : ZMod m) = -(y : ZMod m) * (((z : ℤ) : ZMod m) + 1) := by
      have hs : ((x + y + l : ℕ) : ZMod m) = 0 := by
        rw [hsum, (ZMod.natCast_eq_zero_iff _ _).2 (dvd_mul_left _ _)]
      push_cast at hs; rw [← hzm] at hs; linear_combination hs
    have hzq : ((z : ℤ) : ZMod q) = -1 := by
      rcases hSp q hq with h | ⟨rfl, -, h⟩ | ⟨rfl, hv2, h⟩
      · exact absurd h hbad
      · have := (ZMod.intCast_eq_intCast_iff z (-1) 3).2 h; push_cast at this; exact this
      · have h2 : z ≡ 1 [ZMOD 2] := by
          refine h.of_dvd ?_ |>.trans ?_
          · exact dvd_pow_self 2 (by omega)
          · rw [Int.modEq_iff_dvd]
            have e : (1 : ℤ) - (1 + 2 ^ (m.factorization 2 - 1)) = -(2 ^ (m.factorization 2 - 1)) := by
              ring
            rw [e]; exact (dvd_pow_self (2 : ℤ) (by omega)).neg_right
        have := (ZMod.intCast_eq_intCast_iff z 1 2).2 h2
        rw [this]; push_cast; decide
    have hlq : ((l : ℕ) : ZMod q) = 0 := by
      have := congrArg (ZMod.castHom hqm (ZMod q)) hlm
      rw [map_natCast, map_mul, map_neg, map_natCast, map_add, map_intCast, map_one, hzq] at this
      rw [this]; ring
    rw [ZMod.natCast_eq_zero_iff] at hlq
    have := Nat.dvd_gcd hlq hqm
    rw [hlf.2.2.gcd_eq_one] at this
    exact hqp.one_lt.ne' (Nat.dvd_one.1 this)

end F3

theorem consequence_F3_35 (e : Fin 3 → ℚ)
    (hP : ∀ χ : DirichletCharacter ℂ (7 ^ 1 * 5), χ.Odd → 7 ^ 1 ∣ χ.conductor →
      ∑ j, (e j : ℂ) * bracket χ ((![1, 8, 26] : Fin 3 → ℕ) j) = 0) :
    classSum ![1, 8, 26] e 1 = 0 ∧ classSum ![1, 8, 26] e 8 = 0 ∧ classSum ![1, 8, 26] e 26 = 0 := by
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  have hfp : fullPts 7 5 (![1, 8, 26] : Fin 3 → ℕ) = {1, 8, 26} := by decide
  exact lemmaF3same (p := 7) (r := 1) (m := 5) (by norm_num) le_rfl (by norm_num) (by norm_num)
    _ e hP 1 8 26 (by decide) (by norm_num) (by rw [hfp]; decide) (by rw [hfp]; decide)
    (by rw [hfp]; decide) (by norm_num) (by norm_num) (by norm_num) (by decide) (by decide)

end Erdos634.LemmaSF3
end PackMod_26_04

section PackMod_26_05
open Erdos634.Geometry Erdos634.Geometry.Dissection Erdos634.TilePlacement

theorem Tri.sideMultiset_shift (T : Tri) (j : Fin 3) :
    ({dist (T.pts j) (T.pts (j+1)), dist (T.pts (j+2)) (T.pts j),
      dist (T.pts (j+1)) (T.pts (j+2))} : Multiset ℝ)
    = {dist (T.pts 0) (T.pts 1), dist (T.pts 2) (T.pts 0), dist (T.pts 1) (T.pts 2)} := by
  fin_cases j
  · rfl
  · show ({dist (T.pts 1) (T.pts 2), dist (T.pts 0) (T.pts 1), dist (T.pts 2) (T.pts 0)}
      : Multiset ℝ) = _
    show ({_, _, _} : Multiset ℝ) = {_, _, _}
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    simp only [add_comm, add_assoc, add_left_comm]
  · show ({dist (T.pts 2) (T.pts 0), dist (T.pts 1) (T.pts 2), dist (T.pts 0) (T.pts 1)}
      : Multiset ℝ) = _
    show ({_, _, _} : Multiset ℝ) = {_, _, _}
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    simp only [add_comm, add_assoc, add_left_comm]

theorem congruentDissection_lays_a {N : ℕ} (D : CongruentDissection N)
    (hac : sideOpp D.model 2 ≠ sideOpp D.model 1)
    (i : Fin N) (j : Fin 3)
    (hopp : dist ((D.tile i).pts (j+1)) ((D.tile i).pts (j+2)) = sideOpp D.model 0)
    (hbase : dist ((D.tile i).pts j) ((D.tile i).pts (j+1)) = sideOpp D.model 1) :
    dist ((D.tile i).pts (j+2)) ((D.tile i).pts j) = sideOpp D.model 2 := by
  have hcong := D.tiles_congruent i
  have hmulti := hcong.sideMultiset_eq
  have hshift := Tri.sideMultiset_shift (D.tile i) j
  apply c_corner_side_a (D.tile i) j (sideOpp D.model 2) (sideOpp D.model 0) (sideOpp D.model 1)
  · have : (0:ℝ) < sideOpp D.model 0 :=
      dist_pos.mpr (Erdos634.TilePlacement.pts_ne D.model (by decide : (1:Fin 3) ≠ 2))
    exact this.ne'
  · exact hac
  · exact hopp
  · rw [hshift, hmulti]
    simp only [sideOpp, show (2:Fin 3)+1=0 from rfl, show (2:Fin 3)+2=1 from rfl,
      show (0:Fin 3)+1=1 from rfl, show (0:Fin 3)+2=2 from rfl,
      show (1:Fin 3)+1=2 from rfl, show (1:Fin 3)+2=0 from rfl]
    show ({_,_,_}:Multiset ℝ) = {_,_,_}
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    simp only [add_comm, add_assoc, add_left_comm]
  · exact hbase
end PackMod_26_05

