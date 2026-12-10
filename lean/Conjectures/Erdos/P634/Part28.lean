import Mathlib.LinearAlgebra.AffineSpace.MidpointZero
import Conjectures.Erdos.P634.Part03
import Conjectures.Erdos.P634.Part13
import Conjectures.Erdos.P634.Part18
import Conjectures.Erdos.P634.Part19
import Conjectures.Erdos.P634.Part21
import Conjectures.Erdos.P634.Part23
import Conjectures.Erdos.P634.Part24
import Conjectures.Erdos.P634.Part26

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

section PackMod_28_01
namespace Erdos634.SideWalk

open Erdos634.Geometry Erdos634.Placement Erdos634.TilePlacement Erdos634.WallEndpoints
  Erdos634.BridgeC Erdos634.BaseBetaWalkArith

variable {N : ℕ}

theorem side_walk_of_dissection (D : CongruentDissection N) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ)
    (dir : Plane →ₗ[ℝ] ℝ) (hker : ∀ v : Plane, g.linear v = 0 → dir v = 0 → v = 0)
    (hwall : ∀ y ∈ D.target.carrier, g y ≤ c) (a b : Plane) (hab : a ≠ b) (hdirab : dir a ≤ dir b)
    (hbase : segment ℝ a b ⊆ frontier D.target.carrier)
    (hline : ∀ y ∈ segment ℝ a b, g y = c)
    (hface : ∀ y ∈ D.target.carrier, g y = c → y ∈ segment ℝ a b)
    (hthird : ∀ p ∈ Erdos634.BaseChain.wallList D.toDissection g c,
      g ((D.tile p.1).pts (p.2 + 2)) < c)
    (hiso : ∀ p q : Plane, g p = c → g q = c → dist p q = |dir p - dir q|)
    (hscalene : sideOpp D.model 0 ≠ sideOpp D.model 1 ∧ sideOpp D.model 0 ≠ sideOpp D.model 2 ∧
      sideOpp D.model 1 ≠ sideOpp D.model 2)
    (hN : 0 < N) :
    ∃ Pc Qc Rc : ℕ,
      dist a b = Pc * sideOpp D.model 0 + Qc * sideOpp D.model 1 + Rc * sideOpp D.model 2 := by
  classical
  obtain ⟨E, n, hneq, hn0, hwest0, heastlast, hjunc, hmem, hinj, hlba, hlbend, hnondeg, _hsurj⟩ :=
    chain_endpoints hN D.toDissection g c dir hker hwall a b hab hdirab hbase hline hface hthird
  set L : ℕ → ℝ := fun m => Erdos634.OrientBridge.edgePos D.toDissection dir (E m) with hLdef
  set R : ℕ → ℝ := fun m => Erdos634.ChainInstance.edgeEnd D.toDissection dir (E m) with hRdef
  have hcontig : ∀ j, j + 1 < n → R j = L (j + 1) := by
    intro j hj
    show Erdos634.ChainInstance.edgeEnd D.toDissection dir (E j)
      = Erdos634.OrientBridge.edgePos D.toDissection dir (E (j + 1))
    rw [← dir_edgeEast, ← dir_edgeWest, hjunc j hj]
  have hRL : ∀ m, m < n → R m - L m = sideOpp D.model 0 ∨ R m - L m = sideOpp D.model 1 ∨
      R m - L m = sideOpp D.model 2 := by
    intro m hm
    have hwm := (Erdos634.BaseChain.mem_wallList D.toDissection g c (E m)).mp (hmem m hm)
    obtain ⟨j, hj⟩ := exists_matching_side D (E m).1 (E m).2
    have hdist : dist ((D.tile (E m).1).pts (E m).2) ((D.tile (E m).1).pts ((E m).2 + 1))
        = R m - L m := by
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
    rw [← hdist, hj]
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hchain := Erdos634.ChainWalk.chain_walk n hn0 L R (sideOpp D.model 0) (sideOpp D.model 1)
    (sideOpp D.model 2) hscalene.1 hscalene.2.1 hscalene.2.2 hcontig
    (fun m hm => by
      rw [Finset.mem_range] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hRL m hm)
  refine ⟨((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 0)).card,
    ((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 1)).card,
    ((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 2)).card, ?_⟩
  have hRb : R (n - 1) = dir b := by
    show Erdos634.ChainInstance.edgeEnd D.toDissection dir (E (n - 1)) = dir b
    rw [← dir_edgeEast, heastlast]
  have hL0 : L 0 = dir a := by
    show Erdos634.OrientBridge.edgePos D.toDissection dir (E 0) = dir a
    rw [← dir_edgeWest, hwest0]
  rw [hiso a b (hline a (left_mem_segment ℝ a b)) (hline b (right_mem_segment ℝ a b))]
  rw [abs_of_nonpos (by linarith)]
  rw [← hchain, hRb, hL0]
  ring

theorem int_walk_of_dissection (D : CongruentDissection N) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ)
    (dir : Plane →ₗ[ℝ] ℝ) (hker : ∀ v : Plane, g.linear v = 0 → dir v = 0 → v = 0)
    (hwall : ∀ y ∈ D.target.carrier, g y ≤ c) (a b : Plane) (hab : a ≠ b) (hdirab : dir a ≤ dir b)
    (hbase : segment ℝ a b ⊆ frontier D.target.carrier)
    (hline : ∀ y ∈ segment ℝ a b, g y = c)
    (hface : ∀ y ∈ D.target.carrier, g y = c → y ∈ segment ℝ a b)
    (hthird : ∀ p ∈ Erdos634.BaseChain.wallList D.toDissection g c,
      g ((D.tile p.1).pts (p.2 + 2)) < c)
    (hiso : ∀ p q : Plane, g p = c → g q = c → dist p q = |dir p - dir q|)
    (hscalene : sideOpp D.model 0 ≠ sideOpp D.model 1 ∧ sideOpp D.model 0 ≠ sideOpp D.model 2 ∧
      sideOpp D.model 1 ≠ sideOpp D.model 2)
    (hN : 0 < N) (e0 f0 b0 L0 : ℤ)
    (hA : sideOpp D.model 0 = ((e0 * f0 : ℤ) : ℝ))
    (hB : sideOpp D.model 1 = (b0 : ℝ))
    (hC : sideOpp D.model 2 = ((f0 ^ 2 : ℤ) : ℝ))
    (hLen : dist a b = (L0 : ℝ)) :
    ∃ na nb nc : ℤ, 0 ≤ na ∧ 0 ≤ nb ∧ 0 ≤ nc ∧ na * (e0 * f0) + nb * b0 + nc * f0 ^ 2 = L0 := by
  obtain ⟨Pc, Qc, Rc, heq⟩ := side_walk_of_dissection D g c dir hker hwall a b hab hdirab hbase
    hline hface hthird hiso hscalene hN
  rw [hA, hB, hC, hLen] at heq
  refine ⟨(Pc : ℤ), (Qc : ℤ), (Rc : ℤ), Int.natCast_nonneg Pc, Int.natCast_nonneg Qc,
    Int.natCast_nonneg Rc, ?_⟩
  have : ((Pc : ℤ) * (e0 * f0) + (Qc : ℤ) * b0 + (Rc : ℤ) * f0 ^ 2 : ℝ) = (L0 : ℝ) := by
    push_cast
    push_cast at heq
    linarith
  exact_mod_cast this

theorem side_walk_pos0_of_dissection (D : CongruentDissection N) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ)
    (dir : Plane →ₗ[ℝ] ℝ) (hker : ∀ v : Plane, g.linear v = 0 → dir v = 0 → v = 0)
    (hwall : ∀ y ∈ D.target.carrier, g y ≤ c) (a b : Plane) (hab : a ≠ b) (hdirab : dir a ≤ dir b)
    (hbase : segment ℝ a b ⊆ frontier D.target.carrier)
    (hline : ∀ y ∈ segment ℝ a b, g y = c)
    (hface : ∀ y ∈ D.target.carrier, g y = c → y ∈ segment ℝ a b)
    (hthird : ∀ p ∈ Erdos634.BaseChain.wallList D.toDissection g c,
      g ((D.tile p.1).pts (p.2 + 2)) < c)
    (hiso : ∀ p q : Plane, g p = c → g q = c → dist p q = |dir p - dir q|)
    (hscalene : sideOpp D.model 0 ≠ sideOpp D.model 1 ∧ sideOpp D.model 0 ≠ sideOpp D.model 2 ∧
      sideOpp D.model 1 ≠ sideOpp D.model 2)
    (hN : 0 < N)
    (p0 : Fin N × Fin 3) (hp0 : p0 ∈ Erdos634.BaseChain.wallList D.toDissection g c)
    (hp0len : dist ((D.tile p0.1).pts p0.2) ((D.tile p0.1).pts (p0.2 + 1)) = sideOpp D.model 0) :
    ∃ Pc Qc Rc : ℕ, 1 ≤ Pc ∧
      dist a b = Pc * sideOpp D.model 0 + Qc * sideOpp D.model 1 + Rc * sideOpp D.model 2 := by
  classical
  obtain ⟨E, n, hneq, hn0, hwest0, heastlast, hjunc, hmem, hinj, hlba, hlbend, hnondeg, hsurj⟩ :=
    chain_endpoints hN D.toDissection g c dir hker hwall a b hab hdirab hbase hline hface hthird
  set L : ℕ → ℝ := fun m => Erdos634.OrientBridge.edgePos D.toDissection dir (E m) with hLdef
  set R : ℕ → ℝ := fun m => Erdos634.ChainInstance.edgeEnd D.toDissection dir (E m) with hRdef
  have hcontig : ∀ j, j + 1 < n → R j = L (j + 1) := by
    intro j hj
    show Erdos634.ChainInstance.edgeEnd D.toDissection dir (E j)
      = Erdos634.OrientBridge.edgePos D.toDissection dir (E (j + 1))
    rw [← dir_edgeEast, ← dir_edgeWest, hjunc j hj]
  have hRL : ∀ m, m < n → R m - L m = sideOpp D.model 0 ∨ R m - L m = sideOpp D.model 1 ∨
      R m - L m = sideOpp D.model 2 := by
    intro m hm
    have hwm := (Erdos634.BaseChain.mem_wallList D.toDissection g c (E m)).mp (hmem m hm)
    obtain ⟨j, hj⟩ := exists_matching_side D (E m).1 (E m).2
    have hdist : dist ((D.tile (E m).1).pts (E m).2) ((D.tile (E m).1).pts ((E m).2 + 1))
        = R m - L m := by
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
    rw [← hdist, hj]
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hchain := Erdos634.ChainWalk.chain_walk n hn0 L R (sideOpp D.model 0) (sideOpp D.model 1)
    (sideOpp D.model 2) hscalene.1 hscalene.2.1 hscalene.2.2 hcontig
    (fun m hm => by
      rw [Finset.mem_range] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hRL m hm)
  obtain ⟨m0, hm0n, hm0eq⟩ := hsurj p0 hp0
  have hp0RL : R m0 - L m0 = sideOpp D.model 0 := by
    have hwm0 := (Erdos634.BaseChain.mem_wallList D.toDissection g c (E m0)).mp (hmem m0 hm0n)
    have hdist0 : dist ((D.tile (E m0).1).pts (E m0).2) ((D.tile (E m0).1).pts ((E m0).2 + 1))
        = R m0 - L m0 := by
      rw [hiso _ _ hwm0.1 hwm0.2]
      show |dir ((D.tile (E m0).1).pts (E m0).2) - dir ((D.tile (E m0).1).pts ((E m0).2 + 1))|
        = Erdos634.ChainInstance.edgeEnd D.toDissection dir (E m0)
          - Erdos634.OrientBridge.edgePos D.toDissection dir (E m0)
      rw [show Erdos634.OrientBridge.edgePos D.toDissection dir (E m0)
            = min (dir ((D.tile (E m0).1).pts (E m0).2)) (dir ((D.tile (E m0).1).pts ((E m0).2 + 1)))
          from rfl,
        show Erdos634.ChainInstance.edgeEnd D.toDissection dir (E m0)
            = max (dir ((D.tile (E m0).1).pts (E m0).2)) (dir ((D.tile (E m0).1).pts ((E m0).2 + 1)))
          from rfl]
      rcases le_total (dir ((D.tile (E m0).1).pts (E m0).2))
          (dir ((D.tile (E m0).1).pts ((E m0).2 + 1))) with h | h
      · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
    rw [hm0eq] at hdist0
    rw [← hdist0, hp0len]
  have hpos : 0 < ((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 0)).card := by
    apply Erdos634.ChainWalk.count_pos n (fun j => R j - L j) (sideOpp D.model 0) m0
    · rw [Finset.mem_range]; exact hm0n
    · exact hp0RL
  refine ⟨((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 0)).card,
    ((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 1)).card,
    ((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 2)).card, hpos, ?_⟩
  have hRb : R (n - 1) = dir b := by
    show Erdos634.ChainInstance.edgeEnd D.toDissection dir (E (n - 1)) = dir b
    rw [← dir_edgeEast, heastlast]
  have hL0 : L 0 = dir a := by
    show Erdos634.OrientBridge.edgePos D.toDissection dir (E 0) = dir a
    rw [← dir_edgeWest, hwest0]
  rw [hiso a b (hline a (left_mem_segment ℝ a b)) (hline b (right_mem_segment ℝ a b))]
  rw [abs_of_nonpos (by linarith)]
  rw [← hchain, hRb, hL0]
  ring

theorem side_walk_pos1_of_dissection (D : CongruentDissection N) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ)
    (dir : Plane →ₗ[ℝ] ℝ) (hker : ∀ v : Plane, g.linear v = 0 → dir v = 0 → v = 0)
    (hwall : ∀ y ∈ D.target.carrier, g y ≤ c) (a b : Plane) (hab : a ≠ b) (hdirab : dir a ≤ dir b)
    (hbase : segment ℝ a b ⊆ frontier D.target.carrier)
    (hline : ∀ y ∈ segment ℝ a b, g y = c)
    (hface : ∀ y ∈ D.target.carrier, g y = c → y ∈ segment ℝ a b)
    (hthird : ∀ p ∈ Erdos634.BaseChain.wallList D.toDissection g c,
      g ((D.tile p.1).pts (p.2 + 2)) < c)
    (hiso : ∀ p q : Plane, g p = c → g q = c → dist p q = |dir p - dir q|)
    (hscalene : sideOpp D.model 0 ≠ sideOpp D.model 1 ∧ sideOpp D.model 0 ≠ sideOpp D.model 2 ∧
      sideOpp D.model 1 ≠ sideOpp D.model 2)
    (hN : 0 < N)
    (p0 : Fin N × Fin 3) (hp0 : p0 ∈ Erdos634.BaseChain.wallList D.toDissection g c)
    (hp0len : dist ((D.tile p0.1).pts p0.2) ((D.tile p0.1).pts (p0.2 + 1)) = sideOpp D.model 1) :
    ∃ Pc Qc Rc : ℕ, 1 ≤ Qc ∧
      dist a b = Pc * sideOpp D.model 0 + Qc * sideOpp D.model 1 + Rc * sideOpp D.model 2 := by
  classical
  obtain ⟨E, n, hneq, hn0, hwest0, heastlast, hjunc, hmem, hinj, hlba, hlbend, hnondeg, hsurj⟩ :=
    chain_endpoints hN D.toDissection g c dir hker hwall a b hab hdirab hbase hline hface hthird
  set L : ℕ → ℝ := fun m => Erdos634.OrientBridge.edgePos D.toDissection dir (E m) with hLdef
  set R : ℕ → ℝ := fun m => Erdos634.ChainInstance.edgeEnd D.toDissection dir (E m) with hRdef
  have hcontig : ∀ j, j + 1 < n → R j = L (j + 1) := by
    intro j hj
    show Erdos634.ChainInstance.edgeEnd D.toDissection dir (E j)
      = Erdos634.OrientBridge.edgePos D.toDissection dir (E (j + 1))
    rw [← dir_edgeEast, ← dir_edgeWest, hjunc j hj]
  have hRL : ∀ m, m < n → R m - L m = sideOpp D.model 0 ∨ R m - L m = sideOpp D.model 1 ∨
      R m - L m = sideOpp D.model 2 := by
    intro m hm
    have hwm := (Erdos634.BaseChain.mem_wallList D.toDissection g c (E m)).mp (hmem m hm)
    obtain ⟨j, hj⟩ := exists_matching_side D (E m).1 (E m).2
    have hdist : dist ((D.tile (E m).1).pts (E m).2) ((D.tile (E m).1).pts ((E m).2 + 1))
        = R m - L m := by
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
    rw [← hdist, hj]
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hchain := Erdos634.ChainWalk.chain_walk n hn0 L R (sideOpp D.model 0) (sideOpp D.model 1)
    (sideOpp D.model 2) hscalene.1 hscalene.2.1 hscalene.2.2 hcontig
    (fun m hm => by
      rw [Finset.mem_range] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hRL m hm)
  obtain ⟨m0, hm0n, hm0eq⟩ := hsurj p0 hp0
  have hp0RL : R m0 - L m0 = sideOpp D.model 1 := by
    have hwm0 := (Erdos634.BaseChain.mem_wallList D.toDissection g c (E m0)).mp (hmem m0 hm0n)
    have hdist0 : dist ((D.tile (E m0).1).pts (E m0).2) ((D.tile (E m0).1).pts ((E m0).2 + 1))
        = R m0 - L m0 := by
      rw [hiso _ _ hwm0.1 hwm0.2]
      show |dir ((D.tile (E m0).1).pts (E m0).2) - dir ((D.tile (E m0).1).pts ((E m0).2 + 1))|
        = Erdos634.ChainInstance.edgeEnd D.toDissection dir (E m0)
          - Erdos634.OrientBridge.edgePos D.toDissection dir (E m0)
      rw [show Erdos634.OrientBridge.edgePos D.toDissection dir (E m0)
            = min (dir ((D.tile (E m0).1).pts (E m0).2)) (dir ((D.tile (E m0).1).pts ((E m0).2 + 1)))
          from rfl,
        show Erdos634.ChainInstance.edgeEnd D.toDissection dir (E m0)
            = max (dir ((D.tile (E m0).1).pts (E m0).2)) (dir ((D.tile (E m0).1).pts ((E m0).2 + 1)))
          from rfl]
      rcases le_total (dir ((D.tile (E m0).1).pts (E m0).2))
          (dir ((D.tile (E m0).1).pts ((E m0).2 + 1))) with h | h
      · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
    rw [hm0eq] at hdist0
    rw [← hdist0, hp0len]
  have hpos : 0 < ((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 1)).card := by
    apply Erdos634.ChainWalk.count_pos n (fun j => R j - L j) (sideOpp D.model 1) m0
    · rw [Finset.mem_range]; exact hm0n
    · exact hp0RL
  refine ⟨((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 0)).card,
    ((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 1)).card,
    ((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 2)).card, hpos, ?_⟩
  have hRb : R (n - 1) = dir b := by
    show Erdos634.ChainInstance.edgeEnd D.toDissection dir (E (n - 1)) = dir b
    rw [← dir_edgeEast, heastlast]
  have hL0 : L 0 = dir a := by
    show Erdos634.OrientBridge.edgePos D.toDissection dir (E 0) = dir a
    rw [← dir_edgeWest, hwest0]
  rw [hiso a b (hline a (left_mem_segment ℝ a b)) (hline b (right_mem_segment ℝ a b))]
  rw [abs_of_nonpos (by linarith)]
  rw [← hchain, hRb, hL0]
  ring

theorem side_walk_pos2_of_dissection (D : CongruentDissection N) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ)
    (dir : Plane →ₗ[ℝ] ℝ) (hker : ∀ v : Plane, g.linear v = 0 → dir v = 0 → v = 0)
    (hwall : ∀ y ∈ D.target.carrier, g y ≤ c) (a b : Plane) (hab : a ≠ b) (hdirab : dir a ≤ dir b)
    (hbase : segment ℝ a b ⊆ frontier D.target.carrier)
    (hline : ∀ y ∈ segment ℝ a b, g y = c)
    (hface : ∀ y ∈ D.target.carrier, g y = c → y ∈ segment ℝ a b)
    (hthird : ∀ p ∈ Erdos634.BaseChain.wallList D.toDissection g c,
      g ((D.tile p.1).pts (p.2 + 2)) < c)
    (hiso : ∀ p q : Plane, g p = c → g q = c → dist p q = |dir p - dir q|)
    (hscalene : sideOpp D.model 0 ≠ sideOpp D.model 1 ∧ sideOpp D.model 0 ≠ sideOpp D.model 2 ∧
      sideOpp D.model 1 ≠ sideOpp D.model 2)
    (hN : 0 < N)
    (p0 : Fin N × Fin 3) (hp0 : p0 ∈ Erdos634.BaseChain.wallList D.toDissection g c)
    (hp0len : dist ((D.tile p0.1).pts p0.2) ((D.tile p0.1).pts (p0.2 + 1)) = sideOpp D.model 2) :
    ∃ Pc Qc Rc : ℕ, 1 ≤ Rc ∧
      dist a b = Pc * sideOpp D.model 0 + Qc * sideOpp D.model 1 + Rc * sideOpp D.model 2 := by
  classical
  obtain ⟨E, n, hneq, hn0, hwest0, heastlast, hjunc, hmem, hinj, hlba, hlbend, hnondeg, hsurj⟩ :=
    chain_endpoints hN D.toDissection g c dir hker hwall a b hab hdirab hbase hline hface hthird
  set L : ℕ → ℝ := fun m => Erdos634.OrientBridge.edgePos D.toDissection dir (E m) with hLdef
  set R : ℕ → ℝ := fun m => Erdos634.ChainInstance.edgeEnd D.toDissection dir (E m) with hRdef
  have hcontig : ∀ j, j + 1 < n → R j = L (j + 1) := by
    intro j hj
    show Erdos634.ChainInstance.edgeEnd D.toDissection dir (E j)
      = Erdos634.OrientBridge.edgePos D.toDissection dir (E (j + 1))
    rw [← dir_edgeEast, ← dir_edgeWest, hjunc j hj]
  have hRL : ∀ m, m < n → R m - L m = sideOpp D.model 0 ∨ R m - L m = sideOpp D.model 1 ∨
      R m - L m = sideOpp D.model 2 := by
    intro m hm
    have hwm := (Erdos634.BaseChain.mem_wallList D.toDissection g c (E m)).mp (hmem m hm)
    obtain ⟨j, hj⟩ := exists_matching_side D (E m).1 (E m).2
    have hdist : dist ((D.tile (E m).1).pts (E m).2) ((D.tile (E m).1).pts ((E m).2 + 1))
        = R m - L m := by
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
    rw [← hdist, hj]
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hchain := Erdos634.ChainWalk.chain_walk n hn0 L R (sideOpp D.model 0) (sideOpp D.model 1)
    (sideOpp D.model 2) hscalene.1 hscalene.2.1 hscalene.2.2 hcontig
    (fun m hm => by
      rw [Finset.mem_range] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hRL m hm)
  obtain ⟨m0, hm0n, hm0eq⟩ := hsurj p0 hp0
  have hp0RL : R m0 - L m0 = sideOpp D.model 2 := by
    have hwm0 := (Erdos634.BaseChain.mem_wallList D.toDissection g c (E m0)).mp (hmem m0 hm0n)
    have hdist0 : dist ((D.tile (E m0).1).pts (E m0).2) ((D.tile (E m0).1).pts ((E m0).2 + 1))
        = R m0 - L m0 := by
      rw [hiso _ _ hwm0.1 hwm0.2]
      show |dir ((D.tile (E m0).1).pts (E m0).2) - dir ((D.tile (E m0).1).pts ((E m0).2 + 1))|
        = Erdos634.ChainInstance.edgeEnd D.toDissection dir (E m0)
          - Erdos634.OrientBridge.edgePos D.toDissection dir (E m0)
      rw [show Erdos634.OrientBridge.edgePos D.toDissection dir (E m0)
            = min (dir ((D.tile (E m0).1).pts (E m0).2)) (dir ((D.tile (E m0).1).pts ((E m0).2 + 1)))
          from rfl,
        show Erdos634.ChainInstance.edgeEnd D.toDissection dir (E m0)
            = max (dir ((D.tile (E m0).1).pts (E m0).2)) (dir ((D.tile (E m0).1).pts ((E m0).2 + 1)))
          from rfl]
      rcases le_total (dir ((D.tile (E m0).1).pts (E m0).2))
          (dir ((D.tile (E m0).1).pts ((E m0).2 + 1))) with h | h
      · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
    rw [hm0eq] at hdist0
    rw [← hdist0, hp0len]
  have hpos : 0 < ((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 2)).card := by
    apply Erdos634.ChainWalk.count_pos n (fun j => R j - L j) (sideOpp D.model 2) m0
    · rw [Finset.mem_range]; exact hm0n
    · exact hp0RL
  refine ⟨((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 0)).card,
    ((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 1)).card,
    ((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 2)).card, hpos, ?_⟩
  have hRb : R (n - 1) = dir b := by
    show Erdos634.ChainInstance.edgeEnd D.toDissection dir (E (n - 1)) = dir b
    rw [← dir_edgeEast, heastlast]
  have hL0 : L 0 = dir a := by
    show Erdos634.OrientBridge.edgePos D.toDissection dir (E 0) = dir a
    rw [← dir_edgeWest, hwest0]
  rw [hiso a b (hline a (left_mem_segment ℝ a b)) (hline b (right_mem_segment ℝ a b))]
  rw [abs_of_nonpos (by linarith)]
  rw [← hchain, hRb, hL0]
  ring

theorem side_walk_pos02_of_dissection (D : CongruentDissection N) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ)
    (dir : Plane →ₗ[ℝ] ℝ) (hker : ∀ v : Plane, g.linear v = 0 → dir v = 0 → v = 0)
    (hwall : ∀ y ∈ D.target.carrier, g y ≤ c) (a b : Plane) (hab : a ≠ b) (hdirab : dir a ≤ dir b)
    (hbase : segment ℝ a b ⊆ frontier D.target.carrier)
    (hline : ∀ y ∈ segment ℝ a b, g y = c)
    (hface : ∀ y ∈ D.target.carrier, g y = c → y ∈ segment ℝ a b)
    (hthird : ∀ p ∈ Erdos634.BaseChain.wallList D.toDissection g c,
      g ((D.tile p.1).pts (p.2 + 2)) < c)
    (hiso : ∀ p q : Plane, g p = c → g q = c → dist p q = |dir p - dir q|)
    (hscalene : sideOpp D.model 0 ≠ sideOpp D.model 1 ∧ sideOpp D.model 0 ≠ sideOpp D.model 2 ∧
      sideOpp D.model 1 ≠ sideOpp D.model 2)
    (hN : 0 < N)
    (p0 : Fin N × Fin 3) (hp0 : p0 ∈ Erdos634.BaseChain.wallList D.toDissection g c)
    (hp0len : dist ((D.tile p0.1).pts p0.2) ((D.tile p0.1).pts (p0.2 + 1)) = sideOpp D.model 0)
    (p2 : Fin N × Fin 3) (hp2 : p2 ∈ Erdos634.BaseChain.wallList D.toDissection g c)
    (hp2len : dist ((D.tile p2.1).pts p2.2) ((D.tile p2.1).pts (p2.2 + 1)) = sideOpp D.model 2) :
    ∃ Pc Qc Rc : ℕ, 1 ≤ Pc ∧ 1 ≤ Rc ∧
      dist a b = Pc * sideOpp D.model 0 + Qc * sideOpp D.model 1 + Rc * sideOpp D.model 2 := by
  classical
  obtain ⟨E, n, hneq, hn0, hwest0, heastlast, hjunc, hmem, hinj, hlba, hlbend, hnondeg, hsurj⟩ :=
    chain_endpoints hN D.toDissection g c dir hker hwall a b hab hdirab hbase hline hface hthird
  set L : ℕ → ℝ := fun m => Erdos634.OrientBridge.edgePos D.toDissection dir (E m) with hLdef
  set R : ℕ → ℝ := fun m => Erdos634.ChainInstance.edgeEnd D.toDissection dir (E m) with hRdef
  have hcontig : ∀ j, j + 1 < n → R j = L (j + 1) := by
    intro j hj
    show Erdos634.ChainInstance.edgeEnd D.toDissection dir (E j)
      = Erdos634.OrientBridge.edgePos D.toDissection dir (E (j + 1))
    rw [← dir_edgeEast, ← dir_edgeWest, hjunc j hj]
  have hRL : ∀ m, m < n → R m - L m = sideOpp D.model 0 ∨ R m - L m = sideOpp D.model 1 ∨
      R m - L m = sideOpp D.model 2 := by
    intro m hm
    have hwm := (Erdos634.BaseChain.mem_wallList D.toDissection g c (E m)).mp (hmem m hm)
    obtain ⟨j, hj⟩ := exists_matching_side D (E m).1 (E m).2
    have hdist : dist ((D.tile (E m).1).pts (E m).2) ((D.tile (E m).1).pts ((E m).2 + 1))
        = R m - L m := by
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
    rw [← hdist, hj]
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hchain := Erdos634.ChainWalk.chain_walk n hn0 L R (sideOpp D.model 0) (sideOpp D.model 1)
    (sideOpp D.model 2) hscalene.1 hscalene.2.1 hscalene.2.2 hcontig
    (fun m hm => by
      rw [Finset.mem_range] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hRL m hm)
  
  obtain ⟨m0, hm0n, hm0eq⟩ := hsurj p0 hp0
  have hp0RL : R m0 - L m0 = sideOpp D.model 0 := by
    have hwm0 := (Erdos634.BaseChain.mem_wallList D.toDissection g c (E m0)).mp (hmem m0 hm0n)
    have hdist0 : dist ((D.tile (E m0).1).pts (E m0).2) ((D.tile (E m0).1).pts ((E m0).2 + 1))
        = R m0 - L m0 := by
      rw [hiso _ _ hwm0.1 hwm0.2]
      show |dir ((D.tile (E m0).1).pts (E m0).2) - dir ((D.tile (E m0).1).pts ((E m0).2 + 1))|
        = Erdos634.ChainInstance.edgeEnd D.toDissection dir (E m0)
          - Erdos634.OrientBridge.edgePos D.toDissection dir (E m0)
      rw [show Erdos634.OrientBridge.edgePos D.toDissection dir (E m0)
            = min (dir ((D.tile (E m0).1).pts (E m0).2)) (dir ((D.tile (E m0).1).pts ((E m0).2 + 1)))
          from rfl,
        show Erdos634.ChainInstance.edgeEnd D.toDissection dir (E m0)
            = max (dir ((D.tile (E m0).1).pts (E m0).2)) (dir ((D.tile (E m0).1).pts ((E m0).2 + 1)))
          from rfl]
      rcases le_total (dir ((D.tile (E m0).1).pts (E m0).2))
          (dir ((D.tile (E m0).1).pts ((E m0).2 + 1))) with h | h
      · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
    rw [hm0eq] at hdist0
    rw [← hdist0, hp0len]
  have hpos0 : 0 < ((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 0)).card :=
    Erdos634.ChainWalk.count_pos n (fun j => R j - L j) (sideOpp D.model 0) m0
      (by rw [Finset.mem_range]; exact hm0n) hp0RL
  
  obtain ⟨m2, hm2n, hm2eq⟩ := hsurj p2 hp2
  have hp2RL : R m2 - L m2 = sideOpp D.model 2 := by
    have hwm2 := (Erdos634.BaseChain.mem_wallList D.toDissection g c (E m2)).mp (hmem m2 hm2n)
    have hdist2 : dist ((D.tile (E m2).1).pts (E m2).2) ((D.tile (E m2).1).pts ((E m2).2 + 1))
        = R m2 - L m2 := by
      rw [hiso _ _ hwm2.1 hwm2.2]
      show |dir ((D.tile (E m2).1).pts (E m2).2) - dir ((D.tile (E m2).1).pts ((E m2).2 + 1))|
        = Erdos634.ChainInstance.edgeEnd D.toDissection dir (E m2)
          - Erdos634.OrientBridge.edgePos D.toDissection dir (E m2)
      rw [show Erdos634.OrientBridge.edgePos D.toDissection dir (E m2)
            = min (dir ((D.tile (E m2).1).pts (E m2).2)) (dir ((D.tile (E m2).1).pts ((E m2).2 + 1)))
          from rfl,
        show Erdos634.ChainInstance.edgeEnd D.toDissection dir (E m2)
            = max (dir ((D.tile (E m2).1).pts (E m2).2)) (dir ((D.tile (E m2).1).pts ((E m2).2 + 1)))
          from rfl]
      rcases le_total (dir ((D.tile (E m2).1).pts (E m2).2))
          (dir ((D.tile (E m2).1).pts ((E m2).2 + 1))) with h | h
      · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
    rw [hm2eq] at hdist2
    rw [← hdist2, hp2len]
  have hpos2 : 0 < ((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 2)).card :=
    Erdos634.ChainWalk.count_pos n (fun j => R j - L j) (sideOpp D.model 2) m2
      (by rw [Finset.mem_range]; exact hm2n) hp2RL
  refine ⟨((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 0)).card,
    ((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 1)).card,
    ((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 2)).card,
    hpos0, hpos2, ?_⟩
  have hRb : R (n - 1) = dir b := by
    show Erdos634.ChainInstance.edgeEnd D.toDissection dir (E (n - 1)) = dir b
    rw [← dir_edgeEast, heastlast]
  have hL0 : L 0 = dir a := by
    show Erdos634.OrientBridge.edgePos D.toDissection dir (E 0) = dir a
    rw [← dir_edgeWest, hwest0]
  rw [hiso a b (hline a (left_mem_segment ℝ a b)) (hline b (right_mem_segment ℝ a b))]
  rw [abs_of_nonpos (by linarith)]
  rw [← hchain, hRb, hL0]
  ring

theorem equal_side_no_b_of_dissection (D : CongruentDissection N) (g : Plane →ᵃ[ℝ] ℝ) (c : ℝ)
    (dir : Plane →ₗ[ℝ] ℝ) (hker : ∀ v : Plane, g.linear v = 0 → dir v = 0 → v = 0)
    (hwall : ∀ y ∈ D.target.carrier, g y ≤ c) (a b : Plane) (hab : a ≠ b) (hdirab : dir a ≤ dir b)
    (hbase : segment ℝ a b ⊆ frontier D.target.carrier)
    (hline : ∀ y ∈ segment ℝ a b, g y = c)
    (hface : ∀ y ∈ D.target.carrier, g y = c → y ∈ segment ℝ a b)
    (hthird : ∀ p ∈ Erdos634.BaseChain.wallList D.toDissection g c,
      g ((D.tile p.1).pts (p.2 + 2)) < c)
    (hiso : ∀ p q : Plane, g p = c → g q = c → dist p q = |dir p - dir q|)
    (hscalene : sideOpp D.model 0 ≠ sideOpp D.model 1 ∧ sideOpp D.model 0 ≠ sideOpp D.model 2 ∧
      sideOpp D.model 1 ≠ sideOpp D.model 2)
    (hN : 0 < N) (e0 f0 b0 : ℤ) (he0 : 1 ≤ e0) (hef0 : e0 < f0) (hcop : IsCoprime e0 f0)
    (hb0 : b0 + e0 ^ 2 = f0 ^ 2) (hthin : 2 * e0 ^ 2 < f0 ^ 2)
    (hA : sideOpp D.model 0 = ((e0 * f0 : ℤ) : ℝ))
    (hB : sideOpp D.model 1 = (b0 : ℝ))
    (hC : sideOpp D.model 2 = ((f0 ^ 2 : ℤ) : ℝ))
    (hLen : dist a b = ((f0 ^ 3 : ℤ) : ℝ))
    (hnc1 : ∀ Pc Qc Rc : ℕ,
      dist a b = Pc * sideOpp D.model 0 + Qc * sideOpp D.model 1 + Rc * sideOpp D.model 2 →
      1 ≤ Rc) :
    ∃ Pc Qc : ℕ, Qc = 0 := by
  obtain ⟨Pc, Qc, Rc, heq⟩ := side_walk_of_dissection D g c dir hker hwall a b hab hdirab hbase
    hline hface hthird hiso hscalene hN
  refine ⟨Pc, Qc, ?_⟩
  have hcast : (Pc : ℤ) * (e0 * f0) + (Qc : ℤ) * b0 + (Rc : ℤ) * f0 ^ 2 = f0 ^ 3 := by
    have hr : ((Pc : ℤ) * (e0 * f0) + (Qc : ℤ) * b0 + (Rc : ℤ) * f0 ^ 2 : ℝ) = ((f0 ^ 3 : ℤ) : ℝ) := by
      rw [hA, hB, hC, hLen] at heq
      push_cast at heq ⊢
      linarith
    exact_mod_cast hr
  have hnb0 : (Qc : ℤ) = 0 := equal_side_no_b e0 f0 b0 (Pc : ℤ) (Qc : ℤ) (Rc : ℤ) he0 hef0 hcop
    hb0 hthin (Int.natCast_nonneg Pc) (Int.natCast_nonneg Qc)
    (by exact_mod_cast hnc1 Pc Qc Rc heq) hcast
  exact_mod_cast hnb0

open Erdos634.SideWall Erdos634.Geometry.Dissection Erdos634.TilePlacement in

theorem equal_side_no_b_of_gammatrap (D : CongruentDissection N) (α β γ : ℝ)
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
    (hthird : ∀ p ∈ Erdos634.BaseChain.wallList D.toDissection (wallFun D.target k) 0,
      wallFun D.target k ((D.tile p.1).pts (p.2 + 2)) < 0)
    (hcornerbase : cornerAngle (D.target.pts (k + 1)) (D.target.pts k)
      (D.target.pts (k + 2)) = β)
    (hcornerapex : cornerAngle (D.target.pts (k + 1 + 1)) (D.target.pts (k + 1))
      (D.target.pts (k + 1 + 2)) = 3 * α)
    (hiso : ∀ p q : Plane, (wallFun D.target k) p = 0 → (wallFun D.target k) q = 0 →
      dist p q = |dir p - dir q|)
    (hN : 0 < N) (e0 f0 b0 : ℤ) (he0 : 1 ≤ e0) (hef0 : e0 < f0) (hcop : IsCoprime e0 f0)
    (hb0 : b0 + e0 ^ 2 = f0 ^ 2) (hthin : 2 * e0 ^ 2 < f0 ^ 2)
    (hA : sideOpp D.model 0 = ((e0 * f0 : ℤ) : ℝ))
    (hB : sideOpp D.model 1 = (b0 : ℝ))
    (hC : sideOpp D.model 2 = ((f0 ^ 2 : ℤ) : ℝ))
    (hLen : dist (D.target.pts k) (D.target.pts (k + 1)) = ((f0 ^ 3 : ℤ) : ℝ)) :
    ∃ Pc Qc Rc : ℕ, Qc = 0 ∧
      (Pc : ℤ) * (e0 * f0) + (Rc : ℤ) * f0 ^ 2 = f0 ^ 3 ∧
      (∀ q ∈ Erdos634.BaseChain.wallList D.toDissection (wallFun D.target k) 0,
        dist (edgeWest D.toDissection dir q) (edgeEast D.toDissection dir q) = sideOpp D.model 0 ∨
        dist (edgeWest D.toDissection dir q) (edgeEast D.toDissection dir q)
          = sideOpp D.model 2) ∧
      ∃ p ∈ Erdos634.BaseChain.wallList D.toDissection (wallFun D.target k) 0,
        edgeEast D.toDissection dir p = D.target.pts (k + 1) ∧
        dist (edgeWest D.toDissection dir p) (edgeEast D.toDissection dir p) = sideOpp D.model 2 := by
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
  obtain ⟨pc, hpcmem, hpceq⟩ := congruentDissection_gammatrap hN D α β γ hαβ hαγ hαπ hα0 hβγ hβπ
    hβ0 hγπ hγ0 hπ0 hγdef hrel hirr hscalenef hα' hβ' hγ' k dir hker hdirab hthird hcornerbase
    hcornerapex
  obtain ⟨E, n, hneq, hn0, hwest0, heastlast, hjunc, hmem, hinj, hlba, hlbend, hnondeg, hsurj⟩ :=
    chain_endpoints hN D.toDissection g 0 dir hker hwall a b hab hdirab hbase hline hface hthird
  set L : ℕ → ℝ := fun m => Erdos634.OrientBridge.edgePos D.toDissection dir (E m) with hLdef
  set R : ℕ → ℝ := fun m => Erdos634.ChainInstance.edgeEnd D.toDissection dir (E m) with hRdef
  have hRL : ∀ m, m < n → R m - L m = sideOpp D.model 0 ∨ R m - L m = sideOpp D.model 1 ∨
      R m - L m = sideOpp D.model 2 := by
    intro m hm
    have hwm := (Erdos634.BaseChain.mem_wallList D.toDissection g 0 (E m)).mp (hmem m hm)
    obtain ⟨j, hj⟩ := exists_matching_side D (E m).1 (E m).2
    have hdist : dist ((D.tile (E m).1).pts (E m).2) ((D.tile (E m).1).pts ((E m).2 + 1))
        = R m - L m := by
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
    rw [← hdist, hj]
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
  set PcL := ((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 0)).card with hPcdef
  set QcL := ((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 1)).card with hQcdef
  set RcL := ((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 2)).card with hRcdef
  have hRb : R (n - 1) = dir b := by
    show Erdos634.ChainInstance.edgeEnd D.toDissection dir (E (n - 1)) = dir b
    rw [← dir_edgeEast, heastlast]
  have hL0 : L 0 = dir a := by
    show Erdos634.OrientBridge.edgePos D.toDissection dir (E 0) = dir a
    rw [← dir_edgeWest, hwest0]
  have heq : dist a b = PcL * sideOpp D.model 0 + QcL * sideOpp D.model 1 + RcL * sideOpp D.model 2 := by
    rw [hiso a b (hline a (left_mem_segment ℝ a b)) (hline b (right_mem_segment ℝ a b))]
    rw [abs_of_nonpos (by linarith)]
    rw [← hchain, hRb, hL0]
    ring
  have hcast : (PcL : ℤ) * (e0 * f0) + (QcL : ℤ) * b0 + (RcL : ℤ) * f0 ^ 2 = f0 ^ 3 := by
    have hr : ((PcL : ℤ) * (e0 * f0) + (QcL : ℤ) * b0 + (RcL : ℤ) * f0 ^ 2 : ℝ)
        = ((f0 ^ 3 : ℤ) : ℝ) := by
      rw [hA, hB, hC, hLen] at heq
      push_cast at heq ⊢
      linarith
    exact_mod_cast hr
  have hnc1 : 1 ≤ RcL := by
    obtain ⟨ic, hiclt, hiceq⟩ := hsurj pc hpcmem
    subst hiceq
    apply Erdos634.ChainWalk.count_pos n (fun j => R j - L j) (sideOpp D.model 2) ic
      (Finset.mem_range.mpr hiclt)
    have hwm := (Erdos634.BaseChain.mem_wallList D.toDissection g 0 (E ic)).mp hpcmem
    have hdist : dist ((D.tile (E ic).1).pts (E ic).2) ((D.tile (E ic).1).pts ((E ic).2 + 1))
        = R ic - L ic := by
      rw [hiso _ _ hwm.1 hwm.2]
      show |dir ((D.tile (E ic).1).pts (E ic).2) - dir ((D.tile (E ic).1).pts ((E ic).2 + 1))|
        = Erdos634.ChainInstance.edgeEnd D.toDissection dir (E ic)
          - Erdos634.OrientBridge.edgePos D.toDissection dir (E ic)
      rw [show Erdos634.OrientBridge.edgePos D.toDissection dir (E ic)
            = min (dir ((D.tile (E ic).1).pts (E ic).2))
                (dir ((D.tile (E ic).1).pts ((E ic).2 + 1)))
          from rfl,
        show Erdos634.ChainInstance.edgeEnd D.toDissection dir (E ic)
            = max (dir ((D.tile (E ic).1).pts (E ic).2))
                (dir ((D.tile (E ic).1).pts ((E ic).2 + 1)))
          from rfl]
      rcases le_total (dir ((D.tile (E ic).1).pts (E ic).2))
          (dir ((D.tile (E ic).1).pts ((E ic).2 + 1))) with h | h
      · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
    rw [← hdist, hpceq]
  have hnb0 : (QcL : ℤ) = 0 := equal_side_no_b e0 f0 b0 (PcL : ℤ) (QcL : ℤ) (RcL : ℤ) he0 hef0 hcop
    hb0 hthin (Int.natCast_nonneg PcL) (Int.natCast_nonneg QcL) (by exact_mod_cast hnc1) hcast
  have hQc0 : QcL = 0 := by exact_mod_cast hnb0
  have hcast2 : (PcL : ℤ) * (e0 * f0) + (RcL : ℤ) * f0 ^ 2 = f0 ^ 3 := by
    rw [hnb0] at hcast; linarith [hcast]
  
  have hn1 : n - 1 < n := by omega
  have hlast_mem := hmem (n - 1) hn1
  set plast := E (n - 1) with hplastdef
  have hidxE : (D.tile plast.1).pts plast.2 = b ∨ (D.tile plast.1).pts (plast.2 + 1) = b := by
    have hthis : edgeEast D.toDissection dir plast = b := heastlast
    unfold edgeEast at hthis
    classical
    split at hthis
    · exact Or.inr hthis
    · exact Or.inl hthis
  have hapex := Erdos634.Geometry.Dissection.congruentDissection_apex_counts D α β γ hαβ hαγ hαπ hα0
    hβγ hβπ hβ0 hγπ hγ0 hπ0 hγdef hrel hirr hα' hβ' hγ' (k + 1) hcornerapex
  have hvals : (D.tile plast.1).localAngle (D.target.pts (k + 1)) ∈
      ({α, β, γ, Real.pi, 0} : Finset ℝ) :=
    Erdos634.Geometry.Dissection.congruentDissection_localAngle_mem D α β γ hα' hβ' hγ' (k + 1)
      plast.1
  have hcardβ := hapex.2.1
  have hcardγ := hapex.2.2.1
  have hcardπ := hapex.2.2.2
  have hnotβ : (D.tile plast.1).localAngle (D.target.pts (k + 1)) ≠ β := by
    intro hcon
    have hpos : 0 < ({i : Fin N | (D.tile i).localAngle (D.target.pts (k + 1)) = β} :
        Finset (Fin N)).card := Finset.card_pos.mpr ⟨plast.1, by simpa using hcon⟩
    omega
  have hnotγ : (D.tile plast.1).localAngle (D.target.pts (k + 1)) ≠ γ := by
    intro hcon
    have hpos : 0 < ({i : Fin N | (D.tile i).localAngle (D.target.pts (k + 1)) = γ} :
        Finset (Fin N)).card := Finset.card_pos.mpr ⟨plast.1, by simpa using hcon⟩
    omega
  have hnotπ : (D.tile plast.1).localAngle (D.target.pts (k + 1)) ≠ Real.pi := by
    intro hcon
    have hpos : 0 < ({i : Fin N | (D.tile i).localAngle (D.target.pts (k + 1)) = Real.pi} :
        Finset (Fin N)).card := Finset.card_pos.mpr ⟨plast.1, by simpa using hcon⟩
    omega
  have hncolR : ¬ Collinear ℝ (Set.range (D.tile plast.1).pts) :=
    affineIndependent_iff_not_collinear.mp (D.tile plast.1).indep
  have hncol : ∀ j : Fin 3, ¬ Collinear ℝ ({(D.tile plast.1).pts (j+1), (D.tile plast.1).pts j,
      (D.tile plast.1).pts (j+2)} : Set Plane) := by
    intro j hcol
    apply hncolR
    have heqset : ({(D.tile plast.1).pts (j+1), (D.tile plast.1).pts j, (D.tile plast.1).pts (j+2)} :
        Set Plane) = Set.range (D.tile plast.1).pts := by
      ext x
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
      constructor
      · rintro (rfl | rfl | rfl)
        · exact ⟨j+1, rfl⟩
        · exact ⟨j, rfl⟩
        · exact ⟨j+2, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases j <;> fin_cases i <;>
          first | (left; rfl) | (right; left; rfl) | (right; right; rfl)
    rwa [heqset] at hcol
  have hne0 : (D.tile plast.1).localAngle (D.target.pts (k + 1)) ≠ 0 := by
    intro hcon
    rcases hidxE with hidx | hidx
    · rw [show D.target.pts (k+1) = b from rfl, ← hidx] at hcon
      have hval : (D.tile plast.1).localAngle ((D.tile plast.1).pts plast.2) =
          cornerAngle ((D.tile plast.1).pts (plast.2+1)) ((D.tile plast.1).pts plast.2)
            ((D.tile plast.1).pts (plast.2+2)) :=
        Erdos634.Geometry.Tri.localAngle_vertex (D.tile plast.1) plast.2
      rw [hval] at hcon
      have hne : EuclideanGeometry.angle ((D.tile plast.1).pts (plast.2+1))
          ((D.tile plast.1).pts plast.2) ((D.tile plast.1).pts (plast.2+2)) ≠ 0 :=
        EuclideanGeometry.angle_ne_zero_of_not_collinear (hncol plast.2)
      exact hne hcon
    · rw [show D.target.pts (k+1) = b from rfl, ← hidx] at hcon
      have hval : (D.tile plast.1).localAngle ((D.tile plast.1).pts (plast.2+1)) =
          cornerAngle ((D.tile plast.1).pts (plast.2+1+1)) ((D.tile plast.1).pts (plast.2+1))
            ((D.tile plast.1).pts (plast.2+1+2)) :=
        Erdos634.Geometry.Tri.localAngle_vertex (D.tile plast.1) (plast.2+1)
      rw [hval] at hcon
      have hne : EuclideanGeometry.angle ((D.tile plast.1).pts (plast.2+1+1))
          ((D.tile plast.1).pts (plast.2+1)) ((D.tile plast.1).pts (plast.2+1+2)) ≠ 0 :=
        EuclideanGeometry.angle_ne_zero_of_not_collinear (hncol (plast.2+1))
      exact hne hcon
  have heqα : (D.tile plast.1).localAngle (D.target.pts (k + 1)) = α := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hvals
    rcases hvals with h | h | h | h | h
    · exact h
    · exact absurd h hnotβ
    · exact absurd h hnotγ
    · exact absurd h hnotπ
    · exact absurd h hne0
  have hangleα : ∀ j : Fin 3, (D.tile plast.1).pts j = D.target.pts (k + 1) →
      Erdos634.TilePlacement.angleAt (D.tile plast.1) j = α := by
    intro j hj
    rw [← heqα, ← hj]
    exact (Erdos634.Geometry.Tri.localAngle_vertex (D.tile plast.1) j).symm
  have hnota : dist ((D.tile plast.1).pts plast.2) ((D.tile plast.1).pts (plast.2 + 1))
      ≠ sideOpp D.model 0 := by
    intro hlen
    obtain ⟨hex1, hex2⟩ := edge_excludes_own_angle D α β γ hα' hβ' hγ' hscalenef hαβ hαγ hβγ
      plast.1 plast.2 0 α rfl hlen
    rcases hidxE with hidx | hidx
    · exact hex1 (hangleα plast.2 hidx)
    · exact hex2 (hangleα (plast.2 + 1) hidx)
  have hdist_last : dist ((D.tile plast.1).pts plast.2) ((D.tile plast.1).pts (plast.2 + 1))
      = R (n - 1) - L (n - 1) := by
    have hwm := (Erdos634.BaseChain.mem_wallList D.toDissection g 0 plast).mp hlast_mem
    rw [hiso _ _ hwm.1 hwm.2]
    show |dir ((D.tile plast.1).pts plast.2) - dir ((D.tile plast.1).pts (plast.2 + 1))|
      = Erdos634.ChainInstance.edgeEnd D.toDissection dir plast
        - Erdos634.OrientBridge.edgePos D.toDissection dir plast
    rw [show Erdos634.OrientBridge.edgePos D.toDissection dir plast
          = min (dir ((D.tile plast.1).pts plast.2)) (dir ((D.tile plast.1).pts (plast.2 + 1)))
        from rfl,
      show Erdos634.ChainInstance.edgeEnd D.toDissection dir plast
          = max (dir ((D.tile plast.1).pts plast.2)) (dir ((D.tile plast.1).pts (plast.2 + 1)))
        from rfl]
    rcases le_total (dir ((D.tile plast.1).pts plast.2))
        (dir ((D.tile plast.1).pts (plast.2 + 1))) with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
  have hdist_last : dist ((D.tile plast.1).pts plast.2) ((D.tile plast.1).pts (plast.2 + 1))
      = R (n - 1) - L (n - 1) := by
    have hwm := (Erdos634.BaseChain.mem_wallList D.toDissection g 0 plast).mp hlast_mem
    rw [hiso _ _ hwm.1 hwm.2]
    show |dir ((D.tile plast.1).pts plast.2) - dir ((D.tile plast.1).pts (plast.2 + 1))|
      = Erdos634.ChainInstance.edgeEnd D.toDissection dir plast
        - Erdos634.OrientBridge.edgePos D.toDissection dir plast
    rw [show Erdos634.OrientBridge.edgePos D.toDissection dir plast
          = min (dir ((D.tile plast.1).pts plast.2)) (dir ((D.tile plast.1).pts (plast.2 + 1)))
        from rfl,
      show Erdos634.ChainInstance.edgeEnd D.toDissection dir plast
          = max (dir ((D.tile plast.1).pts plast.2)) (dir ((D.tile plast.1).pts (plast.2 + 1)))
        from rfl]
    rcases le_total (dir ((D.tile plast.1).pts plast.2))
        (dir ((D.tile plast.1).pts (plast.2 + 1))) with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
  have hlastRL := hRL (n - 1) hn1
  rw [← hdist_last] at hlastRL
  
  
  
  
  have hWEgen : ∀ q : Fin N × Fin 3,
      dist (edgeWest D.toDissection dir q) (edgeEast D.toDissection dir q)
        = dist ((D.tile q.1).pts q.2) ((D.tile q.1).pts (q.2 + 1)) := by
    intro q
    unfold edgeWest edgeEast
    classical
    split
    · rfl
    · exact dist_comm _ _
  have hdistE : ∀ m, m < n →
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
  have hac : ∀ q ∈ Erdos634.BaseChain.wallList D.toDissection g 0,
      dist (edgeWest D.toDissection dir q) (edgeEast D.toDissection dir q) = sideOpp D.model 0 ∨
      dist (edgeWest D.toDissection dir q) (edgeEast D.toDissection dir q)
        = sideOpp D.model 2 := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := hsurj q hq
    rw [hWEgen, hdistE i hi]
    rcases hRL i hi with h | h | h
    · exact Or.inl h
    · exfalso
      have hmemQ : i ∈ (Finset.range n).filter (fun j => R j - L j = sideOpp D.model 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, h⟩
      have : (0:ℕ) < QcL := hQcdef ▸ Finset.card_pos.mpr ⟨i, hmemQ⟩
      omega
    · exact Or.inr h
  refine ⟨PcL, QcL, RcL, hQc0, hcast2, hac, plast, hlast_mem, heastlast, ?_⟩
  have hWE_dist : dist (edgeWest D.toDissection dir plast) (edgeEast D.toDissection dir plast)
      = dist ((D.tile plast.1).pts plast.2) ((D.tile plast.1).pts (plast.2 + 1)) := hWEgen plast
  rw [hWE_dist]
  rcases hlastRL with h0 | h1 | h2
  · exact absurd h0 hnota
  · exfalso
    have hmemQc : (n - 1) ∈ (Finset.range n).filter (fun j => R j - L j = sideOpp D.model 1) := by
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_range.mpr hn1, by rw [← hdist_last]; exact h1⟩
    have : (0:ℕ) < QcL := hQcdef ▸ Finset.card_pos.mpr ⟨n - 1, hmemQc⟩
    omega
  · exact h2

open Erdos634.SideWall Erdos634.Geometry.Dissection Erdos634.TilePlacement in

theorem apex_edge_and_next_of_gammatrap (D : CongruentDissection N) (α β γ : ℝ)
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
    (hthird : ∀ p ∈ Erdos634.BaseChain.wallList D.toDissection (wallFun D.target k) 0,
      wallFun D.target k ((D.tile p.1).pts (p.2 + 2)) < 0)
    (hcornerbase : cornerAngle (D.target.pts (k + 1)) (D.target.pts k)
      (D.target.pts (k + 2)) = β)
    (hcornerapex : cornerAngle (D.target.pts (k + 1 + 1)) (D.target.pts (k + 1))
      (D.target.pts (k + 1 + 2)) = 3 * α)
    (hiso : ∀ p q : Plane, (wallFun D.target k) p = 0 → (wallFun D.target k) q = 0 →
      dist p q = |dir p - dir q|)
    (hN : 0 < N) (e0 f0 b0 : ℤ) (he0 : 1 ≤ e0) (hef0 : e0 < f0) (hcop : IsCoprime e0 f0)
    (hb0 : b0 + e0 ^ 2 = f0 ^ 2) (hthin : 2 * e0 ^ 2 < f0 ^ 2)
    (hA : sideOpp D.model 0 = ((e0 * f0 : ℤ) : ℝ))
    (hB : sideOpp D.model 1 = (b0 : ℝ))
    (hC : sideOpp D.model 2 = ((f0 ^ 2 : ℤ) : ℝ))
    (hLen : dist (D.target.pts k) (D.target.pts (k + 1)) = ((f0 ^ 3 : ℤ) : ℝ)) :
    ∃ p ∈ Erdos634.BaseChain.wallList D.toDissection (wallFun D.target k) 0,
      edgeEast D.toDissection dir p = D.target.pts (k + 1) ∧
      dist (edgeWest D.toDissection dir p) (edgeEast D.toDissection dir p) = sideOpp D.model 2 ∧
      ∀ q ∈ Erdos634.BaseChain.wallList D.toDissection (wallFun D.target k) 0,
        edgeEast D.toDissection dir q = edgeWest D.toDissection dir p →
        dist (edgeWest D.toDissection dir q) (edgeEast D.toDissection dir q) = sideOpp D.model 0 ∨
        dist (edgeWest D.toDissection dir q) (edgeEast D.toDissection dir q)
          = sideOpp D.model 2 := by
  obtain ⟨-, -, -, -, -, hac, p, hpmem, hpeast, hpc⟩ :=
    equal_side_no_b_of_gammatrap D α β γ hαβ hαγ hαπ hα0 hβγ
      hβπ hβ0 hγπ hγ0 hπ0 hγdef hrel hirr hscalenef hα' hβ' hγ' k dir hker hdirab hthird
      hcornerbase hcornerapex hiso hN e0 f0 b0 he0 hef0 hcop hb0 hthin hA hB hC hLen
  exact ⟨p, hpmem, hpeast, hpc, fun q hq _ => hac q hq⟩

theorem equal_side_shape_of_gammatrap (D : CongruentDissection N) (α β γ : ℝ)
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
    (hker : ∀ v : Plane, (Erdos634.SideWall.wallFun D.target k).linear v = 0 → dir v = 0 → v = 0)
    (hdirab : dir (D.target.pts k) ≤ dir (D.target.pts (k + 1)))
    (hthird : ∀ p ∈ Erdos634.BaseChain.wallList D.toDissection
      (Erdos634.SideWall.wallFun D.target k) 0,
      Erdos634.SideWall.wallFun D.target k ((D.tile p.1).pts (p.2 + 2)) < 0)
    (hcornerbase : cornerAngle (D.target.pts (k + 1)) (D.target.pts k)
      (D.target.pts (k + 2)) = β)
    (hcornerapex : cornerAngle (D.target.pts (k + 1 + 1)) (D.target.pts (k + 1))
      (D.target.pts (k + 1 + 2)) = 3 * α)
    (hiso : ∀ p q : Plane, (Erdos634.SideWall.wallFun D.target k) p = 0 →
      (Erdos634.SideWall.wallFun D.target k) q = 0 → dist p q = |dir p - dir q|)
    (hN : 0 < N) (e0 f0 b0 : ℤ) (he0 : 1 ≤ e0) (hef0 : e0 < f0) (hcop : IsCoprime e0 f0)
    (hb0 : b0 + e0 ^ 2 = f0 ^ 2) (hthin : 2 * e0 ^ 2 < f0 ^ 2)
    (hA : sideOpp D.model 0 = ((e0 * f0 : ℤ) : ℝ))
    (hB : sideOpp D.model 1 = (b0 : ℝ))
    (hC : sideOpp D.model 2 = ((f0 ^ 2 : ℤ) : ℝ))
    (hLen : dist (D.target.pts k) (D.target.pts (k + 1)) = ((f0 ^ 3 : ℤ) : ℝ)) :
    ∃ Pc Rc kk : ℕ, (Pc : ℤ) = f0 * kk ∧ (Rc : ℤ) = f0 - kk * e0 := by
  obtain ⟨Pc, Qc, Rc, hQc0, hcast2, _, _⟩ := equal_side_no_b_of_gammatrap D α β γ hαβ hαγ hαπ hα0 hβγ
    hβπ hβ0 hγπ hγ0 hπ0 hγdef hrel hirr hscalenef hα' hβ' hγ' k dir hker hdirab hthird
    hcornerbase hcornerapex hiso hN e0 f0 b0 he0 hef0 hcop hb0 hthin hA hB hC hLen
  have hf0 : (0 : ℤ) < f0 := by linarith
  have hdvd : f0 ∣ (Pc : ℤ) * e0 := by
    refine ⟨f0 - (Rc : ℤ), ?_⟩
    have : (Pc : ℤ) * e0 * f0 = f0 ^ 2 * (f0 - (Rc : ℤ)) := by ring_nf; ring_nf at hcast2; linarith
    exact mul_right_cancel₀ (ne_of_gt hf0) (by ring_nf; ring_nf at this; linarith)
  have hf0dvd : f0 ∣ (Pc : ℤ) := (hcop.symm).dvd_of_dvd_mul_right hdvd
  obtain ⟨kk, hkk⟩ := hf0dvd
  have hkknn : 0 ≤ kk := by
    by_contra h
    push_neg at h
    have hneg : (Pc : ℤ) < 0 := by
      rw [hkk]
      exact mul_neg_of_pos_of_neg hf0 h
    exact absurd hneg (not_lt.mpr (Int.natCast_nonneg Pc))
  have hnc : (Rc : ℤ) = f0 - kk * e0 :=
    equal_side_shape e0 f0 kk (Pc : ℤ) (Rc : ℤ) he0 hef0 hkk hcast2
  have hktoNat : (kk.toNat : ℤ) = kk := Int.toNat_of_nonneg hkknn
  exact ⟨Pc, Rc, kk.toNat, by rw [hkk, hktoNat], by rw [hnc, hktoNat]⟩

open Erdos634.SideWall Erdos634.Geometry.Dissection Erdos634.TilePlacement in

theorem base_b_count_of_gammatrap (D : CongruentDissection N) (α β γ : ℝ)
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
    (hthird : ∀ p ∈ Erdos634.BaseChain.wallList D.toDissection (wallFun D.target k) 0,
      wallFun D.target k ((D.tile p.1).pts (p.2 + 2)) < 0)
    (hcornerbase : cornerAngle (D.target.pts (k + 1)) (D.target.pts k)
      (D.target.pts (k + 2)) = β)
    (hcornerapex : cornerAngle (D.target.pts (k + 1 + 1)) (D.target.pts (k + 1))
      (D.target.pts (k + 1 + 2)) = 3 * α)
    (hiso : ∀ p q : Plane, (wallFun D.target k) p = 0 → (wallFun D.target k) q = 0 →
      dist p q = |dir p - dir q|)
    (hN : 0 < N) (e0 f0 b0 : ℤ) (he0 : 1 ≤ e0) (hef0 : e0 < f0) (hcop : IsCoprime e0 f0)
    (hb0 : b0 + e0 ^ 2 = f0 ^ 2) (hvthin : 2 * e0 * f0 + e0 ^ 2 < f0 ^ 2)
    (hA : sideOpp D.model 0 = ((e0 * f0 : ℤ) : ℝ))
    (hB : sideOpp D.model 1 = (b0 : ℝ))
    (hC : sideOpp D.model 2 = ((f0 ^ 2 : ℤ) : ℝ))
    (hLen : dist (D.target.pts k) (D.target.pts (k + 1))
      = ((e0 * (3 * f0 ^ 2 - e0 ^ 2) : ℤ) : ℝ)) :
    ∃ Pc Qc Rc : ℕ, Qc = e0 ∧
      (Pc : ℤ) * (e0 * f0) + (Qc : ℤ) * b0 + (Rc : ℤ) * f0 ^ 2 = e0 * (3 * f0 ^ 2 - e0 ^ 2) := by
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
  obtain ⟨pc, hpcmem, hpceq⟩ := congruentDissection_gammatrap hN D α β γ hαβ hαγ hαπ hα0 hβγ hβπ
    hβ0 hγπ hγ0 hπ0 hγdef hrel hirr hscalenef hα' hβ' hγ' k dir hker hdirab hthird hcornerbase
    hcornerapex
  obtain ⟨E, n, hneq, hn0, hwest0, heastlast, hjunc, hmem, hinj, hlba, hlbend, hnondeg, hsurj⟩ :=
    chain_endpoints hN D.toDissection g 0 dir hker hwall a b hab hdirab hbase hline hface hthird
  set L : ℕ → ℝ := fun m => Erdos634.OrientBridge.edgePos D.toDissection dir (E m) with hLdef
  set R : ℕ → ℝ := fun m => Erdos634.ChainInstance.edgeEnd D.toDissection dir (E m) with hRdef
  have hRL : ∀ m, m < n → R m - L m = sideOpp D.model 0 ∨ R m - L m = sideOpp D.model 1 ∨
      R m - L m = sideOpp D.model 2 := by
    intro m hm
    have hwm := (Erdos634.BaseChain.mem_wallList D.toDissection g 0 (E m)).mp (hmem m hm)
    obtain ⟨j, hj⟩ := exists_matching_side D (E m).1 (E m).2
    have hdist : dist ((D.tile (E m).1).pts (E m).2) ((D.tile (E m).1).pts ((E m).2 + 1))
        = R m - L m := by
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
    rw [← hdist, hj]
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
  set Pc := ((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 0)).card with hPcdef
  set Qc := ((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 1)).card with hQcdef
  set Rc := ((Finset.range n).filter (fun j => R j - L j = sideOpp D.model 2)).card with hRcdef
  have hRb : R (n - 1) = dir b := by
    show Erdos634.ChainInstance.edgeEnd D.toDissection dir (E (n - 1)) = dir b
    rw [← dir_edgeEast, heastlast]
  have hL0 : L 0 = dir a := by
    show Erdos634.OrientBridge.edgePos D.toDissection dir (E 0) = dir a
    rw [← dir_edgeWest, hwest0]
  have heq : dist a b = Pc * sideOpp D.model 0 + Qc * sideOpp D.model 1 + Rc * sideOpp D.model 2 := by
    rw [hiso a b (hline a (left_mem_segment ℝ a b)) (hline b (right_mem_segment ℝ a b))]
    rw [abs_of_nonpos (by linarith)]
    rw [← hchain, hRb, hL0]
    ring
  have hcast : (Pc : ℤ) * (e0 * f0) + (Qc : ℤ) * b0 + (Rc : ℤ) * f0 ^ 2
      = e0 * (3 * f0 ^ 2 - e0 ^ 2) := by
    have hr : ((Pc : ℤ) * (e0 * f0) + (Qc : ℤ) * b0 + (Rc : ℤ) * f0 ^ 2 : ℝ)
        = ((e0 * (3 * f0 ^ 2 - e0 ^ 2) : ℤ) : ℝ) := by
      rw [hA, hB, hC, hLen] at heq
      push_cast at heq ⊢
      linarith
    exact_mod_cast hr
  have hnc1 : 1 ≤ Rc := by
    obtain ⟨ic, hiclt, hiceq⟩ := hsurj pc hpcmem
    subst hiceq
    apply ChainWalk.count_pos n (fun j => R j - L j) (sideOpp D.model 2) ic
      (Finset.mem_range.mpr hiclt)
    have hwm := (Erdos634.BaseChain.mem_wallList D.toDissection g 0 (E ic)).mp hpcmem
    have hdist : dist ((D.tile (E ic).1).pts (E ic).2) ((D.tile (E ic).1).pts ((E ic).2 + 1))
        = R ic - L ic := by
      rw [hiso _ _ hwm.1 hwm.2]
      show |dir ((D.tile (E ic).1).pts (E ic).2) - dir ((D.tile (E ic).1).pts ((E ic).2 + 1))|
        = Erdos634.ChainInstance.edgeEnd D.toDissection dir (E ic)
          - Erdos634.OrientBridge.edgePos D.toDissection dir (E ic)
      rw [show Erdos634.OrientBridge.edgePos D.toDissection dir (E ic)
            = min (dir ((D.tile (E ic).1).pts (E ic).2))
                (dir ((D.tile (E ic).1).pts ((E ic).2 + 1)))
          from rfl,
        show Erdos634.ChainInstance.edgeEnd D.toDissection dir (E ic)
            = max (dir ((D.tile (E ic).1).pts (E ic).2))
                (dir ((D.tile (E ic).1).pts ((E ic).2 + 1)))
          from rfl]
      rcases le_total (dir ((D.tile (E ic).1).pts (E ic).2))
          (dir ((D.tile (E ic).1).pts ((E ic).2 + 1))) with h | h
      · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
    rw [← hdist, hpceq]
  have hnbe : (Qc : ℤ) = e0 := base_b_count e0 f0 b0 (Pc : ℤ) (Qc : ℤ) (Rc : ℤ) he0 hef0 hcop
    hb0 hvthin (Int.natCast_nonneg Pc) (Int.natCast_nonneg Qc) (by exact_mod_cast hnc1) hcast
  exact ⟨Pc, Qc, Rc, by exact_mod_cast hnbe, hcast⟩

open Erdos634.SideWall Erdos634.Geometry.Dissection Erdos634.TilePlacement in

theorem base_shape_of_gammatrap (D : CongruentDissection N) (α β γ : ℝ)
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
    (hthird : ∀ p ∈ Erdos634.BaseChain.wallList D.toDissection (wallFun D.target k) 0,
      wallFun D.target k ((D.tile p.1).pts (p.2 + 2)) < 0)
    (hcornerbase : cornerAngle (D.target.pts (k + 1)) (D.target.pts k)
      (D.target.pts (k + 2)) = β)
    (hcornerapex : cornerAngle (D.target.pts (k + 1 + 1)) (D.target.pts (k + 1))
      (D.target.pts (k + 1 + 2)) = 3 * α)
    (hiso : ∀ p q : Plane, (wallFun D.target k) p = 0 → (wallFun D.target k) q = 0 →
      dist p q = |dir p - dir q|)
    (hN : 0 < N) (e0 f0 b0 : ℤ) (he0 : 1 ≤ e0) (hef0 : e0 < f0) (hcop : IsCoprime e0 f0)
    (hb0 : b0 + e0 ^ 2 = f0 ^ 2) (hvthin : 2 * e0 * f0 + e0 ^ 2 < f0 ^ 2)
    (hA : sideOpp D.model 0 = ((e0 * f0 : ℤ) : ℝ))
    (hB : sideOpp D.model 1 = (b0 : ℝ))
    (hC : sideOpp D.model 2 = ((f0 ^ 2 : ℤ) : ℝ))
    (hLen : dist (D.target.pts k) (D.target.pts (k + 1))
      = ((e0 * (3 * f0 ^ 2 - e0 ^ 2) : ℤ) : ℝ)) :
    ∃ Pc l Rc : ℕ, (Pc : ℤ) = f0 * l ∧ (Rc : ℤ) = e0 * (2 - l) := by
  obtain ⟨Pc, Qc, Rc, hQc, hcast⟩ := base_b_count_of_gammatrap D α β γ hαβ hαγ hαπ hα0 hβγ hβπ
    hβ0 hγπ hγ0 hπ0 hγdef hrel hirr hscalenef hα' hβ' hγ' k dir hker hdirab hthird hcornerbase
    hcornerapex hiso hN e0 f0 b0 he0 hef0 hcop hb0 hvthin hA hB hC hLen
  have hf0 : (0:ℤ) < f0 := by linarith
  rw [hQc] at hcast
  have hdvd : f0 ∣ (Pc : ℤ) * e0 := by
    refine ⟨2 * e0 - (Rc : ℤ), ?_⟩
    have hcancel : f0 * ((Pc : ℤ) * e0) = f0 * (f0 * (2 * e0 - (Rc : ℤ))) := by
      have hbe : b0 = f0 ^ 2 - e0 ^ 2 := by linarith
      rw [hbe] at hcast
      ring_nf
      ring_nf at hcast
      linarith
    exact mul_left_cancel₀ (ne_of_gt hf0) hcancel
  have hf0dvd : f0 ∣ (Pc : ℤ) := (hcop.symm).dvd_of_dvd_mul_right hdvd
  obtain ⟨kk, hkk⟩ := hf0dvd
  have hkknn : 0 ≤ kk := by
    by_contra h
    push_neg at h
    have hneg : (Pc : ℤ) < 0 := by rw [hkk]; exact mul_neg_of_pos_of_neg hf0 h
    exact absurd hneg (not_lt.mpr (Int.natCast_nonneg Pc))
  have hRc : (Rc : ℤ) = e0 * (2 - kk) :=
    Erdos634.BaseBetaWalkArith.base_shape e0 f0 kk (Pc : ℤ) (Rc : ℤ) b0 he0 hef0 hb0 hkk hcast
  have hktoNat : (kk.toNat : ℤ) = kk := Int.toNat_of_nonneg hkknn
  exact ⟨Pc, kk.toNat, Rc, by rw [hkk, hktoNat], by rw [hRc, hktoNat]⟩

end Erdos634.SideWalk
end PackMod_28_01

section PackMod_28_02
open Erdos634.Geometry

namespace Erdos634.RouteOne

theorem coords_of_localAngle_pi (T : Tri) (V : Plane)
    (hnv : ¬ ∃ j, V = T.pts j) (hpi : T.localAngle V = Real.pi) :
    ∃ k : Fin 3, T.basis.coord k V = 0 ∧ ∀ j, j ≠ k → 0 < T.basis.coord j V := by
  classical
  rw [Erdos634.Geometry.Tri.localAngle] at hpi
  split at hpi
  · rename_i hv; exact absurd hv hnv
  · split at hpi
    · have := Real.pi_pos; linarith
    · split at hpi
      · rename_i h3; exact h3
      · have := Real.pi_pos; linarith

theorem through_edge_lays_rightward (T : Tri) (V : Plane)
    (hnv : ¬ ∃ j, V = T.pts j) (hpi : T.localAngle V = Real.pi)
    (habove : ∀ q : Plane, q ∈ T.carrier → 0 ≤ (q - V) 1) :
    ∃ P : Plane, P ∈ T.carrier ∧ (P - V) 1 = 0 ∧ 0 < (P - V) 0 := by
  classical
  obtain ⟨k, hk0, hkpos⟩ := coords_of_localAngle_pi T V hnv hpi
  have hidx : ∀ x : Fin 3, (x + 1) + 1 = x + 2 ∧ (x + 1) + 2 = x
      ∧ (x + 2) + 1 = x ∧ (x + 2) + 2 = x + 1 ∧ (x + 1 ≠ x) ∧ (x + 2 ≠ x) := by decide
  obtain ⟨i11, i12, i21, i22, hne1, hne2⟩ := hidx k
  have hc1 : 0 < T.basis.coord (k + 1) V := hkpos _ hne1
  have hc2 : 0 < T.basis.coord (k + 2) V := hkpos _ hne2
  have e1 := sub_vertex_eq_combo T (k + 1) V
  have e2 := sub_vertex_eq_combo T (k + 2) V
  rw [i11, i12, hk0, zero_smul, add_zero] at e1
  rw [i21, i22, hk0, zero_smul, zero_add] at e2
  
  have hmem1 : T.pts (k + 1) ∈ T.carrier := by
    rw [Erdos634.Geometry.Tri.carrier]; exact subset_convexHull ℝ _ ⟨k + 1, rfl⟩
  have hmem2 : T.pts (k + 2) ∈ T.carrier := by
    rw [Erdos634.Geometry.Tri.carrier]; exact subset_convexHull ℝ _ ⟨k + 2, rfl⟩
  have d1 : T.pts (k + 1) - V
      = -(T.basis.coord (k + 2) V • (T.pts (k + 2) - T.pts (k + 1))) := by
    rw [← e1]; abel
  have d2 : T.pts (k + 2) - V
      = T.basis.coord (k + 1) V • (T.pts (k + 2) - T.pts (k + 1)) := by
    rw [show T.pts (k + 2) - V = -(V - T.pts (k + 2)) by abel, e2]
    rw [show T.pts (k + 1) - T.pts (k + 2) = -(T.pts (k + 2) - T.pts (k + 1)) by abel]
    rw [smul_neg, neg_neg]
  have c1y := congrArg (fun v : Plane => v 1) d1
  have c2y := congrArg (fun v : Plane => v 1) d2
  have c1x := congrArg (fun v : Plane => v 0) d1
  have c2x := congrArg (fun v : Plane => v 0) d2
  simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at c1y c2y c1x c2x
  have hab1 : 0 ≤ (T.pts (k + 1) - V) 1 := habove _ hmem1
  have hab2 : 0 ≤ (T.pts (k + 2) - V) 1 := habove _ hmem2
  rw [c1y] at hab1
  rw [c2y] at hab2
  have hwy : (T.pts (k + 2) - T.pts (k + 1)) 1 = 0 := by nlinarith
  have hwx : (T.pts (k + 2) - T.pts (k + 1)) 0 ≠ 0 := by
    intro hwx0
    have hw : T.pts (k + 2) - T.pts (k + 1) = 0 := by
      have hn : ‖T.pts (k + 2) - T.pts (k + 1)‖ = 0 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hwx0, hwy]
        simp
      exact norm_eq_zero.mp hn
    rw [hw, smul_zero] at e1
    exact hnv ⟨k + 1, by have := sub_eq_zero.mp e1; exact this⟩
  rcases lt_or_gt_of_ne hwx with hneg | hpos
  · refine ⟨T.pts (k + 1), hmem1, ?_, ?_⟩
    · rw [c1y, hwy]; ring
    · rw [c1x]; nlinarith
  · refine ⟨T.pts (k + 2), hmem2, ?_, ?_⟩
    · rw [c2y, hwy]; ring
    · rw [c2x]; nlinarith

theorem serving_lays_rightward (T : Tri) (V : Plane)
    (hne0 : T.localAngle V ≠ 0) (hne2pi : T.localAngle V ≠ 2 * Real.pi)
    (habove : ∀ q : Plane, q ∈ T.carrier → 0 ≤ (q - V) 1)
    (hserve : ∀ δ : ℝ, 0 < δ → ∃ q : Plane, q ∈ T.carrier ∧
      0 < (q - V) 0 ∧ (q - V) 1 ≤ δ * ((q - V) 0)) :
    ∃ P : Plane, P ∈ T.carrier ∧ (P - V) 1 = 0 ∧ 0 < (P - V) 0 := by
  classical
  by_cases hnv : ∃ j, V = T.pts j
  · obtain ⟨j, hj⟩ := hnv
    have hab' : ∀ q : Plane, q ∈ T.carrier → 0 ≤ (q - T.pts j) 1 := by
      intro q hq; rw [← hj]; exact habove q hq
    have hse' : ∀ δ : ℝ, 0 < δ → ∃ q : Plane, q ∈ T.carrier ∧
        0 < (q - T.pts j) 0 ∧ (q - T.pts j) 1 ≤ δ * ((q - T.pts j) 0) := by
      intro δ hδ; rw [← hj]; exact hserve δ hδ
    rcases escape_flank T j hab' hse' with ⟨hy, hx⟩ | ⟨hy, hx⟩
    · refine ⟨T.pts (j + 1), ?_, ?_, ?_⟩
      · rw [Erdos634.Geometry.Tri.carrier]; exact subset_convexHull ℝ _ ⟨j + 1, rfl⟩
      · rw [hj]; exact hy
      · rw [hj]; exact hx
    · refine ⟨T.pts (j + 2), ?_, ?_, ?_⟩
      · rw [Erdos634.Geometry.Tri.carrier]; exact subset_convexHull ℝ _ ⟨j + 2, rfl⟩
      · rw [hj]; exact hy
      · rw [hj]; exact hx
  · rcases Erdos634.PinPlumbing.localAngle_cases T V with
      ⟨j, hj, -⟩ | h2pi | hpi | h0
    · exact absurd ⟨j, hj⟩ hnv
    · exact absurd h2pi hne2pi
    · exact through_edge_lays_rightward T V hnv hpi habove
    · exact absurd h0 hne0

theorem coord_midpoint (T : Tri) (j : Fin 3) (a b : Plane) :
    T.basis.coord j (midpoint ℝ a b)
      = (T.basis.coord j b - T.basis.coord j a) * (1 / 2) + T.basis.coord j a := by
  rw [← lineMap_one_half, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]
  ring

theorem coord_midpoint_edge (T : Tri) (k : Fin 3) :
    T.basis.coord k (midpoint ℝ (T.pts (k + 1)) (T.pts (k + 2))) = 0 ∧
    T.basis.coord (k + 1) (midpoint ℝ (T.pts (k + 1)) (T.pts (k + 2))) = 1 / 2 ∧
    T.basis.coord (k + 2) (midpoint ℝ (T.pts (k + 1)) (T.pts (k + 2))) = 1 / 2 := by
  have hidx : ∀ x : Fin 3, (x ≠ x + 1) ∧ (x ≠ x + 2) ∧ (x + 1 ≠ x + 2) := by decide
  obtain ⟨h1, h2, h12⟩ := hidx k
  have hcne : ∀ i j : Fin 3, i ≠ j → T.basis.coord i (T.pts j) = 0 :=
    fun i j h => T.basis.coord_apply_ne h
  have hceq : ∀ i : Fin 3, T.basis.coord i (T.pts i) = 1 := fun i => T.basis.coord_apply_eq i
  refine ⟨?_, ?_, ?_⟩
  · rw [coord_midpoint, hcne k (k + 1) h1, hcne k (k + 2) h2]; ring
  · rw [coord_midpoint, hcne (k + 1) (k + 2) h12, hceq (k + 1)]; ring
  · rw [coord_midpoint, hcne (k + 2) (k + 1) (Ne.symm h12), hceq (k + 2)]; ring

theorem midpoint_not_vertex (T : Tri) (k : Fin 3) :
    ¬ ∃ j, midpoint ℝ (T.pts (k + 1)) (T.pts (k + 2)) = T.pts j := by
  obtain ⟨hk, hk1, hk2⟩ := coord_midpoint_edge T k
  have hcases : ∀ j : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 := by
    have h : ∀ u v : Fin 3, v = u ∨ v = u + 1 ∨ v = u + 2 := by decide
    exact fun j => h k j
  rintro ⟨j, hj⟩
  have hself : T.basis.coord j (T.pts j) = 1 := T.basis.coord_apply_eq j
  rcases hcases j with rfl | rfl | rfl
  · rw [← hj, hk] at hself; norm_num at hself
  · rw [← hj, hk1] at hself; norm_num at hself
  · rw [← hj, hk2] at hself; norm_num at hself

theorem midpoint_localAngle_pi (T : Tri) (k : Fin 3) :
    T.localAngle (midpoint ℝ (T.pts (k + 1)) (T.pts (k + 2))) = Real.pi := by
  classical
  obtain ⟨hk, hk1, hk2⟩ := coord_midpoint_edge T k
  have hcases : ∀ j : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 := by
    have h : ∀ u v : Fin 3, v = u ∨ v = u + 1 ∨ v = u + 2 := by decide
    exact fun j => h k j
  have hkpos : ∀ j, j ≠ k →
      0 < T.basis.coord j (midpoint ℝ (T.pts (k + 1)) (T.pts (k + 2))) := by
    intro j hj
    rcases hcases j with rfl | rfl | rfl
    · exact absurd rfl hj
    · rw [hk1]; norm_num
    · rw [hk2]; norm_num
  rw [Erdos634.Geometry.Tri.localAngle, dif_neg (midpoint_not_vertex T k),
    if_neg (by intro hall; exact absurd hk (ne_of_gt (hall k))),
    if_pos ⟨k, hk, hkpos⟩]

theorem through_edge_hyps_satisfiable (T : Tri) (k : Fin 3)
    (hflat : (T.pts (k + 2) - T.pts (k + 1)) 1 = 0)
    (hup : 0 ≤ (T.pts k - T.pts (k + 1)) 1) :
    (¬ ∃ j, midpoint ℝ (T.pts (k + 1)) (T.pts (k + 2)) = T.pts j) ∧
    T.localAngle (midpoint ℝ (T.pts (k + 1)) (T.pts (k + 2))) = Real.pi ∧
    (∀ q : Plane, q ∈ T.carrier →
      0 ≤ (q - midpoint ℝ (T.pts (k + 1)) (T.pts (k + 2))) 1) := by
  refine ⟨midpoint_not_vertex T k, midpoint_localAngle_pi T k, ?_⟩
  set V := midpoint ℝ (T.pts (k + 1)) (T.pts (k + 2)) with hV
  have hVy : (V - T.pts (k + 1)) 1 = 0 := by
    have hsm : V = (2⁻¹ : ℝ) • (T.pts (k + 1) + T.pts (k + 2)) := by
      rw [hV, midpoint_eq_smul_add]; norm_num
    have hf : (T.pts (k + 2)) 1 - (T.pts (k + 1)) 1 = 0 := by
      simpa only [PiLp.sub_apply] using hflat
    rw [hsm]
    simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    linarith
  have hcvx : Convex ℝ {q : Plane | 0 ≤ (q - V) 1} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq, PiLp.sub_apply] at *
    have hVsplit : (a • x + b • y : Plane) 1 = a * x 1 + b * y 1 := by simp
    rw [hVsplit]
    have p1 : 0 ≤ a * (x 1 - V 1) := mul_nonneg ha hx
    have p2 : 0 ≤ b * (y 1 - V 1) := mul_nonneg hb hy
    have hV1 : (a + b) * V 1 = V 1 := by rw [hab]; ring
    nlinarith [p1, p2, hV1]
  intro q hq
  rw [Erdos634.Geometry.Tri.carrier] at hq
  refine convexHull_min ?_ hcvx hq
  rintro p ⟨j, rfl⟩
  have hcases : ∀ j : Fin 3, j = k ∨ j = k + 1 ∨ j = k + 2 := by
    have h : ∀ u v : Fin 3, v = u ∨ v = u + 1 ∨ v = u + 2 := by decide
    exact fun j => h k j
  have hbase : ∀ z : Plane, (z - V) 1 = (z - T.pts (k + 1)) 1 - (V - T.pts (k + 1)) 1 := by
    intro z; simp only [PiLp.sub_apply]; ring
  simp only [Set.mem_setOf_eq]
  rcases hcases j with rfl | rfl | rfl
  · rw [hbase, hVy]; simpa using hup
  · rw [hbase, hVy]; simp
  · rw [hbase, hVy]
    have : (T.pts (k + 2) - T.pts (k + 1)) 1 = 0 := hflat
    simp only [PiLp.sub_apply] at this ⊢
    linarith

theorem through_edge_witness :
    ∃ (T : Tri) (V : Plane), (¬ ∃ j, V = T.pts j) ∧ T.localAngle V = Real.pi ∧
      (∀ q : Plane, q ∈ T.carrier → 0 ≤ (q - V) 1) := by
  have hdet : Erdos634.CertCoord.det3 0 0 2 0 1 1 ≠ 0 := by
    simp [Erdos634.CertCoord.det3]
  have h1 : (2 : Fin 3) + 1 = 0 := by decide
  have h2 : (2 : Fin 3) + 2 = 1 := by decide
  refine ⟨Erdos634.CertCoord.mkTri 0 0 2 0 1 1 hdet, _,
    through_edge_hyps_satisfiable (Erdos634.CertCoord.mkTri 0 0 2 0 1 1 hdet) 2 ?_ ?_⟩
  · rw [h1, h2]
    simp [Erdos634.CertCoord.mkTri_pts, Erdos634.CertCoord.mkPt_one]
  · rw [h1]
    simp [Erdos634.CertCoord.mkTri_pts, Erdos634.CertCoord.mkPt_one]

theorem two_through_excludes_third {N : ℕ} (D : Dissection N) {p : Plane}
    (hp : p ∈ interior D.target.carrier) (i j k : Fin N)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : (D.tile i).localAngle p = Real.pi)
    (hj : (D.tile j).localAngle p = Real.pi)
    (hk : (D.tile k).localAngle p ≠ 0) : False := by
  classical
  have hsum := Erdos634.PinPlumbing.pin_angle_sum_interior D hp
  have hkpos : 0 < (D.tile k).localAngle p :=
    lt_of_le_of_ne ((D.tile k).localAngle_nonneg p) (Ne.symm hk)
  have hle : (D.tile i).localAngle p + (D.tile j).localAngle p + (D.tile k).localAngle p
      ≤ ∑ m, (D.tile m).localAngle p := by
    have h1 : ({i, j, k} : Finset (Fin N)) ⊆ Finset.univ := Finset.subset_univ _
    have h2 : ∑ m ∈ ({i, j, k} : Finset (Fin N)), (D.tile m).localAngle p
        ≤ ∑ m, (D.tile m).localAngle p :=
      Finset.sum_le_sum_of_subset_of_nonneg h1
        (fun m _ _ => (D.tile m).localAngle_nonneg p)
    rw [Finset.sum_insert (by simp [hij, hik]),
        Finset.sum_insert (by simp [hjk]), Finset.sum_singleton] at h2
    linarith
  rw [hsum, hi, hj] at hle
  linarith

theorem two_through_excludes_mem {N : ℕ} (D : Dissection N) {p : Plane}
    (hp : p ∈ interior D.target.carrier) (i j k : Fin N)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : (D.tile i).localAngle p = Real.pi)
    (hj : (D.tile j).localAngle p = Real.pi)
    (hk : p ∈ (D.tile k).carrier) : False :=
  two_through_excludes_third D hp i j k hij hik hjk hi hj
    (Erdos634.MarchFlank.localAngle_ne_zero_of_mem _ hk)

theorem not_vertex_of_coord_zero (T : Tri) (W : Plane) (k : Fin 3)
    (h0 : T.basis.coord k W = 0) (hpos : ∀ j, j ≠ k → 0 < T.basis.coord j W) :
    ¬ ∃ j, W = T.pts j := by
  have hthird : ∀ u v : Fin 3, u ≠ v → ∃ w : Fin 3, w ≠ u ∧ w ≠ v := by decide
  have hcne : ∀ (i j : Fin 3), i ≠ j → T.basis.coord i (T.pts j) = 0 :=
    fun i j h => T.basis.coord_apply_ne h
  have hceq : ∀ i : Fin 3, T.basis.coord i (T.pts i) = 1 := fun i => T.basis.coord_apply_eq i
  rintro ⟨j, rfl⟩
  by_cases hjk : j = k
  · subst hjk
    rw [hceq j] at h0
    norm_num at h0
  · obtain ⟨w, hwj, hwk⟩ := hthird j k (Ne.symm (Ne.symm hjk))
    have := hpos w hwk
    rw [hcne w j hwj] at this
    exact absurd this (lt_irrefl 0)

theorem localAngle_pi_of_coords (T : Tri) (W : Plane) (k : Fin 3)
    (h0 : T.basis.coord k W = 0) (hpos : ∀ j, j ≠ k → 0 < T.basis.coord j W) :
    T.localAngle W = Real.pi := by
  classical
  rw [Erdos634.Geometry.Tri.localAngle, dif_neg (not_vertex_of_coord_zero T W k h0 hpos),
    if_neg (by intro hall; exact absurd h0 (ne_of_gt (hall k))), if_pos ⟨k, h0, hpos⟩]

theorem openSegment_localAngle_pi (T : Tri) (k : Fin 3) {W : Plane}
    (hW : W ∈ openSegment ℝ (T.pts (k + 1)) (T.pts (k + 2))) :
    T.localAngle W = Real.pi := by
  classical
  obtain ⟨a, b, ha, hb, hab, heq⟩ := hW
  have hidx : ∀ x : Fin 3, (x ≠ x + 1) ∧ (x ≠ x + 2) ∧ (x + 1 ≠ x + 2)
      ∧ (∀ j : Fin 3, j ≠ x → j = x + 1 ∨ j = x + 2) := by decide
  obtain ⟨h1, h2, h12, hcases⟩ := hidx k
  have hcne : ∀ (i j : Fin 3), i ≠ j → T.basis.coord i (T.pts j) = 0 :=
    fun i j h => T.basis.coord_apply_ne h
  have hceq : ∀ i : Fin 3, T.basis.coord i (T.pts i) = 1 := fun i => T.basis.coord_apply_eq i
  have hlm : W = AffineMap.lineMap (T.pts (k + 1)) (T.pts (k + 2)) b := by
    rw [AffineMap.lineMap_apply, ← heq]
    have ha' : a = 1 - b := by linarith
    rw [ha']
    simp only [vsub_eq_sub, vadd_eq_add, smul_sub, sub_smul, one_smul]
    abel
  have hcoord : ∀ j : Fin 3, T.basis.coord j W
      = (T.basis.coord j (T.pts (k + 2)) - T.basis.coord j (T.pts (k + 1))) * b
        + T.basis.coord j (T.pts (k + 1)) := by
    intro j
    rw [hlm, AffineMap.apply_lineMap, AffineMap.lineMap_apply_ring]
    ring
  refine localAngle_pi_of_coords T W k ?_ ?_
  · rw [hcoord k, hcne k (k + 1) h1, hcne k (k + 2) h2]; ring
  · intro j hj
    rcases hcases j hj with rfl | rfl
    · rw [hcoord (k + 1), hcne (k + 1) (k + 2) h12, hceq (k + 1)]
      have hb1 : (0 : ℝ) - 1 = -1 := by norm_num
      rw [hb1]; linarith
    · rw [hcoord (k + 2), hcne (k + 2) (k + 1) (Ne.symm h12), hceq (k + 2)]
      linarith

theorem through_edge_data (T : Tri) (V : Plane)
    (hnv : ¬ ∃ j, V = T.pts j) (hpi : T.localAngle V = Real.pi)
    (habove : ∀ q : Plane, q ∈ T.carrier → 0 ≤ (q - V) 1) :
    ∃ k : Fin 3, V ∈ openSegment ℝ (T.pts (k + 1)) (T.pts (k + 2)) ∧
      (T.pts (k + 2) - T.pts (k + 1)) 1 = 0 := by
  classical
  obtain ⟨k, hk0, hkpos⟩ := coords_of_localAngle_pi T V hnv hpi
  have hidx : ∀ x : Fin 3, (x + 1) + 1 = x + 2 ∧ (x + 1) + 2 = x
      ∧ (x + 2) + 1 = x ∧ (x + 2) + 2 = x + 1 ∧ (x + 1 ≠ x) ∧ (x + 2 ≠ x) := by decide
  obtain ⟨i11, i12, i21, i22, hne1, hne2⟩ := hidx k
  have hc1 : 0 < T.basis.coord (k + 1) V := hkpos _ hne1
  have hc2 : 0 < T.basis.coord (k + 2) V := hkpos _ hne2
  have e1 := sub_vertex_eq_combo T (k + 1) V
  have e2 := sub_vertex_eq_combo T (k + 2) V
  rw [i11, i12, hk0, zero_smul, add_zero] at e1
  rw [i21, i22, hk0, zero_smul, zero_add] at e2
  have hmem1 : T.pts (k + 1) ∈ T.carrier := by
    rw [Erdos634.Geometry.Tri.carrier]; exact subset_convexHull ℝ _ ⟨k + 1, rfl⟩
  have hmem2 : T.pts (k + 2) ∈ T.carrier := by
    rw [Erdos634.Geometry.Tri.carrier]; exact subset_convexHull ℝ _ ⟨k + 2, rfl⟩
  have d1 : T.pts (k + 1) - V
      = -(T.basis.coord (k + 2) V • (T.pts (k + 2) - T.pts (k + 1))) := by
    rw [← e1]; abel
  have d2 : T.pts (k + 2) - V
      = T.basis.coord (k + 1) V • (T.pts (k + 2) - T.pts (k + 1)) := by
    rw [show T.pts (k + 2) - V = -(V - T.pts (k + 2)) by abel, e2]
    rw [show T.pts (k + 1) - T.pts (k + 2) = -(T.pts (k + 2) - T.pts (k + 1)) by abel]
    rw [smul_neg, neg_neg]
  have c1y := congrArg (fun v : Plane => v 1) d1
  have c2y := congrArg (fun v : Plane => v 1) d2
  simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul] at c1y c2y
  have hab1 : 0 ≤ (T.pts (k + 1) - V) 1 := habove _ hmem1
  have hab2 : 0 ≤ (T.pts (k + 2) - V) 1 := habove _ hmem2
  rw [c1y] at hab1
  rw [c2y] at hab2
  have hwy : (T.pts (k + 2) - T.pts (k + 1)) 1 = 0 := by nlinarith
  
  have hwne : T.pts (k + 2) - T.pts (k + 1) ≠ 0 := by
    intro hw
    rw [hw, smul_zero] at e1
    exact hnv ⟨k + 1, sub_eq_zero.mp e1⟩
  
  have hsum1 : T.basis.coord (k + 1) V + T.basis.coord (k + 2) V = 1 := by
    have hadd : (T.basis.coord (k + 1) V + T.basis.coord (k + 2) V)
        • (T.pts (k + 2) - T.pts (k + 1)) = T.pts (k + 2) - T.pts (k + 1) := by
      rw [add_smul, ← d2, ← e1]; abel
    by_contra hne
    have : (T.basis.coord (k + 1) V + T.basis.coord (k + 2) V - 1)
        • (T.pts (k + 2) - T.pts (k + 1)) = 0 := by
      rw [sub_smul, hadd, one_smul, sub_self]
    rcases smul_eq_zero.mp this with h | h
    · exact hne (by linarith [sub_eq_zero.mp h])
    · exact hwne h
  refine ⟨k, ⟨T.basis.coord (k + 1) V, T.basis.coord (k + 2) V, hc1, hc2, hsum1, ?_⟩, hwy⟩
  have : T.basis.coord (k + 1) V • T.pts (k + 1) + T.basis.coord (k + 2) V • T.pts (k + 2)
      = T.pts (k + 1) + T.basis.coord (k + 2) V • (T.pts (k + 2) - T.pts (k + 1)) := by
    rw [smul_sub, show T.basis.coord (k + 1) V = 1 - T.basis.coord (k + 2) V by linarith,
      sub_smul, one_smul]
    abel
  rw [this, ← e1]; abel

theorem shared_edge_interior_excludes_third {N : ℕ} (D : Dissection N) (i j k : Fin N) (W : Plane)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hWint : W ∈ interior D.target.carrier)
    (mi : Fin 3) (hWi : W ∈ openSegment ℝ ((D.tile i).pts (mi + 1)) ((D.tile i).pts (mi + 2)))
    (mj : Fin 3) (hWj : W ∈ openSegment ℝ ((D.tile j).pts (mj + 1)) ((D.tile j).pts (mj + 2)))
    (hWk : W ∈ (D.tile k).carrier) : False :=
  two_through_excludes_mem D hWint i j k hij hik hjk
    (openSegment_localAngle_pi (D.tile i) mi hWi)
    (openSegment_localAngle_pi (D.tile j) mj hWj) hWk

theorem mem_openSegment_of_horizontal {X Y Z : Plane}
    (hY : (Y - X) 1 = 0) (hZ : (Z - X) 1 = 0)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hx : (Z - X) 0 = t * ((Y - X) 0)) :
    Z ∈ openSegment ℝ X Y := by
  refine ⟨1 - t, t, by linarith, ht0, by ring, ?_⟩
  have hzero : (1 - t) • X + t • Y - Z = 0 := by
    have hxc : Z 0 - X 0 = t * (Y 0 - X 0) := by simpa only [PiLp.sub_apply] using hx
    have hyc : Y 1 - X 1 = 0 := by simpa only [PiLp.sub_apply] using hY
    have hzc : Z 1 - X 1 = 0 := by simpa only [PiLp.sub_apply] using hZ
    have hn : ‖(1 - t) • X + t • Y - Z‖ = 0 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      have h0 : ((1 - t) • X + t • Y - Z) 0 = 0 := by
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination -hxc
      have h1 : ((1 - t) • X + t • Y - Z) 1 = 0 := by
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination t * hyc - hzc
      rw [h0, h1]; simp
    exact norm_eq_zero.mp hn
  exact sub_eq_zero.mp hzero

theorem serving_ne_pi_of_side_edge {N : ℕ} (D : Dissection N) (i j : Fin N) (V A : Plane)
    (hij : i ≠ j)
    (habove : ∀ q : Plane, q ∈ (D.tile i).carrier → 0 ≤ (q - V) 1)
    (hnv : ¬ ∃ m, V = (D.tile i).pts m)
    (mj : Fin 3)
    (hjseg : openSegment ℝ V A
      ⊆ openSegment ℝ ((D.tile j).pts (mj + 1)) ((D.tile j).pts (mj + 2)))
    (hAy : (A - V) 1 = 0) (hAx : (A - V) 0 < 0)
    (hthird : ∀ W : Plane, W ∈ openSegment ℝ V A →
      W ∈ interior D.target.carrier ∧ ∃ k : Fin N, k ≠ i ∧ k ≠ j ∧ W ∈ (D.tile k).carrier) :
    (D.tile i).localAngle V ≠ Real.pi := by
  classical
  intro hpi
  obtain ⟨k, hVseg, hedge⟩ := through_edge_data (D.tile i) V hnv hpi habove
  obtain ⟨a, b, ha, hb, hab, hVeq⟩ := hVseg
  have hb1 : b < 1 := by linarith
  have hVP : V - (D.tile i).pts (k + 1)
      = b • ((D.tile i).pts (k + 2) - (D.tile i).pts (k + 1)) := by
    rw [← hVeq, smul_sub, show a = 1 - b by linarith, sub_smul, one_smul]
    abel
  have hVPy : (V - (D.tile i).pts (k + 1)) 1 = 0 := by
    rw [hVP]; simp only [PiLp.smul_apply, smul_eq_mul, hedge]; ring
  have hVPx : (V - (D.tile i).pts (k + 1)) 0
      = b * (((D.tile i).pts (k + 2) - (D.tile i).pts (k + 1)) 0) := by
    rw [hVP]; simp only [PiLp.smul_apply, smul_eq_mul]
  have hd : ((D.tile i).pts (k + 2) - (D.tile i).pts (k + 1)) 0 ≠ 0 := by
    intro hd0
    have hw : (D.tile i).pts (k + 2) - (D.tile i).pts (k + 1) = 0 := by
      have hn : ‖(D.tile i).pts (k + 2) - (D.tile i).pts (k + 1)‖ = 0 := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hd0, hedge]; simp
      exact norm_eq_zero.mp hn
    rw [hw, smul_zero] at hVP
    exact hnv ⟨k + 1, (sub_eq_zero.mp hVP)⟩
  set d := ((D.tile i).pts (k + 2) - (D.tile i).pts (k + 1)) 0 with hddef
  set v := (A - V) 0 with hvdef
  set r := v / d with hrdef
  have hrne : r ≠ 0 := div_ne_zero (ne_of_lt hAx) hd
  have hrpos : 0 < |r| := abs_pos.mpr hrne
  have hmpos : 0 < min b (1 - b) := lt_min hb (by linarith)
  set t := min (1 / 2 : ℝ) (min b (1 - b) / (2 * |r|)) with htdef
  have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
  have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have htr : t * |r| ≤ min b (1 - b) / 2 := by
    have h := min_le_right (1 / 2 : ℝ) (min b (1 - b) / (2 * |r|))
    calc t * |r| ≤ (min b (1 - b) / (2 * |r|)) * |r| :=
          mul_le_mul_of_nonneg_right h (le_of_lt hrpos)
      _ = min b (1 - b) / 2 := by field_simp
  have habs : |t * r| ≤ min b (1 - b) / 2 := by
    rw [abs_mul, abs_of_pos ht0]; exact htr
  have hlo : -(min b (1 - b) / 2) ≤ t * r := (abs_le.mp habs).1
  have hhi : t * r ≤ min b (1 - b) / 2 := (abs_le.mp habs).2
  have hminb : min b (1 - b) ≤ b := min_le_left _ _
  have hmin1b : min b (1 - b) ≤ 1 - b := min_le_right _ _
  set W := t • (A - V) + V with hWdef
  have hWV : W - V = t • (A - V) := by rw [hWdef]; abel
  have hWVy : (W - V) 1 = 0 := by
    rw [hWV]; simp only [PiLp.smul_apply, smul_eq_mul, hAy]; ring
  have hWVx : (W - V) 0 = t * v := by
    rw [hWV]; simp only [PiLp.smul_apply, smul_eq_mul]; rw [← hvdef]
  have hW1 : W ∈ openSegment ℝ V A :=
    mem_openSegment_of_horizontal hAy hWVy ht0 ht1 (by rw [hWVx])
  have hW2 : W ∈ openSegment ℝ ((D.tile i).pts (k + 1)) ((D.tile i).pts (k + 2)) := by
    refine mem_openSegment_of_horizontal (t := b + t * r) hedge ?_ ?_ ?_ ?_
    · have hs : (W - (D.tile i).pts (k + 1)) 1 = (W - V) 1 + (V - (D.tile i).pts (k + 1)) 1 := by
        simp only [PiLp.sub_apply]; ring
      rw [hs, hWVy, hVPy]; ring
    · have hh : min b (1 - b) / 2 ≤ b / 2 := by linarith
      linarith
    · have hh : min b (1 - b) / 2 ≤ (1 - b) / 2 := by linarith
      linarith
    · have hsplit : (W - (D.tile i).pts (k + 1)) 0
          = (W - V) 0 + (V - (D.tile i).pts (k + 1)) 0 := by
        simp only [PiLp.sub_apply]; ring
      rw [hsplit, hWVx, hVPx, ← hddef, hrdef]
      field_simp
      ring
  obtain ⟨hWint, kk, hki, hkj, hWk⟩ := hthird W hW1
  exact shared_edge_interior_excludes_third D i j kk W hij (Ne.symm hki) (Ne.symm hkj)
    hWint k hW2 mj (hjseg hW1) hWk

theorem serving_ne_pi_of_left_edge {N : ℕ} (D : Dissection N) (i j : Fin N) (V A : Plane)
    (hij : i ≠ j)
    (habove : ∀ q : Plane, q ∈ (D.tile i).carrier → 0 ≤ (q - V) 1)
    (hnv : ¬ ∃ m, V = (D.tile i).pts m)
    (mj : Fin 3) (hjV : (D.tile j).pts (mj + 1) = V) (hjA : (D.tile j).pts (mj + 2) = A)
    (hAy : (A - V) 1 = 0) (hAx : (A - V) 0 < 0)
    (hthird : ∀ W : Plane, W ∈ openSegment ℝ V A →
      W ∈ interior D.target.carrier ∧ ∃ k : Fin N, k ≠ i ∧ k ≠ j ∧ W ∈ (D.tile k).carrier) :
    (D.tile i).localAngle V ≠ Real.pi :=
  serving_ne_pi_of_side_edge D i j V A hij habove hnv mj
    (fun W hW => by rw [hjV, hjA]; exact hW) hAy hAx hthird

theorem route_one_flank_no_straight {N : ℕ} (D : Dissection N) (i j : Fin N) (V A : Plane)
    (hij : i ≠ j)
    (hne0 : (D.tile i).localAngle V ≠ 0)
    (hne2pi : (D.tile i).localAngle V ≠ 2 * Real.pi)
    (habove : ∀ q : Plane, q ∈ (D.tile i).carrier → 0 ≤ (q - V) 1)
    (hserve : ∀ δ : ℝ, 0 < δ → ∃ q : Plane, q ∈ (D.tile i).carrier ∧
      0 < (q - V) 0 ∧ (q - V) 1 ≤ δ * ((q - V) 0))
    (mj : Fin 3)
    (hjseg : openSegment ℝ V A
      ⊆ openSegment ℝ ((D.tile j).pts (mj + 1)) ((D.tile j).pts (mj + 2)))
    (hAy : (A - V) 1 = 0) (hAx : (A - V) 0 < 0)
    (hthird : ∀ W : Plane, W ∈ openSegment ℝ V A →
      W ∈ interior D.target.carrier ∧ ∃ k : Fin N, k ≠ i ∧ k ≠ j ∧ W ∈ (D.tile k).carrier) :
    ∃ m : Fin 3, (D.tile i).pts m = V ∧
      ((((D.tile i).pts (m + 1) - V) 1 = 0 ∧ 0 < ((D.tile i).pts (m + 1) - V) 0) ∨
       (((D.tile i).pts (m + 2) - V) 1 = 0 ∧ 0 < ((D.tile i).pts (m + 2) - V) 0)) := by
  classical
  by_cases hnv : ∃ m, V = (D.tile i).pts m
  · obtain ⟨m, hm⟩ := hnv
    have hab' : ∀ q : Plane, q ∈ (D.tile i).carrier → 0 ≤ (q - (D.tile i).pts m) 1 := by
      intro q hq; rw [← hm]; exact habove q hq
    have hse' : ∀ δ : ℝ, 0 < δ → ∃ q : Plane, q ∈ (D.tile i).carrier ∧
        0 < (q - (D.tile i).pts m) 0 ∧
        (q - (D.tile i).pts m) 1 ≤ δ * ((q - (D.tile i).pts m) 0) := by
      intro δ hδ; rw [← hm]; exact hserve δ hδ
    refine ⟨m, hm.symm, ?_⟩
    rcases escape_flank (D.tile i) m hab' hse' with ⟨hy, hx⟩ | ⟨hy, hx⟩
    · exact Or.inl ⟨by rw [hm]; exact hy, by rw [hm]; exact hx⟩
    · exact Or.inr ⟨by rw [hm]; exact hy, by rw [hm]; exact hx⟩
  · exact absurd (serving_has_vertex D i V hne0 hne2pi
      (serving_ne_pi_of_side_edge D i j V A hij habove hnv mj hjseg hAy hAx hthird))
      (by rintro ⟨m, hm⟩; exact hnv ⟨m, hm.symm⟩)

noncomputable def downVec : Plane := Erdos634.CertCoord.mkPt 0 (-1)

theorem downVec_zero : downVec 0 = 0 := by
  simp [downVec, Erdos634.CertCoord.mkPt_zero]

theorem downVec_one : downVec 1 = -1 := by
  simp [downVec, Erdos634.CertCoord.mkPt_one]

theorem norm_downVec : ‖downVec‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, downVec_zero, downVec_one]
  norm_num

theorem exists_tile_below {N : ℕ} (D : Dissection N) (W : Plane)
    (hW : W ∈ interior D.target.carrier) :
    ∃ k : Fin N, W ∈ (D.tile k).carrier ∧
      ∃ q : Plane, q ∈ (D.tile k).carrier ∧ (q - W) 1 < 0 := by
  classical
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior W hW
  set pick : ℕ → Plane := fun n => W + (r / (n + 2)) • downVec with hpickdef
  have hrn : ∀ n : ℕ, 0 < r / (n + 2 : ℝ) := by
    intro n; have : (0:ℝ) < (n : ℝ) + 2 := by positivity
    exact div_pos hr this
  have hsub : ∀ n, pick n - W = (r / (n + 2 : ℝ)) • downVec := by
    intro n; rw [hpickdef]; simp
  have hdist : ∀ n, dist (pick n) W = r / (n + 2 : ℝ) := by
    intro n
    rw [dist_eq_norm, hsub n, norm_smul, norm_downVec, mul_one,
      Real.norm_eq_abs, abs_of_pos (hrn n)]
  have hlt : ∀ n, dist (pick n) W < r := by
    intro n
    rw [hdist n]
    have h2 : (0:ℝ) < (n : ℝ) + 2 := by positivity
    rw [div_lt_iff₀ h2]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hmem : ∀ n, pick n ∈ D.target.carrier := by
    intro n
    exact interior_subset (hball (Metric.mem_ball.mpr (hlt n)))
  choose g hg using fun n => Set.mem_iUnion.mp (show pick n ∈ ⋃ i, (D.tile i).carrier by
    rw [D.covers]; exact hmem n)
  obtain ⟨k, hk⟩ := Finite.exists_infinite_fiber g
  have hinf : (g ⁻¹' {k}).Infinite := Set.infinite_coe_iff.mp hk
  have happ : ∀ ρ : ℝ, 0 < ρ → ∃ q : Plane, q ∈ (D.tile k).carrier ∧ dist q W < ρ := by
    intro ρ hρ
    obtain ⟨M, hM⟩ := exists_nat_gt (r / ρ)
    obtain ⟨n, hn, hnM⟩ := hinf.exists_gt M
    refine ⟨pick n, ?_, ?_⟩
    · have hgn : g n = k := hn
      rw [← hgn]; exact hg n
    · rw [hdist n]
      have h2 : (0:ℝ) < (n : ℝ) + 2 := by positivity
      rw [div_lt_iff₀ h2]
      have hMn : (M : ℝ) < n := by exact_mod_cast hnM
      have hrρ : r / ρ < (n : ℝ) := lt_trans hM hMn
      rw [div_lt_iff₀ hρ] at hrρ
      nlinarith
  refine ⟨k, mem_of_approach _ happ, ?_⟩
  obtain ⟨n, hn⟩ := hinf.nonempty
  refine ⟨pick n, ?_, ?_⟩
  · have hgn : g n = k := hn
    rw [← hgn]; exact hg n
  · rw [hsub n]
    simp only [PiLp.smul_apply, smul_eq_mul, downVec_one]
    have := hrn n; nlinarith

theorem third_tile_of_interior {N : ℕ} (D : Dissection N) (i j : Fin N) (V A : Plane)
    (hAy : (A - V) 1 = 0)
    (habovei : ∀ q : Plane, q ∈ (D.tile i).carrier → 0 ≤ (q - V) 1)
    (habovej : ∀ q : Plane, q ∈ (D.tile j).carrier → 0 ≤ (q - V) 1)
    (hint : ∀ W : Plane, W ∈ openSegment ℝ V A → W ∈ interior D.target.carrier) :
    ∀ W : Plane, W ∈ openSegment ℝ V A →
      W ∈ interior D.target.carrier ∧ ∃ k : Fin N, k ≠ i ∧ k ≠ j ∧ W ∈ (D.tile k).carrier := by
  intro W hW
  refine ⟨hint W hW, ?_⟩
  obtain ⟨k, hWk, q, hqk, hq⟩ := exists_tile_below D W (hint W hW)
  
  have hWy : (W - V) 1 = 0 := by
    obtain ⟨c₁, c₂, hc₁, hc₂, hc, hWeq⟩ := hW
    have : W - V = c₂ • (A - V) := by
      rw [← hWeq, smul_sub, show c₁ = 1 - c₂ by linarith, sub_smul, one_smul]
      abel
    rw [this]; simp only [PiLp.smul_apply, smul_eq_mul, hAy]; ring
  have hqV : (q - V) 1 < 0 := by
    have hsplit : (q - V) 1 = (q - W) 1 + (W - V) 1 := by
      simp only [PiLp.sub_apply]; ring
    rw [hsplit, hWy]; linarith
  refine ⟨k, ?_, ?_, hWk⟩
  · intro hki; rw [hki] at hqk; linarith [habovei q hqk]
  · intro hkj; rw [hkj] at hqk; linarith [habovej q hqk]

theorem route_one_flank_from_configuration {N : ℕ} (D : Dissection N) (i j : Fin N) (V A : Plane)
    (hij : i ≠ j)
    (hne0 : (D.tile i).localAngle V ≠ 0)
    (hne2pi : (D.tile i).localAngle V ≠ 2 * Real.pi)
    (habovei : ∀ q : Plane, q ∈ (D.tile i).carrier → 0 ≤ (q - V) 1)
    (habovej : ∀ q : Plane, q ∈ (D.tile j).carrier → 0 ≤ (q - V) 1)
    (hserve : ∀ δ : ℝ, 0 < δ → ∃ q : Plane, q ∈ (D.tile i).carrier ∧
      0 < (q - V) 0 ∧ (q - V) 1 ≤ δ * ((q - V) 0))
    (mj : Fin 3)
    (hjseg : openSegment ℝ V A
      ⊆ openSegment ℝ ((D.tile j).pts (mj + 1)) ((D.tile j).pts (mj + 2)))
    (hAy : (A - V) 1 = 0) (hAx : (A - V) 0 < 0)
    (hVint : V ∈ interior D.target.carrier) (hAcar : A ∈ D.target.carrier) :
    ∃ m : Fin 3, (D.tile i).pts m = V ∧
      ((((D.tile i).pts (m + 1) - V) 1 = 0 ∧ 0 < ((D.tile i).pts (m + 1) - V) 0) ∨
       (((D.tile i).pts (m + 2) - V) 1 = 0 ∧ 0 < ((D.tile i).pts (m + 2) - V) 0)) := by
  
  
  
  have hint : ∀ W : Plane, W ∈ openSegment ℝ V A → W ∈ interior D.target.carrier :=
    fun W hW => D.target.convex.openSegment_interior_self_subset_interior hVint hAcar hW
  exact route_one_flank_no_straight D i j V A hij hne0 hne2pi habovei hserve mj hjseg hAy hAx
    (third_tile_of_interior D i j V A hAy habovei habovej hint)

end Erdos634.RouteOne
end PackMod_28_02

