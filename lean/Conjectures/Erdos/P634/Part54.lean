import Conjectures.Erdos.P634.Part07
import Conjectures.Erdos.P634.Part08
import Conjectures.Erdos.P634.Part09
import Conjectures.Erdos.P634.Part13
import Conjectures.Erdos.P634.Part14
import Conjectures.Erdos.P634.Part17
import Conjectures.Erdos.P634.Part19
import Conjectures.Erdos.P634.Part20
import Conjectures.Erdos.P634.Part22
import Conjectures.Erdos.P634.Part23
import Conjectures.Erdos.P634.Part31
import Conjectures.Erdos.P634.Part32
import Conjectures.Erdos.P634.Part35
import Conjectures.Erdos.P634.Part37
import Conjectures.Erdos.P634.Part42
import Conjectures.Erdos.P634.Part43
import Conjectures.Erdos.P634.Part44
import Conjectures.Erdos.P634.Part45
import Conjectures.Erdos.P634.Part47
import Conjectures.Erdos.P634.Part49
import Conjectures.Erdos.P634.Part53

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

section PackMod_54_01
namespace Erdos634.Draft.RowWallReal

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.HalfTurnR3R4
open Erdos634.Draft.HalfTurnR3R4Glue Erdos634.Draft.CornerAdjacency
open Erdos634.Draft.HalfTurnR3R4Order Erdos634.Draft.MirrorStripR2Real
open Erdos634.Draft.HalfTurnR4Real

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ}
variable (F : HFrame D e f α β γ)

set_option maxHeartbeats 2000000 in

theorem ad_first (L : LFrame F) (L' : ℕ)
    (hXint : Q2 F 0 ((L' : ℝ) + 1) ∈ interior D.target.carrier)
    (hall : ∀ ε ∈ adChain F ((L' + 1 : ℕ) : ℝ), ∀ ℓ : ℝ, 0 < ℓ →
      EdgeIs D ε (Q2 F 0 ((L' : ℝ) + 1))
        (Q2 F (ℓ / ((e : ℝ) * f)) ((L' : ℝ) + 1 - ℓ / ((e : ℝ) * f))) →
      ℓ = (e : ℝ) * f)
    (hT : Present D (T2c F 0 L')) (hU : Present D (Up F L' 0)) :
    Present D (Kc F 0 L') ∨ Present D (Nq F (L' + 1)) := by
  classical
  have FC := L.FC
  obtain ⟨ha0, hb0, hc0, hbc, hac⟩ := consts F
  obtain ⟨hab, hac', hbc'⟩ := sides_distinct F.hco F.he (by have := F.hef; omega)
  obtain ⟨hcb0, hcb1⟩ := cb_pos F
  obtain ⟨hbr0, -, hbrcb⟩ := bcr_facts F
  have hK := K_ne F FC
  have hK2 := mul_self_pos.mpr hK
  obtain ⟨iG, hrG⟩ := hT
  obtain ⟨iU, hrU⟩ := hU
  have hX0 : Q2 F 0 ((L' : ℝ) + 1) = Lam F ((L' : ℝ) + 1) 0 := by simp [Q2]
  have gG : (D.tile iG).localAngle (Q2 F 0 ((L' : ℝ) + 1)) = γ := by
    have := (U_angles F FC hrG).2.2; simp only [Nat.cast_zero] at this; exact this
  have gU : (D.tile iU).localAngle (Q2 F 0 ((L' : ℝ) + 1)) = γ := by
    rw [hX0]; have := (Up_angles F hrU).2.1; simp only [Nat.cast_zero] at this; exact this
  have rG : Set.range (D.tile iG).pts = {Q2 F 0 ((L' : ℝ) + 1), Q2 F 1 (L' : ℝ), Q2 F 0 (L' : ℝ)} := by
    rw [hrG, U_eq F FC]; simp only [Nat.cast_zero, zero_add]
    ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  have hGU : iG ≠ iU := by
    intro h
    have h1 : Q2 F 1 (L' : ℝ) ∈ Set.range (D.tile iU).pts := by rw [← h, rG]; exact mem3_2
    rw [hrU] at h1
    simp only [Up, Nat.cast_zero, zero_add] at h1
    have : Q2 F 1 (L' : ℝ) = Lam F (1 * (1 + cb e f) + L') (-1) := rfl
    rw [this] at h1
    exact not_mem3 F FC (Or.inr (by norm_num)) (Or.inr (by norm_num)) (Or.inr (by norm_num)) h1
  have hns := count_gg F hXint hGU gG gU
  obtain ⟨mG, hmG, hflG⟩ := flank_of_range rG
  rw [Q2_sub_eq F (p := cb e f) (q := -1) (by ring) (by ring),
    Q2_sub_eq F (p := -1) (q := 0) (by ring) (by ring)] at hflG
  obtain ⟨z, hzG, hXz, hcz⟩ := flank_neighbour_dissection D.toDissection hXint hmG hflG
  obtain ⟨E1, E2⟩ := interior_card_eqs D F.hAng F.hM.hα' F.hM.hβ' F.hM.hγ' hXint
  rcases hcz with ⟨mz, hmz, U, W, hUW, S, hS, hU0, hside⟩ | ⟨m', -, hmpos, -, -⟩
  swap
  · exfalso
    have hznv : ∀ q, (D.tile z).pts q ≠ Q2 F 0 ((L' : ℝ) + 1) := fun q hq =>
      NearBaseVertex.vertex_not_edge _ q hq m' hmpos
    rcases localAngle_mem_pi_of_mem (D.tile z) hXz hznv with h | h
    · exact (hns z).2 h
    · exact (hns z).1 h
  have hU0n : ‖vec F (cb e f) (-1)‖ = (e : ℝ) * f := norm_VP F
  have hUne : U ≠ 0 := by
    intro h; rw [h, smul_zero] at hU0; rw [hU0, norm_zero] at hU0n; linarith
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℝ, ‖U‖ = ℓ := ⟨_, rfl⟩
  have hℓ : 0 < ℓ := hℓdef ▸ norm_pos_iff.mpr hUne
  have hUe : U = (ℓ / ((e : ℝ) * f)) • vec F (cb e f) (-1) := flank_eq hS hU0 hℓdef hU0n ha0
  have hadU : adF F U = 0 := by
    have h1 := congrArg (adF F) hU0
    rw [map_smul, adF_vec F FC, smul_eq_mul] at h1
    have h2 : S * adF F U = 0 := by rw [← h1]; ring
    rcases mul_eq_zero.mp h2 with h | h
    · linarith
    · exact h
  have hadW : 0 < adF F W := by
    have hW := vec_coords F FC W
    rw [hW, cross_vec, cross_vec] at hside
    rw [hW, adF_vec F FC]
    by_contra! h
    linarith only [hside, mul_nonpos_of_nonpos_of_nonneg h hK2.le]
  have hXad : adF F (Q2 F 0 ((L' : ℝ) + 1)) = adF F F.A + ((L' + 1 : ℕ) : ℝ) := by
    rw [adF_Q2 F FC]; push_cast; ring
  have hall3 : ∀ k, adF F F.A + ((L' + 1 : ℕ) : ℝ) ≤ adF F ((D.tile z).pts k) := by
    intro k
    have hk : (D.tile z).pts k ∈ Set.range (D.tile z).pts := ⟨k, rfl⟩
    rw [ApexPlacement.range_of_flank hmz hUW] at hk
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with h | h | h <;> rw [h]
    · rw [hXad]
    · rw [map_add, hXad, hadU, add_zero]
    · rw [map_add, hXad]; linarith
  obtain ⟨idx, hidx, hE⟩ : ∃ idx : Fin 3, (z, idx) ∈ adChain F ((L' + 1 : ℕ) : ℝ) ∧
      EdgeIs D (z, idx) (Q2 F 0 ((L' : ℝ) + 1)) (Q2 F 0 ((L' : ℝ) + 1) + U) := by
    rcases hUW with ⟨h1, -⟩ | ⟨h1, -⟩
    · have e1 : (D.tile z).pts (mz + 1) = Q2 F 0 ((L' : ℝ) + 1) + U := by rw [h1]; abel
      refine ⟨mz, mem_adChain F (by rw [hmz, hXad]) (by rw [e1, map_add, hXad, hadU, add_zero])
        hall3, ?_⟩
      simp only [EdgeIs]; rw [hmz, e1]
    · have e1 : (D.tile z).pts (mz + 2) = Q2 F 0 ((L' : ℝ) + 1) + U := by rw [h1]; abel
      have e2 : (D.tile z).pts (mz + 2 + 1) = Q2 F 0 ((L' : ℝ) + 1) := by
        rw [fin3_add_two_add_one]; exact hmz
      refine ⟨mz + 2, mem_adChain F (by rw [e1, map_add, hXad, hadU, add_zero])
        (by rw [e2, hXad]) hall3, ?_⟩
      simp only [EdgeIs]; rw [e1, e2, Set.pair_comm]
  have hUq : Q2 F 0 ((L' : ℝ) + 1) + U
      = Q2 F (ℓ / ((e : ℝ) * f)) ((L' : ℝ) + 1 - ℓ / ((e : ℝ) * f)) := by
    rw [hUe, vec_smul, Q2_add_eq F (di := ℓ / ((e : ℝ) * f)) (dt := -(ℓ / ((e : ℝ) * f)))
      (by ring) (by ring)]
    congr 1 <;> try ring
  rw [hUq] at hE
  have hla := hall (z, idx) hidx ℓ hℓ hE
  have hU1 : U = vec F (cb e f) (-1) := by rw [hUe, hla, div_self ha0.ne', one_smul]
  have hang := localAngle_at_own_vertex_mem D α β γ F.hM.hα' F.hM.hβ' F.hM.hγ' z mz
  rw [hmz] at hang
  have e1 : Q2 F 0 ((L' : ℝ) + 1) + vec F (cb e f) (-1) = Q2 F 1 (L' : ℝ) := by
    rw [Q2_add_eq F (di := 1) (dt := -1) (by ring) (by ring)]; congr 1 <;> ring
  rcases hang with hz | hz | hz
  · exfalso
    obtain ⟨hn, -⟩ := (corner_dataH F hmz hUW).2 hz
    rcases hn with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [hℓdef, hla] at h1; exact hab h1
    · rw [hℓdef, hla] at h1; exact hac' h1
  · 
    left
    obtain ⟨hn, hopp⟩ := (corner_dataH F hmz hUW).1 hz
    have hWc : ‖W‖ = (f : ℝ) ^ 2 := by
      rcases hn with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact h2
      · rw [hℓdef, hla] at h1; exact absurd h1 hac'
    have hs2 : cross (vec F (cb e f) (-1)) (vec F (1 + cb e f) (-1)) *
        cross (vec F (cb e f) (-1)) (vec F (-1) 0) < 0 := by
      rw [cross_vec, cross_vec]; linarith only [hK2]
    have hr := ident hmz hUW hU1 (by intro h; rw [h, norm_zero] at hU0n; linarith)
      (by have := side_of_across hS hU0 hside hs2; rwa [hU1] at this)
      (by rw [hWc, norm_V])
      (by rw [hopp, dist_add_vec, show cb e f - (1 + cb e f) = -1 by ring,
        show (-1 : ℝ) - (-1) = 0 by ring, norm_vec_m10])
    have e2 : Q2 F 0 ((L' : ℝ) + 1) + vec F (1 + cb e f) (-1) = Q2 F 1 ((L' : ℝ) + 1) := by
      rw [Q2_add_eq F (di := 1) (dt := 0) (by ring) (by ring)]; congr 1 <;> ring
    refine ⟨z, ?_⟩
    rw [hr, e1, e2, D_eq F FC]; simp only [Nat.cast_zero, zero_add]
    ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  · 
    right
    obtain ⟨hn, hopp⟩ := corner_dataG F hmz hUW hz
    have hWb : ‖W‖ = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
      rcases hn with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact h2
      · rw [hℓdef, hla] at h1; exact absurd h1 hab
    have hs2 : cross (vec F (cb e f) (-1)) (vec F 0 (bcr e f)) *
        cross (vec F (cb e f) (-1)) (vec F (-1) 0) < 0 := by
      rw [cross_vec, cross_vec]
      have : cb e f * bcr e f = 1 := by rw [mul_comm]; exact hbrcb
      simp only [mul_zero, sub_zero, neg_one_mul, sub_neg_eq_add, zero_add, this, one_mul, mul_neg, neg_mul, neg_lt_zero] <;> linarith only [hK2]
    have hr := ident hmz hUW hU1 (by intro h; rw [h, norm_zero] at hU0n; linarith)
      (by have := side_of_across hS hU0 hside hs2; rwa [hU1] at this)
      (by rw [hWb, norm_vec_0q F hbr0.le, bcr, div_mul_cancel₀ _ hc0.ne'])
      (by rw [hopp, dist_add_vec, sub_zero, show (-1 : ℝ) - bcr e f = -1 - bcr e f by ring]
          exact (norm_MN F).symm)
    have e3 : Q2 F 0 ((L' : ℝ) + 1) + vec F 0 (bcr e f) = Lam F ((L' : ℝ) + 1) (bcr e f) := by
      rw [hX0]; apply Lam_add_eq F <;> ring
    have e1' : Q2 F 1 (L' : ℝ) = Lam F ((L' : ℝ) + 1 + cb e f) (-1) := by
      simp only [Q2]; congr 1; ring
    refine ⟨z, ?_⟩
    rw [hr, e1, e3, e1', hX0, Nq_eq F FC]; push_cast
    rw [show ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 = bcr e f from rfl]
    ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]

set_option maxHeartbeats 2000000 in

theorem corner_fills (L : LFrame F) (L' : ℕ)
    (hXint : Q2 F 0 ((L' : ℝ) + 1) ∈ interior D.target.carrier)
    (hT : Present D (T2c F 0 L')) (hU : Present D (Up F L' 0))
    (hK : Present D (Kc F 0 L')) (hZ : Present D (Dn F L' 0)) :
    (Present D (T2c F 0 (L' + 1)) ∨ Present D (Sw F 0 ((L' : ℝ) + 1))) ∧
      (Present D (Up F (L' + 1) 0) ∨ Present D (Xs F ((L' : ℝ) + 1) 0)) := by
  classical
  have FC := L.FC
  obtain ⟨hcb0, hcb1⟩ := cb_pos F
  have hX0 : Q2 F 0 ((L' : ℝ) + 1) = Lam F ((L' : ℝ) + 1) 0 := by simp [Q2]
  obtain ⟨iT, hrT⟩ := hT
  obtain ⟨iU, hrU⟩ := hU
  obtain ⟨iK, hrK⟩ := hK
  obtain ⟨iZ, hrZ⟩ := hZ
  have gT : (D.tile iT).localAngle (Q2 F 0 ((L' : ℝ) + 1)) = γ := by
    have := (U_angles F FC hrT).2.2; simp only [Nat.cast_zero] at this; exact this
  have gU : (D.tile iU).localAngle (Q2 F 0 ((L' : ℝ) + 1)) = γ := by
    rw [hX0]; have := (Up_angles F hrU).2.1; simp only [Nat.cast_zero] at this; exact this
  have gK : (D.tile iK).localAngle (Q2 F 0 ((L' : ℝ) + 1)) = β := by
    have := (D_angles F FC hrK).2.1; simp only [Nat.cast_zero] at this; exact this
  have gZ : (D.tile iZ).localAngle (Q2 F 0 ((L' : ℝ) + 1)) = β := by
    rw [hX0]; have := (Dn_angles F hrZ).1; simp only [Nat.cast_zero] at this; exact this
  
  have qA : Lam F (L' : ℝ) 0 = Q2 F 0 (L' : ℝ) := by simp [Q2]
  have qB : Lam F (L' : ℝ) 1 = Q2 F (-1) ((L' : ℝ) + 1 + cb e f) := by simp only [Q2]; congr 1 <;> ring
  have qC : Lam F ((L' : ℝ) + 1) 1 = Q2 F (-1) ((L' : ℝ) + 1 + 1 + cb e f) := by
    simp only [Q2]; congr 1 <;> ring
  have rT : Set.range (D.tile iT).pts = {Q2 F 0 ((L' : ℝ) + 1), Q2 F 0 (L' : ℝ), Q2 F 1 (L' : ℝ)} := by
    rw [hrT, U_eq F FC]; simp only [Nat.cast_zero, zero_add]
    ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  have rU : Set.range (D.tile iU).pts = {Q2 F 0 ((L' : ℝ) + 1), Q2 F 0 (L' : ℝ),
      Q2 F (-1) ((L' : ℝ) + 1 + cb e f)} := by
    rw [hrU]; simp only [Up, Nat.cast_zero, zero_add]
    rw [qA, qB, hX0]
    ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  have rK : Set.range (D.tile iK).pts = {Q2 F 0 ((L' : ℝ) + 1), Q2 F 1 ((L' : ℝ) + 1),
      Q2 F 1 (L' : ℝ)} := by
    rw [hrK, D_eq F FC]; simp only [Nat.cast_zero, zero_add]
    ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  have rZ : Set.range (D.tile iZ).pts = {Q2 F 0 ((L' : ℝ) + 1),
      Q2 F (-1) ((L' : ℝ) + 1 + 1 + cb e f), Q2 F (-1) ((L' : ℝ) + 1 + cb e f)} := by
    rw [hrZ]; simp only [Dn, Nat.cast_zero, zero_add]
    rw [qB, qC, hX0]
    ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  have hTU : iT ≠ iU := ne_of_range rT rU (p := Q2 F 1 (L' : ℝ)) mem3_3 (by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨Q2_ne F FC (Or.inl (by norm_num)), Q2_ne F FC (Or.inl (by norm_num)),
      Q2_ne F FC (Or.inl (by norm_num))⟩)
  have hKZ : iK ≠ iZ := ne_of_range rK rZ (p := Q2 F 1 (L' : ℝ)) mem3_3 (by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨Q2_ne F FC (Or.inl (by norm_num)), Q2_ne F FC (Or.inl (by norm_num)),
      Q2_ne F FC (Or.inl (by norm_num))⟩)
  obtain ⟨E1, E2⟩ := interior_card_eqs D F.hAng F.hM.hα' F.hM.hβ' F.hM.hγ' hXint
  have cG := card_two hTU gT gU
  have cB := card_two hKZ gK gZ
  have hstr : ∀ z : Fin N, (D.tile z).localAngle (Q2 F 0 ((L' : ℝ) + 1)) = Real.pi ∨
      (D.tile z).localAngle (Q2 F 0 ((L' : ℝ) + 1)) = 2 * Real.pi → False := by
    intro z h
    rcases h with h | h <;> (have := card_one h; omega)
  
  have part2 : Present D (T2c F 0 (L' + 1)) ∨ Present D (Sw F 0 ((L' : ℝ) + 1)) := by
    obtain ⟨mK, hmK, hflK⟩ := flank_of_range rK
    rw [Q2_sub_eq F (p := 1 + cb e f) (q := -1) (by ring) (by ring),
      Q2_sub_eq F (p := cb e f) (q := -1) (by ring) (by ring)] at hflK
    obtain ⟨z, hzK, hXz, hcz⟩ := flank_neighbour_dissection D.toDissection hXint hmK hflK
    rcases hcz with ⟨mz, hmz, U, W, hUW, S, hS, hU0, hside⟩ | ⟨m', -, hmpos, -, -⟩
    swap
    · exfalso
      have hznv : ∀ q, (D.tile z).pts q ≠ Q2 F 0 ((L' : ℝ) + 1) := fun q hq =>
        NearBaseVertex.vertex_not_edge _ q hq m' hmpos
      rcases localAngle_mem_pi_of_mem (D.tile z) hXz hznv with h | h
      · exact hstr z (Or.inr h)
      · exact hstr z (Or.inl h)
    have hang := localAngle_at_own_vertex_mem D α β γ F.hM.hα' F.hM.hβ' F.hM.hγ' z mz
    rw [hmz] at hang
    rcases hang with hz | hz | hz
    · rcases alpha_at_R2 F FC hmz hUW hS hU0 hside hz with h | h
      · left; refine ⟨z, ?_⟩; rw [h, U_eq F FC]; push_cast; ring_nf
      · right; exact ⟨z, h⟩
    · exfalso
      rcases mem_of_card_two hKZ gK gZ (by omega) hz with rfl | rfl
      · exact hzK rfl
      · exact ne_of_flank_Q2 F FC hmz hUW hS hU0 rZ (d1 := 0) (e1 := 1) (d2 := -1) (e2 := 1)
          (by ring) (by ring) (by ring) (by ring)
          (fun S' hS' h1 h2 => by linarith) (fun S' hS' h1 h2 => by linarith) rfl
    · exfalso
      rcases mem_of_card_two hTU gT gU (by omega) hz with rfl | rfl
      · exact ne_of_flank_Q2 F FC hmz hUW hS hU0 rT (d1 := -1) (e1 := 0) (d2 := cb e f) (e2 := -1)
          (by ring) (by ring) (by ring) (by ring)
          (fun S' hS' h1 h2 => by linarith)
          (fun S' hS' h1 h2 => by
            have : S' = 1 := by linarith
            subst this; linarith) rfl
      · exact ne_of_flank_Q2 F FC hmz hUW hS hU0 rU (d1 := -1) (e1 := 0) (d2 := -1) (e2 := 1)
          (by ring) (by ring) (by ring) (by ring)
          (fun S' hS' h1 h2 => by linarith) (fun S' hS' h1 h2 => by linarith) rfl
  
  have part3 : Present D (Up F (L' + 1) 0) ∨ Present D (Xs F ((L' : ℝ) + 1) 0) := by
    have rZ' : Set.range (D.tile iZ).pts = {Lam F ((L' : ℝ) + 1) 0, Lam F ((L' : ℝ) + 1) 1,
        Lam F (L' : ℝ) 1} := by
      rw [hrZ]; simp only [Dn, Nat.cast_zero, zero_add]
      ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
    obtain ⟨mZ, hmZ, hflZ⟩ := flank_of_range rZ'
    rw [Lam_sub_eq F (by ring : ((L' : ℝ) + 1) - ((L' : ℝ) + 1) = 0) (by ring : (1 : ℝ) - 0 = 1),
      Lam_sub_eq F (by ring : (L' : ℝ) - ((L' : ℝ) + 1) = -1) (by ring : (1 : ℝ) - 0 = 1)] at hflZ
    rw [← hX0] at hmZ hflZ
    obtain ⟨z, hzZ, hXz, hcz⟩ := flank_neighbour_dissection D.toDissection hXint hmZ hflZ
    rcases hcz with ⟨mz, hmz, U, W, hUW, S, hS, hU0, hside⟩ | ⟨m', -, hmpos, -, -⟩
    swap
    · exfalso
      have hznv : ∀ q, (D.tile z).pts q ≠ Q2 F 0 ((L' : ℝ) + 1) := fun q hq =>
        NearBaseVertex.vertex_not_edge _ q hq m' hmpos
      rcases localAngle_mem_pi_of_mem (D.tile z) hXz hznv with h | h
      · exact hstr z (Or.inr h)
      · exact hstr z (Or.inl h)
    have hang := localAngle_at_own_vertex_mem D α β γ F.hM.hα' F.hM.hβ' F.hM.hγ' z mz
    rw [hmz] at hang
    rcases hang with hz | hz | hz
    · rw [hX0] at hmz hUW hz
      rcases alpha_at_v F FC hmz hUW hS hU0 hside hz with h | h
      · left; refine ⟨z, ?_⟩; rw [h]; simp only [Up, Nat.cast_add, Nat.cast_one, Nat.cast_zero]
      · right; exact ⟨z, h⟩
    · exfalso
      rcases mem_of_card_two hKZ gK gZ (by omega) hz with rfl | rfl
      · have hq : vec F 0 1 = S • U := hU0
        exact ne_of_flank_Q2 F FC hmz hUW hS hq rK (d1 := 1 + cb e f) (e1 := -1) (d2 := cb e f)
          (e2 := -1) (by ring) (by ring) (by ring) (by ring)
          (fun S' hS' h1 h2 => by linarith) (fun S' hS' h1 h2 => by linarith) rfl
      · exact hzZ rfl
    · exfalso
      rcases mem_of_card_two hTU gT gU (by omega) hz with rfl | rfl
      · exact ne_of_flank_Q2 F FC hmz hUW hS hU0 rT (d1 := -1) (e1 := 0) (d2 := cb e f) (e2 := -1)
          (by ring) (by ring) (by ring) (by ring)
          (fun S' hS' h1 h2 => by linarith) (fun S' hS' h1 h2 => by linarith) rfl
      · exact ne_of_flank_Q2 F FC hmz hUW hS hU0 rU (d1 := -1) (e1 := 0) (d2 := -1) (e2 := 1)
          (by ring) (by ring) (by ring) (by ring)
          (fun S' hS' h1 h2 => by linarith) (fun S' hS' h1 h2 => by linarith) rfl
  exact ⟨part2, part3⟩

structure L3S (F : HFrame D e f α β γ) (k' L : ℕ) : Prop where
  hB : Present D (Sw F ((k' : ℝ) + 1) 0)
  band2 : ∀ i t, i ≤ k' → i + t + 1 ≤ L → Present D (T2c F i t)
  bandK : ∀ i t, i ≤ k' → i + t + 2 ≤ L → Present D (Kc F i t)
  up3 : ∀ i t, i + t + 1 ≤ L → Present D (Up F i t)
  dn3 : ∀ i t, i + t + 2 ≤ L → Present D (Dn F i t)

theorem lp_ns (L : LFrame F) (L' : ℕ)
    (hXint : Q2 F 0 ((L' : ℝ) + 1) ∈ interior D.target.carrier)
    (hT : Present D (T2c F 0 L')) (hU : Present D (Up F L' 0)) :
    ∀ z, (D.tile z).localAngle (Q2 F 0 ((L' : ℝ) + 1)) ≠ Real.pi ∧
      (D.tile z).localAngle (Q2 F 0 ((L' : ℝ) + 1)) ≠ 2 * Real.pi := by
  have FC := L.FC
  obtain ⟨iG, hrG⟩ := hT
  obtain ⟨iU, hrU⟩ := hU
  have hX0 : Q2 F 0 ((L' : ℝ) + 1) = Lam F ((L' : ℝ) + 1) 0 := by simp [Q2]
  have gG : (D.tile iG).localAngle (Q2 F 0 ((L' : ℝ) + 1)) = γ := by
    have := (U_angles F FC hrG).2.2; simp only [Nat.cast_zero] at this; exact this
  have gU : (D.tile iU).localAngle (Q2 F 0 ((L' : ℝ) + 1)) = γ := by
    rw [hX0]; have := (Up_angles F hrU).2.1; simp only [Nat.cast_zero] at this; exact this
  have hGU : iG ≠ iU := by
    intro h
    have h1 : Q2 F 1 (L' : ℝ) ∈ Set.range (D.tile iU).pts := by
      rw [← h, hrG, U_eq F FC]; simp only [Nat.cast_zero, zero_add]; exact mem3_2
    rw [hrU] at h1
    simp only [Up, Nat.cast_zero, zero_add] at h1
    have : Q2 F 1 (L' : ℝ) = Lam F (1 * (1 + cb e f) + L') (-1) := rfl
    rw [this] at h1
    exact not_mem3 F FC (Or.inr (by norm_num)) (Or.inr (by norm_num)) (Or.inr (by norm_num)) h1
  exact count_gg F hXint hGU gG gU

set_option maxHeartbeats 4000000 in

theorem l3m_band (L : LFrame F) (k' L' : ℕ) (hkL : k' + 1 ≤ L') (hS : L3S F k' (L' + 1)) :
    ∀ i t, i ≤ k' → i + t = L' → Present D (Kc F i t) := by
  classical
  have FC := L.FC
  obtain ⟨hcb0, hcb1⟩ := cb_pos F
  obtain ⟨w0, hw0⟩ : ∃ w0, L' = k' + 1 + w0 := ⟨L' - (k' + 1), by omega⟩
  have hL'R : (L' : ℝ) = (k' : ℝ) + 1 + w0 := by rw [hw0]; push_cast; ring
  have hDW := hS.bandK k' w0 le_rfl (by omega)
  have hWint := D_vertex_int F L hDW
  have hWle := Q2_le F FC (interior_subset hWint)
  have hWne := O2 F (k' + 1) (w0 + 1) (by omega)
  push_cast at hWne
  have hWlt : ((w0 : ℝ) + 1) + ((k' : ℝ) + 1) * cb e f < f := lt_of_le_of_ne hWle hWne
  have hXint : Q2 F 0 ((L' : ℝ) + 1) ∈ interior D.target.carrier := by
    apply Q2_interior F FC le_rfl (by positivity) (by positivity)
    rw [zero_mul, add_zero]; nlinarith
  
  have hMW : MStr F ((k' : ℝ) + 1) (Q2 F ((k' : ℝ) + 1) ((w0 : ℝ) + 1)) := by
    have h := r_str F L k' (w0 + 1) (by omega) (by
        have : ((w0 + 1 : ℕ) : ℝ) < f := by push_cast; nlinarith
        have : w0 + 1 < f := by exact_mod_cast this
        omega)
      (by push_cast; exact hWlt)
      (fun s hs => hS.bandK k' s le_rfl (by omega))
      (by obtain ⟨ε, hε, hE⟩ := seedB_of_Sw F FC _ _ hS.hB
          rw [zero_add] at hE; exact ⟨ε, hε, hE⟩)
    push_cast at h; exact h
  obtain ⟨iW, hrW⟩ := hDW
  have gW := (D_angles F FC hrW).2.2
  have hWf : ¬ AStr F ((L' + 1 : ℕ) : ℝ) (Q2 F ((k' : ℝ) + 1) ((w0 : ℝ) + 1)) := fun h =>
    no_two_straight F hWint hMW h (ind_rho_ad F FC) gW
  have hns := lp_ns F L L' hXint (hS.band2 0 L' (by omega) (by omega)) (hS.up3 L' 0 (by omega))
  have hYf : ¬ AStr F ((L' + 1 : ℕ) : ℝ) (Q2 F 0 ((L' : ℝ) + 1)) := by
    rintro ⟨ε, -, hx⟩
    rcases straight_count hx with h | h
    · exact (hns _).2 h
    · exact (hns _).1 h
  
  have hseg : ∀ s : ℝ, 0 ≤ s → s ≤ ((k' + 1 : ℕ) : ℝ) →
      Q2 F (((0 : ℕ) : ℝ) + s) (((L' + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) - s)
        ∈ interior D.target.carrier := by
    intro s hs0 hs1
    push_cast at hs1 ⊢
    apply Q2_interior F FC (by linarith) (by linarith) (by linarith)
    have h1 : s * (cb e f - 1) ≤ ((k' : ℝ) + 1) * (cb e f - 1) :=
      mul_le_mul_of_nonneg_right hs1 (by linarith)
    nlinarith
  have hfar := far_word F L (L' + 1) 0 (k' + 1) (by omega) (by
      have : ((k' + 1 : ℕ) : ℝ) < f := by push_cast; nlinarith
      have : k' + 1 < f := by exact_mod_cast this
      omega) (by omega)
    (fun s hs0 hs1 => hseg s hs0.le hs1.le)
    (fun i t hi1 hi2 hit => hS.band2 i t (by omega) (by omega))
    (by
      have : Q2 F ((0 : ℕ) : ℝ) (((L' + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) = Q2 F 0 ((L' : ℝ) + 1) := by
        push_cast; congr 1 <;> ring
      rw [this]; exact hYf)
    (by
      have : Q2 F (((0 : ℕ) : ℝ) + ((k' + 1 : ℕ) : ℝ))
          (((L' + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) - ((k' + 1 : ℕ) : ℝ))
          = Q2 F ((k' : ℝ) + 1) ((w0 : ℝ) + 1) := by
        push_cast; congr 1 <;> linarith
      rw [this]; exact hWf)
  
  have hcol : ∀ j < L' + 1, Present D (Col F j) := fun j hj => by
    rw [Col_T2c]; exact hS.band2 0 j (by omega) (by omega)
  have hK0 : Present D (Kc F 0 L') := by
    rcases ad_first F L L' hXint (fun ε hε ℓ hℓ hE => hfar ε hε 0 ℓ hℓ le_rfl (by positivity) (by
        have e1 : Q2 F (((0 : ℕ) : ℝ) + 0) (((L' + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) - 0)
            = Q2 F 0 ((L' : ℝ) + 1) := by push_cast; congr 1 <;> ring
        have e2 : Q2 F (((0 : ℕ) : ℝ) + 0 + ℓ / ((e : ℝ) * f))
            (((L' + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) - 0 - ℓ / ((e : ℝ) * f))
            = Q2 F (ℓ / ((e : ℝ) * f)) ((L' : ℝ) + 1 - ℓ / ((e : ℝ) * f)) := by
          push_cast; congr 1 <;> ring
        rw [e1, e2]; exact hE))
      (hS.band2 0 L' (by omega) (by omega)) (hS.up3 L' 0 (by omega)) with h | h
    · exact h
    · exact absurd h (fun hN => pka_frame F L (L' + 1) (by omega) (by
        have : ((L' + 1 : ℕ) : ℝ) < f := by push_cast; nlinarith
        have : L' + 1 < f := by exact_mod_cast this
        omega) hcol hN)
  
  have key : ∀ n, ∀ i t, i = n → i ≤ k' → i + t = L' → Present D (Kc F i t) := by
    intro n
    induction n with
    | zero =>
      intro i t hi _ hit
      subst hi
      have : t = L' := by omega
      subst this; exact hK0
    | succ n ih =>
      intro i t hi hik hit
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨n, hi⟩
      have hitR : (i' : ℝ) + 1 + t = L' := by exact_mod_cast (show i' + 1 + t = L' by omega)
      have hXi : Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1) ∈ interior D.target.carrier := by
        have h := hseg ((i' : ℝ) + 1) (by positivity) (by
          have : ((i' + 1 : ℕ) : ℝ) ≤ ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i' + 1 ≤ k' + 1)
          push_cast at this ⊢; linarith)
        have e : Q2 F (((0 : ℕ) : ℝ) + ((i' : ℝ) + 1)) (((L' + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) - ((i' : ℝ) + 1))
            = Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1) := by push_cast; congr 1 <;> linarith
        rw [e] at h; exact h
      have hq : (i' : ℝ) + 1 < ((k' + 1 : ℕ) : ℝ) := by
        have : ((i' + 1 : ℕ) : ℝ) < ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : i' + 1 < k' + 1)
        push_cast at this ⊢; linarith
      refine junction F L (L' + 1) i' t (by omega) hXi (fun ε hε ℓ hℓ hE => hfar ε hε ((i' : ℝ) + 1) ℓ hℓ
          (by positivity) hq ?_) (hS.band2 (i' + 1) t hik (by omega))
        (hS.bandK i' t (by omega) (by omega)) (Or.inr (ih i' (t + 1) (by omega) (by omega) (by omega)))
      have e1 : Q2 F (((0 : ℕ) : ℝ) + ((i' : ℝ) + 1)) (((L' + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) - ((i' : ℝ) + 1))
          = Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1) := by push_cast; congr 1 <;> linarith
      have e2 : Q2 F (((0 : ℕ) : ℝ) + ((i' : ℝ) + 1) + ℓ / ((e : ℝ) * f))
          (((L' + 1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ) - ((i' : ℝ) + 1) - ℓ / ((e : ℝ) * f))
          = Q2 F ((i' : ℝ) + 1 + ℓ / ((e : ℝ) * f)) ((t : ℝ) + 1 - ℓ / ((e : ℝ) * f)) := by
        push_cast; congr 1 <;> linarith
      rw [e1, e2]; exact hE
  intro i t hi hit
  exact key i i t rfl hi hit

theorem l3m_terminal (L : LFrame F) (k' L' : ℕ) (hkL : k' + 1 ≤ L') (hS : L3S F k' (L' + 1))
    (hexit : (f : ℝ) < ((L' : ℝ) - k' + 1) + ((k' : ℝ) + 1) * cb e f) : False := by
  have FC := L.FC
  obtain ⟨w0, hw0⟩ : ∃ w0, L' = k' + 1 + w0 := ⟨L' - (k' + 1), by omega⟩
  have hK := l3m_band F L k' L' hkL hS k' (w0 + 1) le_rfl (by omega)
  have hm : Q2 F ((k' : ℝ) + 1) ((w0 : ℝ) + 1 + 1) ∈ D.target.carrier := by
    apply mem_of_present hK; rw [D_eq F FC]; push_cast; exact mem3_3
  have hle := Q2_le F FC hm
  have : (L' : ℝ) = k' + 1 + w0 := by rw [hw0]; push_cast; ring
  linarith

set_option maxHeartbeats 4000000 in

theorem l3m_step (L : LFrame F) (k' L' : ℕ) (hkL : k' + 1 ≤ L') (hLf : L' + 3 ≤ f)
    (hS : L3S F k' (L' + 1)) : L3S F k' (L' + 2) := by
  classical
  have FC := L.FC
  obtain ⟨-, hb0, hc0, -, -⟩ := consts F
  obtain ⟨hcb0, hcb1⟩ := cb_pos F
  have hbc : (0 : ℝ) < ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 := by positivity
  have hKb := l3m_band F L k' L' hkL hS
  have hcol : ∀ j < L' + 1, Present D (Col F j) := fun j hj => by
    rw [Col_T2c]; exact hS.band2 0 j (by omega) (by omega)
  
  have hseedB : ∃ ε ∈ rsChain F (((k' + 1 : ℕ) : ℝ)),
      EdgeIs D ε (Q2 F ((k' + 1 : ℕ) : ℝ) 0) (Q2 F ((k' + 1 : ℕ) : ℝ) (cb e f)) := by
    obtain ⟨ε, hε, hE⟩ := seedB_of_Sw F FC _ _ hS.hB
    rw [zero_add] at hE; push_cast; exact ⟨ε, hε, hE⟩
  have hCW : ∀ j : ℕ, 1 ≤ j → j ≤ L' + 1 → L' + 2 ≤ k' + 1 + j → ∀ x : ℝ,
      x = ((L' + 1 : ℕ) : ℝ) - j → ∀ ε ∈ bandChain F (j : ℝ),
      EdgeIs D ε (Q2 F x j) (Q2 F (x + bcr e f) j) → False := by
    intro j hj1 hjL hjk x hx ε hε hE
    apply cw_frame F L j (k' + 1) (L' + 1) (L' + 1)
    refine ⟨hj1, by omega, hjL, le_rfl, by omega, by omega, ?_, hseedB, ?_⟩
    · rw [← hx]; exact ⟨ε, hε, hE⟩
    · intro i t hi ht hit
      refine ⟨hS.band2 i t (by omega) hit, ?_⟩
      rcases Nat.lt_or_ge (i + t + 2) (L' + 2) with h | h
      · exact hS.bandK i t (by omega) (by omega)
      · exact hKb i t (by omega) (by omega)
  
  have hGL : ¬ MirUp F L' 0 := fun h => by
    obtain ⟨ε, hε, hE⟩ := mirUp_seed F FC L' h
    exact hCW (L' + 1) (by omega) le_rfl (by omega) 0 (by simp) ε (by push_cast; exact hε)
      (by push_cast; rw [zero_add]; exact hE)
  obtain ⟨-, hrow2, hrow3⟩ := r8_row F L L' (by omega) (fun i t h => hS.up3 i t h)
    (fun i t h => hS.dn3 i t h) (hcol L' (by omega))
  have hROW : ∀ i t, i + t = L' → Present D (Dn F i t) := by
    intro i t hit
    rcases hrow2 i t hit with h | h
    · exact h
    · exact absurd (hrow3 i t hit h) hGL
  have hC3 : ∀ i t, i + t + 1 ≤ L' + 1 → Present D (Up F i t) ∧ Present D (Dn F i t) := by
    intro i t hit
    refine ⟨hS.up3 i t hit, ?_⟩
    rcases Nat.lt_or_ge (i + t + 2) (L' + 2) with h | h
    · exact hS.dn3 i t (by omega)
    · exact hROW i t (by omega)
  
  have hXint : Q2 F 0 ((L' : ℝ) + 1) ∈ interior D.target.carrier := by
    apply Q2_interior F FC le_rfl (by positivity) (by positivity)
    rw [zero_mul, add_zero]
    have : (L' : ℝ) + 3 ≤ f := by exact_mod_cast hLf
    linarith
  obtain ⟨c2, c3⟩ := corner_fills F L L' hXint (hS.band2 0 L' (by omega) (by omega))
    (hS.up3 L' 0 (by omega)) (hKb 0 L' (by omega) (by omega)) (hROW L' 0 (by omega))
  have hT2P : Present D (T2c F 0 (L' + 1)) := by
    rcases c2 with h | h
    · exact h
    · exfalso
      obtain ⟨ε, hε, hE⟩ := seed_of_Sw F FC 0 ((L' : ℝ) + 1) h
      exact hCW (L' + 1) (by omega) le_rfl (by omega) 0 (by simp) ε (by push_cast; exact hε)
        (by push_cast; exact hE)
  have hT3P : Present D (Up F (L' + 1) 0) := by
    rcases c3 with h | h
    · exact h
    · exfalso
      obtain ⟨ε, hε, hE⟩ := seed_of_Xs F L _ _ h
      rw [zero_add] at hE
      apply rw_frame F L (L' + 1) (L' + 1) (by omega) le_rfl (by omega)
      refine ⟨fun i t hi ht => hC3 i t ht, ?_, ?_⟩
      · push_cast; exact start_of_edge F L _ _ hbc hε hE
      · push_cast
        exact ⟨ε, hε, 0, le_rfl, by simp, by rw [zero_add]; exact hE⟩
  refine ⟨hS.hB, ?_, ?_, ?_, ?_⟩
  · 
    intro i t hi hit
    rcases Nat.lt_or_ge (i + t + 1) (L' + 2) with h | h
    · exact hS.band2 i t hi (by omega)
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have : t = L' + 1 := by omega
      subst this; exact hT2P
    obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, t = b + 1 := ⟨t - 1, by omega⟩
    have hA := hS.bandK a b (by omega) (by omega)
    rcases slot2 F L a b (D_vertex_int F L hA) hA (hS.band2 a (b + 1) (by omega) (by omega))
        (hKb (a + 1) b hi (by omega)) (hS.band2 (a + 1) b hi (by omega))
        (hKb a (b + 1) (by omega) (by omega)) with h | hSw
    · exact h
    · exfalso
      obtain ⟨ε, hε, hE⟩ := seed_of_Sw F FC _ _ hSw
      exact hCW (b + 1) (by omega) (by omega) (by omega) ((a : ℝ) + 1) (by
          have : ((a + 1 + (b + 1) : ℕ) : ℝ) = ((L' + 1 : ℕ) : ℝ) := by
            rw [show a + 1 + (b + 1) = L' + 1 by omega]
          push_cast at this ⊢; linarith) ε (by push_cast; exact hε) (by push_cast; exact hE)
  · intro i t hi hit
    rcases Nat.lt_or_ge (i + t + 2) (L' + 2) with h | h
    · exact hS.bandK i t hi (by omega)
    · exact hKb i t hi (by omega)
  · 
    intro i t hit
    rcases Nat.lt_or_ge (i + t + 1) (L' + 2) with h | h
    · exact hS.up3 i t (by omega)
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have : t = L' + 1 := by omega
      subst this
      exact slot_leg F L L' hLf (hS.up3 0 L' (by omega)) (hROW 0 L' (by omega))
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · have : i = L' + 1 := by omega
      subst this; exact hT3P
    obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, t = b + 1 := ⟨t - 1, by omega⟩
    rcases slot_int F L a b (by omega) (hS.dn3 a b (by omega)) (hS.up3 (a + 1) b (by omega))
        (hROW a (b + 1) (by omega)) (hS.up3 a (b + 1) (by omega)) (hROW (a + 1) b (by omega))
      with h | hXs
    · exact h
    · exfalso
      apply rw_frame F L (a + 1) (L' + 1) (by omega) (by omega) (by omega)
      refine ⟨fun i' t' hi' ht' => hC3 i' t' ht', ?_, ?_⟩
      · exact start_of_up F L (a + 1) (hS.up3 (a + 1) 0 (by omega))
      · obtain ⟨ε, hε, hE⟩ := seed_of_Xs F L _ _ hXs
        refine ⟨ε, by push_cast; exact hε, (b : ℝ) + 1, by positivity, ?_, by push_cast; exact hE⟩
        have : ((a + 1 + (b + 1) : ℕ) : ℝ) = ((L' + 1 : ℕ) : ℝ) := by
          rw [show a + 1 + (b + 1) = L' + 1 by omega]
        push_cast at this ⊢; linarith
  · intro i t hit
    rcases Nat.lt_or_ge (i + t + 2) (L' + 2) with h | h
    · exact hS.dn3 i t (by omega)
    · exact hROW i t (by omega)

set_option maxHeartbeats 1000000 in

theorem l3m_base (L : LFrame F) (k' : ℕ) (hP : PiK F (k' + 1))
    (hB : Present D (Sw F ((k' : ℝ) + 1) 0)) : L3S F k' (k' + 2) := by
  have FC := L.FC
  obtain ⟨hcb0, hcb1⟩ := cb_pos F
  obtain ⟨-, hb0, hc0, -, -⟩ := consts F
  obtain ⟨hT2, hK2, hUp, hDn⟩ := hP
  have hm : Q2 F ((k' : ℝ) + 1) (0 + cb e f) ∈ D.target.carrier :=
    mem_of_present hB (by rw [Sw]; exact mem3_3)
  rw [zero_add] at hm
  have hle := Q2_le F FC hm
  have h2 : cb e f * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) = (f : ℝ) ^ 2 := by rw [cb]; field_simp
  have hle' : ((k' : ℝ) + 2) * cb e f ≤ f := by linarith
  have hKc : ((k' + 1 : ℕ) : ℝ) * (f : ℝ) ^ 2 < (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) := by
    have h3 : ((k' : ℝ) + 2) * cb e f * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)
        ≤ (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) := mul_le_mul_of_nonneg_right hle' hb0.le
    have h4 : ((k' : ℝ) + 2) * cb e f * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) = ((k' : ℝ) + 2) * (f : ℝ) ^ 2 := by
      rw [mul_assoc, h2]
    push_cast; linarith
  have hkf : k' + 3 ≤ f := by
    have : ((k' : ℝ) + 2) < f := by nlinarith
    have : k' + 2 < f := by exact_mod_cast this
    omega
  obtain ⟨hAD, hROW, hS2, hS3⟩ := s4_frame F L k' hkf hKc hT2 hK2 hUp hDn
  refine ⟨hB, fun i t hi hit => ?_, fun i t hi hit => ?_, fun i t hit => ?_, fun i t hit => ?_⟩
  · rcases Nat.lt_or_ge (i + t + 1) (k' + 2) with h | h
    · exact hT2 i t (by omega)
    · exact hS2 i t (by omega) hi
  · rcases Nat.lt_or_ge (i + t + 2) (k' + 2) with h | h
    · exact hK2 i t (by omega)
    · exact hAD i t (by omega)
  · rcases Nat.lt_or_ge (i + t + 1) (k' + 2) with h | h
    · exact hUp i t (by omega)
    · exact hS3 i t (by omega)
  · rcases Nat.lt_or_ge (i + t + 2) (k' + 2) with h | h
    · exact hDn i t (by omega)
    · exact hROW i t (by omega)

set_option maxHeartbeats 1000000 in

theorem l3m_theorem (L : LFrame F) (k' : ℕ) (hP : PiK F (k' + 1))
    (hB : Present D (Sw F ((k' : ℝ) + 1) 0)) : False := by
  have FC := L.FC
  obtain ⟨hcb0, hcb1⟩ := cb_pos F
  have key : ∀ d, L3S F k' (k' + 2 + d) := by
    intro d
    induction d with
    | zero => exact l3m_base F L k' hP hB
    | succ d ih =>
      have ih' : L3S F k' (k' + 1 + d + 1) := by
        rw [show k' + 1 + d + 1 = k' + 2 + d by omega]; exact ih
      by_cases hexit : (f : ℝ) < (((k' + 1 + d : ℕ) : ℝ) - k' + 1) + ((k' : ℝ) + 1) * cb e f
      · exact (l3m_terminal F L k' (k' + 1 + d) (by omega) ih' hexit).elim
      · push Not at hexit
        have hLf : k' + 1 + d + 3 ≤ f := by
          push_cast at hexit
          have : ((k' + 1 + d : ℕ) : ℝ) + 2 < f := by push_cast; nlinarith
          have : k' + 1 + d + 2 < f := by exact_mod_cast this
          omega
        have := l3m_step F L k' (k' + 1 + d) (by omega) hLf ih'
        rwa [show k' + 1 + d + 2 = k' + 2 + (d + 1) by omega] at this
  have hK := (key f).bandK k' f le_rfl (by omega)
  have hm : Q2 F ((k' : ℝ) + 1) ((f : ℝ) + 1) ∈ D.target.carrier := by
    apply mem_of_present hK; rw [D_eq F FC]; exact mem3_3
  have hle := Q2_le F FC hm
  nlinarith

theorem theorem_H_frame (L : LFrame F) : False := by
  obtain ⟨n', hnc, hnc1⟩ := chain_length F
  obtain ⟨k', -, hP, hB⟩ := lc_phase F L n' hnc hnc1
  exact l3m_theorem F L k' hP hB

theorem theorem_H_real {kk : Fin 3} (h : ApexFrameReal.M1Data D e f α β γ kk) : False := by
  obtain ⟨F, FC⟩ := ApexLegWord.exists_hframe_coords_m1 D h.hco h.he h.hef h.hM h.hAng kk
    h.hcorner h.hβ1 h.hβ2 h.hleg1 h.hleg2 h.hbase
  exact theorem_H_frame F (lframe_real F h FC)

end Erdos634.Draft.RowWallReal
end PackMod_54_01

section PackMod_54_02
namespace Erdos634.Draft.TheoremHCongruent

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.BaseBetaTargetCoord
open Erdos634.Draft.ApexWitness44 Erdos634.Draft.ApexNormal Erdos634.Draft.ModelWitnessE

theorem theorem_H_normal {N : ℕ} (D : CongruentDissection N) {e f : ℕ}
    (hco : Nat.Coprime e f) (he : 2 ≤ e) (hef : e + 2 ≤ f)
    (he0 : (0 : ℝ) < e) (hefR : (e : ℝ) < f)
    (htgt : D.target = baseBetaTarget e f he0 hefR)
    (hs0 : sideOpp D.model 0 = (e : ℝ) * f) (hs1 : sideOpp D.model 1 = (f : ℝ) ^ 2 - (e : ℝ) ^ 2)
    (hs2 : sideOpp D.model 2 = (f : ℝ) ^ 2) : False :=
  Erdos634.Draft.RowWallReal.theorem_H_real
    (m1Data_normal D hco he hef he0 hefR htgt hs0 hs1 hs2)

theorem tileTri_sides {e f : ℝ} (he : 0 < e) (hef : e < f) :
    sideOpp (tileTri e f he hef) 0 = e * f ∧
    sideOpp (tileTri e f he hef) 1 = f ^ 2 - e ^ 2 ∧
    sideOpp (tileTri e f he hef) 2 = f ^ 2 := by
  have hw := model_witness he hef
  exact ⟨hw.hs0, hw.hs1, hw.hs2⟩

theorem theorem_H_congruent {N : ℕ} (D₀ : CongruentDissection N) {e f : ℕ}
    (hco : Nat.Coprime e f) (he : 2 ≤ e) (hef : e + 2 ≤ f)
    (he0 : (0 : ℝ) < e) (hefR : (e : ℝ) < f)
    (htgt : D₀.target.Congruent (baseBetaTarget e f he0 hefR))
    (hmod : D₀.model.Congruent (tileTri (e : ℝ) f he0 hefR)) : False := by
  obtain ⟨g, σ, hg⟩ := htgt
  set D := Erdos634.E1NormalForm.normalFormC D₀ g σ hmod with hD
  have hDtgt : D.target = baseBetaTarget e f he0 hefR :=
    Erdos634.E1NormalForm.normalFormC_target D₀ hg hmod
  have hDmod : D.model = tileTri (e : ℝ) f he0 hefR :=
    Erdos634.E1NormalForm.normalFormC_model D₀ g σ hmod
  obtain ⟨hs0, hs1, hs2⟩ := tileTri_sides he0 hefR
  refine theorem_H_normal D hco he hef he0 hefR hDtgt ?_ ?_ ?_ <;> rw [hDmod]
  · exact hs0
  · exact hs1
  · exact hs2

theorem theorem_H_of_sides {N : ℕ} (D₀ : CongruentDissection N) {e f : ℕ}
    (hco : Nat.Coprime e f) (he : 2 ≤ e) (hef : e + 2 ≤ f)
    (he0 : (0 : ℝ) < e) (hefR : (e : ℝ) < f)
    (htgt : D₀.target.Congruent (baseBetaTarget e f he0 hefR))
    (h0 : sideOpp D₀.model 0 = (e : ℝ) * f) (h1 : sideOpp D₀.model 1 = (f : ℝ) ^ 2 - (e : ℝ) ^ 2)
    (h2 : sideOpp D₀.model 2 = (f : ℝ) ^ 2) : False := by
  apply theorem_H_congruent D₀ hco he hef he0 hefR htgt
  obtain ⟨hs0, hs1, hs2⟩ := tileTri_sides he0 hefR
  simp only [sideOpp, Erdos634.E1NormalForm.fin3_two_add_one, Erdos634.E1NormalForm.fin3_two_add_two,
    Erdos634.E1NormalForm.fin3_one_add_one, Erdos634.E1NormalForm.fin3_one_add_two,
    zero_add] at h0 h1 h2 hs0 hs1 hs2
  exact Erdos634.SssCongruent.congruent_of_dist_three (T := D₀.model)
    (U := tileTri (e : ℝ) f he0 hefR)
    (by rw [h2, hs2]) (by rw [h0, hs0]) (by rw [h1, hs1])

theorem hyps_25 : (2:ℝ) ≤ ((2:ℕ):ℝ) ∧ ((2:ℕ):ℝ) + 2 ≤ ((5:ℕ):ℝ) ∧ Nat.Coprime 2 5 ∧
    (0:ℝ) < ((2:ℕ):ℝ) ∧ ((2:ℕ):ℝ) < ((5:ℕ):ℝ) := by
  refine ⟨by norm_num, by norm_num, by decide, by norm_num, by norm_num⟩

end Erdos634.Draft.TheoremHCongruent
end PackMod_54_02

section PackMod_54_03
namespace Erdos634.Draft.BaseBetaFullUnc

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.BaseBetaTargetCoord

theorem basebeta_full_unc {N : ℕ} (D₀ : CongruentDissection N) {e f : ℕ}
    (hco : Nat.Coprime e f) (he : 1 ≤ e) (hef : e < f)
    (htgt : D₀.target.Congruent (baseBetaTarget (e : ℝ) f (by exact_mod_cast (show 0 < e by omega))
      (by exact_mod_cast hef)))
    (h0 : sideOpp D₀.model 0 = (e : ℝ) * f) (h1 : sideOpp D₀.model 1 = (f : ℝ) ^ 2 - (e : ℝ) ^ 2)
    (h2 : sideOpp D₀.model 2 = (f : ℝ) ^ 2) : False := by
  by_cases hR1 : e + 1 = f
  · exact Erdos634.Draft.R1Final.r1_no_tiling D₀ he hR1 htgt D₀.model h0 h1 h2
      (Tri.Congruent.refl _)
  · by_cases he1 : e = 1
    · subst he1
      have hf3 : 3 ≤ f := by omega
      refine Erdos634.E1BaseWord.e1_family_f_ge_3_of_sides D₀ hf3 ?_ ?_ ?_ h2
      · convert htgt using 2 <;> simp
      · simpa using h0
      · simpa using h1
    · exact Erdos634.Draft.TheoremHCongruent.theorem_H_of_sides D₀ hco (by omega) (by omega)
        _ _ htgt h0 h1 h2

theorem hyps_nonvacuous {e f : ℕ} (he : 1 ≤ e) (hef : e < f) :
    ∃ T : Tri, sideOpp T 0 = (e : ℝ) * f ∧ sideOpp T 1 = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 ∧
      sideOpp T 2 = (f : ℝ) ^ 2 :=
  ⟨_, Erdos634.Draft.TheoremHCongruent.tileTri_sides
    (by exact_mod_cast (show 0 < e by omega)) (by exact_mod_cast hef)⟩

end Erdos634.Draft.BaseBetaFullUnc
end PackMod_54_03

section PackMod_54_04
open scoped Classical

namespace Erdos634.Draft.TheoremPConditional

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.BaseBetaTargetCoord

def IrrPi (x : ℝ) : Prop := ¬ ∃ r : ℚ, x = (r : ℝ) * Real.pi

def TgtAngles {N : ℕ} (D : CongruentDissection N) (x y z : ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3), D.target.angleAt (σ 0) = x ∧ D.target.angleAt (σ 1) = y ∧
    D.target.angleAt (σ 2) = z

def SimilarTM {N : ℕ} (D : CongruentDissection N) : Prop :=
  ∃ (μ : ℝ) (τ : Equiv.Perm (Fin 3)), ∀ k, D.target.angleAt k = D.model.angleAt (τ k) ∧
    D.target.oppLen k = μ * D.model.oppLen (τ k)

def BaseBetaTiled : Prop :=
  ∃ (e f : ℕ) (he : 0 < e) (hef : e < f), Nat.Coprime e f ∧
    ∃ (N' : ℕ) (D' : CongruentDissection N'),
      D'.target.Congruent (baseBetaTarget (e : ℝ) f (by exact_mod_cast he) (by exact_mod_cast hef)) ∧
      sideOpp D'.model 0 = (e : ℝ) * f ∧ sideOpp D'.model 1 = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 ∧
      sideOpp D'.model 2 = (f : ℝ) ^ 2

theorem not_baseBetaTiled : ¬ BaseBetaTiled := by
  rintro ⟨e, f, he, hef, hco, N', D', ht, h0, h1, h2⟩
  exact BaseBetaFullUnc.basebeta_full_unc D' hco he hef ht h0 h1 h2

def RightCase {N : ℕ} (D : CongruentDissection N) : Prop :=
  ∃ α : ℝ, 0 < α ∧ α < Real.pi / 2 ∧ Irrational (α / Real.pi) ∧
    (∃ p q : Fin 3, p ≠ q ∧ D.model.angleAt p = α ∧ D.model.angleAt q = Real.pi / 2) ∧
    ∃ γ : ℝ, (γ = α ∨ γ = Real.pi / 2 - α) ∧
      ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = γ ∧ D.target.angleAt j = γ

def TwoAlphaCase {N : ℕ} (D : CongruentDissection N) : Prop :=
  ∃ α a b c : ℝ, IrrPi α ∧ D.model.TwoAlphaData α a b c ∧
    ∃ i j : Fin 3, i ≠ j ∧ D.target.angleAt i = α ∧ D.target.angleAt j = α

def SixtyTile {N : ℕ} (D : CongruentDissection N) : Prop :=
  ∃ α a b c : ℝ, IrrPi α ∧ D.model.SixtyData α a b c

def Equilateral {N : ℕ} (D : CongruentDissection N) : Prop :=
  ∀ k, D.target.angleAt k = Real.pi / 3

def IsoTP {N : ℕ} (D : CongruentDissection N) (α : ℝ) : Prop :=
  TgtAngles D α α (α + 3 * (Real.pi / 3 - α)) ∨
    TgtAngles D (Real.pi / 3 - α) (Real.pi / 3 - α) ((Real.pi / 3 - α) + 3 * α)

def F1Shape {N : ℕ} (D : CongruentDissection N) (α : ℝ) : Prop :=
  TgtAngles D α (α + (Real.pi / 3 - α)) (α + 2 * (Real.pi / 3 - α)) ∨
    TgtAngles D (Real.pi / 3 - α) (α + (Real.pi / 3 - α)) (2 * α + (Real.pi / 3 - α))

def F2to4Shape {N : ℕ} (D : CongruentDissection N) (α : ℝ) : Prop :=
  TgtAngles D (2 * α) (2 * (Real.pi / 3 - α)) (α + (Real.pi / 3 - α)) ∨
  TgtAngles D α (2 * α) (3 * (Real.pi / 3 - α)) ∨
  TgtAngles D (Real.pi / 3 - α) (2 * (Real.pi / 3 - α)) (3 * α) ∨
  TgtAngles D α (2 * (Real.pi / 3 - α)) (2 * α + (Real.pi / 3 - α)) ∨
  TgtAngles D (Real.pi / 3 - α) (2 * α) (α + 2 * (Real.pi / 3 - α))

def TwoPiThreeCase {N : ℕ} (D : CongruentDissection N) : Prop :=
  ∃ α a b c : ℝ, IrrPi α ∧ D.model.TwoPiThreeData α a b c ∧
    (Equilateral D ∨ IsoTP D α ∨ F1Shape D α ∨ F2to4Shape D α)

def ThreeTwoCase {N : ℕ} (D : CongruentDissection N) : Prop :=
  ∃ α β a b c : ℝ, IrrPi α ∧ 3 * α + 2 * β = Real.pi ∧ D.model.ThreeAlphaData α β a b c ∧
    (TgtAngles D β β (3 * α) ∨ TgtAngles D (α + β) (α + β) α ∨
     TgtAngles D (2 * α) β (α + β) ∨ TgtAngles D (2 * α) α (2 * β) ∨
     TgtAngles D α α (α + 2 * β))

def LemmaCStatement : Prop :=
  ∀ (N : ℕ) (D : CongruentDissection N), N.Prime → (HMod.hMod (N) (4)) = 3 → 3 < N →
    (∃ k, IrrPi (D.model.angleAt k)) → ¬ SimilarTM D →
    RightCase D ∨ TwoAlphaCase D ∨ SixtyTile D ∨ TwoPiThreeCase D ∨ ThreeTwoCase D

def LemmaPStatement : Prop :=
  ∀ (N : ℕ) (D : CongruentDissection N), N.Prime → (HMod.hMod (N) (4)) = 3 → 3 < N →
    ∀ α a b c : ℝ, IrrPi α → D.model.SixtyData α a b c → ¬ SimilarTM D → Equilateral D

def ThmIsoStatement : Prop :=
  ∀ (N : ℕ) (D : CongruentDissection N), N.Prime → (HMod.hMod (N) (4)) = 3 → 3 < N →
    ∀ α a b c : ℝ, IrrPi α → D.model.TwoPiThreeData α a b c → IsoTP D α → False

def F1FreeStatement : Prop :=
  ∀ (N : ℕ) (D : CongruentDissection N), N.Prime → (HMod.hMod (N) (4)) = 3 → 3 < N →
    ∀ α a b c : ℝ, IrrPi α → D.model.TwoPiThreeData α a b c → F1Shape D α → False

def R8ReductionStatement : Prop :=
  ∀ (N : ℕ) (D : CongruentDissection N), N.Prime → (HMod.hMod (N) (4)) = 3 → 3 < N →
    ∀ α a b c : ℝ, IrrPi α → D.model.TwoPiThreeData α a b c → F2to4Shape D α → False

def ScaleBaseBetaStatement : Prop :=
  ∀ (N : ℕ) (D : CongruentDissection N), N.Prime → (HMod.hMod (N) (4)) = 3 → 3 < N →
    ∀ (α β a b c : ℝ) (r : ℚ), IrrPi α → 3 * α + 2 * β = Real.pi →
      D.model.ThreeAlphaData α β a b c → a = (r : ℝ) * c → b = (1 - (r : ℝ) ^ 2) * c →
      TgtAngles D β β (3 * α) → BaseBetaTiled

def RMinus4Statement : Prop :=
  ∀ (N : ℕ) (D : CongruentDissection N), N.Prime → (HMod.hMod (N) (4)) = 3 → 3 < N →
    ∀ (α β a b c : ℝ) (r : ℚ), IrrPi α → 3 * α + 2 * β = Real.pi →
      D.model.ThreeAlphaData α β a b c → a = (r : ℝ) * c → b = (1 - (r : ℝ) ^ 2) * c →
      TgtAngles D (2 * α) α (2 * β) → False

def RWStatement : Prop :=
  ∀ (N : ℕ) (D : CongruentDissection N), N.Prime → (HMod.hMod (N) (4)) = 3 → 3 < N →
    ∀ (α β a b c : ℝ) (r : ℚ), IrrPi α → 3 * α + 2 * β = Real.pi →
      D.model.ThreeAlphaData α β a b c → a = (r : ℝ) * c → b = (1 - (r : ℝ) ^ 2) * c →
      TgtAngles D (2 * α) β (α + β) → BaseBetaTiled

def RAStatement : Prop :=
  ∀ (N : ℕ) (D : CongruentDissection N), N.Prime → (HMod.hMod (N) (4)) = 3 → 3 < N →
    ∀ (α β a b c : ℝ) (r : ℚ), IrrPi α → 3 * α + 2 * β = Real.pi →
      D.model.ThreeAlphaData α β a b c → a = (r : ℝ) * c → b = (1 - (r : ℝ) ^ 2) * c →
      TgtAngles D (α + β) (α + β) α → BaseBetaTiled

theorem theoremP_conditional
    (hC : LemmaCStatement) (hP : LemmaPStatement) (hIso : ThmIsoStatement)
    (hF1 : F1FreeStatement) (hR8 : R8ReductionStatement) (hS1 : ScaleBaseBetaStatement)
    (hR4m : RMinus4Statement) (hRW : RWStatement) (hRA : RAStatement) :
    ∀ (N : ℕ) (D : CongruentDissection N), N.Prime → (HMod.hMod (N) (4)) = 3 → 3 < N → False := by
  intro N D hN h4 h3
  
  by_cases hA : ∀ k, ∃ q : ℚ, D.model.angleAt k = q * Real.pi
  · exact LemmaSAll.r0c D hA hN h4 h3
  have hirr : ∃ k, IrrPi (D.model.angleAt k) := by
    by_contra hc
    exact hA fun k => by_contra fun hk => hc ⟨k, hk⟩
  
  by_cases hB : SimilarTM D
  · obtain ⟨μ, τ, hs⟩ := hB
    rcases Row2.theoremS_perm D μ τ hs hN with h | h <;> omega
  
  rcases hC N D hN h4 h3 hirr hB with hR | hT | hS | hTP | h32
  · 
    obtain ⟨α, h0, h2, hi, ⟨p, q, hpq, hp, hq⟩, γ, hγ, i, j, hij, hi', hj'⟩ := hR
    obtain ⟨m, hm⟩ := Row3.RP.row3_RP_even_any_label D h0 h2 hi hpq hp hq hγ hij hi' hj'
    omega
  · 
    obtain ⟨α, a, b, c, hα, hd, i, j, hij, hi, hj⟩ := hT
    exact Row4.not_prime_any_label D hα hd hij hi hj hN
  · 
    obtain ⟨α, a, b, c, hα, hd⟩ := hS
    exact Row5Hr0.Row5.theoremE_sixty_full D hα hd (hP N D hN h4 h3 α a b c hα hd hB) ⟨hN, h3⟩
  · 
    obtain ⟨α, a, b, c, hα, hd, hsh⟩ := hTP
    rcases hsh with he | hi | hf | hr
    · exact Row5TwoPiThreeFull.Row5.theoremE_twoPiThree_full D hα hd he ⟨hN, h3⟩
    · exact hIso N D hN h4 h3 α a b c hα hd hi
    · exact hF1 N D hN h4 h3 α a b c hα hd hf
    · exact hR8 N D hN h4 h3 α a b c hα hd hr
  · 
    obtain ⟨α, β, a, b, c, hα, hrel, hd, hsh⟩ := h32
    obtain ⟨σ, m0, o0, m1, o1, m2, o2⟩ := id hd
    have s01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    have s20 : σ 2 ≠ σ 0 := σ.injective.ne (by decide)
    have s21 : σ 2 ≠ σ 1 := σ.injective.ne (by decide)
    rcases hsh with ⟨τ, t0, t1, t2⟩ | ⟨τ, t0, t1, t2⟩ | ⟨τ, t0, t1, t2⟩ | ⟨τ, t0, t1, t2⟩ |
        ⟨τ, t0, t1, t2⟩
    · 
      obtain ⟨r, hr, hb⟩ := Row12.rational_any_label D hα hrel hd
        (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) t0 t1
      exact not_baseBetaTiled (hS1 N D hN h4 h3 α β a b c r hα hrel hd hr hb ⟨τ, t0, t1, t2⟩)
    · 
      obtain ⟨r, hr, hb⟩ := Row13.rational_any_label D hα hrel hd
        (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) t0 t1
      exact not_baseBetaTiled (hRA N D hN h4 h3 α β a b c r hα hrel hd hr hb ⟨τ, t0, t1, t2⟩)
    · 
      obtain ⟨r, hr⟩ := Row14.rational_any_label D α β hα hrel s01 s20 s21 m0 m1
        (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) t0 t1
      rw [o0, o2] at hr
      exact not_baseBetaTiled (hRW N D hN h4 h3 α β a b c r hα hrel hd hr
        (Rows11_13AnyLabel.b_of_rational hrel hd hr) ⟨τ, t0, t1, t2⟩)
    · 
      obtain ⟨r, hr, -⟩ := Row15.rational_any_label D α β hα hrel s01 s20 s21 m0 m1
        (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) t0 t1
      rw [o0, o2] at hr
      exact hR4m N D hN h4 h3 α β a b c r hα hrel hd hr
        (Rows11_13AnyLabel.b_of_rational hrel hd hr) ⟨τ, t0, t1, t2⟩
    · 
      exact Row11.prime_excluded_any_label D hα hrel hd
        (τ.injective.ne (by decide : (0 : Fin 3) ≠ 1)) t0 t1 hN

end Erdos634.Draft.TheoremPConditional
end PackMod_54_04

section PackMod_54_05
open scoped Classical
namespace Erdos634.Draft.LemmaPProof

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.TheoremPConditional
open Erdos634.VertexFigureReal Erdos634.RouteOneVertexKill

lemma irrPi_ne_pi_third {α : ℝ} (hα : IrrPi α) : α ≠ Real.pi / 3 := fun h =>
  hα ⟨1/3, by rw [h]; ring⟩

lemma irrPi_ne_two_thirds_minus {α : ℝ} (hα : IrrPi α) : α ≠ 2 * Real.pi / 3 - α := fun h =>
  hα ⟨1/3, by linarith⟩

lemma irrPi_ne_zero {α : ℝ} (hα : IrrPi α) : α ≠ 0 := fun h =>
  hα ⟨0, by rw [h]; ring⟩

lemma pi_third_ne_two_thirds_minus {α : ℝ} (hα : IrrPi α) : Real.pi / 3 ≠ 2 * Real.pi / 3 - α :=
  fun h => hα ⟨1/3, by linarith⟩

lemma pi_third_ne_zero : Real.pi / 3 ≠ 0 :=
  div_ne_zero Real.pi_ne_zero (by norm_num)

lemma two_thirds_minus_ne_zero {α : ℝ} (hα : IrrPi α) : 2 * Real.pi / 3 - α ≠ 0 := fun h =>
  hα ⟨2/3, by linarith⟩

lemma sixtyData_cornerAngle_mem {N : ℕ} (D : CongruentDissection N) {α a b c : ℝ}
    (hd : D.model.SixtyData α a b c) (i : Fin N) (j : Fin 3) :
    cornerAngle ((D.tile i).pts (j + 1)) ((D.tile i).pts j) ((D.tile i).pts (j + 2))
      ∈ ({α, 2 * Real.pi / 3 - α, Real.pi / 3} : Finset ℝ) := by
  classical
  obtain ⟨σ, hσ0, -, hσ1, -, hσ2, -⟩ := hd
  obtain ⟨k, hk⟩ := congruent_corner_angles (D.tiles_congruent i).symm j
  rw [hk]; obtain ⟨m, rfl⟩ := σ.surjective k
  fin_cases m <;> simp only [Finset.mem_insert, Finset.mem_singleton]
  · exact Or.inl hσ0
  · exact Or.inr (Or.inl hσ1)
  · exact Or.inr (Or.inr hσ2)

lemma localAngle_at_vertex_mem {N : ℕ} (D : CongruentDissection N) {α a b c : ℝ}
    (hd : D.model.SixtyData α a b c) (k : Fin 3) (i : Fin N) :
    (D.tile i).localAngle (D.target.pts k)
      ∈ ({α, 2 * Real.pi / 3 - α, Real.pi / 3, 0} : Finset ℝ) := by
  classical
  have hcas := corner_angle_sum D.toDissection k
  have hlt := cornerAngle_lt_pi D.target k
  have hnneg : ∀ m : Fin N, 0 ≤ (D.tile m).localAngle (D.target.pts k) :=
    fun m => (D.tile m).localAngle_nonneg _
  rcases Erdos634.PinPlumbing.localAngle_cases (D.tile i) (D.target.pts k) with
    ⟨j, _, hval⟩ | h2pi | hpi | h0
  · rw [hval]
    have hcm := sixtyData_cornerAngle_mem D hd i j
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcm ⊢; tauto
  · exfalso
    have hge2 : 2 * Real.pi ≤ ∑ i, (D.tile i).localAngle (D.target.pts k) :=
      h2pi.symm.le.trans (Finset.single_le_sum (fun m _ => hnneg m) (Finset.mem_univ i))
    linarith [hge2.trans_eq hcas, hlt, Real.pi_pos]
  · exfalso
    have hge1 : Real.pi ≤ ∑ i, (D.tile i).localAngle (D.target.pts k) :=
      hpi.symm.le.trans (Finset.single_le_sum (fun m _ => hnneg m) (Finset.mem_univ i))
    linarith [hge1.trans_eq hcas, hlt, Real.pi_pos]
  · simp [h0]

noncomputable def multOf {N : ℕ} (D : CongruentDissection N) (v : ℝ) (k : Fin 3) : ℕ :=
  ({i : Fin N | (D.tile i).localAngle (D.target.pts k) = v} : Finset (Fin N)).card

lemma per_vertex_eq {N : ℕ} (D : CongruentDissection N) {α a b c : ℝ}
    (hα : IrrPi α) (hd : D.model.SixtyData α a b c) (k : Fin 3) :
    D.target.angleAt k = (multOf D α k : ℝ) * α +
      (multOf D (2 * Real.pi / 3 - α) k : ℝ) * (2 * Real.pi / 3 - α) +
      (multOf D (Real.pi / 3) k : ℝ) * (Real.pi / 3) := by
  classical
  have hcas := corner_angle_sum D.toDissection k
  rw [show cornerAngle (D.target.pts (k + 1)) (D.target.pts k) (D.target.pts (k + 2))
      = D.target.angleAt k from rfl] at hcas
  have hmem : ∀ i, (D.tile i).localAngle (D.target.pts k) ∈
      ({α, 2 * Real.pi / 3 - α, Real.pi / 3, 0} : Finset ℝ) :=
    fun i => localAngle_at_vertex_mem D hd k i
  rw [sum_by_value _ _ hmem] at hcas
  
  rw [← hcas]
  
  have hα23 : α ∉ ({2 * Real.pi / 3 - α, Real.pi / 3, 0} : Finset ℝ) := by
    simp [irrPi_ne_two_thirds_minus hα, irrPi_ne_pi_third hα, irrPi_ne_zero hα]
  have h23_rest : 2 * Real.pi / 3 - α ∉ ({Real.pi / 3, 0} : Finset ℝ) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h1 | h2
    · exact pi_third_ne_two_thirds_minus hα h1.symm
    · exact two_thirds_minus_ne_zero hα h2
  have h13_0 : Real.pi / 3 ∉ ({0} : Finset ℝ) := by simp [pi_third_ne_zero]
  simp only [show ({α, 2 * Real.pi / 3 - α, Real.pi / 3, 0} : Finset ℝ) =
      insert α (insert (2 * Real.pi / 3 - α) (insert (Real.pi / 3) {0})) from rfl,
    Finset.sum_insert hα23, Finset.sum_insert h23_rest, Finset.sum_insert h13_0,
    Finset.sum_singleton, mul_zero, add_zero, multOf]
  ring

lemma target_angle_sum {N : ℕ} (D : CongruentDissection N) :
    D.target.angleAt 0 + D.target.angleAt 1 + D.target.angleAt 2 = Real.pi := by
  show cornerAngle (D.target.pts 1) (D.target.pts 0) (D.target.pts 2) +
       cornerAngle (D.target.pts 2) (D.target.pts 1) (D.target.pts 0) +
       cornerAngle (D.target.pts 0) (D.target.pts 2) (D.target.pts 1) = Real.pi
  exact Erdos634.Geometry.cornerAngle_sum D.target

theorem lemmaPStatement : LemmaPStatement := by
  unfold LemmaPStatement
  intro N D hNp h4 h3 α a b c hα hd hB
  unfold Equilateral; intro k; classical
  
  have hpv0 := per_vertex_eq D hα hd 0
  have hpv1 := per_vertex_eq D hα hd 1
  have hpv2 := per_vertex_eq D hα hd 2
  have hpi := target_angle_sum D
  
  let SA : ℤ := (multOf D α 0 : ℤ) + multOf D α 1 + multOf D α 2
  let S23 : ℤ := (multOf D (2 * Real.pi / 3 - α) 0 : ℤ) +
    multOf D (2 * Real.pi / 3 - α) 1 + multOf D (2 * Real.pi / 3 - α) 2
  let S13 : ℤ := (multOf D (Real.pi / 3) 0 : ℤ) +
    multOf D (Real.pi / 3) 1 + multOf D (Real.pi / 3) 2
  
  have hglobal : (SA : ℝ) * α + (S23 : ℝ) * (2 * Real.pi / 3 - α) +
      (S13 : ℝ) * (Real.pi / 3) = Real.pi := by
    simp only [SA, S23, S13]; push_cast; linarith
  
  obtain ⟨hA, hB'⟩ := Erdos634.Geometry.angle_indep hα
    (3 * (SA - S23)) (2 * S23 + S13 - 3)
    (by simp only [SA, S23, S13]; push_cast; linarith)
  
  have heqA : SA = S23 := by omega
  have hsum3 : 2 * S23 + S13 = 3 := by omega
  
  have hs23_nn : 0 ≤ S23 := by
    simp only [S23]; positivity
  have hs23_le1 : S23 ≤ 1 := by omega
  
  have hS23_cases : S23 = 0 ∨ S23 = 1 := by omega
  rcases hS23_cases with hs0 | hs1
  · 
    have hSA0 : SA = 0 := by omega
    have hS130 : S13 = 3 := by omega
    
    
    have hSA_exp : (multOf D α 0 : ℤ) + multOf D α 1 + multOf D α 2 = 0 := by
      have h : SA = 0 := hSA0; simp only [SA] at h; exact h
    have hS23_exp : (multOf D (2 * Real.pi / 3 - α) 0 : ℤ) +
        multOf D (2 * Real.pi / 3 - α) 1 + multOf D (2 * Real.pi / 3 - α) 2 = 0 := by
      have h : S23 = 0 := hs0; simp only [S23] at h; exact h
    have hmα : ∀ j : Fin 3, multOf D α j = 0 := by
      have hsum : multOf D α 0 + multOf D α 1 + multOf D α 2 = 0 := by exact_mod_cast hSA_exp
      have e0 : multOf D α 0 = 0 := by omega
      have e1 : multOf D α 1 = 0 := by omega
      have e2 : multOf D α 2 = 0 := by omega
      intro j; fin_cases j; exact e0; exact e1; exact e2
    have hm23 : ∀ j : Fin 3, multOf D (2 * Real.pi / 3 - α) j = 0 := by
      have hsum : multOf D (2 * Real.pi / 3 - α) 0 + multOf D (2 * Real.pi / 3 - α) 1 +
          multOf D (2 * Real.pi / 3 - α) 2 = 0 := by exact_mod_cast hS23_exp
      have e0 : multOf D (2 * Real.pi / 3 - α) 0 = 0 := by omega
      have e1 : multOf D (2 * Real.pi / 3 - α) 1 = 0 := by omega
      have e2 : multOf D (2 * Real.pi / 3 - α) 2 = 0 := by omega
      intro j; fin_cases j; exact e0; exact e1; exact e2
    
    have ha : ∀ j : Fin 3, D.target.angleAt j = (multOf D (Real.pi / 3) j : ℝ) * (Real.pi / 3) := by
      intro j
      have hpv := per_vertex_eq D hα hd j
      have hαj : multOf D α j = 0 := hmα j
      have h23j : multOf D (2 * Real.pi / 3 - α) j = 0 := hm23 j
      rw [hpv, hαj, h23j]; push_cast; ring
    
    have hn13_each : ∀ j : Fin 3, multOf D (Real.pi / 3) j = 1 := by
      have hpos : ∀ j : Fin 3, 1 ≤ multOf D (Real.pi / 3) j := by
        intro j; by_contra hlt; push_neg at hlt
        have hj0 : multOf D (Real.pi / 3) j = 0 := Nat.lt_one_iff.mp hlt
        have hay := ha j; rw [hj0] at hay; push_cast at hay
        linarith [Tri.angleAt_pos' D.target j]
      have htot' : multOf D (Real.pi / 3) 0 + multOf D (Real.pi / 3) 1 +
          multOf D (Real.pi / 3) 2 = 3 := by
        have h : S13 = 3 := hS130; simp only [S13] at h; exact_mod_cast h
      have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2
      
      have e0 : multOf D (Real.pi / 3) 0 = 1 := by omega
      have e1 : multOf D (Real.pi / 3) 1 = 1 := by omega
      have e2 : multOf D (Real.pi / 3) 2 = 1 := by omega
      intro j; fin_cases j
      · exact e0
      · exact e1
      · exact e2
    
    have hk := ha k; rw [hn13_each k] at hk; push_cast at hk; linarith
  · 
    exfalso; apply hB
    
    have hSA1 : SA = 1 := heqA.trans hs1
    have hS131 : S13 = 1 := by omega
    
    have hα_n : multOf D α 0 + multOf D α 1 + multOf D α 2 = 1 := by
      have h : SA = 1 := hSA1; simp only [SA] at h; exact_mod_cast h
    have h23_n : multOf D (2*Real.pi/3-α) 0 + multOf D (2*Real.pi/3-α) 1 +
        multOf D (2*Real.pi/3-α) 2 = 1 := by
      have h : S23 = 1 := hs1; simp only [S23] at h; exact_mod_cast h
    have h13_n : multOf D (Real.pi/3) 0 + multOf D (Real.pi/3) 1 +
        multOf D (Real.pi/3) 2 = 1 := by
      have h : S13 = 1 := hS131; simp only [S13] at h; exact_mod_cast h
    
    have hT_pos : ∀ j : Fin 3, 0 < multOf D α j + multOf D (2*Real.pi/3-α) j + multOf D (Real.pi/3) j := by
      intro j; by_contra hc; push_neg at hc
      have h0 : multOf D α j = 0 := by omega
      have h1 : multOf D (2*Real.pi/3-α) j = 0 := by omega
      have h2 : multOf D (Real.pi/3) j = 0 := by omega
      have := per_vertex_eq D hα hd j; rw [h0, h1, h2] at this; push_cast at this
      linarith [Tri.angleAt_pos' D.target j]
    have hTe0 : multOf D α 0 + multOf D (2*Real.pi/3-α) 0 + multOf D (Real.pi/3) 0 = 1 := by
      have p0 := hT_pos 0; have p1 := hT_pos 1; have p2 := hT_pos 2; omega
    have hTe1 : multOf D α 1 + multOf D (2*Real.pi/3-α) 1 + multOf D (Real.pi/3) 1 = 1 := by
      have p0 := hT_pos 0; have p1 := hT_pos 1; have p2 := hT_pos 2; omega
    have hTe2 : multOf D α 2 + multOf D (2*Real.pi/3-α) 2 + multOf D (Real.pi/3) 2 = 1 := by
      have p0 := hT_pos 0; have p1 := hT_pos 1; have p2 := hT_pos 2; omega
    
    have hpv_val : ∀ j : Fin 3,
        (multOf D α j = 1 → D.target.angleAt j = α) ∧
        (multOf D (2*Real.pi/3-α) j = 1 → D.target.angleAt j = 2*Real.pi/3-α) ∧
        (multOf D (Real.pi/3) j = 1 → D.target.angleAt j = Real.pi/3) := by
      intro j
      have hTj : multOf D α j + multOf D (2*Real.pi/3-α) j + multOf D (Real.pi/3) j = 1 := by
        fin_cases j; exact hTe0; exact hTe1; exact hTe2
      have hpv := per_vertex_eq D hα hd j
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have h1 : multOf D (2*Real.pi/3-α) j = 0 := by omega
        have h2 : multOf D (Real.pi/3) j = 0 := by omega
        rw [hpv, h, h1, h2]; push_cast; ring
      · have h0 : multOf D α j = 0 := by omega
        have h2 : multOf D (Real.pi/3) j = 0 := by omega
        rw [hpv, h0, h, h2]; push_cast; ring
      · have h0 : multOf D α j = 0 := by omega
        have h1 : multOf D (2*Real.pi/3-α) j = 0 := by omega
        rw [hpv, h0, h1, h]; push_cast; ring
    
    obtain ⟨σ, hσα, hσα_len, hσ23, hσ23_len, hσ13, hσ13_len⟩ := hd
    
    have oppLen_ratio : ∀ (τ : Equiv.Perm (Fin 3)) (k : Fin 3),
        (∀ j : Fin 3, D.target.angleAt j = D.model.angleAt (τ j)) →
        D.target.oppLen k * D.model.oppLen (τ 0) = D.target.oppLen 0 * D.model.oppLen (τ k) := by
      intro τ k hangle
      have hls_t : Real.sin (D.model.angleAt (τ 0)) * D.target.oppLen k =
          Real.sin (D.model.angleAt (τ k)) * D.target.oppLen 0 := by
        have := Tri.lawSin D.target 0 k; rw [hangle 0, hangle k] at this; exact this
      have hls_m : Real.sin (D.model.angleAt (τ 0)) * D.model.oppLen (τ k) =
          Real.sin (D.model.angleAt (τ k)) * D.model.oppLen (τ 0) :=
        Tri.lawSin D.model (τ 0) (τ k)
      have hsin0 : 0 < Real.sin (D.model.angleAt (τ 0)) :=
        Real.sin_pos_of_pos_of_lt_pi (Tri.angleAt_pos' D.model (τ 0)) (cornerAngle_lt_pi D.model (τ 0))
      have step : Real.sin (D.model.angleAt (τ 0)) * (D.target.oppLen k * D.model.oppLen (τ 0)) =
          Real.sin (D.model.angleAt (τ 0)) * (D.target.oppLen 0 * D.model.oppLen (τ k)) :=
        calc Real.sin (D.model.angleAt (τ 0)) * (D.target.oppLen k * D.model.oppLen (τ 0))
            = Real.sin (D.model.angleAt (τ 0)) * D.target.oppLen k * D.model.oppLen (τ 0) := by ring
          _ = Real.sin (D.model.angleAt (τ k)) * D.target.oppLen 0 * D.model.oppLen (τ 0) := by rw [hls_t]
          _ = D.target.oppLen 0 * (Real.sin (D.model.angleAt (τ k)) * D.model.oppLen (τ 0)) := by ring
          _ = D.target.oppLen 0 * (Real.sin (D.model.angleAt (τ 0)) * D.model.oppLen (τ k)) := by rw [hls_m]
          _ = Real.sin (D.model.angleAt (τ 0)) * (D.target.oppLen 0 * D.model.oppLen (τ k)) := by ring
      exact mul_left_cancel₀ (ne_of_gt hsin0) step
    
    have hα_case : (multOf D α 0 = 1 ∧ multOf D α 1 = 0 ∧ multOf D α 2 = 0) ∨
        (multOf D α 0 = 0 ∧ multOf D α 1 = 1 ∧ multOf D α 2 = 0) ∨
        (multOf D α 0 = 0 ∧ multOf D α 1 = 0 ∧ multOf D α 2 = 1) := by omega
    
    have build_similar : ∀ (τ : Equiv.Perm (Fin 3)),
        (∀ j : Fin 3, D.target.angleAt j = D.model.angleAt (τ j)) → SimilarTM D := by
      intro τ hangle
      exact ⟨D.target.oppLen 0 / D.model.oppLen (τ 0), τ, fun k => ⟨hangle k, by
        rcases Nat.eq_zero_or_pos k.val with hk | hk
        · have : k = 0 := by ext; exact hk
          subst this; simp [div_mul_cancel₀, ne_of_gt (Tri.oppLen_pos D.model (τ 0))]
        · have hrat := oppLen_ratio τ k hangle
          have hpos := Tri.oppLen_pos D.model (τ 0)
          field_simp [ne_of_gt hpos]; linarith [hrat]⟩⟩
    rcases hα_case with ⟨hα0, hα10, hα20⟩ | ⟨hα00, hα1, hα20⟩ | ⟨hα00, hα10, hα2⟩
    · 
      have h23_02 : multOf D (2*Real.pi/3-α) 0 = 0 := by have := hTe0; omega
      have h13_02 : multOf D (Real.pi/3) 0 = 0 := by have := hTe0; omega
      have h23_case : (multOf D (2*Real.pi/3-α) 1 = 1 ∧ multOf D (2*Real.pi/3-α) 2 = 0) ∨
          (multOf D (2*Real.pi/3-α) 1 = 0 ∧ multOf D (2*Real.pi/3-α) 2 = 1) := by omega
      rcases h23_case with ⟨h231, h232⟩ | ⟨h231, h232⟩
      · 
        have h13_2 : multOf D (Real.pi/3) 2 = 1 := by have := hTe2; omega
        have hta0 := (hpv_val 0).1 hα0
        have hta1 := (hpv_val 1).2.1 h231
        have hta2 := (hpv_val 2).2.2 h13_2
        exact build_similar σ (fun k => by
          fin_cases k
          · simp [hta0, hσα]
          · simp [hta1, hσ23]
          · simp [hta2, hσ13])
      · 
        have h13_1 : multOf D (Real.pi/3) 1 = 1 := by have := hTe1; omega
        have hta0 := (hpv_val 0).1 hα0
        have hta1 := (hpv_val 1).2.2 h13_1
        have hta2 := (hpv_val 2).2.1 h232
        exact build_similar ((Equiv.swap (1:Fin 3) 2).trans σ) (fun k => by
          fin_cases k
          · change D.target.angleAt 0 = D.model.angleAt (σ 0); rw [hta0, hσα]
          · change D.target.angleAt 1 = D.model.angleAt (σ 2); rw [hta1, hσ13]
          · change D.target.angleAt 2 = D.model.angleAt (σ 1); rw [hta2, hσ23])
    · 
      have h23_12 : multOf D (2*Real.pi/3-α) 1 = 0 := by have := hTe1; omega
      have h13_12 : multOf D (Real.pi/3) 1 = 0 := by have := hTe1; omega
      have h23_case : (multOf D (2*Real.pi/3-α) 0 = 1 ∧ multOf D (2*Real.pi/3-α) 2 = 0) ∨
          (multOf D (2*Real.pi/3-α) 0 = 0 ∧ multOf D (2*Real.pi/3-α) 2 = 1) := by omega
      rcases h23_case with ⟨h230, h232⟩ | ⟨h230, h232⟩
      · 
        have h13_2 : multOf D (Real.pi/3) 2 = 1 := by have := hTe2; omega
        have hta0 := (hpv_val 0).2.1 h230
        have hta1 := (hpv_val 1).1 hα1
        have hta2 := (hpv_val 2).2.2 h13_2
        exact build_similar ((Equiv.swap (0:Fin 3) 1).trans σ) (fun k => by
          fin_cases k
          · change D.target.angleAt 0 = D.model.angleAt (σ 1); rw [hta0, hσ23]
          · change D.target.angleAt 1 = D.model.angleAt (σ 0); rw [hta1, hσα]
          · change D.target.angleAt 2 = D.model.angleAt (σ 2); rw [hta2, hσ13])
      · 
        have h13_0 : multOf D (Real.pi/3) 0 = 1 := by have := hTe0; omega
        have hta0 := (hpv_val 0).2.2 h13_0
        have hta1 := (hpv_val 1).1 hα1
        have hta2 := (hpv_val 2).2.1 h232
        exact build_similar (((Equiv.swap (0:Fin 3) 2).trans (Equiv.swap 0 1)).trans σ) (fun k => by
          fin_cases k
          · change D.target.angleAt 0 = D.model.angleAt (σ 2); rw [hta0, hσ13]
          · change D.target.angleAt 1 = D.model.angleAt (σ 0); rw [hta1, hσα]
          · change D.target.angleAt 2 = D.model.angleAt (σ 1); rw [hta2, hσ23])
    · 
      have h23_22 : multOf D (2*Real.pi/3-α) 2 = 0 := by have := hTe2; omega
      have h13_22 : multOf D (Real.pi/3) 2 = 0 := by have := hTe2; omega
      have h23_case : (multOf D (2*Real.pi/3-α) 0 = 1 ∧ multOf D (2*Real.pi/3-α) 1 = 0) ∨
          (multOf D (2*Real.pi/3-α) 0 = 0 ∧ multOf D (2*Real.pi/3-α) 1 = 1) := by omega
      rcases h23_case with ⟨h230, h231⟩ | ⟨h230, h231⟩
      · 
        have h13_1 : multOf D (Real.pi/3) 1 = 1 := by have := hTe1; omega
        have hta0 := (hpv_val 0).2.1 h230
        have hta1 := (hpv_val 1).2.2 h13_1
        have hta2 := (hpv_val 2).1 hα2
        exact build_similar (((Equiv.swap (0:Fin 3) 1).trans (Equiv.swap 0 2)).trans σ) (fun k => by
          fin_cases k
          · change D.target.angleAt 0 = D.model.angleAt (σ 1); rw [hta0, hσ23]
          · change D.target.angleAt 1 = D.model.angleAt (σ 2); rw [hta1, hσ13]
          · change D.target.angleAt 2 = D.model.angleAt (σ 0); rw [hta2, hσα])
      · 
        have h13_0 : multOf D (Real.pi/3) 0 = 1 := by have := hTe0; omega
        have hta0 := (hpv_val 0).2.2 h13_0
        have hta1 := (hpv_val 1).2.1 h231
        have hta2 := (hpv_val 2).1 hα2
        exact build_similar ((Equiv.swap (0:Fin 3) 2).trans σ) (fun k => by
          fin_cases k
          · change D.target.angleAt 0 = D.model.angleAt (σ 2); rw [hta0, hσ13]
          · change D.target.angleAt 1 = D.model.angleAt (σ 1); rw [hta1, hσ23]
          · change D.target.angleAt 2 = D.model.angleAt (σ 0); rw [hta2, hσα])

theorem lemmaP_general {N : ℕ} (D : CongruentDissection N) (α a b c : ℝ) (hα : IrrPi α)
    (hd : D.model.SixtyData α a b c) (hB : ¬ SimilarTM D) : Equilateral D := by
  unfold Equilateral; intro k; classical
  
  have hpv0 := per_vertex_eq D hα hd 0
  have hpv1 := per_vertex_eq D hα hd 1
  have hpv2 := per_vertex_eq D hα hd 2
  have hpi := target_angle_sum D
  
  let SA : ℤ := (multOf D α 0 : ℤ) + multOf D α 1 + multOf D α 2
  let S23 : ℤ := (multOf D (2 * Real.pi / 3 - α) 0 : ℤ) +
    multOf D (2 * Real.pi / 3 - α) 1 + multOf D (2 * Real.pi / 3 - α) 2
  let S13 : ℤ := (multOf D (Real.pi / 3) 0 : ℤ) +
    multOf D (Real.pi / 3) 1 + multOf D (Real.pi / 3) 2
  
  have hglobal : (SA : ℝ) * α + (S23 : ℝ) * (2 * Real.pi / 3 - α) +
      (S13 : ℝ) * (Real.pi / 3) = Real.pi := by
    simp only [SA, S23, S13]; push_cast; linarith
  
  obtain ⟨hA, hB'⟩ := Erdos634.Geometry.angle_indep hα
    (3 * (SA - S23)) (2 * S23 + S13 - 3)
    (by simp only [SA, S23, S13]; push_cast; linarith)
  
  have heqA : SA = S23 := by omega
  have hsum3 : 2 * S23 + S13 = 3 := by omega
  
  have hs23_nn : 0 ≤ S23 := by
    simp only [S23]; positivity
  have hs23_le1 : S23 ≤ 1 := by omega
  
  have hS23_cases : S23 = 0 ∨ S23 = 1 := by omega
  rcases hS23_cases with hs0 | hs1
  · 
    have hSA0 : SA = 0 := by omega
    have hS130 : S13 = 3 := by omega
    
    
    have hSA_exp : (multOf D α 0 : ℤ) + multOf D α 1 + multOf D α 2 = 0 := by
      have h : SA = 0 := hSA0; simp only [SA] at h; exact h
    have hS23_exp : (multOf D (2 * Real.pi / 3 - α) 0 : ℤ) +
        multOf D (2 * Real.pi / 3 - α) 1 + multOf D (2 * Real.pi / 3 - α) 2 = 0 := by
      have h : S23 = 0 := hs0; simp only [S23] at h; exact h
    have hmα : ∀ j : Fin 3, multOf D α j = 0 := by
      have hsum : multOf D α 0 + multOf D α 1 + multOf D α 2 = 0 := by exact_mod_cast hSA_exp
      have e0 : multOf D α 0 = 0 := by omega
      have e1 : multOf D α 1 = 0 := by omega
      have e2 : multOf D α 2 = 0 := by omega
      intro j; fin_cases j; exact e0; exact e1; exact e2
    have hm23 : ∀ j : Fin 3, multOf D (2 * Real.pi / 3 - α) j = 0 := by
      have hsum : multOf D (2 * Real.pi / 3 - α) 0 + multOf D (2 * Real.pi / 3 - α) 1 +
          multOf D (2 * Real.pi / 3 - α) 2 = 0 := by exact_mod_cast hS23_exp
      have e0 : multOf D (2 * Real.pi / 3 - α) 0 = 0 := by omega
      have e1 : multOf D (2 * Real.pi / 3 - α) 1 = 0 := by omega
      have e2 : multOf D (2 * Real.pi / 3 - α) 2 = 0 := by omega
      intro j; fin_cases j; exact e0; exact e1; exact e2
    
    have ha : ∀ j : Fin 3, D.target.angleAt j = (multOf D (Real.pi / 3) j : ℝ) * (Real.pi / 3) := by
      intro j
      have hpv := per_vertex_eq D hα hd j
      have hαj : multOf D α j = 0 := hmα j
      have h23j : multOf D (2 * Real.pi / 3 - α) j = 0 := hm23 j
      rw [hpv, hαj, h23j]; push_cast; ring
    
    have hn13_each : ∀ j : Fin 3, multOf D (Real.pi / 3) j = 1 := by
      have hpos : ∀ j : Fin 3, 1 ≤ multOf D (Real.pi / 3) j := by
        intro j; by_contra hlt; push_neg at hlt
        have hj0 : multOf D (Real.pi / 3) j = 0 := Nat.lt_one_iff.mp hlt
        have hay := ha j; rw [hj0] at hay; push_cast at hay
        linarith [Tri.angleAt_pos' D.target j]
      have htot' : multOf D (Real.pi / 3) 0 + multOf D (Real.pi / 3) 1 +
          multOf D (Real.pi / 3) 2 = 3 := by
        have h : S13 = 3 := hS130; simp only [S13] at h; exact_mod_cast h
      have h0 := hpos 0; have h1 := hpos 1; have h2 := hpos 2
      
      have e0 : multOf D (Real.pi / 3) 0 = 1 := by omega
      have e1 : multOf D (Real.pi / 3) 1 = 1 := by omega
      have e2 : multOf D (Real.pi / 3) 2 = 1 := by omega
      intro j; fin_cases j
      · exact e0
      · exact e1
      · exact e2
    
    have hk := ha k; rw [hn13_each k] at hk; push_cast at hk; linarith
  · 
    exfalso; apply hB
    
    have hSA1 : SA = 1 := heqA.trans hs1
    have hS131 : S13 = 1 := by omega
    
    have hα_n : multOf D α 0 + multOf D α 1 + multOf D α 2 = 1 := by
      have h : SA = 1 := hSA1; simp only [SA] at h; exact_mod_cast h
    have h23_n : multOf D (2*Real.pi/3-α) 0 + multOf D (2*Real.pi/3-α) 1 +
        multOf D (2*Real.pi/3-α) 2 = 1 := by
      have h : S23 = 1 := hs1; simp only [S23] at h; exact_mod_cast h
    have h13_n : multOf D (Real.pi/3) 0 + multOf D (Real.pi/3) 1 +
        multOf D (Real.pi/3) 2 = 1 := by
      have h : S13 = 1 := hS131; simp only [S13] at h; exact_mod_cast h
    
    have hT_pos : ∀ j : Fin 3, 0 < multOf D α j + multOf D (2*Real.pi/3-α) j + multOf D (Real.pi/3) j := by
      intro j; by_contra hc; push_neg at hc
      have h0 : multOf D α j = 0 := by omega
      have h1 : multOf D (2*Real.pi/3-α) j = 0 := by omega
      have h2 : multOf D (Real.pi/3) j = 0 := by omega
      have := per_vertex_eq D hα hd j; rw [h0, h1, h2] at this; push_cast at this
      linarith [Tri.angleAt_pos' D.target j]
    have hTe0 : multOf D α 0 + multOf D (2*Real.pi/3-α) 0 + multOf D (Real.pi/3) 0 = 1 := by
      have p0 := hT_pos 0; have p1 := hT_pos 1; have p2 := hT_pos 2; omega
    have hTe1 : multOf D α 1 + multOf D (2*Real.pi/3-α) 1 + multOf D (Real.pi/3) 1 = 1 := by
      have p0 := hT_pos 0; have p1 := hT_pos 1; have p2 := hT_pos 2; omega
    have hTe2 : multOf D α 2 + multOf D (2*Real.pi/3-α) 2 + multOf D (Real.pi/3) 2 = 1 := by
      have p0 := hT_pos 0; have p1 := hT_pos 1; have p2 := hT_pos 2; omega
    
    have hpv_val : ∀ j : Fin 3,
        (multOf D α j = 1 → D.target.angleAt j = α) ∧
        (multOf D (2*Real.pi/3-α) j = 1 → D.target.angleAt j = 2*Real.pi/3-α) ∧
        (multOf D (Real.pi/3) j = 1 → D.target.angleAt j = Real.pi/3) := by
      intro j
      have hTj : multOf D α j + multOf D (2*Real.pi/3-α) j + multOf D (Real.pi/3) j = 1 := by
        fin_cases j; exact hTe0; exact hTe1; exact hTe2
      have hpv := per_vertex_eq D hα hd j
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · have h1 : multOf D (2*Real.pi/3-α) j = 0 := by omega
        have h2 : multOf D (Real.pi/3) j = 0 := by omega
        rw [hpv, h, h1, h2]; push_cast; ring
      · have h0 : multOf D α j = 0 := by omega
        have h2 : multOf D (Real.pi/3) j = 0 := by omega
        rw [hpv, h0, h, h2]; push_cast; ring
      · have h0 : multOf D α j = 0 := by omega
        have h1 : multOf D (2*Real.pi/3-α) j = 0 := by omega
        rw [hpv, h0, h1, h]; push_cast; ring
    
    obtain ⟨σ, hσα, hσα_len, hσ23, hσ23_len, hσ13, hσ13_len⟩ := hd
    
    have oppLen_ratio : ∀ (τ : Equiv.Perm (Fin 3)) (k : Fin 3),
        (∀ j : Fin 3, D.target.angleAt j = D.model.angleAt (τ j)) →
        D.target.oppLen k * D.model.oppLen (τ 0) = D.target.oppLen 0 * D.model.oppLen (τ k) := by
      intro τ k hangle
      have hls_t : Real.sin (D.model.angleAt (τ 0)) * D.target.oppLen k =
          Real.sin (D.model.angleAt (τ k)) * D.target.oppLen 0 := by
        have := Tri.lawSin D.target 0 k; rw [hangle 0, hangle k] at this; exact this
      have hls_m : Real.sin (D.model.angleAt (τ 0)) * D.model.oppLen (τ k) =
          Real.sin (D.model.angleAt (τ k)) * D.model.oppLen (τ 0) :=
        Tri.lawSin D.model (τ 0) (τ k)
      have hsin0 : 0 < Real.sin (D.model.angleAt (τ 0)) :=
        Real.sin_pos_of_pos_of_lt_pi (Tri.angleAt_pos' D.model (τ 0)) (cornerAngle_lt_pi D.model (τ 0))
      have step : Real.sin (D.model.angleAt (τ 0)) * (D.target.oppLen k * D.model.oppLen (τ 0)) =
          Real.sin (D.model.angleAt (τ 0)) * (D.target.oppLen 0 * D.model.oppLen (τ k)) :=
        calc Real.sin (D.model.angleAt (τ 0)) * (D.target.oppLen k * D.model.oppLen (τ 0))
            = Real.sin (D.model.angleAt (τ 0)) * D.target.oppLen k * D.model.oppLen (τ 0) := by ring
          _ = Real.sin (D.model.angleAt (τ k)) * D.target.oppLen 0 * D.model.oppLen (τ 0) := by rw [hls_t]
          _ = D.target.oppLen 0 * (Real.sin (D.model.angleAt (τ k)) * D.model.oppLen (τ 0)) := by ring
          _ = D.target.oppLen 0 * (Real.sin (D.model.angleAt (τ 0)) * D.model.oppLen (τ k)) := by rw [hls_m]
          _ = Real.sin (D.model.angleAt (τ 0)) * (D.target.oppLen 0 * D.model.oppLen (τ k)) := by ring
      exact mul_left_cancel₀ (ne_of_gt hsin0) step
    
    have hα_case : (multOf D α 0 = 1 ∧ multOf D α 1 = 0 ∧ multOf D α 2 = 0) ∨
        (multOf D α 0 = 0 ∧ multOf D α 1 = 1 ∧ multOf D α 2 = 0) ∨
        (multOf D α 0 = 0 ∧ multOf D α 1 = 0 ∧ multOf D α 2 = 1) := by omega
    
    have build_similar : ∀ (τ : Equiv.Perm (Fin 3)),
        (∀ j : Fin 3, D.target.angleAt j = D.model.angleAt (τ j)) → SimilarTM D := by
      intro τ hangle
      exact ⟨D.target.oppLen 0 / D.model.oppLen (τ 0), τ, fun k => ⟨hangle k, by
        rcases Nat.eq_zero_or_pos k.val with hk | hk
        · have : k = 0 := by ext; exact hk
          subst this; simp [div_mul_cancel₀, ne_of_gt (Tri.oppLen_pos D.model (τ 0))]
        · have hrat := oppLen_ratio τ k hangle
          have hpos := Tri.oppLen_pos D.model (τ 0)
          field_simp [ne_of_gt hpos]; linarith [hrat]⟩⟩
    rcases hα_case with ⟨hα0, hα10, hα20⟩ | ⟨hα00, hα1, hα20⟩ | ⟨hα00, hα10, hα2⟩
    · 
      have h23_02 : multOf D (2*Real.pi/3-α) 0 = 0 := by have := hTe0; omega
      have h13_02 : multOf D (Real.pi/3) 0 = 0 := by have := hTe0; omega
      have h23_case : (multOf D (2*Real.pi/3-α) 1 = 1 ∧ multOf D (2*Real.pi/3-α) 2 = 0) ∨
          (multOf D (2*Real.pi/3-α) 1 = 0 ∧ multOf D (2*Real.pi/3-α) 2 = 1) := by omega
      rcases h23_case with ⟨h231, h232⟩ | ⟨h231, h232⟩
      · 
        have h13_2 : multOf D (Real.pi/3) 2 = 1 := by have := hTe2; omega
        have hta0 := (hpv_val 0).1 hα0
        have hta1 := (hpv_val 1).2.1 h231
        have hta2 := (hpv_val 2).2.2 h13_2
        exact build_similar σ (fun k => by
          fin_cases k
          · simp [hta0, hσα]
          · simp [hta1, hσ23]
          · simp [hta2, hσ13])
      · 
        have h13_1 : multOf D (Real.pi/3) 1 = 1 := by have := hTe1; omega
        have hta0 := (hpv_val 0).1 hα0
        have hta1 := (hpv_val 1).2.2 h13_1
        have hta2 := (hpv_val 2).2.1 h232
        exact build_similar ((Equiv.swap (1:Fin 3) 2).trans σ) (fun k => by
          fin_cases k
          · change D.target.angleAt 0 = D.model.angleAt (σ 0); rw [hta0, hσα]
          · change D.target.angleAt 1 = D.model.angleAt (σ 2); rw [hta1, hσ13]
          · change D.target.angleAt 2 = D.model.angleAt (σ 1); rw [hta2, hσ23])
    · 
      have h23_12 : multOf D (2*Real.pi/3-α) 1 = 0 := by have := hTe1; omega
      have h13_12 : multOf D (Real.pi/3) 1 = 0 := by have := hTe1; omega
      have h23_case : (multOf D (2*Real.pi/3-α) 0 = 1 ∧ multOf D (2*Real.pi/3-α) 2 = 0) ∨
          (multOf D (2*Real.pi/3-α) 0 = 0 ∧ multOf D (2*Real.pi/3-α) 2 = 1) := by omega
      rcases h23_case with ⟨h230, h232⟩ | ⟨h230, h232⟩
      · 
        have h13_2 : multOf D (Real.pi/3) 2 = 1 := by have := hTe2; omega
        have hta0 := (hpv_val 0).2.1 h230
        have hta1 := (hpv_val 1).1 hα1
        have hta2 := (hpv_val 2).2.2 h13_2
        exact build_similar ((Equiv.swap (0:Fin 3) 1).trans σ) (fun k => by
          fin_cases k
          · change D.target.angleAt 0 = D.model.angleAt (σ 1); rw [hta0, hσ23]
          · change D.target.angleAt 1 = D.model.angleAt (σ 0); rw [hta1, hσα]
          · change D.target.angleAt 2 = D.model.angleAt (σ 2); rw [hta2, hσ13])
      · 
        have h13_0 : multOf D (Real.pi/3) 0 = 1 := by have := hTe0; omega
        have hta0 := (hpv_val 0).2.2 h13_0
        have hta1 := (hpv_val 1).1 hα1
        have hta2 := (hpv_val 2).2.1 h232
        exact build_similar (((Equiv.swap (0:Fin 3) 2).trans (Equiv.swap 0 1)).trans σ) (fun k => by
          fin_cases k
          · change D.target.angleAt 0 = D.model.angleAt (σ 2); rw [hta0, hσ13]
          · change D.target.angleAt 1 = D.model.angleAt (σ 0); rw [hta1, hσα]
          · change D.target.angleAt 2 = D.model.angleAt (σ 1); rw [hta2, hσ23])
    · 
      have h23_22 : multOf D (2*Real.pi/3-α) 2 = 0 := by have := hTe2; omega
      have h13_22 : multOf D (Real.pi/3) 2 = 0 := by have := hTe2; omega
      have h23_case : (multOf D (2*Real.pi/3-α) 0 = 1 ∧ multOf D (2*Real.pi/3-α) 1 = 0) ∨
          (multOf D (2*Real.pi/3-α) 0 = 0 ∧ multOf D (2*Real.pi/3-α) 1 = 1) := by omega
      rcases h23_case with ⟨h230, h231⟩ | ⟨h230, h231⟩
      · 
        have h13_1 : multOf D (Real.pi/3) 1 = 1 := by have := hTe1; omega
        have hta0 := (hpv_val 0).2.1 h230
        have hta1 := (hpv_val 1).2.2 h13_1
        have hta2 := (hpv_val 2).1 hα2
        exact build_similar (((Equiv.swap (0:Fin 3) 1).trans (Equiv.swap 0 2)).trans σ) (fun k => by
          fin_cases k
          · change D.target.angleAt 0 = D.model.angleAt (σ 1); rw [hta0, hσ23]
          · change D.target.angleAt 1 = D.model.angleAt (σ 2); rw [hta1, hσ13]
          · change D.target.angleAt 2 = D.model.angleAt (σ 0); rw [hta2, hσα])
      · 
        have h13_0 : multOf D (Real.pi/3) 0 = 1 := by have := hTe0; omega
        have hta0 := (hpv_val 0).2.2 h13_0
        have hta1 := (hpv_val 1).2.1 h231
        have hta2 := (hpv_val 2).1 hα2
        exact build_similar ((Equiv.swap (0:Fin 3) 2).trans σ) (fun k => by
          fin_cases k
          · change D.target.angleAt 0 = D.model.angleAt (σ 2); rw [hta0, hσ13]
          · change D.target.angleAt 1 = D.model.angleAt (σ 1); rw [hta1, hσ23]
          · change D.target.angleAt 2 = D.model.angleAt (σ 0); rw [hta2, hσα])

end Erdos634.Draft.LemmaPProof
end PackMod_54_05

section PackMod_54_06
open scoped Classical

namespace Erdos634.Draft.ScaleBaseBetaFull

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.BaseBetaTargetCoord
open Erdos634.Realizable Erdos634.Draft.TheoremPConditional

private lemma isCoprime_sum_left {p q : ℤ} (hcop : IsCoprime p q) : IsCoprime (p + q) p := by
  obtain ⟨u, v, huv⟩ := hcop; exact ⟨v, u - v, by linarith⟩

private lemma isCoprime_sum_sq {p q : ℤ} (hcop : IsCoprime p q) (hodd : ¬ (2 : ℤ) ∣ p + q) :
    IsCoprime (p + q) (3 * q ^ 2 - p ^ 2) := by
  have hcp : IsCoprime (p + q) p := isCoprime_sum_left hcop
  have hcp2 : IsCoprime (p + q) 2 := by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, p + q = 2 * k + 1 := ⟨(p + q - 1) / 2, by omega⟩
    exact ⟨1, -k, by rw [hk]; ring⟩
  have hcp2p2 : IsCoprime (p + q) (2 * p ^ 2) := hcp2.mul_right hcp.pow_right
  rw [show 3 * q ^ 2 - p ^ 2 = 2 * p ^ 2 + (p + q) * (3 * (q - p)) by ring]
  exact hcp2p2.add_mul_left_right _

private lemma sq_inj_pos' {x y : ℤ} (hx : 0 < x) (hy : 0 < y) (h : x ^ 2 = y ^ 2) : x = y :=
  le_antisymm (by nlinarith) (by nlinarith)

private lemma sum_odd_of_quadratic {N : ℕ} {p q M : ℤ}
    (hN4 : (HMod.hMod (N) (4)) = 3) (hq : 0 < q) (hp : 0 < p)
    (hcop : IsCoprime p q) (hM2 : (2 : ℤ) ∣ M - N)
    (hquad : (N : ℤ) * (p + q) ^ 2 = M ^ 2 * (3 * q ^ 2 - p ^ 2)) :
    ¬ (2 : ℤ) ∣ p + q := by
  have hNodd : ¬ (2 : ℤ) ∣ (N : ℤ) := by
    intro hdvd
    have : (2 : ℕ) ∣ N := by exact_mod_cast hdvd
    have hmod2 : (HMod.hMod (N) (2)) = 0 := Nat.dvd_iff_mod_eq_zero.mp this
    omega
  have hModd : ¬ (2 : ℤ) ∣ M := by
    intro hM
    apply hNodd
    have h1 : (2 : ℤ) ∣ M := hM
    have h2 : (2 : ℤ) ∣ M - (N : ℤ) := hM2
    exact ⟨M / 2 - (M - (N : ℤ)) / 2, by
      obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2; omega⟩
  intro hpq
  obtain ⟨k, hk⟩ := hpq
  have hp_odd : ¬ (2 : ℤ) ∣ p := by
    intro hp2
    have hq2 : (2 : ℤ) ∣ q := by
      obtain ⟨a, ha⟩ := hp2; exact ⟨k - a, by omega⟩
    obtain ⟨u, v, huv⟩ := hcop
    have : (2 : ℤ) ∣ 1 := by
      obtain ⟨a, ha⟩ := hp2; obtain ⟨b, hb⟩ := hq2
      exact ⟨u * a + v * b, by rw [ha, hb] at huv; nlinarith⟩
    norm_num at this
  obtain ⟨a, ha⟩ : ∃ a : ℤ, p = 2 * a + 1 := ⟨(p - 1) / 2, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, q = 2 * b + 1 := by
    refine ⟨(q - 1) / 2, ?_⟩
    have : ¬ (2 : ℤ) ∣ q := by
      intro hq2
      exact hp_odd (by obtain ⟨c, hc⟩ := hq2; exact ⟨k - c, by omega⟩)
    omega
  obtain ⟨m, hm⟩ : ∃ m : ℤ, M = 2 * m + 1 := ⟨(M - 1) / 2, by omega⟩
  have hLHS : (4 : ℤ) ∣ (N : ℤ) * (p + q) ^ 2 := ⟨(N : ℤ) * k ^ 2, by rw [hk]; ring⟩
  obtain ⟨l, hl⟩ : ∃ l : ℤ, M ^ 2 * (3 * q ^ 2 - p ^ 2) = 4 * l + 2 := by
    rw [hm, ha, hb]
    exact ⟨2*(3*b^2+3*b-a^2-a)*(2*m^2+2*m) + (3*b^2+3*b-a^2-a) + (2*m^2+2*m), by ring⟩
  rw [hquad, hl] at hLHS; obtain ⟨d, hd⟩ := hLHS; omega

theorem scaleBaseBeta : ScaleBaseBetaStatement := by
  intro N D hN h4 h3 α β a b c r hα hrel hmod har hbr htgt
  
  obtain ⟨σ_t, ht0, ht1, _⟩ := htgt
  set D' := D.relabelTarget' σ_t
  have hD'_tgt_pts : ∀ k, D'.target.pts k = D.target.pts (σ_t k) := fun _ => rfl
  have hD'_tgt0 : D'.target.angleAt 0 = β :=
    (Row14AnyLabel.angleAt_of_pts σ_t hD'_tgt_pts 0).trans ht0
  have hD'_tgt1 : D'.target.angleAt 1 = β :=
    (Row14AnyLabel.angleAt_of_pts σ_t hD'_tgt_pts 1).trans ht1
  
  obtain ⟨s, M, hs0, hs1, hc, ha_sc, hb_sc, hM2, _, hM0, _, hMleg, hYs, hquad⟩ :=
    Row12.setup D' hα hrel hmod hD'_tgt0 hD'_tgt1
  
  have hsr : s = (r : ℝ) := mul_right_cancel₀ hc.ne' (by rw [← ha_sc, ← har])
  
  set p_i := r.num
  set q_i : ℤ := (r.den : ℤ)
  have hq_pos : (0 : ℤ) < q_i := by
    show (0 : ℤ) < (r.den : ℤ); exact_mod_cast r.pos
  have hcop_pq : IsCoprime p_i q_i := by
    rw [Int.isCoprime_iff_gcd_eq_one]; exact_mod_cast r.reduced
  have hq_r : (q_i : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
  have hr_pq : (r : ℝ) = (p_i : ℝ) / (q_i : ℝ) := by
    have h1 : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := Rat.cast_def r
    simpa [p_i, q_i, Int.cast_natCast] using h1
  have hp_pos : (0 : ℤ) < p_i := by
    have hpR : (0 : ℝ) < (p_i : ℝ) := by
      have := hs0; rw [hsr, hr_pq] at this
      have hqR : (0 : ℝ) < (q_i : ℝ) := by exact_mod_cast hq_pos
      rcases div_pos_iff.mp this with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact h1
      · linarith
    exact_mod_cast hpR
  have hp_lt_q : p_i < q_i := by
    have := hs1; rw [hsr, hr_pq] at this
    exact_mod_cast (div_lt_one (by exact_mod_cast hq_pos)).mp this
  
  have hquad_int : (N : ℤ) * (p_i + q_i) ^ 2 = M ^ 2 * (3 * q_i ^ 2 - p_i ^ 2) := by
    have hkey := hquad; rw [hsr, hr_pq] at hkey
    have hkey2 : (q_i : ℝ) ^ 2 * (((N : ℝ) + (M : ℝ) ^ 2) * ((p_i : ℝ) / q_i) ^ 2 +
        2 * N * ((p_i : ℝ) / q_i) + ((N : ℝ) - 3 * (M : ℝ) ^ 2)) = 0 := by
      rw [hkey]; ring
    have hkey3 : (N : ℝ) * (p_i + q_i) ^ 2 = (M : ℝ) ^ 2 * (3 * q_i ^ 2 - p_i ^ 2) := by
      have hq2 : (q_i : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 hq_r
      field_simp at hkey2 ⊢
      linarith only [hkey2]
    exact_mod_cast hkey3
  
  have hB_pos : (0 : ℤ) < 3 * q_i ^ 2 - p_i ^ 2 := by nlinarith [sq_nonneg p_i, sq_nonneg q_i]
  rcases FCStep2.split_of_raw hN isCoprime_one_left one_pos hB_pos (Int.ne_of_gt hM0)
      (show (N : ℤ) * (p_i + q_i) ^ 2 = M ^ 2 * 1 * (3 * q_i ^ 2 - p_i ^ 2) by
        rw [mul_one]; exact hquad_int) with ⟨u, _, hu, _⟩ | ⟨_, v, _, hBN⟩
  · 
    exfalso
    have hN2 : (2 : ℤ) ≤ (N : ℤ) := by exact_mod_cast hN.two_le
    have hu2 := sq_nonneg u
    rcases eq_or_lt_of_le hu2 with h | h
    · have : u = 0 := by nlinarith [sq_nonneg u]
      simp [this] at hu
    · nlinarith
  · 
    have hpq_pos : (0 : ℤ) < p_i + q_i := by linarith [hp_pos, hq_pos]
    have hpq_sq : (p_i + q_i) ^ 2 = M ^ 2 * v ^ 2 := by
      have hN_ne0 : (N : ℤ) ≠ 0 := (show (0 : ℤ) < N from by exact_mod_cast hN.pos).ne'
      exact mul_left_cancel₀ hN_ne0 (by rw [hquad_int, hBN]; ring)
    
    have hpq_odd : ¬ (2 : ℤ) ∣ p_i + q_i :=
      sum_odd_of_quadratic h4 hq_pos hp_pos hcop_pq hM2 hquad_int
    
    have hcop_pq_B : IsCoprime (p_i + q_i) (3 * q_i ^ 2 - p_i ^ 2) :=
      isCoprime_sum_sq hcop_pq hpq_odd
    
    have hcop_pq_v2 : IsCoprime (p_i + q_i) (v ^ 2) :=
      hcop_pq_B.of_isCoprime_of_dvd_right ⟨(N : ℤ), by rw [hBN]; ring⟩
    
    have hv2_dvd_pq : (v ^ 2) ∣ (p_i + q_i) := by
      obtain ⟨u, w, huw⟩ := hcop_pq_v2
      refine ⟨u * M ^ 2 + w * (p_i + q_i), ?_⟩
      have step : v ^ 2 * (u * M ^ 2 + w * (p_i + q_i))
          = (p_i + q_i) * (u * (p_i + q_i) + w * v ^ 2) := by
        linear_combination -u * hpq_sq
      linarith [show (p_i + q_i) * (u * (p_i + q_i) + w * v ^ 2) = p_i + q_i by
        rw [huw]; ring]
    
    have hv2_one : v ^ 2 = 1 := by
      have hdvd : v ^ 2 ∣ 1 := by
        obtain ⟨k, hk⟩ := hv2_dvd_pq
        obtain ⟨u, w, huw⟩ := hcop_pq_v2
        exact ⟨u * k + w, by
          have : v ^ 2 * (u * k + w) = u * (p_i + q_i) + w * v ^ 2 := by
            rw [hk]; ring
          linarith [huw]⟩
      have hnn : 0 ≤ v ^ 2 := sq_nonneg v
      have hne : v ^ 2 ≠ 0 := by
        intro h; simp only [h, mul_zero] at hBN; linarith [hB_pos]
      have hle : v ^ 2 ≤ 1 := Int.le_of_dvd one_pos hdvd
      omega
    
    have hMeq : M = p_i + q_i := by
      have hpq_sq_M : (p_i + q_i) ^ 2 = M ^ 2 := by rw [hpq_sq, hv2_one, mul_one]
      exact (sq_inj_pos' hpq_pos hM0 hpq_sq_M).symm
    
    set e_n : ℕ := p_i.natAbs
    set f_n : ℕ := q_i.natAbs
    have he_pos : 0 < e_n := Int.natAbs_pos.mpr (Int.ne_of_gt hp_pos)
    have he_int : (e_n : ℤ) = p_i := Int.natAbs_of_nonneg hp_pos.le
    have hf_int : (f_n : ℤ) = q_i := Int.natAbs_of_nonneg hq_pos.le
    have hef_lt : e_n < f_n := by
      have : (e_n : ℤ) < (f_n : ℤ) := by rw [he_int, hf_int]; exact hp_lt_q
      exact_mod_cast this
    have hcop_nat : Nat.Coprime e_n f_n := by
      show Nat.Coprime p_i.natAbs q_i.natAbs
      rw [Nat.Coprime]; exact_mod_cast r.reduced
    have he_cast : (e_n : ℝ) = (p_i : ℝ) := by exact_mod_cast he_int
    have hf_cast : (f_n : ℝ) = (q_i : ℝ) := by exact_mod_cast hf_int
    
    
    have hmod' : D'.model.ThreeAlphaData α β a b c := hmod
    obtain ⟨σ_mdl, _, ho_a0, _, ho_b1, _, ho_c2⟩ := hmod'
    set scale_r := (f_n : ℝ) ^ 2 / c
    have hscale_pos : 0 < scale_r := div_pos (by positivity) hc
    let D_sc := scaleDissection (D'.model.pts 0) scale_r hscale_pos.ne' D'
    let D'' := D_sc.relabelModel σ_mdl
    have hoppLen : ∀ k : Fin 3, D''.model.oppLen k =
        scale_r * D'.model.oppLen (σ_mdl k) := fun k => by
      have heq : D''.model.oppLen k = D_sc.model.oppLen (σ_mdl k) :=
        Row14AnyLabel.oppLen_of_pts σ_mdl (fun _ => rfl) k
      rw [heq]
      unfold Tri.oppLen
      rw [scaleDissection_model_pts, scaleDissection_model_pts, homothetyEquiv_dist,
          abs_of_nonneg (le_of_lt hscale_pos)]
    have hso : ∀ (T : Tri) (k : Fin 3), sideOpp T k = T.oppLen k := fun _ _ => rfl
    have hm0 : sideOpp D''.model 0 = (e_n : ℝ) * f_n := by
      rw [hso, hoppLen 0, ho_a0, ha_sc,
          show scale_r = (f_n : ℝ) ^ 2 / c from rfl, hsr, hr_pq, hf_cast, he_cast]
      field_simp
    have hm1 : sideOpp D''.model 1 = (f_n : ℝ) ^ 2 - (e_n : ℝ) ^ 2 := by
      rw [hso, hoppLen 1, ho_b1, hb_sc,
          show scale_r = (f_n : ℝ) ^ 2 / c from rfl, hsr, hr_pq, hf_cast, he_cast]
      field_simp
    have hm2 : sideOpp D''.model 2 = (f_n : ℝ) ^ 2 := by
      rw [hso, hoppLen 2, ho_c2, show scale_r = (f_n : ℝ) ^ 2 / c from rfl, hf_cast]
      field_simp
    
    
    have hD''_tpts : ∀ k, D''.target.pts k =
        homothetyEquiv (D'.model.pts 0) scale_r hscale_pos.ne' (D'.target.pts k) :=
      fun _ => rfl
    set X := D'.target.oppLen 0
    have hX1 : D'.target.oppLen 1 = X := by
      have hlaw := Tri.lawSin D'.target 0 1
      rw [hD'_tgt0, hD'_tgt1] at hlaw
      have hβ_pos : 0 < β := by
        have := Tri.angleAt_pos' D'.target 0; rwa [hD'_tgt0] at this
      have hβ_lt_pi : β < Real.pi := by
        have hsum := D'.target.angleAt_sum; rw [hD'_tgt0, hD'_tgt1] at hsum
        linarith [Tri.angleAt_pos' D'.target 2]
      have hs_pos : 0 < Real.sin β :=
        Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt_pi
      exact mul_left_cancel₀ hs_pos.ne' hlaw
    have hX_cq : X = c * (q_i : ℝ) := by
      have hMeq_r : (M : ℝ) = (p_i : ℝ) + q_i := by exact_mod_cast hMeq
      have hpq_ne : (p_i : ℝ) + (q_i : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hpq_pos)
      have h1 : ((p_i : ℝ) + q_i) * c = X * (1 + (p_i : ℝ) / q_i) := by
        have := hMleg; rw [hMeq_r, hsr, hr_pq] at this; exact this
      have h2 : ((p_i : ℝ) + q_i) * (X - c * q_i) = 0 := by
        field_simp at h1; linarith
      rcases mul_eq_zero.mp h2 with h | h
      · exact absurd h hpq_ne
      · linarith
    have hX_eq : scale_r * X = (f_n : ℝ) ^ 3 := by
      rw [show scale_r = (f_n : ℝ) ^ 2 / c from rfl, hX_cq, hf_cast]
      field_simp
    have hhe : (0 : ℝ) < (e_n : ℝ) := by exact_mod_cast he_pos
    have hhef : (e_n : ℝ) < (f_n : ℝ) := by exact_mod_cast hef_lt
    have hbaseLen : baseLen (e_n : ℝ) f_n = (e_n : ℝ) * (3 * (f_n : ℝ) ^ 2 - (e_n : ℝ) ^ 2) := by
      unfold baseLen Nq; ring
    
    
    
    have hd01 : dist (D''.target.pts 0) (D''.target.pts 1) = baseLen (e_n : ℝ) f_n := by
      rw [hD''_tpts 0, hD''_tpts 1, homothetyEquiv_dist, abs_of_pos hscale_pos,
          show dist (D'.target.pts 0) (D'.target.pts 1) = D'.target.oppLen 2 from rfl]
      rw [hYs, hX_cq, show scale_r = (f_n : ℝ) ^ 2 / c from rfl, hsr, hr_pq, he_cast, hf_cast]
      unfold baseLen Nq; field_simp
    have hd12 : dist (D''.target.pts 1) (D''.target.pts 2) = (f_n : ℝ) ^ 3 := by
      have : dist (D''.target.pts 1) (D''.target.pts 2) = scale_r * X := by
        rw [hD''_tpts 1, hD''_tpts 2, homothetyEquiv_dist, abs_of_pos hscale_pos,
            show dist (D'.target.pts 1) (D'.target.pts 2) = X from rfl]
      rw [this, hX_eq]
    have hd20 : dist (D''.target.pts 2) (D''.target.pts 0) = (f_n : ℝ) ^ 3 := by
      have : dist (D''.target.pts 2) (D''.target.pts 0) = scale_r * X := by
        rw [hD''_tpts 2, hD''_tpts 0, homothetyEquiv_dist, abs_of_pos hscale_pos,
            show dist (D'.target.pts 2) (D'.target.pts 0) = D'.target.oppLen 1 from rfl,
            hX1]
      rw [this, hX_eq]
    have htgt_cong : D''.target.Congruent
        (baseBetaTarget (e_n : ℝ) f_n (by exact_mod_cast he_pos) (by exact_mod_cast hef_lt)) :=
      SssCongruent.congruent_of_dist_three
        (by rw [hd01, baseBetaTarget_dist_base hhe hhef]; exact hbaseLen)
        (by rw [hd12, baseBetaTarget_dist_leg₁ hhe hhef])
        (by rw [hd20, dist_comm, baseBetaTarget_dist_leg₀ hhe hhef])
    exact ⟨e_n, f_n, he_pos, hef_lt, hcop_nat, N, D'', htgt_cong, hm0, hm1, hm2⟩

end Erdos634.Draft.ScaleBaseBetaFull
end PackMod_54_06

section PackMod_54_07
open scoped Classical

namespace Erdos634.Draft.G3CAng

open Erdos634.Geometry Erdos634.Draft.G3CCert Erdos634.Draft.TheoremPConditional
open Erdos634.Draft.FluxPaperWitness (cos_cornerAngle' cornerAngle_mem')

theorem dist_toPt_nat (p q : LP) (s : ℕ) (h : d2 p q = (s : ℤ) ^ 2) :
    dist (toPt p) (toPt q) = (s : ℝ) := by
  have h1 := dist_sq_toPt p q
  rw [h] at h1
  push_cast at h1
  exact (pow_left_inj₀ dist_nonneg (Nat.cast_nonneg s) two_ne_zero).mp h1

theorem oppLen_triOf (t : LT) (h : 0 < cross t.1 t.2.1 t.2.2) (k : Fin 3) :
    (triOf t h).oppLen k = dist (toPt (vtx t (k + 1))) (toPt (vtx t (k + 2))) := by
  unfold Tri.oppLen
  rw [triOf_pts, triOf_pts]

theorem oppLen_pos (T : Tri) (k : Fin 3) : 0 ≤ T.oppLen k := dist_nonneg

theorem cos_angleAt_opp (T : Tri) (j : Fin 3) (h1 : 0 < T.oppLen (j + 1)) (h2 : 0 < T.oppLen (j + 2)) :
    Real.cos (T.angleAt j) =
      (T.oppLen (j + 1) ^ 2 + T.oppLen (j + 2) ^ 2 - T.oppLen j ^ 2) / (2 * T.oppLen (j + 1) * T.oppLen (j + 2)) := by
  have key : ∀ p q r : Plane, 0 < dist q r → 0 < dist p q → 
      Real.cos (cornerAngle p q r) = (dist q r ^ 2 + dist p q ^ 2 - dist p r ^ 2) / (2 * dist q r * dist p q) := by
    intro p q r hqr hpq
    have hp : p ≠ q := dist_pos.mp hpq
    have hr : r ≠ q := by intro e; rw [e, dist_self] at hqr; exact lt_irrefl _ hqr
    rw [cos_cornerAngle' hp hr, dist_comm r q]
    have : dist q r = dist r q := dist_comm q r
    rw [this]; ring_nf
  have c01 : dist (T.pts 1) (T.pts 0) = dist (T.pts 0) (T.pts 1) := dist_comm _ _
  have c02 : dist (T.pts 2) (T.pts 0) = dist (T.pts 0) (T.pts 2) := dist_comm _ _
  have c12 : dist (T.pts 2) (T.pts 1) = dist (T.pts 1) (T.pts 2) := dist_comm _ _
  fin_cases j <;> simp only [Tri.angleAt, Tri.oppLen] at h1 h2 ⊢ <;>
    simp only [show (0:Fin 3) + 1 = 1 from rfl, show (0:Fin 3) + 2 = 2 from rfl,
      show (1:Fin 3) + 1 = 2 from rfl, show (1:Fin 3) + 2 = 0 from rfl,
      show (2:Fin 3) + 1 = 0 from rfl, show (2:Fin 3) + 2 = 1 from rfl,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h1 h2 ⊢
  · rw [key (T.pts 1) (T.pts 0) (T.pts 2) (by rwa [dist_comm]) (by rwa [c01, dist_comm] at *), c01, dist_comm (T.pts 0) (T.pts 2), c02]
  · rw [key (T.pts 2) (T.pts 1) (T.pts 0) (by rwa [dist_comm]) (by rwa [c12, dist_comm] at *), c12, c01]
  · rw [key (T.pts 0) (T.pts 2) (T.pts 1) (by rwa [dist_comm]) (by rwa [c02, dist_comm] at *), c02, c12]

theorem angle_eq_of_cos {T U : Tri} (j k : Fin 3) (h : Real.cos (T.angleAt j) = Real.cos (U.angleAt k)) :
    T.angleAt j = U.angleAt k :=
  Real.injOn_cos (cornerAngle_mem' _ _ _) (cornerAngle_mem' _ _ _) h

theorem perm_cases (σ : Equiv.Perm (Fin 3)) :
    ((σ 0 + 1 = σ 1 ∧ σ 0 + 2 = σ 2) ∨ (σ 0 + 1 = σ 2 ∧ σ 0 + 2 = σ 1)) ∧
    ((σ 1 + 1 = σ 0 ∧ σ 1 + 2 = σ 2) ∨ (σ 1 + 1 = σ 2 ∧ σ 1 + 2 = σ 0)) ∧
    ((σ 2 + 1 = σ 0 ∧ σ 2 + 2 = σ 1) ∨ (σ 2 + 1 = σ 1 ∧ σ 2 + 2 = σ 0)) := by
  revert σ; decide

theorem cos_s0 (T : Tri) (σ : Equiv.Perm (Fin 3)) (h1 : 0 < T.oppLen (σ 1)) (h2 : 0 < T.oppLen (σ 2)) :
    Real.cos (T.angleAt (σ 0)) =
      (T.oppLen (σ 1) ^ 2 + T.oppLen (σ 2) ^ 2 - T.oppLen (σ 0) ^ 2) / (2 * T.oppLen (σ 1) * T.oppLen (σ 2)) := by
  rcases (perm_cases σ).1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have := cos_angleAt_opp T (σ 0) (by rw [e1]; exact h1) (by rw [e2]; exact h2)
    rw [e1, e2] at this; exact this
  · have := cos_angleAt_opp T (σ 0) (by rw [e1]; exact h2) (by rw [e2]; exact h1)
    rw [e1, e2] at this; rw [this]; ring

theorem cos_s1 (T : Tri) (σ : Equiv.Perm (Fin 3)) (h0 : 0 < T.oppLen (σ 0)) (h2 : 0 < T.oppLen (σ 2)) :
    Real.cos (T.angleAt (σ 1)) =
      (T.oppLen (σ 0) ^ 2 + T.oppLen (σ 2) ^ 2 - T.oppLen (σ 1) ^ 2) / (2 * T.oppLen (σ 0) * T.oppLen (σ 2)) := by
  rcases (perm_cases σ).2.1 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have := cos_angleAt_opp T (σ 1) (by rw [e1]; exact h0) (by rw [e2]; exact h2)
    rw [e1, e2] at this; exact this
  · have := cos_angleAt_opp T (σ 1) (by rw [e1]; exact h2) (by rw [e2]; exact h0)
    rw [e1, e2] at this; rw [this]; ring

theorem cos_s2 (T : Tri) (σ : Equiv.Perm (Fin 3)) (h0 : 0 < T.oppLen (σ 0)) (h1 : 0 < T.oppLen (σ 1)) :
    Real.cos (T.angleAt (σ 2)) =
      (T.oppLen (σ 0) ^ 2 + T.oppLen (σ 1) ^ 2 - T.oppLen (σ 2) ^ 2) / (2 * T.oppLen (σ 0) * T.oppLen (σ 1)) := by
  rcases (perm_cases σ).2.2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · have := cos_angleAt_opp T (σ 2) (by rw [e1]; exact h0) (by rw [e2]; exact h1)
    rw [e1, e2] at this; exact this
  · have := cos_angleAt_opp T (σ 2) (by rw [e1]; exact h1) (by rw [e2]; exact h0)
    rw [e1, e2] at this; rw [this]; ring

theorem irrPi_of_cos (α : ℝ) (q : ℚ) (hc : Real.cos α = q) (h0 : q ≠ 0) (h1 : q ≠ 1) (h2 : q ≠ -1)
    (h3 : q ≠ 1 / 2) (h4 : q ≠ -1 / 2) : IrrPi α := by
  intro hr
  have hmem := niven hr ⟨q, hc⟩
  rw [hc] at hmem
  have h0' : (q : ℝ) ≠ 0 := by exact_mod_cast h0
  have h1' : (q : ℝ) ≠ 1 := by exact_mod_cast h1
  have h2' : (q : ℝ) ≠ -1 := by exact_mod_cast h2
  have h3' : (q : ℝ) ≠ 1 / 2 := fun e => h3 (by exact_mod_cast (show ((q:ℚ):ℝ) = ((1/2:ℚ):ℝ) by rw [e]; norm_num))
  have h4' : (q : ℝ) ≠ -1 / 2 := fun e => h4 (by exact_mod_cast (show ((q:ℚ):ℝ) = ((-1/2:ℚ):ℝ) by rw [e]; norm_num))
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  rcases hmem with h | h | h | h | h
  all_goals first | exact h0' h | exact h1' h | exact h2' h | exact h3' h | exact h4' h |
    (apply h4'; linarith) | (apply h3'; linarith)

theorem sum_perm (T : Tri) (σ : Equiv.Perm (Fin 3)) :
    T.angleAt (σ 0) + T.angleAt (σ 1) + T.angleAt (σ 2) = Real.pi := by
  have hs := T.angleAt_sum
  have := Equiv.sum_comp σ (fun x => T.angleAt x)
  simp only [Fin.sum_univ_three] at this
  linarith

theorem tp_angles (T : Tri) (σ : Equiv.Perm (Fin 3)) (lam a b c : ℝ) (hl : 0 < lam) (ha : 0 < a) (hb : 0 < b)
    (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (o0 : T.oppLen (σ 0) = lam * a) (o1 : T.oppLen (σ 1) = lam * b) (o2 : T.oppLen (σ 2) = lam * c) :
    T.angleAt (σ 2) = 2 * Real.pi / 3 ∧ T.angleAt (σ 1) = Real.pi / 3 - T.angleAt (σ 0) := by
  have a2 : T.angleAt (σ 2) = 2 * Real.pi / 3 := by
    have hcos : Real.cos (T.angleAt (σ 2)) = -1 / 2 := by
      rw [cos_s2 T σ (by rw [o0]; positivity) (by rw [o1]; positivity), o0, o1, o2]
      have : (lam * a) ^ 2 + (lam * b) ^ 2 - (lam * c) ^ 2 = lam ^ 2 * (-(a * b)) := by
        have : (lam * c) ^ 2 = lam ^ 2 * c ^ 2 := by ring
        rw [this, hc2]; ring
      rw [this]; field_simp
    have hc' : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
      norm_num
    have hpi := Real.pi_pos
    exact Real.injOn_cos (cornerAngle_mem' _ _ _) ⟨by positivity, by linarith⟩ (hcos.trans hc'.symm)
  have hsum := sum_perm T σ
  exact ⟨a2, by rw [a2] at hsum; linarith⟩

theorem tp_data (T : Tri) (σ : Equiv.Perm (Fin 3)) (lam a b c : ℝ) (hl : 0 < lam) (ha : 0 < a) (hb : 0 < b)
    (hc2 : c ^ 2 = a ^ 2 + a * b + b ^ 2)
    (o0 : T.oppLen (σ 0) = lam * a) (o1 : T.oppLen (σ 1) = lam * b) (o2 : T.oppLen (σ 2) = lam * c) :
    T.TwoPiThreeData (T.angleAt (σ 0)) (lam * a) (lam * b) (lam * c) := by
  obtain ⟨h2, h1⟩ := tp_angles T σ lam a b c hl ha hb hc2 o0 o1 o2
  exact ⟨σ, rfl, o0, h1, o1, h2, o2⟩

theorem sixty_angles (T : Tri) (σ : Equiv.Perm (Fin 3)) (lam a b c : ℝ) (hl : 0 < lam) (ha : 0 < a) (hb : 0 < b)
    (hc2 : c ^ 2 = a ^ 2 + b ^ 2 - a * b)
    (o0 : T.oppLen (σ 0) = lam * a) (o1 : T.oppLen (σ 1) = lam * b) (o2 : T.oppLen (σ 2) = lam * c) :
    T.angleAt (σ 2) = Real.pi / 3 ∧ T.angleAt (σ 1) = 2 * Real.pi / 3 - T.angleAt (σ 0) := by
  have a2 : T.angleAt (σ 2) = Real.pi / 3 := by
    have hcos : Real.cos (T.angleAt (σ 2)) = 1 / 2 := by
      rw [cos_s2 T σ (by rw [o0]; positivity) (by rw [o1]; positivity), o0, o1, o2]
      have : (lam * a) ^ 2 + (lam * b) ^ 2 - (lam * c) ^ 2 = lam ^ 2 * (a * b) := by
        have : (lam * c) ^ 2 = lam ^ 2 * c ^ 2 := by ring
        rw [this, hc2]; ring
      rw [this]; field_simp
    have hpi := Real.pi_pos
    exact Real.injOn_cos (cornerAngle_mem' _ _ _) ⟨by positivity, by linarith⟩
      (hcos.trans Real.cos_pi_div_three.symm)
  have hsum := sum_perm T σ
  exact ⟨a2, by rw [a2] at hsum; linarith⟩

theorem sixty_data (T : Tri) (σ : Equiv.Perm (Fin 3)) (lam a b c : ℝ) (hl : 0 < lam) (ha : 0 < a) (hb : 0 < b)
    (hc2 : c ^ 2 = a ^ 2 + b ^ 2 - a * b)
    (o0 : T.oppLen (σ 0) = lam * a) (o1 : T.oppLen (σ 1) = lam * b) (o2 : T.oppLen (σ 2) = lam * c) :
    T.SixtyData (T.angleAt (σ 0)) (lam * a) (lam * b) (lam * c) := by
  obtain ⟨h2, h1⟩ := sixty_angles T σ lam a b c hl ha hb hc2 o0 o1 o2
  exact ⟨σ, rfl, o0, h1, o1, h2, o2⟩

end Erdos634.Draft.G3CAng
end PackMod_54_07

section PackMod_54_08
open scoped Classical

namespace Erdos634.Geometry

open Erdos634.Draft.TheoremPConditional
open A1Field (sin_angle_pos)

theorem cos_alpha_of_TwoPiThree (T : Tri) {α a b c : ℝ}
    (h : T.TwoPiThreeData α a b c) :
    Real.cos α = (a + 2 * b) / (2 * c) ∧ 0 < c ∧ 0 < a ∧ 0 < b := by
  obtain ⟨σ, hα0, ha, hα1, hb, hγ, hc⟩ := h
  have ha0 : 0 < a := ha ▸ T.oppLen_pos (σ 0)
  have hb0 : 0 < b := hb ▸ T.oppLen_pos (σ 1)
  have hc0 : 0 < c := hc ▸ T.oppLen_pos (σ 2)
  
  have hlc : c ^ 2 = a ^ 2 + a * b + b ^ 2 := by
    have hl := T.lawCos_perm σ
    rw [ha, hb, hc, hγ,
        show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_three] at hl
    linarith
  
  have hsum1 : T.oppLen (σ 0 + 1) + T.oppLen (σ 0 + 2) = b + c := by
    have s1 := T.sum_rot 1 (σ 0)
    have s2 := T.sum_perm 1 σ
    simp only [pow_one] at s1 s2
    rw [ha, hb, hc] at s2
    rw [ha] at s1
    linarith
  have hsum2 : T.oppLen (σ 0 + 1) ^ 2 + T.oppLen (σ 0 + 2) ^ 2 = b ^ 2 + c ^ 2 := by
    have s1 := T.sum_rot 2 (σ 0)
    have s2 := T.sum_perm 2 σ
    rw [ha, hb, hc] at s2
    rw [ha] at s1
    linarith
  
  have hprod : T.oppLen (σ 0 + 1) * T.oppLen (σ 0 + 2) = b * c := by
    nlinarith [sq_nonneg (T.oppLen (σ 0 + 1) - T.oppLen (σ 0 + 2)),
               T.oppLen_pos (σ 0 + 1), T.oppLen_pos (σ 0 + 2)]
  
  have hla : a ^ 2 = b ^ 2 + c ^ 2 - 2 * b * c * Real.cos α := by
    have hl := T.lawCos (σ 0)
    rw [ha, hα0] at hl
    linear_combination hl + hsum2 - 2 * Real.cos α * hprod
  
  have h_rhs : b ^ 2 + c ^ 2 - a ^ 2 = b * (a + 2 * b) := by linear_combination hlc
  have h1 : 2 * b * c * Real.cos α = b * (a + 2 * b) := by linarith [hla, h_rhs]
  refine ⟨?_, hc0, ha0, hb0⟩
  rw [eq_div_iff (by positivity : (2 : ℝ) * c ≠ 0)]
  exact mul_left_cancel₀ hb0.ne'
    (show b * (Real.cos α * (2 * c)) = b * (a + 2 * b) by linear_combination h1)

theorem base_alpha_of_isoTP {N : ℕ} (D : CongruentDissection N) {α a b c : ℝ}
    (hm : D.model.TwoPiThreeData α a b c)
    (ht : TgtAngles D α α (α + 3 * (Real.pi / 3 - α))) :
    ∃ μ > 0, D.target.BaseAlphaData α a b c μ := by
  obtain ⟨cos_eq, hc0, ha0, hb0⟩ := cos_alpha_of_TwoPiThree D.model hm
  obtain ⟨σ, htα0, htα1, htα2⟩ := ht
  
  have hsin_α_pos : 0 < Real.sin α := by
    have := sin_angle_pos D.target (σ 0)
    rwa [htα0] at this
  
  have hls01 := D.target.lawSin (σ 0) (σ 1)
  rw [htα0, htα1] at hls01
  have hoppL01 : D.target.oppLen (σ 1) = D.target.oppLen (σ 0) :=
    mul_left_cancel₀ hsin_α_pos.ne' hls01
  
  have hangle2 : D.target.angleAt (σ 2) = Real.pi - 2 * α := by rw [htα2]; ring
  
  have hsin2 : Real.sin (D.target.angleAt (σ 2)) = 2 * Real.sin α * Real.cos α := by
    rw [hangle2, Real.sin_pi_sub, Real.sin_two_mul]
  
  have hls02 := D.target.lawSin (σ 0) (σ 2)
  rw [htα0, hsin2] at hls02
  
  have hoppL2 : D.target.oppLen (σ 2) = 2 * Real.cos α * D.target.oppLen (σ 0) :=
    mul_left_cancel₀ hsin_α_pos.ne' (by linear_combination hls02)
  
  have hoppL0_pos : 0 < D.target.oppLen (σ 0) := D.target.oppLen_pos (σ 0)
  have hμ_pos : 0 < D.target.oppLen (σ 0) / c := div_pos hoppL0_pos hc0
  
  have hside0 : D.target.oppLen (σ 0) = D.target.oppLen (σ 0) / c * c :=
    (div_mul_cancel₀ (D.target.oppLen (σ 0)) hc0.ne').symm
  have hside1 : D.target.oppLen (σ 1) = D.target.oppLen (σ 0) / c * c := by
    rw [hoppL01]; exact hside0
  have hside2 : D.target.oppLen (σ 2) = D.target.oppLen (σ 0) / c * (a + 2 * b) := by
    rw [hoppL2, cos_eq]
    field_simp [hc0.ne']
  
  refine ⟨D.target.oppLen (σ 0) / c, hμ_pos, ?_⟩
  constructor
  · exact hμ_pos
  · 
    exact ⟨σ,
      by rw [htα0]; push_cast; ring,
      hside0,
      by rw [htα1]; push_cast; ring,
      hside1,
      by rw [htα2]; push_cast; ring,
      hside2⟩

end Erdos634.Geometry
end PackMod_54_08

section PackMod_54_09
open scoped Classical
open Erdos634.Geometry Erdos634.Draft.TheoremPConditional Erdos634.Draft.LemmaCAssemble

namespace Erdos634.Draft.LemmaCSimilar

theorem sides_of_angles (T M : Tri) (τ : Equiv.Perm (Fin 3))
    (h : ∀ k, T.angleAt k = M.angleAt (τ k)) :
    ∃ μ : ℝ, ∀ k, T.oppLen k = μ * M.oppLen (τ k) := by
  have hs : 0 < Real.sin (T.angleAt 0) := Erdos634.Geometry.A1Field.sin_angle_pos T 0
  have hm : 0 < M.oppLen (τ 0) := Erdos634.Geometry.Row3.RP.oppLen_pos M _
  refine ⟨T.oppLen 0 / M.oppLen (τ 0), fun k => ?_⟩
  have h1 := T.lawSin 0 k
  have h2 := M.lawSin (τ 0) (τ k)
  rw [← h 0, ← h k] at h2
  field_simp
  have : Real.sin (T.angleAt 0) * (T.oppLen k * M.oppLen (τ 0))
      = Real.sin (T.angleAt 0) * (T.oppLen 0 * M.oppLen (τ k)) := by
    linear_combination M.oppLen (τ 0) * h1 - T.oppLen 0 * h2
  exact mul_left_cancel₀ hs.ne' this

theorem perm_of_figures (T M : Tri) (α β γ : ℝ)
    (hM0 : M.angleAt 0 = α) (hM1 : M.angleAt 1 = β) (hM2 : M.angleAt 2 = γ)
    (a b c : Fin 3 → ℕ)
    (hF : ∀ k, (a k : ℝ) * α + (b k : ℝ) * β + (c k : ℝ) * γ = T.angleAt k)
    (hpos : ∀ k, 1 ≤ a k + b k + c k)
    (h0 : a 0 + a 1 + a 2 = 1) (h1 : b 0 + b 1 + b 2 = 1) (h2 : c 0 + c 1 + c 2 = 1) :
    ∃ τ : Equiv.Perm (Fin 3), ∀ k, T.angleAt k = M.angleAt (τ k) := by
  have p0 := hpos 0; have p1 := hpos 1; have p2 := hpos 2
  have fin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  let J : Fin 3 → Fin 3 := fun k => if a k = 1 then 0 else if b k = 1 then 1 else 2
  have hc : ∀ k : Fin 3, (a k = 1 ∧ b k = 0 ∧ c k = 0) ∨ (a k = 0 ∧ b k = 1 ∧ c k = 0)
      ∨ (a k = 0 ∧ b k = 0 ∧ c k = 1) := by
    have : ∀ k : Fin 3, 1 ≤ a k + b k + c k := hpos
    intro k
    rcases fin3 k with rfl | rfl | rfl <;> omega
  have hJinj : Function.Injective J := by
    intro k l hkl
    by_contra hne
    have hk := hc k; have hl := hc l
    have hkl' : k ≠ l := hne
    rcases fin3 k with rfl | rfl | rfl <;> rcases fin3 l with rfl | rfl | rfl <;>
      first | exact absurd rfl hkl' | (simp only [J] at hkl; split_ifs at hkl <;> simp_all <;> omega)
  have hθ : ∀ k, T.angleAt k = M.angleAt (J k) := by
    intro k
    have hk := hF k
    rcases hc k with ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩ | ⟨e0, e1, e2⟩
    · simp only [J, e0, if_true]; rw [← hk, e0, e1, e2, hM0]; simp
    · simp only [J, e0, e1]; simp; rw [← hk, e0, e1, e2, hM1]; simp
    · simp only [J, e0, e1]; simp; rw [← hk, e0, e1, e2, hM2]; simp
  exact ⟨Equiv.ofBijective J (Finite.injective_iff_bijective.mp hJinj), hθ⟩

theorem cfig_ne_of_notSimilar {N : ℕ} (D : CongruentDissection N) (α β γ : ℝ)
    (hmα : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hmβ : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hmγ : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (hα0 : 0 < α) (hβ0 : 0 < β) (hγ0 : 0 < γ)
    (hαπ : α < Real.pi) (hβπ : β < Real.pi) (hγπ : γ < Real.pi)
    (hns : ¬ SimilarTM D) :
    ¬ (cfig D ![α, β, γ] 0 = 1 ∧ cfig D ![α, β, γ] 1 = 1 ∧ cfig D ![α, β, γ] 2 = 1) := by
  rintro ⟨h0, h1, h2⟩
  apply hns
  have hcorner := fun kk => Erdos634.Draft.LemmaCFigures.corner_figure D α β γ hmα hmβ hmγ hαβ hαγ
    hβγ hα0 hβ0 hγ0 hαπ hβπ hγπ kk
  obtain ⟨τ, hτ⟩ := perm_of_figures D.target D.model α β γ hmα hmβ hmγ
    (fun k => cnt D α (D.target.pts k)) (fun k => cnt D β (D.target.pts k))
    (fun k => cnt D γ (D.target.pts k))
    (fun k => (hcorner k).2.1) (fun k => (hcorner k).2.2)
    (by simpa [cfig, Fin.sum_univ_three] using h0)
    (by simpa [cfig, Fin.sum_univ_three] using h1)
    (by simpa [cfig, Fin.sum_univ_three] using h2)
  obtain ⟨μ, hμ⟩ := sides_of_angles D.target D.model τ hτ
  exact ⟨μ, τ, fun k => ⟨hτ k, hμ k⟩⟩

end Erdos634.Draft.LemmaCSimilar
end PackMod_54_09

section PackMod_54_10
open scoped Classical

namespace Erdos634.Geometry

open Row14AnyLabel Erdos634.Draft.TheoremPConditional

set_option maxHeartbeats 800000 in
theorem rMinus4 : RMinus4Statement := by
  unfold RMinus4Statement
  intro N D hNp hNmod h3N α β a b c r hirr hrel hmod ha hb htgt
  
  obtain ⟨σ, hσ0, hσ1, hσ2⟩ := htgt
  
  set D' := D.relabelTarget' σ with hD'def
  have hT : ∀ k, D'.target.pts k = D.target.pts (σ k) := fun k => rfl
  
  have hP0 : D'.target.angleAt 0 = 2 * α := by
    rw [angleAt_of_pts σ hT 0, hσ0]
  have hP1 : D'.target.angleAt 1 = α := by
    rw [angleAt_of_pts σ hT 1, hσ1]
  have hP2 : D'.target.angleAt 2 = 2 * β := by
    rw [angleAt_of_pts σ hT 2, hσ2]
  
  have hmod' : D'.model.ThreeAlphaData α β a b c := hmod
  
  obtain ⟨s, S, hs0, hs1, hcpos, ha', _hb', _hX, _hZ, hSc, harea⟩ :=
    Row15.setup D' hirr hrel hmod' hP0 hP1 hP2
  
  have hsr : s = (r : ℝ) := by
    have : s * c = (r : ℝ) * c := ha'.symm.trans ha
    exact mul_right_cancel₀ hcpos.ne' this
  
  
  
  have hr_pos : 0 < (r : ℝ) := hsr ▸ hs0
  have hr_lt1 : (r : ℝ) < 1 := hsr ▸ hs1
  
  have hrnum_pos : 0 < r.num := Rat.num_pos.mpr (by exact_mod_cast hr_pos)
  
  have hrden_pos : (0 : ℤ) < r.den := by exact_mod_cast r.pos
  
  have hrnum_lt_den : r.num < r.den := by
    have hd : (0 : ℝ) < r.den := by exact_mod_cast r.pos
    have hrcast : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
      rw [Rat.cast_def]
    rw [hrcast, div_lt_one hd] at hr_lt1
    exact_mod_cast hr_lt1
  
  have hcop : IsCoprime r.num (r.den : ℤ) := Rat.isCoprime_num_den r
  
  
  
  rw [hsr] at harea
  
  
  set p : ℤ := r.num with hp_def
  set q : ℤ := (r.den : ℤ) with hq_def
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hrden_pos
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hrnum_pos
  have hrpq : (r : ℝ) = (p : ℝ) / (q : ℝ) := by
    simp [Rat.cast_def, hp_def, hq_def]
  
  
  
  have harea_int : (N : ℤ) * ((q - p) * (2 * q + p)) ^ 2 =
      S ^ 2 * (2 * q ^ 2 - p ^ 2) * (3 * q ^ 2 - p ^ 2) := by
    have hq4 : (q : ℝ) ^ 4 ≠ 0 := by positivity
    apply_fun (· * (q : ℝ) ^ 4) at harea
    have key : (N : ℝ) * ((q - p) * (2 * q + p)) ^ 2 =
        (S : ℝ) ^ 2 * (2 * q ^ 2 - p ^ 2) * (3 * q ^ 2 - p ^ 2) := by
      rw [hrpq] at harea
      field_simp at harea ⊢
      linarith
    exact_mod_cast key
  
  
  have hS_ne : S ≠ 0 := by
    intro hS0
    rw [hS0, Int.cast_zero, zero_mul] at hSc
    
    
    have h1s : 0 < 1 - s := by linarith
    have h2s : 0 < 2 + s := by linarith
    have hY : 0 < D'.target.oppLen 1 := D'.target.oppLen_pos 1
    have := mul_pos (mul_pos h1s h2s) hY
    linarith
  
  
  have hchain : N = 2 :=
    FCStep2.chain_unconditional hcop hNp hrnum_pos hrnum_lt_den hS_ne harea_int
  
  omega

end Erdos634.Geometry
end PackMod_54_10

