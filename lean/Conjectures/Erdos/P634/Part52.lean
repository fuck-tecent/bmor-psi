import Mathlib.Data.Fin.Tuple.Sort
import Conjectures.Erdos.P634.Part09
import Conjectures.Erdos.P634.Part11
import Conjectures.Erdos.P634.Part30
import Conjectures.Erdos.P634.Part35
import Conjectures.Erdos.P634.Part43
import Conjectures.Erdos.P634.Part45
import Conjectures.Erdos.P634.Part49
import Conjectures.Erdos.P634.Part51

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

section PackMod_52_01
namespace Erdos634.Draft.RowWallReal

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.HalfTurnR3R4
open Erdos634.Draft.HalfTurnR3R4Glue Erdos634.Draft.CornerAdjacency
open Erdos634.Draft.HalfTurnR3R4Order Erdos634.Draft.MirrorStripR2Real
open Erdos634.Draft.HalfTurnR4Real

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ}
variable (F : HFrame D e f α β γ)

noncomputable def Sb (F : HFrame D e f α β γ) (x : ℝ) : Set Plane :=
  {Lam F x 0, Lam F (x + ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 * (1 + cb e f)) (-(((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2)), Lam F (x + cb e f) 0}

include F in
theorem bc_cb : ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 * cb e f = 1 := by
  obtain ⟨-, hb0, hc0, -, -⟩ := consts F
  have hf0 : (f : ℝ) ≠ 0 := (f_pos' F).ne'
  rw [cb]; field_simp

theorem alpha_at_v (FC : ApexPlacement.FrameCoords F) {z : Fin N} {mz : Fin 3} {x y : ℝ}
    {U W : Plane} {S : ℝ} (hmz : (D.tile z).pts mz = Lam F x y)
    (hUW : IsFlankPair (D.tile z) mz (Lam F x y) U W) (hS : 0 < S) (hU0 : vec F 0 1 = S • U)
    (hside : cross (vec F 0 1) W * cross (vec F 0 1) (vec F (-1) 1) < 0)
    (hα : (D.tile z).localAngle (Lam F x y) = α) :
    Set.range (D.tile z).pts = {Lam F x y, Lam F (x + 1) y, Lam F x (y + 1)} ∨
      Set.range (D.tile z).pts = Xs F x y := by
  obtain ⟨ha0, hb0, hc0, hbc, hac⟩ := consts F
  have hK := K_ne F FC
  have hK2 : 0 < ((f : ℝ) ^ 2 * cross (w F) F.uL) * ((f : ℝ) ^ 2 * cross (w F) F.uL) :=
    mul_self_pos.mpr hK
  obtain ⟨hn, hopp⟩ := (corner_dataH F hmz hUW).2 hα
  have hL0 := norm_vec_01 F
  obtain ⟨hcb0, -⟩ := cb_pos F
  have hbc1 := bc_cb F
  rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · 
    right
    have hq : (0 : ℝ) < ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 := by positivity
    have hU : U = vec F 0 (((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2) := by
      rw [flank_eq hS hU0 h1 hL0 hc0, vec_smul, mul_zero, mul_one]
    have hs2 : cross (vec F 0 1) (vec F (cb e f) 0) * cross (vec F 0 1) (vec F (-1) 1) < 0 := by
      rw [cross_vec, cross_vec]; linarith only [mul_pos hcb0 hK2]
    have hUne : vec F 0 (((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2) ≠ 0 := by
      intro h; have := norm_vec_0q F hq.le; rw [h, norm_zero] at this
      have : 0 < ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 * (f : ℝ) ^ 2 := by positivity
      linarith
    have hr := ident hmz hUW hU hUne
      (by have := side_of_across hS hU0 hside hs2; rwa [hU] at this)
      (by rw [h2, norm_vec_p0 F hcb0.le, cb, div_mul_cancel₀ _ hb0.ne'])
      (by rw [hopp, dist_add_vec, zero_sub, sub_zero,
          show vec F (-cb e f) (((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2)
            = - vec F (cb e f) (-(((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2)) by
            rw [vec_neg]; norm_num, norm_neg, cb, norm_vec_swap])
    rw [hr, Xs, Lam_add_eq F (add_zero x) rfl, Lam_add_eq F rfl (add_zero y), cb]
    ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  · 
    left
    have hU : U = vec F 0 1 := by rw [flank_eq hS hU0 h1 hL0 hc0, div_self hc0.ne', one_smul]
    have hs2 : cross (vec F 0 1) (vec F 1 0) * cross (vec F 0 1) (vec F (-1) 1) < 0 := by
      rw [cross_vec, cross_vec]; linarith only [hK2]
    have hr := ident hmz hUW hU (by intro h; rw [h, norm_zero] at hL0; linarith)
      (by have := side_of_across hS hU0 hside hs2; rwa [hU] at this)
      (by rw [h2, norm_vec_10]) (by rw [hopp, dist_add_vec, zero_sub, sub_zero,
        show vec F (-1) 1 = vec F (-1) 1 from rfl, norm_vec_m11])
    rw [hr, Lam_add_eq F (add_zero x) rfl, Lam_add_eq F rfl (add_zero y)]
    ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]

theorem alpha_at_R (FC : ApexPlacement.FrameCoords F) {z : Fin N} {mz : Fin 3} {x : ℝ}
    {U W : Plane} {S : ℝ} (hmz : (D.tile z).pts mz = Lam F x 0)
    (hUW : IsFlankPair (D.tile z) mz (Lam F x 0) U W) (hS : 0 < S)
    (hU0 : vec F (1 + cb e f) (-1) = S • U)
    (hside : cross (vec F (1 + cb e f) (-1)) W * cross (vec F (1 + cb e f) (-1)) (vec F (cb e f) (-1))
      < 0)
    (hα : (D.tile z).localAngle (Lam F x 0) = α) :
    Set.range (D.tile z).pts = {Lam F x 0, Lam F (x + (1 + cb e f)) (-1), Lam F (x + 1) 0} ∨
      Set.range (D.tile z).pts = Sb F x := by
  obtain ⟨ha0, hb0, hc0, hbc, hac⟩ := consts F
  have hK := K_ne F FC
  have hK2 : 0 < ((f : ℝ) ^ 2 * cross (w F) F.uL) * ((f : ℝ) ^ 2 * cross (w F) F.uL) :=
    mul_self_pos.mpr hK
  obtain ⟨hn, hopp⟩ := (corner_dataH F hmz hUW).2 hα
  have hL0 := norm_V F
  obtain ⟨hcb0, -⟩ := cb_pos F
  have hbc1 := bc_cb F
  have hq : (0 : ℝ) < ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 := by positivity
  rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · 
    right
    have hU : U = vec F (((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 * (1 + cb e f))
        (-(((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2)) := by
      rw [flank_eq hS hU0 h1 hL0 hc0, vec_smul]; congr 1; ring
    have hs2 : cross (vec F (1 + cb e f) (-1)) (vec F (cb e f) 0) *
        cross (vec F (1 + cb e f) (-1)) (vec F (cb e f) (-1)) < 0 := by
      rw [cross_vec, cross_vec]; linarith only [mul_pos hcb0 hK2]
    have hUne : vec F (((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 * (1 + cb e f))
        (-(((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2)) ≠ 0 := by
      intro h; rw [← vec_zero F] at h; have := (vec_inj F FC h).2; linarith
    have hr := ident hmz hUW hU hUne
      (by have := side_of_across hS hU0 hside hs2; rwa [hU] at this)
      (by rw [h2, norm_vec_p0 F hcb0.le, cb, div_mul_cancel₀ _ hb0.ne'])
      (by
        rw [hopp, dist_add_vec]
        apply (norm_of_sq ha0.le _ (norm_nonneg _)).symm
        rw [norm_vec_sq, cb]
        have hf0 : (f : ℝ) ≠ 0 := (f_pos' F).ne'
        field_simp; ring)
    rw [hr, Sb, Lam_add_eq F rfl (zero_add _), Lam_add_eq F rfl (add_zero (0 : ℝ))]
  · 
    left
    have hU : U = vec F (1 + cb e f) (-1) := by
      rw [flank_eq hS hU0 h1 hL0 hc0, div_self hc0.ne', one_smul]
    have hs2 : cross (vec F (1 + cb e f) (-1)) (vec F 1 0) *
        cross (vec F (1 + cb e f) (-1)) (vec F (cb e f) (-1)) < 0 := by
      rw [cross_vec, cross_vec]; linarith only [hK2]
    have hr := ident hmz hUW hU (by intro h; rw [h, norm_zero] at hL0; linarith)
      (by have := side_of_across hS hU0 hside hs2; rwa [hU] at this)
      (by rw [h2, norm_vec_10]) (by rw [hopp, dist_add_vec,
        show 1 + cb e f - 1 = cb e f by ring, show (-1 : ℝ) - 0 = -1 by ring, norm_VP])
    rw [hr, Lam_add_eq F rfl (zero_add _), Lam_add_eq F rfl (add_zero (0 : ℝ))]

set_option maxHeartbeats 2000000 in

theorem r8_corner (L : LFrame F) (K' : ℕ) (hKf : K' + 2 ≤ f)
    (hKc : ((K' + 1 : ℕ) : ℝ) * (f : ℝ) ^ 2 < (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2))
    (hT2 : ∀ i t, i + t + 1 ≤ K' + 1 → Present D (T2c F i t))
    (hK2 : ∀ i t, i + t + 2 ≤ K' + 1 → Present D (Kc F i t))
    (hUp : ∀ i t, i + t + 1 ≤ K' + 1 → Present D (Up F i t))
    (hDn : ∀ i t, i + t + 2 ≤ K' + 1 → Present D (Dn F i t)) :
    (Present D (Kc F 0 K') ∧ Present D (Dn F K' 0) ∧
        (Present D {Lam F ((K' : ℝ) + 1) 0, Lam F ((K' : ℝ) + 1 + (1 + cb e f)) (-1),
            Lam F ((K' : ℝ) + 1 + 1) 0} ∨ Present D (Sb F ((K' : ℝ) + 1))) ∧
        (Present D (Up F (K' + 1) 0) ∨ Present D (Xs F ((K' : ℝ) + 1) 0))) ∨
    (MirT2 F (K' + 1) 0 ∧ Present D (Dn F K' 0)) ∨
    (Present D (Kc F 0 K') ∧ MirUp F K' 0) := by
  classical
  have FC := L.FC
  obtain ⟨ha0, hb0, hc0, hbc, hac⟩ := consts F
  obtain ⟨hcb0, hcb1⟩ := cb_pos F
  have hK := K_ne F FC
  have hK2' : 0 < ((f : ℝ) ^ 2 * cross (w F) F.uL) * ((f : ℝ) ^ 2 * cross (w F) F.uL) :=
    mul_self_pos.mpr hK
  have hKR : (K' : ℝ) + 2 ≤ f := by exact_mod_cast hKf
  have hcol : Present D (Col F K') := by rw [Col_T2c F]; exact hT2 0 K' (by omega)
  obtain ⟨-, a2, -⟩ := r8_ad F L K' hKf hKc hT2 hK2 (hUp K' 0 (by omega))
  obtain ⟨-, r2, -⟩ := r8_row F L K' hKf hUp hDn hcol
  have hX : Lam F ((K' : ℝ) + 1) 0 ∈ interior D.target.carrier :=
    Lam_interior F FC (by positivity) le_rfl (by linarith)
  
  obtain ⟨iT, hrT⟩ := hT2 0 K' (by omega)
  have rT : Set.range (D.tile iT).pts = {Lam F ((K' : ℝ) + 1) 0, Lam F K' 0,
      Lam F ((K' : ℝ) + 1 + cb e f) (-1)} := by
    rw [hrT, ← Col_T2c F, Col_eq F FC]; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  have gT : (D.tile iT).localAngle (Lam F ((K' : ℝ) + 1) 0) = γ := by
    apply (angle_of_range F rT).2.2
    rw [dist_Lam, show (K' : ℝ) - ((K' : ℝ) + 1 + cb e f) = -(1 + cb e f) by ring,
      show (0 : ℝ) - -1 = 1 by ring,
      show vec F (-(1 + cb e f)) 1 = - vec F (1 + cb e f) (-1) by rw [vec_neg]; norm_num,
      norm_neg, norm_V]
  obtain ⟨iU, hrU⟩ := hUp K' 0 (by omega)
  have rU : Set.range (D.tile iU).pts = {Lam F ((K' : ℝ) + 1) 0, Lam F K' 0, Lam F K' 1} := by
    rw [hrU]; simp only [Up, Nat.cast_zero, zero_add]
    ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  have gU : (D.tile iU).localAngle (Lam F ((K' : ℝ) + 1) 0) = γ := by
    have := (Up_angles F hrU).2.1; simp only [Nat.cast_zero] at this; exact this
  have hTU : iT ≠ iU := (ne_of_range rU rT (p := Lam F K' 1) mem3_3
    (not_mem3 F FC (Or.inr (by norm_num)) (Or.inr (by norm_num)) (Or.inr (by norm_num)))).symm
  obtain ⟨E1, E2⟩ := interior_card_eqs D F.hAng F.hM.hα' F.hM.hβ' F.hM.hγ' hX
  have cT := card_two hTU gT gU
  
  have eA := a2 0 K' (by omega)
  have eR := r2 K' 0 (by omega)
  
  have hX0 : Lam F ((K' : ℝ) + 1) 0 = Lam F (((K' + 1 : ℕ) : ℝ) + ((0 : ℕ) : ℝ) * cb e f)
      (-((0 : ℕ) : ℝ)) := by push_cast; simp
  rcases eA with ⟨iK, hrK⟩ | ⟨M, hM, iM, hrM⟩ <;> rcases eR with ⟨iD, hrD⟩ | ⟨G, hG, iG, hrG⟩
  · 
    left
    have rK := Kc_range F FC (by omega : 0 + K' + 1 = K' + 1) hrK
    push_cast at rK
    simp only [zero_mul, add_zero, zero_add, neg_zero, one_mul] at rK
    have rK' : Set.range (D.tile iK).pts = {Lam F ((K' : ℝ) + 1) 0,
        Lam F ((K' : ℝ) + 1 + cb e f) (-1), Lam F ((K' : ℝ) + 1 + 1 + cb e f) (-1)} := by
      rw [rK]; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
    have gK : (D.tile iK).localAngle (Lam F ((K' : ℝ) + 1) 0) = β := by
      have := (Kc_angles F FC (by omega : 0 + K' + 1 = K' + 1) hrK).2.1
      rw [hX0]; exact this
    have rD : Set.range (D.tile iD).pts = {Lam F ((K' : ℝ) + 1) 0, Lam F K' 1,
        Lam F ((K' : ℝ) + 1) 1} := by
      rw [hrD]; simp only [Dn, Nat.cast_zero, zero_add]
    have gD : (D.tile iD).localAngle (Lam F ((K' : ℝ) + 1) 0) = β := by
      have := (Dn_angles F hrD).1; simp only [Nat.cast_zero] at this; exact this
    have hKD : iK ≠ iD := ne_of_range rK' rD (p := Lam F ((K' : ℝ) + 1 + cb e f) (-1)) mem3_2
      (not_mem3 F FC (Or.inr (by norm_num)) (Or.inr (by norm_num)) (Or.inr (by norm_num)))
    have cB := card_two hKD gK gD
    have hns : ∀ z, (D.tile z).localAngle (Lam F ((K' : ℝ) + 1) 0) ≠ Real.pi ∧
        (D.tile z).localAngle (Lam F ((K' : ℝ) + 1) 0) ≠ 2 * Real.pi :=
      count_gg F hX hTU gT gU
    have cG2 : ({i | (D.tile i).localAngle (Lam F ((K' : ℝ) + 1) 0) = γ} : Finset (Fin N)).card
        ≤ 2 := by omega
    have cB2 : ({i | (D.tile i).localAngle (Lam F ((K' : ℝ) + 1) 0) = β} : Finset (Fin N)).card
        ≤ 2 := by omega
    refine ⟨⟨iK, hrK⟩, ⟨iD, hrD⟩, ?_, ?_⟩
    · 
      obtain ⟨mK, hmK, hflK⟩ := flank_of_range rK'
      rw [Lam_sub_eq F (by ring : ((K' : ℝ) + 1 + cb e f) - ((K' : ℝ) + 1) = cb e f)
          (by ring : (-1 : ℝ) - 0 = -1),
        Lam_sub_eq F (by ring : ((K' : ℝ) + 1 + 1 + cb e f) - ((K' : ℝ) + 1) = 1 + cb e f)
          (by ring : (-1 : ℝ) - 0 = -1)] at hflK
      have hflK' : IsFlankPair (D.tile iK) mK (Lam F ((K' : ℝ) + 1) 0) (vec F (1 + cb e f) (-1))
          (vec F (cb e f) (-1)) := by
        rcases hflK with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · right; exact ⟨h2, h1⟩
        · left; exact ⟨h2, h1⟩
      obtain ⟨z, hzK, -, hcz⟩ := flank_neighbour_dissection D.toDissection hX hmK hflK'
      rcases hcz with ⟨mz, hmz, U, W, hUW, S, hS, hU0, hside⟩ | ⟨m', hm0, hmpos, hcr, -⟩
      swap
      · exact (hedge_of_ns hns _ z m' hm0 hmpos hcr).elim
      have hang := localAngle_at_own_vertex_mem D α β γ F.hM.hα' F.hM.hβ' F.hM.hγ' z mz
      rw [hmz] at hang
      rcases hang with hz | hz | hz
      · rcases alpha_at_R F FC hmz hUW hS hU0 hside hz with h | h
        · left; exact ⟨z, h⟩
        · right; exact ⟨z, h⟩
      · exfalso
        rcases mem_of_card_two hKD gK gD cB2 hz with h | h
        · exact hzK h
        · exact ne_of_flank_lam F FC hmz hUW hS hU0 rD (d1 := -1) (e1 := 1) (d2 := 0) (e2 := 1)
            (by ring) (by ring) (by ring) (by ring) (fun S' hS' h1 h2 => by linarith)
            (fun S' hS' h1 h2 => by nlinarith only [h1, h2, hS', hcb0, hcb1, mul_pos hS' hcb0]) h
      · exfalso
        rcases mem_of_card_two hTU gT gU cG2 hz with h | h
        · exact ne_of_flank_lam F FC hmz hUW hS hU0 rT (d1 := -1) (e1 := 0) (d2 := cb e f)
            (e2 := -1) (by ring) (by ring) (by ring) (by ring) (fun S' hS' h1 h2 => by nlinarith only [h1, h2, hS', hcb0, hcb1, mul_pos hS' hcb0])
            (fun S' hS' h1 h2 => by nlinarith only [h1, h2, hS', hcb0, hcb1, mul_pos hS' hcb0]) h
        · exact ne_of_flank_lam F FC hmz hUW hS hU0 rU (d1 := -1) (e1 := 0) (d2 := -1) (e2 := 1)
            (by ring) (by ring) (by ring) (by ring) (fun S' hS' h1 h2 => by nlinarith only [h1, h2, hS', hcb0, hcb1, mul_pos hS' hcb0])
            (fun S' hS' h1 h2 => by nlinarith only [h1, h2, hS', hcb0, hcb1, mul_pos hS' hcb0]) h
    · 
      have rD' : Set.range (D.tile iD).pts = {Lam F ((K' : ℝ) + 1) 0, Lam F ((K' : ℝ) + 1) 1,
          Lam F K' 1} := by
        rw [rD]; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
      obtain ⟨mD, hmD, hflD⟩ := flank_of_range rD'
      rw [Lam_sub_eq F (by ring : ((K' : ℝ) + 1) - ((K' : ℝ) + 1) = 0)
          (by ring : (1 : ℝ) - 0 = 1),
        Lam_sub_eq F (by ring : (K' : ℝ) - ((K' : ℝ) + 1) = -1) (by ring : (1 : ℝ) - 0 = 1)] at hflD
      obtain ⟨z, hzD, -, hcz⟩ := flank_neighbour_dissection D.toDissection hX hmD hflD
      rcases hcz with ⟨mz, hmz, U, W, hUW, S, hS, hU0, hside⟩ | ⟨m', hm0, hmpos, hcr, -⟩
      swap
      · exact (hedge_of_ns hns _ z m' hm0 hmpos hcr).elim
      have hang := localAngle_at_own_vertex_mem D α β γ F.hM.hα' F.hM.hβ' F.hM.hγ' z mz
      rw [hmz] at hang
      rcases hang with hz | hz | hz
      · rcases alpha_at_v F FC hmz hUW hS hU0 hside hz with h | h
        · left; refine ⟨z, ?_⟩; rw [h]; simp only [Up, Nat.cast_add, Nat.cast_one, Nat.cast_zero,
            zero_add]
        · right; exact ⟨z, h⟩
      · exfalso
        rcases mem_of_card_two hKD gK gD cB2 hz with h | h
        · exact ne_of_flank_lam F FC hmz hUW hS hU0 rK' (d1 := cb e f) (e1 := -1)
            (d2 := 1 + cb e f) (e2 := -1) (by ring) (by ring) (by ring) (by ring)
            (fun S' hS' h1 h2 => by nlinarith only [h1, h2, hS', hcb0, hcb1, mul_pos hS' hcb0]) (fun S' hS' h1 h2 => by nlinarith only [h1, h2, hS', hcb0, hcb1, mul_pos hS' hcb0]) h
        · exact hzD h
      · exfalso
        rcases mem_of_card_two hTU gT gU cG2 hz with h | h
        · exact ne_of_flank_lam F FC hmz hUW hS hU0 rT (d1 := -1) (e1 := 0) (d2 := cb e f)
            (e2 := -1) (by ring) (by ring) (by ring) (by ring) (fun S' hS' h1 h2 => by nlinarith only [h1, h2, hS', hcb0, hcb1, mul_pos hS' hcb0])
            (fun S' hS' h1 h2 => by nlinarith only [h1, h2, hS', hcb0, hcb1, mul_pos hS' hcb0]) h
        · exact ne_of_flank_lam F FC hmz hUW hS hU0 rU (d1 := -1) (e1 := 0) (d2 := -1) (e2 := 1)
            (by ring) (by ring) (by ring) (by ring) (fun S' hS' h1 h2 => by nlinarith only [h1, h2, hS', hcb0, hcb1, mul_pos hS' hcb0])
            (fun S' hS' h1 h2 => by nlinarith only [h1, h2, hS', hcb0, hcb1, mul_pos hS' hcb0]) h
  · 
    right; right; exact ⟨⟨iK, hrK⟩, ⟨G, hG, iG, hrG⟩⟩
  · 
    right; left; exact ⟨⟨M, hM, iM, hrM⟩, ⟨iD, hrD⟩⟩
  · 
    exfalso
    have gM : (D.tile iM).localAngle (Lam F ((K' : ℝ) + 1) 0) = γ := by
      have := (MirT2_angles F hM hrM).1; rw [hX0]; exact this
    have gG : (D.tile iG).localAngle (Lam F ((K' : ℝ) + 1) 0) = γ := by
      have := (MirUp_angles F hG hrG).1; simp only [Nat.cast_zero] at this; exact this
    have hTM : iT ≠ iM := ne_of_range rT hrM (p := Lam F K' 0) mem3_2 (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨Lam_ne F FC (Or.inr (by push_cast; norm_num)),
        Lam_ne F FC (Or.inl (by push_cast; intro h; linarith)), fun h => hM.1 ?_⟩
      rw [← h]; congr 1 <;> push_cast <;> ring)
    have hUM : iU ≠ iM := ne_of_range rU hrM (p := Lam F K' 0) mem3_2 (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨Lam_ne F FC (Or.inr (by push_cast; norm_num)),
        Lam_ne F FC (Or.inl (by push_cast; intro h; linarith)), fun h => hM.1 ?_⟩
      rw [← h]; congr 1 <;> push_cast <;> ring)
    obtain ⟨-, hγ3⟩ := count_ggg F hX hTU hTM hUM gT gU gM
    have hnotG : ∀ (j : Fin N) (S : Set Plane), Set.range (D.tile j).pts = S →
        Lam F K' 0 ∈ S → j ≠ iG := by
      intro j S hj hS h
      rw [h, hrG] at hj
      rw [← hj] at hS
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hS
      rcases hS with h1 | h1 | h1
      · have := Lam_inj F FC h1; push_cast at this; linarith [this.1]
      · have := Lam_inj F FC h1; push_cast at this; linarith [this.2]
      · exact hG.1 (by rw [← h1]; push_cast; rfl)
    rcases hγ3 iG gG with h | h | h
    · exact hnotG iT _ rT mem3_2 h.symm
    · exact hnotG iU _ rU mem3_2 h.symm
    · 
      have h1 : Lam F (((K' + 1 : ℕ) : ℝ) + (((0 : ℕ) : ℝ) + 1) * cb e f) (-(((0 : ℕ) : ℝ) + 1))
          ∈ Set.range (D.tile iM).pts := by rw [hrM]; exact mem3_1
      rw [← h, hrG] at h1
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      rcases h1 with h1 | h1 | h1
      · have := Lam_inj F FC h1; push_cast at this; linarith [this.2]
      · have := Lam_inj F FC h1; push_cast at this; linarith [this.2]
      · have hb := hG.2.1
        rw [← h1, dist_Lam, dist_Lam] at hb
        push_cast at hb
        rw [show (K' : ℝ) + 1 + (0 + 1) * cb e f - ((K' : ℝ) + 1) = cb e f by ring,
          show -((0 : ℝ) + 1) - 0 = -1 by ring, norm_VP,
          show (K' : ℝ) - ((K' : ℝ) + 1) = -1 by ring, sub_self, norm_vec_m10] at hb
        obtain ⟨hab, -, -⟩ := sides_distinct F.hco F.he (by have := F.hef; omega)
        exact hab hb

theorem r8_real_full {k : Fin 3} (h : ApexFrameReal.M1Data D e f α β γ k)
    (FC : ApexPlacement.FrameCoords F) (K' : ℕ) (hKf : K' + 2 ≤ f)
    (hKc : ((K' + 1 : ℕ) : ℝ) * (f : ℝ) ^ 2 < (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2))
    (hT2 : ∀ i t, i + t + 1 ≤ K' + 1 → Present D (T2c F i t))
    (hK2 : ∀ i t, i + t + 2 ≤ K' + 1 → Present D (Kc F i t))
    (hUp : ∀ i t, i + t + 1 ≤ K' + 1 → Present D (Up F i t))
    (hDn : ∀ i t, i + t + 2 ≤ K' + 1 → Present D (Dn F i t)) :
    (((∀ s t, s + t + 1 = K' + 1 → Present D (Kc F s t) ∨ MirT2 F (K' + 1) s) ∧
      (∀ s t, s + t + 1 = K' + 1 → MirT2 F (K' + 1) s → MirT2 F (K' + 1) 0)) ∧
    ((∀ i t, i + t = K' → Present D (Dn F i t) ∨ MirUp F i t) ∧
      (∀ i t, i + t = K' → MirUp F i t → MirUp F K' 0))) ∧
    ((Present D (Kc F 0 K') ∧ Present D (Dn F K' 0) ∧
        (Present D {Lam F ((K' : ℝ) + 1) 0, Lam F ((K' : ℝ) + 1 + (1 + cb e f)) (-1),
            Lam F ((K' : ℝ) + 1 + 1) 0} ∨ Present D (Sb F ((K' : ℝ) + 1))) ∧
        (Present D (Up F (K' + 1) 0) ∨ Present D (Xs F ((K' : ℝ) + 1) 0))) ∨
      (MirT2 F (K' + 1) 0 ∧ Present D (Dn F K' 0)) ∨
      (Present D (Kc F 0 K') ∧ MirUp F K' 0)) :=
  ⟨r8_real F h FC K' hKf hKc hT2 hK2 hUp hDn,
    r8_corner F (lframe_real F h FC) K' hKf hKc hT2 hK2 hUp hDn⟩

end Erdos634.Draft.RowWallReal
end PackMod_52_01

section PackMod_52_02
open Complex

namespace Erdos634.KConj

open Erdos634.Geometry Erdos634.Geometry.CaseA.LemmaV Erdos634.Geometry.CaseA.LemmaK1
  Erdos634.LemmaKStar Erdos634.DissectionMap Erdos634.CertCoord

variable {N : ℕ}

theorem localAngle_nonvertex (T : Tri) (p : Plane) (h : ∀ v, p ≠ T.pts v) :
    T.localAngle p = 0 ∨ Real.pi ≤ T.localAngle p := by
  classical
  unfold Tri.localAngle
  rw [dif_neg (fun ⟨j, hj⟩ => h j hj)]
  split_ifs
  · right; linarith [Real.pi_pos]
  · right; exact le_refl _
  · left; rfl

noncomputable def vc (T : Tri) (p : Plane) : ℝ := ∑ v, if T.pts v = p then T.angleAt v else 0

theorem vc_of_vertex (T : Tri) (v0 : Fin 3) : vc T (T.pts v0) = T.localAngle (T.pts v0) := by
  rw [vc, Tri.localAngle_vertex]
  have : ∀ v, (T.pts v = T.pts v0) ↔ v = v0 := fun v => T.indep.injective.eq_iff
  simp only [this]
  rw [Finset.sum_ite_eq']; simp; rfl

theorem vc_of_nonvertex (T : Tri) (p : Plane) (h : ∀ v, p ≠ T.pts v) : vc T p = 0 := by
  rw [vc]; exact Finset.sum_eq_zero (fun v _ => if_neg (fun h' => h v h'.symm))

theorem vertex_sum (D0 : Dissection N) (j : Fin 3) :
    ∑ i, vc (D0.tile i) (D0.target.pts j) = D0.target.angleAt j := by
  have hsum := D0.sum_localAngle_eq (D0.target.pts j)
  rw [Tri.localAngle_vertex] at hsum
  have hlt : D0.target.angleAt j < Real.pi := angle_lt_pi _ j
  have hnn : ∀ i, 0 ≤ (D0.tile i).localAngle (D0.target.pts j) := fun i => Tri.localAngle_nonneg _ _
  have key : ∀ i, vc (D0.tile i) (D0.target.pts j) = (D0.tile i).localAngle (D0.target.pts j) := by
    intro i
    by_cases hv : ∃ v, D0.target.pts j = (D0.tile i).pts v
    · obtain ⟨v, hv⟩ := hv; rw [hv]; exact vc_of_vertex _ v
    · push Not at hv
      rw [vc_of_nonvertex _ _ hv]
      rcases localAngle_nonvertex _ _ hv with h | h
      · exact h.symm
      · exfalso
        have := Finset.single_le_sum (fun i _ => hnn i) (Finset.mem_univ i)
        rw [hsum] at this
        exact absurd (lt_of_lt_of_le hlt (h.trans this)) (lt_irrefl _)
  rw [Finset.sum_congr rfl (fun i _ => key i), hsum]; rfl

noncomputable def fig (D : CongruentDissection N) (idx : Fin N → Equiv.Perm (Fin 3)) (j l : Fin 3) :
    ℕ :=
  (Finset.univ.filter (fun p : Fin N × Fin 3 =>
    (D.tile p.1).pts p.2 = D.target.pts j ∧ idx p.1 p.2 = l)).card

theorem fiber_sum (D : CongruentDissection N) (idx : Fin N → Equiv.Perm (Fin 3)) (j : Fin 3)
    (g : Fin 3 → ℝ) :
    ∑ i, ∑ v, (if (D.tile i).pts v = D.target.pts j then g (idx i v) else 0)
      = ∑ l, (fig D idx j l : ℝ) * g l := by
  classical
  have h1 : ∀ l, (fig D idx j l : ℝ) * g l = ∑ p : Fin N × Fin 3,
      (if (D.tile p.1).pts p.2 = D.target.pts j ∧ idx p.1 p.2 = l then g l else 0) := by
    intro l
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, fig]
  calc ∑ i, ∑ v, (if (D.tile i).pts v = D.target.pts j then g (idx i v) else 0)
      = ∑ p : Fin N × Fin 3, (if (D.tile p.1).pts p.2 = D.target.pts j then g (idx p.1 p.2) else 0) :=
        by rw [Fintype.sum_prod_type]
    _ = ∑ p : Fin N × Fin 3, ∑ l, (if (D.tile p.1).pts p.2 = D.target.pts j ∧ idx p.1 p.2 = l
          then g l else 0) := by
        refine Finset.sum_congr rfl (fun p _ => ?_)
        by_cases hp : (D.tile p.1).pts p.2 = D.target.pts j
        · simp only [hp, true_and, if_true]
          rw [Finset.sum_ite_eq]; simp
        · simp [hp]
    _ = ∑ l, ∑ p : Fin N × Fin 3, (if (D.tile p.1).pts p.2 = D.target.pts j ∧ idx p.1 p.2 = l
          then g l else 0) := Finset.sum_comm
    _ = ∑ l, (fig D idx j l : ℝ) * g l := by simp_rw [h1]

theorem exists_idx (D : CongruentDissection N) {n : ℕ} (a : Fin 3 → ℕ)
    (ha : ∀ k, D.model.angleAt k = a k * Real.pi / n) :
    ∃ idx : Fin N → Equiv.Perm (Fin 3), ∀ i v, (D.tile i).angleAt v = a (idx i v) * Real.pi / n := by
  choose idx hidx using fun i => Tri.Congruent.cornerAngle_perm (D.tiles_congruent i)
  exact ⟨idx, fun i v => by rw [Tri.angleAt, ← hidx i v]; exact ha (idx i v)⟩

theorem target_angle_fig (D : CongruentDissection N) {n : ℕ} (a : Fin 3 → ℕ)
    (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i v, (D.tile i).angleAt v = a (idx i v) * Real.pi / n) (j : Fin 3) :
    D.target.angleAt j = (uu a (fig D idx) j : ℕ) * Real.pi / n := by
  have h := vertex_sum D.toDissection j
  simp only [vc] at h
  have e : ∀ i v, (if (D.tile i).pts v = D.target.pts j then (D.tile i).angleAt v else 0)
      = (if (D.tile i).pts v = D.target.pts j then (fun l => (a l : ℝ) * Real.pi / n) (idx i v)
          else 0) := by
    intro i v; split_ifs <;> simp [hidx]
  simp only [e] at h
  have hfs := fiber_sum D idx j (fun l => (a l : ℝ) * Real.pi / n)
  beta_reduce at hfs
  rw [hfs] at h
  rw [← h, uu]; push_cast
  rw [Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl (fun l _ => by ring)

theorem forced (y β : Fin 3 → ℝ) (hy : ∀ v, 0 < y v) (hy1 : ∀ v, y v < 1)
    (hβ : ∀ v, β v = y v ∨ β v = 1 - y v) (hβs : β 0 + β 1 + β 2 = 1) {s : ℝ}
    (hs : y 0 + y 1 + y 2 = s) (hs12 : s = 1 ∨ s = 2) (v : Fin 3) :
    β v = if s = 1 then y v else 1 - y v := by
  have h0 := hy 0; have h1 := hy 1; have h2 := hy 2
  have g0 := hy1 0; have g1 := hy1 1; have g2 := hy1 2
  rcases hs12 with rfl | rfl
  · rw [if_pos rfl]
    rcases hβ 0 with a0 | a0 <;> rcases hβ 1 with a1 | a1 <;> rcases hβ 2 with a2 | a2 <;>
      fin_cases v <;> simp <;> linarith
  · rw [if_neg (by norm_num)]
    rcases hβ 0 with a0 | a0 <;> rcases hβ 1 with a1 | a1 <;> rcases hβ 2 with a2 | a2 <;>
      fin_cases v <;> simp <;> linarith

theorem K2_congr {n : ℕ} (hn : 0 < n) {a : Fin 3 → ℕ} {f : Fin 3 → Fin 3 → ℕ}
    (hsum : ∑ i, a i = n) (ha1 : ∀ i, 1 ≤ a i) (hsu : ∑ j, uu a f j = n) (hu1 : ∀ j, 1 ≤ uu a f j)
    {k m : ℤ} (hk : Int.gcd k n = 1) (h : (n : ℤ) ∣ m - k ∨ (n : ℤ) ∣ m + k) :
    K2 n a f m ↔ K2 n a f k := by
  have hxp : ∀ i, xp n a m i = xp n a k i ∧ ∀ j, xpu n a f m j = xpu n a f k j := by
    intro i
    rcases h with h | h
    · have hy : ∀ l, yv n a m l = yv n a k l := fun l => yv_congr h hn l
      have hx : ∀ l, xv n a f m l = xv n a f k l := fun l => yv_congr (a := uu a f) h hn l
      have hs : sT n a m = sT n a k := by unfold sT; simp only [hy]
      refine ⟨by unfold xp; rw [hs, hy], fun j => by unfold xpu; rw [hs, hx]⟩
    · have h' : (n : ℤ) ∣ m - (-k) := by simpa using h
      have hy : ∀ l, yv n a m l = 1 - yv n a k l := fun l => by
        rw [yv_congr h' hn l, yv_neg hsum ha1 hk]
      have hx : ∀ l, xv n a f m l = 1 - xv n a f k l := fun l => by
        rw [show xv n a f m l = yv n (uu a f) m l from rfl, yv_congr (a := uu a f) h' hn l,
          yv_neg hsu hu1 hk]; rfl
      have hs : sT n a m = 3 - sT n a k := by
        unfold sT; simp only [hy, Fin.sum_univ_three]; ring
      rcases sT_12 hsum ha1 hk with h1 | h1
      · have hm : sT n a m ≠ 1 := by rw [hs, h1]; norm_num
        refine ⟨by unfold xp; rw [if_neg hm, if_pos h1, hy]; ring,
          fun j => by unfold xpu; rw [if_neg hm, if_pos h1, hx]; ring⟩
      · have hm : sT n a m = 1 := by rw [hs, h1]; norm_num
        have hk1 : sT n a k ≠ 1 := by rw [h1]; norm_num
        exact ⟨by unfold xp; rw [if_pos hm, if_neg hk1, hy],
          fun j => by unfold xpu; rw [if_pos hm, if_neg hk1, hx]⟩
  unfold K2
  constructor
  · intro H j; rw [← (hxp 0).2 j, ← H j]; simp only [fun i => (hxp i).1]
  · intro H j; rw [(hxp 0).2 j, ← H j]; simp only [fun i => (hxp i).1]

theorem phi_pts_eq {n m : ℕ} (hn : 0 < n) (σ : Kf n →ₐ[ℚ] ℂ)
    (hσ : σ (IntermediateField.AdjoinSimple.gen ℚ (zeta n)) = zeta n ^ m) (hm4 : (HMod.hMod (m) (4)) = 1)
    (T T' : Tri) (hT : ∀ k, toC (T.pts k) ∈ Kf n) (hT' : ∀ k, toC (T'.pts k) ∈ Kf n) (v w : Fin 3) :
    (phiTri hn σ hσ hm4 T hT).pts v = (phiTri hn σ hσ hm4 T' hT').pts w ↔ T.pts v = T'.pts w := by
  constructor
  · intro h
    have h1 := congrArg toC h
    rw [toC_phiTri, toC_phiTri] at h1
    have h2 : (⟨toC (T.pts v), hT v⟩ : Kf n) = ⟨toC (T'.pts w), hT' w⟩ := σ.toRingHom.injective h1
    exact toC.injective (congrArg Subtype.val h2)
  · intro h
    apply toC.injective
    rw [toC_phiTri, toC_phiTri]
    show σ ⟨toC (T.pts v), hT v⟩ = σ ⟨toC (T'.pts w), hT' w⟩
    congr 2; rw [h]

theorem lemmaK (D : CongruentDissection N) {n : ℕ} (hn : 0 < n) (a : Fin 3 → ℕ)
    (ha : ∀ k, D.model.angleAt k = a k * Real.pi / n) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i v, (D.tile i).angleAt v = a (idx i v) * Real.pi / n) :
    (∀ j, D.target.angleAt j = (uu a (fig D idx) j : ℕ) * Real.pi / n) ∧
    ∀ k : ℤ, Int.gcd k n = 1 → K1 n a (fig D idx) k ∧ K2 n a (fig D idx) k := by
  set f := fig D idx
  have hf := target_angle_fig D a idx hidx
  refine ⟨hf, fun k hk => ⟨lemmaK_K1 D hn a ha f hf hk, ?_⟩⟩
  
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have sum_of : ∀ (T : Tri) (b : Fin 3 → ℕ), (∀ i, T.angleAt i = b i * Real.pi / n) →
      ∑ i, b i = n := by
    intro T b hb
    have hs := T.angleAt_sum
    rw [hb 0, hb 1, hb 2] at hs
    have hnn : (n : ℝ) * (Real.pi / n) = Real.pi := by field_simp
    have key : (((b 0 + b 1 + b 2 : ℕ) : ℝ) - n) * (Real.pi / n) = 0 := by
      push_cast; linear_combination hs - hnn
    have := sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right (div_ne_zero Real.pi_ne_zero hn'))
    rw [Fin.sum_univ_three]; exact_mod_cast this
  have hsum := sum_of _ a ha
  have hsu := sum_of _ (uu a f) hf
  have ha1 : ∀ i, 1 ≤ a i := fun i => (nat_bounds hn (ha i) (angle_pos _ i) (angle_lt_pi _ i)).1
  have hu1 : ∀ j, 1 ≤ uu a f j := fun j => (nat_bounds hn (hf j) (angle_pos _ j) (angle_lt_pi _ j)).1
  
  obtain ⟨m, hmc, hm4, hmk⟩ := exists_m hn hk
  obtain ⟨σ, hσ⟩ := exists_sigma hn hmc
  have hmg : Int.gcd (m : ℤ) n = 1 := by
    rw [Int.gcd_natCast_natCast]; exact Nat.Coprime.coprime_mul_left_right hmc
  rw [← K2_congr hn hsum ha1 hsu hu1 hk hmk]
  
  set Dn' := Dn D
  set E := phiDissection hn σ hσ hm4 Dn' (Dn_hK D hn a ha) (Dn_hKT D hn a ha) (PN D) (Dn_hP D)
    (Dn_hPT D)
  
  have hy : ∀ l, yf n m (a l) = ((yv n a m l : ℚ) : ℝ) := fun l => rfl
  have hyp : ∀ l, 0 < yv n a m l := fun l =>
    lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm (yv_ne hsum ha1 hmg l))
  have hyl : ∀ l, yv n a m l < 1 := fun l => Int.fract_lt_one _
  have hs12 : sT n a m = 1 ∨ sT n a m = 2 := sT_12 hsum ha1 hmg
  have tile_ang : ∀ i v, (E.tile i).angleAt v = Real.pi * ((xp n a m (idx i v) : ℚ) : ℝ) := by
    intro i
    have hang : ∀ v, (E.tile i).angleAt v = Real.pi * yf n m (a (idx i v)) ∨
        (E.tile i).angleAt v = Real.pi * (1 - yf n m (a (idx i v))) := by
      intro v
      refine phi_angle hn σ hσ hm4 (Dn'.tile i) (Dn_hK D hn a ha i) v (a (idx i v)) ?_ ?_
      · rw [show Dn'.tile i = mapTri (eN D) (D.tile i) from rfl, angleAt_eN]; exact hidx i v
      · rw [hy]; exact_mod_cast hyp _
    have hsumβ := (E.tile i).angleAt_sum
    set y : Fin 3 → ℝ := fun v => ((yv n a m (idx i v) : ℚ) : ℝ)
    set β : Fin 3 → ℝ := fun v => (E.tile i).angleAt v / Real.pi
    have hpi := Real.pi_pos
    have hsy : y 0 + y 1 + y 2 = ((sT n a m : ℚ) : ℝ) := by
      have : ∑ v, y v = ∑ l, ((yv n a m l : ℚ) : ℝ) :=
        Equiv.sum_comp (idx i) (fun l => ((yv n a m l : ℚ) : ℝ))
      rw [Fin.sum_univ_three, Fin.sum_univ_three] at this
      rw [this, sT, Fin.sum_univ_three]; push_cast; ring
    have hF := forced y β
      (fun v => by show (0 : ℝ) < ((yv n a m (idx i v) : ℚ) : ℝ); exact_mod_cast hyp _)
      (fun v => by show ((yv n a m (idx i v) : ℚ) : ℝ) < 1; exact_mod_cast hyl _)
      (fun v => by
        rcases hang v with h | h
        · left; simp only [β, y, h, ← hy]; field_simp
        · right; simp only [β, y, h, ← hy]; field_simp)
      (by simp only [β]; field_simp; linarith) hsy
      (by rcases hs12 with h | h <;> [left; right] <;> rw [h] <;> norm_num)
    intro v
    have := hF v
    simp only [β] at this
    rw [div_eq_iff hpi.ne'] at this
    rw [this, xp]
    split_ifs with h1 h2 h2
    · simp [y]; ring
    · exact absurd (by exact_mod_cast h1) h2
    · exact absurd (by rw [h2]; norm_num) h1
    · push_cast; simp [y]; ring
  
  have hK1 := lemmaK_K1 D hn a ha f hf hmg
  have hxp : ∀ l, 0 < xv n a f m l := fun l =>
    lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm (yv_ne (a := uu a f) hsu hu1 hmg l))
  have hxl : ∀ l, xv n a f m l < 1 := fun l => Int.fract_lt_one _
  have targ_ang : ∀ j, E.target.angleAt j = Real.pi * ((xpu n a f m j : ℚ) : ℝ) := by
    have hang : ∀ j, E.target.angleAt j = Real.pi * yf n m (uu a f j) ∨
        E.target.angleAt j = Real.pi * (1 - yf n m (uu a f j)) := by
      intro j
      refine phi_angle hn σ hσ hm4 Dn'.target (Dn_hKT D hn a ha) j (uu a f j) ?_ ?_
      · rw [show Dn'.target = mapTri (eN D) D.target from rfl, angleAt_eN]; exact hf j
      · show 0 < ((xv n a f m j : ℚ) : ℝ); exact_mod_cast hxp j
    have hsumβ := E.target.angleAt_sum
    set y : Fin 3 → ℝ := fun j => ((xv n a f m j : ℚ) : ℝ)
    set β : Fin 3 → ℝ := fun j => E.target.angleAt j / Real.pi
    have hpi := Real.pi_pos
    have hsy : y 0 + y 1 + y 2 = ((sT n a m : ℚ) : ℝ) := by
      rw [show sT n a m = sABC n a f m from hK1, sABC, Fin.sum_univ_three]; push_cast; rfl
    have hF := forced y β
      (fun v => by show (0 : ℝ) < ((xv n a f m v : ℚ) : ℝ); exact_mod_cast hxp _)
      (fun v => by show ((xv n a f m v : ℚ) : ℝ) < 1; exact_mod_cast hxl _)
      (fun v => by
        rcases hang v with h | h
        · left; simp only [β, y, h]; field_simp; rfl
        · right; simp only [β, y, h]; field_simp; rfl)
      (by simp only [β]; field_simp; linarith) hsy
      (by rcases hs12 with h | h <;> [left; right] <;> rw [h] <;> norm_num)
    intro j
    have := hF j
    simp only [β] at this
    rw [div_eq_iff hpi.ne'] at this
    rw [this, xpu]
    split_ifs with h1 h2 h2
    · simp [y]; ring
    · exact absurd (by exact_mod_cast h1) h2
    · exact absurd (by rw [h2]; norm_num) h1
    · push_cast; simp [y]; ring
  
  intro j
  have hv := vertex_sum E j
  simp only [vc] at hv
  have hpred : ∀ i v, ((E.tile i).pts v = E.target.pts j) ↔ ((D.tile i).pts v = D.target.pts j) := by
    intro i v
    rw [show E.tile i = phiTri hn σ hσ hm4 (Dn'.tile i) (Dn_hK D hn a ha i) from rfl,
      show E.target = phiTri hn σ hσ hm4 Dn'.target (Dn_hKT D hn a ha) from rfl, phi_pts_eq,
      Dn_tile_pts, Dn_target_pts, eN_inj]
  have e : ∀ i v, (if (E.tile i).pts v = E.target.pts j then (E.tile i).angleAt v else 0)
      = (if (D.tile i).pts v = D.target.pts j then
          (fun l => Real.pi * ((xp n a m l : ℚ) : ℝ)) (idx i v) else 0) := by
    intro i v
    by_cases hp : (D.tile i).pts v = D.target.pts j
    · rw [if_pos ((hpred i v).mpr hp), if_pos hp, tile_ang]
    · rw [if_neg (fun h => hp ((hpred i v).mp h)), if_neg hp]
  simp only [e] at hv
  have hfs := fiber_sum D idx j (fun l => Real.pi * ((xp n a m l : ℚ) : ℝ))
  beta_reduce at hfs
  rw [hfs, targ_ang] at hv
  have hv' : ∑ l, (f j l : ℝ) * ((xp n a m l : ℚ) : ℝ) = ((xpu n a f m j : ℚ) : ℝ) := by
    have hpi := Real.pi_pos
    apply mul_left_cancel₀ hpi.ne'
    rw [← hv, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun l _ => by ring)
  exact_mod_cast hv'

theorem lemmaK_rel (D : CongruentDissection N) {n : ℕ} (hn3 : 3 ≤ n) (a : Fin 3 → ℕ)
    (ha : ∀ k, D.model.angleAt k = a k * Real.pi / n) (idx : Fin N → Equiv.Perm (Fin 3))
    (hidx : ∀ i v, (D.tile i).angleAt v = a (idx i v) * Real.pi / n) :
    ev (fig D idx) ∈ Erdos634.LemmaS.relSpace n a := by
  have hn : 0 < n := by omega
  obtain ⟨hf, hK⟩ := lemmaK D hn a ha idx hidx
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have sum_of : ∀ (T : Tri) (b : Fin 3 → ℕ), (∀ i, T.angleAt i = b i * Real.pi / n) →
      ∑ i, b i = n := by
    intro T b hb
    have hs := T.angleAt_sum
    rw [hb 0, hb 1, hb 2] at hs
    have hnn : (n : ℝ) * (Real.pi / n) = Real.pi := by field_simp
    have key : (((b 0 + b 1 + b 2 : ℕ) : ℝ) - n) * (Real.pi / n) = 0 := by
      push_cast; linear_combination hs - hnn
    have := sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right (div_ne_zero Real.pi_ne_zero hn'))
    rw [Fin.sum_univ_three]; exact_mod_cast this
  have ha1 : ∀ i, 1 ≤ a i := fun i => (nat_bounds hn (ha i) (angle_pos _ i) (angle_lt_pi _ i)).1
  have hu1 : ∀ j, 1 ≤ uu a (fig D idx) j := fun j =>
    (nat_bounds hn (hf j) (angle_pos _ j) (angle_lt_pi _ j)).1
  have hfne : ∀ j, fig D idx j ≠ 0 := by
    intro j h
    have := hu1 j
    rw [uu, h] at this; simp at this
  exact lemmaKStar_toRel hn3 ha1 (sum_of _ a ha) hfne (sum_of _ _ hf) hK

theorem lemmaK_witness :
    ∃ idx : Fin 2 → Equiv.Perm (Fin 3),
      (∀ j, Erdos634.Draft.CaseALemmaHPiFour.dissection.target.angleAt j
        = (uu ![1, 2, 1] (fig Erdos634.Draft.CaseALemmaHPiFour.dissection idx) j : ℕ)
          * Real.pi / (4 : ℕ)) ∧
      ∀ k : ℤ, Int.gcd k 4 = 1 →
        K1 4 ![1, 2, 1] (fig Erdos634.Draft.CaseALemmaHPiFour.dissection idx) k ∧
        K2 4 ![1, 2, 1] (fig Erdos634.Draft.CaseALemmaHPiFour.dissection idx) k := by
  obtain ⟨idx, hidx⟩ := exists_idx Erdos634.Draft.CaseALemmaHPiFour.dissection (n := 4) ![1, 2, 1]
    Erdos634.Draft.CaseALemmaVWitness.model_angles
  exact ⟨idx, lemmaK _ (by norm_num) _ Erdos634.Draft.CaseALemmaVWitness.model_angles idx hidx⟩

end Erdos634.KConj
end PackMod_52_02

section PackMod_52_03
namespace Erdos634.Draft.RowWallReal

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.HalfTurnR3R4
open Erdos634.Draft.HalfTurnR3R4Glue Erdos634.Draft.CornerAdjacency
open Erdos634.Draft.HalfTurnR3R4Order Erdos634.Draft.MirrorStripR2Real
open Erdos634.Draft.HalfTurnR4Real

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ}
variable (F : HFrame D e f α β γ)

noncomputable def Q2 (F : HFrame D e f α β γ) (i t : ℝ) : Plane :=
  Lam F (i * (1 + cb e f) + t) (-i)

noncomputable def bcr (e f : ℕ) : ℝ := ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2

include F in
theorem bcr_facts : 0 < bcr e f ∧ bcr e f < 1 ∧ bcr e f * cb e f = 1 := by
  obtain ⟨-, hb0, hc0, hbc, -⟩ := consts F
  exact ⟨div_pos hb0 hc0, (div_lt_one hc0).mpr hbc, bc_cb F⟩

theorem Q2_add_eq {i t di dt p q : ℝ} (hp : di * (1 + cb e f) + dt = p) (hq : -di = q) :
    Q2 F i t + vec F p q = Q2 F (i + di) (t + dt) := by
  simp only [Q2]; apply Lam_add_eq F
  · rw [← hp]; ring
  · rw [← hq]; ring

theorem Q2_sub_eq {i t i' t' p q : ℝ} (hp : (i - i') * (1 + cb e f) + (t - t') = p)
    (hq : -(i - i') = q) : Q2 F i t - Q2 F i' t' = vec F p q := by
  simp only [Q2]; apply Lam_sub_eq F
  · rw [← hp]; ring
  · rw [← hq]; ring

theorem Q2_inj (FC : ApexPlacement.FrameCoords F) {i t i' t' : ℝ} (h : Q2 F i t = Q2 F i' t') :
    i = i' ∧ t = t' := by
  obtain ⟨h1, h2⟩ := Lam_inj F FC h
  have hi : i = i' := by linarith
  subst hi
  exact ⟨rfl, by linarith⟩

theorem Q2_ne (FC : ApexPlacement.FrameCoords F) {i t i' t' : ℝ} (h : i ≠ i' ∨ t ≠ t') :
    Q2 F i t ≠ Q2 F i' t' := by
  intro h'
  obtain ⟨h1, h2⟩ := Q2_inj F FC h'
  rcases h with h | h
  · exact h h1
  · exact h h2

theorem U_eq (FC : ApexPlacement.FrameCoords F) (i t : ℕ) :
    T2c F i t = {Q2 F i t, Q2 F ((i : ℝ) + 1) t, Q2 F i ((t : ℝ) + 1)} := by
  have h3 : Lam F ((i : ℝ) * (1 + cb e f) + t + 1) (-(i : ℝ)) = Q2 F i ((t : ℝ) + 1) := by
    simp only [Q2]; congr 1; ring
  rw [T2c_eq F FC, h3]; rfl

theorem D_eq (FC : ApexPlacement.FrameCoords F) (i t : ℕ) :
    Kc F i t = {Q2 F ((i : ℝ) + 1) t, Q2 F i ((t : ℝ) + 1), Q2 F ((i : ℝ) + 1) ((t : ℝ) + 1)} := by
  have h2 : Lam F ((i : ℝ) * (1 + cb e f) + t + 1) (-(i : ℝ)) = Q2 F i ((t : ℝ) + 1) := by
    simp only [Q2]; congr 1; ring
  have h3 : Lam F (((i : ℝ) + 1) * (1 + cb e f) + t + 1) (-((i : ℝ) + 1))
      = Q2 F ((i : ℝ) + 1) ((t : ℝ) + 1) := by
    simp only [Q2]; congr 1; ring
  rw [Kc_eq F FC, h2, h3]; rfl

theorem dQ_a (i t : ℝ) : dist (Q2 F (i + 1) t) (Q2 F i (t + 1)) = (e : ℝ) * f := by
  rw [dist_eq_norm, Q2_sub_eq F (p := cb e f) (q := -1) (by ring) (by ring), norm_VP]

theorem dQ_b (i t : ℝ) : dist (Q2 F i (t + 1)) (Q2 F i t) = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
  rw [dist_eq_norm, Q2_sub_eq F (p := 1) (q := 0) (by ring) (by ring), norm_vec_10]

theorem dQ_c (i t : ℝ) : dist (Q2 F i t) (Q2 F (i + 1) t) = (f : ℝ) ^ 2 := by
  rw [dist_eq_norm, Q2_sub_eq F (p := -(1 + cb e f)) (q := 1) (by ring) (by ring),
    show vec F (-(1 + cb e f)) 1 = - vec F (1 + cb e f) (-1) by rw [vec_neg]; norm_num,
    norm_neg, norm_V]

theorem U_angles (FC : ApexPlacement.FrameCoords F) {i t : ℕ} {z : Fin N}
    (hz : Set.range (D.tile z).pts = T2c F i t) :
    (D.tile z).localAngle (Q2 F i t) = α ∧ (D.tile z).localAngle (Q2 F ((i : ℝ) + 1) t) = β ∧
      (D.tile z).localAngle (Q2 F i ((t : ℝ) + 1)) = γ := by
  rw [U_eq F FC] at hz
  have r2 : Set.range (D.tile z).pts = {Q2 F ((i : ℝ) + 1) t, Q2 F i ((t : ℝ) + 1), Q2 F i t} := by
    rw [hz]; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  have r3 : Set.range (D.tile z).pts = {Q2 F i ((t : ℝ) + 1), Q2 F i t, Q2 F ((i : ℝ) + 1) t} := by
    rw [hz]; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  exact ⟨(angle_of_range F hz).1 (dQ_a F (i : ℝ) (t : ℝ)),
    (angle_of_range F r2).2.1 (dQ_b F (i : ℝ) (t : ℝ)),
    (angle_of_range F r3).2.2 (dQ_c F (i : ℝ) (t : ℝ))⟩

theorem D_angles (FC : ApexPlacement.FrameCoords F) {i t : ℕ} {z : Fin N}
    (hz : Set.range (D.tile z).pts = Kc F i t) :
    (D.tile z).localAngle (Q2 F ((i : ℝ) + 1) t) = γ ∧
      (D.tile z).localAngle (Q2 F i ((t : ℝ) + 1)) = β ∧
      (D.tile z).localAngle (Q2 F ((i : ℝ) + 1) ((t : ℝ) + 1)) = α := by
  rw [D_eq F FC] at hz
  have r2 : Set.range (D.tile z).pts = {Q2 F i ((t : ℝ) + 1), Q2 F ((i : ℝ) + 1) ((t : ℝ) + 1),
      Q2 F ((i : ℝ) + 1) t} := by
    rw [hz]; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  have r3 : Set.range (D.tile z).pts = {Q2 F ((i : ℝ) + 1) ((t : ℝ) + 1), Q2 F ((i : ℝ) + 1) t,
      Q2 F i ((t : ℝ) + 1)} := by
    rw [hz]; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  exact ⟨(angle_of_range F hz).2.2 (dQ_c F (i : ℝ) ((t : ℝ) + 1)),
    (angle_of_range F r2).2.1 (dQ_b F ((i : ℝ) + 1) (t : ℝ)),
    (angle_of_range F r3).1 (dQ_a F (i : ℝ) (t : ℝ))⟩

theorem Q2_interior (FC : ApexPlacement.FrameCoords F) {i t : ℝ} (hi : 0 ≤ i) (ht : 0 ≤ t)
    (hit : 0 < i + t) (hlt : t + i * cb e f < f) : Q2 F i t ∈ interior D.target.carrier := by
  obtain ⟨hcb0, -⟩ := cb_pos F
  have hpoly := cb_poly F
  obtain ⟨-, hb0, -, -, -⟩ := consts F
  have heR : (2 : ℝ) ≤ e := by exact_mod_cast F.he
  have hefR : (e : ℝ) + 2 ≤ f := by exact_mod_cast F.hef
  have h2 : 0 < 2 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by nlinarith
  have hq : 0 < (f : ℝ) ^ 4 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) := div_pos (pow_pos (f_pos' F) 4) hb0
  apply Lam_interior2 F FC
  · nlinarith
  · have : (i * (1 + cb e f) + t) * (2 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2)
        + (-i) * (3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2)
        = i * ((f : ℝ) ^ 4 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) + t * (2 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2) := by
      rw [← hpoly]; ring
    rw [this]
    have hm := lt_min hq h2
    nlinarith [mul_le_mul_of_nonneg_left (min_le_left ((f : ℝ) ^ 4 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2))
      (2 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2)) hi, mul_le_mul_of_nonneg_left (min_le_right
      ((f : ℝ) ^ 4 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) (2 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2)) ht,
      mul_pos hit hm]
  · have : i * (1 + cb e f) + t + -i = t + i * cb e f := by ring
    linarith

theorem Q2_le (FC : ApexPlacement.FrameCoords F) {i t : ℝ} (h : Q2 F i t ∈ D.target.carrier) :
    t + i * cb e f ≤ f := by
  by_contra hc
  push Not at hc
  exact Lam_out F FC (by have : i * (1 + cb e f) + t + -i = t + i * cb e f := by ring
                         linarith) h

include F in

theorem O2 (i t : ℕ) (hi : 1 ≤ i) : (t : ℝ) + (i : ℝ) * cb e f ≠ f := by
  intro h
  obtain ⟨-, hb0, hc0, -, -⟩ := consts F
  have hf4 : 4 ≤ f := by have := F.he; have := F.hef; omega
  have h' : (t : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) + (i : ℝ) * (f : ℝ) ^ 2
      = (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) := by
    rw [cb] at h
    have hb0' := hb0.ne'
    field_simp at h
    linarith
  have hZ : (t : ℤ) * ((f : ℤ) ^ 2 - (e : ℤ) ^ 2) + (i : ℤ) * (f : ℤ) ^ 2
      = (f : ℤ) * ((f : ℤ) ^ 2 - (e : ℤ) ^ 2) := by exact_mod_cast h'
  have hcop : IsCoprime (f : ℤ) ((e : ℤ) ^ 2) :=
    (Nat.isCoprime_iff_coprime.mpr F.hco.symm).pow_right
  have hdvd : (f : ℤ) ∣ (t : ℤ) * (e : ℤ) ^ 2 :=
    ⟨(t : ℤ) * f + i * f - ((f : ℤ) ^ 2 - (e : ℤ) ^ 2), by linear_combination (-1 : ℤ) * hZ⟩
  obtain ⟨s, hs⟩ := hcop.dvd_of_dvd_mul_right hdvd
  have hf0 : (0 : ℤ) < f := by exact_mod_cast (show 0 < f by omega)
  have hbZ : (0 : ℤ) < (f : ℤ) ^ 2 - (e : ℤ) ^ 2 := by
    have : (e : ℤ) + 2 ≤ f := by exact_mod_cast F.hef
    have : (2 : ℤ) ≤ e := by exact_mod_cast F.he
    nlinarith
  have hi' : (1 : ℤ) ≤ i := by exact_mod_cast hi
  have ht0 : (0 : ℤ) ≤ t := by positivity
  rw [hs] at hZ ht0
  have hs0 : 0 ≤ s := by
    by_contra hneg; push Not at hneg; nlinarith
  have hs1 : s < 1 := by
    by_contra hge; push Not at hge
    have h1 : (f : ℤ) * ((f : ℤ) ^ 2 - (e : ℤ) ^ 2) * 1 ≤ (f : ℤ) * ((f : ℤ) ^ 2 - (e : ℤ) ^ 2) * s :=
      mul_le_mul_of_nonneg_left hge (le_of_lt (mul_pos hf0 hbZ))
    have h2 : (0 : ℤ) < (i : ℤ) * (f : ℤ) ^ 2 := by positivity
    nlinarith
  have hs00 : s = 0 := by omega
  subst hs00
  have h3 : (f : ℤ) * ((i : ℤ) * f - ((f : ℤ) ^ 2 - (e : ℤ) ^ 2)) = 0 := by linear_combination hZ
  rcases mul_eq_zero.mp h3 with h4 | h4
  · omega
  · have hfe : (f : ℤ) ∣ (e : ℤ) ^ 2 * 1 := ⟨(f : ℤ) - i, by linear_combination h4⟩
    have := hcop.dvd_of_dvd_mul_left hfe
    have : (f : ℤ) ≤ 1 := Int.le_of_dvd one_pos this
    omega

theorem Q2_int_of_mem (FC : ApexPlacement.FrameCoords F) (i t : ℕ) (hi : 1 ≤ i)
    (h : Q2 F i t ∈ D.target.carrier) : Q2 F i t ∈ interior D.target.carrier := by
  have h1 := Q2_le F FC h
  have h2 := O2 F i t hi
  have hiR : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  exact Q2_interior F FC (by linarith) ht0 (by linarith) (lt_of_le_of_ne h1 h2)

noncomputable def Sw (F : HFrame D e f α β γ) (i t : ℝ) : Set Plane :=
  {Q2 F i t, Q2 F (i + bcr e f) t, Q2 F i (t + cb e f)}

noncomputable def ellF (F : HFrame D e f α β γ) : Plane →ₗ[ℝ] ℝ := col F + (1 + cb e f) • rho F

theorem ellF_vec (FC : ApexPlacement.FrameCoords F) (p q : ℝ) :
    ellF F (vec F p q) = p + (1 + cb e f) * q := by
  simp only [ellF, LinearMap.add_apply, LinearMap.smul_apply, col_vec F FC, rho_vec F FC,
    smul_eq_mul]

theorem ellF_Q2 (FC : ApexPlacement.FrameCoords F) (i t : ℝ) :
    ellF F (Q2 F i t) = ellF F F.A + t := by
  rw [Q2, Lam, map_add, ellF_vec F FC]; ring

theorem ellF_ne (FC : ApexPlacement.FrameCoords F) : ellF F ≠ 0 := by
  intro h; have := ellF_vec F FC 1 0; rw [h, LinearMap.zero_apply] at this; norm_num at this

theorem rho_Q2 (FC : ApexPlacement.FrameCoords F) (i t : ℝ) :
    rho F (Q2 F i t) = rho F F.A - i := by
  rw [Q2, rho_Lam F FC]; ring

theorem adF_Q2 (FC : ApexPlacement.FrameCoords F) (i t : ℝ) :
    adF F (Q2 F i t) = adF F F.A + (i + t) := by
  rw [Q2, adF_Lam F FC]; ring

noncomputable def bandChain (F : HFrame D e f α β γ) (t : ℝ) : Finset (Fin N × Fin 3) :=
  D.toDissection.lineChain (-(ellF F)) (-(ellF F F.A + t))

def BStr (F : HFrame D e f α β γ) (t : ℝ) (y : Plane) : Prop :=
  TraceCovering.Straddled D.toDissection (-(ellF F)) (-(ellF F F.A + t)) y

noncomputable def rsChain (F : HFrame D e f α β γ) (i : ℝ) : Finset (Fin N × Fin 3) :=
  D.toDissection.lineChain (rho F) (rho F F.A - i)

def MStr (F : HFrame D e f α β γ) (i : ℝ) (y : Plane) : Prop :=
  TraceCovering.Straddled D.toDissection (rho F) (rho F F.A - i) y

def AStr (F : HFrame D e f α β γ) (n : ℝ) (y : Plane) : Prop :=
  TraceCovering.Straddled D.toDissection (-(adF F)) (-(adF F F.A + n)) y

noncomputable def uE (F : HFrame D e f α β γ) : Plane := (1 / (f : ℝ) ^ 2) • vec F (1 + cb e f) (-1)
noncomputable def uM (F : HFrame D e f α β γ) : Plane :=
  (1 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) • vec F 1 0
noncomputable def uA (F : HFrame D e f α β γ) : Plane := (1 / ((e : ℝ) * f)) • vec F (cb e f) (-1)

theorem uE_norm : ‖uE F‖ = 1 := by
  obtain ⟨-, -, hc0, -, -⟩ := consts F
  rw [uE, norm_smul, norm_V, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hc0.ne']

theorem uM_norm : ‖uM F‖ = 1 := by
  obtain ⟨-, hb0, -, -, -⟩ := consts F
  rw [uM, norm_smul, norm_vec_10, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hb0.ne']

theorem uA_norm : ‖uA F‖ = 1 := by
  obtain ⟨ha0, -, -, -, -⟩ := consts F
  rw [uA, norm_smul, norm_VP, Real.norm_of_nonneg (by positivity), one_div_mul_cancel ha0.ne']

theorem ellF_uE (FC : ApexPlacement.FrameCoords F) : ellF F (uE F) = 0 := by
  rw [uE, map_smul, ellF_vec F FC]; simp

theorem rho_uM (FC : ApexPlacement.FrameCoords F) : rho F (uM F) = 0 := by
  rw [uM, map_smul, rho_vec F FC]; simp

theorem adF_uA (FC : ApexPlacement.FrameCoords F) : adF F (uA F) = 0 := by
  rw [uA, map_smul, adF_vec F FC]; simp

theorem Q2_uE (i t x : ℝ) : Q2 F i t + x • uE F = Q2 F (i + x / (f : ℝ) ^ 2) t := by
  rw [uE, smul_smul, vec_smul]; simp only [Q2]; apply Lam_add_eq F <;> ring

theorem Q2_uM (i t y : ℝ) :
    Q2 F i t + y • uM F = Q2 F i (t + y / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) := by
  rw [uM, smul_smul, vec_smul]; simp only [Q2]; apply Lam_add_eq F <;> ring

theorem Q2_uA (i t s : ℝ) :
    Q2 F i t + s • uA F = Q2 F (i + s / ((e : ℝ) * f)) (t - s / ((e : ℝ) * f)) := by
  rw [uA, smul_smul, vec_smul]; simp only [Q2]; apply Lam_add_eq F
  · rw [cb]; ring
  · ring

theorem wall_lattice {X u : Plane} (hu0 : u ≠ 0) {Lg : ℝ} (hL : 0 < Lg) (q : ℕ)
    (hcells : ∀ k : ℕ, k < q → ∃ iz : Fin N, X + ((k : ℝ) * Lg) • u ∈ Set.range (D.tile iz).pts ∧
      X + (((k : ℝ) + 1) * Lg) • u ∈ Set.range (D.tile iz).pts) :
    ∀ x ∈ Set.Ioo 0 ((q : ℝ) * Lg), ∀ i, X + x • u ∉ interior (D.tile i).carrier := by
  intro x hx i
  have hq0 : 0 ≤ x / Lg := div_nonneg hx.1.le hL.le
  have hk1 : ((⌊x / Lg⌋₊ : ℕ) : ℝ) ≤ x / Lg := Nat.floor_le hq0
  have hk2 : x / Lg < ((⌊x / Lg⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
  set k := ⌊x / Lg⌋₊ with hk
  have hkx : (k : ℝ) * Lg ≤ x := by rwa [le_div_iff₀ hL] at hk1
  have hxk : x < ((k : ℝ) + 1) * Lg := by rwa [div_lt_iff₀ hL] at hk2
  have hkT : k < q := by
    have h1 : (k : ℝ) * Lg < (q : ℝ) * Lg := lt_of_le_of_lt hkx hx.2
    exact_mod_cast lt_of_mul_lt_mul_right h1 hL.le
  obtain ⟨iz, hP, hQ⟩ := hcells k hkT
  have hPQ : X + ((k : ℝ) * Lg) • u ≠ X + (((k : ℝ) + 1) * Lg) • u := by
    intro h
    have := TraceCovering.lm_injective hu0 h
    linarith
  obtain ⟨m, hm⟩ := edge_idx hP hQ hPQ
  have hseg : X + x • u ∈ segment ℝ (X + ((k : ℝ) * Lg) • u) (X + (((k : ℝ) + 1) * Lg) • u) := by
    rw [TraceCovering.segment_param]
    exact ⟨x, ⟨le_trans (min_le_left _ _) hkx, le_trans hxk.le (le_max_right _ _)⟩, rfl⟩
  have hmem : X + x • u ∈ (D.tile iz).edge m := by
    rw [Tri.edge]
    rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hseg
    · rw [h1, h2, segment_symm]; exact hseg
  exact D.toDissection.edge_point_not_interior hmem i

theorem start_gen {g f' : Plane →ₗ[ℝ] ℝ} {d c0 : ℝ} {X u : Plane} (hg : g ≠ 0)
    (hgd : ∀ y, g y = d ↔ f' y = c0) (hf : f' ≠ 0) (hX : f' X = c0) (hu : f' u = 0)
    (hu0 : u ≠ 0) {ε : Fin N × Fin 3} (hε : ε ∈ D.toDissection.lineChain g d) {ℓ : ℝ}
    (hℓ : 0 < ℓ) (hedge : (D.tile ε.1).edge ε.2 = segment ℝ (X + (0 : ℝ) • u) (X + ℓ • u)) :
    ¬ TraceCovering.Straddled D.toDissection g d (X + (0 : ℝ) • u) := by
  classical
  have hin := fun y => TraceCovering.mem_edge_iff hgd hf hX hu hu0 hε y
  have hX1 := (hin 0).mp (by rw [hedge]; exact left_mem_segment ℝ _ _)
  have hX2 := (hin ℓ).mp (by rw [hedge]; exact right_mem_segment ℝ _ _)
  intro hstr
  obtain ⟨ε', hε', hlo, hhi⟩ := (TraceCovering.str_iff hgd hf hX hu hu0 0).mp hstr
  by_cases hεe : ε' = ε
  · subst hεe
    have hlo' := (hin (TraceCovering.lo D.toDissection X u ε')).mpr ⟨le_rfl, by linarith⟩
    rw [hedge, TraceCovering.segment_param] at hlo'
    obtain ⟨x', hx', hxe⟩ := hlo'
    have := TraceCovering.lm_injective hu0 hxe
    rw [min_eq_left hℓ.le] at hx'
    linarith [hx'.1]
  · have hsub := TraceCovering.meet hg hgd hf hX hu hu0 ε' hε' ε hε hεe
    set δ := min (TraceCovering.hi D.toDissection X u ε') ℓ / 2 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; exact half_pos (lt_min hhi hℓ)
    have hδ1 : δ < TraceCovering.hi D.toDissection X u ε' := by
      have := min_le_left (TraceCovering.hi D.toDissection X u ε') ℓ
      rw [hδ]; linarith
    have hδ2 : δ ≤ ℓ := by
      have := min_le_right (TraceCovering.hi D.toDissection X u ε') ℓ
      rw [hδ]; linarith
    have := hsub ⟨⟨hlo.le, hhi.le⟩, hX1⟩ ⟨⟨by linarith, hδ1.le⟩, ⟨by linarith [hX1.1], by
      linarith [hX2.2]⟩⟩
    linarith

set_option maxHeartbeats 1000000 in

theorem band_str (L : LFrame F) (j' i0 q : ℕ) (hq : 1 ≤ q) (hqf : q + 1 ≤ f)
    (hY : ((j' : ℝ) + 1) + ((i0 : ℝ) + q) * cb e f < f)
    (hcells : ∀ s < q, Present D (Kc F (i0 + s) j'))
    (hseed : ∃ ε ∈ bandChain F ((j' : ℝ) + 1),
      EdgeIs D ε (Q2 F i0 ((j' : ℝ) + 1)) (Q2 F ((i0 : ℝ) + bcr e f) ((j' : ℝ) + 1))) :
    BStr F ((j' : ℝ) + 1) (Q2 F ((i0 : ℝ) + q) ((j' : ℝ) + 1)) := by
  classical
  by_contra hn
  have FC := L.FC
  obtain ⟨ha0, hb0, hc0, hbc, hac⟩ := consts F
  obtain ⟨hcb0, hcb1⟩ := cb_pos F
  have hu1 : ‖uE F‖ = 1 := uE_norm F
  have hu0 : uE F ≠ 0 := TraceCovering.ne_zero_of_norm hu1
  have hg : ellF F ≠ 0 := ellF_ne F FC
  have hg' : (-(ellF F) : Plane →ₗ[ℝ] ℝ) ≠ 0 := fun h => hg (neg_eq_zero.mp h)
  have hgd : ∀ y, (-(ellF F)) y = -(ellF F F.A + ((j' : ℝ) + 1)) ↔
      ellF F y = ellF F F.A + ((j' : ℝ) + 1) := TraceCovering.neg_iff
  have hgu : ellF F (uE F) = 0 := ellF_uE F FC
  have hXg : ellF F (Q2 F i0 ((j' : ℝ) + 1)) = ellF F F.A + ((j' : ℝ) + 1) := ellF_Q2 F FC _ _
  have hpt : ∀ x : ℝ, Q2 F i0 ((j' : ℝ) + 1) + x • uE F
      = Q2 F ((i0 : ℝ) + x / (f : ℝ) ^ 2) ((j' : ℝ) + 1) := fun x => Q2_uE F _ _ x
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqc : (0 : ℝ) ≤ (q : ℝ) * (f : ℝ) ^ 2 := by positivity
  have hint : ∀ x ∈ Set.Ioo 0 ((q : ℝ) * (f : ℝ) ^ 2),
      Q2 F i0 ((j' : ℝ) + 1) + x • uE F ∈ interior D.target.carrier := by
    intro x hx
    rw [hpt]
    have h1 : x / (f : ℝ) ^ 2 < q := by rw [div_lt_iff₀ hc0]; exact hx.2
    have h0 : 0 ≤ x / (f : ℝ) ^ 2 := div_nonneg hx.1.le hc0.le
    apply Q2_interior F FC (by positivity) (by positivity) (by positivity)
    nlinarith [mul_lt_mul_of_pos_right h1 hcb0]
  have hwall := wall_lattice (D := D) hu0 hc0 q (X := Q2 F i0 ((j' : ℝ) + 1)) (fun k hk => by
    obtain ⟨iz, hiz⟩ := hcells k hk
    refine ⟨iz, ?_, ?_⟩ <;> rw [hiz, D_eq F FC, hpt]
    · have : Q2 F ((i0 : ℝ) + (k : ℝ) * (f : ℝ) ^ 2 / (f : ℝ) ^ 2) ((j' : ℝ) + 1)
          = Q2 F ((i0 + k : ℕ) : ℝ) ((j' : ℝ) + 1) := by
        rw [mul_div_cancel_right₀ _ hc0.ne']; push_cast; rfl
      rw [this]; exact mem3_2
    · have : Q2 F ((i0 : ℝ) + ((k : ℝ) + 1) * (f : ℝ) ^ 2 / (f : ℝ) ^ 2) ((j' : ℝ) + 1)
          = Q2 F (((i0 + k : ℕ) : ℝ) + 1) ((j' : ℝ) + 1) := by
        rw [mul_div_cancel_right₀ _ hc0.ne']; push_cast; ring_nf
      rw [this]; exact mem3_3)
  
  obtain ⟨ε0, hε0, hE0⟩ := hseed
  have hpq0 := pts_ne (D.tile ε0.1) (TraceCovering.fin3_succ_ne ε0.2)
  have hbpt : Q2 F i0 ((j' : ℝ) + 1) + ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) • uE F
      = Q2 F ((i0 : ℝ) + bcr e f) ((j' : ℝ) + 1) := by rw [hpt]; rfl
  have hedge0 : (D.tile ε0.1).edge ε0.2 = segment ℝ (Q2 F i0 ((j' : ℝ) + 1) + (0 : ℝ) • uE F)
      (Q2 F i0 ((j' : ℝ) + 1) + ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) • uE F) := by
    rw [zero_smul, add_zero, hbpt, Tri.edge]
    rcases pair_cases hE0 hpq0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, segment_symm]
  have hs := start_gen hg' hgd hg hXg hgu hu0 hε0 hb0 hedge0
  have ht : ¬ TraceCovering.Straddled D.toDissection (-(ellF F)) (-(ellF F F.A + ((j' : ℝ) + 1)))
      (Q2 F i0 ((j' : ℝ) + 1) + ((q : ℝ) * (f : ℝ) ^ 2) • uE F) := by
    rw [hpt, mul_div_cancel_right₀ _ hc0.ne']; exact hn
  have hsum := TraceCovering.wall_sum (D := D.toDissection) hg' hgd hg hXg hgu hu1 hqc hint hwall
    hs ht
  have hin0 : (D.tile ε0.1).edge ε0.2 ⊆ segment ℝ (Q2 F i0 ((j' : ℝ) + 1) + (0 : ℝ) • uE F)
      (Q2 F i0 ((j' : ℝ) + 1) + ((q : ℝ) * (f : ℝ) ^ 2) • uE F) := by
    rw [hedge0]
    apply (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _)
    rw [TraceCovering.segment_param, min_eq_left hqc, max_eq_right hqc]
    exact ⟨_, ⟨hb0.le, by nlinarith⟩, rfl⟩
  have hdM : dist ((D.tile ε0.1).pts ε0.2) ((D.tile ε0.1).pts (ε0.2 + 1))
      = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
    have hd : dist (Q2 F i0 ((j' : ℝ) + 1)) (Q2 F ((i0 : ℝ) + bcr e f) ((j' : ℝ) + 1))
        = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
      rw [← hbpt]; exact dist_self_add_unit hu1 hb0.le
    rcases pair_cases hE0 hpq0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact hd
    · rw [h1, h2, dist_comm]; exact hd
  set sF := (D.toDissection.lineChain (-(ellF F)) (-(ellF F F.A + ((j' : ℝ) + 1)))).filter
    (fun ε => (D.tile ε.1).edge ε.2 ⊆ segment ℝ (Q2 F i0 ((j' : ℝ) + 1) + (0 : ℝ) • uE F)
      (Q2 F i0 ((j' : ℝ) + 1) + ((q : ℝ) * (f : ℝ) ^ 2) • uE F)) with hsF
  have hmemS : ε0 ∈ sF := Finset.mem_filter.mpr ⟨hε0, hin0⟩
  rw [← Finset.add_sum_erase sF _ hmemS] at hsum
  obtain ⟨P', Q', R', hPQR, -⟩ := Erdos634.Geometry.sum_three_values (sF.erase ε0)
    (fun ε => dist ((D.tile ε.1).pts ε.2) ((D.tile ε.1).pts (ε.2 + 1)))
    ((e : ℝ) * f) ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) ((f : ℝ) ^ 2)
    (fun ε _ => edge_len_mem D F.hM.hs0 F.hM.hs1 F.hM.hs2 ε.1 ε.2)
  have hee : e ^ 2 ≤ f ^ 2 := Nat.pow_le_pow_left (by have := F.hef; omega) 2
  have hreal : ((P' * (e * f) + (Q' + 1) * (f ^ 2 - e ^ 2) + R' * f ^ 2 : ℕ) : ℝ)
      = ((q * f ^ 2 : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub hee]
    rw [hdM] at hsum
    linarith
  have hnat : P' * (e * f) + (Q' + 1) * (f ^ 2 - e ^ 2) + R' * f ^ 2 = q * f ^ 2 := by
    exact_mod_cast hreal
  have := Inflation.c_side_no_b e f (f ^ 2 - e ^ 2) q P' (Q' + 1) R' (by have := F.he; omega)
    (by have := F.hef; omega) F.hco (Nat.sub_add_cancel hee) (by omega) hnat
  omega

set_option maxHeartbeats 1000000 in

theorem r_str (L : LFrame F) (k' q : ℕ) (hq : 1 ≤ q) (hqf : q + 1 ≤ f)
    (hW : (q : ℝ) + ((k' : ℝ) + 1) * cb e f < f)
    (hcells : ∀ s < q, Present D (Kc F k' s))
    (hseed : ∃ ε ∈ rsChain F ((k' : ℝ) + 1),
      EdgeIs D ε (Q2 F ((k' : ℝ) + 1) 0) (Q2 F ((k' : ℝ) + 1) (cb e f))) :
    MStr F ((k' : ℝ) + 1) (Q2 F ((k' : ℝ) + 1) q) := by
  classical
  have FC := L.FC
  obtain ⟨ha0, hb0, hc0, hbc, hac⟩ := consts F
  obtain ⟨hcb0, hcb1⟩ := cb_pos F
  have hu1 : ‖uM F‖ = 1 := uM_norm F
  have hu0 : uM F ≠ 0 := TraceCovering.ne_zero_of_norm hu1
  have hg : rho F ≠ 0 := rho_ne F FC
  have hgd : ∀ y, rho F y = rho F F.A - ((k' : ℝ) + 1) ↔ rho F y = rho F F.A - ((k' : ℝ) + 1) :=
    fun y => Iff.rfl
  have hgu : rho F (uM F) = 0 := rho_uM F FC
  have hXg : rho F (Q2 F ((k' : ℝ) + 1) 0) = rho F F.A - ((k' : ℝ) + 1) := rho_Q2 F FC _ _
  have hpt : ∀ y : ℝ, Q2 F ((k' : ℝ) + 1) 0 + y • uM F
      = Q2 F ((k' : ℝ) + 1) (y / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) := by
    intro y; rw [Q2_uM, zero_add]
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqb : (0 : ℝ) ≤ (q : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) := by positivity
  have hcbb : cb e f * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) = (f : ℝ) ^ 2 := by
    rw [cb]; field_simp
  obtain ⟨ε0, hε0, hE0⟩ := hseed
  have hpq0 := pts_ne (D.tile ε0.1) (TraceCovering.fin3_succ_ne ε0.2)
  have hcpt : Q2 F ((k' : ℝ) + 1) 0 + ((f : ℝ) ^ 2) • uM F = Q2 F ((k' : ℝ) + 1) (cb e f) := by
    rw [hpt, cb]
  have hedge0 : (D.tile ε0.1).edge ε0.2 = segment ℝ (Q2 F ((k' : ℝ) + 1) 0 + (0 : ℝ) • uM F)
      (Q2 F ((k' : ℝ) + 1) 0 + ((f : ℝ) ^ 2) • uM F) := by
    rw [zero_smul, add_zero, hcpt, Tri.edge]
    rcases pair_cases hE0 hpq0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, segment_symm]
  have hWpt : Q2 F ((k' : ℝ) + 1) 0 + ((q : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) • uM F
      = Q2 F ((k' : ℝ) + 1) q := by
    rw [hpt, mul_div_cancel_right₀ _ hb0.ne']
  rcases lt_or_ge ((q : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) ((f : ℝ) ^ 2) with hlt | hge
  · 
    refine ⟨ε0, hε0, ?_⟩
    have hopen : Q2 F ((k' : ℝ) + 1) q ∈ openSegment ℝ (Q2 F ((k' : ℝ) + 1) 0 + (0 : ℝ) • uM F)
        (Q2 F ((k' : ℝ) + 1) 0 + ((f : ℝ) ^ 2) • uM F) := by
      rw [← hWpt, TraceCovering.openSegment_param (by linarith), min_eq_left hc0.le,
        max_eq_right hc0.le]
      exact ⟨_, ⟨by positivity, hlt⟩, rfl⟩
    rw [zero_smul, add_zero, hcpt] at hopen
    rcases pair_cases hE0 hpq0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact hopen
    · rw [openSegment_symm]; exact hopen
  · by_contra hn
    have hint : ∀ x ∈ Set.Ioo 0 ((q : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)),
        Q2 F ((k' : ℝ) + 1) 0 + x • uM F ∈ interior D.target.carrier := by
      intro x hx
      rw [hpt]
      have h1 : x / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) < q := by rw [div_lt_iff₀ hb0]; exact hx.2
      have h0 : 0 ≤ x / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) := div_nonneg hx.1.le hb0.le
      apply Q2_interior F FC (by positivity) h0 (by positivity)
      linarith
    have hwall := wall_lattice (D := D) hu0 hb0 q (X := Q2 F ((k' : ℝ) + 1) 0) (fun s hs => by
      obtain ⟨iz, hiz⟩ := hcells s hs
      refine ⟨iz, ?_, ?_⟩ <;> rw [hiz, D_eq F FC, hpt]
      · rw [mul_div_cancel_right₀ _ hb0.ne']; exact mem3_1
      · rw [mul_div_cancel_right₀ _ hb0.ne']; exact mem3_3)
    have hs := start_gen hg hgd hg hXg hgu hu0 hε0 hc0 hedge0
    have ht : ¬ TraceCovering.Straddled D.toDissection (rho F) (rho F F.A - ((k' : ℝ) + 1))
        (Q2 F ((k' : ℝ) + 1) 0 + ((q : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) • uM F) := by
      rw [hWpt]; exact hn
    have hsum := TraceCovering.wall_sum (D := D.toDissection) hg hgd hg hXg hgu hu1 hqb hint hwall
      hs ht
    have hin0 : (D.tile ε0.1).edge ε0.2 ⊆ segment ℝ (Q2 F ((k' : ℝ) + 1) 0 + (0 : ℝ) • uM F)
        (Q2 F ((k' : ℝ) + 1) 0 + ((q : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) • uM F) := by
      rw [hedge0]
      apply (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _)
      rw [TraceCovering.segment_param, min_eq_left hqb, max_eq_right hqb]
      exact ⟨_, ⟨hc0.le, hge⟩, rfl⟩
    have hdM : dist ((D.tile ε0.1).pts ε0.2) ((D.tile ε0.1).pts (ε0.2 + 1)) = (f : ℝ) ^ 2 := by
      have hd : dist (Q2 F ((k' : ℝ) + 1) 0) (Q2 F ((k' : ℝ) + 1) (cb e f)) = (f : ℝ) ^ 2 := by
        rw [← hcpt]; exact dist_self_add_unit hu1 hc0.le
      rcases pair_cases hE0 hpq0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hd
      · rw [h1, h2, dist_comm]; exact hd
    set sF := (D.toDissection.lineChain (rho F) (rho F F.A - ((k' : ℝ) + 1))).filter
      (fun ε => (D.tile ε.1).edge ε.2 ⊆ segment ℝ (Q2 F ((k' : ℝ) + 1) 0 + (0 : ℝ) • uM F)
        (Q2 F ((k' : ℝ) + 1) 0 + ((q : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) • uM F)) with hsF
    have hmemS : ε0 ∈ sF := Finset.mem_filter.mpr ⟨hε0, hin0⟩
    rw [← Finset.add_sum_erase sF _ hmemS] at hsum
    obtain ⟨P', Q', R', hPQR, -⟩ := Erdos634.Geometry.sum_three_values (sF.erase ε0)
      (fun ε => dist ((D.tile ε.1).pts ε.2) ((D.tile ε.1).pts (ε.2 + 1)))
      ((e : ℝ) * f) ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) ((f : ℝ) ^ 2)
      (fun ε _ => edge_len_mem D F.hM.hs0 F.hM.hs1 F.hM.hs2 ε.1 ε.2)
    have hee : e ^ 2 ≤ f ^ 2 := Nat.pow_le_pow_left (by have := F.hef; omega) 2
    have hreal : ((P' * (e * f) + Q' * (f ^ 2 - e ^ 2) + (R' + 1) * f ^ 2 : ℕ) : ℝ)
        = ((q * (f ^ 2 - e ^ 2) : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hee]
      rw [hdM] at hsum
      linarith
    have hnat : P' * (e * f) + Q' * (f ^ 2 - e ^ 2) + (R' + 1) * f ^ 2 = q * (f ^ 2 - e ^ 2) := by
      exact_mod_cast hreal
    have := Inflation.b_side_rigid e f (f ^ 2 - e ^ 2) q P' Q' (R' + 1) (by have := F.he; omega)
      (by have := F.hef; omega) F.hco (Nat.sub_add_cancel hee) (by omega) hnat
    omega

theorem ne_of_flank_Q2 (FC : ApexPlacement.FrameCoords F) {z iT : Fin N} {mz : Fin 3}
    {i t i1 t1 i2 t2 p q d1 e1 d2 e2 : ℝ} {U W : Plane} {S : ℝ}
    (hmz : (D.tile z).pts mz = Q2 F i t) (hUW : IsFlankPair (D.tile z) mz (Q2 F i t) U W)
    (hS : 0 < S) (hU0 : vec F p q = S • U)
    (hr : Set.range (D.tile iT).pts = {Q2 F i t, Q2 F i1 t1, Q2 F i2 t2})
    (hd1 : (i1 - i) * (1 + cb e f) + (t1 - t) = d1) (he1 : -(i1 - i) = e1)
    (hd2 : (i2 - i) * (1 + cb e f) + (t2 - t) = d2) (he2 : -(i2 - i) = e2)
    (h1 : ∀ S' : ℝ, 0 < S' → p = S' * d1 → q = S' * e1 → False)
    (h2 : ∀ S' : ℝ, 0 < S' → p = S' * d2 → q = S' * e2 → False) : z ≠ iT := by
  refine ne_of_flank hmz hUW hS hU0 hr ?_ ?_
  · rw [Q2_sub_eq F hd1 he1]; exact vec_ne_smul F FC h1
  · rw [Q2_sub_eq F hd2 he2]; exact vec_ne_smul F FC h2

theorem alpha_at_R2 (FC : ApexPlacement.FrameCoords F) {z : Fin N} {mz : Fin 3} {i t : ℝ}
    {U W : Plane} {S : ℝ} (hmz : (D.tile z).pts mz = Q2 F i t)
    (hUW : IsFlankPair (D.tile z) mz (Q2 F i t) U W) (hS : 0 < S)
    (hU0 : vec F (1 + cb e f) (-1) = S • U)
    (hside : cross (vec F (1 + cb e f) (-1)) W * cross (vec F (1 + cb e f) (-1)) (vec F (cb e f) (-1))
      < 0)
    (hα : (D.tile z).localAngle (Q2 F i t) = α) :
    Set.range (D.tile z).pts = {Q2 F i t, Q2 F (i + 1) t, Q2 F i (t + 1)} ∨
      Set.range (D.tile z).pts = Sw F i t := by
  obtain ⟨ha0, hb0, hc0, hbc, hac⟩ := consts F
  have hK := K_ne F FC
  have hK2 : 0 < ((f : ℝ) ^ 2 * cross (w F) F.uL) * ((f : ℝ) ^ 2 * cross (w F) F.uL) :=
    mul_self_pos.mpr hK
  obtain ⟨hn, hopp⟩ := (corner_dataH F hmz hUW).2 hα
  have hL0 := norm_V F
  obtain ⟨hcb0, -⟩ := cb_pos F
  have hbc1 := bc_cb F
  have hq : (0 : ℝ) < ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 := by positivity
  rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · 
    right
    have hU : U = vec F (((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 * (1 + cb e f))
        (-(((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2)) := by
      rw [flank_eq hS hU0 h1 hL0 hc0, vec_smul]; congr 1; ring
    have hs2 : cross (vec F (1 + cb e f) (-1)) (vec F (cb e f) 0) *
        cross (vec F (1 + cb e f) (-1)) (vec F (cb e f) (-1)) < 0 := by
      rw [cross_vec, cross_vec]; linarith only [mul_pos hcb0 hK2]
    have hUne : vec F (((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 * (1 + cb e f))
        (-(((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2)) ≠ 0 := by
      intro h; rw [← vec_zero F] at h; have := (vec_inj F FC h).2; linarith
    have hr := ident hmz hUW hU hUne
      (by have := side_of_across hS hU0 hside hs2; rwa [hU] at this)
      (by rw [h2, norm_vec_p0 F hcb0.le, cb, div_mul_cancel₀ _ hb0.ne'])
      (by
        rw [hopp, dist_add_vec]
        apply (norm_of_sq ha0.le _ (norm_nonneg _)).symm
        rw [norm_vec_sq, cb]
        have hf0 : (f : ℝ) ≠ 0 := (f_pos' F).ne'
        field_simp; ring)
    rw [hr, Sw, Q2_add_eq F (di := bcr e f) (dt := 0) (by rw [bcr]; ring) (by rw [bcr]),
      Q2_add_eq F (di := 0) (dt := cb e f) (by ring) (by ring), add_zero, add_zero]
  · 
    left
    have hU : U = vec F (1 + cb e f) (-1) := by
      rw [flank_eq hS hU0 h1 hL0 hc0, div_self hc0.ne', one_smul]
    have hs2 : cross (vec F (1 + cb e f) (-1)) (vec F 1 0) *
        cross (vec F (1 + cb e f) (-1)) (vec F (cb e f) (-1)) < 0 := by
      rw [cross_vec, cross_vec]; linarith only [hK2]
    have hr := ident hmz hUW hU (by intro h; rw [h, norm_zero] at hL0; linarith)
      (by have := side_of_across hS hU0 hside hs2; rwa [hU] at this)
      (by rw [h2, norm_vec_10]) (by rw [hopp, dist_add_vec,
        show 1 + cb e f - 1 = cb e f by ring, show (-1 : ℝ) - 0 = -1 by ring, norm_VP])
    rw [hr, Q2_add_eq F (di := 1) (dt := 0) (by ring) (by ring),
      Q2_add_eq F (di := 0) (dt := 1) (by ring) (by ring), add_zero, add_zero]

set_option maxHeartbeats 1000000 in

theorem slot2 (L : LFrame F) (i t : ℕ)
    (hXint : Q2 F ((i : ℝ) + 1) ((t : ℝ) + 1) ∈ interior D.target.carrier)
    (hA : Present D (Kc F i t)) (hB1 : Present D (T2c F i (t + 1)))
    (hB2 : Present D (Kc F (i + 1) t)) (hG1 : Present D (T2c F (i + 1) t))
    (hG2 : Present D (Kc F i (t + 1))) :
    Present D (T2c F (i + 1) (t + 1)) ∨ Present D (Sw F ((i : ℝ) + 1) ((t : ℝ) + 1)) := by
  classical
  have FC := L.FC
  obtain ⟨iA, hrA⟩ := hA
  obtain ⟨iB1, hrB1⟩ := hB1
  obtain ⟨iB2, hrB2⟩ := hB2
  obtain ⟨iG1, hrG1⟩ := hG1
  obtain ⟨iG2, hrG2⟩ := hG2
  have gA : (D.tile iA).localAngle (Q2 F ((i : ℝ) + 1) ((t : ℝ) + 1)) = α := (D_angles F FC hrA).2.2
  have gB1 : (D.tile iB1).localAngle (Q2 F ((i : ℝ) + 1) ((t : ℝ) + 1)) = β := by
    have := (U_angles F FC hrB1).2.1; push_cast at this; exact this
  have gB2 : (D.tile iB2).localAngle (Q2 F ((i : ℝ) + 1) ((t : ℝ) + 1)) = β := by
    have := (D_angles F FC hrB2).2.1; push_cast at this; exact this
  have gG1 : (D.tile iG1).localAngle (Q2 F ((i : ℝ) + 1) ((t : ℝ) + 1)) = γ := by
    have := (U_angles F FC hrG1).2.2; push_cast at this; exact this
  have gG2 : (D.tile iG2).localAngle (Q2 F ((i : ℝ) + 1) ((t : ℝ) + 1)) = γ := by
    have := (D_angles F FC hrG2).1; push_cast at this; exact this
  rw [U_eq F FC] at hrB1 hrG1
  rw [D_eq F FC] at hrB2 hrG2
  push_cast at hrB1 hrB2 hrG1 hrG2
  have rB1 : Set.range (D.tile iB1).pts = {Q2 F ((i : ℝ) + 1) ((t : ℝ) + 1),
      Q2 F i ((t : ℝ) + 1), Q2 F i ((t : ℝ) + 1 + 1)} := by
    rw [hrB1]; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  have rB2 : Set.range (D.tile iB2).pts = {Q2 F ((i : ℝ) + 1) ((t : ℝ) + 1),
      Q2 F ((i : ℝ) + 1 + 1) ((t : ℝ) + 1), Q2 F ((i : ℝ) + 1 + 1) t} := by
    rw [hrB2]; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  have rG1 : Set.range (D.tile iG1).pts = {Q2 F ((i : ℝ) + 1) ((t : ℝ) + 1),
      Q2 F ((i : ℝ) + 1) t, Q2 F ((i : ℝ) + 1 + 1) t} := by
    rw [hrG1]; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  have rG2 : Set.range (D.tile iG2).pts = {Q2 F ((i : ℝ) + 1) ((t : ℝ) + 1),
      Q2 F i ((t : ℝ) + 1 + 1), Q2 F ((i : ℝ) + 1) ((t : ℝ) + 1 + 1)} := by
    rw [hrG2]
  have hG12 : iG1 ≠ iG2 := ne_of_range rG1 rG2 (p := Q2 F ((i : ℝ) + 1) t) mem3_2 (by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨Q2_ne F FC (Or.inr (by intro h; linarith)), Q2_ne F FC (Or.inl (by intro h; linarith)),
      Q2_ne F FC (Or.inr (by intro h; linarith))⟩)
  have hB12 : iB1 ≠ iB2 := ne_of_range rB1 rB2 (p := Q2 F i ((t : ℝ) + 1)) mem3_2 (by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨Q2_ne F FC (Or.inl (by intro h; linarith)), Q2_ne F FC (Or.inl (by intro h; linarith)),
      Q2_ne F FC (Or.inl (by intro h; linarith))⟩)
  obtain ⟨mB, hmB, hflB⟩ := flank_of_range rB2
  rw [Q2_sub_eq F (p := 1 + cb e f) (q := -1) (by ring) (by ring),
    Q2_sub_eq F (p := cb e f) (q := -1) (by ring) (by ring)] at hflB
  obtain ⟨z, hzB, hXz, hcase⟩ := flank_neighbour_dissection D.toDissection hXint hmB hflB
  obtain ⟨E1, E2⟩ := interior_card_eqs D F.hAng F.hM.hα' F.hM.hβ' F.hM.hγ' hXint
  have cA := card_one gA
  have cB := card_two hB12 gB1 gB2
  have cG := card_two hG12 gG1 gG2
  rcases hcase with ⟨mz, hmz, U, W, hUW, S, hS, hU0, hside⟩ | ⟨m', -, hmpos, -, -⟩
  swap
  · exfalso
    have hznv : ∀ q, (D.tile z).pts q ≠ Q2 F ((i : ℝ) + 1) ((t : ℝ) + 1) := fun q hq =>
      NearBaseVertex.vertex_not_edge _ q hq m' hmpos
    rcases localAngle_mem_pi_of_mem (D.tile z) hXz hznv with h | h
    · have := card_one h; omega
    · have := card_one h; omega
  have hang := localAngle_at_own_vertex_mem D α β γ F.hM.hα' F.hM.hβ' F.hM.hγ' z mz
  rw [hmz] at hang
  rcases hang with hz | hz | hz
  · rcases alpha_at_R2 F FC hmz hUW hS hU0 hside hz with h | h
    · left; refine ⟨z, ?_⟩; rw [h, U_eq F FC]; push_cast; rfl
    · right; exact ⟨z, h⟩
  · exfalso
    rcases mem_of_card_two hB12 gB1 gB2 (by omega) hz with rfl | rfl
    · exact ne_of_flank_Q2 F FC hmz hUW hS hU0 rB1 (d1 := -(1 + cb e f)) (e1 := 1) (d2 := -cb e f)
        (e2 := 1) (by ring) (by ring) (by ring) (by ring)
        (fun S' hS' h1 h2 => by linarith) (fun S' hS' h1 h2 => by linarith) rfl
    · exact hzB rfl
  · exfalso
    rcases mem_of_card_two hG12 gG1 gG2 (by omega) hz with rfl | rfl
    · exact ne_of_flank_Q2 F FC hmz hUW hS hU0 rG1 (d1 := -1) (e1 := 0) (d2 := cb e f) (e2 := -1)
        (by ring) (by ring) (by ring) (by ring)
        (fun S' hS' h1 h2 => by linarith)
        (fun S' hS' h1 h2 => by
          have : S' = 1 := by linarith
          subst this; linarith) rfl
    · exact ne_of_flank_Q2 F FC hmz hUW hS hU0 rG2 (d1 := -cb e f) (e1 := 1) (d2 := 1) (e2 := 0)
        (by ring) (by ring) (by ring) (by ring)
        (fun S' hS' h1 h2 => by linarith) (fun S' hS' h1 h2 => by linarith) rfl

theorem mem_bandChain (FC : ApexPlacement.FrameCoords F) {t i1 i2 : ℝ} {z : Fin N} {m : Fin 3}
    (h1 : (D.tile z).pts m = Q2 F i1 t) (h2 : (D.tile z).pts (m + 1) = Q2 F i2 t)
    (hall : ∀ k, ellF F F.A + t ≤ ellF F ((D.tile z).pts k)) : (z, m) ∈ bandChain F t := by
  rw [bandChain, Dissection.mem_lineChain]
  simp only [LinearMap.neg_apply, neg_inj, neg_le_neg_iff]
  exact ⟨by rw [h1, ellF_Q2 F FC], by rw [h2, ellF_Q2 F FC], hall⟩

theorem seed_of_Sw (FC : ApexPlacement.FrameCoords F) (i t : ℝ) (hX : Present D (Sw F i t)) :
    ∃ ε ∈ bandChain F t, EdgeIs D ε (Q2 F i t) (Q2 F (i + bcr e f) t) := by
  obtain ⟨hbr0, -, -⟩ := bcr_facts F
  obtain ⟨hcb0, -⟩ := cb_pos F
  obtain ⟨iX, hr⟩ := hX
  have hP : Q2 F i t ∈ Set.range (D.tile iX).pts := by rw [hr, Sw]; exact mem3_1
  have hQ : Q2 F (i + bcr e f) t ∈ Set.range (D.tile iX).pts := by rw [hr, Sw]; exact mem3_2
  obtain ⟨m, hm⟩ := edge_idx hP hQ (Q2_ne F FC (Or.inl (by intro h; linarith)))
  have hall : ∀ k, ellF F F.A + t ≤ ellF F ((D.tile iX).pts k) := by
    intro k
    have : (D.tile iX).pts k ∈ Set.range (D.tile iX).pts := ⟨k, rfl⟩
    rw [hr, Sw] at this
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with h | h | h <;> rw [h, ellF_Q2 F FC] <;> linarith
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨(iX, m), mem_bandChain F FC h1 h2 hall, by simp only [EdgeIs]; rw [h1, h2]⟩
  · exact ⟨(iX, m), mem_bandChain F FC h1 h2 hall,
      by simp only [EdgeIs]; rw [h1, h2, Set.pair_comm]⟩

include F in

theorem no_two_straight {x : Plane} (hx : x ∈ interior D.target.carrier)
    {g1 g2 : Plane →ₗ[ℝ] ℝ} {d1 d2 : ℝ}
    (h1 : TraceCovering.Straddled D.toDissection g1 d1 x)
    (h2 : TraceCovering.Straddled D.toDissection g2 d2 x)
    (hind : ∀ v : Plane, g1 v = 0 → g2 v = 0 → v = 0)
    {iA : Fin N} (hA : (D.tile iA).localAngle x = α) : False := by
  classical
  obtain ⟨ε1, hε1, hx1⟩ := h1
  obtain ⟨ε2, hε2, hx2⟩ := h2
  obtain ⟨E1, E2⟩ := interior_card_eqs D F.hAng F.hM.hα' F.hM.hβ' F.hM.hγ' hx
  have cA := card_one hA
  by_cases h12 : ε1.1 = ε2.1
  · have hx2' : x ∈ openSegment ℝ ((D.tile ε1.1).pts ε2.2) ((D.tile ε1.1).pts (ε2.2 + 1)) := by
      rw [h12]; exact hx2
    have hm := Level2LemmaGReal.same_edge (D.tile ε1.1) hx1 hx2'
    obtain ⟨a1, a2, -⟩ := Dissection.mem_lineChain.mp hε1
    obtain ⟨b1, b2, -⟩ := Dissection.mem_lineChain.mp hε2
    rw [← h12, ← hm] at b1 b2
    have hv := hind ((D.tile ε1.1).pts (ε1.2 + 1) - (D.tile ε1.1).pts ε1.2)
      (by rw [map_sub, a1, a2, sub_self]) (by rw [map_sub, b1, b2, sub_self])
    exact pts_ne (D.tile ε1.1) (TraceCovering.fin3_succ_ne ε1.2) (sub_eq_zero.mp hv).symm
  · have := Level2LemmaGReal.two_straight h12 (straight_count hx1) (straight_count hx2)
    omega

theorem ind_ell_ad (FC : ApexPlacement.FrameCoords F) :
    ∀ v : Plane, (-(ellF F)) v = 0 → (-(adF F)) v = 0 → v = 0 := by
  intro v h1 h2
  rw [vec_coords F FC v] at h1 h2 ⊢
  simp only [LinearMap.neg_apply, neg_eq_zero, ellF_vec F FC, adF_vec F FC] at h1 h2
  have hq : rho F v = 0 := by linarith
  have hp : col F v = 0 := by rw [hq] at h2; linarith
  rw [hp, hq, vec_zero]

theorem ind_rho_ad (FC : ApexPlacement.FrameCoords F) :
    ∀ v : Plane, (rho F) v = 0 → (-(adF F)) v = 0 → v = 0 := by
  intro v h1 h2
  rw [vec_coords F FC v] at h1 h2 ⊢
  simp only [LinearMap.neg_apply, neg_eq_zero, rho_vec F FC, adF_vec F FC] at h1 h2
  have hp : col F v = 0 := by rw [h1] at h2; linarith
  rw [hp, h1, vec_zero]

theorem ind_ell_rho (FC : ApexPlacement.FrameCoords F) :
    ∀ v : Plane, (-(ellF F)) v = 0 → (rho F) v = 0 → v = 0 := by
  intro v h1 h2
  rw [vec_coords F FC v] at h1 h2 ⊢
  simp only [LinearMap.neg_apply, neg_eq_zero, rho_vec F FC, ellF_vec F FC] at h1 h2
  have hp : col F v = 0 := by rw [h2] at h1; linarith
  rw [hp, h2, vec_zero]

end Erdos634.Draft.RowWallReal
end PackMod_52_03

section PackMod_52_04
open scoped BigOperators

namespace Erdos634.CaseA.R0c

open Erdos634.Geometry Erdos634.LemmaS Erdos634.LemmaKStar Erdos634.LemmaF Erdos634.KConj
open Erdos634.Geometry.CaseA.LemmaV (lemmaV_prime nat_bounds angle_pos angle_lt_pi)

variable {N : ℕ}

def LemmaSStatement : Prop :=
  ∀ (n : ℕ) (a : Fin 3 → ℕ), (∀ i, 0 < a i) → ∑ i, a i = n →
    Nat.gcd (a 0) (Nat.gcd (a 1) (a 2)) = 1 →
    ∀ p : ℕ, p.Prime → 7 ≤ p → p ∣ n → relSpace n a = trivSpace n a

theorem sum_of_angles {T : Tri} {n : ℕ} (hn : 0 < n) {b : Fin 3 → ℕ}
    (hb : ∀ i, T.angleAt i = b i * Real.pi / n) : ∑ i, b i = n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs := T.angleAt_sum
  rw [hb 0, hb 1, hb 2] at hs
  have hnn : (n : ℝ) * (Real.pi / n) = Real.pi := by field_simp
  have key : (((b 0 + b 1 + b 2 : ℕ) : ℝ) - n) * (Real.pi / n) = 0 := by
    push_cast; linear_combination hs - hnn
  have := sub_eq_zero.mp ((mul_eq_zero.mp key).resolve_right (div_ne_zero Real.pi_ne_zero hn'))
  rw [Fin.sum_univ_three]; exact_mod_cast this

theorem exists_nat_angles (T : Tri) (hrat : ∀ k, ∃ q : ℚ, T.angleAt k = q * Real.pi) :
    ∃ n : ℕ, 0 < n ∧ ∃ a : Fin 3 → ℕ, ∀ k, T.angleAt k = a k * Real.pi / n := by
  choose q hq using hrat
  set M : ℕ := ∏ k, (q k).den with hM
  have hMpos : 0 < M := Finset.prod_pos (fun k _ => (q k).den_pos)
  have hdvd : ∀ k, (q k).den ∣ M := fun k => Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  have hz : ∀ k, (q k) * M = (((q k).num * ((M / (q k).den : ℕ) : ℤ) : ℤ) : ℚ) := by
    intro k
    have hc : ((M / (q k).den : ℕ) : ℚ) * (q k).den = M := by
      exact_mod_cast Nat.div_mul_cancel (hdvd k)
    have e : (q k) * M = (q k * (q k).den) * ((M / (q k).den : ℕ) : ℚ) := by
      rw [← hc]; ring
    rw [e, Rat.mul_den_eq_num, Int.cast_mul, Int.cast_natCast]
  have hqpos : ∀ k, 0 < q k := by
    intro k
    have h := angle_pos T k
    rw [hq k] at h
    exact_mod_cast (pos_of_mul_pos_left h Real.pi_pos.le)
  refine ⟨M, hMpos, fun k => ((q k).num * ((M / (q k).den : ℕ) : ℤ)).toNat, fun k => ?_⟩
  have hzpos : (0 : ℚ) < (((q k).num * ((M / (q k).den : ℕ) : ℤ) : ℤ) : ℚ) := by
    rw [← hz k]; exact mul_pos (hqpos k) (by exact_mod_cast hMpos)
  have hz0 : 0 ≤ (q k).num * ((M / (q k).den : ℕ) : ℤ) := by exact_mod_cast hzpos.le
  have hcast : (((((q k).num * ((M / (q k).den : ℕ) : ℤ)).toNat : ℕ) : ℝ))
      = (((q k * M : ℚ)) : ℝ) := by
    rw [hz k]
    have : ((((q k).num * ((M / (q k).den : ℕ) : ℤ)).toNat : ℕ) : ℤ)
        = (q k).num * ((M / (q k).den : ℕ) : ℤ) := Int.toNat_of_nonneg hz0
    rw [← this]; push_cast; rfl
  rw [hcast, hq k]
  have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hMpos.ne'
  push_cast; field_simp

theorem exists_primitive (T : Tri) {n : ℕ} (hn : 0 < n) (a : Fin 3 → ℕ)
    (ha : ∀ k, T.angleAt k = a k * Real.pi / n) :
    ∃ n' : ℕ, 0 < n' ∧ ∃ a' : Fin 3 → ℕ, Nat.gcd (a' 0) (Nat.gcd (a' 1) (a' 2)) = 1 ∧
      ∀ k, T.angleAt k = a' k * Real.pi / n' := by
  have hsum := sum_of_angles hn ha
  have ha1 : ∀ k, 0 < a k := fun k => (nat_bounds hn (ha k) (angle_pos T k) (angle_lt_pi T k)).1
  set g := Nat.gcd (a 0) (Nat.gcd (a 1) (a 2)) with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ (ha1 0)
  have hgd : ∀ k, g ∣ a k := by
    intro k; fin_cases k
    · exact Nat.gcd_dvd_left _ _
    · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
    · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have hgn : g ∣ n := by
    rw [← hsum, Fin.sum_univ_three]
    exact Nat.dvd_add (Nat.dvd_add (hgd 0) (hgd 1)) (hgd 2)
  refine ⟨n / g, Nat.div_pos (Nat.le_of_dvd hn hgn) hgpos, fun k => a k / g, ?_, fun k => ?_⟩
  · show Nat.gcd (a 0 / g) (Nat.gcd (a 1 / g) (a 2 / g)) = 1
    have h12 : g ∣ Nat.gcd (a 1) (a 2) := Nat.gcd_dvd_right _ _
    rw [Nat.gcd_div (hgd 1) (hgd 2), Nat.gcd_div (hgd 0) h12, ← hg, Nat.div_self hgpos]
  · rw [ha k]
    have e1 : ((a k / g : ℕ) : ℝ) * g = a k := by exact_mod_cast Nat.div_mul_cancel (hgd k)
    have e2 : ((n / g : ℕ) : ℝ) * g = n := by exact_mod_cast Nat.div_mul_cancel hgn
    have hg' : (g : ℝ) ≠ 0 := by exact_mod_cast hgpos.ne'
    have hn2 : ((n / g : ℕ) : ℝ) ≠ 0 := by
      intro h; rw [h, zero_mul] at e2; exact (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0) e2.symm
    rw [← e1, ← e2]; field_simp

theorem perm_of_counts (g h : Fin 3 → ℕ)
    (hc : ∀ x : ℕ, ∑ j, (if g j = x then 1 else 0 : ℕ) = ∑ i, (if h i = x then 1 else 0 : ℕ)) :
    ∃ τ : Equiv.Perm (Fin 3), ∀ j, g j = h (τ j) := by
  have hp : List.Perm (List.ofFn g) (List.ofFn h) := by
    rw [List.perm_iff_count]
    intro x
    have := hc x
    simp only [Fin.sum_univ_three] at this
    simp only [List.ofFn_succ, List.ofFn_zero, List.count_cons, List.count_nil, beq_iff_eq]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at *
    split_ifs at this ⊢ <;> omega
  have hsg := (Equiv.Perm.ofFn_comp_perm (Tuple.sort g) g)
  have hsh := (Equiv.Perm.ofFn_comp_perm (Tuple.sort h) h)
  have heq : List.ofFn (g ∘ Tuple.sort g) = List.ofFn (h ∘ Tuple.sort h) :=
    List.Perm.eq_of_sortedLE (List.sortedLE_ofFn_iff.mpr (Tuple.monotone_sort g))
      (List.sortedLE_ofFn_iff.mpr (Tuple.monotone_sort h)) (hsg.trans (hp.trans hsh.symm))
  have hf := List.ofFn_injective heq
  refine ⟨(Tuple.sort g).symm.trans (Tuple.sort h), fun j => ?_⟩
  have := congrFun hf ((Tuple.sort g).symm j)
  simpa using this

theorem r0c_core (D : CongruentDissection N) {n : ℕ} (hn : 0 < n) (a : Fin 3 → ℕ)
    (ha : ∀ k, D.model.angleAt k = a k * Real.pi / n)
    (hSn : ∀ p : ℕ, p.Prime → 7 ≤ p → p ∣ n → relSpace n a = trivSpace n a)
    (hp : N.Prime) (h4 : (HMod.hMod (N) (4)) = 3) (h3 : 3 < N) : False := by
  have hN2 : N ≠ 2 := by omega
  have hNn : N ∣ n := lemmaV_prime D hn a ha hp hN2
  have h7 : 7 ≤ N := by omega
  have hn7 : 7 ≤ n := h7.trans (Nat.le_of_dvd hn hNn)
  obtain ⟨idx, hidx⟩ := exists_idx D a ha
  obtain ⟨hf, hK⟩ := lemmaK D hn a ha idx hidx
  set f := fig D idx
  have hsum := sum_of_angles hn ha
  have hsu := sum_of_angles hn hf
  have ha1 : ∀ i, 1 ≤ a i := fun i => (nat_bounds hn (ha i) (angle_pos _ i) (angle_lt_pi _ i)).1
  have hu1 : ∀ j, 1 ≤ uu a f j := fun j =>
    (nat_bounds hn (hf j) (angle_pos _ j) (angle_lt_pi _ j)).1
  have hfne : ∀ j, f j ≠ 0 := by
    intro j h
    have := hu1 j
    rw [uu, h] at this; simp at this
  have hshape := shapes_of_K (by omega) ha1 hsum hfne hsu (hSn N hp h7 hNn) hK
  rcases hshape with hsim | ⟨k, l, hk, hlk, j₁, j₂, hj, h1, h2⟩
  · 
    obtain ⟨τ, hτ⟩ := perm_of_counts (uu a f) a hsim
    have hang : ∀ j, D.target.angleAt j = D.model.angleAt (τ j) := by
      intro j; rw [hf j, ha (τ j), hτ j]
    set μ := A1Field.circD D.target / A1Field.circD D.model
    have hcm := (A1Field.circD_pos D.model).ne'
    have hsim' : ∀ j, D.target.angleAt j = D.model.angleAt (τ j) ∧
        D.target.oppLen j = μ * D.model.oppLen (τ j) := by
      intro j
      refine ⟨hang j, ?_⟩
      rw [A1Field.oppLen_eq D.target j, A1Field.oppLen_eq D.model (τ j), hang j]
      simp only [μ]; field_simp
    rcases Row2.theoremS_perm D μ τ hsim' hp with h | h <;> omega
  · 
    have hlt : 2 * a l < n := by
      rw [Fin.sum_univ_three] at hsum
      have := ha1 0; have := ha1 1; have := ha1 2
      fin_cases k <;> fin_cases l <;> simp at hk hlk ⊢ <;> omega
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hθ0 : 0 < (a l : ℝ) * Real.pi / n := by
      have : (0 : ℝ) < a l := by exact_mod_cast ha1 l
      positivity
    have hθ2 : (a l : ℝ) * Real.pi / n < Real.pi / 2 := by
      rw [div_lt_div_iff₀ hn' (by norm_num : (0 : ℝ) < 2)]
      have : (2 * a l : ℝ) < n := by exact_mod_cast hlt
      nlinarith [Real.pi_pos]
    have hq : ∃ q : ℚ, (a l : ℝ) * Real.pi / n = q * Real.pi :=
      ⟨(a l : ℚ) / n, by push_cast; ring⟩
    have hmk : D.model.angleAt k = Real.pi / 2 := by
      rw [ha k]
      have : (2 * a k : ℝ) = n := by exact_mod_cast hk
      field_simp; linarith
    have hi : D.target.angleAt j₁ = (a l : ℝ) * Real.pi / n := by rw [hf j₁, h1]
    have hj' : D.target.angleAt j₂ = (a l : ℝ) * Real.pi / n := by rw [hf j₂, h2]
    exact CaseA.LemmaH.lemmaH D hq hθ0 hθ2 hlk (ha l) hmk hj hi hj' ⟨hp, by omega⟩

theorem r0c_of_lemmaS (hS : LemmaSStatement) (D : CongruentDissection N)
    (hrat : ∀ k, ∃ q : ℚ, D.model.angleAt k = q * Real.pi)
    (hp : N.Prime) (h4 : (HMod.hMod (N) (4)) = 3) (h3 : 3 < N) : False := by
  obtain ⟨n₀, hn₀, a₀, ha₀⟩ := exists_nat_angles D.model hrat
  obtain ⟨n, hn, a, hgcd, ha⟩ := exists_primitive D.model hn₀ a₀ ha₀
  have hsum := sum_of_angles hn ha
  have hpos : ∀ i, 0 < a i := fun i => (nat_bounds hn (ha i) (angle_pos _ i) (angle_lt_pi _ i)).1
  exact r0c_core D hn a ha (fun p hpp hp7 hpn => hS n a hpos hsum hgcd p hpp hp7 hpn) hp h4 h3

theorem r0c_unconditional_finite (D : CongruentDissection N) {n : ℕ}
    (hn : n = 21 ∨ n = 28 ∨ n = 42 ∨ n = 66) (a : Fin 3 → ℕ)
    (ha : ∀ k, D.model.angleAt k = a k * Real.pi / n)
    (hgcd : Nat.gcd (a 0) (Nat.gcd (a 1) (a 2)) = 1)
    (hp : N.Prime) (h4 : (HMod.hMod (N) (4)) = 3) (h3 : 3 < N) : False := by
  have hn0 : 0 < n := by omega
  have hsum := sum_of_angles hn0 ha
  have hpos : ∀ i, 0 < a i := fun i => (nat_bounds hn0 (ha i) (angle_pos _ i) (angle_lt_pi _ i)).1
  exact r0c_core D hn0 a ha (fun _ _ _ _ => lemmaS_finite hn a hpos hsum hgcd) hp h4 h3

theorem finite_scope {n : ℕ} (hn : n = 21 ∨ n = 28 ∨ n = 42 ∨ n = 66)
    (hp : N.Prime) (h4 : (HMod.hMod (N) (4)) = 3) (h3 : 3 < N) (hd : N ∣ n) :
    (N = 7 ∧ (n = 21 ∨ n = 28 ∨ n = 42)) ∨ (N = 11 ∧ n = 66) := by
  have hle : N ≤ 66 := (Nat.le_of_dvd (by omega) hd).trans (by omega)
  rcases hn with rfl | rfl | rfl | rfl <;> interval_cases N <;> simp_all

theorem hrat_witness : ∀ k, ∃ q : ℚ,
    Erdos634.Draft.CaseALemmaHPiFour.dissection.model.angleAt k = q * Real.pi := by
  intro k
  refine ⟨((![1, 2, 1] : Fin 3 → ℕ) k : ℚ) / 4, ?_⟩
  rw [Erdos634.Draft.CaseALemmaVWitness.model_angles k]; push_cast; ring

theorem finite_witness :
    Nat.gcd ((![1, 2, 18] : Fin 3 → ℕ) 0) (Nat.gcd ((![1, 2, 18] : Fin 3 → ℕ) 1)
      ((![1, 2, 18] : Fin 3 → ℕ) 2)) = 1 ∧ (7 : ℕ).Prime ∧ (HMod.hMod (7) (4)) = 3 ∧ 3 < 7 ∧ (7 : ℕ) ∣ 21 ∧
    relSpace 21 ![1, 2, 18] = trivSpace 21 ![1, 2, 18] :=
  ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num, lemmaS_finite_witness⟩

theorem lemmaS_five_false :
    ¬ ∀ (n : ℕ) (a : Fin 3 → ℕ), (∀ i, 0 < a i) → ∑ i, a i = n →
      Nat.gcd (a 0) (Nat.gcd (a 1) (a 2)) = 1 →
      ∀ p : ℕ, p.Prime → 5 ≤ p → p ∣ n → relSpace n a = trivSpace n a := by
  intro h
  exact negative_control_n10 (h 10 ![1, 2, 7] (by intro i; fin_cases i <;> decide)
    (by simp [Fin.sum_univ_three]) (by decide) 5 (by norm_num) le_rfl (by norm_num))

end Erdos634.CaseA.R0c
end PackMod_52_04

