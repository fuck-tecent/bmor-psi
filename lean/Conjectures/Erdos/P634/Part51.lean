import Mathlib.Analysis.Complex.Angle
import Conjectures.Erdos.P634.Part08
import Conjectures.Erdos.P634.Part10
import Conjectures.Erdos.P634.Part23
import Conjectures.Erdos.P634.Part50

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

section PackMod_51_01
namespace Erdos634.Draft.RowWallReal

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.HalfTurnR3R4
open Erdos634.Draft.HalfTurnR3R4Glue Erdos634.Draft.CornerAdjacency
open Erdos634.Draft.HalfTurnR3R4Order Erdos634.Draft.MirrorStripR2Real
open Erdos634.Draft.HalfTurnR4Real

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ}
variable (F : HFrame D e f α β γ)

include F in

theorem corner_dataG {i : Fin N} {m : Fin 3} {x U W : Plane} (hm : (D.tile i).pts m = x)
    (hUW : IsFlankPair (D.tile i) m x U W) (hg : (D.tile i).localAngle x = γ) :
    ((‖U‖ = (e : ℝ) * f ∧ ‖W‖ = (f : ℝ) ^ 2 - (e : ℝ) ^ 2) ∨
      (‖U‖ = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 ∧ ‖W‖ = (e : ℝ) * f)) ∧
      dist (x + U) (x + W) = (f : ℝ) ^ 2 := by
  obtain ⟨hab, hac, hbc⟩ := sides_distinct F.hco F.he (by have := F.hef; omega)
  have hP := NearBaseBridge.tile_triple (D.tiles_congruent i) F.hM.hs0 F.hM.hs1 F.hM.hs2 m
  have hL := localAngle_of_oppSideE D hab hac hbc F.hM.hs0 F.hM.hs1 F.hM.hs2
    F.hM.hα' F.hM.hβ' F.hM.hγ' i m
  rw [hm] at hP hL
  have hAD := F.hAng
  have hα := hAD.hα
  have hβ := hAD.hβ
  have hγd := hAD.hγdef
  have hαβ := hAD.hαβ
  obtain ⟨e1, e2, e3⟩ := hL
  have hx : ∀ q : Fin 3, ‖(D.tile i).pts q - x‖ = dist ((D.tile i).pts q) x :=
    fun q => (dist_eq_norm _ _).symm
  have hy : ∀ q : Fin 3, x + ((D.tile i).pts q - x) = (D.tile i).pts q := fun q => by abel
  unfold NearBaseBridge.Perm3 at hP
  rcases hUW with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hx, hx, hy, hy]
    rcases hP with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ <;>
    first
      | exact ⟨Or.inl ⟨h1, h2⟩, h3⟩
      | exact ⟨Or.inr ⟨h1, h2⟩, h3⟩
      | (exfalso; have h4 := (e1 h3).symm.trans hg; rw [hγd] at h4; linarith)
      | (exfalso; have h4 := (e2 h3).symm.trans hg; rw [hγd] at h4; linarith)
  · rw [hx, hx, hy, hy, dist_comm ((D.tile i).pts (m + 2)) ((D.tile i).pts (m + 1))]
    rcases hP with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ <;>
    first
      | exact ⟨Or.inl ⟨h2, h1⟩, h3⟩
      | exact ⟨Or.inr ⟨h2, h1⟩, h3⟩
      | (exfalso; have h4 := (e1 h3).symm.trans hg; rw [hγd] at h4; linarith)
      | (exfalso; have h4 := (e2 h3).symm.trans hg; rw [hγd] at h4; linarith)

set_option maxHeartbeats 1000000 in

theorem row_one_R8 (L : LFrame F) (J T i t : ℕ) (hi : i + 1 ≤ J) (hit : i + 1 + t = J + T)
    (hf : J + T + 1 ≤ f)
    (hall : ∀ ε ∈ rowChain F ((J : ℝ) + T), ∀ p q ℓ : ℝ, 0 < ℓ → p ≤ (J : ℝ) →
      p + q = (J : ℝ) + T →
      EdgeIs D ε (Lam F p q) (Lam F (p - ℓ / ((e : ℝ) * f)) (q + ℓ / ((e : ℝ) * f))) →
      ℓ = (e : ℝ) * f)
    {iG : Fin N} (hrG : Set.range (D.tile iG).pts = Up F i t)
    (hns : ∀ z, (D.tile z).localAngle (Lam F ((i : ℝ) + 1) (t : ℝ)) ≠ Real.pi ∧
      (D.tile z).localAngle (Lam F ((i : ℝ) + 1) (t : ℝ)) ≠ 2 * Real.pi) :
    Present D (Dn F i t) ∨ ∃ M : Plane, IsMirror (Lam F i t) (Lam F ((i : ℝ) + 1) t)
      (Lam F i ((t : ℝ) + 1)) M ∧ Present D {Lam F ((i : ℝ) + 1) t, Lam F i ((t : ℝ) + 1), M} := by
  classical
  have FC := L.FC
  obtain ⟨ha0, hb0, hc0, hbc, hac⟩ := consts F
  obtain ⟨hab, hac', hbc'⟩ := sides_distinct F.hco F.he (by have := F.hef; omega)
  have hK := K_ne F FC
  have hK2 := mul_self_pos.mpr hK
  have hitR : (i : ℝ) + 1 + t = J + T := by exact_mod_cast hit
  have hR : (J : ℝ) + T + 1 ≤ f := by exact_mod_cast hf
  have hij : (i : ℝ) + 1 ≤ J := by exact_mod_cast hi
  have hYint : Lam F ((i : ℝ) + 1) (t : ℝ) ∈ interior D.target.carrier :=
    Lam_interior F FC (by positivity) (by positivity) (by linarith)
  have rG : Set.range (D.tile iG).pts = {Lam F ((i : ℝ) + 1) (t : ℝ),
      Lam F i ((t : ℝ) + 1), Lam F i t} := by
    rw [hrG]; simp only [Up]
    ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  obtain ⟨mG, hmG, hflG⟩ := flank_of_range rG
  rw [Lam_sub_eq F (by ring : (i : ℝ) - ((i : ℝ) + 1) = -1)
      (by ring : ((t : ℝ) + 1) - (t : ℝ) = 1),
    Lam_sub_eq F (by ring : (i : ℝ) - ((i : ℝ) + 1) = -1)
      (by ring : (t : ℝ) - (t : ℝ) = 0)] at hflG
  obtain ⟨z, hzG, hYz, hcz⟩ := flank_neighbour_dissection D.toDissection hYint hmG hflG
  rcases hcz with ⟨mz, hmz, U, W, hUW, S, hS, hU0, hside⟩ | ⟨m', hm0, hmpos, hcr, -⟩
  swap
  · exact (hedge_of_ns hns (vec F (-1) 1) z m' hm0 hmpos hcr).elim
  
  have hU0n : ‖vec F (-1) 1‖ = (e : ℝ) * f := norm_vec_m11 F
  have hUne : U ≠ 0 := by
    intro h; rw [h, smul_zero] at hU0; rw [hU0, norm_zero] at hU0n; linarith
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℝ, ‖U‖ = ℓ := ⟨_, rfl⟩
  have hℓ : 0 < ℓ := hℓdef ▸ norm_pos_iff.mpr hUne
  have hUe : U = (ℓ / ((e : ℝ) * f)) • vec F (-1) 1 := flank_eq hS hU0 hℓdef hU0n ha0
  have hlevU : lev F U = 0 := by
    have := congrArg (lev F) hU0
    rw [map_smul, lev_vec F FC, smul_eq_mul] at this
    rcases mul_eq_zero.mp (by linarith : S * lev F U = 0) with h | h
    · linarith
    · exact h
  have hlevW : 0 < lev F W := by
    have hW := vec_coords F FC W
    rw [hW, cross_vec, cross_vec] at hside
    rw [hW, lev_vec F FC]
    by_contra! h
    linarith only [hside, mul_nonpos_of_nonpos_of_nonneg h hK2.le]
  have hY : lev F (Lam F ((i : ℝ) + 1) (t : ℝ)) = lev F F.A + ((J : ℝ) + T) := by
    rw [lev_Lam F FC]; linarith
  have hall3 : ∀ k, lev F F.A + ((J : ℝ) + T) ≤ lev F ((D.tile z).pts k) := by
    intro k
    have hk : (D.tile z).pts k ∈ Set.range (D.tile z).pts := ⟨k, rfl⟩
    rw [ApexPlacement.range_of_flank hmz hUW] at hk
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with h | h | h <;> rw [h]
    · rw [hY]
    · rw [map_add, hY, hlevU, add_zero]
    · rw [map_add, hY]; linarith
  
  obtain ⟨idx, hidx, hE⟩ : ∃ idx : Fin 3, (z, idx) ∈ rowChain F ((J : ℝ) + T) ∧
      EdgeIs D (z, idx) (Lam F ((i : ℝ) + 1) (t : ℝ))
        (Lam F ((i : ℝ) + 1) (t : ℝ) + U) := by
    rcases hUW with ⟨h1, -⟩ | ⟨h1, -⟩
    · have e1 : (D.tile z).pts (mz + 1) = Lam F ((i : ℝ) + 1) (t : ℝ) + U := by
        rw [h1]; abel
      refine ⟨mz, mem_rowChain F (by rw [hmz, hY]) (by rw [e1, map_add, hY, hlevU, add_zero])
        hall3, ?_⟩
      simp only [EdgeIs]; rw [hmz, e1]
    · have e1 : (D.tile z).pts (mz + 2) = Lam F ((i : ℝ) + 1) (t : ℝ) + U := by
        rw [h1]; abel
      have e2 : (D.tile z).pts (mz + 2 + 1) = Lam F ((i : ℝ) + 1) (t : ℝ) := by
        rw [fin3_add_two_add_one]; exact hmz
      refine ⟨mz + 2, mem_rowChain F (by rw [e1, map_add, hY, hlevU, add_zero])
        (by rw [e2, hY]) hall3, ?_⟩
      simp only [EdgeIs]; rw [e1, e2, Set.pair_comm]
  have hUlam : Lam F ((i : ℝ) + 1) (t : ℝ) + U = Lam F ((i : ℝ) + 1 - ℓ / ((e : ℝ) * f))
      ((t : ℝ) + ℓ / ((e : ℝ) * f)) := by
    rw [hUe, vec_smul]; apply Lam_add_eq F <;> ring
  rw [hUlam] at hE
  have hla := hall (z, idx) hidx _ _ _ hℓ (by linarith) (by linarith) hE
  
  have hU1 : U = vec F (-1) 1 := by rw [hUe, hla, div_self ha0.ne', one_smul]
  have hang := localAngle_at_own_vertex_mem D α β γ F.hM.hα' F.hM.hβ' F.hM.hγ' z mz
  rw [hmz] at hang
  rcases hang with hz | hz | hz
  · exfalso
    obtain ⟨hn, -⟩ := (corner_dataH F hmz hUW).2 hz
    rcases hn with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [hℓdef, hla] at h1; exact hab h1
    · rw [hℓdef, hla] at h1; exact hac' h1
  · obtain ⟨hn, hopp⟩ := (corner_dataH F hmz hUW).1 hz
    have hWc : ‖W‖ = (f : ℝ) ^ 2 := by
      rcases hn with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact h2
      · rw [hℓdef, hla] at h1; exact absurd h1 hac'
    have hs2 : cross (vec F (-1) 1) (vec F 0 1) * cross (vec F (-1) 1) (vec F (-1) 0) < 0 := by
      rw [cross_vec, cross_vec]; linarith only [hK2]
    have hr := ident hmz hUW hU1 (by intro h; rw [h, norm_zero] at hU0n; linarith)
      (by have := side_of_across hS hU0 hside hs2; rwa [hU1] at this)
      (by rw [hWc, norm_vec_01]) (by rw [hopp, dist_add_vec, show (-1 : ℝ) - 0 = -1 by ring,
        show (1 : ℝ) - 1 = 0 by ring, norm_vec_m10])
    left; refine ⟨z, ?_⟩
    rw [hr, Lam_add_eq F (show (i : ℝ) + 1 + -1 = i by ring) rfl,
      Lam_add_eq F (add_zero _) rfl]
    simp only [Dn]
  · 
    right
    obtain ⟨hn, hopp⟩ := corner_dataG F hmz hUW hz
    have hWb : ‖W‖ = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
      rcases hn with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact h2
      · rw [hℓdef, hla] at h1; exact absurd h1 hab
    refine ⟨Lam F ((i : ℝ) + 1) (t : ℝ) + W, ⟨?_, ?_, ?_⟩, z, ?_⟩
    · intro h
      have := congrArg (lev F) h
      rw [map_add, lev_Lam F FC, lev_Lam F FC] at this
      linarith
    · rw [dist_eq_norm, add_sub_cancel_left, hWb, dist_Lam,
        show (i : ℝ) - ((i : ℝ) + 1) = -1 by ring, sub_self, norm_vec_m10]
    · have eY : Lam F i ((t : ℝ) + 1) = Lam F ((i : ℝ) + 1) (t : ℝ) + U := by
        rw [hU1]; exact (Lam_add_eq F (by ring) (by ring)).symm
      rw [dist_Lam F (i : ℝ) (t : ℝ) (i : ℝ) ((t : ℝ) + 1), sub_self,
        show (t : ℝ) - ((t : ℝ) + 1) = -1 by ring,
        show vec F 0 (-1) = - vec F 0 1 by rw [vec_neg]; norm_num, norm_neg, norm_vec_01, eY,
        dist_comm, hopp]
    · rw [ApexPlacement.range_of_flank hmz hUW, hU1,
        Lam_add_eq F (show (i : ℝ) + 1 + -1 = i by ring) (show (t : ℝ) + 1 = (t : ℝ) + 1 from rfl)]

def MirUp (F : HFrame D e f α β γ) (i t : ℕ) : Prop :=
  ∃ M : Plane, IsMirror (Lam F i t) (Lam F ((i : ℝ) + 1) t) (Lam F i ((t : ℝ) + 1)) M ∧
    Present D {Lam F ((i : ℝ) + 1) t, Lam F i ((t : ℝ) + 1), M}

include F in

theorem count_gg {x : Plane} (hx : x ∈ interior D.target.carrier) {i1 i2 : Fin N} (h12 : i1 ≠ i2)
    (g1 : (D.tile i1).localAngle x = γ) (g2 : (D.tile i2).localAngle x = γ) :
    ∀ z, (D.tile z).localAngle x ≠ Real.pi ∧ (D.tile z).localAngle x ≠ 2 * Real.pi := by
  obtain ⟨E1, E2⟩ := interior_card_eqs D F.hAng F.hM.hα' F.hM.hβ' F.hM.hγ' hx
  have cG := card_two h12 g1 g2
  exact fun z => ⟨fun h => by have := card_one h; omega, fun h => by have := card_one h; omega⟩

theorem MirUp_angles {i t : ℕ} {M : Plane}
    (hM : IsMirror (Lam F i t) (Lam F ((i : ℝ) + 1) t) (Lam F i ((t : ℝ) + 1)) M) {z : Fin N}
    (hz : Set.range (D.tile z).pts = {Lam F ((i : ℝ) + 1) t, Lam F i ((t : ℝ) + 1), M}) :
    (D.tile z).localAngle (Lam F ((i : ℝ) + 1) t) = γ ∧
      (D.tile z).localAngle (Lam F i ((t : ℝ) + 1)) = β := by
  obtain ⟨-, h1, h2⟩ := hM
  have hz2 : Set.range (D.tile z).pts = {Lam F i ((t : ℝ) + 1), M, Lam F ((i : ℝ) + 1) t} := by
    rw [hz]; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  refine ⟨(angle_of_range F hz).2.2 ?_, (angle_of_range F hz2).2.1 ?_⟩
  · rw [dist_comm, h2, dist_Lam, sub_self, show (t : ℝ) - ((t : ℝ) + 1) = -1 by ring,
      show vec F 0 (-1) = - vec F 0 1 by rw [vec_neg]; norm_num, norm_neg, norm_vec_01]
  · rw [h1, dist_Lam, show (i : ℝ) - ((i : ℝ) + 1) = -1 by ring, sub_self, norm_vec_m10]

theorem r8_row (L : LFrame F) (k : ℕ) (hkf : k + 2 ≤ f)
    (hUp : ∀ i t, i + t + 1 ≤ k + 1 → Present D (Up F i t))
    (hDn : ∀ i t, i + t + 2 ≤ k + 1 → Present D (Dn F i t))
    (hcol : Present D (Col F k)) :
    (∀ ε ∈ rowChain F ((k : ℝ) + 1), ∀ p q ℓ : ℝ, 0 < ℓ → p ≤ (k : ℝ) + 1 →
      p + q = (k : ℝ) + 1 →
      EdgeIs D ε (Lam F p q) (Lam F (p - ℓ / ((e : ℝ) * f)) (q + ℓ / ((e : ℝ) * f))) →
      ℓ = (e : ℝ) * f) ∧
    (∀ i t, i + t = k → Present D (Dn F i t) ∨ MirUp F i t) ∧
    (∀ i t, i + t = k → MirUp F i t → MirUp F k 0) := by
  classical
  have FC := L.FC
  obtain ⟨hcb0, -⟩ := cb_pos F
  have hkR : (k : ℝ) + 2 ≤ f := by exact_mod_cast hkf
  
  have hXint : Lam F ((k : ℝ) + 1) 0 ∈ interior D.target.carrier :=
    Lam_interior F FC (by positivity) le_rfl (by linarith)
  obtain ⟨i0, hr0⟩ := hcol
  rw [Col_eq F FC] at hr0
  have r0 : Set.range (D.tile i0).pts = {Lam F ((k : ℝ) + 1) 0, Lam F k 0,
      Lam F ((k : ℝ) + 1 + cb e f) (-1)} := by
    rw [hr0]; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  have g0 : (D.tile i0).localAngle (Lam F ((k : ℝ) + 1) 0) = γ := by
    apply (angle_of_range F r0).2.2
    rw [dist_Lam, show (k : ℝ) - ((k : ℝ) + 1 + cb e f) = -(1 + cb e f) by ring,
      show (0 : ℝ) - -1 = 1 by ring,
      show vec F (-(1 + cb e f)) 1 = - vec F (1 + cb e f) (-1) by rw [vec_neg]; norm_num,
      norm_neg, norm_V]
  obtain ⟨iU, hrU⟩ := hUp k 0 (by omega)
  have gU : (D.tile iU).localAngle (Lam F ((k : ℝ) + 1) 0) = γ := by
    have := (Up_angles F hrU).2.1; simp only [Nat.cast_zero] at this; exact this
  have rU : Set.range (D.tile iU).pts = {Lam F ((k : ℝ) + 1) 0, Lam F k 0, Lam F k 1} := by
    rw [hrU]; simp only [Up, Nat.cast_zero, zero_add]
    ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  have h0U : i0 ≠ iU := (ne_of_range rU r0 (p := Lam F k 1) mem3_3
    (not_mem3 F FC (Or.inr (by norm_num)) (Or.inr (by norm_num)) (Or.inr (by norm_num)))).symm
  have hns0 := count_gg F hXint h0U g0 gU
  
  have hs0 : ¬ TraceCovering.Straddled D.toDissection (-(lev F))
      (-(lev F F.A + (((k + 1 : ℕ) : ℝ) + ((0 : ℕ) : ℝ)))) (Lam F ((k + 1 : ℕ) : ℝ) ((0 : ℕ) : ℝ)) := by
    rw [Nat.cast_zero, Nat.cast_succ]; exact nstr_of_ns hns0 _ _
  have hall := row_all_gen F L (k + 1) 0 (by omega) (by omega)
    (fun i t hi hit => hUp i t (by omega)) hs0
  have hall' : ∀ ε ∈ rowChain F ((k : ℝ) + 1), ∀ p q ℓ : ℝ, 0 < ℓ → p ≤ (k : ℝ) + 1 →
      p + q = (k : ℝ) + 1 →
      EdgeIs D ε (Lam F p q) (Lam F (p - ℓ / ((e : ℝ) * f)) (q + ℓ / ((e : ℝ) * f))) →
      ℓ = (e : ℝ) * f := by
    have := hall; push_cast at this; simpa only [add_zero] using this
  
  have key : ∀ t i, i + t = k → Present D (Dn F i t) ∨ MirUp F i t := by
    intro t
    induction t with
    | zero =>
      intro i hi
      have hik : i = k := by omega
      rw [hik]
      exact row_one_R8 F L (k + 1) 0 k 0 le_rfl (by omega) (by omega) hall hrU
        (by rw [Nat.cast_zero]; exact hns0)
    | succ t ih =>
      intro i hi
      obtain ⟨iG, hrG⟩ := hUp i (t + 1) (by omega)
      obtain ⟨iA, hrA⟩ := hDn i t (by omega)
      obtain ⟨iB, hrB⟩ := hUp (i + 1) t (by omega)
      have hitR : ((i + t + 1 : ℕ) : ℝ) = k := by exact_mod_cast (by omega : i + t + 1 = k)
      push_cast at hitR
      have hYint : Lam F ((i : ℝ) + 1) ((t + 1 : ℕ) : ℝ) ∈ interior D.target.carrier :=
        Lam_interior F FC (by positivity) (by positivity) (by push_cast; linarith)
      have gA : (D.tile iA).localAngle (Lam F ((i : ℝ) + 1) ((t + 1 : ℕ) : ℝ)) = α := by
        rw [Nat.cast_succ]; exact (Dn_angles F hrA).2.2
      have gG : (D.tile iG).localAngle (Lam F ((i : ℝ) + 1) ((t + 1 : ℕ) : ℝ)) = γ :=
        (Up_angles F hrG).2.1
      have gB : (D.tile iB).localAngle (Lam F ((i : ℝ) + 1) ((t + 1 : ℕ) : ℝ)) = β := by
        rw [Nat.cast_succ]; have := (Up_angles F hrB).2.2
        simp only [Nat.cast_add, Nat.cast_one] at this; exact this
      have hns : ∀ z, (D.tile z).localAngle (Lam F ((i : ℝ) + 1) ((t + 1 : ℕ) : ℝ)) ≠ Real.pi ∧
          (D.tile z).localAngle (Lam F ((i : ℝ) + 1) ((t + 1 : ℕ) : ℝ)) ≠ 2 * Real.pi := by
        rcases ih (i + 1) (by omega) with ⟨iD, hrD⟩ | ⟨M, hM, iM, hrM⟩
        · have gD : (D.tile iD).localAngle (Lam F ((i : ℝ) + 1) ((t + 1 : ℕ) : ℝ)) = γ := by
            rw [Nat.cast_succ]; have := (Dn_angles F hrD).2.1
            simp only [Nat.cast_add, Nat.cast_one] at this; exact this
          have hGD : iG ≠ iD := ne_of_range hrG hrD (p := Lam F i ((t + 1 : ℕ) : ℝ))
            (by simp only [Up]; exact mem3_1)
            (by simp only [Dn, Nat.cast_add, Nat.cast_one]
                exact not_mem3 F FC (Or.inl (by intro h; linarith)) (Or.inl (by intro h; linarith))
                  (Or.inl (by intro h; linarith)))
          exact (count_ag F hYint hGD gA gG gD).1
        · have hrM' : Set.range (D.tile iM).pts = {Lam F ((((i + 1 : ℕ) : ℝ)) + 1) t,
              Lam F ((i + 1 : ℕ) : ℝ) ((t : ℝ) + 1), M} := hrM
          have gM : (D.tile iM).localAngle (Lam F ((i : ℝ) + 1) ((t + 1 : ℕ) : ℝ)) = β := by
            have := (MirUp_angles F hM hrM').2; push_cast at this ⊢; exact this
          have hBM : iB ≠ iM := by
            refine ne_of_range hrB hrM' (p := Lam F ((i + 1 : ℕ) : ℝ) t) (by simp only [Up]; exact mem3_1) ?_
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            refine ⟨Lam_ne F FC (Or.inl (by push_cast; intro h; linarith)),
              Lam_ne F FC (Or.inr (by intro h; linarith)), fun h => hM.1 h.symm⟩
          obtain ⟨E1, E2⟩ := interior_card_eqs D F.hAng F.hM.hα' F.hM.hβ' F.hM.hγ' hYint
          have cB := card_two hBM gB gM
          have cG := card_one gG
          exact fun z => ⟨fun h => by have := card_one h; omega,
            fun h => by have := card_one h; omega⟩
      exact row_one_R8 F L (k + 1) 0 i (t + 1) (by omega) (by omega) (by omega) hall hrG hns
  refine ⟨hall', fun i t hit => key t i hit, ?_⟩
  
  intro i t
  induction t generalizing i with
  | zero =>
    intro hit hM
    have hik : i = k := by omega
    rw [hik] at hM; exact hM
  | succ t ih =>
    intro hit hMi
    apply ih (i + 1) (by omega)
    rcases key t (i + 1) (by omega) with ⟨iD, hrD⟩ | hM'
    · exfalso
      obtain ⟨M, hM, iM, hrM⟩ := hMi
      obtain ⟨iG, hrG⟩ := hUp i (t + 1) (by omega)
      obtain ⟨iA, hrA⟩ := hDn i t (by omega)
      have hitR : ((i + t + 1 : ℕ) : ℝ) = k := by exact_mod_cast (by omega : i + t + 1 = k)
      push_cast at hitR
      have hYint : Lam F ((i : ℝ) + 1) ((t + 1 : ℕ) : ℝ) ∈ interior D.target.carrier :=
        Lam_interior F FC (by positivity) (by positivity) (by push_cast; linarith)
      have gA : (D.tile iA).localAngle (Lam F ((i : ℝ) + 1) ((t + 1 : ℕ) : ℝ)) = α := by
        rw [Nat.cast_succ]; exact (Dn_angles F hrA).2.2
      have gG : (D.tile iG).localAngle (Lam F ((i : ℝ) + 1) ((t + 1 : ℕ) : ℝ)) = γ :=
        (Up_angles F hrG).2.1
      have gD : (D.tile iD).localAngle (Lam F ((i : ℝ) + 1) ((t + 1 : ℕ) : ℝ)) = γ := by
        rw [Nat.cast_succ]; have := (Dn_angles F hrD).2.1
        simp only [Nat.cast_add, Nat.cast_one] at this; exact this
      have gM : (D.tile iM).localAngle (Lam F ((i : ℝ) + 1) ((t + 1 : ℕ) : ℝ)) = γ :=
        (MirUp_angles F hM hrM).1
      have hGD : iG ≠ iD := ne_of_range hrG hrD (p := Lam F i ((t + 1 : ℕ) : ℝ))
        (by simp only [Up]; exact mem3_1)
        (by simp only [Dn, Nat.cast_add, Nat.cast_one]
            exact not_mem3 F FC (Or.inl (by intro h; linarith)) (Or.inl (by intro h; linarith))
              (Or.inl (by intro h; linarith)))
      have hGM : iG ≠ iM := by
        refine ne_of_range hrG hrM (p := Lam F i ((t + 1 : ℕ) : ℝ)) (by simp only [Up]; exact mem3_1) ?_
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨Lam_ne F FC (Or.inl (by intro h; linarith)),
          Lam_ne F FC (Or.inr (by push_cast; intro h; linarith)), fun h => hM.1 h.symm⟩
      have hDM : iD ≠ iM := by
        refine ne_of_range hrD hrM (p := Lam F (((i + 1 : ℕ) : ℝ) + 1) t) (by simp only [Dn]; exact mem3_1) ?_
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        refine ⟨Lam_ne F FC (Or.inl (by push_cast; intro h; linarith)),
          Lam_ne F FC (Or.inl (by push_cast; intro h; linarith)), fun h => ?_⟩
        
        have h1 := hM.2.1
        rw [← h, dist_Lam, dist_Lam] at h1
        have e1 : ‖vec F ((((i + 1 : ℕ) : ℝ) + 1) - ((i : ℝ) + 1)) ((t : ℝ) - ((t + 1 : ℕ) : ℝ))‖
            = (e : ℝ) * f := by
          push_cast; rw [show (i : ℝ) + 1 + 1 - ((i : ℝ) + 1) = 1 by ring,
            show (t : ℝ) - ((t : ℝ) + 1) = -1 by ring, norm_vec_1m1]
        have e2 : ‖vec F ((i : ℝ) - ((i : ℝ) + 1)) ((t + 1 : ℕ) - ((t + 1 : ℕ) : ℝ))‖
            = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
          rw [show (i : ℝ) - ((i : ℝ) + 1) = -1 by ring, sub_self, norm_vec_m10]
        rw [e1, e2] at h1
        obtain ⟨hab, -, -⟩ := sides_distinct F.hco F.he (by have := F.hef; omega)
        exact hab h1
      obtain ⟨E1, E2⟩ := interior_card_eqs D F.hAng F.hM.hα' F.hM.hβ' F.hM.hγ' hYint
      have h3 : 3 ≤ ({j | (D.tile j).localAngle (Lam F ((i : ℝ) + 1) ((t + 1 : ℕ) : ℝ)) = γ} :
          Finset (Fin N)).card := by
        have hsub : ({iG, iD, iM} : Finset (Fin N)) ⊆
            ({j | (D.tile j).localAngle (Lam F ((i : ℝ) + 1) ((t + 1 : ℕ) : ℝ)) = γ} :
              Finset (Fin N)) := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact mem_filter_of gG
          · exact mem_filter_of gD
          · exact mem_filter_of gM
        have := Finset.card_le_card hsub
        rwa [Finset.card_eq_three.mpr ⟨iG, iD, iM, hGD, hGM, hDM, rfl⟩] at this
      have := card_one gA
      omega
    · exact hM'

end Erdos634.Draft.RowWallReal
end PackMod_51_01

section PackMod_51_02
open Complex

namespace Erdos634.KConj

open Erdos634.Geometry Erdos634.Geometry.CaseA.LemmaV Erdos634.Geometry.A1Field

theorem arg_exp_I {θ : ℝ} (h1 : -Real.pi < θ) (h2 : θ ≤ Real.pi) :
    arg (Complex.exp ((θ : ℂ) * I)) = θ := by
  rw [arg_exp]
  simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero]
  rw [toIocMod_eq_self]
  constructor <;> linarith

theorem exp_sub_pi (θ : ℝ) :
    Complex.exp ((θ : ℂ) * I) = -Complex.exp (((θ - Real.pi : ℝ) : ℂ) * I) := by
  have : Complex.exp (((θ - Real.pi : ℝ) : ℂ) * I)
      = Complex.exp ((θ : ℂ) * I) * Complex.exp (-(Real.pi : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; ring

theorem exp_add_pi (θ : ℝ) :
    Complex.exp ((θ : ℂ) * I) = -Complex.exp (((θ + Real.pi : ℝ) : ℂ) * I) := by
  have : Complex.exp (((θ + Real.pi : ℝ) : ℂ) * I)
      = Complex.exp ((θ : ℂ) * I) * Complex.exp ((Real.pi : ℂ) * I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [this, Complex.exp_pi_mul_I]; ring

theorem abs_arg_phase {ρ y : ℝ} (hρ : ρ ≠ 0) (hy0 : 0 < y) (hy1 : y < 1) {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1) :
    |arg ((ρ : ℂ) * Complex.exp (((ε * Real.pi * y : ℝ) : ℂ) * I))| = Real.pi * y ∨
    |arg ((ρ : ℂ) * Complex.exp (((ε * Real.pi * y : ℝ) : ℂ) * I))| = Real.pi * (1 - y) := by
  have hp := Real.pi_pos
  rcases lt_or_gt_of_ne hρ with hneg | hpos
  · right
    rcases hε with rfl | rfl
    · rw [exp_sub_pi, mul_neg, ← neg_mul, ← ofReal_neg, arg_real_mul _ (by linarith),
        arg_exp_I (by nlinarith) (by nlinarith), abs_of_neg (by nlinarith)]
      ring
    · rw [exp_add_pi, mul_neg, ← neg_mul, ← ofReal_neg, arg_real_mul _ (by linarith),
        arg_exp_I (by nlinarith) (by nlinarith), abs_of_pos (by nlinarith)]
      ring
  · left
    rcases hε with rfl | rfl
    · rw [arg_real_mul _ hpos, arg_exp_I (by nlinarith) (by nlinarith), abs_of_pos (by nlinarith)]
      ring
    · rw [arg_real_mul _ hpos, arg_exp_I (by nlinarith) (by nlinarith), abs_of_neg (by nlinarith)]
      ring

theorem cornerAngle_toC (p q r : Plane) :
    cornerAngle p q r = InnerProductGeometry.angle (toC p - toC q) (toC r - toC q) := by
  rw [cornerAngle, EuclideanGeometry.angle, ← toC.toLinearIsometry.angle_map]
  simp [vsub_eq_sub, map_sub]

variable {n m : ℕ} (hn : 0 < n) (σ : Kf n →ₐ[ℚ] ℂ)
  (hσ : σ (IntermediateField.AdjoinSimple.gen ℚ (zeta n)) = zeta n ^ m) (hm4 : (HMod.hMod (m) (4)) = 1)

noncomputable def yf (n m b : ℕ) : ℝ := ((Int.fract ((((m : ℤ) * (b : ℤ) : ℤ) : ℚ) / n) : ℚ) : ℝ)

include hn hσ in

theorem sigma_phase (q : Kf n) (hq : q ≠ 0) (b : ℕ)
    (hb : |arg (q : ℂ)| = b * Real.pi / n) :
    ∃ ρ : ℝ, ρ ≠ 0 ∧ ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      σ q = (ρ : ℂ) * Complex.exp (((ε * Real.pi * yf n m b : ℝ) : ℂ) * I) := by
  have hq' : (q : ℂ) ≠ 0 := fun h => hq (Subtype.ext h)
  
  obtain ⟨ε, hε, hθ⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ arg (q : ℂ) = ((ε * b : ℤ) : ℝ) * Real.pi / n := by
    rcases abs_eq (by positivity : (0 : ℝ) ≤ b * Real.pi / n) |>.mp hb with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; push_cast; ring⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; push_cast; ring⟩
  set E : Kf n := ⟨Complex.exp ((((ε * b : ℤ) : ℝ) * Real.pi / n : ℝ) * I), exp_int_mem hn _⟩
  have hE0 : E ≠ 0 := fun h => Complex.exp_ne_zero _ (congrArg Subtype.val h)
  set R : Kf n := q * E⁻¹
  have hRc : ((R : Kf n) : ℂ) = ((‖(q : ℂ)‖ : ℝ) : ℂ) := by
    have h1 := Complex.norm_mul_exp_arg_mul_I (q : ℂ)
    have hE' : ((E : Kf n) : ℂ) = Complex.exp ((arg (q : ℂ) : ℂ) * I) := by
      show Complex.exp (((((ε * b : ℤ) : ℝ) * Real.pi / n : ℝ)) * I) = _
      rw [hθ]
    rw [show ((R : Kf n) : ℂ) = (q : ℂ) * ((E : Kf n) : ℂ)⁻¹ by simp [R], hE', eq_comm,
      eq_mul_inv_iff_mul_eq₀ (Complex.exp_ne_zero _)]
    exact h1
  have hR0 : R ≠ 0 := mul_ne_zero hq (inv_ne_zero hE0)
  
  have hreal : (starRingEnd ℂ) (σ R) = σ R := sigma_real σ hσ R (by rw [hRc, Complex.conj_ofReal])
  set r := (σ R).re
  have hr : σ R = (r : ℂ) := (Complex.conj_eq_iff_re.mp hreal).symm
  have hr0 : r ≠ 0 := by
    intro h; rw [h, Complex.ofReal_zero] at hr
    exact hR0 (σ.toRingHom.injective (by rw [map_zero]; exact hr))
  
  have hσE := sigma_exp σ hσ hn (ε * b)
  
  set x : ℚ := (((m : ℤ) * (b : ℤ) : ℤ) : ℚ) / n
  have hq2 := Int.fract_add_floor x
  have hx : (((ε * b * m : ℤ) : ℝ) * Real.pi / n)
      = (ε : ℝ) * Real.pi * yf n m b + ((ε * ⌊x⌋ : ℤ) : ℝ) * Real.pi := by
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hxr : ((x : ℚ) : ℝ) = (((m : ℤ) * (b : ℤ) : ℤ) : ℝ) / n := by simp [x]
    have hq3 := congrArg (fun t : ℚ => (t : ℝ)) hq2
    simp only [Rat.cast_add, Rat.cast_intCast] at hq3
    have hyf : yf n m b = ((Int.fract x : ℚ) : ℝ) := rfl
    have hmb : (((m : ℤ) * (b : ℤ) : ℤ) : ℝ) = ((Int.fract x : ℚ) : ℝ) * n + (⌊x⌋ : ℝ) * n := by
      rw [← add_mul, hq3, hxr]; field_simp
    have e1 : (((ε * b * m : ℤ) : ℝ)) = (ε : ℝ) * (((m : ℤ) * (b : ℤ) : ℤ) : ℝ) := by push_cast; ring
    have e2 : ((ε * ⌊x⌋ : ℤ) : ℝ) = (ε : ℝ) * (⌊x⌋ : ℝ) := by push_cast; ring
    rw [e1, hmb, hyf, e2]
    field_simp
  refine ⟨r * (-1) ^ ⌊x⌋, ?_, ε, ?_, ?_⟩
  · exact mul_ne_zero hr0 (zpow_ne_zero _ (by norm_num))
  · rcases hε with rfl | rfl <;> simp
  · have hqRE : q = R * E := by simp [R, hE0]
    rw [hqRE, map_mul, hr, hσE]
    have e1 : Complex.exp ((((ε * b * m : ℤ) : ℝ) * Real.pi / n : ℝ) * I)
        = (((-1 : ℝ) ^ ⌊x⌋ : ℝ) : ℂ) * Complex.exp ((((ε : ℝ) * Real.pi * yf n m b : ℝ) : ℂ) * I) := by
      rw [hx]
      push_cast
      rw [add_mul, Complex.exp_add, mul_comm (Complex.exp _)]
      congr 1
      have : ((ε : ℂ) * (⌊x⌋ : ℂ) * (Real.pi : ℂ) * I) = ((ε * ⌊x⌋ : ℤ) : ℂ) * ((Real.pi : ℂ) * I) := by
        push_cast; ring
      rw [this, Complex.exp_int_mul, Complex.exp_pi_mul_I]
      rcases hε with rfl | rfl
      · simp
      · simp only [Int.reduceNeg, neg_mul, one_mul, zpow_neg]
        rw [← inv_zpow, inv_neg, inv_one]
    rw [e1]; push_cast; ring

include hσ hm4 in

theorem phi_angle (T : Tri) (hT : ∀ k, toC (T.pts k) ∈ Kf n) (v : Fin 3) (b : ℕ)
    (hb : T.angleAt v = b * Real.pi / n) (hy0 : 0 < yf n m b) :
    (phiTri hn σ hσ hm4 T hT).angleAt v = Real.pi * yf n m b ∨
    (phiTri hn σ hσ hm4 T hT).angleAt v = Real.pi * (1 - yf n m b) := by
  set z : Fin 3 → Kf n := fun k => ⟨toC (T.pts k), hT k⟩
  have hne : ∀ j : Fin 3, j ≠ v → z j - z v ≠ 0 := by
    intro j hj h
    have h' : toC (T.pts j) = toC (T.pts v) := by
      have := congrArg Subtype.val h; simpa [z, sub_eq_zero] using this
    exact hj (T.indep.injective (toC.injective h'))
  have h1 : v + 1 ≠ v := (by decide : ∀ w : Fin 3, w + 1 ≠ w) v
  have h2 : v + 2 ≠ v := (by decide : ∀ w : Fin 3, w + 2 ≠ w) v
  set q : Kf n := (z (v + 1) - z v) / (z (v + 2) - z v)
  have hq0 : q ≠ 0 := div_ne_zero (hne _ h1) (hne _ h2)
  have hcoe : ∀ j, ((z j - z v : Kf n) : ℂ) ≠ 0 → True := fun _ _ => trivial
  have hzne : ∀ j : Fin 3, j ≠ v → ((z j : ℂ) - (z v : ℂ)) ≠ 0 := by
    intro j hj h; apply hne j hj; ext; simpa using h
  
  have hang : T.angleAt v = |arg (q : ℂ)| := by
    rw [Tri.angleAt, cornerAngle_toC, Complex.angle_eq_abs_arg (hzne _ h1) (hzne _ h2)]
    simp [q, z]
  rw [hang] at hb
  obtain ⟨ρ, hρ, ε, hε, hσq⟩ := sigma_phase hn σ hσ q hq0 b hb
  
  have hzne' : ∀ j : Fin 3, j ≠ v → σ (z j) - σ (z v) ≠ 0 := by
    intro j hj h
    rw [← map_sub] at h
    exact hne j hj (σ.toRingHom.injective (by rw [map_zero]; exact h))
  have hang' : (phiTri hn σ hσ hm4 T hT).angleAt v = |arg (σ q)| := by
    rw [Tri.angleAt, cornerAngle_toC, toC_phiTri, toC_phiTri, toC_phiTri]
    show InnerProductGeometry.angle (σ (z (v + 1)) - σ (z v)) (σ (z (v + 2)) - σ (z v)) = _
    rw [Complex.angle_eq_abs_arg (hzne' _ h1) (hzne' _ h2)]
    simp [q, map_div₀, map_sub, sw, z]
  have hy1 : yf n m b < 1 := by
    rw [yf]; exact_mod_cast Int.fract_lt_one _
  rw [hang', hσq]
  exact abs_arg_phase hρ hy0 hy1 hε

end Erdos634.KConj
end PackMod_51_02

section PackMod_51_03
namespace Erdos634.Draft.RowWallReal

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.HalfTurnR3R4
open Erdos634.Draft.HalfTurnR3R4Glue Erdos634.Draft.CornerAdjacency
open Erdos634.Draft.HalfTurnR3R4Order Erdos634.Draft.MirrorStripR2Real
open Erdos634.Draft.HalfTurnR4Real

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ}
variable (F : HFrame D e f α β γ)

def T2c (F : HFrame D e f α β γ) (i t : ℕ) : Set Plane :=
  {F.A + (i : ℝ) • (F.V - F.A) + (t : ℝ) • (F.P - F.A),
    F.V + (i : ℝ) • (F.V - F.A) + (t : ℝ) • (F.P - F.A),
    F.P + (i : ℝ) • (F.V - F.A) + (t : ℝ) • (F.P - F.A)}

def Kc (F : HFrame D e f α β γ) (i t : ℕ) : Set Plane :=
  {F.V + (i : ℝ) • (F.V - F.A) + (t : ℝ) • (F.P - F.A),
    F.P + (i : ℝ) • (F.V - F.A) + (t : ℝ) • (F.P - F.A),
    F.V + F.P - F.A + (i : ℝ) • (F.V - F.A) + (t : ℝ) • (F.P - F.A)}

theorem VA_vec (FC : ApexPlacement.FrameCoords F) : F.V - F.A = vec F (1 + cb e f) (-1) := by
  rw [V_eq F FC]; simp only [Lam]; abel

theorem PA_vec : F.P - F.A = vec F 1 0 := by simp [vec, w]

theorem T2c_eq (FC : ApexPlacement.FrameCoords F) (i t : ℕ) :
    T2c F i t = {Lam F ((i : ℝ) * (1 + cb e f) + t) (-(i : ℝ)),
      Lam F (((i : ℝ) + 1) * (1 + cb e f) + t) (-((i : ℝ) + 1)),
      Lam F ((i : ℝ) * (1 + cb e f) + t + 1) (-(i : ℝ))} := by
  have hV : F.V = F.A + vec F (1 + cb e f) (-1) := by rw [← VA_vec F FC]; abel
  have hP : F.P = F.A + vec F 1 0 := by rw [← PA_vec F]; abel
  rw [T2c, VA_vec F FC, PA_vec F, hV, hP]
  simp only [Lam, vec]
  congr 1
  · module
  congr 1
  · module
  · rw [Set.singleton_eq_singleton_iff]; module

theorem Kc_eq (FC : ApexPlacement.FrameCoords F) (i t : ℕ) :
    Kc F i t = {Lam F (((i : ℝ) + 1) * (1 + cb e f) + t) (-((i : ℝ) + 1)),
      Lam F ((i : ℝ) * (1 + cb e f) + t + 1) (-(i : ℝ)),
      Lam F (((i : ℝ) + 1) * (1 + cb e f) + t + 1) (-((i : ℝ) + 1))} := by
  have hV : F.V = F.A + vec F (1 + cb e f) (-1) := by rw [← VA_vec F FC]; abel
  have hP : F.P = F.A + vec F 1 0 := by rw [← PA_vec F]; abel
  rw [Kc, VA_vec F FC, PA_vec F, hV, hP]
  simp only [Lam, vec]
  congr 1
  · module
  congr 1
  · module
  · rw [Set.singleton_eq_singleton_iff]; module

theorem Lam_interior2 (FC : ApexPlacement.FrameCoords F) {x y : ℝ} (hx : 0 < x)
    (hxy : 0 < x * (2 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2) + y * (3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2))
    (hlt : x + y < f) : Lam F x y ∈ interior D.target.carrier := by
  obtain ⟨s3, t3, hs3, ht3, hP, hv3, hsum3⟩ := FC.hP
  have hf := f_pos' F
  have hf0 : (f : ℝ) ≠ 0 := hf.ne'
  have heR : (2 : ℝ) ≤ e := by exact_mod_cast F.he
  have hefR : (e : ℝ) + 2 ≤ f := by exact_mod_cast F.hef
  have hK3 : 0 < 3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by nlinarith
  have hL : Lam F x y = F.A + ((x * s3 + y * (1 / (f : ℝ))) • ((F.A + ((f : ℝ) ^ 3) • F.uL) - F.A)
      + (x * t3) • (F.R - F.A)) := by
    have hv : ((f : ℝ) ^ 2) • F.uL = (1 / (f : ℝ)) • (((f : ℝ) ^ 3) • F.uL) := by
      rw [smul_smul]; congr 1; field_simp
    simp only [Lam, vec, w, v]
    rw [hP, hv, add_sub_cancel_left]
    module
  rw [hL]
  have htv' : t3 = f / (3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2) := by
    rw [eq_div_iff hK3.ne']; exact hv3
  have hsv : s3 = 1 / (f : ℝ) - t3 := by linarith
  have h1 : 0 < x * s3 + y * (1 / (f : ℝ)) := by
    rw [hsv]
    have : x * (1 / (f : ℝ) - t3) + y * (1 / (f : ℝ))
        = (x * (2 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2) + y * (3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2)) /
          ((f : ℝ) * (3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2)) := by
      have hK3' : 3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2 ≠ 0 := hK3.ne'
      have hK3'' : (f : ℝ) ^ 2 * 3 - (e : ℝ) ^ 2 ≠ 0 := by intro h; apply hK3'; linarith
      rw [eq_div_iff (mul_ne_zero hf0 hK3'), htv']
      field_simp
      ring
    rw [this]; positivity
  have h := FC.hcone.inter (x * s3 + y * (1 / (f : ℝ))) (x * t3) 1 h1 (by positivity) one_pos (by
    rw [one_mul, show x * s3 + y * (1 / (f : ℝ)) + x * t3 = x * (s3 + t3) + y * (1 / f) by ring,
      hsum3, show x * (1 / (f : ℝ)) + y * (1 / f) = (x + y) / f by ring, div_lt_one hf]
    exact hlt)
  rwa [one_smul] at h

noncomputable def adF (F : HFrame D e f α β γ) : Plane →ₗ[ℝ] ℝ := col F + cb e f • rho F

theorem adF_vec (FC : ApexPlacement.FrameCoords F) (p q : ℝ) :
    adF F (vec F p q) = p + cb e f * q := by
  simp only [adF, LinearMap.add_apply, LinearMap.smul_apply, col_vec F FC, rho_vec F FC,
    smul_eq_mul]

theorem adF_Lam (FC : ApexPlacement.FrameCoords F) (x y : ℝ) :
    adF F (Lam F x y) = adF F F.A + (x + cb e f * y) := by
  rw [Lam, map_add, adF_vec F FC]

theorem adF_ne (FC : ApexPlacement.FrameCoords F) : adF F ≠ 0 := by
  intro h; have := adF_vec F FC 1 0; rw [h, LinearMap.zero_apply] at this; norm_num at this

noncomputable def adChain (F : HFrame D e f α β γ) (x : ℝ) : Finset (Fin N × Fin 3) :=
  D.toDissection.lineChain (-(adF F)) (-(adF F F.A + x))

theorem mem_adChain {x : ℝ} {z : Fin N} {m : Fin 3}
    (h1 : adF F ((D.tile z).pts m) = adF F F.A + x)
    (h2 : adF F ((D.tile z).pts (m + 1)) = adF F F.A + x)
    (hall : ∀ k, adF F F.A + x ≤ adF F ((D.tile z).pts k)) : (z, m) ∈ adChain F x := by
  rw [adChain, Dissection.mem_lineChain]
  simp only [LinearMap.neg_apply, neg_inj, neg_le_neg_iff]
  exact ⟨h1, h2, hall⟩

include F in
theorem cb_poly : (1 + cb e f) * (2 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2) - (3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2)
    = (f : ℝ) ^ 4 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) := by
  obtain ⟨-, hb0, -, -, -⟩ := consts F
  rw [cb]; field_simp; ring

theorem ad_interior (FC : ApexPlacement.FrameCoords F) (K : ℕ) (hK : 1 ≤ K)
    (hKc : (K : ℝ) * (f : ℝ) ^ 2 < (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) {s : ℝ} (hs0 : 0 ≤ s)
    (hsK : s ≤ K) : Lam F ((K : ℝ) + s * cb e f) (-s) ∈ interior D.target.carrier := by
  obtain ⟨ha0, hb0, hc0, hbc, hac⟩ := consts F
  obtain ⟨hcb0, hcb1⟩ := cb_pos F
  have hKR : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have heR : (2 : ℝ) ≤ e := by exact_mod_cast F.he
  have hefR : (e : ℝ) + 2 ≤ f := by exact_mod_cast F.hef
  have hq : 0 < (f : ℝ) ^ 4 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) :=
    div_pos (pow_pos (f_pos' F) 4) hb0
  have hpoly := cb_poly F
  have h2 : 0 < 2 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by nlinarith
  have hKcb : (K : ℝ) * cb e f < f := by
    rw [cb, ← mul_div_assoc, div_lt_iff₀ hb0]; linarith
  apply Lam_interior2 F FC (by positivity)
  · 
    set δ := cb e f * (2 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2) - (3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2) with hδ
    have hform : ((K : ℝ) + s * cb e f) * (2 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2)
        + -s * (3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2) = K * (2 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2) + s * δ := by
      rw [hδ]; ring
    rw [hform]
    rcases le_or_gt 0 δ with hd | hd
    · have : 0 ≤ s * δ := mul_nonneg hs0 hd
      have : 0 < (K : ℝ) * (2 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2) := by positivity
      linarith
    · have h1 : (K : ℝ) * δ ≤ s * δ := mul_le_mul_of_nonpos_right hsK hd.le
      have h3 : 0 < (2 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2) + δ := by rw [hδ]; linarith
      have : 0 < (K : ℝ) * ((2 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2) + δ) := by positivity
      linarith only [this, h1]
  · 
    have : s * (cb e f - 1) ≤ K * (cb e f - 1) := mul_le_mul_of_nonneg_right hsK (by linarith)
    linarith only [this, hKcb]

set_option maxHeartbeats 1000000 in

theorem ad_all (L : LFrame F) (K : ℕ) (hK : 1 ≤ K) (hKf : K + 1 ≤ f)
    (hKc : (K : ℝ) * (f : ℝ) ^ 2 < (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2))
    (hT2 : ∀ i t, i + t + 1 = K → Present D (T2c F i t))
    (hs0 : ¬ TraceCovering.Straddled D.toDissection (-(adF F)) (-(adF F F.A + (K : ℝ)))
      (Lam F (K : ℝ) 0))
    (hsK : ¬ TraceCovering.Straddled D.toDissection (-(adF F)) (-(adF F F.A + (K : ℝ)))
      (Lam F ((K : ℝ) + K * cb e f) (-(K : ℝ)))) :
    ∀ ε ∈ adChain F (K : ℝ), ∀ p q ℓ : ℝ, 0 < ℓ → -(K : ℝ) < q → q ≤ 0 →
      p + cb e f * q = (K : ℝ) →
      EdgeIs D ε (Lam F p q)
        (Lam F (p + ℓ / ((e : ℝ) * f) * cb e f) (q - ℓ / ((e : ℝ) * f))) →
      ℓ = (e : ℝ) * f := by
  classical
  have FC := L.FC
  obtain ⟨ha0, hb0, hc0, hbc, hac⟩ := consts F
  obtain ⟨hcb0, hcb1⟩ := cb_pos F
  have hKR : (K : ℝ) + 1 ≤ f := by exact_mod_cast hKf
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hu1 : ‖(1 / ((e : ℝ) * f)) • vec F (cb e f) (-1)‖ = 1 := by
    rw [norm_smul, norm_VP, Real.norm_of_nonneg (by positivity), one_div_mul_cancel ha0.ne']
  have hu0 := TraceCovering.ne_zero_of_norm hu1
  have hφu : adF F ((1 / ((e : ℝ) * f)) • vec F (cb e f) (-1)) = 0 := by
    rw [map_smul, adF_vec F FC]; simp
  have hg : adF F ≠ 0 := adF_ne F FC
  have hg' : (-(adF F) : Plane →ₗ[ℝ] ℝ) ≠ 0 := fun h => hg (neg_eq_zero.mp h)
  have hgd : ∀ y, (-(adF F)) y = -(adF F F.A + (K : ℝ)) ↔ adF F y = adF F F.A + (K : ℝ) :=
    TraceCovering.neg_iff
  have hX : adF F (Lam F (K : ℝ) 0) = adF F F.A + (K : ℝ) := by rw [adF_Lam F FC]; ring
  have hrow : ∀ x : ℝ, Lam F (K : ℝ) 0 + x • ((1 / ((e : ℝ) * f)) • vec F (cb e f) (-1))
      = Lam F ((K : ℝ) + x / ((e : ℝ) * f) * cb e f) (-(x / ((e : ℝ) * f))) := by
    intro x
    rw [smul_smul, vec_smul]
    apply Lam_add_eq F <;> ring
  have hst : (0 : ℝ) ≤ (K : ℝ) * ((e : ℝ) * f) := by positivity
  have hint : ∀ x ∈ Set.Ioo 0 ((K : ℝ) * ((e : ℝ) * f)),
      Lam F (K : ℝ) 0 + x • ((1 / ((e : ℝ) * f)) • vec F (cb e f) (-1))
        ∈ interior D.target.carrier := by
    intro x hx
    rw [hrow]
    have h1 : x / ((e : ℝ) * f) < (K : ℝ) := by rw [div_lt_iff₀ ha0]; exact hx.2
    exact ad_interior F FC K hK hKc (div_nonneg hx.1.le ha0.le) h1.le
  have hwall : ∀ x ∈ Set.Ioo 0 ((K : ℝ) * ((e : ℝ) * f)), ∀ i,
      Lam F (K : ℝ) 0 + x • ((1 / ((e : ℝ) * f)) • vec F (cb e f) (-1))
        ∉ interior (D.tile i).carrier := by
    intro x hx i
    have hq0 : 0 ≤ x / ((e : ℝ) * f) := div_nonneg hx.1.le ha0.le
    have hk1 : ((⌊x / ((e : ℝ) * f)⌋₊ : ℕ) : ℝ) ≤ x / ((e : ℝ) * f) := Nat.floor_le hq0
    have hk2 : x / ((e : ℝ) * f) < ((⌊x / ((e : ℝ) * f)⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    set k := ⌊x / ((e : ℝ) * f)⌋₊ with hk
    have hkx : (k : ℝ) * ((e : ℝ) * f) ≤ x := by rwa [le_div_iff₀ ha0] at hk1
    have hxk : x < ((k : ℝ) + 1) * ((e : ℝ) * f) := by rwa [div_lt_iff₀ ha0] at hk2
    have hkK : k < K := by
      have h1 : (k : ℝ) * ((e : ℝ) * f) < (K : ℝ) * ((e : ℝ) * f) := lt_of_le_of_lt hkx hx.2
      exact_mod_cast lt_of_mul_lt_mul_right h1 ha0.le
    obtain ⟨t', ht'⟩ : ∃ t', k + t' + 1 = K := ⟨K - k - 1, by omega⟩
    have ht'R : (t' : ℝ) = (K : ℝ) - k - 1 := by
      have : ((k + t' + 1 : ℕ) : ℝ) = K := by exact_mod_cast ht'
      push_cast at this; linarith
    obtain ⟨iz, hiz⟩ := hT2 k t' ht'
    rw [T2c_eq F FC] at hiz
    have hP : Lam F ((k : ℝ) * (1 + cb e f) + t' + 1) (-(k : ℝ)) ∈ Set.range (D.tile iz).pts := by
      rw [hiz]; exact mem3_3
    have hQ : Lam F (((k : ℝ) + 1) * (1 + cb e f) + t') (-((k : ℝ) + 1))
        ∈ Set.range (D.tile iz).pts := by rw [hiz]; exact mem3_2
    obtain ⟨m, hm⟩ := edge_idx hP hQ (Lam_ne F FC (Or.inr (by intro h; linarith)))
    have e1 : Lam F ((k : ℝ) * (1 + cb e f) + t' + 1) (-(k : ℝ)) = Lam F (K : ℝ) 0
        + ((k : ℝ) * ((e : ℝ) * f)) • ((1 / ((e : ℝ) * f)) • vec F (cb e f) (-1)) := by
      rw [hrow, mul_div_cancel_right₀ _ ha0.ne']; congr 1; rw [ht'R]; ring
    have e2 : Lam F (((k : ℝ) + 1) * (1 + cb e f) + t') (-((k : ℝ) + 1)) = Lam F (K : ℝ) 0
        + (((k : ℝ) + 1) * ((e : ℝ) * f)) • ((1 / ((e : ℝ) * f)) • vec F (cb e f) (-1)) := by
      rw [hrow, mul_div_cancel_right₀ _ ha0.ne']; congr 1; rw [ht'R]; ring
    have hseg : Lam F (K : ℝ) 0 + x • ((1 / ((e : ℝ) * f)) • vec F (cb e f) (-1)) ∈
        segment ℝ (Lam F ((k : ℝ) * (1 + cb e f) + t' + 1) (-(k : ℝ)))
          (Lam F (((k : ℝ) + 1) * (1 + cb e f) + t') (-((k : ℝ) + 1))) := by
      rw [e1, e2, TraceCovering.segment_param]
      exact ⟨x, ⟨le_trans (min_le_left _ _) hkx, le_trans hxk.le (le_max_right _ _)⟩, rfl⟩
    have hmem : Lam F (K : ℝ) 0 + x • ((1 / ((e : ℝ) * f)) • vec F (cb e f) (-1))
        ∈ (D.tile iz).edge m := by
      rw [Tri.edge]
      rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hseg
      · rw [h1, h2, segment_symm]; exact hseg
    exact D.toDissection.edge_point_not_interior hmem i
  have hs : ¬ TraceCovering.Straddled D.toDissection (-(adF F)) (-(adF F F.A + (K : ℝ)))
      (Lam F (K : ℝ) 0 + (0 : ℝ) • ((1 / ((e : ℝ) * f)) • vec F (cb e f) (-1))) := by
    rw [zero_smul, add_zero]; exact hs0
  have hKe : Lam F (K : ℝ) 0 + ((K : ℝ) * ((e : ℝ) * f)) • ((1 / ((e : ℝ) * f)) • vec F (cb e f) (-1))
      = Lam F ((K : ℝ) + K * cb e f) (-(K : ℝ)) := by
    rw [hrow, mul_div_cancel_right₀ _ ha0.ne']
  have ht : ¬ TraceCovering.Straddled D.toDissection (-(adF F)) (-(adF F F.A + (K : ℝ)))
      (Lam F (K : ℝ) 0 + ((K : ℝ) * ((e : ℝ) * f)) • ((1 / ((e : ℝ) * f)) • vec F (cb e f) (-1))) := by
    rw [hKe]; exact hsK
  have hsum := TraceCovering.wall_sum (D := D.toDissection) hg' hgd hg hX hφu hu1 hst hint hwall
    hs ht
  intro ε hε p q ℓ hℓ hq1 hq2 hpq hE
  have hpq' : (D.tile ε.1).pts ε.2 ≠ (D.tile ε.1).pts (ε.2 + 1) :=
    pts_ne _ (TraceCovering.fin3_succ_ne ε.2)
  have hPe : Lam F p q = Lam F (K : ℝ) 0 +
      ((-q) * ((e : ℝ) * f)) • ((1 / ((e : ℝ) * f)) • vec F (cb e f) (-1)) := by
    rw [hrow, mul_div_cancel_right₀ _ ha0.ne']; congr 1
    · linarith
    · ring
  have hQe : Lam F (p + ℓ / ((e : ℝ) * f) * cb e f) (q - ℓ / ((e : ℝ) * f)) =
      Lam F (K : ℝ) 0 + ((-q) * ((e : ℝ) * f) + ℓ) •
        ((1 / ((e : ℝ) * f)) • vec F (cb e f) (-1)) := by
    rw [hrow, add_div, mul_div_cancel_right₀ _ ha0.ne']; congr 1
    · linarith
    · ring
  have hx0 : 0 ≤ (-q) * ((e : ℝ) * f) := mul_nonneg (by linarith) ha0.le
  have hxK : (-q) * ((e : ℝ) * f) < (K : ℝ) * ((e : ℝ) * f) :=
    mul_lt_mul_of_pos_right (by linarith) ha0
  by_cases hin : (-q) * ((e : ℝ) * f) + ℓ ≤ (K : ℝ) * ((e : ℝ) * f)
  · have hseg : ∀ x, 0 ≤ x → x ≤ (K : ℝ) * ((e : ℝ) * f) →
        Lam F (K : ℝ) 0 + x • ((1 / ((e : ℝ) * f)) • vec F (cb e f) (-1)) ∈
          segment ℝ (Lam F (K : ℝ) 0 + (0 : ℝ) • ((1 / ((e : ℝ) * f)) • vec F (cb e f) (-1)))
            (Lam F (K : ℝ) 0 + ((K : ℝ) * ((e : ℝ) * f)) •
              ((1 / ((e : ℝ) * f)) • vec F (cb e f) (-1))) := by
      intro x hx0 hx1
      rw [TraceCovering.segment_param, min_eq_left hst, max_eq_right hst]
      exact ⟨x, ⟨hx0, hx1⟩, rfl⟩
    have hb1 := hseg _ hx0 hxK.le
    have hb2 := hseg _ (by linarith) hin
    rw [← hPe] at hb1
    rw [← hQe] at hb2
    have hsub : (D.tile ε.1).edge ε.2 ⊆ segment ℝ
        (Lam F (K : ℝ) 0 + (0 : ℝ) • ((1 / ((e : ℝ) * f)) • vec F (cb e f) (-1)))
        (Lam F (K : ℝ) 0 + ((K : ℝ) * ((e : ℝ) * f)) •
          ((1 / ((e : ℝ) * f)) • vec F (cb e f) (-1))) := by
      rw [Tri.edge]
      rcases pair_cases hE hpq' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact (convex_segment _ _).segment_subset hb1 hb2
      · exact (convex_segment _ _).segment_subset hb2 hb1
    have hd : dist (Lam F p q) (Lam F (p + ℓ / ((e : ℝ) * f) * cb e f) (q - ℓ / ((e : ℝ) * f)))
        = ℓ := by
      rw [hPe, hQe, TraceCovering.dist_param hu1, max_eq_right (by linarith),
        min_eq_left (by linarith)]; ring
    have hdM : dist ((D.tile ε.1).pts ε.2) ((D.tile ε.1).pts (ε.2 + 1)) = ℓ := by
      rcases pair_cases hE hpq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hd
      · rw [h1, h2, dist_comm]; exact hd
    set sF := (D.toDissection.lineChain (-(adF F)) (-(adF F F.A + (K : ℝ)))).filter
      (fun ε' => (D.tile ε'.1).edge ε'.2 ⊆ segment ℝ
        (Lam F (K : ℝ) 0 + (0 : ℝ) • ((1 / ((e : ℝ) * f)) • vec F (cb e f) (-1)))
        (Lam F (K : ℝ) 0 + ((K : ℝ) * ((e : ℝ) * f)) •
          ((1 / ((e : ℝ) * f)) • vec F (cb e f) (-1)))) with hsF
    have hmemS : ε ∈ sF := Finset.mem_filter.mpr ⟨hε, hsub⟩
    rw [← Finset.add_sum_erase sF _ hmemS] at hsum
    obtain ⟨P', Q', R', hPQR, -⟩ := Erdos634.Geometry.sum_three_values (sF.erase ε)
      (fun ε' => dist ((D.tile ε'.1).pts ε'.2) ((D.tile ε'.1).pts (ε'.2 + 1)))
      ((e : ℝ) * f) ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) ((f : ℝ) ^ 2)
      (fun ε _ => edge_len_mem D F.hM.hs0 F.hM.hs1 F.hM.hs2 ε.1 ε.2)
    rw [hdM] at hsum
    have hee : e ^ 2 ≤ f ^ 2 := Nat.pow_le_pow_left (by have := F.hef; omega) 2
    have hb' : f ^ 2 - e ^ 2 + e ^ 2 = f ^ 2 := Nat.sub_add_cancel hee
    rcases edge_len_mem D F.hM.hs0 F.hM.hs1 F.hM.hs2 ε.1 ε.2 with h | h | h <;> rw [hdM] at h
    · exact h
    · exfalso
      have hreal : ((P' * (e * f) + (Q' + 1) * (f ^ 2 - e ^ 2) + R' * f ^ 2 : ℕ) : ℝ)
          = ((K * (e * f) : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hee]; rw [h] at hsum; linarith only [hsum, hPQR]
      have hnat : P' * (e * f) + (Q' + 1) * (f ^ 2 - e ^ 2) + R' * f ^ 2 = K * (e * f) := by
        exact_mod_cast hreal
      have := Inflation.a_side_no_b e f (f ^ 2 - e ^ 2) K P' (Q' + 1) R'
        (by have := F.he; omega) (by have := F.hef; omega) F.hco hb' (by omega) hnat
      omega
    · exfalso
      have hreal : ((P' * (e * f) + Q' * (f ^ 2 - e ^ 2) + (R' + 1) * f ^ 2 : ℕ) : ℝ)
          = ((K * (e * f) : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hee]; rw [h] at hsum; linarith only [hsum, hPQR]
      have hnat : P' * (e * f) + Q' * (f ^ 2 - e ^ 2) + (R' + 1) * f ^ 2 = K * (e * f) := by
        exact_mod_cast hreal
      have hQ0 := Inflation.a_side_no_b e f (f ^ 2 - e ^ 2) K P' Q' (R' + 1)
        (by have := F.he; omega) (by have := F.hef; omega) F.hco hb' (by omega) hnat
      rw [hQ0, zero_mul, add_zero] at hnat
      have := Inflation.a_side_rigid e f K P' (R' + 1) (by have := F.he; omega)
        (by have := F.hef; omega) F.hco (by omega) hnat
      omega
  · 
    exfalso
    push Not at hin
    apply ht
    refine ⟨ε, hε, ?_⟩
    have hopen : Lam F (K : ℝ) 0 + ((K : ℝ) * ((e : ℝ) * f)) •
        ((1 / ((e : ℝ) * f)) • vec F (cb e f) (-1)) ∈
        openSegment ℝ (Lam F p q) (Lam F (p + ℓ / ((e : ℝ) * f) * cb e f) (q - ℓ / ((e : ℝ) * f))) := by
      rw [hPe, hQe, TraceCovering.openSegment_param (by linarith), min_eq_left (by linarith),
        max_eq_right (by linarith)]
      exact ⟨_, ⟨hxK, hin⟩, rfl⟩
    rcases pair_cases hE hpq' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact hopen
    · rw [openSegment_symm]; exact hopen

def MirT2 (F : HFrame D e f α β γ) (K s : ℕ) : Prop :=
  ∃ M : Plane, IsMirror (Lam F ((K : ℝ) - 1 + s * cb e f) (-(s : ℝ)))
      (Lam F ((K : ℝ) + ((s : ℝ) + 1) * cb e f) (-((s : ℝ) + 1)))
      (Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ))) M ∧
    Present D {Lam F ((K : ℝ) + ((s : ℝ) + 1) * cb e f) (-((s : ℝ) + 1)),
      Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ)), M}

theorem T2c_range (FC : ApexPlacement.FrameCoords F) {K s t : ℕ} (hst : s + t + 1 = K)
    {z : Fin N} (hz : Set.range (D.tile z).pts = T2c F s t) :
    Set.range (D.tile z).pts = {Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ)),
      Lam F ((K : ℝ) + ((s : ℝ) + 1) * cb e f) (-((s : ℝ) + 1)),
      Lam F ((K : ℝ) - 1 + s * cb e f) (-(s : ℝ))} := by
  have hR : ((s + t + 1 : ℕ) : ℝ) = K := by exact_mod_cast hst
  push_cast at hR
  rw [hz, T2c_eq F FC]
  have a1 : Lam F ((s : ℝ) * (1 + cb e f) + t) (-(s : ℝ))
      = Lam F ((K : ℝ) - 1 + s * cb e f) (-(s : ℝ)) := by congr 1; linarith
  have a2 : Lam F (((s : ℝ) + 1) * (1 + cb e f) + t) (-((s : ℝ) + 1))
      = Lam F ((K : ℝ) + ((s : ℝ) + 1) * cb e f) (-((s : ℝ) + 1)) := by congr 1; linarith
  have a3 : Lam F ((s : ℝ) * (1 + cb e f) + t + 1) (-(s : ℝ))
      = Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ)) := by congr 1; linarith
  rw [a1, a2, a3]
  ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]

theorem Kc_range (FC : ApexPlacement.FrameCoords F) {K s t : ℕ} (hst : s + t + 1 = K)
    {z : Fin N} (hz : Set.range (D.tile z).pts = Kc F s t) :
    Set.range (D.tile z).pts = {Lam F ((K : ℝ) + ((s : ℝ) + 1) * cb e f) (-((s : ℝ) + 1)),
      Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ)),
      Lam F ((K : ℝ) + 1 + ((s : ℝ) + 1) * cb e f) (-((s : ℝ) + 1))} := by
  have hR : ((s + t + 1 : ℕ) : ℝ) = K := by exact_mod_cast hst
  push_cast at hR
  rw [hz, Kc_eq F FC]
  have a1 : Lam F (((s : ℝ) + 1) * (1 + cb e f) + t) (-((s : ℝ) + 1))
      = Lam F ((K : ℝ) + ((s : ℝ) + 1) * cb e f) (-((s : ℝ) + 1)) := by congr 1; linarith
  have a2 : Lam F ((s : ℝ) * (1 + cb e f) + t + 1) (-(s : ℝ))
      = Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ)) := by congr 1; linarith
  have a3 : Lam F (((s : ℝ) + 1) * (1 + cb e f) + t + 1) (-((s : ℝ) + 1))
      = Lam F ((K : ℝ) + 1 + ((s : ℝ) + 1) * cb e f) (-((s : ℝ) + 1)) := by congr 1; linarith
  rw [a1, a2, a3]

set_option maxHeartbeats 1000000 in

theorem ad_one (L : LFrame F) (K s t : ℕ) (hst : s + t + 1 = K) (hKf : K + 1 ≤ f)
    (hKc : (K : ℝ) * (f : ℝ) ^ 2 < (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2))
    (hall : ∀ ε ∈ adChain F (K : ℝ), ∀ p q ℓ : ℝ, 0 < ℓ → -(K : ℝ) < q → q ≤ 0 →
      p + cb e f * q = (K : ℝ) →
      EdgeIs D ε (Lam F p q)
        (Lam F (p + ℓ / ((e : ℝ) * f) * cb e f) (q - ℓ / ((e : ℝ) * f))) →
      ℓ = (e : ℝ) * f)
    {iG : Fin N} (hrG : Set.range (D.tile iG).pts = T2c F s t)
    (hns : ∀ z, (D.tile z).localAngle (Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ))) ≠ Real.pi ∧
      (D.tile z).localAngle (Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ))) ≠ 2 * Real.pi) :
    Present D (Kc F s t) ∨ MirT2 F K s := by
  classical
  have FC := L.FC
  obtain ⟨ha0, hb0, hc0, hbc, hac⟩ := consts F
  obtain ⟨hab, hac', hbc'⟩ := sides_distinct F.hco F.he (by have := F.hef; omega)
  obtain ⟨hcb0, hcb1⟩ := cb_pos F
  have hK := K_ne F FC
  have hK2 := mul_self_pos.mpr hK
  have hR : ((s + t + 1 : ℕ) : ℝ) = K := by exact_mod_cast hst
  push_cast at hR
  have hsK : (s : ℝ) + 1 ≤ K := by linarith [(Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
  have hYint : Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ)) ∈ interior D.target.carrier :=
    ad_interior F FC K (by omega) hKc (by positivity) (by linarith)
  have rG := T2c_range F FC hst hrG
  obtain ⟨mG, hmG, hflG⟩ := flank_of_range rG
  rw [Lam_sub_eq F (by ring : ((K : ℝ) + ((s : ℝ) + 1) * cb e f) - ((K : ℝ) + s * cb e f) = cb e f)
      (by ring : (-((s : ℝ) + 1)) - (-(s : ℝ)) = -1),
    Lam_sub_eq F (by ring : ((K : ℝ) - 1 + s * cb e f) - ((K : ℝ) + s * cb e f) = -1)
      (by ring : (-(s : ℝ)) - (-(s : ℝ)) = 0)] at hflG
  obtain ⟨z, hzG, hYz, hcz⟩ := flank_neighbour_dissection D.toDissection hYint hmG hflG
  rcases hcz with ⟨mz, hmz, U, W, hUW, S, hS, hU0, hside⟩ | ⟨m', hm0, hmpos, hcr, -⟩
  swap
  · exact (hedge_of_ns hns (vec F (cb e f) (-1)) z m' hm0 hmpos hcr).elim
  have hU0n : ‖vec F (cb e f) (-1)‖ = (e : ℝ) * f := norm_VP F
  have hUne : U ≠ 0 := by
    intro h; rw [h, smul_zero] at hU0; rw [hU0, norm_zero] at hU0n; linarith
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℝ, ‖U‖ = ℓ := ⟨_, rfl⟩
  have hℓ : 0 < ℓ := hℓdef ▸ norm_pos_iff.mpr hUne
  have hUe : U = (ℓ / ((e : ℝ) * f)) • vec F (cb e f) (-1) := flank_eq hS hU0 hℓdef hU0n ha0
  have hφU : adF F U = 0 := by
    have := congrArg (adF F) hU0
    rw [map_smul, adF_vec F FC, smul_eq_mul] at this
    rcases mul_eq_zero.mp (by linarith : S * adF F U = 0) with h | h
    · linarith
    · exact h
  have hφW : 0 < adF F W := by
    have hW := vec_coords F FC W
    rw [hW, cross_vec, cross_vec] at hside
    rw [hW, adF_vec F FC]
    by_contra! h
    linarith only [hside, mul_nonpos_of_nonpos_of_nonneg h hK2.le]
  have hY : adF F (Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ))) = adF F F.A + (K : ℝ) := by
    rw [adF_Lam F FC]; ring
  have hall3 : ∀ k, adF F F.A + (K : ℝ) ≤ adF F ((D.tile z).pts k) := by
    intro k
    have hk : (D.tile z).pts k ∈ Set.range (D.tile z).pts := ⟨k, rfl⟩
    rw [ApexPlacement.range_of_flank hmz hUW] at hk
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with h | h | h <;> rw [h]
    · rw [hY]
    · rw [map_add, hY, hφU, add_zero]
    · rw [map_add, hY]; linarith
  obtain ⟨idx, hidx, hE⟩ : ∃ idx : Fin 3, (z, idx) ∈ adChain F (K : ℝ) ∧
      EdgeIs D (z, idx) (Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ)))
        (Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ)) + U) := by
    rcases hUW with ⟨h1, -⟩ | ⟨h1, -⟩
    · have e1 : (D.tile z).pts (mz + 1) = Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ)) + U := by
        rw [h1]; abel
      refine ⟨mz, mem_adChain F (by rw [hmz, hY]) (by rw [e1, map_add, hY, hφU, add_zero])
        hall3, ?_⟩
      simp only [EdgeIs]; rw [hmz, e1]
    · have e1 : (D.tile z).pts (mz + 2) = Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ)) + U := by
        rw [h1]; abel
      have e2 : (D.tile z).pts (mz + 2 + 1) = Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ)) := by
        rw [fin3_add_two_add_one]; exact hmz
      refine ⟨mz + 2, mem_adChain F (by rw [e1, map_add, hY, hφU, add_zero])
        (by rw [e2, hY]) hall3, ?_⟩
      simp only [EdgeIs]; rw [e1, e2, Set.pair_comm]
  have hUlam : Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ)) + U =
      Lam F ((K : ℝ) + s * cb e f + ℓ / ((e : ℝ) * f) * cb e f) (-(s : ℝ) - ℓ / ((e : ℝ) * f)) := by
    rw [hUe, vec_smul]; apply Lam_add_eq F <;> ring
  rw [hUlam] at hE
  have hla := hall (z, idx) hidx _ _ _ hℓ (by linarith) (by linarith) (by ring) hE
  have hU1 : U = vec F (cb e f) (-1) := by rw [hUe, hla, div_self ha0.ne', one_smul]
  have hang := localAngle_at_own_vertex_mem D α β γ F.hM.hα' F.hM.hβ' F.hM.hγ' z mz
  rw [hmz] at hang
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
      (by rw [hWc, norm_V]) (by rw [hopp, dist_add_vec, show cb e f - (1 + cb e f) = -1 by ring,
        show (-1 : ℝ) - -1 = 0 by ring, norm_vec_m10])
    obtain ⟨iK, hK'⟩ : ∃ iK, iK = z := ⟨z, rfl⟩
    refine ⟨z, ?_⟩
    rw [hr, Kc_eq F FC]
    have a1 : Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ)) + vec F (cb e f) (-1)
        = Lam F (((s : ℝ) + 1) * (1 + cb e f) + t) (-((s : ℝ) + 1)) :=
      Lam_add_eq F (by linarith) (by ring)
    have a2 : Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ)) + vec F (1 + cb e f) (-1)
        = Lam F (((s : ℝ) + 1) * (1 + cb e f) + t + 1) (-((s : ℝ) + 1)) :=
      Lam_add_eq F (by linarith) (by ring)
    have a3 : Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ))
        = Lam F ((s : ℝ) * (1 + cb e f) + t + 1) (-(s : ℝ)) := by congr 1; linarith
    rw [a1, a2, a3]
    ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  · 
    right
    obtain ⟨hn, hopp⟩ := corner_dataG F hmz hUW hz
    have hWb : ‖W‖ = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
      rcases hn with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact h2
      · rw [hℓdef, hla] at h1; exact absurd h1 hab
    have eY1 : Lam F ((K : ℝ) + ((s : ℝ) + 1) * cb e f) (-((s : ℝ) + 1))
        = Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ)) + U := by
      rw [hU1]; exact (Lam_add_eq F (by ring) (by ring)).symm
    refine ⟨Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ)) + W, ⟨?_, ?_, ?_⟩, z, ?_⟩
    · intro h
      have := congrArg (adF F) h
      rw [map_add, adF_Lam F FC, adF_Lam F FC] at this
      linarith
    · rw [dist_Lam F ((K : ℝ) - 1 + s * cb e f) (-(s : ℝ)) ((K : ℝ) + ((s : ℝ) + 1) * cb e f)
        (-((s : ℝ) + 1)), show (K : ℝ) - 1 + s * cb e f - ((K : ℝ) + ((s : ℝ) + 1) * cb e f)
          = -(1 + cb e f) by ring, show (-(s : ℝ)) - (-((s : ℝ) + 1)) = 1 by ring,
        show vec F (-(1 + cb e f)) 1 = - vec F (1 + cb e f) (-1) by rw [vec_neg]; norm_num,
        norm_neg, norm_V, eY1, dist_comm, hopp]
    · rw [dist_eq_norm, add_sub_cancel_left, hWb, dist_Lam,
        show (K : ℝ) - 1 + s * cb e f - ((K : ℝ) + s * cb e f) = -1 by ring, sub_self,
        norm_vec_m10]
    · rw [ApexPlacement.range_of_flank hmz hUW, ← eY1]
      ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]

theorem T2c_angles (FC : ApexPlacement.FrameCoords F) {K s t : ℕ} (hst : s + t + 1 = K)
    {z : Fin N} (hz : Set.range (D.tile z).pts = T2c F s t) :
    (D.tile z).localAngle (Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ))) = γ ∧
      (D.tile z).localAngle (Lam F ((K : ℝ) + ((s : ℝ) + 1) * cb e f) (-((s : ℝ) + 1))) = β := by
  have r := T2c_range F FC hst hz
  have r2 : Set.range (D.tile z).pts = {Lam F ((K : ℝ) + ((s : ℝ) + 1) * cb e f) (-((s : ℝ) + 1)),
      Lam F ((K : ℝ) - 1 + s * cb e f) (-(s : ℝ)), Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ))} := by
    rw [r]; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  refine ⟨(angle_of_range F r).2.2 ?_, (angle_of_range F r2).2.1 ?_⟩
  · rw [dist_Lam, show (K : ℝ) + ((s : ℝ) + 1) * cb e f - ((K : ℝ) - 1 + s * cb e f) = 1 + cb e f
      by ring, show (-((s : ℝ) + 1)) - (-(s : ℝ)) = -1 by ring, norm_V]
  · rw [dist_Lam, show (K : ℝ) - 1 + s * cb e f - ((K : ℝ) + s * cb e f) = -1 by ring, sub_self,
      norm_vec_m10]

theorem Kc_angles (FC : ApexPlacement.FrameCoords F) {K s t : ℕ} (hst : s + t + 1 = K)
    {z : Fin N} (hz : Set.range (D.tile z).pts = Kc F s t) :
    (D.tile z).localAngle (Lam F ((K : ℝ) + ((s : ℝ) + 1) * cb e f) (-((s : ℝ) + 1))) = γ ∧
      (D.tile z).localAngle (Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ))) = β ∧
      (D.tile z).localAngle (Lam F ((K : ℝ) + 1 + ((s : ℝ) + 1) * cb e f) (-((s : ℝ) + 1))) = α := by
  have r := Kc_range F FC hst hz
  have r2 : Set.range (D.tile z).pts = {Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ)),
      Lam F ((K : ℝ) + 1 + ((s : ℝ) + 1) * cb e f) (-((s : ℝ) + 1)),
      Lam F ((K : ℝ) + ((s : ℝ) + 1) * cb e f) (-((s : ℝ) + 1))} := by
    rw [r]; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  have r3 : Set.range (D.tile z).pts = {Lam F ((K : ℝ) + 1 + ((s : ℝ) + 1) * cb e f) (-((s : ℝ) + 1)),
      Lam F ((K : ℝ) + ((s : ℝ) + 1) * cb e f) (-((s : ℝ) + 1)),
      Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ))} := by
    rw [r]; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  refine ⟨(angle_of_range F r).2.2 ?_, (angle_of_range F r2).2.1 ?_, (angle_of_range F r3).1 ?_⟩
  · rw [dist_Lam, show (K : ℝ) + s * cb e f - ((K : ℝ) + 1 + ((s : ℝ) + 1) * cb e f)
      = -(1 + cb e f) by ring, show (-(s : ℝ)) - (-((s : ℝ) + 1)) = 1 by ring,
      show vec F (-(1 + cb e f)) 1 = - vec F (1 + cb e f) (-1) by rw [vec_neg]; norm_num,
      norm_neg, norm_V]
  · rw [dist_Lam, show (K : ℝ) + 1 + ((s : ℝ) + 1) * cb e f - ((K : ℝ) + ((s : ℝ) + 1) * cb e f)
      = 1 by ring, sub_self, norm_vec_10]
  · rw [dist_Lam, show (K : ℝ) + ((s : ℝ) + 1) * cb e f - ((K : ℝ) + s * cb e f) = cb e f by ring,
      show (-((s : ℝ) + 1)) - (-(s : ℝ)) = -1 by ring, norm_VP]

theorem MirT2_angles {K s : ℕ} {M : Plane}
    (hM : IsMirror (Lam F ((K : ℝ) - 1 + s * cb e f) (-(s : ℝ)))
      (Lam F ((K : ℝ) + ((s : ℝ) + 1) * cb e f) (-((s : ℝ) + 1)))
      (Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ))) M) {z : Fin N}
    (hz : Set.range (D.tile z).pts = {Lam F ((K : ℝ) + ((s : ℝ) + 1) * cb e f) (-((s : ℝ) + 1)),
      Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ)), M}) :
    (D.tile z).localAngle (Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ))) = γ ∧
      (D.tile z).localAngle (Lam F ((K : ℝ) + ((s : ℝ) + 1) * cb e f) (-((s : ℝ) + 1))) = β := by
  obtain ⟨-, h1, h2⟩ := hM
  have r1 : Set.range (D.tile z).pts = {Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ)), M,
      Lam F ((K : ℝ) + ((s : ℝ) + 1) * cb e f) (-((s : ℝ) + 1))} := by
    rw [hz]; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  refine ⟨(angle_of_range F r1).2.2 ?_, (angle_of_range F hz).2.1 ?_⟩
  · rw [h1, dist_Lam, show (K : ℝ) - 1 + s * cb e f - ((K : ℝ) + ((s : ℝ) + 1) * cb e f)
      = -(1 + cb e f) by ring, show (-(s : ℝ)) - (-((s : ℝ) + 1)) = 1 by ring,
      show vec F (-(1 + cb e f)) 1 = - vec F (1 + cb e f) (-1) by rw [vec_neg]; norm_num,
      norm_neg, norm_V]
  · rw [dist_comm, h2, dist_Lam, show (K : ℝ) - 1 + s * cb e f - ((K : ℝ) + s * cb e f) = -1 by ring,
      sub_self, norm_vec_m10]

theorem Lc_eq (i : ℕ) : F.Lc i = T2c F i 0 := by
  have hVA : F.V - F.A = ((f : ℝ) ^ 2) • F.uR := by rw [F.hV]; abel
  have e1 : F.Vk i = F.A + (i : ℝ) • (F.V - F.A) + ((0 : ℕ) : ℝ) • (F.P - F.A) := by
    rw [HFrame.Vk, hVA, Nat.cast_zero, zero_smul, add_zero, smul_smul]
  have e2 : F.Vk (i + 1) = F.V + (i : ℝ) • (F.V - F.A) + ((0 : ℕ) : ℝ) • (F.P - F.A) := by
    rw [HFrame.Vk, hVA, Nat.cast_zero, zero_smul, add_zero, smul_smul, F.hV]; push_cast; module
  have e3 : F.Qk i = F.P + (i : ℝ) • (F.V - F.A) + ((0 : ℕ) : ℝ) • (F.P - F.A) := by
    rw [HFrame.Qk, hVA, Nat.cast_zero, zero_smul, add_zero, smul_smul]
  rw [HFrame.Lc, e1, e2, e3, T2c]

theorem Vk_eq (FC : ApexPlacement.FrameCoords F) (k : ℕ) :
    F.Vk k = Lam F ((k : ℝ) + k * cb e f) (-(k : ℝ)) := by
  have hVA : ((f : ℝ) ^ 2) • F.uR = vec F (1 + cb e f) (-1) := by
    rw [← VA_vec F FC, F.hV]; abel
  have h1 : ((k : ℝ) * (f : ℝ) ^ 2) • F.uR = (k : ℝ) • (((f : ℝ) ^ 2) • F.uR) := by
    rw [smul_smul]
  rw [HFrame.Vk, h1, hVA, vec_smul, Lam]
  congr 2 <;> ring

set_option maxHeartbeats 2000000 in

theorem r8_ad (L : LFrame F) (K' : ℕ) (hKf : K' + 2 ≤ f)
    (hKc : ((K' + 1 : ℕ) : ℝ) * (f : ℝ) ^ 2 < (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2))
    (hT2 : ∀ i t, i + t + 1 ≤ K' + 1 → Present D (T2c F i t))
    (hK2 : ∀ i t, i + t + 2 ≤ K' + 1 → Present D (Kc F i t))
    (hU : Present D (Up F K' 0)) :
    (∀ ε ∈ adChain F ((K' + 1 : ℕ) : ℝ), ∀ p q ℓ : ℝ, 0 < ℓ → -((K' + 1 : ℕ) : ℝ) < q → q ≤ 0 →
      p + cb e f * q = ((K' + 1 : ℕ) : ℝ) →
      EdgeIs D ε (Lam F p q)
        (Lam F (p + ℓ / ((e : ℝ) * f) * cb e f) (q - ℓ / ((e : ℝ) * f))) →
      ℓ = (e : ℝ) * f) ∧
    (∀ s t, s + t + 1 = K' + 1 → Present D (Kc F s t) ∨ MirT2 F (K' + 1) s) ∧
    (∀ s t, s + t + 1 = K' + 1 → MirT2 F (K' + 1) s → MirT2 F (K' + 1) 0) := by
  classical
  have FC := L.FC
  obtain ⟨ha0, hb0, hc0, hbc, hac⟩ := consts F
  obtain ⟨hcb0, hcb1⟩ := cb_pos F
  obtain ⟨K, hKdef⟩ : ∃ K, K' + 1 = K := ⟨_, rfl⟩
  rw [hKdef] at hKc hT2 hK2 ⊢
  have hKK : (K : ℝ) = (K' : ℝ) + 1 := by rw [← hKdef]; push_cast; ring
  have hKR : (K : ℝ) + 1 ≤ f := by exact_mod_cast (by omega : K + 1 ≤ f)
  
  have hX0 : Lam F (K : ℝ) 0 = Lam F ((K : ℝ) + ((0 : ℕ) : ℝ) * cb e f) (-((0 : ℕ) : ℝ)) := by
    simp
  have hK1R : (1 : ℝ) ≤ K := by exact_mod_cast (by omega : 1 ≤ K)
  have hX0int : Lam F (K : ℝ) 0 ∈ interior D.target.carrier :=
    Lam_interior F FC (by linarith) le_rfl (by linarith)
  obtain ⟨iT, hrT⟩ := hT2 0 K' (by omega)
  have gT : (D.tile iT).localAngle (Lam F (K : ℝ) 0) = γ := by
    rw [hX0]; exact (T2c_angles F FC (s := 0) (t := K') (K := K) (by omega) hrT).1
  obtain ⟨iU, hrU⟩ := hU
  have gU : (D.tile iU).localAngle (Lam F (K : ℝ) 0) = γ := by
    have := (Up_angles F hrU).2.1; simp only [Nat.cast_zero] at this
    rw [hKK]; exact this
  have hTU : iT ≠ iU := by
    intro h
    have h1 : Lam F (K' : ℝ) 1 ∈ Set.range (D.tile iU).pts := by
      rw [hrU]; simp only [Up, Nat.cast_zero, zero_add]; exact mem3_3
    rw [← h, T2c_range F FC (s := 0) (t := K') (K := K) (by omega) hrT] at h1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
    rcases h1 with h1 | h1 | h1 <;> have := (Lam_inj F FC h1).2 <;> push_cast at this <;>
      linarith
  have hns0 := count_gg F hX0int hTU gT gU
  
  obtain ⟨iL, hrL⟩ := hT2 K' 0 (by omega)
  have hKVeq : Lam F ((K : ℝ) + K * cb e f) (-(K : ℝ))
      = Lam F ((K : ℝ) + ((K' : ℝ) + 1) * cb e f) (-((K' : ℝ) + 1)) := by
    rw [← hKK]
  have gL : (D.tile iL).localAngle (Lam F ((K : ℝ) + K * cb e f) (-(K : ℝ))) = β := by
    rw [hKVeq]; exact (T2c_angles F FC (s := K') (t := 0) (K := K) (by omega) hrL).2
  have hKVint : Lam F ((K : ℝ) + K * cb e f) (-(K : ℝ)) ∈ interior D.target.carrier :=
    ad_interior F FC K (by omega) hKc (by positivity) le_rfl
  have hVK : F.Vk (K' + 1) = Lam F ((K : ℝ) + K * cb e f) (-(K : ℝ)) := by
    rw [Vk_eq F FC, hKdef]
  have hpier := pierced_of F K' (fun i hi => by rw [Lc_eq F]; exact hT2 i 0 (by omega))
    (by rw [hVK]; exact interior_subset hKVint)
  rw [hVK] at hpier
  have hsK : ¬ TraceCovering.Straddled D.toDissection (-(adF F)) (-(adF F F.A + (K : ℝ)))
      (Lam F ((K : ℝ) + K * cb e f) (-(K : ℝ))) := by
    rintro ⟨ε, hε, hxε⟩
    obtain ⟨ε', hε', hxε'⟩ := hpier
    have s1 := straight_count hxε
    have s2 := straight_count hxε'
    obtain ⟨E1, E2⟩ := interior_card_eqs D F.hAng F.hM.hα' F.hM.hβ' F.hM.hγ' hKVint
    have cB := card_one gL
    by_cases heq : ε.1 = ε'.1
    · rw [← heq] at hxε'
      have hme := Level2LemmaGReal.same_edge (D.tile ε.1) hxε hxε'
      obtain ⟨a0, a1, -⟩ := Dissection.mem_lineChain.mp hε
      obtain ⟨b0, b1, -⟩ := Dissection.mem_lineChain.mp hε'
      simp only [LinearMap.neg_apply, neg_inj] at a0 a1 b0 b1
      rw [← heq, ← hme] at b0 b1
      
      apply pts_ne (D.tile ε.1) (TraceCovering.fin3_succ_ne ε.2)
      set d := (D.tile ε.1).pts ε.2 - (D.tile ε.1).pts (ε.2 + 1) with hd
      have hφd : adF F d = 0 := by rw [hd, map_sub, a0, a1, sub_self]
      have hhd : F.h d = 0 := by rw [hd, map_sub, b0, b1, sub_self]
      have hdv := vec_coords F FC d
      have hhv : F.h (vec F (1 + cb e f) (-1)) = 0 := by
        rw [← VA_vec F FC, F.hV, add_sub_cancel_left, map_smul, F.hhuR, smul_zero]
      have hlin : ∀ p q : ℝ, F.h (vec F p q) = p * F.h (w F) + q * F.h (v F) := by
        intro p q; simp only [vec, map_add, map_smul, smul_eq_mul]
      rw [hlin] at hhv
      rw [hdv, adF_vec F FC] at hφd
      rw [hdv, hlin] at hhd
      have hw := F.hw_neg
      have hw' : F.h (w F) ≠ 0 := by rw [w]; exact hw.ne
      have hr0 : rho F d = 0 := by
        have : rho F d * F.h (w F) = 0 := by
          have hc : col F d = -(cb e f * rho F d) := by linarith
          rw [hc] at hhd
          linear_combination hhd + rho F d * hhv
        rcases mul_eq_zero.mp this with h | h
        · exact h
        · exact absurd h hw'
      have hc0' : col F d = 0 := by rw [hr0] at hφd; linarith
      rw [hc0', hr0, vec_zero] at hdv
      exact sub_eq_zero.mp hdv
    · have := Level2LemmaGReal.two_straight heq s1 s2
      omega
  have hall := ad_all F L K (by omega) (by omega) hKc (fun i t h => hT2 i t (by omega))
    (nstr_of_ns hns0 _ _) hsK
  
  have key : ∀ s t, s + t + 1 = K → Present D (Kc F s t) ∨ MirT2 F K s := by
    intro s
    induction s with
    | zero =>
      intro t ht
      obtain ⟨iG, hrG⟩ := hT2 0 t (by omega)
      exact ad_one F L K 0 t ht (by omega) hKc hall hrG (by rw [← hX0]; exact hns0)
    | succ s ih =>
      intro t ht
      obtain ⟨iG, hrG⟩ := hT2 (s + 1) t (by omega)
      obtain ⟨iB, hrB⟩ := hT2 s (t + 1) (by omega)
      obtain ⟨iA, hrA⟩ := hK2 s t (by omega)
      have hsR : ((s + 1 + t + 1 : ℕ) : ℝ) = K := by exact_mod_cast ht
      push_cast at hsR
      have hYint : Lam F ((K : ℝ) + ((s + 1 : ℕ) : ℝ) * cb e f) (-((s + 1 : ℕ) : ℝ))
          ∈ interior D.target.carrier :=
        ad_interior F FC K (by omega) hKc (by positivity) (by push_cast; linarith)
      have gG := (T2c_angles F FC ht hrG).1
      have gB : (D.tile iB).localAngle (Lam F ((K : ℝ) + ((s + 1 : ℕ) : ℝ) * cb e f)
          (-((s + 1 : ℕ) : ℝ))) = β := by
        have := (T2c_angles F FC (by omega : s + (t + 1) + 1 = K) hrB).2
        push_cast at this ⊢; exact this
      have gA : (D.tile iA).localAngle (Lam F ((K : ℝ) + ((s + 1 : ℕ) : ℝ) * cb e f)
          (-((s + 1 : ℕ) : ℝ))) = α := by
        have := (Kc_angles F FC (by omega : s + t + 1 = K') hrA).2.2
        have e1 : Lam F ((K' : ℝ) + 1 + ((s : ℝ) + 1) * cb e f) (-((s : ℝ) + 1))
            = Lam F ((K : ℝ) + ((s + 1 : ℕ) : ℝ) * cb e f) (-((s + 1 : ℕ) : ℝ)) := by
          rw [hKK]; congr 1 <;> push_cast <;> ring
        rw [e1] at this; exact this
      have hns : ∀ z, (D.tile z).localAngle (Lam F ((K : ℝ) + ((s + 1 : ℕ) : ℝ) * cb e f)
          (-((s + 1 : ℕ) : ℝ))) ≠ Real.pi ∧ (D.tile z).localAngle (Lam F ((K : ℝ) +
          ((s + 1 : ℕ) : ℝ) * cb e f) (-((s + 1 : ℕ) : ℝ))) ≠ 2 * Real.pi := by
        rcases ih (t + 1) (by omega) with ⟨iD, hrD⟩ | ⟨M, hM, iM, hrM⟩
        · have gD : (D.tile iD).localAngle (Lam F ((K : ℝ) + ((s + 1 : ℕ) : ℝ) * cb e f)
              (-((s + 1 : ℕ) : ℝ))) = γ := by
            have := (Kc_angles F FC (by omega : s + (t + 1) + 1 = K) hrD).1
            push_cast at this ⊢; exact this
          have hGD : iG ≠ iD := by
            intro h
            have h1 : Lam F ((K : ℝ) - 1 + ((s + 1 : ℕ) : ℝ) * cb e f) (-((s + 1 : ℕ) : ℝ))
                ∈ Set.range (D.tile iG).pts := by rw [T2c_range F FC ht hrG]; exact mem3_3
            rw [h, Kc_range F FC (by omega : s + (t + 1) + 1 = K) hrD] at h1
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
            rcases h1 with h1 | h1 | h1 <;> have := Lam_inj F FC h1 <;> push_cast at this <;>
              linarith only [this.1, this.2, hcb1]
          exact (count_ag F hYint hGD gA gG gD).1
        · have gM : (D.tile iM).localAngle (Lam F ((K : ℝ) + ((s + 1 : ℕ) : ℝ) * cb e f)
              (-((s + 1 : ℕ) : ℝ))) = β := by
            have := (MirT2_angles F hM hrM).2
            push_cast at this ⊢; exact this
          have hBM : iB ≠ iM := by
            intro h
            have h1 : Lam F ((K : ℝ) - 1 + (s : ℝ) * cb e f) (-(s : ℝ))
                ∈ Set.range (D.tile iB).pts := by
              rw [T2c_range F FC (by omega : s + (t + 1) + 1 = K) hrB]; exact mem3_3
            rw [h, hrM] at h1
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
            rcases h1 with h1 | h1 | h1
            · have := Lam_inj F FC h1; linarith [this.2]
            · have := Lam_inj F FC h1; linarith [this.1]
            · exact hM.1 h1.symm
          obtain ⟨E1, E2⟩ := interior_card_eqs D F.hAng F.hM.hα' F.hM.hβ' F.hM.hγ' hYint
          have cB2 := card_two hBM gB gM
          have cG := card_one gG
          exact fun z => ⟨fun h => by have := card_one h; omega,
            fun h => by have := card_one h; omega⟩
      exact ad_one F L K (s + 1) t ht (by omega) hKc hall hrG hns
  refine ⟨hall, key, ?_⟩
  
  intro s
  induction s with
  | zero => intro t ht hM; exact hM
  | succ s ih =>
    intro t ht hMs
    apply ih (t + 1) (by omega)
    rcases key s (t + 1) (by omega) with ⟨iD, hrD⟩ | hM'
    · exfalso
      obtain ⟨M, hM, iM, hrM⟩ := hMs
      obtain ⟨iG, hrG⟩ := hT2 (s + 1) t (by omega)
      obtain ⟨iA, hrA⟩ := hK2 s t (by omega)
      have hsR : ((s + 1 + t + 1 : ℕ) : ℝ) = K := by exact_mod_cast ht
      push_cast at hsR
      have hYint : Lam F ((K : ℝ) + ((s + 1 : ℕ) : ℝ) * cb e f) (-((s + 1 : ℕ) : ℝ))
          ∈ interior D.target.carrier :=
        ad_interior F FC K (by omega) hKc (by positivity) (by push_cast; linarith)
      have gG := (T2c_angles F FC ht hrG).1
      have gA : (D.tile iA).localAngle (Lam F ((K : ℝ) + ((s + 1 : ℕ) : ℝ) * cb e f)
          (-((s + 1 : ℕ) : ℝ))) = α := by
        have := (Kc_angles F FC (by omega : s + t + 1 = K') hrA).2.2
        have e1 : Lam F ((K' : ℝ) + 1 + ((s : ℝ) + 1) * cb e f) (-((s : ℝ) + 1))
            = Lam F ((K : ℝ) + ((s + 1 : ℕ) : ℝ) * cb e f) (-((s + 1 : ℕ) : ℝ)) := by
          rw [hKK]; congr 1 <;> push_cast <;> ring
        rw [e1] at this; exact this
      have gD : (D.tile iD).localAngle (Lam F ((K : ℝ) + ((s + 1 : ℕ) : ℝ) * cb e f)
          (-((s + 1 : ℕ) : ℝ))) = γ := by
        have := (Kc_angles F FC (by omega : s + (t + 1) + 1 = K) hrD).1
        push_cast at this ⊢; exact this
      have gM := (MirT2_angles F hM hrM).1
      have hGD : iG ≠ iD := by
        intro h
        have h1 : Lam F ((K : ℝ) - 1 + ((s + 1 : ℕ) : ℝ) * cb e f) (-((s + 1 : ℕ) : ℝ))
            ∈ Set.range (D.tile iG).pts := by rw [T2c_range F FC ht hrG]; exact mem3_3
        rw [h, Kc_range F FC (by omega : s + (t + 1) + 1 = K) hrD] at h1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
        rcases h1 with h1 | h1 | h1 <;> have := Lam_inj F FC h1 <;> push_cast at this <;>
          linarith only [this.1, this.2, hcb1]
      have hGM : iG ≠ iM := by
        intro h
        have h1 : Lam F ((K : ℝ) - 1 + ((s + 1 : ℕ) : ℝ) * cb e f) (-((s + 1 : ℕ) : ℝ))
            ∈ Set.range (D.tile iG).pts := by rw [T2c_range F FC ht hrG]; exact mem3_3
        rw [h, hrM] at h1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
        rcases h1 with h1 | h1 | h1
        · have := Lam_inj F FC h1; push_cast at this; linarith [this.2]
        · have := Lam_inj F FC h1; linarith [this.1]
        · exact hM.1 h1.symm
      have hDM : iD ≠ iM := by
        intro h
        have h1 : Lam F ((K : ℝ) + s * cb e f) (-(s : ℝ)) ∈ Set.range (D.tile iD).pts := by
          rw [Kc_range F FC (by omega : s + (t + 1) + 1 = K) hrD]; exact mem3_2
        rw [h, hrM] at h1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1
        rcases h1 with h1 | h1 | h1
        · have := Lam_inj F FC h1; push_cast at this; linarith [this.2]
        · have := Lam_inj F FC h1; push_cast at this; linarith [this.2]
        · 
          have hb := hM.2.2
          rw [← h1, dist_Lam, dist_Lam] at hb
          have e1 : ‖vec F ((K : ℝ) + s * cb e f - ((K : ℝ) + ((s + 1 : ℕ) : ℝ) * cb e f))
              (-(s : ℝ) - -((s + 1 : ℕ) : ℝ))‖ = (e : ℝ) * f := by
            push_cast
            rw [show (K : ℝ) + s * cb e f - ((K : ℝ) + ((s : ℝ) + 1) * cb e f) = -cb e f by ring,
              show -(s : ℝ) - -((s : ℝ) + 1) = 1 by ring,
              show vec F (-cb e f) 1 = - vec F (cb e f) (-1) by rw [vec_neg]; norm_num, norm_neg,
              norm_VP]
          have e2 : ‖vec F ((K : ℝ) - 1 + ((s + 1 : ℕ) : ℝ) * cb e f -
              ((K : ℝ) + ((s + 1 : ℕ) : ℝ) * cb e f))
              (-((s + 1 : ℕ) : ℝ) - -((s + 1 : ℕ) : ℝ))‖ = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
            rw [show (K : ℝ) - 1 + ((s + 1 : ℕ) : ℝ) * cb e f - ((K : ℝ) + ((s + 1 : ℕ) : ℝ) * cb e f)
              = -1 by ring, sub_self, norm_vec_m10]
          rw [e1, e2] at hb
          obtain ⟨hab, -, -⟩ := sides_distinct F.hco F.he (by have := F.hef; omega)
          exact hab hb
      obtain ⟨E1, E2⟩ := interior_card_eqs D F.hAng F.hM.hα' F.hM.hβ' F.hM.hγ' hYint
      have h3 : 3 ≤ ({j | (D.tile j).localAngle (Lam F ((K : ℝ) + ((s + 1 : ℕ) : ℝ) * cb e f)
          (-((s + 1 : ℕ) : ℝ))) = γ} : Finset (Fin N)).card := by
        have hsub : ({iG, iD, iM} : Finset (Fin N)) ⊆
            ({j | (D.tile j).localAngle (Lam F ((K : ℝ) + ((s + 1 : ℕ) : ℝ) * cb e f)
              (-((s + 1 : ℕ) : ℝ))) = γ} : Finset (Fin N)) := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl
          · exact mem_filter_of gG
          · exact mem_filter_of gD
          · exact mem_filter_of gM
        have := Finset.card_le_card hsub
        rwa [Finset.card_eq_three.mpr ⟨iG, iD, iM, hGD, hGM, hDM, rfl⟩] at this
      have := card_one gA
      omega
    · exact hM'

theorem Col_T2c (j : ℕ) : Col F j = T2c F 0 j := by
  simp [Col, T2c]

theorem r8_real {k : Fin 3} (h : ApexFrameReal.M1Data D e f α β γ k)
    (FC : ApexPlacement.FrameCoords F) (K' : ℕ) (hKf : K' + 2 ≤ f)
    (hKc : ((K' + 1 : ℕ) : ℝ) * (f : ℝ) ^ 2 < (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2))
    (hT2 : ∀ i t, i + t + 1 ≤ K' + 1 → Present D (T2c F i t))
    (hK2 : ∀ i t, i + t + 2 ≤ K' + 1 → Present D (Kc F i t))
    (hUp : ∀ i t, i + t + 1 ≤ K' + 1 → Present D (Up F i t))
    (hDn : ∀ i t, i + t + 2 ≤ K' + 1 → Present D (Dn F i t)) :
    ((∀ s t, s + t + 1 = K' + 1 → Present D (Kc F s t) ∨ MirT2 F (K' + 1) s) ∧
      (∀ s t, s + t + 1 = K' + 1 → MirT2 F (K' + 1) s → MirT2 F (K' + 1) 0)) ∧
    ((∀ i t, i + t = K' → Present D (Dn F i t) ∨ MirUp F i t) ∧
      (∀ i t, i + t = K' → MirUp F i t → MirUp F K' 0)) := by
  have L := lframe_real F h FC
  have hcol : Present D (Col F K') := by rw [Col_T2c F]; exact hT2 0 K' (by omega)
  obtain ⟨-, a2, a3⟩ := r8_ad F L K' hKf hKc hT2 hK2 (hUp K' 0 (by omega))
  obtain ⟨-, r2, r3⟩ := r8_row F L K' hKf hUp hDn hcol
  exact ⟨⟨a2, a3⟩, ⟨r2, r3⟩⟩

end Erdos634.Draft.RowWallReal
end PackMod_51_03

section PackMod_51_04
open Complex MeasureTheory

namespace Erdos634.KConj

open Erdos634.Geometry Erdos634.Geometry.CaseA.LemmaV Erdos634.Geometry.A1Field
  Erdos634.DissectionMap Erdos634.AreaDet

variable {N : ℕ} (D : CongruentDissection N)

noncomputable def cN : ℂ := (wAB D)⁻¹ / ((circD D.model : ℝ) : ℂ)

theorem cN_ne : cN D ≠ 0 :=
  div_ne_zero (inv_ne_zero (wAB_ne D)) (ofReal_ne_zero.mpr (circD_pos _).ne')

noncomputable def linN : Plane ≃ₗ[ℝ] Plane :=
  toC.toLinearEquiv ≪≫ₗ ((LinearEquiv.smulOfNeZero ℂ ℂ (cN D) (cN_ne D)).restrictScalars ℝ) ≪≫ₗ
    toC.symm.toLinearEquiv

noncomputable def eN : Plane ≃ᵃ[ℝ] Plane :=
  (AffineEquiv.constVAdd ℝ Plane (-D.target.pts 0)).trans (linN D).toAffineEquiv

theorem toC_eN (P : Plane) : toC (eN D P) = zc D P := by
  simp only [eN, linN, AffineEquiv.trans_apply, AffineEquiv.constVAdd_apply, vadd_eq_add,
    LinearEquiv.coe_toAffineEquiv, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    LinearEquiv.smulOfNeZero_apply, LinearIsometryEquiv.coe_toLinearEquiv,
    LinearIsometryEquiv.apply_symm_apply, smul_eq_mul, zc, cN]
  rw [neg_add_eq_sub, mul_comm]

noncomputable def Dn : Dissection N := mapDissection (eN D) D.toDissection

theorem Dn_tile_pts (i : Fin N) (k : Fin 3) : ((Dn D).tile i).pts k = eN D ((D.tile i).pts k) :=
  rfl

theorem Dn_target_pts (k : Fin 3) : (Dn D).target.pts k = eN D (D.target.pts k) := rfl

theorem Dn_hK {n : ℕ} (hn : 0 < n) (a : Fin 3 → ℕ)
    (ha : ∀ k, D.model.angleAt k = a k * Real.pi / n) (i : Fin N) (k : Fin 3) :
    toC (((Dn D).tile i).pts k) ∈ Kf n := by
  rw [Dn_tile_pts, toC_eN]
  have h := lemma1_full D hn a ha
  exact h.2.2.2.2.2.2.2.2 _ (h.2.2.2.2.2.2.1 i k)

theorem Dn_hKT {n : ℕ} (hn : 0 < n) (a : Fin 3 → ℕ)
    (ha : ∀ k, D.model.angleAt k = a k * Real.pi / n) (k : Fin 3) :
    toC ((Dn D).target.pts k) ∈ Kf n := by
  rw [Dn_target_pts, toC_eN]
  have h := lemma1_full D hn a ha
  exact h.2.2.2.2.2.2.2.2 _ (h.2.2.2.2.2.2.2.1 k)

theorem detTri_eq_det' (T : Tri) : detTri T = T.det := by
  rw [detTri_eq]; unfold Tri.det; ring

theorem abs_det_congr {T U : Tri} (h : T.Congruent U) : |T.det| = |U.det| := by
  have hv := Erdos634.CongruentArea.volume_congruent h
  rw [volume_eq_det_mul, volume_eq_det_mul, detTri_eq_det', detTri_eq_det'] at hv
  have hS0 : volume stdCarrier ≠ 0 := by
    have hp := U.volume_pos
    rw [volume_eq_det_mul, detTri_eq_det'] at hp
    intro h0; rw [h0, mul_zero] at hp; exact lt_irrefl _ hp
  have hST : volume stdCarrier ≠ ⊤ := by
    have hf := U.volume_ne_top
    rw [volume_eq_det_mul, detTri_eq_det'] at hf
    intro h0; apply hf; rw [h0]
    exact ENNReal.mul_top (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact abs_pos.mpr U.det_ne_zero)
  have := (ENNReal.mul_left_inj hS0 hST).mp hv
  exact (ENNReal.ofReal_eq_ofReal_iff (abs_nonneg _) (abs_nonneg _)).mp this

noncomputable def PN : ℝ := |LinearMap.det ((eN D).linear : Plane →ₗ[ℝ] Plane)| * |D.model.det|

theorem Dn_hP (i : Fin N) : |((Dn D).tile i).det| = PN D := by
  rw [Dn, mapDissection_tile, ← detTri_eq_det', detTri_mapTri, abs_mul, detTri_eq_det',
    abs_det_congr (D.tiles_congruent i), PN]

theorem Dn_hPT : |(Dn D).target.det| = N * PN D := by
  rw [Dn, mapDissection_target, ← detTri_eq_det', detTri_mapTri, abs_mul, detTri_eq_det',
    Erdos634.Geometry.Row3.RP.abs_det_target D, PN]
  ring

theorem angleAt_eN (T : Tri) (v : Fin 3) : (mapTri (eN D) T).angleAt v = T.angleAt v := by
  have key : ∀ p q : Plane, toC (eN D p) - toC (eN D q) = (toC p - toC q) * cN D := by
    intro p q
    rw [toC_eN, toC_eN, zc, zc, map_sub, map_sub]
    simp only [cN]; ring
  rw [Tri.angleAt, Tri.angleAt, cornerAngle_toC, cornerAngle_toC]
  show InnerProductGeometry.angle (toC (eN D _) - toC (eN D _)) (toC (eN D _) - toC (eN D _)) = _
  rw [key, key, Complex.angle_mul_right (cN_ne D)]

theorem eN_inj {p q : Plane} : eN D p = eN D q ↔ p = q := (eN D).injective.eq_iff

end Erdos634.KConj
end PackMod_51_04

