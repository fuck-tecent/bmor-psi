import Conjectures.Erdos.P634.Part03
import Conjectures.Erdos.P634.Part09
import Conjectures.Erdos.P634.Part47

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

section PackMod_48_01
namespace Erdos634.Draft.Level2LemmaGReal

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.HalfTurnR3R4
open Erdos634.Draft.HalfTurnR3R4Glue Erdos634.Draft.CornerAdjacency
open Erdos634.Draft.HalfTurnR3R4Order Erdos634.Draft.MirrorStripR2Real
open Erdos634.Draft.HalfTurnR4Real

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ}

theorem cross_w_uL (F : HFrame D e f α β γ) (FC : ApexPlacement.FrameCoords F) :
    cross (F.P - F.A) F.uL ≠ 0 := by
  obtain ⟨s3, t3, -, ht3, hP, -, -⟩ := FC.hP
  have hdet := FC.hcone.det
  rw [show F.A + ((f : ℝ) ^ 3) • F.uL - F.A = ((f : ℝ) ^ 3) • F.uL by abel,
    cross_smul_left'] at hdet
  have hd : cross F.uL (F.R - F.A) ≠ 0 := fun h => hdet (by rw [h, mul_zero])
  rw [hP, cross_add_left', cross_smul_left', cross_smul_left', cross_smul_left', cross_self',
    mul_zero, mul_zero, zero_add, cross_anti]
  exact mul_ne_zero ht3.ne' (neg_ne_zero.mpr hd)

theorem Z0_tile (F : HFrame D e f α β γ) (FC : ApexPlacement.FrameCoords F)
    (hK : Present D F.K) :
    ∃ (z : Fin N) (mz : Fin 3), (D.tile z).pts mz = F.P ∧
      IsFlankPair (D.tile z) mz F.P (F.A + ((f : ℝ) ^ 2) • F.uL - F.P) (((f : ℝ) ^ 2) • F.uL) ∧
      (D.tile z).localAngle F.P = β := by
  classical
  obtain ⟨habd, hacd, hbcd⟩ := sides_distinct F.hco F.he (by have := F.hef; omega)
  have heR : (2 : ℝ) ≤ e := by exact_mod_cast F.he
  have hefR : (e : ℝ) + 2 ≤ f := by exact_mod_cast F.hef
  have hc0 : (0 : ℝ) < (f : ℝ) ^ 2 := by nlinarith
  have hJP : ‖F.A + ((f : ℝ) ^ 2) • F.uL - F.P‖ = (e : ℝ) * f := by
    rw [← dist_eq_norm, dist_comm]; exact F.hPJ1
  have hPJ : dist F.P (F.A + ((f : ℝ) ^ 2) • F.uL) = (e : ℝ) * f := F.hPJ1
  obtain ⟨-, z, -, -, mz, W'', hmz, hUWz, hsidez⟩ := pprime_across_J1_all F hK
  obtain ⟨-, -, hC2, -⟩ := r4_figure_at_pprime' F FC hK
  obtain ⟨i2, i3, h23, hr2, hr3, g2, g3⟩ := ApexFrameReal.two_gamma_at_pprime F
  have hflZ := flank_lengths F hmz hUWz
  rw [hJP] at hflZ
  have hZang := localAngle_at_own_vertex_mem D α β γ F.hM.hα' F.hM.hβ' F.hM.hγ' z mz
  rw [hmz] at hZang
  have hzβ : (D.tile z).localAngle F.P = β := by
    rcases hZang with h | h | h
    · rcases hflZ.2.2 h with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact absurd h1 habd
      · exact absurd h1 hacd
    · exact h
    · exfalso
      have hsub : ({i2, i3} : Finset (Fin N)) ⊆
          ({i | (D.tile i).localAngle F.P = γ} : Finset (Fin N)) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_filter_of g2
        · exact mem_filter_of g3
      have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair h23, hC2])
      have hzm : z ∈ ({i2, i3} : Finset (Fin N)) := by rw [heq]; exact mem_filter_of h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzm
      
      have hW : F.P + W'' ∈ Set.range (D.tile z).pts := by
        rcases hUWz with ⟨-, h2⟩ | ⟨-, h2⟩
        · exact ⟨mz + 2, by rw [h2]; abel⟩
        · exact ⟨mz + 1, by rw [h2]; abel⟩
      rcases hzm with rfl | rfl
      · rw [hr2] at hW
        have hJz : F.A + ((f : ℝ) ^ 2) • F.uL ∈ Set.range (D.tile z).pts := by
          rcases hUWz with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact ⟨mz + 1, sub_left_inj.mp h1.symm⟩
          · exact ⟨mz + 2, sub_left_inj.mp h1.symm⟩
        rw [hr2] at hJz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hJz
        have hAJ : dist F.A (F.A + ((f : ℝ) ^ 2) • F.uL) = (f : ℝ) ^ 2 :=
          dist_self_add_unit F.huL hc0.le
        rcases hJz with h' | h' | h'
        · rw [h', dist_self] at hAJ; linarith
        · exact V_ne_J1 F h'.symm
        · rw [h', dist_self] at hPJ; nlinarith
      · rw [hr3] at hW
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hW
        rcases hW with h' | h' | h'
        · have : W'' = F.A - F.P := by rw [← h']; abel
          rw [this] at hsidez; nlinarith [sq_nonneg (cross (F.A + ((f : ℝ) ^ 2) • F.uL - F.P)
            (F.A - F.P))]
        · have : W'' = 0 := by have := h'; rw [add_eq_left] at this; exact this
          rw [this] at hsidez; simp at hsidez
        · have : W'' = F.A + ((f : ℝ) ^ 2) • F.uL - F.P := by rw [← h']; abel
          rw [this, cross_self'] at hsidez; simp at hsidez
  
  have hW''c : ‖W''‖ = (f : ℝ) ^ 2 := by
    rcases hflZ.2.1 hzβ with ⟨-, h2'⟩ | ⟨h1', -⟩
    · exact h2'
    · exact absurd h1' hacd
  have hrz : Set.range (D.tile z).pts = {F.P, F.A + ((f : ℝ) ^ 2) • F.uL, F.P + W''} := by
    rw [ApexPlacement.range_of_flank hmz hUWz]; congr 2; abel
  have hopp : dist (F.A + ((f : ℝ) ^ 2) • F.uL) (F.P + W'') = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 :=
    third_side D habd hacd hbcd F.hM.hs0 F.hM.hs1 F.hM.hs2 hrz (by rw [dist_comm]; exact hPJ)
      (by rw [dist_eq_norm, add_sub_cancel_left, hW''c])
  have hJPne : F.A + ((f : ℝ) ^ 2) • F.uL ≠ F.P := by
    intro h; rw [h, dist_self] at hPJ; nlinarith
  have hZ0 : F.P + W'' = F.P + ((F.A + ((f : ℝ) ^ 2) • F.uL) - F.A) := by
    apply third_vertex_cross (X := F.P) (Y := F.A + ((f : ℝ) ^ 2) • F.uL)
    · exact hJPne.symm
    · rw [add_sub_cancel_left, add_sub_cancel_left,
        show (F.A + ((f : ℝ) ^ 2) • F.uL) - F.A
          = (F.A + ((f : ℝ) ^ 2) • F.uL - F.P) - (F.A - F.P) by abel,
        cross_sub_right', cross_self', zero_sub, mul_neg]
      linarith
    · have e1 : dist F.P (F.P + W'') = (f : ℝ) ^ 2 := by
        rw [dist_comm, dist_eq_norm, add_sub_cancel_left, hW''c]
      have e2 : dist F.P (F.P + ((F.A + ((f : ℝ) ^ 2) • F.uL) - F.A)) = (f : ℝ) ^ 2 := by
        rw [dist_comm, dist_eq_norm, add_sub_cancel_left, add_sub_cancel_left, norm_smul,
          F.huL, mul_one, Real.norm_of_nonneg hc0.le]
      rw [e1, e2]
    · rw [hopp, dist_comm, dist_eq_norm,
        show F.P + ((F.A + ((f : ℝ) ^ 2) • F.uL) - F.A) - (F.A + ((f : ℝ) ^ 2) • F.uL)
          = F.P - F.A by abel, ← dist_eq_norm, dist_comm, F.hAP]
  have hW0 : W'' = ((f : ℝ) ^ 2) • F.uL := by
    have := add_left_cancel hZ0; rw [this]; abel
  rw [hW0] at hUWz
  exact ⟨z, mz, hmz, hUWz, hzβ⟩

theorem same_edge (T : Tri) {x : Plane} {a1 a2 : Fin 3}
    (h1 : x ∈ openSegment ℝ (T.pts a1) (T.pts (a1 + 1)))
    (h2 : x ∈ openSegment ℝ (T.pts a2) (T.pts (a2 + 1))) : a1 = a2 := by
  obtain ⟨c1, p1, q1⟩ := openSeg_coords T a1 h1
  obtain ⟨c2, p2, q2⟩ := openSeg_coords T a2 h2
  by_contra hne
  rcases fin3_cases3 a1 (a2 + 2) with h | h | h
  · rw [h] at c2; linarith
  · rw [h] at c2; linarith
  · exact hne (add_right_cancel h).symm

theorem straight_of_openSeg (T : Tri) {x : Plane} {a : Fin 3}
    (hx : x ∈ openSegment ℝ (T.pts a) (T.pts (a + 1))) :
    x ∈ T.carrier ∧ (T.localAngle x = 2 * Real.pi ∨ T.localAngle x = Real.pi) := by
  obtain ⟨hc2, hc0, hc1⟩ := openSeg_coords T a hx
  have hxb : x ∈ T.carrier := by
    rw [NearBaseVertex.mem_carrier_iff]; intro l
    rcases fin3_cases3 a l with rfl | rfl | rfl
    · exact hc0.le
    · exact hc1.le
    · exact hc2.ge
  refine ⟨hxb, localAngle_mem_pi_of_mem T hxb (fun q hq => ?_)⟩
  refine NearBaseVertex.vertex_not_edge T q hq (a + 2) (fun l hl => ?_)
  rcases fin3_cases3 a l with rfl | rfl | rfl
  · exact hc0
  · exact hc1
  · exact absurd rfl hl

theorem alpha2_tile (F : HFrame D e f α β γ) (FC : ApexPlacement.FrameCoords F)
    (hK : Present D F.K) :
    ∃ (j z : Fin N) (mz : Fin 3) (U W : Plane) (S : ℝ), Set.range (D.tile j).pts = F.T2P ∧
      z ≠ j ∧ (D.tile z).pts mz = F.P ∧ IsFlankPair (D.tile z) mz F.P U W ∧ 0 < S ∧
      F.P - F.A = S • U ∧ (D.tile z).localAngle F.P = α := by
  classical
  obtain ⟨habd, hacd, hbcd⟩ := sides_distinct F.hco F.he (by have := F.hef; omega)
  have heR : (2 : ℝ) ≤ e := by exact_mod_cast F.he
  have hefR : (e : ℝ) + 2 ≤ f := by exact_mod_cast F.hef
  have hc0 : (0 : ℝ) < (f : ℝ) ^ 2 := by nlinarith
  have hb0 : (0 : ℝ) < (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by nlinarith
  have hloc := fun {i : Fin N} {P Q R : Plane} (hr : Set.range (D.tile i).pts = {P, Q, R}) =>
    localAngle_of_rangeE D habd hacd hbcd F.hM.hs0 F.hM.hs1 F.hM.hs2 F.hM.hα' F.hM.hβ' F.hM.hγ' hr
  obtain ⟨j, hj, -⟩ := t2pprime_forced' F FC hK
  have hj' : Set.range (D.tile j).pts = {F.P, F.V + F.P - F.A, F.P + F.P - F.A} := hj
  obtain ⟨mj, hmj⟩ := MarchInduction.mem_range_of_eq hj' (Set.mem_insert _ _)
  have hflj : IsFlankPair (D.tile j) mj F.P (F.P + F.P - F.A - F.P) (F.V + F.P - F.A - F.P) := by
    rcases MarchInduction.vertex_data_of_range hj' hmj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right; exact ⟨by rw [h2], by rw [h1]⟩
    · left; exact ⟨by rw [h1], by rw [h2]⟩
  obtain ⟨z, hzj, hPz, hcase⟩ := flank_neighbour_dissection D.toDissection F.hPint hmj hflj
  rcases hcase with ⟨mz, hmz, U, W, hUW, S, hS, hU, hside⟩ | ⟨m', -, hmpos, -, -⟩
  swap
  · exfalso
    obtain ⟨m'', hm''⟩ := pprime_vertex_of_mem F hK z hPz
    exact NearBaseVertex.vertex_not_edge (D.tile z) m'' hm'' m' hmpos
  have hw : F.P + F.P - F.A - F.P = F.P - F.A := by abel
  rw [hw] at hU
  refine ⟨j, z, mz, U, W, S, hj, hzj, hmz, hUW, hS, hU, ?_⟩
  
  have hbad : ∀ v, cross (F.P - F.A) v ≠ 0 → U ≠ v := by
    intro v hv hUv
    rw [hUv] at hU
    have := congrArg (cross (F.P - F.A)) hU
    rw [cross_smul_right, cross_self'] at this
    rcases mul_eq_zero.mp this.symm with h | h
    · linarith
    · exact hv h
  have hwn : ‖F.P - F.A‖ = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := F.hw_norm
  have hbadA : U ≠ F.A - F.P := by
    intro hUv
    rw [hUv, show F.A - F.P = (-1 : ℝ) • (F.P - F.A) by module, smul_smul] at hU
    have h1 : (1 + S) • (F.P - F.A) = 0 := by
      rw [add_smul, one_smul]; nth_rewrite 1 [hU]; rw [← add_smul]; simp
    rcases smul_eq_zero.mp h1 with h | h
    · linarith
    · rw [h, norm_zero] at hwn; linarith
  have hcuR : cross (F.P - F.A) F.uR ≠ 0 := F.cross_w_uR
  have hcuL : cross (F.P - F.A) F.uL ≠ 0 := cross_w_uL F FC
  have hVP : cross (F.P - F.A) (F.V - F.P) ≠ 0 := by
    rw [show F.V - F.P = ((f : ℝ) ^ 2) • F.uR - (F.P - F.A) by rw [F.hV]; abel,
      cross_sub_right', cross_smul_right, cross_self', sub_zero]
    exact mul_ne_zero hc0.ne' hcuR
  have hJP : cross (F.P - F.A) (F.A + ((f : ℝ) ^ 2) • F.uL - F.P) ≠ 0 := by
    rw [show F.A + ((f : ℝ) ^ 2) • F.uL - F.P = ((f : ℝ) ^ 2) • F.uL - (F.P - F.A) by abel,
      cross_sub_right', cross_smul_right, cross_self', sub_zero]
    exact mul_ne_zero hc0.ne' hcuL
  have hQP : cross (F.P - F.A) (F.V + F.P - F.A - F.P) ≠ 0 := by
    rw [show F.V + F.P - F.A - F.P = ((f : ℝ) ^ 2) • F.uR by rw [F.hV]; abel, cross_smul_right]
    exact mul_ne_zero hc0.ne' hcuR
  have hcL : cross (F.P - F.A) (((f : ℝ) ^ 2) • F.uL) ≠ 0 := by
    rw [cross_smul_right]; exact mul_ne_zero hc0.ne' hcuL
  
  have hnot : ∀ (t : Fin N) (mt : Fin 3) (U1 W1 : Plane), (D.tile t).pts mt = F.P →
      IsFlankPair (D.tile t) mt F.P U1 W1 → U ≠ U1 → U ≠ W1 → z ≠ t := by
    intro t mt U1 W1 hmt hfl h1 h2 hzt
    subst hzt
    have hmm : mt = mz := (D.tile z).indep.injective (hmt.trans hmz.symm)
    subst hmm
    rcases ApexPlacement.flank_cases hfl hUW with ⟨h, -⟩ | ⟨h, -⟩
    · exact h1 h
    · exact h2 h
  have flank_of : ∀ (t : Fin N) {Q R : Plane}, Set.range (D.tile t).pts = {F.P, Q, R} →
      ∃ mt, (D.tile t).pts mt = F.P ∧ IsFlankPair (D.tile t) mt F.P (Q - F.P) (R - F.P) := by
    intro t Q R hr
    obtain ⟨mt, hmt⟩ := MarchInduction.mem_range_of_eq hr (Set.mem_insert _ _)
    refine ⟨mt, hmt, ?_⟩
    rcases MarchInduction.vertex_data_of_range hr hmt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨by rw [h1], by rw [h2]⟩
    · right; exact ⟨by rw [h2], by rw [h1]⟩
  
  obtain ⟨i2, i3, h23, hr2, hr3, g2, g3⟩ := ApexFrameReal.two_gamma_at_pprime F
  have hr2' : Set.range (D.tile i2).pts = {F.P, F.A, F.V} := by
    rw [hr2, Set.pair_comm F.V F.P, Set.insert_comm F.A F.P]
  have hr3' : Set.range (D.tile i3).pts = {F.P, F.A, F.A + ((f : ℝ) ^ 2) • F.uL} := by
    rw [hr3, Set.insert_comm F.A F.P]
  obtain ⟨k, hk⟩ := hK
  have hk' : Set.range (D.tile k).pts = {F.P, F.V, F.V + F.P - F.A} := by
    rw [hk]; unfold HFrame.K; rw [Set.insert_comm F.V F.P]
  obtain ⟨z0, mz0, hmz0, hfl0, g0⟩ := Z0_tile F FC ⟨k, hk⟩
  have hVQ : dist F.V (F.V + F.P - F.A) = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
    rw [← F.hAP, dist_comm F.V, dist_comm F.A F.P, dist_eq_norm, dist_eq_norm]
    congr 1; abel
  have gk : (D.tile k).localAngle F.P = β := (hloc hk').2.1 hVQ
  have hz2 : z ≠ i2 := by
    obtain ⟨mt, hmt, hfl⟩ := flank_of i2 hr2'
    exact hnot i2 mt _ _ hmt hfl hbadA (hbad _ hVP)
  have hz3 : z ≠ i3 := by
    obtain ⟨mt, hmt, hfl⟩ := flank_of i3 hr3'
    exact hnot i3 mt _ _ hmt hfl hbadA (hbad _ hJP)
  have hzk : z ≠ k := by
    obtain ⟨mt, hmt, hfl⟩ := flank_of k hk'
    exact hnot k mt _ _ hmt hfl (hbad _ hVP) (hbad _ hQP)
  have hzz0 : z ≠ z0 := hnot z0 mz0 _ _ hmz0 hfl0 (hbad _ hJP) (hbad _ hcL)
  
  have hkz0 : k ≠ z0 := by
    intro hkz
    have hJ : F.A + ((f : ℝ) ^ 2) • F.uL ∈ Set.range (D.tile z0).pts := by
      rcases hfl0 with ⟨h1, -⟩ | ⟨h1, -⟩
      · exact ⟨mz0 + 1, sub_left_inj.mp h1.symm⟩
      · exact ⟨mz0 + 2, sub_left_inj.mp h1.symm⟩
    rw [← hkz, hk'] at hJ
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hJ
    have hPJ : dist F.P (F.A + ((f : ℝ) ^ 2) • F.uL) = (e : ℝ) * f := F.hPJ1
    have hAV : dist F.A F.V = (f : ℝ) ^ 2 := by
      rw [F.hV]; exact dist_self_add_unit F.huR hc0.le
    rcases hJ with h | h | h
    · rw [h, dist_self] at hPJ; nlinarith
    · exact V_ne_J1 F h.symm
    · have : dist F.P (F.A + ((f : ℝ) ^ 2) • F.uL) = (f : ℝ) ^ 2 := by
        rw [h, dist_eq_norm, show F.P - (F.V + F.P - F.A) = F.A - F.V by abel, ← dist_eq_norm,
          hAV]
      rw [hPJ] at this; exact hacd this
  obtain ⟨-, hB2, hC2, -⟩ := r4_figure_at_pprime' F FC ⟨k, hk⟩
  have hang := localAngle_at_own_vertex_mem D α β γ F.hM.hα' F.hM.hβ' F.hM.hγ' z mz
  rw [hmz] at hang
  rcases hang with h | h | h
  · exact h
  · exfalso
    have hsub : ({k, z0} : Finset (Fin N)) ⊆
        ({i | (D.tile i).localAngle F.P = β} : Finset (Fin N)) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter_of gk
      · exact mem_filter_of g0
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hkz0, hB2])
    have hzm : z ∈ ({k, z0} : Finset (Fin N)) := by rw [heq]; exact mem_filter_of h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzm
    rcases hzm with h' | h'
    · exact hzk h'
    · exact hzz0 h'
  · exfalso
    have hsub : ({i2, i3} : Finset (Fin N)) ⊆
        ({i | (D.tile i).localAngle F.P = γ} : Finset (Fin N)) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter_of g2
      · exact mem_filter_of g3
    have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair h23, hC2])
    have hzm : z ∈ ({i2, i3} : Finset (Fin N)) := by rw [heq]; exact mem_filter_of h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzm
    rcases hzm with h' | h'
    · exact hz2 h'
    · exact hz3 h'

theorem two_straight {D : CongruentDissection N} {x : Plane} {i z : Fin N} (hiz : i ≠ z)
    (hi : (D.tile i).localAngle x = 2 * Real.pi ∨ (D.tile i).localAngle x = Real.pi)
    (hz : (D.tile z).localAngle x = 2 * Real.pi ∨ (D.tile z).localAngle x = Real.pi) :
    2 ≤ ({i | (D.tile i).localAngle x = Real.pi} : Finset (Fin N)).card
      + ({i | (D.tile i).localAngle x = 2 * Real.pi} : Finset (Fin N)).card := by
  classical
  rcases hi with hi | hi <;> rcases hz with hz | hz
  · have hsub : ({i, z} : Finset (Fin N)) ⊆
        ({i | (D.tile i).localAngle x = 2 * Real.pi} : Finset (Fin N)) := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact mem_filter_of hi
      · exact mem_filter_of hz
    have := Finset.card_le_card hsub; rw [Finset.card_pair hiz] at this; omega
  · have h1 := Finset.card_pos.mpr ⟨i, mem_filter_of hi⟩
    have h2 := Finset.card_pos.mpr ⟨z, mem_filter_of hz⟩
    omega
  · have h1 := Finset.card_pos.mpr ⟨i, mem_filter_of hi⟩
    have h2 := Finset.card_pos.mpr ⟨z, mem_filter_of hz⟩
    omega
  · have hsub : ({i, z} : Finset (Fin N)) ⊆
        ({i | (D.tile i).localAngle x = Real.pi} : Finset (Fin N)) := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact mem_filter_of hi
      · exact mem_filter_of hz
    have := Finset.card_le_card hsub; rw [Finset.card_pair hiz] at this; omega

theorem one_straight {D : CongruentDissection N} {x : Plane} {i : Fin N}
    (hi : (D.tile i).localAngle x = 2 * Real.pi ∨ (D.tile i).localAngle x = Real.pi) :
    1 ≤ ({i | (D.tile i).localAngle x = Real.pi} : Finset (Fin N)).card
      + ({i | (D.tile i).localAngle x = 2 * Real.pi} : Finset (Fin N)).card := by
  classical
  rcases hi with hi | hi
  · have := Finset.card_pos.mpr ⟨i, mem_filter_of hi⟩; omega
  · have := Finset.card_pos.mpr ⟨i, mem_filter_of hi⟩; omega

theorem Z_interior (F : HFrame D e f α β γ) (FC : ApexPlacement.FrameCoords F) :
    F.P + F.P - F.A ∈ interior D.target.carrier := by
  obtain ⟨s3, t3, hs3, ht3, hP, -, hsum3⟩ := FC.hP
  have hefR : (e : ℝ) + 2 ≤ f := by exact_mod_cast F.hef
  have heR : (2 : ℝ) ≤ e := by exact_mod_cast F.he
  have hf0 : (0 : ℝ) < f := by linarith
  have h1 := FC.hcone.inter (2 * s3) (2 * t3) 1 (by positivity) (by positivity) one_pos (by
    rw [one_mul, show 2 * s3 + 2 * t3 = 2 * (s3 + t3) by ring, hsum3,
      show (2 : ℝ) * (1 / f) = 2 / f by ring, div_lt_one hf0]
    linarith)
  rw [show F.A + ((f : ℝ) ^ 3) • F.uL - F.A = ((f : ℝ) ^ 3) • F.uL by abel, one_smul] at h1
  have hP' : F.P = F.A + (s3 • (((f : ℝ) ^ 3) • F.uL) + t3 • (F.R - F.A)) := by rw [← hP]; abel
  have : F.P + F.P - F.A
      = F.A + ((2 * s3) • (((f : ℝ) ^ 3) • F.uL) + (2 * t3) • (F.R - F.A)) := by
    rw [hP']; module
  rw [this]; exact h1

theorem Z_rigid (F : HFrame D e f α β γ) (FC : ApexPlacement.FrameCoords F)
    (hK : Present D F.K) {i : Fin N} {m : Fin 3}
    (hZ : F.P + F.P - F.A ∈ openSegment ℝ ((D.tile i).pts m) ((D.tile i).pts (m + 1)))
    (hpar : cross ((D.tile i).pts (m + 1) - (D.tile i).pts m) (F.P - F.V) = 0) : False := by
  classical
  obtain ⟨habd, hacd, hbcd⟩ := sides_distinct F.hco F.he (by have := F.hef; omega)
  have heR : (2 : ℝ) ≤ e := by exact_mod_cast F.he
  have hefR : (e : ℝ) + 2 ≤ f := by exact_mod_cast F.hef
  have hc0 : (0 : ℝ) < (f : ℝ) ^ 2 := by nlinarith
  have hb0 : (0 : ℝ) < (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by nlinarith
  have hbc : (f : ℝ) ^ 2 - (e : ℝ) ^ 2 < (f : ℝ) ^ 2 := by nlinarith
  have hloc := fun {i : Fin N} {P Q R : Plane} (hr : Set.range (D.tile i).pts = {P, Q, R}) =>
    localAngle_of_rangeE D habd hacd hbcd F.hM.hs0 F.hM.hs1 F.hM.hs2 F.hM.hα' F.hM.hβ' F.hM.hγ' hr
  have hZint := Z_interior F FC
  obtain ⟨j, z, mz, U, W, S, hj, hzj, hmz, hUW, hS, hU, hzα⟩ := alpha2_tile F FC hK
  have hj' : Set.range (D.tile j).pts = {F.P + F.P - F.A, F.P, F.V + F.P - F.A} := by
    rw [hj]; unfold HFrame.T2P
    rw [Set.pair_comm (F.V + F.P - F.A), Set.insert_comm F.P]
  have gj : (D.tile j).localAngle (F.P + F.P - F.A) = γ := by
    apply (hloc hj').2.2
    rw [dist_eq_norm, show F.P - (F.V + F.P - F.A) = F.A - F.V by abel, ← dist_eq_norm, F.hV]
    exact dist_self_add_unit F.huR hc0.le
  obtain ⟨E1, E2⟩ := interior_card_eqs D F.hAng F.hM.hα' F.hM.hβ' F.hM.hγ' hZint
  obtain ⟨-, hiang⟩ := straight_of_openSeg (D.tile i) hZ
  have cC1 : 1 ≤ ({i | (D.tile i).localAngle (F.P + F.P - F.A) = γ} : Finset (Fin N)).card :=
    Finset.card_pos.mpr ⟨j, mem_filter_of gj⟩
  obtain ⟨hn, hopp⟩ := (corner_dataH F hmz hUW).2 hzα
  have hSU : S * ‖U‖ = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
    rw [← F.hw_norm, hU, norm_smul, Real.norm_of_nonneg hS.le]
  rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · 
    have hS1 : S = 1 := by
      rw [h1] at hSU
      have : S * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) = 1 * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) := by
        rw [hSU, one_mul]
      exact mul_right_cancel₀ hb0.ne' this
    have hUw : U = F.P - F.A := by rw [hU, hS1, one_smul]
    have hUe : F.P + U = F.P + F.P - F.A := by rw [hUw]; abel
    have hzr : Set.range (D.tile z).pts = {F.P + F.P - F.A, F.P, F.P + W} := by
      rw [ApexPlacement.range_of_flank hmz hUW, hUe, Set.insert_comm]
    have gz : (D.tile z).localAngle (F.P + F.P - F.A) = γ := by
      apply (hloc hzr).2.2
      rw [dist_comm, dist_eq_norm, add_sub_cancel_left, h2]
    have hsub : ({j, z} : Finset (Fin N)) ⊆
        ({i | (D.tile i).localAngle (F.P + F.P - F.A) = γ} : Finset (Fin N)) := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact mem_filter_of gj
      · exact mem_filter_of gz
    have hC2 := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hzj)] at hC2
    have := one_straight hiang
    omega
  · 
    have hS1 : S < 1 := by
      rw [h1] at hSU
      by_contra hc; push Not at hc; nlinarith
    have hZseg : F.P + F.P - F.A ∈ openSegment ℝ F.P (F.P + U) := by
      refine ⟨1 - S, S, by linarith, hS, by ring, ?_⟩
      rw [show F.P + F.P - F.A = F.P + (F.P - F.A) by abel, hU]; module
    obtain ⟨a, ha⟩ : ∃ a : Fin 3,
        F.P + F.P - F.A ∈ openSegment ℝ ((D.tile z).pts a) ((D.tile z).pts (a + 1)) ∧
        ((D.tile z).pts (a + 1) - (D.tile z).pts a = U ∨
          (D.tile z).pts (a + 1) - (D.tile z).pts a = -U) := by
      rcases hUW with ⟨h1', -⟩ | ⟨h1', -⟩
      · refine ⟨mz, ?_, Or.inl ?_⟩
        · rw [hmz, show (D.tile z).pts (mz + 1) = F.P + U by rw [h1']; abel]; exact hZseg
        · rw [hmz, h1']
      · refine ⟨mz + 2, ?_, Or.inr ?_⟩
        · rw [fin3_add_two_add_one, hmz, show (D.tile z).pts (mz + 2) = F.P + U by rw [h1']; abel,
            openSegment_symm]
          exact hZseg
        · rw [fin3_add_two_add_one, hmz, h1']; abel
    obtain ⟨hZz, ha'⟩ := ha
    obtain ⟨-, hzang⟩ := straight_of_openSeg (D.tile z) hZz
    by_cases hiz : i = z
    · subst hiz
      have hma : m = a := same_edge (D.tile i) hZ hZz
      subst hma
      have hcU : cross U (F.P - F.V) = 0 := by
        rcases ha' with h | h <;> rw [h] at hpar
        · exact hpar
        · rw [cross_neg_left] at hpar; linarith
      have hcw : cross (F.P - F.A) (F.P - F.V) = 0 := by
        rw [hU, cross_smul_left', hcU, mul_zero]
      rw [show F.P - F.V = (F.P - F.A) - ((f : ℝ) ^ 2) • F.uR by rw [F.hV]; abel,
        cross_sub_right', cross_self', zero_sub, cross_smul_right, neg_eq_zero] at hcw
      exact mul_ne_zero hc0.ne' F.cross_w_uR hcw
    · have := two_straight hiz hiang hzang
      omega

theorem X_rigid (F : HFrame D e f α β γ) (hL : Present D F.L)
    {i : Fin N} {m : Fin 3}
    (hX : F.V + F.V - F.A ∈ openSegment ℝ ((D.tile i).pts m) ((D.tile i).pts (m + 1)))
    (hpar : cross ((D.tile i).pts (m + 1) - (D.tile i).pts m) (F.P - F.V) = 0) : False := by
  classical
  obtain ⟨habd, hacd, hbcd⟩ := sides_distinct F.hco F.he (by have := F.hef; omega)
  have heR : (2 : ℝ) ≤ e := by exact_mod_cast F.he
  have hefR : (e : ℝ) + 2 ≤ f := by exact_mod_cast F.hef
  have hc0 : (0 : ℝ) < (f : ℝ) ^ 2 := by nlinarith
  have hloc := fun {i : Fin N} {P Q R : Plane} (hr : Set.range (D.tile i).pts = {P, Q, R}) =>
    localAngle_of_rangeE D habd hacd hbcd F.hM.hs0 F.hM.hs1 F.hM.hs2 F.hM.hα' F.hM.hβ' F.hM.hγ' hr
  have e2 : F.Vk (1 + 1) = F.V + F.V - F.A := by
    rw [HFrame.Vk, F.hV]; push_cast; module
  have hQ1 : F.Qk 1 = F.V + F.P - F.A := by
    simp only [HFrame.Qk, Nat.cast_one, one_mul]; rw [F.hV]; abel
  obtain ⟨l, hl⟩ := hL
  have hL1 : Present D (F.Lc 1) := ⟨l, by rw [hl, HFrame.Lc, F.Vk_one, e2, hQ1]; rfl⟩
  have hL0 : Present D (F.Lc 0) := by
    obtain ⟨i2, h2⟩ := F.hT2
    exact ⟨i2, by rw [h2, HFrame.Lc, F.Vk_zero, F.Vk_one, F.Qk_zero]⟩
  have hLs : ∀ i ≤ 1, Present D (F.Lc i) := fun i hi => by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
    · exact hL0
    · exact hL1
  have hmem : F.Vk (1 + 1) ∈ D.target.carrier := mem_of_present hL1 (by simp [HFrame.Lc])
  obtain ⟨ε, hεf, hstr⟩ := pierced_of F 1 hLs hmem
  have hXint := Vk_interior F (1 + 1) (by norm_num) hmem
  rw [e2] at hstr hXint
  
  have hl' : Set.range (D.tile l).pts = {F.V + F.V - F.A, F.V, F.V + F.P - F.A} := by
    rw [hl]; unfold HFrame.L; rw [Set.insert_comm F.V]
  have gl : (D.tile l).localAngle (F.V + F.V - F.A) = β := by
    apply (hloc hl').2.1
    rw [dist_comm, dist_eq_norm, show F.V + F.P - F.A - F.V = F.P - F.A by abel]
    exact F.hw_norm
  obtain ⟨E1, E2⟩ := interior_card_eqs D F.hAng F.hM.hα' F.hM.hβ' F.hM.hγ' hXint
  have cB1 : 1 ≤ ({i | (D.tile i).localAngle (F.V + F.V - F.A) = β} : Finset (Fin N)).card :=
    Finset.card_pos.mpr ⟨l, mem_filter_of gl⟩
  obtain ⟨-, hiang⟩ := straight_of_openSeg (D.tile i) hX
  obtain ⟨-, hbang⟩ := straight_of_openSeg (D.tile ε.1) hstr
  by_cases hib : i = ε.1
  · subst hib
    have hm : m = ε.2 := same_edge (D.tile ε.1) hX hstr
    subst hm
    have hε' : ε ∈ D.toDissection.lineChain (-F.h) (-(F.h F.A)) := hεf
    obtain ⟨h0, h1, -⟩ := Dissection.mem_lineChain.mp hε'
    rw [LinearMap.neg_apply] at h0 h1
    have hne' : ∀ x : Fin 3, x ≠ x + 1 := by decide
    have hd0 := sub_ne_zero.mpr (pts_ne (D.tile ε.1) (hne' ε.2)).symm
    have hgd : F.h ((D.tile ε.1).pts (ε.2 + 1) - (D.tile ε.1).pts ε.2) = 0 := by
      rw [map_sub]; linarith
    have hgd' : F.h (F.P - F.V) ≠ 0 := by
      rw [map_sub, F.hV, map_add, map_smul, F.hhuR, smul_zero, add_zero]
      exact (sub_neg.mpr F.hhP).ne
    exact cross_ne_of_g F.h hd0 hgd hgd' hpar
  · have := two_straight hib hiang hbang
    omega

theorem cross_sub_left'' (u v w : Plane) : cross (u - v) w = cross u w - cross v w := by
  simp only [NearBaseVertex.cross_apply, PiLp.sub_apply]; ring

theorem sides_of_a (D : CongruentDissection N) {a b c : ℝ} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hs0 : sideOpp D.model 0 = a) (hs1 : sideOpp D.model 1 = b)
    (hs2 : sideOpp D.model 2 = c) {i : Fin N} {x Y Z : Plane}
    (hr : Set.range (D.tile i).pts = {x, Y, Z}) (hY : dist Y x = a) :
    (dist Z x = b ∧ dist Y Z = c) ∨ (dist Z x = c ∧ dist Y Z = b) := by
  obtain ⟨m, hm⟩ := MarchInduction.mem_range_of_eq hr (Set.mem_insert _ _)
  have hP := NearBaseBridge.tile_triple (D.tiles_congruent i) hs0 hs1 hs2 m
  rw [hm] at hP
  unfold NearBaseBridge.Perm3 at hP
  rcases MarchInduction.vertex_data_of_range hr hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rw [h1, h2] at hP
  · rw [hY] at hP
    rcases hP with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ |
      ⟨p1, p2, p3⟩ <;>
    first
      | exact Or.inl ⟨p2, p3⟩
      | exact Or.inr ⟨p2, p3⟩
      | exact absurd p1 hab
      | exact absurd p1 hac
  · rw [hY, dist_comm Z Y] at hP
    rcases hP with ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ | ⟨p1, p2, p3⟩ |
      ⟨p1, p2, p3⟩ <;>
    first
      | exact Or.inl ⟨p1, p3⟩
      | exact Or.inr ⟨p1, p3⟩
      | exact absurd p2 hab
      | exact absurd p2 hac

set_option maxHeartbeats 1000000 in

theorem level2_lemmaG' (F : HFrame D e f α β γ) (FC : ApexPlacement.FrameCoords F)
    (hK : Present D F.K) (hL : Present D F.L) :
    Present D F.KV ∨ ∃ M : Plane,
      IsMirror F.V (F.V + F.V - F.A) (F.V + F.P - F.A) M ∧
        Present D {F.V + F.V - F.A, F.V + F.P - F.A, M} := by
  classical
  obtain ⟨habd, hacd, hbcd⟩ := sides_distinct F.hco F.he (by have := F.hef; omega)
  have heR : (2 : ℝ) ≤ e := by exact_mod_cast F.he
  have hefR : (e : ℝ) + 2 ≤ f := by exact_mod_cast F.hef
  have hc0 : (0 : ℝ) < (f : ℝ) ^ 2 := by nlinarith
  have hb0 : (0 : ℝ) < (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by nlinarith
  have ha0 : (0 : ℝ) < (e : ℝ) * f := by nlinarith
  set X := F.V + F.V - F.A with hXdef
  set Y := F.V + F.P - F.A with hYdef
  set Z := F.P + F.P - F.A with hZdef
  set dd := F.P - F.V with hdd
  have hdn : ‖dd‖ = (e : ℝ) * f := by rw [hdd, ← dist_eq_norm, dist_comm]; exact F.hVP
  have hdw : dd = (F.P - F.A) - ((f : ℝ) ^ 2) • F.uR := by rw [hdd, F.hV]; abel
  set u : Plane := (1 / ((e : ℝ) * f)) • dd with hudef
  have hu1 : ‖u‖ = 1 := by
    rw [hudef, norm_smul, hdn, Real.norm_of_nonneg (by positivity), one_div_mul_cancel ha0.ne']
  have hu0 : u ≠ 0 := TraceCovering.ne_zero_of_norm hu1
  have hdu : ((e : ℝ) * f) • u = dd := by
    rw [hudef, smul_smul, mul_one_div_cancel ha0.ne', one_smul]
  have hX0 : X + (0 : ℝ) • u = X := by rw [zero_smul, add_zero]
  have hXY : X + ((e : ℝ) * f) • u = Y := by rw [hdu, hdd, hXdef, hYdef]; abel
  have hXZ : X + (2 * ((e : ℝ) * f)) • u = Z := by
    rw [mul_smul, hdu, hdd, hXdef, hZdef]; module
  
  set ε0 := cross dd (F.A - X) with hε0def
  have hAX : F.A - X = (-(2 * (f : ℝ) ^ 2)) • F.uR := by rw [hXdef, F.hV]; module
  have hVX : F.V - X = (-((f : ℝ) ^ 2)) • F.uR := by rw [hXdef, F.hV]; module
  have hcross_d_uR : cross dd F.uR = cross (F.P - F.A) F.uR := by
    rw [hdw, cross_sub_left'', cross_smul_left', cross_self', mul_zero, sub_zero]
  have hε0v : ε0 = -(2 * (f : ℝ) ^ 2) * cross (F.P - F.A) F.uR := by
    rw [hε0def, hAX, cross_smul_right, hcross_d_uR]
  have hε0 : ε0 ≠ 0 := by
    rw [hε0v]; exact mul_ne_zero (by nlinarith) F.cross_w_uR
  set g : Plane →ₗ[ℝ] ℝ := ε0 • crossL dd with hgdef
  have happ : ∀ y, g y = ε0 * cross dd y := fun y => by
    rw [hgdef, LinearMap.smul_apply, crossL_apply, smul_eq_mul]
  have hgu : g u = 0 := by rw [happ, hudef, cross_smul_right, cross_self', mul_zero, mul_zero]
  have hgsub : ∀ y z, g y - g z = ε0 * cross dd (y - z) := fun y z => by
    rw [happ, happ, ← mul_sub, cross_sub_right']
  have hg0 : g ≠ 0 := by
    intro h
    have := hgsub F.A X
    rw [h, LinearMap.zero_apply, LinearMap.zero_apply, sub_zero, ← hε0def] at this
    exact hε0 (mul_self_eq_zero.mp this.symm)
  
  obtain ⟨j, hj, -⟩ := t2pprime_forced' F FC hK
  have hL' := hL
  obtain ⟨l, hl⟩ := hL'
  
  have e2 : F.Vk (1 + 1) = X := by rw [hXdef, HFrame.Vk, F.hV]; push_cast; module
  have hXmem : X ∈ D.target.carrier :=
    mem_of_present hL (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hXint : X ∈ interior D.target.carrier := by
    rw [← e2]; exact Vk_interior F (1 + 1) (by norm_num) (by rw [e2]; exact hXmem)
  have hZint : Z ∈ interior D.target.carrier := Z_interior F FC
  have hint : ∀ x ∈ Set.Ioo 0 (2 * ((e : ℝ) * f)), X + x • u ∈ interior D.target.carrier := by
    intro x hx
    have hpos : (0 : ℝ) < 2 * ((e : ℝ) * f) := by positivity
    have h := D.target.convex.interior hXint hZint
      (a := 1 - x / (2 * ((e : ℝ) * f))) (b := x / (2 * ((e : ℝ) * f)))
      (by rw [sub_nonneg, div_le_one hpos]; exact hx.2.le) (div_nonneg hx.1.le hpos.le) (by ring)
    have : (1 - x / (2 * ((e : ℝ) * f))) • X + (x / (2 * ((e : ℝ) * f))) • Z = X + x • u := by
      rw [← hXZ, smul_add, smul_smul, div_mul_cancel₀ _ hpos.ne']; module
    rwa [this] at h
  
  have edge_of : ∀ (t : Fin N) (S : Set Plane) (p q : Plane), Set.range (D.tile t).pts = S →
      p ∈ S → q ∈ S → p ≠ q → ∃ m, (D.tile t).edge m = segment ℝ p q := by
    intro t S p q hr hp hq hpq
    obtain ⟨k0, hk0⟩ := MarchInduction.mem_range_of_eq hr hp
    obtain ⟨k1, hk1⟩ := MarchInduction.mem_range_of_eq hr hq
    have hkne : k0 ≠ k1 := by rintro rfl; exact hpq (hk0.symm.trans hk1)
    obtain ⟨m, hm⟩ := (D.tile t).pair_eq_edge hkne
    exact ⟨m, by rw [← hm, hk0, hk1]⟩
  have hXYne : X ≠ Y := by
    intro h
    have : Y - X = dd := by rw [hXdef, hYdef, hdd]; abel
    rw [← h, sub_self] at this
    rw [← this, norm_zero] at hdn; linarith
  have hYZne : Y ≠ Z := by
    intro h
    have : Z - Y = dd := by rw [hZdef, hYdef, hdd]; abel
    rw [← h, sub_self] at this
    rw [← this, norm_zero] at hdn; linarith
  obtain ⟨mL, hmL⟩ := edge_of l _ X Y hl (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hXYne
  obtain ⟨mT, hmT⟩ := edge_of j _ Y Z hj (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))) hYZne
  have hwall : ∀ x ∈ Set.Ioo 0 (2 * ((e : ℝ) * f)), ∀ i,
      X + x • u ∉ interior (D.tile i).carrier := by
    intro x hx i
    rcases le_or_gt x ((e : ℝ) * f) with hle | hgt
    · have hmem : X + x • u ∈ (D.tile l).edge mL := by
        rw [hmL, show segment ℝ X Y = segment ℝ (X + (0 : ℝ) • u) (X + ((e : ℝ) * f) • u) by
          rw [hX0, hXY], TraceCovering.segment_param, min_eq_left ha0.le, max_eq_right ha0.le]
        exact ⟨x, ⟨hx.1.le, hle⟩, rfl⟩
      exact D.toDissection.edge_point_not_interior hmem i
    · have hmem : X + x • u ∈ (D.tile j).edge mT := by
        rw [hmT, show segment ℝ Y Z = segment ℝ (X + ((e : ℝ) * f) • u)
            (X + (2 * ((e : ℝ) * f)) • u) by rw [hXY, hXZ], TraceCovering.segment_param,
          min_eq_left (by linarith), max_eq_right (by linarith)]
        exact ⟨x, ⟨hgt.le, hx.2.le⟩, rfl⟩
      exact D.toDissection.edge_point_not_interior hmem i
  
  have hline : ∀ ε ∈ D.toDissection.lineChain g (g X),
      cross ((D.tile ε.1).pts (ε.2 + 1) - (D.tile ε.1).pts ε.2) dd = 0 := by
    intro ε hε
    obtain ⟨h0, h1, -⟩ := Dissection.mem_lineChain.mp hε
    have := hgsub ((D.tile ε.1).pts (ε.2 + 1)) ((D.tile ε.1).pts ε.2)
    rw [h0, h1, sub_self] at this
    have h' : cross dd ((D.tile ε.1).pts (ε.2 + 1) - (D.tile ε.1).pts ε.2) = 0 := by
      rcases mul_eq_zero.mp this.symm with h | h
      · exact absurd h hε0
      · exact h
    rw [cross_anti, h', neg_zero]
  have hs : ¬ TraceCovering.Straddled D.toDissection g (g X) (X + (0 : ℝ) • u) := by
    rintro ⟨ε, hε, hstr⟩
    rw [hX0] at hstr
    exact X_rigid F hL hstr (hline ε hε)
  have ht : ¬ TraceCovering.Straddled D.toDissection g (g X)
      (X + (2 * ((e : ℝ) * f)) • u) := by
    rintro ⟨ε, hε, hstr⟩
    rw [hXZ] at hstr
    exact Z_rigid F FC hK hstr (hline ε hε)
  have hsum := TraceCovering.wall_sum (D := D.toDissection) (f := g) (c := g X) hg0
    (fun _ => Iff.rfl) hg0 rfl hgu hu1 (by positivity) hint hwall hs ht
  set s := (D.toDissection.lineChain g (g X)).filter
    (fun ε => (D.tile ε.1).edge ε.2 ⊆ segment ℝ (X + (0 : ℝ) • u)
      (X + (2 * ((e : ℝ) * f)) • u)) with hs_def
  have hee : e ^ 2 ≤ f ^ 2 := Nat.pow_le_pow_left (by have := F.hef; omega) 2
  have hlen := fun ε : Fin N × Fin 3 =>
    MirrorStripR2Glue.edge_len_mem D F.hM.hs0 F.hM.hs1 F.hM.hs2 ε.1 ε.2
  
  have all_a : ∀ ε ∈ s,
      dist ((D.tile ε.1).pts ε.2) ((D.tile ε.1).pts (ε.2 + 1)) = (e : ℝ) * f := by
    intro ε hεs
    have hsum' := hsum
    rw [← Finset.add_sum_erase s _ hεs] at hsum'
    obtain ⟨P', Q', R', hPQR, -⟩ := sum_three_values (s.erase ε)
      (fun ε => dist ((D.tile ε.1).pts ε.2) ((D.tile ε.1).pts (ε.2 + 1)))
      ((e : ℝ) * f) ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) ((f : ℝ) ^ 2) (fun ε _ => hlen ε)
    rcases hlen ε with h | h | h
    · exact h
    · exfalso
      rw [h] at hsum'
      have hreal : ((P' * (e * f) + (Q' + 1) * (f ^ 2 - e ^ 2) + R' * f ^ 2 : ℕ) : ℝ)
          = ((2 * (e * f) : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hee]; linarith
      have hnat : P' * (e * f) + (Q' + 1) * (f ^ 2 - e ^ 2) + R' * f ^ 2 = 2 * (e * f) := by
        exact_mod_cast hreal
      have := Inflation.a_side_no_b e f (f ^ 2 - e ^ 2) 2 P' (Q' + 1) R'
        (by have := F.he; omega) (by have := F.hef; omega) F.hco (Nat.sub_add_cancel hee)
        (by have := F.hef; omega) hnat
      omega
    · exfalso
      rw [h] at hsum'
      have hreal : ((P' * (e * f) + Q' * (f ^ 2 - e ^ 2) + (R' + 1) * f ^ 2 : ℕ) : ℝ)
          = ((2 * (e * f) : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hee]; linarith
      have hnat : P' * (e * f) + Q' * (f ^ 2 - e ^ 2) + (R' + 1) * f ^ 2 = 2 * (e * f) := by
        exact_mod_cast hreal
      have hQ := Inflation.a_side_no_b e f (f ^ 2 - e ^ 2) 2 P' Q' (R' + 1)
        (by have := F.he; omega) (by have := F.hef; omega) F.hco (Nat.sub_add_cancel hee)
        (by have := F.hef; omega) hnat
      subst hQ
      have := Inflation.a_side_rigid e f 2 P' (R' + 1) (by have := F.he; omega)
        (by have := F.hef; omega) F.hco (by have := F.hef; have := F.he; omega)
        (by rw [zero_mul, add_zero] at hnat; exact hnat)
      omega
  have sum_a : ∀ t : Finset (Fin N × Fin 3), t ⊆ s →
      ∑ ε ∈ t, dist ((D.tile ε.1).pts ε.2) ((D.tile ε.1).pts (ε.2 + 1))
        = (t.card : ℝ) * ((e : ℝ) * f) := by
    intro t hts
    rw [Finset.sum_congr rfl (fun ε hε => all_a ε (hts hε)), Finset.sum_const, nsmul_eq_mul]
  
  have hgd : ∀ y, g y = g X ↔ g y = g X := fun _ => Iff.rfl
  have hpar_len : ∀ ε ∈ D.toDissection.lineChain g (g X),
      dist ((D.tile ε.1).pts ε.2) ((D.tile ε.1).pts (ε.2 + 1))
        = TraceCovering.hi D.toDissection X u ε - TraceCovering.lo D.toDissection X u ε := by
    intro ε hε
    obtain ⟨h0, h1⟩ := TraceCovering.onLine hgd hε
    exact (TraceCovering.edge_data hg0 rfl hgu hu0 h0 h1).2.2.2 hu1
  have hlohi : ∀ ε ∈ D.toDissection.lineChain g (g X),
      TraceCovering.lo D.toDissection X u ε < TraceCovering.hi D.toDissection X u ε := by
    intro ε hε
    obtain ⟨h0, h1⟩ := TraceCovering.onLine hgd hε
    exact (TraceCovering.edge_data hg0 rfl hgu hu0 h0 h1).1
  have hs' := (TraceCovering.str_iff hgd hg0 rfl hgu hu0 0).not.mp hs
  have ht' := (TraceCovering.str_iff hgd hg0 rfl hgu hu0 _).not.mp ht
  
  have hY : ¬ TraceCovering.Straddled D.toDissection g (g X) (X + ((e : ℝ) * f) • u) := by
    intro hstr
    obtain ⟨E1, hE1, hlo1, hhi1⟩ := (TraceCovering.str_iff hgd hg0 rfl hgu hu0 _).mp hstr
    have hlo0 : 0 ≤ TraceCovering.lo D.toDissection X u E1 := by
      by_contra hc; push Not at hc
      exact hs' ⟨E1, hE1, hc, by linarith⟩
    have hhi2 : TraceCovering.hi D.toDissection X u E1 ≤ 2 * ((e : ℝ) * f) := by
      by_contra hc; push Not at hc
      exact ht' ⟨E1, hE1, by linarith, hc⟩
    have hE1s : E1 ∈ s := Finset.mem_filter.mpr ⟨hE1,
      (TraceCovering.inside_iff hgd hg0 rfl hgu hu0 hE1 (by positivity)).mpr ⟨hlo0, hhi2⟩⟩
    have hl1 := (hpar_len E1 hE1).symm.trans (all_a E1 hE1s)
    
    have hsum' := hsum
    rw [← Finset.add_sum_erase s _ hE1s, all_a E1 hE1s,
      sum_a _ (Finset.erase_subset _ _)] at hsum'
    have hcard : ((s.erase E1).card : ℝ) = 1 := by
      have : ((s.erase E1).card : ℝ) * ((e : ℝ) * f) = 1 * ((e : ℝ) * f) := by linarith
      exact mul_right_cancel₀ ha0.ne' this
    obtain ⟨E2, hE2⟩ := Finset.card_eq_one.mp (by exact_mod_cast hcard)
    have hE2m : E2 ∈ s.erase E1 := by rw [hE2]; exact Finset.mem_singleton_self _
    have hE21 : E2 ≠ E1 := (Finset.mem_erase.mp hE2m).1
    have hE2s : E2 ∈ s := (Finset.mem_erase.mp hE2m).2
    have hE2c := (Finset.mem_filter.mp hE2s)
    obtain ⟨hlo2, hhi2'⟩ := (TraceCovering.inside_iff hgd hg0 rfl hgu hu0 hE2c.1
      (by positivity)).mp hE2c.2
    have hl2 := (hpar_len E2 hE2c.1).symm.trans (all_a E2 hE2s)
    have hsub := TraceCovering.meet hg0 hgd hg0 rfl hgu hu0 E1 hE1 E2 hE2c.1 hE21.symm
    set l1 := TraceCovering.lo D.toDissection X u E1
    set h1' := TraceCovering.hi D.toDissection X u E1
    set l2 := TraceCovering.lo D.toDissection X u E2
    set h2' := TraceCovering.hi D.toDissection X u E2
    have hlt1 := hlohi E1 hE1
    have hlt2 := hlohi E2 hE2c.1
    have m1 : max l1 l2 ∈ Set.Icc l1 h1' ∩ Set.Icc l2 h2' :=
      ⟨⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩,
        ⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩⟩
    have m2 : min h1' h2' ∈ Set.Icc l1 h1' ∩ Set.Icc l2 h2' :=
      ⟨⟨le_min (by linarith) (by linarith), min_le_left _ _⟩,
        ⟨le_min (by linarith) (by linarith), min_le_right _ _⟩⟩
    have hlt : max l1 l2 < min h1' h2' :=
      max_lt (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith))
    exact (ne_of_lt hlt) (hsub m1 m2)
  
  have hint1 : ∀ x ∈ Set.Ioo 0 ((e : ℝ) * f), X + x • u ∈ interior D.target.carrier :=
    fun x hx => hint x ⟨hx.1, by linarith [hx.2]⟩
  have hwall1 : ∀ x ∈ Set.Ioo 0 ((e : ℝ) * f), ∀ i, X + x • u ∉ interior (D.tile i).carrier :=
    fun x hx => hwall x ⟨hx.1, by linarith [hx.2]⟩
  have hsum1 := TraceCovering.wall_sum (D := D.toDissection) (f := g) (c := g X) hg0
    (fun _ => Iff.rfl) hg0 rfl hgu hu1 ha0.le hint1 hwall1 hs hY
  set s1 := (D.toDissection.lineChain g (g X)).filter
    (fun ε => (D.tile ε.1).edge ε.2 ⊆ segment ℝ (X + (0 : ℝ) • u) (X + ((e : ℝ) * f) • u))
    with hs1_def
  have hs1s : s1 ⊆ s := by
    intro ε hε
    obtain ⟨hεc, hεi⟩ := Finset.mem_filter.mp hε
    obtain ⟨hlo, hhi⟩ := (TraceCovering.inside_iff hgd hg0 rfl hgu hu0 hεc ha0.le).mp hεi
    exact Finset.mem_filter.mpr ⟨hεc, (TraceCovering.inside_iff hgd hg0 rfl hgu hu0 hεc
      (by positivity)).mpr ⟨hlo, by linarith⟩⟩
  rw [sum_a s1 hs1s] at hsum1
  have hcard1 : (s1.card : ℝ) = 1 := by
    have : (s1.card : ℝ) * ((e : ℝ) * f) = 1 * ((e : ℝ) * f) := by linarith
    exact mul_right_cancel₀ ha0.ne' this
  obtain ⟨E, hE⟩ := Finset.card_eq_one.mp (by exact_mod_cast hcard1)
  have hEs1 : E ∈ s1 := by rw [hE]; exact Finset.mem_singleton_self _
  obtain ⟨hEc, hEi⟩ := Finset.mem_filter.mp hEs1
  obtain ⟨hlo, hhi⟩ := (TraceCovering.inside_iff hgd hg0 rfl hgu hu0 hEc ha0.le).mp hEi
  have hlE := (hpar_len E hEc).symm.trans (all_a E (hs1s hEs1))
  have hlo0 : TraceCovering.lo D.toDissection X u E = 0 := by linarith
  have hhia : TraceCovering.hi D.toDissection X u E = (e : ℝ) * f := by linarith
  
  obtain ⟨h0E, h1E⟩ := TraceCovering.onLine hgd hEc
  have hp0 := TraceCovering.par_spec (TraceCovering.exists_param hg0 rfl hgu hu0 h0E)
  have hp1 := TraceCovering.par_spec (TraceCovering.exists_param hg0 rfl hgu hu0 h1E)
  simp only [TraceCovering.lo, TraceCovering.hi] at hlo0 hhia
  have hends : ((D.tile E.1).pts E.2 = X ∧ (D.tile E.1).pts (E.2 + 1) = Y) ∨
      ((D.tile E.1).pts E.2 = Y ∧ (D.tile E.1).pts (E.2 + 1) = X) := by
    rcases le_total (TraceCovering.par X u ((D.tile E.1).pts E.2))
      (TraceCovering.par X u ((D.tile E.1).pts (E.2 + 1))) with hle | hle
    · rw [min_eq_left hle] at hlo0; rw [max_eq_right hle] at hhia
      left; exact ⟨by rw [hp0, hlo0, hX0], by rw [hp1, hhia, hXY]⟩
    · rw [min_eq_right hle] at hlo0; rw [max_eq_left hle] at hhia
      right; exact ⟨by rw [hp0, hhia, hXY], by rw [hp1, hlo0, hX0]⟩
  
  set W := (D.tile E.1).pts (E.2 + 2) with hWdef
  have hfar := (Dissection.mem_lineChain.mp hEc).2.2 (E.2 + 2)
  have hWne : cross dd (W - X) ≠ 0 := by
    have hfl : IsFlankPair (D.tile E.1) E.2 ((D.tile E.1).pts E.2)
        ((D.tile E.1).pts (E.2 + 1) - (D.tile E.1).pts E.2)
        ((D.tile E.1).pts (E.2 + 2) - (D.tile E.1).pts E.2) := Or.inl ⟨rfl, rfl⟩
    have hc := ApexPlacement.flank_cross_ne rfl hfl
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, show Y - X = dd by rw [hXdef, hYdef, hdd]; abel] at hc
      exact hc
    · rw [h1, h2, show X - Y = -dd by rw [hXdef, hYdef, hdd]; abel, cross_neg_left,
        show W - Y = (W - X) - dd by rw [hXdef, hYdef, hdd]; abel, cross_sub_right',
        cross_self', sub_zero, neg_ne_zero] at hc
      exact hc
  have hgW : ε0 * cross dd (W - X) < 0 := by
    rw [← hgsub]
    have : g W - g X ≠ 0 := by rw [hgsub]; exact mul_ne_zero hε0 hWne
    have hle : g W ≤ g X := hfar
    rcases lt_or_eq_of_le hle with h | h
    · linarith
    · exact absurd (by rw [h, sub_self]) this
  have hrE : Set.range (D.tile E.1).pts = {X, Y, W} := by
    rw [TilePlacement.range_pts_eq (D.tile E.1) E.2]
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, Set.insert_comm]
    · rw [h1, h2]
  have hXYd : dist Y X = (e : ℝ) * f := by
    rw [dist_eq_norm, show Y - X = dd by rw [hXdef, hYdef, hdd]; abel, hdn]
  have hcw : cross dd (F.P - F.A) = (f : ℝ) ^ 2 * cross (F.P - F.A) F.uR := by
    rw [hdw, cross_sub_left'', cross_smul_left', cross_self', zero_sub,
      cross_anti (F.P - F.A) F.uR]
    ring
  set q := cross (F.P - F.A) F.uR with hqdef
  have hqq : 0 < q * q := mul_self_pos.mpr F.cross_w_uR
  have hqp : 0 < q * cross dd (W - X) := by
    have h' : ε0 * cross dd (W - X) = -(2 * (f : ℝ) ^ 2) * (q * cross dd (W - X)) := by
      rw [hε0v]; ring
    rw [h'] at hgW
    by_contra hc; push Not at hc
    have : 0 ≤ -(2 * (f : ℝ) ^ 2) * (q * cross dd (W - X)) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) hc
    linarith
  rcases sides_of_a D habd hacd hbcd F.hM.hs0 F.hM.hs1 F.hM.hs2 hrE hXYd with
    ⟨hWX, hYW⟩ | ⟨hWX, hYW⟩
  · 
    left
    have hQ2 : W = X + (F.P - F.A) := by
      apply third_vertex_cross (X := X) (Y := Y)
      · exact hXYne
      · rw [show Y - X = dd by rw [hXdef, hYdef, hdd]; abel, add_sub_cancel_left, hcw]
        have : cross dd (W - X) * ((f : ℝ) ^ 2 * q) = (f : ℝ) ^ 2 * (q * cross dd (W - X)) := by
          ring
        rw [this]; exact mul_pos hc0 hqp
      · rw [dist_comm, hWX, dist_comm, dist_eq_norm, add_sub_cancel_left]; exact F.hw_norm.symm
      · rw [hYW, dist_comm, dist_eq_norm,
          show X + (F.P - F.A) - Y = ((f : ℝ) ^ 2) • F.uR by rw [hXdef, hYdef, F.hV]; abel,
          F.c_normR]
    refine ⟨E.1, ?_⟩
    rw [hrE, hQ2]
    unfold HFrame.KV
    congr 2
    rw [hXdef]; abel
  · 
    right
    refine ⟨W, ⟨?_, ?_, ?_⟩, E.1, hrE⟩
    · intro hWV
      have hgV : ε0 * cross dd (F.V - X) = 2 * (f : ℝ) ^ 2 * (f : ℝ) ^ 2 * (q * q) := by
        rw [hVX, cross_smul_right, hcross_d_uR, hε0v]; ring
      rw [hWV, hgV] at hgW
      have : 0 < 2 * (f : ℝ) ^ 2 * (f : ℝ) ^ 2 * (q * q) :=
        mul_pos (mul_pos (mul_pos two_pos hc0) hc0) hqq
      linarith
    · rw [hWX, dist_eq_norm, hVX, norm_smul, F.huR, mul_one, Real.norm_eq_abs, abs_neg,
        abs_of_pos hc0]
    · rw [dist_comm, hYW, dist_comm, dist_eq_norm,
        show Y - F.V = F.P - F.A by rw [hYdef]; abel]
      exact F.hw_norm.symm

theorem level2_lemmaG_real {k : Fin 3} (h : ApexFrameReal.M1Data D e f α β γ k) :
    ∃ F : HFrame D e f α β γ, Present D F.K ∧ (Present D F.L →
      Present D F.KV ∨ ∃ M : Plane,
        IsMirror F.V (F.V + F.V - F.A) (F.V + F.P - F.A) M ∧
          Present D {F.V + F.V - F.A, F.V + F.P - F.A, M}) := by
  obtain ⟨F, FC, hK⟩ := K_present_real h
  exact ⟨F, hK, fun hL => level2_lemmaG' F FC hK hL⟩

end Erdos634.Draft.Level2LemmaGReal
end PackMod_48_01

section PackMod_48_02
open scoped Classical

namespace Erdos634.Geometry.A1Pos

open Erdos634.Geometry Set

variable {N : ℕ}

noncomputable def tileCls (D : Dissection N) (L : AddSubgroup Plane) (k : Fin N) : Plane ⧸ L :=
  ((D.tile k).pts 0 : Plane ⧸ L)

theorem vertex_cls (D : Dissection N) (L : AddSubgroup Plane)
    (hL : ∀ k (m : Fin 3), (D.tile k).pts (m + 1) - (D.tile k).pts m ∈ L) (k : Fin N) (m : Fin 3) :
    ((D.tile k).pts m : Plane ⧸ L) = tileCls D L k := by
  unfold tileCls
  rw [QuotientAddGroup.eq]
  have h0 := hL k 0
  have h1 := hL k 1
  have h2 := hL k 2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (1 : Fin 3) + 1 = 2 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl] at h0 h1 h2
  fin_cases m
  · simp
  · have := neg_mem h0
    simpa [neg_sub, sub_eq_neg_add] using this
  · have := h2
    simpa [sub_eq_neg_add] using this

theorem cross_perp_pos {d : Plane} (hd : d ≠ 0) :
    0 < cross d (EuclideanSpace.single 0 (-(d 1)) + EuclideanSpace.single 1 (d 0)) := by
  have hval : cross d (EuclideanSpace.single 0 (-(d 1)) + EuclideanSpace.single 1 (d 0))
      = d 0 * d 0 + d 1 * d 1 := by
    simp [cross]
  rw [hval]
  by_contra hle
  push Not at hle
  have h0 : d 0 = 0 := by nlinarith [mul_self_nonneg (d 0), mul_self_nonneg (d 1)]
  have h1 : d 1 = 0 := by nlinarith [mul_self_nonneg (d 0), mul_self_nonneg (d 1)]
  apply hd
  ext i
  fin_cases i
  · simpa using h0
  · simpa using h1

theorem shared_coords (D : Dissection N) {i j : Fin N} (hij : i ≠ j) {x : Plane}
    (hxi : x ∈ (D.tile i).carrier) (hxj : x ∈ (D.tile j).carrier) (hxv : x ∉ D.vertexSet) :
    ∃ m m', (D.tile i).basis.coord m x = 0 ∧ (∀ l, l ≠ m → 0 < (D.tile i).basis.coord l x) ∧
      (D.tile j).basis.coord m' x = 0 ∧ (∀ l, l ≠ m' → 0 < (D.tile j).basis.coord l x) := by
  have hnv := D.notMem_vertexSet hxv
  rcases A1Dir.pt_cases _ hxi (hnv i) with hp | ⟨m, hm, ho⟩
  · exact (A1Dir.interior_meets D hij (A1Dir.mem_interior_of_pos _ hp) hxj).elim
  rcases A1Dir.pt_cases _ hxj (hnv j) with hp' | ⟨m', hm', ho'⟩
  · exact (A1Dir.interior_meets D hij.symm (A1Dir.mem_interior_of_pos _ hp') hxi).elim
  exact ⟨m, m', hm, ho, hm', ho'⟩

theorem shared_interior (D : Dissection N) {i j : Fin N} (hij : i ≠ j) {x : Plane}
    (hxi : x ∈ (D.tile i).carrier) (hxj : x ∈ (D.tile j).carrier) (hxv : x ∉ D.vertexSet) :
    x ∈ interior D.target.carrier := by
  by_contra hx
  have hnv := D.notMem_vertexSet hxv
  obtain ⟨m, m', hm, ho, hm', ho'⟩ := shared_coords D hij hxi hxj hxv
  have hxe : x ∈ D.eSet (i, m + 1) := (D.tile i).mem_edge_of_coord_zero hm ho
  rcases D.edge_interior_or_side (i, m + 1) hxe (hnv i _) (hnv i _) with h | ⟨j', hj'⟩
  · exact hx h
  set g := D.target.basis.coord (j' + 2) with hgdef
  have hg0 : g x = 0 := D.target.coord_eq_zero_of_mem_edge j' (hj' hxe)
  set w := (D.tile i).leftDir (m + 1) with hw
  have hw0 : w ≠ 0 := (D.tile i).leftDir_ne_zero _
  set v : Plane := EuclideanSpace.single 0 (-(w 1)) + EuclideanSpace.single 1 (w 0) with hv
  have hv1 : 0 < cross w v := cross_perp_pos hw0
  obtain ⟨c, hc, hcw⟩ := D.leftDir_antiparallel hij hm ho hm' ho'
  have hv2 : 0 < cross ((D.tile j).leftDir (m' + 1)) (-v) := by
    rw [hcw, ← hw]
    have : cross (c • w) (-v) = -c * cross w v := by
      simp only [cross, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
      ring
    rw [this]
    exact mul_pos (neg_pos.mpr hc) hv1
  obtain ⟨ε₁, hε₁, h₁⟩ := (D.tile i).mem_interior_of_cross_pos hm ho hv1
  obtain ⟨ε₂, hε₂, h₂⟩ := (D.tile j).mem_interior_of_cross_pos hm' ho' hv2
  set ε := min ε₁ ε₂ / 2 with hε
  have hεpos : 0 < ε := by positivity
  have hε1 : ε < ε₁ := by have := min_le_left ε₁ ε₂; linarith
  have hε2 : ε < ε₂ := by have := min_le_right ε₁ ε₂; linarith
  have hy1 := interior_mono (tile_subset_target D i) (h₁ ε hεpos hε1)
  have hy2 := interior_mono (tile_subset_target D j) (h₂ ε hεpos hε2)
  have hp1 := D.target.interior_coord_pos hy1 (j' + 2)
  have hp2 := D.target.interior_coord_pos hy2 (j' + 2)
  have hg : ∀ u : Plane, g (x + u) = g.linear u + g x := fun u => by
    rw [add_comm x u, ← vadd_eq_add, AffineMap.map_vadd, vadd_eq_add]
  rw [← hgdef, hg] at hp1 hp2
  have hsum : g.linear (ε • v) + g.linear (ε • -v) = 0 := by
    rw [smul_neg, map_neg, add_neg_cancel]
  linarith

section Line

variable (x w : Plane)

noncomputable def ell : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap x (x + w)

theorem ell_apply (t : ℝ) : ell x w t = x + t • w := by
  simp [ell, AffineMap.lineMap_apply, add_comm]

variable {x w}

theorem ell_injective (hw : w ≠ 0) : Function.Injective (ell x w) := by
  intro s t h
  rw [ell_apply, ell_apply] at h
  have h2 : (s - t) • w = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr (add_left_cancel h)
  rcases smul_eq_zero.mp h2 with h3 | h3
  · linarith [sub_eq_zero.mp h3]
  · exact absurd h3 hw

theorem f_ell (t : ℝ) : crossL w (ell x w t) = crossL w x := by
  rw [ell_apply, map_add, map_smul, crossL_apply w w, cross_self, smul_zero, add_zero]

theorem exists_param (hw : w ≠ 0) {y : Plane} (hy : crossL w y = crossL w x) :
    ∃ t, ell x w t = y := by
  have h0 : cross w (y - x) = 0 := by
    rw [cross_sub_right]
    simpa [crossL_apply] using sub_eq_zero.mpr hy
  obtain ⟨τ, hτ⟩ := parallel_of_cross_eq_zero hw h0
  exact ⟨τ, by rw [ell_apply, ← hτ]; abel⟩

variable (x w)

noncomputable def par (y : Plane) : ℝ :=
  if h : ∃ t, ell x w t = y then h.choose else 0

variable {x w}

theorem ell_par (hw : w ≠ 0) {y : Plane} (hy : crossL w y = crossL w x) :
    ell x w (par x w y) = y := by
  have h := exists_param hw hy
  unfold par
  rw [dif_pos h]
  exact h.choose_spec

variable (x w)

noncomputable def aP (D : Dissection N) (e : Fin N × Fin 3) : ℝ :=
  min (par x w ((D.tile e.1).pts e.2)) (par x w ((D.tile e.1).pts (e.2 + 1)))

noncomputable def bP (D : Dissection N) (e : Fin N × Fin 3) : ℝ :=
  max (par x w ((D.tile e.1).pts e.2)) (par x w ((D.tile e.1).pts (e.2 + 1)))

variable {x w}

theorem edge_param (hw : w ≠ 0) (D : Dissection N) {e : Fin N × Fin 3}
    (h1 : crossL w ((D.tile e.1).pts e.2) = crossL w x)
    (h2 : crossL w ((D.tile e.1).pts (e.2 + 1)) = crossL w x) (t : ℝ) :
    ell x w t ∈ (D.tile e.1).edge e.2 ↔ t ∈ Icc (aP x w D e) (bP x w D e) := by
  have hseg : (D.tile e.1).edge e.2 = ell x w '' segment ℝ (par x w ((D.tile e.1).pts e.2))
      (par x w ((D.tile e.1).pts (e.2 + 1))) := by
    rw [image_segment, ell_par hw h1, ell_par hw h2]
    rfl
  rw [hseg, (ell_injective hw).mem_set_image, segment_eq_uIcc, aP, bP]
  rcases le_total (par x w ((D.tile e.1).pts e.2)) (par x w ((D.tile e.1).pts (e.2 + 1))) with h | h
  · rw [uIcc_of_le h, min_eq_left h, max_eq_right h]
  · rw [uIcc_of_ge h, min_eq_right h, max_eq_left h]

theorem aP_lt_bP (hw : w ≠ 0) (D : Dissection N) {e : Fin N × Fin 3}
    (h1 : crossL w ((D.tile e.1).pts e.2) = crossL w x)
    (h2 : crossL w ((D.tile e.1).pts (e.2 + 1)) = crossL w x) :
    aP x w D e < bP x w D e := by
  have hsucc : ∀ l : Fin 3, l ≠ l + 1 := by decide
  have hne : par x w ((D.tile e.1).pts e.2) ≠ par x w ((D.tile e.1).pts (e.2 + 1)) := by
    intro h
    have := congrArg (ell x w) h
    rw [ell_par hw h1, ell_par hw h2] at this
    exact hsucc e.2 ((D.tile e.1).indep.injective this)
  exact min_lt_max.mpr hne

theorem cls_aP (hw : w ≠ 0) (D : Dissection N) (L : AddSubgroup Plane)
    (hL : ∀ k (m : Fin 3), (D.tile k).pts (m + 1) - (D.tile k).pts m ∈ L) {e : Fin N × Fin 3}
    (h1 : crossL w ((D.tile e.1).pts e.2) = crossL w x)
    (h2 : crossL w ((D.tile e.1).pts (e.2 + 1)) = crossL w x) :
    ((ell x w (aP x w D e) : Plane) : Plane ⧸ L) = tileCls D L e.1 := by
  unfold aP
  rcases min_choice (par x w ((D.tile e.1).pts e.2)) (par x w ((D.tile e.1).pts (e.2 + 1)))
    with h | h <;> rw [h]
  · rw [ell_par hw h1, vertex_cls D L hL]
  · rw [ell_par hw h2, vertex_cls D L hL]

theorem cls_bP (hw : w ≠ 0) (D : Dissection N) (L : AddSubgroup Plane)
    (hL : ∀ k (m : Fin 3), (D.tile k).pts (m + 1) - (D.tile k).pts m ∈ L) {e : Fin N × Fin 3}
    (h1 : crossL w ((D.tile e.1).pts e.2) = crossL w x)
    (h2 : crossL w ((D.tile e.1).pts (e.2 + 1)) = crossL w x) :
    ((ell x w (bP x w D e) : Plane) : Plane ⧸ L) = tileCls D L e.1 := by
  unfold bP
  rcases max_choice (par x w ((D.tile e.1).pts e.2)) (par x w ((D.tile e.1).pts (e.2 + 1)))
    with h | h <;> rw [h]
  · rw [ell_par hw h1, vertex_cls D L hL]
  · rw [ell_par hw h2, vertex_cls D L hL]

theorem isChain_lineChain (hw : w ≠ 0) (D : Dissection N) (L : AddSubgroup Plane)
    (hL : ∀ k (m : Fin 3), (D.tile k).pts (m + 1) - (D.tile k).pts m ∈ L)
    (g : Plane →ₗ[ℝ] ℝ) (d : ℝ) (hg : g ≠ 0)
    (hon : ∀ e ∈ D.lineChain g d, crossL w ((D.tile e.1).pts e.2) = crossL w x ∧
      crossL w ((D.tile e.1).pts (e.2 + 1)) = crossL w x) :
    IsChain (D.lineChain g d) (aP x w D) (bP x w D)
      (fun t => ((ell x w t : Plane) : Plane ⧸ L)) where
  lt e he := aP_lt_bP hw D (hon e he).1 (hon e he).2
  disj e he e' he' hne := by
    have hle : ∀ {e}, e ∈ D.lineChain g d → ∀ y ∈ (D.tile e.1).carrier, g y ≤ d := fun he =>
      Tri.carrier_subset_halfplane _ g d (Dissection.mem_lineChain.mp he).2.2
    have hsub := D.sameside_edges_subsingleton g d hg hne (hle he) (hle he')
      (D.lineChain_edge_subset he) (D.lineChain_edge_subset he')
    intro s hs t ht
    have hs1 := (edge_param hw D (hon e he).1 (hon e he).2 s).mpr hs.1
    have hs2 := (edge_param hw D (hon e' he').1 (hon e' he').2 s).mpr hs.2
    have ht1 := (edge_param hw D (hon e he).1 (hon e he).2 t).mpr ht.1
    have ht2 := (edge_param hw D (hon e' he').1 (hon e' he').2 t).mpr ht.2
    exact ell_injective hw (hsub ⟨hs1, hs2⟩ ⟨ht1, ht2⟩)
  cls e he := by
    rw [cls_aP hw D L hL (hon e he).1 (hon e he).2, cls_bP hw D L hL (hon e he).1 (hon e he).2]

theorem transfer (hw : w ≠ 0) (D : Dissection N) (hx : x ∈ interior D.target.carrier)
    (g : Plane →ₗ[ℝ] ℝ) (d : ℝ)
    (hon : ∀ e ∈ D.lineChain g d, crossL w ((D.tile e.1).pts e.2) = crossL w x ∧
      crossL w ((D.tile e.1).pts (e.2 + 1)) = crossL w x)
    (g' : Plane →ₗ[ℝ] ℝ) (d' : ℝ) (hg' : g' ≠ 0)
    (hon' : ∀ e ∈ D.lineChain g' d', crossL w ((D.tile e.1).pts e.2) = crossL w x ∧
      crossL w ((D.tile e.1).pts (e.2 + 1)) = crossL w x)
    (hline : ∀ t, g' (ell x w t) = d') {p : ℝ} (hp : p < 0)
    (hcov : Icc p 0 ⊆ chainUnion (D.lineChain g d) (aP x w D) (bP x w D)) :
    Icc p 0 ⊆ chainUnion (D.lineChain g' d') (aP x w D) (bP x w D) := by
  have hmem : ∀ t ∈ Icc p 0, ∃ e ∈ D.lineChain g d, ell x w t ∈ (D.tile e.1).edge e.2 := by
    intro t ht
    obtain ⟨e, he, hte⟩ := mem_iUnion₂.mp (hcov ht)
    exact ⟨e, he, (edge_param hw D (hon e he).1 (hon e he).2 t).mpr hte⟩
  have hx0 : ell x w 0 = x := by rw [ell_apply, zero_smul, add_zero]
  have hne : ell x w p ≠ ell x w 0 := fun h => hp.ne (ell_injective hw h)
  have hseg : segment ℝ (ell x w p) (ell x w 0) = ell x w '' Icc p 0 := by
    rw [← image_segment, segment_eq_Icc hp.le]
  have hoseg : openSegment ℝ (ell x w p) (ell x w 0) = ell x w '' Ioo p 0 := by
    rw [← image_openSegment, openSegment_eq_Ioo hp]
  have hS : segment ℝ (ell x w p) (ell x w 0) ⊆ {y | g' y = d'} := by
    rw [hseg]
    rintro _ ⟨t, -, rfl⟩
    exact hline t
  have hpT : ell x w p ∈ D.target.carrier := by
    obtain ⟨e, -, he⟩ := hmem p ⟨le_rfl, hp.le⟩
    exact tile_subset_target D e.1 ((D.tile e.1).edge_subset_carrier e.2 he)
  have hint : openSegment ℝ (ell x w p) (ell x w 0) ⊆ interior D.target.carrier := by
    rw [hx0]
    exact D.target.convex.openSegment_closure_interior_subset_interior (subset_closure hpT) hx
  have hwall : ∀ y ∈ openSegment ℝ (ell x w p) (ell x w 0), ∀ i,
      y ∉ interior (D.tile i).carrier := by
    rw [hoseg]
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨e, -, he⟩ := hmem t (Ioo_subset_Icc_self ht)
    exact D.edge_point_not_interior he
  set Z : Set ℝ := ell x w ⁻¹' D.vertexSet with hZ
  have hZfin : Z.Finite := D.vertexSet_finite.preimage (ell_injective hw).injOn
  have hgood : Ioo p 0 ∩ Zᶜ ⊆ chainUnion (D.lineChain g' d') (aP x w D) (bP x w D) := by
    rintro t ⟨ht, htZ⟩
    have hy : ell x w t ∈ openSegment ℝ (ell x w p) (ell x w 0) := by
      rw [hoseg]; exact ⟨t, ht, rfl⟩
    obtain ⟨e, he, hte⟩ := D.wall_cover g' d' hg' hne hS hint hwall hy htZ
    exact mem_biUnion he ((edge_param hw D (hon' e he).1 (hon' e he).2 t).mp hte)
  have hdense : Dense Zᶜ := hZfin.countable.dense_compl ℝ
  calc Icc p 0 = closure (Ioo p 0) := (closure_Ioo hp.ne).symm
    _ ⊆ closure (closure (Ioo p 0 ∩ Zᶜ)) :=
        closure_mono (hdense.open_subset_closure_inter isOpen_Ioo)
    _ = closure (Ioo p 0 ∩ Zᶜ) := closure_closure
    _ ⊆ _ := closure_minimal hgood (isClosed_chainUnion _ _ _)

end Line

theorem mem_side_chains (D : Dissection N) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (k : Fin N) (m : Fin 3)
    (h1 : f ((D.tile k).pts (m + 1)) = c) (h2 : f ((D.tile k).pts (m + 2)) = c)
    (h3 : f ((D.tile k).pts m) ≠ c) :
    (k, m + 1) ∈ D.lineChain f c ∨ (k, m + 1) ∈ D.lineChain (-f) (-c) := by
  have hidx : m + 1 + 1 = m + 2 := by fin_cases m <;> rfl
  have hall : ∀ l : Fin 3, l = m ∨ l = m + 1 ∨ l = m + 2 := by
    have : ∀ u v : Fin 3, v = u ∨ v = u + 1 ∨ v = u + 2 := by decide
    exact fun l => this m l
  rcases lt_or_gt_of_ne h3 with hlt | hgt
  · left
    refine Dissection.mem_lineChain.mpr ⟨h1, by simpa [hidx] using h2, fun l => ?_⟩
    rcases hall l with rfl | rfl | rfl
    · exact hlt.le
    · exact h1.le
    · exact h2.le
  · right
    refine Dissection.mem_lineChain.mpr ⟨by simp [h1], by simp [hidx, h2], fun l => ?_⟩
    simp only [LinearMap.neg_apply, neg_le_neg_iff]
    rcases hall l with rfl | rfl | rfl
    · exact hgt.le
    · exact h1.ge
    · exact h2.ge

theorem shared_cls (D : Dissection N) (L : AddSubgroup Plane)
    (hL : ∀ k (m : Fin 3), (D.tile k).pts (m + 1) - (D.tile k).pts m ∈ L)
    {i j : Fin N} (hij : i ≠ j) {x : Plane}
    (hxi : x ∈ (D.tile i).carrier) (hxj : x ∈ (D.tile j).carrier) (hxv : x ∉ D.vertexSet) :
    tileCls D L i = tileCls D L j := by
  obtain ⟨m, m', hm, ho, hm', ho'⟩ := shared_coords D hij hxi hxj hxv
  have hx := shared_interior D hij hxi hxj hxv
  set w := (D.tile i).leftDir (m + 1) with hwdef
  have hw : w ≠ 0 := (D.tile i).leftDir_ne_zero _
  set f := crossL w with hfdef
  have hf : f ≠ 0 := crossL_ne_zero hw
  have hfw : f w = 0 := by rw [hfdef, crossL_apply, cross_self]
  
  obtain ⟨hi1, hi2, hi3⟩ := (D.tile i).edge_on_line f (f x) hf hm ho rfl hw hfw
    (by rw [← hwdef, cross_self])
  obtain ⟨c, -, hcw⟩ := D.leftDir_antiparallel hij hm ho hm' ho'
  obtain ⟨hj1, hj2, hj3⟩ := (D.tile j).edge_on_line f (f x) hf hm' ho' rfl hw hfw
    (by rw [hcw, ← hwdef, cross_smul_left, cross_self, mul_zero])
  set S := D.lineChain f (f x)
  set T := D.lineChain (-f) (-(f x))
  have honS : ∀ e ∈ S, f ((D.tile e.1).pts e.2) = f x ∧ f ((D.tile e.1).pts (e.2 + 1)) = f x :=
    fun e he => ⟨(Dissection.mem_lineChain.mp he).1, (Dissection.mem_lineChain.mp he).2.1⟩
  have honT : ∀ e ∈ T, f ((D.tile e.1).pts e.2) = f x ∧ f ((D.tile e.1).pts (e.2 + 1)) = f x := by
    intro e he
    obtain ⟨h1, h2, -⟩ := Dissection.mem_lineChain.mp he
    simp only [LinearMap.neg_apply, neg_inj] at h1 h2
    exact ⟨h1, h2⟩
  have hSc := isChain_lineChain hw D L hL f (f x) hf honS
  have hTc := isChain_lineChain hw D L hL (-f) (-(f x)) (neg_ne_zero.mpr hf) honT
  have hlineS : ∀ t, f (ell x w t) = f x := f_ell
  have hlineT : ∀ t, (-f) (ell x w t) = -(f x) := fun t => by
    rw [LinearMap.neg_apply, f_ell]
  have htr₁ := fun p (hp : p < 0) =>
    transfer hw D hx f (f x) honS (-f) (-(f x)) (neg_ne_zero.mpr hf) honT hlineT hp
  have htr₂ := fun p (hp : p < 0) =>
    transfer hw D hx (-f) (-(f x)) honT f (f x) hf honS hlineS hp
  have hidx : ∀ m : Fin 3, m + 1 + 1 = m + 2 := by decide
  have hx0 : ell x w 0 = x := by rw [ell_apply, zero_smul, add_zero]
  have hmemi : (0 : ℝ) ∈ Icc (aP x w D (i, m + 1)) (bP x w D (i, m + 1)) := by
    refine (edge_param hw D hi1 (by simpa [hidx, hfdef, crossL_apply] using hi2) 0).mp ?_
    rw [hx0]
    exact (D.tile i).mem_edge_of_coord_zero hm ho
  have hmemj : (0 : ℝ) ∈ Icc (aP x w D (j, m' + 1)) (bP x w D (j, m' + 1)) := by
    refine (edge_param hw D hj1 (by simpa [hidx, hfdef, crossL_apply] using hj2) 0).mp ?_
    rw [hx0]
    exact (D.tile j).mem_edge_of_coord_zero hm' ho'
  have hkey := class_eq hSc hTc htr₁ htr₂ (mem_side_chains D f (f x) i m hi1 hi2 hi3)
    (mem_side_chains D f (f x) j m' hj1 hj2 hj3) hmemi hmemj
  rw [cls_aP hw D L hL hi1 (by simpa [hidx, hfdef, crossL_apply] using hi2),
    cls_aP hw D L hL hj1 (by simpa [hidx, hfdef, crossL_apply] using hj2)] at hkey
  exact hkey

end Erdos634.Geometry.A1Pos
end PackMod_48_02

section PackMod_48_03
namespace Erdos634.Draft.RowWallReal

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.HalfTurnR3R4
open Erdos634.Draft.HalfTurnR3R4Glue Erdos634.Draft.CornerAdjacency
open Erdos634.Draft.HalfTurnR3R4Order Erdos634.Draft.MirrorStripR2Real
open Erdos634.Draft.HalfTurnR4Real

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ}

structure LFrame (F : HFrame D e f α β γ) : Prop where
  FC : ApexPlacement.FrameCoords F
  hlegnob : ∀ (i : Fin N) (m : Fin 3) (s t : ℝ), (D.tile i).pts m = F.A + s • F.uL →
    (D.tile i).pts (m + 1) = F.A + t • F.uL →
    dist ((D.tile i).pts m) ((D.tile i).pts (m + 1)) ≠ (f : ℝ) ^ 2 - (e : ℝ) ^ 2

def w (F : HFrame D e f α β γ) : Plane := F.P - F.A

noncomputable def v (F : HFrame D e f α β γ) : Plane := ((f : ℝ) ^ 2) • F.uL

noncomputable def vec (F : HFrame D e f α β γ) (p q : ℝ) : Plane := p • w F + q • v F

noncomputable def Lam (F : HFrame D e f α β γ) (x y : ℝ) : Plane := F.A + vec F x y

variable (F : HFrame D e f α β γ)

theorem Lam_sub (x y x' y' : ℝ) : Lam F x y - Lam F x' y' = vec F (x - x') (y - y') := by
  simp only [Lam, vec]; module

theorem Lam_add (x y p q : ℝ) : Lam F x y + vec F p q = Lam F (x + p) (y + q) := by
  simp only [Lam, vec]; module

theorem vec_smul (S p q : ℝ) : S • vec F p q = vec F (S * p) (S * q) := by
  simp only [vec]; module

theorem vec_neg (p q : ℝ) : - vec F p q = vec F (-p) (-q) := by
  simp only [vec]; module

theorem vec_zero : vec F 0 0 = 0 := by simp [vec]

theorem Lam_zero_zero : Lam F 0 0 = F.A := by simp [Lam, vec]

theorem kappa_ne (FC : ApexPlacement.FrameCoords F) : cross (w F) F.uL ≠ 0 :=
  Level2LemmaGReal.cross_w_uL F FC

include F in
theorem cf_pos : (0 : ℝ) < (f : ℝ) ^ 2 := by
  have : (0 : ℝ) < f := by exact_mod_cast (show 0 < f by have := F.hef; omega)
  positivity

include F in
theorem f_pos' : (0 : ℝ) < f := by exact_mod_cast (show 0 < f by have := F.hef; omega)

theorem cross_vec (p q r s : ℝ) :
    cross (vec F p q) (vec F r s) = (p * s - q * r) * ((f : ℝ) ^ 2 * cross (w F) F.uL) := by
  simp only [vec, v, NearBaseVertex.cross_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

theorem vec_inj (FC : ApexPlacement.FrameCoords F) {p q r s : ℝ}
    (h : vec F p q = vec F r s) : p = r ∧ q = s := by
  have hk := kappa_ne F FC
  have hc := (cf_pos F).ne'
  have h1 := congrArg (fun x => cross x (vec F 0 1)) h
  have h2 := congrArg (fun x => cross (vec F 1 0) x) h
  simp only [cross_vec] at h1 h2
  constructor
  · have : (p - r) * ((f : ℝ) ^ 2 * cross (w F) F.uL) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h (mul_ne_zero hc hk)
  · have : (q - s) * ((f : ℝ) ^ 2 * cross (w F) F.uL) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h (mul_ne_zero hc hk)

theorem Lam_inj (FC : ApexPlacement.FrameCoords F) {x y x' y' : ℝ}
    (h : Lam F x y = Lam F x' y') : x = x' ∧ y = y' :=
  vec_inj F FC (add_left_cancel h)

theorem Lam_ne (FC : ApexPlacement.FrameCoords F) {x y x' y' : ℝ} (h : x ≠ x' ∨ y ≠ y') :
    Lam F x y ≠ Lam F x' y' := by
  intro h'
  obtain ⟨h1, h2⟩ := Lam_inj F FC h'
  rcases h with h | h
  · exact h h1
  · exact h h2

theorem norm_w : ‖w F‖ = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
  rw [w, ← dist_eq_norm, dist_comm]; exact F.hAP

theorem norm_v : ‖v F‖ = (f : ℝ) ^ 2 := by
  rw [v, norm_smul, F.huL, mul_one, Real.norm_of_nonneg (cf_pos F).le]

theorem norm_vw : ‖v F - w F‖ = (e : ℝ) * f := by
  have : v F - w F = (F.A + ((f : ℝ) ^ 2) • F.uL) - F.P := by rw [v, w]; abel
  rw [this, ← dist_eq_norm, dist_comm]; exact F.hPJ1

theorem inner_wv : 2 * inner ℝ (w F) (v F)
    = ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) ^ 2 + ((f : ℝ) ^ 2) ^ 2 - ((e : ℝ) * f) ^ 2 := by
  have h := norm_sub_sq_real (v F) (w F)
  rw [norm_vw, norm_v, norm_w, real_inner_comm] at h
  linarith

theorem norm_vec_sq (p q : ℝ) : ‖vec F p q‖ ^ 2 = p ^ 2 * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) ^ 2
    + q ^ 2 * ((f : ℝ) ^ 2) ^ 2
    + p * q * (((f : ℝ) ^ 2 - (e : ℝ) ^ 2) ^ 2 + ((f : ℝ) ^ 2) ^ 2 - ((e : ℝ) * f) ^ 2) := by
  have h := inner_wv F
  rw [vec, norm_add_sq_real, norm_smul, norm_smul, norm_w, norm_v, real_inner_smul_left,
    real_inner_smul_right, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  linear_combination p * q * h

theorem norm_of_sq {x L : ℝ} (hL : 0 ≤ L) (h : x ^ 2 = L ^ 2) (hx : 0 ≤ x) : x = L :=
  (pow_left_inj₀ hx hL two_ne_zero).mp h

theorem norm_vec_10 : ‖vec F 1 0‖ = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
  simp [vec, norm_w]

theorem norm_vec_01 : ‖vec F 0 1‖ = (f : ℝ) ^ 2 := by
  simp [vec, norm_v]

theorem norm_vec_m11 : ‖vec F (-1) 1‖ = (e : ℝ) * f := by
  have : vec F (-1) 1 = v F - w F := by simp only [vec]; module
  rw [this, norm_vw]

theorem norm_vec_swap :
    ‖vec F ((f : ℝ) ^ 2 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) (-(((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2))‖
      = (e : ℝ) * f := by
  have heR : (2 : ℝ) ≤ e := by exact_mod_cast F.he
  have hefR : (e : ℝ) + 2 ≤ f := by exact_mod_cast F.hef
  have hb0 : (0 : ℝ) < (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by nlinarith
  have hc0 := cf_pos F
  have hf0 : (f : ℝ) ≠ 0 := (f_pos' F).ne'
  apply norm_of_sq (by positivity) _ (norm_nonneg _)
  rw [norm_vec_sq]
  have h1 : ((f : ℝ) ^ 2 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) ^ 2 * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) ^ 2
      = ((f : ℝ) ^ 2) ^ 2 := by field_simp
  have h2 : (-(((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2)) ^ 2 * ((f : ℝ) ^ 2) ^ 2
      = ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) ^ 2 := by field_simp
  have h3 : (f : ℝ) ^ 2 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) * (-(((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2))
      = -1 := by field_simp
  rw [h1, h2, h3]; ring

noncomputable def col (F : HFrame D e f α β γ) : Plane →ₗ[ℝ] ℝ :=
  (1 / cross (w F) F.uL) • (-(crossL F.uL))

noncomputable def rho (F : HFrame D e f α β γ) : Plane →ₗ[ℝ] ℝ :=
  (1 / ((f : ℝ) ^ 2 * cross (w F) F.uL)) • crossL (w F)

noncomputable def lev (F : HFrame D e f α β γ) : Plane →ₗ[ℝ] ℝ := col F + rho F

theorem col_vec (FC : ApexPlacement.FrameCoords F) (p q : ℝ) : col F (vec F p q) = p := by
  have hk := kappa_ne F FC
  simp only [col, vec, v, LinearMap.smul_apply, LinearMap.neg_apply, crossL_apply, smul_eq_mul]
  rw [cross_add_right, cross_smul_right, cross_smul_right, cross_smul_right, cross_self',
    cross_anti (w F) F.uL]
  field_simp
  ring

theorem rho_vec (FC : ApexPlacement.FrameCoords F) (p q : ℝ) : rho F (vec F p q) = q := by
  have hk := kappa_ne F FC
  have hc := (cf_pos F).ne'
  have hf0 : (f : ℝ) ≠ 0 := (f_pos' F).ne'
  simp only [rho, vec, v, LinearMap.smul_apply, crossL_apply, smul_eq_mul]
  rw [cross_add_right, cross_smul_right, cross_smul_right, cross_smul_right, cross_self']
  field_simp
  ring

theorem lev_vec (FC : ApexPlacement.FrameCoords F) (p q : ℝ) : lev F (vec F p q) = p + q := by
  simp only [lev, LinearMap.add_apply, col_vec F FC, rho_vec F FC]

theorem col_Lam (FC : ApexPlacement.FrameCoords F) (x y : ℝ) :
    col F (Lam F x y) = col F F.A + x := by
  rw [Lam, map_add, col_vec F FC]

theorem lev_Lam (FC : ApexPlacement.FrameCoords F) (x y : ℝ) :
    lev F (Lam F x y) = lev F F.A + (x + y) := by
  rw [Lam, map_add, lev_vec F FC]

theorem col_ne (FC : ApexPlacement.FrameCoords F) : col F ≠ 0 := by
  intro h; have := col_vec F FC 1 0; rw [h, LinearMap.zero_apply] at this; exact zero_ne_one this

theorem lev_ne (FC : ApexPlacement.FrameCoords F) : lev F ≠ 0 := by
  intro h; have := lev_vec F FC 1 0; rw [h, LinearMap.zero_apply] at this; norm_num at this

theorem cone_form (FC : ApexPlacement.FrameCoords F) :
    ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t = 1 / (f : ℝ) ∧ ∀ x y : ℝ, Lam F x y = F.A +
      ((x * s + y * (1 / (f : ℝ))) • ((F.A + ((f : ℝ) ^ 3) • F.uL) - F.A) + (x * t) • (F.R - F.A)) := by
  obtain ⟨s, t, hs, ht, hP, -, hst⟩ := FC.hP
  have hf : (f : ℝ) ≠ 0 := (f_pos' F).ne'
  refine ⟨s, t, hs, ht, hst, fun x y => ?_⟩
  have hv : ((f : ℝ) ^ 2) • F.uL = (1 / (f : ℝ)) • (((f : ℝ) ^ 3) • F.uL) := by
    rw [smul_smul]; congr 1; field_simp
  simp only [Lam, vec, w, v]
  rw [hP, hv, add_sub_cancel_left]
  module

theorem cone_mem {σ τ : ℝ} (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (h1 : σ + τ ≤ 1) :
    F.A + (σ • ((F.A + ((f : ℝ) ^ 3) • F.uL) - F.A) + τ • (F.R - F.A)) ∈ D.target.carrier := by
  set Q := F.A + ((f : ℝ) ^ 3) • F.uL
  have hA : F.A ∈ D.target.carrier := by apply subset_convexHull ℝ _; rw [F.htarget]; simp
  have hQ : Q ∈ D.target.carrier := by apply subset_convexHull ℝ _; rw [F.htarget]; simp [Q]
  have hR : F.R ∈ D.target.carrier := by apply subset_convexHull ℝ _; rw [F.htarget]; simp
  rcases (add_nonneg hσ hτ).lt_or_eq with hs | hs
  · set s := σ + τ with hsdef
    have hB := D.target.convex.add_smul_sub_mem hQ hR (t := τ / s)
      ⟨div_nonneg hτ hs.le, (div_le_one hs).mpr (by linarith)⟩
    have hC := D.target.convex.add_smul_sub_mem hA hB (t := s) ⟨hs.le, h1⟩
    convert hC using 1
    rw [show Q + (τ / s) • (F.R - Q) - F.A = (Q - F.A) + (τ / s) • (F.R - Q) by abel, smul_add,
      smul_smul, mul_div_cancel₀ _ hs.ne']
    have : σ = s - τ := by rw [hsdef]; ring
    rw [this]; module
  · have hσ0 : σ = 0 := by linarith
    have hτ0 : τ = 0 := by linarith
    rw [hσ0, hτ0]; simpa using hA

theorem Lam_interior (FC : ApexPlacement.FrameCoords F) {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y)
    (hxy : x + y < f) : Lam F x y ∈ interior D.target.carrier := by
  obtain ⟨s, t, hs, ht, hst, hL⟩ := cone_form F FC
  have hf := f_pos' F
  rw [hL x y]
  have h := FC.hcone.inter (x * s + y * (1 / (f : ℝ))) (x * t) 1 (by positivity) (by positivity)
    one_pos (by
      rw [one_mul, show x * s + y * (1 / (f : ℝ)) + x * t = x * (s + t) + y * (1 / f) by ring, hst,
        show x * (1 / (f : ℝ)) + y * (1 / f) = (x + y) / f by ring, div_lt_one hf]
      exact hxy)
  rwa [one_smul] at h

theorem Lam_out (FC : ApexPlacement.FrameCoords F) {x y : ℝ} (hxy : (f : ℝ) < x + y) :
    Lam F x y ∉ D.target.carrier := by
  obtain ⟨s, t, hs, ht, hst, hL⟩ := cone_form F FC
  have hf := f_pos' F
  rw [hL x y, show F.A + ((f : ℝ) ^ 3) • F.uL - F.A = ((f : ℝ) ^ 3) • F.uL by abel]
  apply FC.hout
  rw [show x * s + y * (1 / (f : ℝ)) + x * t = x * (s + t) + y * (1 / f) by ring, hst,
    show x * (1 / (f : ℝ)) + y * (1 / f) = (x + y) / f by ring, lt_div_iff₀ hf, one_mul]
  exact hxy

theorem Lam_neg (FC : ApexPlacement.FrameCoords F) {x : ℝ} (hx : x < 0) (y : ℝ) :
    Lam F x y ∉ D.target.carrier := by
  obtain ⟨s, t, hs, ht, hst, hL⟩ := cone_form F FC
  intro hmem
  rw [hL x y] at hmem
  have hmem' : F.A + (1 : ℝ) • ((x * s + y * (1 / (f : ℝ))) • ((F.A + ((f : ℝ) ^ 3) • F.uL) - F.A)
      + (x * t) • (F.R - F.A)) ∈ D.target.carrier := by rwa [one_smul]
  obtain ⟨s', t', hs', ht', hD⟩ := FC.hcone.cone _ 1 one_pos hmem'
  have hdet := FC.hcone.det
  have := congrArg (cross ((F.A + ((f : ℝ) ^ 3) • F.uL) - F.A)) hD
  simp only [cross_add_right, cross_smul_right, cross_self', mul_zero, zero_add] at this
  have ht'' : x * t = t' := by
    have h' : (x * t - t') * cross (F.A + ((f : ℝ) ^ 3) • F.uL - F.A) (F.R - F.A) = 0 := by
      linear_combination this
    rcases mul_eq_zero.mp h' with h | h
    · linarith
    · exact absurd h hdet
  have : x * t < 0 := mul_neg_of_neg_of_pos hx ht
  linarith

theorem Lam_mem (FC : ApexPlacement.FrameCoords F) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxy : x + y ≤ f) : Lam F x y ∈ D.target.carrier := by
  obtain ⟨s, t, hs, ht, hst, hL⟩ := cone_form F FC
  have hf := f_pos' F
  rw [hL x y]
  apply cone_mem F (by positivity) (by positivity)
  rw [show x * s + y * (1 / (f : ℝ)) + x * t = x * (s + t) + y * (1 / f) by ring, hst,
    show x * (1 / (f : ℝ)) + y * (1 / f) = (x + y) / f by ring, div_le_one hf]
  exact hxy

theorem leg_frontier (FC : ApexPlacement.FrameCoords F) {y : ℝ} (hy : 0 ≤ y) (hyf : y ≤ f) :
    Lam F 0 y ∈ frontier D.target.carrier := by
  refine ⟨subset_closure (Lam_mem F FC le_rfl hy (by linarith)), fun hint => ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
  have hw0 : 0 < ‖vec F 1 0‖ := by
    rw [norm_vec_10]
    have heR : (2 : ℝ) ≤ e := by exact_mod_cast F.he
    have hefR : (e : ℝ) + 2 ≤ f := by exact_mod_cast F.hef
    nlinarith
  set δ := r / (2 * ‖vec F 1 0‖) with hδ
  have hδ0 : 0 < δ := by positivity
  apply Lam_neg F FC (neg_neg_iff_pos.mpr hδ0) y
  apply hball
  rw [Metric.mem_ball, dist_eq_norm, Lam_sub, sub_self, show -δ - 0 = -δ by ring,
    show vec F (-δ) 0 = (-δ) • vec F 1 0 by rw [vec_smul]; norm_num, norm_smul,
    Real.norm_eq_abs, abs_neg, abs_of_pos hδ0, hδ]
  field_simp
  linarith

theorem leg_not_vertex (FC : ApexPlacement.FrameCoords F) {y : ℝ} (hy : 0 < y) (hyf : y < f) :
    Lam F 0 y ∉ Set.range D.target.pts := by
  rw [F.htarget]
  have hf := f_pos' F
  have hL : Lam F 0 y = F.A + (y * (f : ℝ) ^ 2) • F.uL := by
    simp only [Lam, vec, v]; rw [smul_smul]; module
  intro hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
  have hu0 : F.uL ≠ 0 := TraceCovering.ne_zero_of_norm F.huL
  rcases hmem with h | h | h
  · rw [hL] at h
    have : (y * (f : ℝ) ^ 2) • F.uL = 0 := by
      have := congrArg (fun p => p - F.A) h; simpa using this
    rcases smul_eq_zero.mp this with h' | h'
    · have : 0 < y * (f : ℝ) ^ 2 := by positivity
      linarith
    · exact hu0 h'
  · rw [hL] at h
    have := add_left_cancel h
    have h' : (y * (f : ℝ) ^ 2 - (f : ℝ) ^ 3) • F.uL = 0 := by rw [sub_smul, this, sub_self]
    rcases smul_eq_zero.mp h' with h' | h'
    · have : y * (f : ℝ) ^ 2 < (f : ℝ) ^ 3 := by
        have : (f : ℝ) ^ 3 = f * (f : ℝ) ^ 2 := by ring
        rw [this]; exact mul_lt_mul_of_pos_right hyf (by positivity)
      linarith
    · exact hu0 h'
  · have hdet := FC.hcone.det
    rw [show F.A + ((f : ℝ) ^ 3) • F.uL - F.A = ((f : ℝ) ^ 3) • F.uL by abel, ← h, hL, add_sub_cancel_left, cross_smul_left', cross_smul_right, cross_self'] at hdet
    simp at hdet

theorem flank_of_range {i : Fin N} {X Y Z : Plane} (hr : Set.range (D.tile i).pts = {X, Y, Z}) :
    ∃ m, (D.tile i).pts m = X ∧ IsFlankPair (D.tile i) m X (Y - X) (Z - X) := by
  obtain ⟨m, hm⟩ := MarchInduction.mem_range_of_eq hr (Set.mem_insert _ _)
  refine ⟨m, hm, ?_⟩
  rcases MarchInduction.vertex_data_of_range hr hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; exact ⟨by rw [h1], by rw [h2]⟩
  · right; exact ⟨by rw [h2], by rw [h1]⟩

theorem ne_of_range {i1 i2 : Fin N} {S1 S2 : Set Plane} (h1 : Set.range (D.tile i1).pts = S1)
    (h2 : Set.range (D.tile i2).pts = S2) {p : Plane} (hp1 : p ∈ S1) (hp2 : p ∉ S2) : i1 ≠ i2 := by
  rintro rfl; rw [h1] at h2; rw [h2] at hp1; exact hp2 hp1

theorem ne_of_flank {z iT : Fin N} {mz : Fin 3} {X U W U0 Y Z : Plane} {S : ℝ}
    (hmz : (D.tile z).pts mz = X) (hUW : IsFlankPair (D.tile z) mz X U W) (hS : 0 < S)
    (hU0 : U0 = S • U) (hr : Set.range (D.tile iT).pts = {X, Y, Z})
    (hY : ∀ S' : ℝ, 0 < S' → U0 ≠ S' • (Y - X)) (hZ : ∀ S' : ℝ, 0 < S' → U0 ≠ S' • (Z - X)) :
    z ≠ iT := by
  rintro rfl
  obtain ⟨m, hm, hfl⟩ := flank_of_range hr
  have hmm : m = mz := (D.tile z).indep.injective (hm.trans hmz.symm)
  subst hmm
  rcases ApexPlacement.flank_cases hfl hUW with ⟨hU', -⟩ | ⟨hU', -⟩
  · rw [hU'] at hU0; exact hY S hS hU0
  · rw [hU'] at hU0; exact hZ S hS hU0

theorem vec_ne_smul (FC : ApexPlacement.FrameCoords F) {p q r s : ℝ}
    (h : ∀ S : ℝ, 0 < S → p = S * r → q = S * s → False) :
    ∀ S : ℝ, 0 < S → vec F p q ≠ S • vec F r s := by
  intro S hS h'
  rw [vec_smul] at h'
  obtain ⟨h1, h2⟩ := vec_inj F FC h'
  exact h S hS h1 h2

theorem ident {z : Fin N} {mz : Fin 3} {X U W U1 W1 : Plane}
    (hmz : (D.tile z).pts mz = X) (hUW : IsFlankPair (D.tile z) mz X U W) (hU : U = U1)
    (hU1 : U1 ≠ 0) (hside : 0 < cross U1 W * cross U1 W1) (hWn : ‖W‖ = ‖W1‖)
    (hopp : dist (X + U) (X + W) = dist (X + U1) (X + W1)) :
    Set.range (D.tile z).pts = {X, X + U1, X + W1} := by
  subst hU
  have hZ : X + W = X + W1 := by
    apply third_vertex_cross (X := X) (Y := X + U)
    · intro h; apply hU1; have := congrArg (fun p => p - X) h; simpa using this.symm
    · simpa using hside
    · rw [dist_comm, dist_eq_norm, add_sub_cancel_left, dist_comm, dist_eq_norm, add_sub_cancel_left, hWn]
    · exact hopp
  rw [ApexPlacement.range_of_flank hmz hUW, hZ]

theorem side_of_across {U0 U W' W0 W1 : Plane} {S : ℝ} (hS : 0 < S) (hU0 : U0 = S • U)
    (h1 : cross U0 W' * cross U0 W0 < 0) (h2 : cross U0 W1 * cross U0 W0 < 0) :
    0 < cross U W' * cross U W1 := by
  subst hU0
  simp only [cross_smul_left'] at h1 h2
  have hprod : 0 < (S * cross U W' * (S * cross U W0)) * (S * cross U W1 * (S * cross U W0)) :=
    mul_pos_of_neg_of_neg h1 h2
  have : (S * cross U W' * (S * cross U W0)) * (S * cross U W1 * (S * cross U W0))
      = (S ^ 4 * cross U W0 ^ 2) * (cross U W' * cross U W1) := by ring
  rw [this] at hprod
  exact pos_of_mul_pos_right hprod (by positivity)

theorem flank_eq {U U0 : Plane} {S ℓ L0 : ℝ} (hS : 0 < S) (hU0 : U0 = S • U) (hU : ‖U‖ = ℓ)
    (hL0 : ‖U0‖ = L0) (hL : 0 < L0) : U = (ℓ / L0) • U0 :=
  ApexPlacement.eq_smul_of_norms hS hU0 hL0 hU hL

include F in

theorem angle_of_range {i : Fin N} {X Y Z : Plane} (hr : Set.range (D.tile i).pts = {X, Y, Z}) :
    (dist Y Z = (e : ℝ) * f → (D.tile i).localAngle X = α) ∧
    (dist Y Z = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 → (D.tile i).localAngle X = β) ∧
    (dist Y Z = (f : ℝ) ^ 2 → (D.tile i).localAngle X = γ) := by
  obtain ⟨hab, hac, hbc⟩ := sides_distinct F.hco F.he (by have := F.hef; omega)
  exact localAngle_of_rangeE D hab hac hbc F.hM.hs0 F.hM.hs1 F.hM.hs2 F.hM.hα' F.hM.hβ' F.hM.hγ' hr

theorem dist_Lam (x y x' y' : ℝ) : dist (Lam F x y) (Lam F x' y') = ‖vec F (x - x') (y - y')‖ := by
  rw [dist_eq_norm, Lam_sub]

theorem straight_count {x : Plane} {i : Fin N} {a : Fin 3}
    (hx : x ∈ openSegment ℝ ((D.tile i).pts a) ((D.tile i).pts (a + 1))) :
    (D.tile i).localAngle x = 2 * Real.pi ∨ (D.tile i).localAngle x = Real.pi :=
  (Level2LemmaGReal.straight_of_openSeg (D.tile i) hx).2

theorem card_two {x : Plane} {θ : ℝ} {i1 i2 : Fin N} (h12 : i1 ≠ i2)
    (h1 : (D.tile i1).localAngle x = θ) (h2 : (D.tile i2).localAngle x = θ) :
    2 ≤ ({i | (D.tile i).localAngle x = θ} : Finset (Fin N)).card := by
  classical
  have hsub : ({i1, i2} : Finset (Fin N)) ⊆ ({i | (D.tile i).localAngle x = θ} : Finset (Fin N)) := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact mem_filter_of h1
    · exact mem_filter_of h2
  have := Finset.card_le_card hsub; rwa [Finset.card_pair h12] at this

theorem card_one {x : Plane} {θ : ℝ} {i1 : Fin N} (h1 : (D.tile i1).localAngle x = θ) :
    1 ≤ ({i | (D.tile i).localAngle x = θ} : Finset (Fin N)).card :=
  Finset.card_pos.mpr ⟨i1, mem_filter_of h1⟩

theorem mem_of_card_two {x : Plane} {θ : ℝ} {i1 i2 z : Fin N} (h12 : i1 ≠ i2)
    (h1 : (D.tile i1).localAngle x = θ) (h2 : (D.tile i2).localAngle x = θ)
    (hc : ({i | (D.tile i).localAngle x = θ} : Finset (Fin N)).card ≤ 2)
    (hz : (D.tile z).localAngle x = θ) : z = i1 ∨ z = i2 := by
  classical
  have hsub : ({i1, i2} : Finset (Fin N)) ⊆ ({i | (D.tile i).localAngle x = θ} : Finset (Fin N)) := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl
    · exact mem_filter_of h1
    · exact mem_filter_of h2
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair h12]; exact hc)
  have : z ∈ ({i1, i2} : Finset (Fin N)) := by rw [heq]; exact mem_filter_of hz
  simpa using this

noncomputable def Up (F : HFrame D e f α β γ) (i t : ℕ) : Set Plane :=
  {Lam F i t, Lam F ((i : ℝ) + 1) t, Lam F i ((t : ℝ) + 1)}

noncomputable def Dn (F : HFrame D e f α β γ) (i t : ℕ) : Set Plane :=
  {Lam F ((i : ℝ) + 1) t, Lam F i ((t : ℝ) + 1), Lam F ((i : ℝ) + 1) ((t : ℝ) + 1)}

noncomputable def Xs (F : HFrame D e f α β γ) (x y : ℝ) : Set Plane :=
  {Lam F x y, Lam F (x + (f : ℝ) ^ 2 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) y,
    Lam F x (y + ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2)}

theorem dist_ab {x y : ℝ} : dist (Lam F (x + 1) y) (Lam F x (y + 1)) = (e : ℝ) * f := by
  rw [dist_Lam, show x + 1 - x = 1 by ring, show y - (y + 1) = -1 by ring,
    show vec F 1 (-1) = - vec F (-1) 1 by rw [vec_neg]; norm_num, norm_neg, norm_vec_m11]

theorem dist_b {x y : ℝ} : dist (Lam F (x + 1) y) (Lam F x y) = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
  rw [dist_Lam, show x + 1 - x = 1 by ring, sub_self, norm_vec_10]

theorem dist_c {x y : ℝ} : dist (Lam F x (y + 1)) (Lam F x y) = (f : ℝ) ^ 2 := by
  rw [dist_Lam, sub_self, show y + 1 - y = 1 by ring, norm_vec_01]

theorem Up_angles {i t : ℕ} {k : Fin N} (hk : Set.range (D.tile k).pts = Up F i t) :
    (D.tile k).localAngle (Lam F i t) = α ∧ (D.tile k).localAngle (Lam F ((i : ℝ) + 1) t) = γ ∧
      (D.tile k).localAngle (Lam F i ((t : ℝ) + 1)) = β := by
  have h1 : Set.range (D.tile k).pts = {Lam F i t, Lam F ((i : ℝ) + 1) t, Lam F i ((t : ℝ) + 1)} :=
    hk
  have h2 : Set.range (D.tile k).pts = {Lam F ((i : ℝ) + 1) t, Lam F i ((t : ℝ) + 1), Lam F i t} := by
    rw [h1]; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have h3 : Set.range (D.tile k).pts = {Lam F i ((t : ℝ) + 1), Lam F i t, Lam F ((i : ℝ) + 1) t} := by
    rw [h1]; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  refine ⟨(angle_of_range F h1).1 (dist_ab F), (angle_of_range F h2).2.2 (dist_c F),
    (angle_of_range F h3).2.1 ?_⟩
  rw [dist_comm]; exact dist_b F

theorem Dn_angles {i t : ℕ} {k : Fin N} (hk : Set.range (D.tile k).pts = Dn F i t) :
    (D.tile k).localAngle (Lam F ((i : ℝ) + 1) t) = β ∧
      (D.tile k).localAngle (Lam F i ((t : ℝ) + 1)) = γ ∧
      (D.tile k).localAngle (Lam F ((i : ℝ) + 1) ((t : ℝ) + 1)) = α := by
  have h1 : Set.range (D.tile k).pts
      = {Lam F ((i : ℝ) + 1) t, Lam F i ((t : ℝ) + 1), Lam F ((i : ℝ) + 1) ((t : ℝ) + 1)} := hk
  have h2 : Set.range (D.tile k).pts
      = {Lam F i ((t : ℝ) + 1), Lam F ((i : ℝ) + 1) ((t : ℝ) + 1), Lam F ((i : ℝ) + 1) t} := by
    rw [h1]; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have h3 : Set.range (D.tile k).pts
      = {Lam F ((i : ℝ) + 1) ((t : ℝ) + 1), Lam F ((i : ℝ) + 1) t, Lam F i ((t : ℝ) + 1)} := by
    rw [h1]; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  refine ⟨(angle_of_range F h1).2.1 ?_, (angle_of_range F h2).2.2 (dist_c F),
    (angle_of_range F h3).1 (dist_ab F)⟩
  rw [dist_comm]; exact dist_b F

end Erdos634.Draft.RowWallReal
end PackMod_48_03

section PackMod_48_04
open scoped Classical

namespace Erdos634.Geometry.A1Pos

open Erdos634.Geometry Set MeasureTheory

variable {N : ℕ}

theorem volume_line_eq_zero {v p : Plane} (hv : v ≠ 0) :
    volume {y : Plane | cross v (y - p) = 0} = 0 := by
  have hset : {y : Plane | cross v (y - p) = 0} =
      (AffineSubspace.mk' p (LinearMap.ker (crossL v)) : Set Plane) := by
    ext y
    simp [AffineSubspace.mem_mk', LinearMap.mem_ker, crossL_apply]
  rw [hset]
  refine Measure.addHaar_affineSubspace volume _ ?_
  intro htop
  have hmem : (EuclideanSpace.single 0 (-(v 1)) + EuclideanSpace.single 1 (v 0)) + p ∈
      AffineSubspace.mk' p (LinearMap.ker (crossL v)) := by
    rw [htop]; exact AffineSubspace.mem_top ℝ Plane _
  rw [AffineSubspace.mem_mk', vsub_eq_sub, add_sub_cancel_right, LinearMap.mem_ker,
    crossL_apply] at hmem
  exact (cross_perp_pos hv).ne' hmem

theorem cross_eq_zero_of_mem_segment {a c f : Plane} (hf : f ∈ segment ℝ a c) :
    cross (f - a) (c - a) = 0 := by
  rw [segment_eq_image'] at hf
  obtain ⟨θ, -, rfl⟩ := hf
  rw [add_sub_cancel_left, cross_smul_left, cross_self, mul_zero]

theorem convex_diff_finite_isPreconnected {K : Set Plane} (hK : Convex ℝ K)
    (hint : (interior K).Nonempty) {F : Set Plane} (hF : F.Finite) : IsPreconnected (K \ F) := by
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  set Z : Set Plane :=
    ⋃ f ∈ F, ({y | cross (f - a) (y - a) = 0} ∪ {y | cross (f - b) (y - b) = 0}) with hZdef
  have hZ : volume Z = 0 := by
    refine (measure_biUnion_null_iff hF.countable).mpr fun f hf => ?_
    have hfa : f - a ≠ 0 := sub_ne_zero.mpr fun h => ha.2 (h ▸ hf)
    have hfb : f - b ≠ 0 := sub_ne_zero.mpr fun h => hb.2 (h ▸ hf)
    exact measure_union_null (volume_line_eq_zero hfa) (volume_line_eq_zero hfb)
  obtain ⟨c, hcK, hcZ⟩ : ∃ c ∈ interior K, c ∉ Z := by
    by_contra h
    push Not at h
    have hpos := isOpen_interior.measure_pos volume hint
    have := measure_mono (μ := volume) (show interior K ⊆ Z from h)
    rw [hZ] at this
    exact (lt_of_lt_of_le hpos this).ne rfl
  have hc : c ∈ K := interior_subset hcK
  have hA : segment ℝ a c ⊆ K \ F := by
    intro y hy
    refine ⟨hK.segment_subset ha.1 hc hy, fun hyF => hcZ ?_⟩
    exact mem_iUnion₂.mpr ⟨y, hyF, Or.inl (cross_eq_zero_of_mem_segment hy)⟩
  have hB : segment ℝ b c ⊆ K \ F := by
    intro y hy
    refine ⟨hK.segment_subset hb.1 hc hy, fun hyF => hcZ ?_⟩
    exact mem_iUnion₂.mpr ⟨y, hyF, Or.inr (cross_eq_zero_of_mem_segment hy)⟩
  refine ⟨segment ℝ a c ∪ segment ℝ b c, union_subset hA hB, Or.inl (left_mem_segment ℝ a c),
    Or.inr (left_mem_segment ℝ b c), ?_⟩
  exact IsPreconnected.union c (right_mem_segment ℝ a c) (right_mem_segment ℝ b c)
    (convex_segment a c).isPreconnected (convex_segment b c).isPreconnected

theorem exists_nonvertex (D : Dissection N) (i : Fin N) :
    ∃ x ∈ (D.tile i).carrier, x ∉ D.vertexSet := by
  have hns : ¬ (D.tile i).carrier ⊆ D.vertexSet := fun h =>
    (D.tile i).volume_pos.ne'
      (measure_mono_null h (D.vertexSet_finite.countable.measure_zero _))
  obtain ⟨x, hx, hxv⟩ := Set.not_subset.mp hns
  exact ⟨x, hx, hxv⟩

theorem all_cls_eq (D : Dissection N) (L : AddSubgroup Plane)
    (hL : ∀ k (m : Fin 3), (D.tile k).pts (m + 1) - (D.tile k).pts m ∈ L) (i j : Fin N) :
    tileCls D L i = tileCls D L j := by
  by_contra hij
  set κ := tileCls D L i
  let U : Set Plane := ⋃ k ∈ {k | tileCls D L k ≠ κ}, (D.tile k).carrier
  let W : Set Plane := ⋃ k ∈ {k | tileCls D L k = κ}, (D.tile k).carrier
  have hUc : IsClosed U :=
    (Set.toFinite _).isClosed_biUnion fun k _ => (D.tile k).isCompact.isClosed
  have hWc : IsClosed W :=
    (Set.toFinite _).isClosed_biUnion fun k _ => (D.tile k).isCompact.isClosed
  have hconn : IsPreconnected (D.target.carrier \ D.vertexSet) :=
    convex_diff_finite_isPreconnected D.target.convex D.target.interior_nonempty
      D.vertexSet_finite
  have hcov : D.target.carrier \ D.vertexSet ⊆ U ∪ W := by
    rintro x ⟨hx, -⟩
    rw [← D.covers] at hx
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    by_cases hg : tileCls D L k = κ
    · exact Or.inr (mem_biUnion (x := k) hg hk)
    · exact Or.inl (mem_biUnion (x := k) hg hk)
  have hW : ((D.target.carrier \ D.vertexSet) ∩ W).Nonempty := by
    obtain ⟨x, hx, hxv⟩ := exists_nonvertex D i
    exact ⟨x, ⟨tile_subset_target D i hx, hxv⟩, mem_biUnion (x := i) (rfl : tileCls D L i = κ) hx⟩
  have hU : ((D.target.carrier \ D.vertexSet) ∩ U).Nonempty := by
    obtain ⟨x, hx, hxv⟩ := exists_nonvertex D j
    exact ⟨x, ⟨tile_subset_target D j hx, hxv⟩, mem_biUnion (x := j) (Ne.symm hij) hx⟩
  obtain ⟨x, ⟨-, hxv⟩, hxU, hxW⟩ :=
    isPreconnected_closed_iff.mp hconn U W hUc hWc hcov hU hW
  obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hxU
  obtain ⟨k', hk', hxk'⟩ := mem_iUnion₂.mp hxW
  have hkk : k ≠ k' := fun h => hk (h ▸ hk')
  exact hk ((shared_cls D L hL hkk hxk hxk' hxv).trans hk')

theorem target_vertex_extreme (T : Tri) (k : Fin 3) :
    T.pts k ∈ T.carrier.extremePoints ℝ := by
  have hb : ∀ i : Fin 3, T.pts i = (T.basis : Fin 3 → Plane) i := fun _ => rfl
  refine mem_extremePoints.mpr ⟨subset_convexHull ℝ _ ⟨k, rfl⟩, fun y hy z hz hk => ?_⟩
  obtain ⟨α, β, hα, hβ, hαβ, hyz⟩ := hk
  rw [T.carrier_eq_nonneg_coord] at hy hz
  have hzero : ∀ l, l ≠ k → T.basis.coord l y = 0 ∧ T.basis.coord l z = 0 := by
    intro l hl
    have h1 : T.basis.coord l (α • y + β • z) = α * T.basis.coord l y + β * T.basis.coord l z := by
      rw [Convex.combo_affine_apply hαβ]; rfl
    rw [hyz, hb, AffineBasis.coord_apply_ne _ hl] at h1
    have hy0 := hy l
    have hz0 := hz l
    constructor <;> nlinarith [mul_nonneg hα.le hy0, mul_nonneg hβ.le hz0]
  have hvert : ∀ w : Plane, (∀ l, l ≠ k → T.basis.coord l w = 0) → w = T.pts k := by
    intro w hw
    have hne : k + 1 ≠ k + 2 := by fin_cases k <;> decide
    have h1 : k + 1 ≠ k := by fin_cases k <;> decide
    have h2 : k + 2 ≠ k := by fin_cases k <;> decide
    obtain ⟨p, hp⟩ := T.eq_vertex_of_two_coords_zero hne (hw _ h1) (hw _ h2)
    have hall : ∀ q : Fin 3, q = k ∨ q = k + 1 ∨ q = k + 2 := by
      have : ∀ u v : Fin 3, v = u ∨ v = u + 1 ∨ v = u + 2 := by decide
      exact fun q => this k q
    rcases hall p with rfl | rfl | rfl
    · exact hp
    · have := hw _ h1
      rw [hp, hb, AffineBasis.coord_apply_eq] at this
      exact absurd this one_ne_zero
    · have := hw _ h2
      rw [hp, hb, AffineBasis.coord_apply_eq] at this
      exact absurd this one_ne_zero
  exact ⟨hvert y fun l hl => (hzero l hl).1, hvert z fun l hl => (hzero l hl).2⟩

theorem target_vertex_is_tile_vertex (D : Dissection N) (k : Fin 3) :
    ∃ i m, D.target.pts k = (D.tile i).pts m := by
  have hk : D.target.pts k ∈ D.target.carrier := subset_convexHull ℝ _ ⟨k, rfl⟩
  rw [← D.covers] at hk
  obtain ⟨i, hi⟩ := mem_iUnion.mp hk
  have hext : D.target.pts k ∈ (D.tile i).carrier.extremePoints ℝ :=
    inter_extremePoints_subset_extremePoints_of_subset (tile_subset_target D i)
      ⟨hi, target_vertex_extreme D.target k⟩
  obtain ⟨m, hm⟩ := extremePoints_convexHull_subset hext
  exact ⟨i, m, hm.symm⟩

noncomputable def edgeSpan (D : Dissection N) : AddSubgroup Plane :=
  AddSubgroup.closure {v | ∃ k : Fin N, ∃ m : Fin 3, v = (D.tile k).pts (m + 1) - (D.tile k).pts m}

theorem edge_mem_edgeSpan (D : Dissection N) (k : Fin N) (m : Fin 3) :
    (D.tile k).pts (m + 1) - (D.tile k).pts m ∈ edgeSpan D :=
  AddSubgroup.subset_closure ⟨k, m, rfl⟩

theorem corner_mem_of_edges (D : Dissection N) (L : AddSubgroup Plane)
    (hL : ∀ k (m : Fin 3), (D.tile k).pts (m + 1) - (D.tile k).pts m ∈ L) (i : Fin N) (k : Fin 3) :
    (D.tile i).pts k - D.target.pts 0 ∈ L := by
  obtain ⟨i₀, m₀, hA⟩ := target_vertex_is_tile_vertex D 0
  have h1 := vertex_cls D L hL i k
  have h2 := vertex_cls D L hL i₀ m₀
  rw [all_cls_eq D L hL i i₀, ← h2, ← hA, QuotientAddGroup.eq] at h1
  have := neg_mem h1
  simpa [neg_add_eq_sub, sub_eq_add_neg, add_comm] using this

theorem corner_mem_edgeSpan (D : Dissection N) :
    (∀ i k, (D.tile i).pts k - D.target.pts 0 ∈ edgeSpan D) ∧
      ∀ k, D.target.pts k - D.target.pts 0 ∈ edgeSpan D := by
  refine ⟨corner_mem_of_edges D _ (edge_mem_edgeSpan D), fun k => ?_⟩
  obtain ⟨i, m, h⟩ := target_vertex_is_tile_vertex D k
  rw [h]
  exact corner_mem_of_edges D _ (edge_mem_edgeSpan D) i m

noncomputable def Lform (D : CongruentDissection N) (n : ℕ) : AddSubgroup Plane :=
  AddSubgroup.closure {v | ∃ (k : Fin 3) (d : Dir),
    d.angle - (D.target.leftUnit 0).angle ∈ A1Dir.H n ∧
      v = dist (D.model.pts k) (D.model.pts (k + 1)) • d.1}

theorem side_length_model (D : CongruentDissection N) (i : Fin N) (m : Fin 3) :
    ∃ k : Fin 3, ‖(D.tile i).pts (m + 1) - (D.tile i).pts m‖
      = dist (D.model.pts k) (D.model.pts (k + 1)) := by
  obtain ⟨σ, hσ⟩ := (D.tiles_congruent i).dist_eq
  have hsucc : ∀ l : Fin 3, l + 1 ≠ l := by decide
  have hneq : σ (m + 1) ≠ σ m := fun h => hsucc m (σ.injective h)
  have key : ∀ p q : Fin 3, p ≠ q → q = p + 1 ∨ p = q + 1 := by decide
  rw [← dist_eq_norm, hσ]
  rcases key _ _ hneq with h | h
  · exact ⟨σ (m + 1), by rw [h]⟩
  · exact ⟨σ m, by rw [dist_comm, h]⟩

theorem edge_mem_Lform (D : CongruentDissection N) {n : ℕ} (hn : 0 < n) (a : Fin 3 → ℕ)
    (ha : ∀ k, D.model.angleAt k = a k * Real.pi / n) (i : Fin N) (m : Fin 3) :
    (D.tile i).pts (m + 1) - (D.tile i).pts m ∈ Lform D n := by
  set v := (D.tile i).pts (m + 1) - (D.tile i).pts m with hvdef
  have hsucc : ∀ l : Fin 3, l + 1 ≠ l := by decide
  have hv : v ≠ 0 := sub_ne_zero.mpr fun h => hsucc m ((D.tile i).indep.injective h)
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let dv : Dir := ⟨‖v‖⁻¹ • v, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnv]⟩
  have hvd : v = ‖v‖ • dv.1 := by
    show v = ‖v‖ • (‖v‖⁻¹ • v)
    rw [smul_smul, mul_inv_cancel₀ hnv, one_smul]
  have hcos := A1Dir.edge_dir_coset D hn a ha i m
  have hang : dv.angle - (D.target.leftUnit 0).angle ∈ A1Dir.H n := by
    rcases (D.tile i).leftDir_eq_or m with h | h
    · have hdu : (D.tile i).leftUnit m = dv := by
        apply Subtype.ext
        simp only [Tri.leftUnit, dv, h, hvdef]
      rwa [hdu] at hcos
    · have hdu : (D.tile i).leftUnit m = Dir.neg dv := by
        apply Subtype.ext
        simp only [Tri.leftUnit, Dir.neg, dv, h, hvdef, norm_neg, smul_neg]
      rw [hdu, Dir.angle_neg] at hcos
      have := sub_mem hcos (A1Dir.pi_mem hn)
      convert this using 1
      abel
  obtain ⟨k, hk⟩ := side_length_model D i m
  refine AddSubgroup.subset_closure ⟨k, dv, hang, ?_⟩
  rw [← hk]
  exact hvd

theorem lemma1_positions (D : CongruentDissection N) {n : ℕ} (hn : 0 < n) (a : Fin 3 → ℕ)
    (ha : ∀ k, D.model.angleAt k = a k * Real.pi / n) (i : Fin N) (k : Fin 3) :
    (D.tile i).pts k - D.target.pts 0 ∈ Lform D n :=
  corner_mem_of_edges D.toDissection _ (edge_mem_Lform D hn a ha) i k

theorem lemma1_positions_target (D : CongruentDissection N) {n : ℕ} (hn : 0 < n) (a : Fin 3 → ℕ)
    (ha : ∀ k, D.model.angleAt k = a k * Real.pi / n) (k : Fin 3) :
    D.target.pts k - D.target.pts 0 ∈ Lform D n := by
  obtain ⟨i, m, h⟩ := target_vertex_is_tile_vertex D.toDissection k
  rw [h]
  exact lemma1_positions D hn a ha i m

theorem lemma1_positions_witness (i : Fin 2) (k : Fin 3) :
    (Erdos634.Draft.CaseALemmaHPiFour.dissection.tile i).pts k
      - Erdos634.Draft.CaseALemmaHPiFour.dissection.target.pts 0
      ∈ Lform Erdos634.Draft.CaseALemmaHPiFour.dissection 4 :=
  lemma1_positions _ (n := 4) (by norm_num) ![1, 2, 1]
    Erdos634.Draft.CaseALemmaVWitness.model_angles i k

end Erdos634.Geometry.A1Pos
end PackMod_48_04

