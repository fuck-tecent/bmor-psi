import Mathlib
import Conjectures.Erdos.P634.Part29
import Conjectures.Erdos.P634.Part32
import Conjectures.Erdos.P634.Part52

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

section PackMod_53_01
namespace Erdos634.Draft.RowWallReal

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.HalfTurnR3R4
open Erdos634.Draft.HalfTurnR3R4Glue Erdos634.Draft.CornerAdjacency
open Erdos634.Draft.HalfTurnR3R4Order Erdos634.Draft.MirrorStripR2Real
open Erdos634.Draft.HalfTurnR4Real

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ}
variable (F : HFrame D e f α β γ)

set_option maxHeartbeats 1000000 in

theorem far_word (L : LFrame F) (Nl i0 q : ℕ) (hq : 1 ≤ q) (hqf : q + 1 ≤ f) (hiN : i0 + q ≤ Nl)
    (hint : ∀ s : ℝ, 0 < s → s < q →
      Q2 F ((i0 : ℝ) + s) ((Nl : ℝ) - i0 - s) ∈ interior D.target.carrier)
    (hUp : ∀ i t, i0 ≤ i → i < i0 + q → i + t + 1 = Nl → Present D (T2c F i t))
    (hs0 : ¬ AStr F Nl (Q2 F i0 ((Nl : ℝ) - i0)))
    (hs1 : ¬ AStr F Nl (Q2 F ((i0 : ℝ) + q) ((Nl : ℝ) - i0 - q))) :
    ∀ ε ∈ adChain F (Nl : ℝ), ∀ s ℓ : ℝ, 0 < ℓ → 0 ≤ s → s < q →
      EdgeIs D ε (Q2 F ((i0 : ℝ) + s) ((Nl : ℝ) - i0 - s))
        (Q2 F ((i0 : ℝ) + s + ℓ / ((e : ℝ) * f)) ((Nl : ℝ) - i0 - s - ℓ / ((e : ℝ) * f))) →
      ℓ = (e : ℝ) * f := by
  classical
  have FC := L.FC
  obtain ⟨ha0, hb0, hc0, hbc, hac⟩ := consts F
  have hu1 : ‖uA F‖ = 1 := uA_norm F
  have hu0 : uA F ≠ 0 := TraceCovering.ne_zero_of_norm hu1
  have hg : adF F ≠ 0 := adF_ne F FC
  have hg' : (-(adF F) : Plane →ₗ[ℝ] ℝ) ≠ 0 := fun h => hg (neg_eq_zero.mp h)
  have hgd : ∀ y, (-(adF F)) y = -(adF F F.A + (Nl : ℝ)) ↔ adF F y = adF F F.A + (Nl : ℝ) :=
    TraceCovering.neg_iff
  have hgu : adF F (uA F) = 0 := adF_uA F FC
  have hXg : adF F (Q2 F i0 ((Nl : ℝ) - i0)) = adF F F.A + (Nl : ℝ) := by
    rw [adF_Q2 F FC]; ring
  have hpt : ∀ x : ℝ, Q2 F i0 ((Nl : ℝ) - i0) + x • uA F
      = Q2 F ((i0 : ℝ) + x / ((e : ℝ) * f)) ((Nl : ℝ) - i0 - x / ((e : ℝ) * f)) := by
    intro x; rw [Q2_uA]
  have hqa : (0 : ℝ) ≤ (q : ℝ) * ((e : ℝ) * f) := by positivity
  have hintA : ∀ x ∈ Set.Ioo 0 ((q : ℝ) * ((e : ℝ) * f)),
      Q2 F i0 ((Nl : ℝ) - i0) + x • uA F ∈ interior D.target.carrier := by
    intro x hx
    rw [hpt]
    exact hint _ (div_pos hx.1 ha0) (by rw [div_lt_iff₀ ha0]; exact hx.2)
  have hwall := wall_lattice (D := D) hu0 ha0 q (X := Q2 F i0 ((Nl : ℝ) - i0)) (fun k hk => by
    obtain ⟨t, ht⟩ : ∃ t, i0 + k + t + 1 = Nl := ⟨Nl - (i0 + k) - 1, by omega⟩
    obtain ⟨iz, hiz⟩ := hUp (i0 + k) t (by omega) (by omega) ht
    have htR : (t : ℝ) = (Nl : ℝ) - i0 - k - 1 := by
      have : ((i0 + k + t + 1 : ℕ) : ℝ) = Nl := by exact_mod_cast ht
      push_cast at this; linarith
    refine ⟨iz, ?_, ?_⟩ <;> rw [hiz, U_eq F FC, hpt]
    · have : Q2 F ((i0 : ℝ) + (k : ℝ) * ((e : ℝ) * f) / ((e : ℝ) * f))
          ((Nl : ℝ) - i0 - (k : ℝ) * ((e : ℝ) * f) / ((e : ℝ) * f))
          = Q2 F ((i0 + k : ℕ) : ℝ) ((t : ℝ) + 1) := by
        rw [mul_div_cancel_right₀ _ ha0.ne', htR]; push_cast; congr 1 <;> ring
      rw [this]; exact mem3_3
    · have : Q2 F ((i0 : ℝ) + ((k : ℝ) + 1) * ((e : ℝ) * f) / ((e : ℝ) * f))
          ((Nl : ℝ) - i0 - ((k : ℝ) + 1) * ((e : ℝ) * f) / ((e : ℝ) * f))
          = Q2 F (((i0 + k : ℕ) : ℝ) + 1) (t : ℝ) := by
        rw [mul_div_cancel_right₀ _ ha0.ne', htR]; push_cast; congr 1 <;> ring
      rw [this]; exact mem3_2)
  have hs : ¬ TraceCovering.Straddled D.toDissection (-(adF F)) (-(adF F F.A + (Nl : ℝ)))
      (Q2 F i0 ((Nl : ℝ) - i0) + (0 : ℝ) • uA F) := by
    rw [zero_smul, add_zero]; exact hs0
  have hQe : Q2 F i0 ((Nl : ℝ) - i0) + ((q : ℝ) * ((e : ℝ) * f)) • uA F
      = Q2 F ((i0 : ℝ) + q) ((Nl : ℝ) - i0 - q) := by
    rw [hpt, mul_div_cancel_right₀ _ ha0.ne']
  have ht : ¬ TraceCovering.Straddled D.toDissection (-(adF F)) (-(adF F F.A + (Nl : ℝ)))
      (Q2 F i0 ((Nl : ℝ) - i0) + ((q : ℝ) * ((e : ℝ) * f)) • uA F) := by
    rw [hQe]; exact hs1
  have hsum := TraceCovering.wall_sum (D := D.toDissection) hg' hgd hg hXg hgu hu1 hqa hintA hwall
    hs ht
  intro ε hε s ℓ hℓ hs0' hsq hE
  have hpq' := pts_ne (D.tile ε.1) (TraceCovering.fin3_succ_ne ε.2)
  have hPe : Q2 F ((i0 : ℝ) + s) ((Nl : ℝ) - i0 - s)
      = Q2 F i0 ((Nl : ℝ) - i0) + (s * ((e : ℝ) * f)) • uA F := by
    rw [hpt, mul_div_cancel_right₀ _ ha0.ne']
  have hQe' : Q2 F ((i0 : ℝ) + s + ℓ / ((e : ℝ) * f)) ((Nl : ℝ) - i0 - s - ℓ / ((e : ℝ) * f))
      = Q2 F i0 ((Nl : ℝ) - i0) + (s * ((e : ℝ) * f) + ℓ) • uA F := by
    rw [hpt, add_div, mul_div_cancel_right₀ _ ha0.ne']; congr 1 <;> ring
  rw [hPe, hQe'] at hE
  have hx0 : 0 ≤ s * ((e : ℝ) * f) := mul_nonneg hs0' ha0.le
  have hxK : s * ((e : ℝ) * f) < (q : ℝ) * ((e : ℝ) * f) := mul_lt_mul_of_pos_right hsq ha0
  by_cases hin : s * ((e : ℝ) * f) + ℓ ≤ (q : ℝ) * ((e : ℝ) * f)
  · have hseg : ∀ x, 0 ≤ x → x ≤ (q : ℝ) * ((e : ℝ) * f) →
        Q2 F i0 ((Nl : ℝ) - i0) + x • uA F ∈ segment ℝ (Q2 F i0 ((Nl : ℝ) - i0) + (0 : ℝ) • uA F)
          (Q2 F i0 ((Nl : ℝ) - i0) + ((q : ℝ) * ((e : ℝ) * f)) • uA F) := by
      intro x hx0 hx1
      rw [TraceCovering.segment_param, min_eq_left hqa, max_eq_right hqa]
      exact ⟨x, ⟨hx0, hx1⟩, rfl⟩
    have hb1 := hseg _ hx0 hxK.le
    have hb2 := hseg _ (by linarith) hin
    have hsub : (D.tile ε.1).edge ε.2 ⊆ segment ℝ (Q2 F i0 ((Nl : ℝ) - i0) + (0 : ℝ) • uA F)
        (Q2 F i0 ((Nl : ℝ) - i0) + ((q : ℝ) * ((e : ℝ) * f)) • uA F) := by
      rw [Tri.edge]
      rcases pair_cases hE hpq' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact (convex_segment _ _).segment_subset hb1 hb2
      · exact (convex_segment _ _).segment_subset hb2 hb1
    have hd : dist (Q2 F i0 ((Nl : ℝ) - i0) + (s * ((e : ℝ) * f)) • uA F)
        (Q2 F i0 ((Nl : ℝ) - i0) + (s * ((e : ℝ) * f) + ℓ) • uA F) = ℓ := by
      rw [TraceCovering.dist_param hu1, max_eq_right (by linarith), min_eq_left (by linarith)]; ring
    have hdM : dist ((D.tile ε.1).pts ε.2) ((D.tile ε.1).pts (ε.2 + 1)) = ℓ := by
      rcases pair_cases hE hpq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hd
      · rw [h1, h2, dist_comm]; exact hd
    set sF := (D.toDissection.lineChain (-(adF F)) (-(adF F F.A + (Nl : ℝ)))).filter
      (fun ε' => (D.tile ε'.1).edge ε'.2 ⊆ segment ℝ (Q2 F i0 ((Nl : ℝ) - i0) + (0 : ℝ) • uA F)
        (Q2 F i0 ((Nl : ℝ) - i0) + ((q : ℝ) * ((e : ℝ) * f)) • uA F)) with hsF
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
          = ((q * (e * f) : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hee]; rw [h] at hsum; linarith
      have hnat : P' * (e * f) + (Q' + 1) * (f ^ 2 - e ^ 2) + R' * f ^ 2 = q * (e * f) := by
        exact_mod_cast hreal
      have := Inflation.a_side_no_b e f (f ^ 2 - e ^ 2) q P' (Q' + 1) R'
        (by have := F.he; omega) (by have := F.hef; omega) F.hco hb' (by omega) hnat
      omega
    · exfalso
      have hreal : ((P' * (e * f) + Q' * (f ^ 2 - e ^ 2) + (R' + 1) * f ^ 2 : ℕ) : ℝ)
          = ((q * (e * f) : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hee]; rw [h] at hsum; linarith
      have hnat : P' * (e * f) + Q' * (f ^ 2 - e ^ 2) + (R' + 1) * f ^ 2 = q * (e * f) := by
        exact_mod_cast hreal
      have hQ0 := Inflation.a_side_no_b e f (f ^ 2 - e ^ 2) q P' Q' (R' + 1)
        (by have := F.he; omega) (by have := F.hef; omega) F.hco hb' (by omega) hnat
      rw [hQ0, zero_mul, add_zero] at hnat
      have := Inflation.a_side_rigid e f q P' (R' + 1) (by have := F.he; omega)
        (by have := F.hef; omega) F.hco (by omega) hnat
      omega
  · 
    exfalso
    push Not at hin
    unfold AStr at hs1
    apply hs1
    refine ⟨ε, hε, ?_⟩
    have hopen : Q2 F i0 ((Nl : ℝ) - i0) + ((q : ℝ) * ((e : ℝ) * f)) • uA F ∈
        openSegment ℝ (Q2 F i0 ((Nl : ℝ) - i0) + (s * ((e : ℝ) * f)) • uA F)
          (Q2 F i0 ((Nl : ℝ) - i0) + (s * ((e : ℝ) * f) + ℓ) • uA F) := by
      rw [TraceCovering.openSegment_param (by linarith), min_eq_left (by linarith),
        max_eq_right (by linarith)]
      exact ⟨_, ⟨hxK, hin⟩, rfl⟩
    rw [hQe] at hopen
    rcases pair_cases hE hpq' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact hopen
    · rw [openSegment_symm]; exact hopen

theorem card_three {x : Plane} {θ : ℝ} {i1 i2 i3 : Fin N} (h12 : i1 ≠ i2) (h13 : i1 ≠ i3)
    (h23 : i2 ≠ i3) (g1 : (D.tile i1).localAngle x = θ) (g2 : (D.tile i2).localAngle x = θ)
    (g3 : (D.tile i3).localAngle x = θ) :
    3 ≤ ({i | (D.tile i).localAngle x = θ} : Finset (Fin N)).card := by
  classical
  have hsub : ({i1, i2, i3} : Finset (Fin N)) ⊆
      ({i | (D.tile i).localAngle x = θ} : Finset (Fin N)) := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact mem_filter_of g1
    · exact mem_filter_of g2
    · exact mem_filter_of g3
  have h3 : ({i1, i2, i3} : Finset (Fin N)).card = 3 :=
    Finset.card_eq_three.mpr ⟨i1, i2, i3, h12, h13, h23, rfl⟩
  have := Finset.card_le_card hsub
  omega

set_option maxHeartbeats 2000000 in

theorem junction (L : LFrame F) (Nl i' t : ℕ) (hit : i' + 1 + t + 1 = Nl)
    (hXint : Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1) ∈ interior D.target.carrier)
    (hall : ∀ ε ∈ adChain F (Nl : ℝ), ∀ ℓ : ℝ, 0 < ℓ →
      EdgeIs D ε (Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1))
        (Q2 F ((i' : ℝ) + 1 + ℓ / ((e : ℝ) * f)) ((t : ℝ) + 1 - ℓ / ((e : ℝ) * f))) →
      ℓ = (e : ℝ) * f)
    (hγ : Present D (T2c F (i' + 1) t)) (hα : Present D (Kc F i' t))
    (hcase : (∃ g : Plane →ₗ[ℝ] ℝ, ∃ d : ℝ,
        TraceCovering.Straddled D.toDissection g d (Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1)) ∧
          g (vec F (cb e f) (-1)) ≠ 0) ∨ Present D (Kc F i' (t + 1))) :
    Present D (Kc F (i' + 1) t) := by
  classical
  have FC := L.FC
  obtain ⟨ha0, hb0, hc0, hbc, hac⟩ := consts F
  obtain ⟨hab, hac', hbc'⟩ := sides_distinct F.hco F.he (by have := F.hef; omega)
  obtain ⟨hcb0, hcb1⟩ := cb_pos F
  have hK := K_ne F FC
  have hK2 := mul_self_pos.mpr hK
  have hitR : (i' : ℝ) + 1 + t + 1 = Nl := by exact_mod_cast hit
  obtain ⟨iG, hrG⟩ := hγ
  obtain ⟨iA, hrA⟩ := hα
  have gG : (D.tile iG).localAngle (Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1)) = γ := by
    have := (U_angles F FC hrG).2.2; push_cast at this; exact this
  have gA : (D.tile iA).localAngle (Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1)) = α := (D_angles F FC hrA).2.2
  have rG : Set.range (D.tile iG).pts = {Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1),
      Q2 F ((i' : ℝ) + 1 + 1) t, Q2 F ((i' : ℝ) + 1) t} := by
    rw [hrG, U_eq F FC]; push_cast
    ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  obtain ⟨mG, hmG, hflG⟩ := flank_of_range rG
  rw [Q2_sub_eq F (p := cb e f) (q := -1) (by ring) (by ring),
    Q2_sub_eq F (p := -1) (q := 0) (by ring) (by ring)] at hflG
  obtain ⟨z, hzG, hXz, hcz⟩ := flank_neighbour_dissection D.toDissection hXint hmG hflG
  obtain ⟨E1, E2⟩ := interior_card_eqs D F.hAng F.hM.hα' F.hM.hβ' F.hM.hγ' hXint
  have cA := card_one gA
  have cG := card_one gG
  
  have hHdata : ∀ iH : Fin N, Set.range (D.tile iH).pts = Kc F i' (t + 1) →
      (D.tile iH).localAngle (Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1)) = γ ∧ iG ≠ iH ∧
      Set.range (D.tile iH).pts = {Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1),
        Q2 F (i' : ℝ) ((t : ℝ) + 1 + 1), Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1 + 1)} := by
    intro iH hrH
    have gH : (D.tile iH).localAngle (Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1)) = γ := by
      have := (D_angles F FC hrH).1; push_cast at this; exact this
    have rH : Set.range (D.tile iH).pts = {Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1),
        Q2 F (i' : ℝ) ((t : ℝ) + 1 + 1), Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1 + 1)} := by
      rw [hrH, D_eq F FC]; push_cast; rfl
    refine ⟨gH, ne_of_range rG rH (p := Q2 F ((i' : ℝ) + 1) t) mem3_3 ?_, rH⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨Q2_ne F FC (Or.inr (by intro h; linarith)), Q2_ne F FC (Or.inl (by intro h; linarith)),
      Q2_ne F FC (Or.inr (by intro h; linarith))⟩
  rcases hcz with ⟨mz, hmz, U, W, hUW, S, hS, hU0, hside⟩ | ⟨m', -, hmpos, hcr, -⟩
  swap
  · 
    exfalso
    have hznv : ∀ q, (D.tile z).pts q ≠ Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1) := fun q hq =>
      NearBaseVertex.vertex_not_edge _ q hq m' hmpos
    have hzs := localAngle_mem_pi_of_mem (D.tile z) hXz hznv
    rcases hcase with ⟨g, d, ⟨ε', hε', hxε'⟩, hgU⟩ | ⟨iH, hrH⟩
    · have sε := straight_count hxε'
      by_cases hze : z = ε'.1
      · obtain ⟨h0, h1, -⟩ := Dissection.mem_lineChain.mp hε'
        rw [← hze] at hxε' h0 h1
        obtain ⟨c2, -, -⟩ := openSeg_coords (D.tile z) ε'.2 hxε'
        have hm : m' = ε'.2 + 2 := by
          by_contra hne
          have := hmpos (ε'.2 + 2) (Ne.symm hne)
          linarith
        subst hm
        rw [fin3_add_two_add_two, fin3_add_two_add_one] at hcr
        have hd0 := sub_ne_zero.mpr (pts_ne (D.tile z) (TraceCovering.fin3_succ_ne ε'.2)).symm
        have hgd : g ((D.tile z).pts (ε'.2 + 1) - (D.tile z).pts ε'.2) = 0 := by
          rw [map_sub, h0, h1, sub_self]
        exact cross_ne_of_g g hd0 hgd hgU hcr
      · have := Level2LemmaGReal.two_straight hze hzs sε
        omega
    · obtain ⟨gH, hGH, -⟩ := hHdata iH hrH
      have := card_two hGH gG gH
      rcases hzs with h | h <;> (have := card_one h; omega)
  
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
  have hXad : adF F (Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1)) = adF F F.A + (Nl : ℝ) := by
    rw [adF_Q2 F FC]; linarith
  have hall3 : ∀ k, adF F F.A + (Nl : ℝ) ≤ adF F ((D.tile z).pts k) := by
    intro k
    have hk : (D.tile z).pts k ∈ Set.range (D.tile z).pts := ⟨k, rfl⟩
    rw [ApexPlacement.range_of_flank hmz hUW] at hk
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with h | h | h <;> rw [h]
    · rw [hXad]
    · rw [map_add, hXad, hadU, add_zero]
    · rw [map_add, hXad]; linarith
  obtain ⟨idx, hidx, hE⟩ : ∃ idx : Fin 3, (z, idx) ∈ adChain F (Nl : ℝ) ∧
      EdgeIs D (z, idx) (Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1))
        (Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1) + U) := by
    rcases hUW with ⟨h1, -⟩ | ⟨h1, -⟩
    · have e1 : (D.tile z).pts (mz + 1) = Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1) + U := by
        rw [h1]; abel
      refine ⟨mz, mem_adChain F (by rw [hmz, hXad]) (by rw [e1, map_add, hXad, hadU, add_zero])
        hall3, ?_⟩
      simp only [EdgeIs]; rw [hmz, e1]
    · have e1 : (D.tile z).pts (mz + 2) = Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1) + U := by
        rw [h1]; abel
      have e2 : (D.tile z).pts (mz + 2 + 1) = Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1) := by
        rw [fin3_add_two_add_one]; exact hmz
      refine ⟨mz + 2, mem_adChain F (by rw [e1, map_add, hXad, hadU, add_zero])
        (by rw [e2, hXad]) hall3, ?_⟩
      simp only [EdgeIs]; rw [e1, e2, Set.pair_comm]
  have hUq : Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1) + U
      = Q2 F ((i' : ℝ) + 1 + ℓ / ((e : ℝ) * f)) ((t : ℝ) + 1 - ℓ / ((e : ℝ) * f)) := by
    rw [hUe, vec_smul, Q2_add_eq F (di := ℓ / ((e : ℝ) * f)) (dt := -(ℓ / ((e : ℝ) * f)))
      (by ring) (by ring)]
    congr 1
    try ring
  rw [hUq] at hE
  have hla := hall (z, idx) hidx ℓ hℓ hE
  have hU1 : U = vec F (cb e f) (-1) := by rw [hUe, hla, div_self ha0.ne', one_smul]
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
    have hs2 : cross (vec F (cb e f) (-1)) (vec F (1 + cb e f) (-1)) *
        cross (vec F (cb e f) (-1)) (vec F (-1) 0) < 0 := by
      rw [cross_vec, cross_vec]; linarith only [hK2]
    have hr := ident hmz hUW hU1 (by intro h; rw [h, norm_zero] at hU0n; linarith)
      (by have := side_of_across hS hU0 hside hs2; rwa [hU1] at this)
      (by rw [hWc, norm_V])
      (by rw [hopp, dist_add_vec, show cb e f - (1 + cb e f) = -1 by ring,
        show (-1 : ℝ) - (-1) = 0 by ring, norm_vec_m10])
    have e1 : Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1) + vec F (cb e f) (-1) = Q2 F ((i' : ℝ) + 1 + 1) t := by
      rw [Q2_add_eq F (di := 1) (dt := -1) (by ring) (by ring)]; congr 1; ring
    have e2 : Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1) + vec F (1 + cb e f) (-1)
        = Q2 F ((i' : ℝ) + 1 + 1) ((t : ℝ) + 1) := by
      rw [Q2_add_eq F (di := 1) (dt := 0) (by ring) (by ring), add_zero]
    refine ⟨z, ?_⟩
    rw [hr, e1, e2, D_eq F FC]; push_cast
    ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  · exfalso
    rcases hcase with ⟨g, d, ⟨ε', hε', hxε'⟩, -⟩ | ⟨iH, hrH⟩
    · have sε := straight_count hxε'
      have := card_two hzG hz gG
      rcases sε with h | h <;> (have := card_one h; omega)
    · obtain ⟨gH, hGH, rH⟩ := hHdata iH hrH
      have hzH : z ≠ iH := ne_of_flank_Q2 F FC hmz hUW hS hU0 rH (d1 := -cb e f) (e1 := 1) (d2 := 1)
        (e2 := 0) (by ring) (by ring) (by ring) (by ring)
        (fun S' hS' h1 h2 => by linarith) (fun S' hS' h1 h2 => by linarith)
      have := card_three hzG hzH hGH hz gG gH
      omega

theorem ad_march (L : LFrame F) (Nl i0 q : ℕ) (hi0 : 1 ≤ i0) (hiN : i0 + q ≤ Nl)
    (hall : ∀ ε ∈ adChain F (Nl : ℝ), ∀ s ℓ : ℝ, 0 < ℓ → 0 ≤ s → s < q →
      EdgeIs D ε (Q2 F ((i0 : ℝ) + s) ((Nl : ℝ) - i0 - s))
        (Q2 F ((i0 : ℝ) + s + ℓ / ((e : ℝ) * f)) ((Nl : ℝ) - i0 - s - ℓ / ((e : ℝ) * f))) →
      ℓ = (e : ℝ) * f)
    (hint : ∀ i t, i0 ≤ i → i < i0 + q → i + t + 1 = Nl →
      Q2 F (i : ℝ) ((t : ℝ) + 1) ∈ interior D.target.carrier)
    (hUp : ∀ i t, i0 ≤ i → i < i0 + q → i + t + 1 = Nl → Present D (T2c F i t))
    (hDn : ∀ i t, i0 ≤ i + 1 → i + 1 < i0 + q → i + t + 2 = Nl → Present D (Kc F i t))
    (hY : ∃ g : Plane →ₗ[ℝ] ℝ, ∃ d : ℝ,
      TraceCovering.Straddled D.toDissection g d (Q2 F (i0 : ℝ) ((Nl : ℝ) - i0)) ∧
        g (vec F (cb e f) (-1)) ≠ 0) :
    ∀ i t, i0 ≤ i → i < i0 + q → i + t + 1 = Nl → Present D (Kc F i t) := by
  have key : ∀ n, ∀ i t, i = i0 + n → i < i0 + q → i + t + 1 = Nl → Present D (Kc F i t) := by
    intro n
    induction n with
    | zero =>
      intro i t hi hiq hit
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have hi0R : ((i0 : ℕ) : ℝ) = (i' : ℝ) + 1 := by exact_mod_cast (show i0 = i' + 1 by omega)
      have hitR : (i' : ℝ) + 1 + t + 1 = Nl := by
        exact_mod_cast (show i' + 1 + t + 1 = Nl by omega)
      have hXint : Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1) ∈ interior D.target.carrier := by
        have := hint (i' + 1) t (by omega) hiq hit
        push_cast at this; exact this
      have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
      have hall' : ∀ ε ∈ adChain F (Nl : ℝ), ∀ ℓ : ℝ, 0 < ℓ →
          EdgeIs D ε (Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1))
            (Q2 F ((i' : ℝ) + 1 + ℓ / ((e : ℝ) * f)) ((t : ℝ) + 1 - ℓ / ((e : ℝ) * f))) →
          ℓ = (e : ℝ) * f := by
        intro ε hε ℓ hℓ hE
        apply hall ε hε 0 ℓ hℓ le_rfl hq0
        have e1 : Q2 F ((i0 : ℝ) + 0) ((Nl : ℝ) - i0 - 0) = Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1) := by
          congr 1 <;> linarith
        have e2 : Q2 F ((i0 : ℝ) + 0 + ℓ / ((e : ℝ) * f)) ((Nl : ℝ) - i0 - 0 - ℓ / ((e : ℝ) * f))
            = Q2 F ((i' : ℝ) + 1 + ℓ / ((e : ℝ) * f)) ((t : ℝ) + 1 - ℓ / ((e : ℝ) * f)) := by
          congr 1 <;> linarith
        rw [e1, e2]; exact hE
      have hY' : ∃ g : Plane →ₗ[ℝ] ℝ, ∃ d : ℝ,
          TraceCovering.Straddled D.toDissection g d (Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1)) ∧
            g (vec F (cb e f) (-1)) ≠ 0 := by
        obtain ⟨g, d, hs, hg⟩ := hY
        have e1 : Q2 F (i0 : ℝ) ((Nl : ℝ) - i0) = Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1) := by
          congr 1 <;> linarith
        rw [e1] at hs; exact ⟨g, d, hs, hg⟩
      exact junction F L Nl i' t (by omega) hXint hall' (hUp (i' + 1) t (by omega) hiq hit)
        (hDn i' t (by omega) (by omega) (by omega)) (Or.inl hY')
    | succ n ih =>
      intro i t hi hiq hit
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have hitR : (i' : ℝ) + 1 + t + 1 = Nl := by
        exact_mod_cast (show i' + 1 + t + 1 = Nl by omega)
      have hsR : (i' : ℝ) + 1 = (i0 : ℝ) + ((n : ℝ) + 1) := by
        have : i' + 1 = i0 + (n + 1) := hi
        exact_mod_cast this
      have hXint : Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1) ∈ interior D.target.carrier := by
        have := hint (i' + 1) t (by omega) hiq hit
        push_cast at this; exact this
      have hnq : (n : ℝ) + 1 < q := by exact_mod_cast (show n + 1 < q by omega)
      have hall' : ∀ ε ∈ adChain F (Nl : ℝ), ∀ ℓ : ℝ, 0 < ℓ →
          EdgeIs D ε (Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1))
            (Q2 F ((i' : ℝ) + 1 + ℓ / ((e : ℝ) * f)) ((t : ℝ) + 1 - ℓ / ((e : ℝ) * f))) →
          ℓ = (e : ℝ) * f := by
        intro ε hε ℓ hℓ hE
        apply hall ε hε ((n : ℝ) + 1) ℓ hℓ (by positivity) hnq
        have e1 : Q2 F ((i0 : ℝ) + ((n : ℝ) + 1)) ((Nl : ℝ) - i0 - ((n : ℝ) + 1))
            = Q2 F ((i' : ℝ) + 1) ((t : ℝ) + 1) := by
          congr 1 <;> linarith
        have e2 : Q2 F ((i0 : ℝ) + ((n : ℝ) + 1) + ℓ / ((e : ℝ) * f))
            ((Nl : ℝ) - i0 - ((n : ℝ) + 1) - ℓ / ((e : ℝ) * f))
            = Q2 F ((i' : ℝ) + 1 + ℓ / ((e : ℝ) * f)) ((t : ℝ) + 1 - ℓ / ((e : ℝ) * f)) := by
          congr 1 <;> linarith
        rw [e1, e2]; exact hE
      exact junction F L Nl i' t (by omega) hXint hall' (hUp (i' + 1) t (by omega) hiq hit)
        (hDn i' t (by omega) (by omega) (by omega))
        (Or.inr (ih i' (t + 1) (by omega) (by omega) (by omega)))
  intro i t hi hiq hit
  exact key (i - i0) i t (by omega) hiq hit

def CWInv (F : HFrame D e f α β γ) (j k M : ℕ) : Prop :=
  ∀ i t, i < k → t < j → i + t + 1 ≤ M → Present D (T2c F i t) ∧ Present D (Kc F i t)

structure CWH (F : HFrame D e f α β γ) (j k nX n0 : ℕ) : Prop where
  hj : 1 ≤ j
  hk : 1 ≤ k
  hjX : j ≤ nX
  hX0 : nX ≤ n0
  hk0 : k ≤ n0
  h0k : n0 + 1 ≤ k + j
  seedA : ∃ ε ∈ bandChain F (j : ℝ),
    EdgeIs D ε (Q2 F ((nX : ℝ) - j) j) (Q2 F ((nX : ℝ) - j + bcr e f) j)
  seedB : ∃ ε ∈ rsChain F (k : ℝ), EdgeIs D ε (Q2 F k 0) (Q2 F k (cb e f))
  cells : CWInv F j k n0

theorem D_vertex_int (L : LFrame F) {i t : ℕ} (h : Present D (Kc F i t)) :
    Q2 F ((i : ℝ) + 1) ((t : ℝ) + 1) ∈ interior D.target.carrier := by
  have FC := L.FC
  have hm : Q2 F ((i : ℝ) + 1) ((t : ℝ) + 1) ∈ D.target.carrier := by
    apply mem_of_present h; rw [D_eq F FC]; exact mem3_3
  have := Q2_int_of_mem F FC (i + 1) (t + 1) (by omega) (by push_cast; exact hm)
  push_cast at this; exact this

set_option maxHeartbeats 1000000 in

theorem cw_up (L : LFrame F) {j k nX n0 M : ℕ} (hC : CWH F j k nX n0)
    (IH : ∀ j' < j, ∀ k' nX' n0' : ℕ, ¬ CWH F j' k' nX' n0')
    (hN0 : n0 ≤ M) (hN : M + 2 ≤ k + j) (hI : CWInv F j k M) :
    ∀ i t, i < k → t < j → i + t = M → Present D (T2c F i t) := by
  have FC := L.FC
  intro i t hi ht hit
  have := hC.hjX; have := hC.hX0; have := hC.hk0
  obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, t = b + 1 := ⟨t - 1, by omega⟩
  have hA := (hI a b (by omega) (by omega) (by omega)).2
  have hXint := D_vertex_int F L hA
  rcases slot2 F L a b hXint hA (hI a (b + 1) (by omega) (by omega) (by omega)).1
      (hI (a + 1) b (by omega) (by omega) (by omega)).2
      (hI (a + 1) b (by omega) (by omega) (by omega)).1
      (hI a (b + 1) (by omega) (by omega) (by omega)).2 with h | hSw
  · exact h
  · exfalso
    obtain ⟨ε, hε, hE⟩ := seed_of_Sw F FC _ _ hSw
    have hNR : ((M : ℕ) : ℝ) = (a : ℝ) + 1 + ((b : ℝ) + 1) := by
      rw [← hit]; push_cast; ring
    apply IH (b + 1) ht k M M
    refine ⟨by omega, hC.hk, by omega, le_rfl, by omega, by omega, ?_, hC.seedB, ?_⟩
    · have e1 : ((M : ℝ) - ((b + 1 : ℕ) : ℝ)) = (a : ℝ) + 1 := by push_cast; linarith
      rw [e1]; push_cast; exact ⟨ε, hε, hE⟩
    · intro i' t' hi' ht' hit'
      exact hI i' t' hi' (by omega) hit'

set_option maxHeartbeats 2000000 in

theorem cw_down (L : LFrame F) {j k nX n0 M : ℕ} (hC : CWH F j k nX n0)
    (hN0 : n0 ≤ M) (hN : M + 2 ≤ k + j) (hI : CWInv F j k M)
    (hUp : ∀ i t, i < k → t < j → i + t = M → Present D (T2c F i t)) :
    ∀ i t, i < k → t < j → i + t = M → Present D (Kc F i t) := by
  classical
  have FC := L.FC
  obtain ⟨hcb0, hcb1⟩ := cb_pos F
  have hjX := hC.hjX; have hX0 := hC.hX0; have hk0 := hC.hk0
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by have := hC.hj; omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := hC.hk; omega⟩
  obtain ⟨x0, rfl⟩ : ∃ x0, nX = j' + 1 + x0 := ⟨nX - (j' + 1), by omega⟩
  obtain ⟨a0, hNa⟩ : ∃ a0, M = j' + 1 + a0 := ⟨M - (j' + 1), by omega⟩
  obtain ⟨w0, hNw⟩ : ∃ w0, M = k' + 1 + w0 := ⟨M - (k' + 1), by omega⟩
  
  have hDY := (hI a0 j' (by omega) (by omega) (by omega)).2
  have hDW := (hI k' w0 (by omega) (by omega) (by omega)).2
  have hYint := D_vertex_int F L hDY
  have hWint := D_vertex_int F L hDW
  have hYle := Q2_le F FC (interior_subset hYint)
  have hWle := Q2_le F FC (interior_subset hWint)
  have hYne := O2 F (a0 + 1) (j' + 1) (by omega)
  have hWne := O2 F (k' + 1) (w0 + 1) (by omega)
  push_cast at hYne hWne
  have hYlt : ((j' : ℝ) + 1) + ((a0 : ℝ) + 1) * cb e f < f := lt_of_le_of_ne hYle hYne
  have hWlt : ((w0 : ℝ) + 1) + ((k' : ℝ) + 1) * cb e f < f := lt_of_le_of_ne hWle hWne
  have hNaR : (M : ℝ) = (j' : ℝ) + 1 + a0 := by rw [hNa]; push_cast; ring
  have hNwR : (M : ℝ) = (k' : ℝ) + 1 + w0 := by rw [hNw]; push_cast; ring
  
  have hBY : BStr F ((j' : ℝ) + 1) (Q2 F ((a0 : ℝ) + 1) ((j' : ℝ) + 1)) := by
    have hq1 : 1 ≤ a0 + 1 - x0 := by omega
    have h := band_str F L j' x0 (a0 + 1 - x0) hq1 (by
        have : ((a0 + 1 : ℕ) : ℝ) < f := by push_cast; nlinarith
        have : a0 + 1 < f := by exact_mod_cast this
        omega)
      (by have : ((x0 : ℝ) + ((a0 + 1 - x0 : ℕ) : ℝ)) = (a0 : ℝ) + 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [this]; exact hYlt)
      (fun s hs => (hI (x0 + s) j' (by omega) (by omega) (by omega)).2)
      (by
        obtain ⟨ε, hε, hE⟩ := hC.seedA
        have e1 : (((j' + 1 + x0 : ℕ) : ℝ) - ((j' + 1 : ℕ) : ℝ)) = (x0 : ℝ) := by push_cast; ring
        rw [e1] at hE; push_cast at hε hE; exact ⟨ε, hε, hE⟩)
    have : ((x0 : ℝ) + ((a0 + 1 - x0 : ℕ) : ℝ)) = (a0 : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this] at h; exact h
  
  have hMW : MStr F ((k' : ℝ) + 1) (Q2 F ((k' : ℝ) + 1) ((w0 : ℝ) + 1)) := by
    have h := r_str F L k' (w0 + 1) (by omega) (by
        have : ((w0 + 1 : ℕ) : ℝ) < f := by push_cast; nlinarith
        have : w0 + 1 < f := by exact_mod_cast this
        omega)
      (by push_cast; exact hWlt)
      (fun s hs => (hI k' s (by omega) (by omega) (by omega)).2)
      (by obtain ⟨ε, hε, hE⟩ := hC.seedB; push_cast at hε hE; exact ⟨ε, hε, hE⟩)
    push_cast at h; exact h
  
  have gY : ∃ iA : Fin N, (D.tile iA).localAngle (Q2 F ((a0 : ℝ) + 1) ((j' : ℝ) + 1)) = α := by
    obtain ⟨iA, hrA⟩ := hDY; exact ⟨iA, (D_angles F FC hrA).2.2⟩
  have gW : ∃ iA : Fin N, (D.tile iA).localAngle (Q2 F ((k' : ℝ) + 1) ((w0 : ℝ) + 1)) = α := by
    obtain ⟨iA, hrA⟩ := hDW; exact ⟨iA, (D_angles F FC hrA).2.2⟩
  obtain ⟨iY, gY⟩ := gY
  obtain ⟨iW, gW⟩ := gW
  have hYf : ¬ AStr F ((M + 1 : ℕ) : ℝ) (Q2 F ((a0 : ℝ) + 1) ((j' : ℝ) + 1)) := fun h =>
    no_two_straight F hYint hBY h (ind_ell_ad F FC) gY
  have hWf : ¬ AStr F ((M + 1 : ℕ) : ℝ) (Q2 F ((k' : ℝ) + 1) ((w0 : ℝ) + 1)) := fun h =>
    no_two_straight F hWint hMW h (ind_rho_ad F FC) gW
  
  have hq : 1 ≤ k' - a0 := by omega
  have hseg : ∀ s : ℝ, 0 ≤ s → s ≤ ((k' - a0 : ℕ) : ℝ) →
      Q2 F (((a0 + 1 : ℕ) : ℝ) + s) (((M + 1 : ℕ) : ℝ) - ((a0 + 1 : ℕ) : ℝ) - s)
        ∈ interior D.target.carrier := by
    intro s hs0 hs1
    rw [Nat.cast_sub (by omega)] at hs1
    push_cast at hs1 ⊢
    have hkR : (k' : ℝ) = (a0 : ℝ) + (k' - a0 : ℝ) := by ring
    apply Q2_interior F FC (by positivity) (by linarith) (by linarith)
    have h1 : s * (cb e f - 1) ≤ ((k' : ℝ) - a0) * (cb e f - 1) :=
      mul_le_mul_of_nonneg_right hs1 (by linarith)
    nlinarith
  have hfar := far_word F L (M + 1) (a0 + 1) (k' - a0) hq (by
      have : ((k' + 1 : ℕ) : ℝ) < f := by push_cast; nlinarith
      have : k' + 1 < f := by exact_mod_cast this
      omega) (by omega)
    (fun s hs0 hs1 => hseg s hs0.le hs1.le)
    (fun i t hi1 hi2 hit => hUp i t (by omega) (by omega) (by omega))
    (by
      have : Q2 F (((a0 + 1 : ℕ) : ℝ)) (((M + 1 : ℕ) : ℝ) - ((a0 + 1 : ℕ) : ℝ))
          = Q2 F ((a0 : ℝ) + 1) ((j' : ℝ) + 1) := by push_cast; congr 1; linarith
      rw [this]; exact hYf)
    (by
      have : Q2 F (((a0 + 1 : ℕ) : ℝ) + ((k' - a0 : ℕ) : ℝ))
          (((M + 1 : ℕ) : ℝ) - ((a0 + 1 : ℕ) : ℝ) - ((k' - a0 : ℕ) : ℝ))
          = Q2 F ((k' : ℝ) + 1) ((w0 : ℝ) + 1) := by
        rw [Nat.cast_sub (by omega)]; push_cast; congr 1 <;> linarith
      rw [this]; exact hWf)
  have hmarch := ad_march F L (M + 1) (a0 + 1) (k' - a0) (by omega) (by omega) hfar
    (fun i t hi1 hi2 hit => by
      have h := hseg ((i : ℝ) - ((a0 + 1 : ℕ) : ℝ)) (by
          have : ((a0 + 1 : ℕ) : ℝ) ≤ i := by exact_mod_cast hi1
          linarith) (by
          rw [Nat.cast_sub (by omega)]
          have : (i : ℝ) < ((a0 + 1 + (k' - a0) : ℕ) : ℝ) := by exact_mod_cast hi2
          rw [Nat.cast_add, Nat.cast_sub (by omega)] at this
          push_cast at this ⊢; linarith)
      have hitR : (i : ℝ) + t + 1 = (M : ℝ) + 1 := by exact_mod_cast hit
      convert h using 2 <;> push_cast <;> linarith)
    (fun i t hi1 hi2 hit => hUp i t (by omega) (by omega) (by omega))
    (fun i t hi1 hi2 hit => (hI i t (by omega) (by omega) (by omega)).2)
    ⟨-(ellF F), -(ellF F F.A + ((j' : ℝ) + 1)), by
      have : Q2 F (((a0 + 1 : ℕ) : ℝ)) (((M + 1 : ℕ) : ℝ) - ((a0 + 1 : ℕ) : ℝ))
          = Q2 F ((a0 : ℝ) + 1) ((j' : ℝ) + 1) := by push_cast; congr 1; linarith
      rw [this]; exact hBY, by
      rw [LinearMap.neg_apply, ellF_vec F FC]; intro h; linarith⟩
  intro i t hi ht hit
  exact hmarch i t (by omega) (by omega) (by omega)

set_option maxHeartbeats 1000000 in

theorem cw_apex (L : LFrame F) {j k nX n0 : ℕ} (hC : CWH F j k nX n0)
    (hI : CWInv F j k (k + j - 1)) : False := by
  classical
  have FC := L.FC
  obtain ⟨hcb0, hcb1⟩ := cb_pos F
  have hjX := hC.hjX; have hX0 := hC.hX0; have hk0 := hC.hk0; have h0k := hC.h0k
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by have := hC.hj; omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by have := hC.hk; omega⟩
  obtain ⟨x0, rfl⟩ : ∃ x0, nX = j' + 1 + x0 := ⟨nX - (j' + 1), by omega⟩
  have hDZ := (hI k' j' (by omega) (by omega) (by omega)).2
  have hZint := D_vertex_int F L hDZ
  have hZle := Q2_le F FC (interior_subset hZint)
  have hZne := O2 F (k' + 1) (j' + 1) (by omega)
  push_cast at hZne
  have hZlt : ((j' : ℝ) + 1) + ((k' : ℝ) + 1) * cb e f < f := lt_of_le_of_ne hZle hZne
  have hBZ : BStr F ((j' : ℝ) + 1) (Q2 F ((k' : ℝ) + 1) ((j' : ℝ) + 1)) := by
    have h := band_str F L j' x0 (k' + 1 - x0) (by omega) (by
        have : ((k' + 1 : ℕ) : ℝ) < f := by push_cast; nlinarith
        have : k' + 1 < f := by exact_mod_cast this
        omega)
      (by have : ((x0 : ℝ) + ((k' + 1 - x0 : ℕ) : ℝ)) = (k' : ℝ) + 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [this]; exact hZlt)
      (fun s hs => (hI (x0 + s) j' (by omega) (by omega) (by omega)).2)
      (by
        obtain ⟨ε, hε, hE⟩ := hC.seedA
        have e1 : (((j' + 1 + x0 : ℕ) : ℝ) - ((j' + 1 : ℕ) : ℝ)) = (x0 : ℝ) := by push_cast; ring
        rw [e1] at hE; push_cast at hε hE; exact ⟨ε, hε, hE⟩)
    have : ((x0 : ℝ) + ((k' + 1 - x0 : ℕ) : ℝ)) = (k' : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this] at h; exact h
  have hMZ : MStr F ((k' : ℝ) + 1) (Q2 F ((k' : ℝ) + 1) ((j' : ℝ) + 1)) := by
    have h := r_str F L k' (j' + 1) (by omega) (by
        have : ((j' + 1 : ℕ) : ℝ) < f := by push_cast; nlinarith
        have : j' + 1 < f := by exact_mod_cast this
        omega)
      (by push_cast; exact hZlt)
      (fun s hs => (hI k' s (by omega) (by omega) (by omega)).2)
      (by obtain ⟨ε, hε, hE⟩ := hC.seedB; push_cast at hε hE; exact ⟨ε, hε, hE⟩)
    push_cast at h; exact h
  obtain ⟨iA, hrA⟩ := hDZ
  exact no_two_straight F hZint hBZ hMZ (ind_ell_rho F FC) (D_angles F FC hrA).2.2

theorem cw_frame (L : LFrame F) : ∀ j k nX n0 : ℕ, ¬ CWH F j k nX n0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  intro k nX n0 hC
  have h0k := hC.h0k
  have hk0 := hC.hk0
  have key : ∀ d, n0 + d + 1 ≤ k + j → CWInv F j k (n0 + d) := by
    intro d
    induction d with
    | zero => intro _; rw [Nat.add_zero]; exact hC.cells
    | succ d ih =>
      intro hd
      have hI := ih (by omega)
      have hUp := cw_up F L hC (fun j' hj' k' nX' n0' => IH j' hj' k' nX' n0') (by omega)
        (by omega) hI
      have hDn := cw_down F L hC (by omega) (by omega) hI hUp
      intro i t hi ht hit
      rcases Nat.lt_or_ge (i + t + 1) (n0 + d + 1) with hlt | hge
      · exact hI i t hi ht (by omega)
      · exact ⟨hUp i t hi ht (by omega), hDn i t hi ht (by omega)⟩
  have hfin := key (k + j - 1 - n0) (by omega)
  rw [show n0 + (k + j - 1 - n0) = k + j - 1 by omega] at hfin
  exact cw_apex F L hC hfin

theorem cw_real_all {kk : Fin 3} (h : ApexFrameReal.M1Data D e f α β γ kk)
    (FC : ApexPlacement.FrameCoords F) : ∀ j k nX n0 : ℕ, ¬ CWH F j k nX n0 :=
  cw_frame F (lframe_real F h FC)

theorem cw_real {kk : Fin 3} (h : ApexFrameReal.M1Data D e f α β γ kk) :
    ∃ F : Erdos634.Draft.HalfTurnR3R4Glue.HFrame D e f α β γ, ApexPlacement.FrameCoords F ∧
      ∀ j k nX n0 : ℕ, ¬ CWH F j k nX n0 := by
  obtain ⟨F, FC⟩ := ApexLegWord.exists_hframe_coords_m1 D h.hco h.he h.hef h.hM h.hAng kk
    h.hcorner h.hβ1 h.hβ2 h.hleg1 h.hleg2 h.hbase
  exact ⟨F, FC, cw_real_all F h FC⟩

end Erdos634.Draft.RowWallReal
end PackMod_53_01

section PackMod_53_02
open scoped BigOperators

namespace Erdos634.LemmaSAll

open Erdos634.LemmaS (relSpace trivSpace)

theorem lemmaS : Erdos634.CaseA.R0c.LemmaSStatement := by
  intro n a hpos hsum hgcd p hp hp7 hpn
  haveI : Fact p.Prime := ⟨hp⟩
  have hn0 : n ≠ 0 := by
    have := hpos 0; rw [← hsum, Fin.sum_univ_three]; omega
  obtain ⟨r, m, rfl, hr, hpm, hm0⟩ : ∃ r m : ℕ, n = p ^ r * m ∧ 1 ≤ r ∧ ¬ p ∣ m ∧ m ≠ 0 :=
    ⟨n.factorization p, n / p ^ n.factorization p, (Nat.ordProj_mul_ordCompl_eq_self n p).symm,
      (hp.dvd_iff_one_le_factorization hn0).1 hpn, Nat.not_dvd_ordCompl hp hn0,
      (Nat.ordCompl_pos p hn0).ne'⟩
  haveI : NeZero m := ⟨hm0⟩
  by_cases hm4 : (HMod.hMod (m) (4)) = 2
  · exact Erdos634.LemmaSEven.lemmaS_even hp7 hr hpm hm4 a hpos hsum hgcd
  · exact Erdos634.LemmaSOddAll.lemmaS_oddAll hp7 hr hpm hm4 a hpos hsum hgcd

theorem r0c {N : ℕ} (D : Erdos634.Geometry.CongruentDissection N)
    (hrat : ∀ k, ∃ q : ℚ, D.model.angleAt k = q * Real.pi)
    (hp : N.Prime) (h4 : (HMod.hMod (N) (4)) = 3) (h3 : 3 < N) : False :=
  Erdos634.CaseA.R0c.r0c_of_lemmaS lemmaS D hrat hp h4 h3

theorem witness_odd : relSpace 35 ![1, 8, 26] = trivSpace 35 ![1, 8, 26] :=
  lemmaS 35 ![1, 8, 26] (by intro i; fin_cases i <;> decide) (by simp [Fin.sum_univ_three])
    (by decide) 7 (by norm_num) le_rfl (by norm_num)

theorem witness_even : relSpace 70 ![3, 33, 34] = trivSpace 70 ![3, 33, 34] :=
  lemmaS 70 ![3, 33, 34] (by intro i; fin_cases i <;> decide) (by simp [Fin.sum_univ_three])
    (by decide) 7 (by norm_num) le_rfl (by norm_num)

theorem witness_even_finite : relSpace 66 ![5, 23, 38] = trivSpace 66 ![5, 23, 38] :=
  lemmaS 66 ![5, 23, 38] (by intro i; fin_cases i <;> decide) (by simp [Fin.sum_univ_three])
    (by decide) 11 (by norm_num) (by norm_num) (by norm_num)

theorem witness_r0c_hyps :
    (∀ k, ∃ q : ℚ, Erdos634.Draft.CaseALemmaHPiFour.dissection.model.angleAt k = q * Real.pi) ∧
      (7 : ℕ).Prime ∧ (HMod.hMod (7) (4)) = 3 ∧ 3 < 7 :=
  ⟨Erdos634.CaseA.R0c.hrat_witness, by norm_num, by norm_num, by norm_num⟩

end Erdos634.LemmaSAll
end PackMod_53_02

section PackMod_53_03
namespace Erdos634.Draft.RowWallReal

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.HalfTurnR3R4
open Erdos634.Draft.HalfTurnR3R4Glue Erdos634.Draft.CornerAdjacency
open Erdos634.Draft.HalfTurnR3R4Order Erdos634.Draft.MirrorStripR2Real
open Erdos634.Draft.HalfTurnR4Real

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ}
variable (F : HFrame D e f α β γ)

theorem Vk_Q2 (FC : ApexPlacement.FrameCoords F) (k : ℕ) : F.Vk k = Q2 F k 0 := by
  rw [Vk_eq F FC]; simp only [Q2]; congr 1; ring

theorem h_vec (p q : ℝ) : F.h (vec F p q) = p * F.h (w F) + q * F.h (v F) := by
  simp only [vec, map_add, map_smul, smul_eq_mul]

theorem h_eq_ellF (FC : ApexPlacement.FrameCoords F) (x : Plane) :
    F.h x = F.h (w F) * ellF F x := by
  have hVA : F.h (vec F (1 + cb e f) (-1)) = 0 := by
    rw [← VA_vec F FC, F.hV, add_sub_cancel_left, map_smul, F.hhuR, smul_zero]
  rw [h_vec] at hVA
  rw [vec_coords F FC x, h_vec, ellF_vec F FC]
  linear_combination (-(rho F x)) * hVA

theorem hw_ne : F.h (w F) ≠ 0 := F.hw_neg.ne

theorem ind_h_ad (FC : ApexPlacement.FrameCoords F) :
    ∀ x : Plane, (-F.h) x = 0 → (-(adF F)) x = 0 → x = 0 := by
  intro x h1 h2
  apply ind_ell_ad F FC x _ h2
  rw [LinearMap.neg_apply, neg_eq_zero, h_eq_ellF F FC] at h1
  rw [LinearMap.neg_apply, neg_eq_zero]
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd h (hw_ne F)
  · exact h

include F in

theorem no_two_straight_b {x : Plane} (hx : x ∈ interior D.target.carrier)
    {g1 g2 : Plane →ₗ[ℝ] ℝ} {d1 d2 : ℝ}
    (h1 : TraceCovering.Straddled D.toDissection g1 d1 x)
    (h2 : TraceCovering.Straddled D.toDissection g2 d2 x)
    (hind : ∀ v : Plane, g1 v = 0 → g2 v = 0 → v = 0)
    {iB : Fin N} (hB : (D.tile iB).localAngle x = β) : False := by
  classical
  obtain ⟨ε1, hε1, hx1⟩ := h1
  obtain ⟨ε2, hε2, hx2⟩ := h2
  obtain ⟨E1, E2⟩ := interior_card_eqs D F.hAng F.hM.hα' F.hM.hβ' F.hM.hγ' hx
  have cB := card_one hB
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

theorem alpha_at_w2 (FC : ApexPlacement.FrameCoords F) {z : Fin N} {mz : Fin 3} {i t : ℝ}
    {U W : Plane} {S : ℝ} (hmz : (D.tile z).pts mz = Q2 F i t)
    (hUW : IsFlankPair (D.tile z) mz (Q2 F i t) U W) (hS : 0 < S)
    (hU0 : vec F 1 0 = S • U)
    (hside : cross (vec F 1 0) W * cross (vec F 1 0) (vec F (-(cb e f)) 1) < 0)
    (hα : (D.tile z).localAngle (Q2 F i t) = α) :
    Set.range (D.tile z).pts = {Q2 F i t, Q2 F (i + 1) t, Q2 F i (t + 1)} ∨
      Set.range (D.tile z).pts = Sw F i t := by
  obtain ⟨ha0, hb0, hc0, hbc, hac⟩ := consts F
  have hK := K_ne F FC
  have hK2 : 0 < ((f : ℝ) ^ 2 * cross (w F) F.uL) * ((f : ℝ) ^ 2 * cross (w F) F.uL) :=
    mul_self_pos.mpr hK
  obtain ⟨hn, hopp⟩ := (corner_dataH F hmz hUW).2 hα
  have hL0 := norm_vec_10 F
  obtain ⟨hcb0, -⟩ := cb_pos F
  obtain ⟨hbr0, -, hbrcb⟩ := bcr_facts F
  rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · 
    left
    have hU : U = vec F 1 0 := by
      rw [flank_eq hS hU0 h1 hL0 hb0, div_self hb0.ne', one_smul]
    have hs2 : cross (vec F 1 0) (vec F (1 + cb e f) (-1)) *
        cross (vec F 1 0) (vec F (-(cb e f)) 1) < 0 := by
      rw [cross_vec, cross_vec]; linarith only [hK2]
    have hr := ident hmz hUW hU (by intro h; rw [h, norm_zero] at hL0; linarith)
      (by have := side_of_across hS hU0 hside hs2; rwa [hU] at this)
      (by rw [h2, norm_V]) (by
        rw [hopp, dist_add_vec, show (1 : ℝ) - (1 + cb e f) = -(cb e f) by ring,
          show (0 : ℝ) - (-1) = 1 by ring,
          show vec F (-(cb e f)) 1 = - vec F (cb e f) (-1) by rw [vec_neg]; norm_num,
          norm_neg, norm_VP])
    have e1 : Q2 F i t + vec F 1 0 = Q2 F i (t + 1) := by
      rw [Q2_add_eq F (di := 0) (dt := 1) (by ring) (by ring), add_zero]
    have e2 : Q2 F i t + vec F (1 + cb e f) (-1) = Q2 F (i + 1) t := by
      rw [Q2_add_eq F (di := 1) (dt := 0) (by ring) (by ring), add_zero]
    rw [hr, e1, e2]
    ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  · 
    right
    have hU : U = vec F (cb e f) 0 := by
      rw [flank_eq hS hU0 h1 hL0 hb0, vec_smul, mul_one, mul_zero, cb]
    have hs2 : cross (vec F 1 0) (vec F (bcr e f * (1 + cb e f)) (-(bcr e f))) *
        cross (vec F 1 0) (vec F (-(cb e f)) 1) < 0 := by
      rw [cross_vec, cross_vec]
      have : 0 < bcr e f * (((f : ℝ) ^ 2 * cross (w F) F.uL) * ((f : ℝ) ^ 2 * cross (w F) F.uL)) :=
        mul_pos hbr0 hK2
      linarith only [this]
    have hUne : vec F (cb e f) 0 ≠ 0 := by
      intro h; rw [← vec_zero F] at h; have := (vec_inj F FC h).1; linarith
    have hWn : ‖vec F (bcr e f * (1 + cb e f)) (-(bcr e f))‖ = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
      rw [show vec F (bcr e f * (1 + cb e f)) (-(bcr e f)) = bcr e f • vec F (1 + cb e f) (-1) by
        rw [vec_smul]; congr 1; ring, norm_smul, norm_V, Real.norm_of_nonneg hbr0.le, bcr,
        div_mul_cancel₀ _ hc0.ne']
    have hr := ident hmz hUW hU hUne
      (by have := side_of_across hS hU0 hside hs2; rwa [hU] at this)
      (by rw [h2, hWn])
      (by
        rw [hopp, dist_add_vec]
        apply (norm_of_sq ha0.le _ (norm_nonneg _)).symm
        rw [norm_vec_sq, bcr, cb]
        have hf0 : (f : ℝ) ≠ 0 := (f_pos' F).ne'
        field_simp; ring)
    have e1 : Q2 F i t + vec F (cb e f) 0 = Q2 F i (t + cb e f) := by
      rw [Q2_add_eq F (di := 0) (dt := cb e f) (by ring) (by ring), add_zero]
    have e2 : Q2 F i t + vec F (bcr e f * (1 + cb e f)) (-(bcr e f)) = Q2 F (i + bcr e f) t := by
      rw [Q2_add_eq F (di := bcr e f) (dt := 0) (by ring) (by ring), add_zero]
    rw [hr, e1, e2, Sw]
    ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]

set_option maxHeartbeats 2000000 in

theorem chain_alpha (L : LFrame F) (M' : ℕ) (hLc : ∀ i ≤ M', Present D (T2c F i 0))
    (hD : Present D (Kc F M' 0)) :
    Present D (T2c F (M' + 1) 0) ∨ Present D (Sw F ((M' : ℝ) + 1) 0) := by
  classical
  have FC := L.FC
  obtain ⟨iU, hrU⟩ := hLc M' le_rfl
  obtain ⟨iD, hrD⟩ := hD
  have gU : (D.tile iU).localAngle (Q2 F ((M' : ℝ) + 1) 0) = β := by
    have := (U_angles F FC hrU).2.1; simp only [Nat.cast_zero] at this; exact this
  have gD : (D.tile iD).localAngle (Q2 F ((M' : ℝ) + 1) 0) = γ := by
    have := (D_angles F FC hrD).1; simp only [Nat.cast_zero] at this; exact this
  have hNm : Q2 F ((M' : ℝ) + 1) 0 ∈ D.target.carrier := by
    apply mem_of_present ⟨iU, hrU⟩; rw [U_eq F FC]; simp only [Nat.cast_zero]; exact mem3_2
  have hNint : Q2 F ((M' : ℝ) + 1) 0 ∈ interior D.target.carrier := by
    have := Q2_int_of_mem F FC (M' + 1) 0 (by omega) (by push_cast; exact hNm)
    push_cast at this; exact this
  have hpier := pierced_of F M' (fun i hi => by rw [Lc_eq F]; exact hLc i hi)
    (by rw [Vk_Q2 F FC]; push_cast; exact hNm)
  rw [Vk_Q2 F FC] at hpier
  push_cast at hpier
  obtain ⟨εp, hεp, hxp⟩ := hpier
  have sp := straight_count hxp
  have rD : Set.range (D.tile iD).pts = {Q2 F ((M' : ℝ) + 1) 0, Q2 F ((M' : ℝ) + 1) 1,
      Q2 F (M' : ℝ) 1} := by
    rw [hrD, D_eq F FC]; simp only [Nat.cast_zero, zero_add]
    ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  obtain ⟨mD, hmD, hflD⟩ := flank_of_range rD
  rw [Q2_sub_eq F (p := 1) (q := 0) (by ring) (by ring),
    Q2_sub_eq F (p := -(cb e f)) (q := 1) (by ring) (by ring)] at hflD
  obtain ⟨z, hzD, hXz, hcz⟩ := flank_neighbour_dissection D.toDissection hNint hmD hflD
  obtain ⟨E1, E2⟩ := interior_card_eqs D F.hAng F.hM.hα' F.hM.hβ' F.hM.hγ' hNint
  have cB := card_one gU
  have cC := card_one gD
  have cS : 1 ≤ ({i | (D.tile i).localAngle (Q2 F ((M' : ℝ) + 1) 0) = Real.pi} : Finset (Fin N)).card
      + ({i | (D.tile i).localAngle (Q2 F ((M' : ℝ) + 1) 0) = 2 * Real.pi} : Finset (Fin N)).card :=
    Level2LemmaGReal.one_straight sp
  rcases hcz with ⟨mz, hmz, U, W, hUW, S, hS, hU0, hside⟩ | ⟨m', -, hmpos, hcr, -⟩
  swap
  · exfalso
    have hznv : ∀ q, (D.tile z).pts q ≠ Q2 F ((M' : ℝ) + 1) 0 := fun q hq =>
      NearBaseVertex.vertex_not_edge _ q hq m' hmpos
    have hzs := localAngle_mem_pi_of_mem (D.tile z) hXz hznv
    by_cases hze : z = εp.1
    · obtain ⟨h0, h1, -⟩ := Dissection.mem_lineChain.mp hεp
      rw [← hze] at hxp h0 h1
      obtain ⟨c2, -, -⟩ := openSeg_coords (D.tile z) εp.2 hxp
      have hm : m' = εp.2 + 2 := by
        by_contra hne
        have := hmpos (εp.2 + 2) (Ne.symm hne)
        linarith
      subst hm
      rw [fin3_add_two_add_two, fin3_add_two_add_one] at hcr
      have hd0 := sub_ne_zero.mpr (pts_ne (D.tile z) (TraceCovering.fin3_succ_ne εp.2)).symm
      have hgd : (-F.h) ((D.tile z).pts (εp.2 + 1) - (D.tile z).pts εp.2) = 0 := by
        rw [map_sub, h0, h1, sub_self]
      have hgw : (-F.h) (vec F 1 0) ≠ 0 := by
        rw [LinearMap.neg_apply, neg_ne_zero, show vec F 1 0 = w F by simp [vec]]
        exact hw_ne F
      exact cross_ne_of_g (-F.h) hd0 hgd hgw hcr
    · have := Level2LemmaGReal.two_straight hze hzs sp
      omega
  have hang := localAngle_at_own_vertex_mem D α β γ F.hM.hα' F.hM.hβ' F.hM.hγ' z mz
  rw [hmz] at hang
  rcases hang with hz | hz | hz
  · rcases alpha_at_w2 F FC hmz hUW hS hU0 hside hz with h | h
    · left; refine ⟨z, ?_⟩; rw [h, U_eq F FC]; push_cast; rfl
    · right; exact ⟨z, h⟩
  · exfalso
    by_cases hzU : z = iU
    · subst hzU
      have rU : Set.range (D.tile z).pts = {Q2 F ((M' : ℝ) + 1) 0, Q2 F (M' : ℝ) 0,
          Q2 F (M' : ℝ) 1} := by
        rw [hrU, U_eq F FC]; simp only [Nat.cast_zero, zero_add]
        ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
      exact ne_of_flank_Q2 F FC hmz hUW hS hU0 rU (d1 := -(1 + cb e f)) (e1 := 1)
        (d2 := -(cb e f)) (e2 := 1) (by ring) (by ring) (by ring) (by ring)
        (fun S' hS' h1 h2 => by linarith) (fun S' hS' h1 h2 => by linarith) rfl
    · have := card_two hzU hz gU
      omega
  · exfalso
    have := card_two hzD hz gD
    omega

theorem seedB_of_Sw (FC : ApexPlacement.FrameCoords F) (i t : ℝ) (hX : Present D (Sw F i t)) :
    ∃ ε ∈ rsChain F i, EdgeIs D ε (Q2 F i t) (Q2 F i (t + cb e f)) := by
  obtain ⟨hbr0, -, -⟩ := bcr_facts F
  obtain ⟨hcb0, -⟩ := cb_pos F
  obtain ⟨iX, hr⟩ := hX
  have hP : Q2 F i t ∈ Set.range (D.tile iX).pts := by rw [hr, Sw]; exact mem3_1
  have hQ : Q2 F i (t + cb e f) ∈ Set.range (D.tile iX).pts := by rw [hr, Sw]; exact mem3_3
  obtain ⟨m, hm⟩ := edge_idx hP hQ (Q2_ne F FC (Or.inr (by intro h; linarith)))
  have hall : ∀ k, rho F ((D.tile iX).pts k) ≤ rho F F.A - i := by
    intro k
    have : (D.tile iX).pts k ∈ Set.range (D.tile iX).pts := ⟨k, rfl⟩
    rw [hr, Sw] at this
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with h | h | h <;> rw [h, rho_Q2 F FC] <;> linarith
  have hmem : ∀ {i1 i2 t1 t2 : ℝ}, i1 = i → i2 = i → (D.tile iX).pts m = Q2 F i1 t1 →
      (D.tile iX).pts (m + 1) = Q2 F i2 t2 → (iX, m) ∈ rsChain F i := by
    intro i1 i2 t1 t2 hi1 hi2 h1 h2
    rw [rsChain, Dissection.mem_lineChain]
    exact ⟨by rw [h1, rho_Q2 F FC, hi1], by rw [h2, rho_Q2 F FC, hi2], hall⟩
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨(iX, m), hmem rfl rfl h1 h2, by simp only [EdgeIs]; rw [h1, h2]⟩
  · exact ⟨(iX, m), hmem rfl rfl h1 h2, by simp only [EdgeIs]; rw [h1, h2, Set.pair_comm]⟩

def P2Inv (F : HFrame D e f α β γ) (j M : ℕ) : Prop :=
  ∀ i t, t < j → i + t + 1 ≤ M → Present D (T2c F i t) ∧ Present D (Kc F i t)

structure P2H (F : HFrame D e f α β γ) (j nX : ℕ) : Prop where
  hj : 1 ≤ j
  hjX : j ≤ nX
  seed : ∃ ε ∈ bandChain F (j : ℝ),
    EdgeIs D ε (Q2 F ((nX : ℝ) - j) j) (Q2 F ((nX : ℝ) - j + bcr e f) j)
  cells : P2Inv F j nX

set_option maxHeartbeats 1000000 in

theorem p2_up (L : LFrame F) {j nX M : ℕ} (hP : P2H F j nX)
    (IH : ∀ j' < j, ∀ nX' : ℕ, ¬ P2H F j' nX') (hM : nX ≤ M) (hI : P2Inv F j M) :
    ∀ i t, t < j → i + t = M → Present D (T2c F i t) := by
  have FC := L.FC
  have hj := hP.hj
  have hjX := hP.hjX
  intro i t ht hit
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · 
    obtain ⟨M', rfl⟩ : ∃ M', i = M' + 1 := ⟨i - 1, by omega⟩
    rcases chain_alpha F L M' (fun i' hi' => (hI i' 0 (by omega) (by omega)).1)
        (hI M' 0 (by omega) (by omega)).2 with h | hSw
    · exact h
    · exfalso
      obtain ⟨ε, hε, hE⟩ := seedB_of_Sw F FC _ _ hSw
      rw [zero_add] at hE
      apply cw_frame F L j (M' + 1) nX (M' + 1)
      refine ⟨hj, by omega, hjX, by omega, le_rfl, by omega, hP.seed, ?_, ?_⟩
      · push_cast; exact ⟨ε, hε, hE⟩
      · intro i' t' hi' ht' hit'
        exact hI i' t' ht' (by omega)
  · 
    obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, t = b + 1 := ⟨t - 1, by omega⟩
    have hA := (hI a b (by omega) (by omega)).2
    have hXint := D_vertex_int F L hA
    rcases slot2 F L a b hXint hA (hI a (b + 1) (by omega) (by omega)).1
        (hI (a + 1) b (by omega) (by omega)).2 (hI (a + 1) b (by omega) (by omega)).1
        (hI a (b + 1) (by omega) (by omega)).2 with h | hSw
    · exact h
    · exfalso
      obtain ⟨ε, hε, hE⟩ := seed_of_Sw F FC _ _ hSw
      have hMR : ((M : ℕ) : ℝ) = (a : ℝ) + 1 + ((b : ℝ) + 1) := by
        rw [← hit]; push_cast; ring
      apply IH (b + 1) ht M
      refine ⟨by omega, by omega, ?_, ?_⟩
      · have e1 : ((M : ℝ) - ((b + 1 : ℕ) : ℝ)) = (a : ℝ) + 1 := by push_cast; linarith
        rw [e1]; push_cast; exact ⟨ε, hε, hE⟩
      · intro i' t' ht' hit'
        exact hI i' t' (by omega) hit'

set_option maxHeartbeats 2000000 in

theorem p2_down (L : LFrame F) {j nX M : ℕ} (hP : P2H F j nX) (hM : nX ≤ M) (hI : P2Inv F j M)
    (hUp : ∀ i t, t < j → i + t = M → Present D (T2c F i t)) :
    ∀ i t, t < j → i + t = M → Present D (Kc F i t) := by
  classical
  have FC := L.FC
  obtain ⟨hcb0, hcb1⟩ := cb_pos F
  have hjX := hP.hjX
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by have := hP.hj; omega⟩
  obtain ⟨x0, rfl⟩ : ∃ x0, nX = j' + 1 + x0 := ⟨nX - (j' + 1), by omega⟩
  obtain ⟨a0, hMa⟩ : ∃ a0, M = j' + 1 + a0 := ⟨M - (j' + 1), by omega⟩
  
  have hDY := (hI a0 j' (by omega) (by omega)).2
  have hYint := D_vertex_int F L hDY
  have hYle := Q2_le F FC (interior_subset hYint)
  have hYne := O2 F (a0 + 1) (j' + 1) (by omega)
  push_cast at hYne
  have hYlt : ((j' : ℝ) + 1) + ((a0 : ℝ) + 1) * cb e f < f := lt_of_le_of_ne hYle hYne
  have hMaR : (M : ℝ) = (j' : ℝ) + 1 + a0 := by rw [hMa]; push_cast; ring
  
  have hUM := hUp M 0 (by omega) (by omega)
  have hRm : Q2 F ((M : ℝ) + 1) 0 ∈ D.target.carrier := by
    apply mem_of_present hUM; rw [U_eq F FC]; simp only [Nat.cast_zero]; exact mem3_2
  have hRint : Q2 F ((M : ℝ) + 1) 0 ∈ interior D.target.carrier := by
    have := Q2_int_of_mem F FC (M + 1) 0 (by omega) (by push_cast; exact hRm)
    push_cast at this; exact this
  have hRle := Q2_le F FC (interior_subset hRint)
  have hRne := O2 F (M + 1) 0 (by omega)
  push_cast at hRne
  have hRlt : (0 : ℝ) + ((M : ℝ) + 1) * cb e f < f := lt_of_le_of_ne hRle hRne
  have hLc : ∀ i ≤ M, Present D (F.Lc i) := by
    intro i hi
    rw [Lc_eq F]
    rcases Nat.lt_or_ge i M with h | h
    · exact (hI i 0 (by omega) (by omega)).1
    · have : i = M := by omega
      rw [this]; exact hUM
  have hpier := pierced_of F M hLc (by rw [Vk_Q2 F FC]; push_cast; exact hRm)
  rw [Vk_Q2 F FC] at hpier
  push_cast at hpier
  
  have hBY : BStr F ((j' : ℝ) + 1) (Q2 F ((a0 : ℝ) + 1) ((j' : ℝ) + 1)) := by
    have h := band_str F L j' x0 (a0 + 1 - x0) (by omega) (by
        have : ((a0 + 1 : ℕ) : ℝ) < f := by push_cast; nlinarith
        have : a0 + 1 < f := by exact_mod_cast this
        omega)
      (by have : ((x0 : ℝ) + ((a0 + 1 - x0 : ℕ) : ℝ)) = (a0 : ℝ) + 1 := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          rw [this]; exact hYlt)
      (fun s hs => (hI (x0 + s) j' (by omega) (by omega)).2)
      (by
        obtain ⟨ε, hε, hE⟩ := hP.seed
        have e1 : (((j' + 1 + x0 : ℕ) : ℝ) - ((j' + 1 : ℕ) : ℝ)) = (x0 : ℝ) := by push_cast; ring
        rw [e1] at hE; push_cast at hε hE; exact ⟨ε, hε, hE⟩)
    have : ((x0 : ℝ) + ((a0 + 1 - x0 : ℕ) : ℝ)) = (a0 : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this] at h; exact h
  
  obtain ⟨iY, hrY⟩ := hDY
  obtain ⟨iR, hrR⟩ := hUM
  have gY := (D_angles F FC hrY).2.2
  have gR : (D.tile iR).localAngle (Q2 F ((M : ℝ) + 1) 0) = β := by
    have := (U_angles F FC hrR).2.1; simp only [Nat.cast_zero] at this; exact this
  have hYf : ¬ AStr F ((M + 1 : ℕ) : ℝ) (Q2 F ((a0 : ℝ) + 1) ((j' : ℝ) + 1)) := fun h =>
    no_two_straight F hYint hBY h (ind_ell_ad F FC) gY
  have hRf : ¬ AStr F ((M + 1 : ℕ) : ℝ) (Q2 F ((M : ℝ) + 1) 0) := fun h =>
    no_two_straight_b F hRint hpier h (ind_h_ad F FC) gR
  
  have hseg : ∀ s : ℝ, 0 ≤ s → s ≤ ((j' + 1 : ℕ) : ℝ) →
      Q2 F (((a0 + 1 : ℕ) : ℝ) + s) (((M + 1 : ℕ) : ℝ) - ((a0 + 1 : ℕ) : ℝ) - s)
        ∈ interior D.target.carrier := by
    intro s hs0 hs1
    push_cast at hs1 ⊢
    apply Q2_interior F FC (by positivity) (by linarith) (by linarith)
    have h1 : 0 ≤ ((j' : ℝ) + 1 - s) * (cb e f - 1) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  have hfar := far_word F L (M + 1) (a0 + 1) (j' + 1) (by omega) (by
      have : ((j' + 1 : ℕ) : ℝ) < f := by push_cast; nlinarith
      have : j' + 1 < f := by exact_mod_cast this
      omega) (by omega)
    (fun s hs0 hs1 => hseg s hs0.le hs1.le)
    (fun i t hi1 hi2 hit => hUp i t (by omega) (by omega))
    (by
      have : Q2 F (((a0 + 1 : ℕ) : ℝ)) (((M + 1 : ℕ) : ℝ) - ((a0 + 1 : ℕ) : ℝ))
          = Q2 F ((a0 : ℝ) + 1) ((j' : ℝ) + 1) := by push_cast; congr 1; linarith
      rw [this]; exact hYf)
    (by
      have : Q2 F (((a0 + 1 : ℕ) : ℝ) + ((j' + 1 : ℕ) : ℝ))
          (((M + 1 : ℕ) : ℝ) - ((a0 + 1 : ℕ) : ℝ) - ((j' + 1 : ℕ) : ℝ))
          = Q2 F ((M : ℝ) + 1) 0 := by
        push_cast; congr 1 <;> linarith
      rw [this]; exact hRf)
  have hmarch := ad_march F L (M + 1) (a0 + 1) (j' + 1) (by omega) (by omega) hfar
    (fun i t hi1 hi2 hit => by
      have h := hseg ((i : ℝ) - ((a0 + 1 : ℕ) : ℝ)) (by
          have : ((a0 + 1 : ℕ) : ℝ) ≤ i := by exact_mod_cast hi1
          linarith) (by
          have : (i : ℝ) < ((a0 + 1 + (j' + 1) : ℕ) : ℝ) := by exact_mod_cast hi2
          push_cast at this ⊢; linarith)
      have hitR : (i : ℝ) + t + 1 = (M : ℝ) + 1 := by exact_mod_cast hit
      convert h using 2 <;> push_cast <;> linarith)
    (fun i t hi1 hi2 hit => hUp i t (by omega) (by omega))
    (fun i t hi1 hi2 hit => (hI i t (by omega) (by omega)).2)
    ⟨-(ellF F), -(ellF F F.A + ((j' : ℝ) + 1)), by
      have : Q2 F (((a0 + 1 : ℕ) : ℝ)) (((M + 1 : ℕ) : ℝ) - ((a0 + 1 : ℕ) : ℝ))
          = Q2 F ((a0 : ℝ) + 1) ((j' : ℝ) + 1) := by push_cast; congr 1; linarith
      rw [this]; exact hBY, by
      rw [LinearMap.neg_apply, ellF_vec F FC]; intro h; linarith⟩
  intro i t ht hit
  exact hmarch i t (by omega) (by omega) (by omega)

theorem p2_frame (L : LFrame F) : ∀ j nX : ℕ, ¬ P2H F j nX := by
  have FC := L.FC
  intro j
  induction j using Nat.strong_induction_on with
  | _ j IH =>
  intro nX hP
  have hj := hP.hj
  have hjX := hP.hjX
  have key : ∀ d, P2Inv F j (nX + d) := by
    intro d
    induction d with
    | zero => rw [Nat.add_zero]; exact hP.cells
    | succ d ih =>
      have hUp := p2_up F L hP (fun j' hj' nX' => IH j' hj' nX') (by omega) ih
      have hDn := p2_down F L hP (by omega) ih hUp
      intro i t ht hit
      rcases Nat.lt_or_ge (i + t + 1) (nX + d + 1) with hlt | hge
      · exact ih i t ht (by omega)
      · exact ⟨hUp i t ht (by omega), hDn i t ht (by omega)⟩
  have hf1 : 1 ≤ f := by have := F.hef; omega
  obtain ⟨iU, hrU⟩ := (key f (nX + f - 1) 0 (by omega) (by omega)).1
  have hm : Q2 F (((nX + f - 1 : ℕ) : ℝ) + 1) 0 ∈ D.target.carrier := by
    apply mem_of_present ⟨iU, hrU⟩; rw [U_eq F FC]; simp only [Nat.cast_zero]; exact mem3_2
  have hle := Q2_le F FC hm
  obtain ⟨-, hcb1⟩ := cb_pos F
  have hcast : ((nX + f - 1 : ℕ) : ℝ) + 1 = (nX : ℝ) + f := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast] at hle
  have hnX : (0 : ℝ) ≤ nX := Nat.cast_nonneg nX
  have hfR : (1 : ℝ) ≤ f := by exact_mod_cast hf1
  nlinarith

theorem p2_real_all {kk : Fin 3} (h : ApexFrameReal.M1Data D e f α β γ kk)
    (FC : ApexPlacement.FrameCoords F) : ∀ j nX : ℕ, ¬ P2H F j nX :=
  p2_frame F (lframe_real F h FC)

theorem p2_real {kk : Fin 3} (h : ApexFrameReal.M1Data D e f α β γ kk) :
    ∃ F : Erdos634.Draft.HalfTurnR3R4Glue.HFrame D e f α β γ, ApexPlacement.FrameCoords F ∧
      ∀ j nX : ℕ, ¬ P2H F j nX := by
  obtain ⟨F, FC⟩ := ApexLegWord.exists_hframe_coords_m1 D h.hco h.he h.hef h.hM h.hAng kk
    h.hcorner h.hβ1 h.hβ2 h.hleg1 h.hleg2 h.hbase
  exact ⟨F, FC, p2_real_all F h FC⟩

end Erdos634.Draft.RowWallReal
end PackMod_53_03

section PackMod_53_04
namespace Erdos634.Draft.RowWallReal

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.HalfTurnR3R4
open Erdos634.Draft.HalfTurnR3R4Glue Erdos634.Draft.CornerAdjacency
open Erdos634.Draft.HalfTurnR3R4Order Erdos634.Draft.MirrorStripR2Real
open Erdos634.Draft.HalfTurnR4Real

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ}
variable (F : HFrame D e f α β γ)

theorem dist_Lam_eq {x y x' y' p q : ℝ} (h1 : x - x' = p) (h2 : y - y' = q) :
    dist (Lam F x y) (Lam F x' y') = ‖vec F p q‖ := by
  rw [dist_Lam, h1, h2]

theorem mirror_ident {X Y Z M C : Plane} (hYZ : Y ≠ Z) (hXC : X ≠ C) (hM : IsMirror X Y Z M)
    (hCY : dist C Y = dist X Y) (hCZ : dist C Z = dist X Z) : M = C := by
  obtain ⟨hMX, hMY, hMZ⟩ := hM
  have hd2 : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hd2 hYZ hXC rfl hCY hMY rfl
      hCZ hMZ with h | h
  · exact absurd h hMX
  · exact h

theorem mirT2_Nq (FC : ApexPlacement.FrameCoords F) (K' : ℕ) (h : MirT2 F (K' + 1) 0) :
    Present D (Nq F (K' + 1)) := by
  obtain ⟨ha0, hb0, hc0, hbc, hac⟩ := consts F
  obtain ⟨hbr0, -, -⟩ := bcr_facts F
  obtain ⟨hcb0, -⟩ := cb_pos F
  obtain ⟨M, hM, hP⟩ := h
  simp only [Nat.cast_zero, zero_mul, add_zero, neg_zero, zero_add, one_mul] at hM hP
  push_cast at hM hP
  have hMe : M = Lam F ((K' : ℝ) + 1) (bcr e f) := by
    refine mirror_ident (Lam_ne F FC (Or.inr (by norm_num)))
      (Lam_ne F FC (Or.inr (by intro h; linarith))) hM ?_ ?_
    · have l1 : dist (Lam F ((K' : ℝ) + 1) (bcr e f)) (Lam F ((K' : ℝ) + 1 + cb e f) (-1))
          = (f : ℝ) ^ 2 := by
        rw [dist_Lam_eq F (p := -(cb e f)) (q := bcr e f + 1) (by ring) (by ring)]
        apply norm_of_sq hc0.le _ (norm_nonneg _)
        rw [norm_vec_sq, bcr, cb]
        have hf0 : (f : ℝ) ≠ 0 := (f_pos' F).ne'
        field_simp; ring
      have r1 : dist (Lam F ((K' : ℝ) + 1 - 1) 0) (Lam F ((K' : ℝ) + 1 + cb e f) (-1))
          = (f : ℝ) ^ 2 := by
        rw [dist_Lam_eq F (p := -(1 + cb e f)) (q := 1) (by ring) (by ring),
          show vec F (-(1 + cb e f)) 1 = - vec F (1 + cb e f) (-1) by rw [vec_neg]; norm_num,
          norm_neg, norm_V]
      rw [l1, r1]
    · have l1 : dist (Lam F ((K' : ℝ) + 1) (bcr e f)) (Lam F ((K' : ℝ) + 1) 0)
          = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
        rw [dist_Lam_eq F (p := 0) (q := bcr e f) (by ring) (by ring), norm_vec_0q F hbr0.le, bcr,
          div_mul_cancel₀ _ hc0.ne']
      have r1 : dist (Lam F ((K' : ℝ) + 1 - 1) 0) (Lam F ((K' : ℝ) + 1) 0)
          = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
        rw [dist_Lam_eq F (p := -1) (q := 0) (by ring) (by ring), norm_vec_m10]
      rw [l1, r1]
  rw [hMe] at hP
  rw [Nq_eq F FC]; push_cast
  rw [show ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 = bcr e f from rfl]
  exact hP

theorem mirUp_seed (FC : ApexPlacement.FrameCoords F) (K' : ℕ) (h : MirUp F K' 0) :
    ∃ ε ∈ bandChain F ((K' : ℝ) + 1),
      EdgeIs D ε (Q2 F 0 ((K' : ℝ) + 1)) (Q2 F (bcr e f) ((K' : ℝ) + 1)) := by
  obtain ⟨ha0, hb0, hc0, hbc, hac⟩ := consts F
  obtain ⟨hbr0, -, hbrcb⟩ := bcr_facts F
  obtain ⟨hcb0, -⟩ := cb_pos F
  obtain ⟨M, hM, hP⟩ := h
  simp only [Nat.cast_zero, zero_add] at hM hP
  have hC : Q2 F (bcr e f) ((K' : ℝ) + 1)
      = Lam F ((K' : ℝ) + 1 + bcr e f * (1 + cb e f)) (-(bcr e f)) := by
    simp only [Q2]; congr 1; ring
  have hMe : M = Q2 F (bcr e f) ((K' : ℝ) + 1) := by
    rw [hC]
    refine mirror_ident (Lam_ne F FC (Or.inr (by norm_num)))
      (Lam_ne F FC (Or.inr (by intro h; linarith))) hM ?_ ?_
    · have l1 : dist (Lam F ((K' : ℝ) + 1 + bcr e f * (1 + cb e f)) (-(bcr e f)))
          (Lam F ((K' : ℝ) + 1) 0) = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
        rw [dist_Lam_eq F (p := bcr e f * (1 + cb e f)) (q := bcr e f * (-1)) (by ring) (by ring),
          ← vec_smul, norm_smul, norm_V, Real.norm_of_nonneg hbr0.le, bcr,
          div_mul_cancel₀ _ hc0.ne']
      have r1 : dist (Lam F (K' : ℝ) 0) (Lam F ((K' : ℝ) + 1) 0) = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
        rw [dist_Lam_eq F (p := -1) (q := 0) (by ring) (by ring), norm_vec_m10]
      rw [l1, r1]
    · have l1 : dist (Lam F ((K' : ℝ) + 1 + bcr e f * (1 + cb e f)) (-(bcr e f)))
          (Lam F (K' : ℝ) 1) = (f : ℝ) ^ 2 := by
        rw [dist_Lam_eq F (p := 1 + bcr e f * (1 + cb e f)) (q := -(bcr e f) - 1) (by ring)
          (by ring)]
        apply norm_of_sq hc0.le _ (norm_nonneg _)
        rw [norm_vec_sq, bcr, cb]
        have hf0 : (f : ℝ) ≠ 0 := (f_pos' F).ne'
        field_simp; ring
      have r1 : dist (Lam F (K' : ℝ) 0) (Lam F (K' : ℝ) 1) = (f : ℝ) ^ 2 := by
        rw [dist_Lam_eq F (p := 0) (q := -1) (by ring) (by ring),
          show vec F 0 (-1) = - vec F 0 1 by rw [vec_neg]; norm_num, norm_neg, norm_vec_01]
      rw [l1, r1]
  rw [hMe] at hP
  obtain ⟨iG, hrG⟩ := hP
  have e0 : Lam F ((K' : ℝ) + 1) 0 = Q2 F 0 ((K' : ℝ) + 1) := by simp [Q2]
  rw [e0] at hrG
  have hPt : Q2 F 0 ((K' : ℝ) + 1) ∈ Set.range (D.tile iG).pts := by rw [hrG]; exact mem3_1
  have hQt : Q2 F (bcr e f) ((K' : ℝ) + 1) ∈ Set.range (D.tile iG).pts := by rw [hrG]; exact mem3_3
  obtain ⟨m, hm⟩ := edge_idx hPt hQt (Q2_ne F FC (Or.inl (by intro h; linarith)))
  have hall : ∀ k, ellF F F.A + ((K' : ℝ) + 1) ≤ ellF F ((D.tile iG).pts k) := by
    intro k
    have : (D.tile iG).pts k ∈ Set.range (D.tile iG).pts := ⟨k, rfl⟩
    rw [hrG] at this
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with h | h | h <;> rw [h]
    · rw [ellF_Q2 F FC]
    · rw [Lam, map_add, ellF_vec F FC]; linarith
    · rw [ellF_Q2 F FC]
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨(iG, m), mem_bandChain F FC h1 h2 hall, by simp only [EdgeIs]; rw [h1, h2]⟩
  · exact ⟨(iG, m), mem_bandChain F FC h1 h2 hall,
      by simp only [EdgeIs]; rw [h1, h2, Set.pair_comm]⟩

theorem Sb_Sw (x : ℝ) : Sb F x = Sw F 0 x := by
  have e1 : Q2 F 0 x = Lam F x 0 := by simp [Q2]
  have e2 : Q2 F (0 + bcr e f) x = Lam F (x + ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 *
      (1 + cb e f)) (-(((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2)) := by
    simp only [Q2, bcr]; congr 1 <;> ring
  have e3 : Q2 F 0 (x + cb e f) = Lam F (x + cb e f) 0 := by simp [Q2]
  rw [Sw, e1, e2, e3]; rfl

theorem T2P_eq (FC : ApexPlacement.FrameCoords F) (K' : ℕ) :
    ({Lam F ((K' : ℝ) + 1) 0, Lam F ((K' : ℝ) + 1 + (1 + cb e f)) (-1), Lam F ((K' : ℝ) + 1 + 1) 0} :
      Set Plane) = T2c F 0 (K' + 1) := by
  rw [U_eq F FC]
  have e1 : Q2 F ((0 : ℕ) : ℝ) ((K' + 1 : ℕ) : ℝ) = Lam F ((K' : ℝ) + 1) 0 := by
    simp only [Q2]; push_cast; congr 1 <;> ring
  have e2 : Q2 F (((0 : ℕ) : ℝ) + 1) ((K' + 1 : ℕ) : ℝ)
      = Lam F ((K' : ℝ) + 1 + (1 + cb e f)) (-1) := by
    simp only [Q2]; push_cast; congr 1 <;> ring
  have e3 : Q2 F ((0 : ℕ) : ℝ) (((K' + 1 : ℕ) : ℝ) + 1) = Lam F ((K' : ℝ) + 1 + 1) 0 := by
    simp only [Q2]; push_cast; congr 1 <;> ring
  rw [e1, e2, e3]

set_option maxHeartbeats 4000000 in

theorem s4_frame (L : LFrame F) (K' : ℕ) (hKf : K' + 3 ≤ f)
    (hKc : ((K' + 1 : ℕ) : ℝ) * (f : ℝ) ^ 2 < (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2))
    (hT2 : ∀ i t, i + t + 1 ≤ K' + 1 → Present D (T2c F i t))
    (hK2 : ∀ i t, i + t + 2 ≤ K' + 1 → Present D (Kc F i t))
    (hUp : ∀ i t, i + t + 1 ≤ K' + 1 → Present D (Up F i t))
    (hDn : ∀ i t, i + t + 2 ≤ K' + 1 → Present D (Dn F i t)) :
    (∀ i t, i + t = K' → Present D (Kc F i t)) ∧
    (∀ i t, i + t = K' → Present D (Dn F i t)) ∧
    (∀ i t, i + t = K' + 1 → i ≤ K' → Present D (T2c F i t)) ∧
    (∀ i t, i + t = K' + 1 → Present D (Up F i t)) := by
  classical
  have FC := L.FC
  obtain ⟨-, hb0, hc0, -, -⟩ := consts F
  have hbc : (0 : ℝ) < ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 := by positivity
  have hKf2 : K' + 2 ≤ f := by omega
  have hcol : ∀ j < K' + 1, Present D (Col F j) := fun j hj => by
    rw [Col_T2c]; exact hT2 0 j (by omega)
  
  obtain ⟨-, had2, had3⟩ := r8_ad F L K' hKf2 hKc hT2 hK2 (hUp K' 0 (by omega))
  have hNK : ¬ MirT2 F (K' + 1) 0 := fun h =>
    pka_frame F L (K' + 1) (by omega) (by omega) hcol (mirT2_Nq F FC K' h)
  have hAD : ∀ i t, i + t = K' → Present D (Kc F i t) := by
    intro i t hit
    rcases had2 i t (by omega) with h | h
    · exact h
    · exact absurd (had3 i t (by omega) h) hNK
  
  have hP2cells : P2Inv F (K' + 1) (K' + 1) := by
    intro i t ht hit
    refine ⟨hT2 i t hit, ?_⟩
    rcases Nat.lt_or_ge (i + t + 2) (K' + 2) with h | h
    · exact hK2 i t (by omega)
    · exact hAD i t (by omega)
  have hP2 : ∀ ε ∈ bandChain F ((K' : ℝ) + 1),
      EdgeIs D ε (Q2 F 0 ((K' : ℝ) + 1)) (Q2 F (bcr e f) ((K' : ℝ) + 1)) → False := by
    intro ε hε hE
    apply p2_frame F L (K' + 1) (K' + 1)
    refine ⟨by omega, le_rfl, ?_, hP2cells⟩
    push_cast
    rw [sub_self, zero_add]
    exact ⟨ε, hε, hE⟩
  
  have hGK : ¬ MirUp F K' 0 := fun h => by
    obtain ⟨ε, hε, hE⟩ := mirUp_seed F FC K' h
    exact hP2 ε hε hE
  obtain ⟨-, hrow2, hrow3⟩ := r8_row F L K' hKf2 hUp hDn (hcol K' (by omega))
  have hROW : ∀ i t, i + t = K' → Present D (Dn F i t) := by
    intro i t hit
    rcases hrow2 i t hit with h | h
    · exact h
    · exact absurd (hrow3 i t hit h) hGK
  
  have hC3 : ∀ i t, i + t + 1 ≤ K' + 1 → Present D (Up F i t) ∧ Present D (Dn F i t) := by
    intro i t hit
    refine ⟨hUp i t hit, ?_⟩
    rcases Nat.lt_or_ge (i + t + 2) (K' + 2) with h | h
    · exact hDn i t (by omega)
    · exact hROW i t (by omega)
  
  obtain ⟨hT2P, hT3P⟩ : Present D (T2c F 0 (K' + 1)) ∧ Present D (Up F (K' + 1) 0) := by
    rcases r8_corner F L K' hKf2 hKc hT2 hK2 hUp hDn with ⟨-, -, h3, h4⟩ | ⟨h, -⟩ | ⟨-, h⟩
    · refine ⟨?_, ?_⟩
      · rcases h3 with h | h
        · rw [T2P_eq F FC K'] at h; exact h
        · exfalso
          rw [Sb_Sw F] at h
          obtain ⟨ε, hε, hE⟩ := seed_of_Sw F FC 0 ((K' : ℝ) + 1) h
          rw [zero_add] at hE
          exact hP2 ε hε hE
      · rcases h4 with h | h
        · exact h
        · 
          exfalso
          obtain ⟨ε, hε, hE⟩ := seed_of_Xs F L _ _ h
          rw [zero_add] at hE
          apply rw_frame F L (K' + 1) (K' + 1) (by omega) le_rfl (by omega)
          refine ⟨fun i t hi ht => hC3 i t ht, ?_, ?_⟩
          · push_cast; exact start_of_edge F L _ _ hbc hε hE
          · push_cast
            exact ⟨ε, hε, 0, le_rfl, by simp, by rw [zero_add]; exact hE⟩
    · exact absurd h hNK
    · exact absurd h hGK
  refine ⟨hAD, hROW, ?_, ?_⟩
  · 
    intro i t hit hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have : t = K' + 1 := by omega
      subst this; exact hT2P
    obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, t = b + 1 := ⟨t - 1, by omega⟩
    have hA := hK2 a b (by omega)
    rcases slot2 F L a b (D_vertex_int F L hA) hA (hT2 a (b + 1) (by omega))
        (hAD (a + 1) b (by omega)) (hT2 (a + 1) b (by omega)) (hAD a (b + 1) (by omega)) with h | hSw
    · exact h
    · 
      exfalso
      obtain ⟨ε, hε, hE⟩ := seed_of_Sw F FC _ _ hSw
      apply p2_frame F L (b + 1) (K' + 1)
      refine ⟨by omega, by omega, ?_, fun i' t' ht' hit' => hP2cells i' t' (by omega) hit'⟩
      have e1 : (((K' + 1 : ℕ) : ℝ) - ((b + 1 : ℕ) : ℝ)) = (a : ℝ) + 1 := by
        have : ((a + 1 + (b + 1) : ℕ) : ℝ) = ((K' + 1 : ℕ) : ℝ) := by rw [hit]
        push_cast at this ⊢; linarith
      rw [e1]; push_cast; exact ⟨ε, hε, hE⟩
  · 
    intro i t hit
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · 
      have : t = K' + 1 := by omega
      subst this
      exact slot_leg F L K' hKf (hUp 0 K' (by omega)) (hROW 0 K' (by omega))
    rcases Nat.eq_zero_or_pos t with rfl | ht0
    · have : i = K' + 1 := by omega
      subst this; exact hT3P
    obtain ⟨a, rfl⟩ : ∃ a, i = a + 1 := ⟨i - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, t = b + 1 := ⟨t - 1, by omega⟩
    rcases slot_int F L a b (by omega) (hDn a b (by omega)) (hUp (a + 1) b (by omega))
        (hROW a (b + 1) (by omega)) (hUp a (b + 1) (by omega)) (hROW (a + 1) b (by omega))
      with h | hXs
    · exact h
    · 
      exfalso
      apply rw_frame F L (a + 1) (K' + 1) (by omega) (by omega) (by omega)
      refine ⟨fun i' t' hi' ht' => hC3 i' t' ht', ?_, ?_⟩
      · exact start_of_up F L (a + 1) (hUp (a + 1) 0 (by omega))
      · obtain ⟨ε, hε, hE⟩ := seed_of_Xs F L _ _ hXs
        refine ⟨ε, by push_cast; exact hε, (b : ℝ) + 1, by positivity, ?_, by push_cast; exact hE⟩
        have : ((a + 1 + (b + 1) : ℕ) : ℝ) = ((K' + 1 : ℕ) : ℝ) := by rw [hit]
        push_cast at this ⊢; linarith

theorem r9_frame (L : LFrame F) (K' : ℕ) (hKf : K' + 3 ≤ f)
    (hKc : ((K' + 1 : ℕ) : ℝ) * (f : ℝ) ^ 2 < (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2))
    (hT2 : ∀ i t, i + t + 1 ≤ K' + 1 → Present D (T2c F i t))
    (hK2 : ∀ i t, i + t + 2 ≤ K' + 1 → Present D (Kc F i t))
    (hUp : ∀ i t, i + t + 1 ≤ K' + 1 → Present D (Up F i t))
    (hDn : ∀ i t, i + t + 2 ≤ K' + 1 → Present D (Dn F i t))
    (hLc : Present D (T2c F (K' + 1) 0)) :
    (∀ i t, i + t + 1 ≤ K' + 2 → Present D (T2c F i t)) ∧
    (∀ i t, i + t + 2 ≤ K' + 2 → Present D (Kc F i t)) ∧
    (∀ i t, i + t + 1 ≤ K' + 2 → Present D (Up F i t)) ∧
    (∀ i t, i + t + 2 ≤ K' + 2 → Present D (Dn F i t)) := by
  obtain ⟨hAD, hROW, hS2, hS3⟩ := s4_frame F L K' hKf hKc hT2 hK2 hUp hDn
  refine ⟨fun i t hit => ?_, fun i t hit => ?_, fun i t hit => ?_, fun i t hit => ?_⟩
  · rcases Nat.lt_or_ge (i + t + 1) (K' + 2) with h | h
    · exact hT2 i t (by omega)
    · rcases Nat.lt_or_ge i (K' + 1) with hi | hi
      · exact hS2 i t (by omega) (by omega)
      · have : i = K' + 1 := by omega
        have ht : t = 0 := by omega
        subst this; subst ht; exact hLc
  · rcases Nat.lt_or_ge (i + t + 2) (K' + 2) with h | h
    · exact hK2 i t (by omega)
    · exact hAD i t (by omega)
  · rcases Nat.lt_or_ge (i + t + 1) (K' + 2) with h | h
    · exact hUp i t (by omega)
    · exact hS3 i t (by omega)
  · rcases Nat.lt_or_ge (i + t + 2) (K' + 2) with h | h
    · exact hDn i t (by omega)
    · exact hROW i t (by omega)

set_option maxHeartbeats 2000000 in

theorem s5_frame (L : LFrame F) (n' : ℕ)
    (hnc : ((n' + 1 : ℕ) : ℝ) * (f : ℝ) ^ 2 < (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2))
    (hnc1 : (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) < ((n' + 2 : ℕ) : ℝ) * (f : ℝ) ^ 2)
    (hT2 : ∀ i t, i + t + 1 ≤ n' + 1 → Present D (T2c F i t))
    (hK2 : ∀ i t, i + t + 2 ≤ n' + 1 → Present D (Kc F i t))
    (hU : Present D (Up F n' 0)) : False := by
  classical
  have FC := L.FC
  obtain ⟨-, hb0, hc0, -, -⟩ := consts F
  obtain ⟨hcb0, hcb1⟩ := cb_pos F
  have hf0 : (0 : ℝ) < f := f_pos' F
  have hnf : n' + 2 ≤ f := by
    have h1 : ((n' + 1 : ℕ) : ℝ) * (f : ℝ) ^ 2 < (f : ℝ) * (f : ℝ) ^ 2 := by
      have : (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) < (f : ℝ) * (f : ℝ) ^ 2 := by
        have : (0 : ℝ) < (e : ℝ) ^ 2 := by
          have : (2 : ℝ) ≤ e := by exact_mod_cast F.he
          positivity
        nlinarith
      linarith
    have h2 : ((n' + 1 : ℕ) : ℝ) < f := lt_of_mul_lt_mul_right h1 (by positivity)
    have : n' + 1 < f := by exact_mod_cast h2
    omega
  have hcol : ∀ j < n' + 1, Present D (Col F j) := fun j hj => by
    rw [Col_T2c]; exact hT2 0 j (by omega)
  obtain ⟨-, had2, had3⟩ := r8_ad F L n' hnf hnc hT2 hK2 hU
  
  have hKn : Present D (Kc F n' 0) := by
    rcases had2 n' 0 (by omega) with h | h
    · exact h
    · exact absurd (mirT2_Nq F FC n' (had3 n' 0 (by omega) h))
        (fun hN => pka_frame F L (n' + 1) (by omega) (by omega) hcol hN)
  
  have hout : ∀ x : Plane, x = Q2 F ((n' : ℝ) + 1 + 1) 0 ∨ x = Q2 F ((n' : ℝ) + 1) (cb e f) →
      x ∉ D.target.carrier := by
    intro x hx hm
    have hle : ((n' : ℝ) + 1 + 1) * cb e f ≤ f := by
      rcases hx with rfl | rfl
      · have := Q2_le F FC hm; linarith
      · have := Q2_le F FC hm; linarith
    have h1 : (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) < ((n' : ℝ) + 1 + 1) * (f : ℝ) ^ 2 := by
      push_cast at hnc1; linarith
    have h2 : ((n' : ℝ) + 1 + 1) * cb e f * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)
        = ((n' : ℝ) + 1 + 1) * (f : ℝ) ^ 2 := by
      rw [cb]; field_simp
    linarith only [h1, h2, mul_le_mul_of_nonneg_right hle hb0.le]
  rcases chain_alpha F L n' (fun i hi => hT2 i 0 (by omega)) hKn with h | h
  · apply hout (Q2 F ((n' : ℝ) + 1 + 1) 0) (Or.inl rfl)
    apply mem_of_present h
    rw [U_eq F FC]; push_cast; exact mem3_2
  · apply hout (Q2 F ((n' : ℝ) + 1) (cb e f)) (Or.inr rfl)
    apply mem_of_present h
    rw [Sw, zero_add]; exact mem3_3

theorem s4_real_all {kk : Fin 3} (h : ApexFrameReal.M1Data D e f α β γ kk)
    (FC : ApexPlacement.FrameCoords F) (K' : ℕ) (hKf : K' + 3 ≤ f)
    (hKc : ((K' + 1 : ℕ) : ℝ) * (f : ℝ) ^ 2 < (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2))
    (hT2 : ∀ i t, i + t + 1 ≤ K' + 1 → Present D (T2c F i t))
    (hK2 : ∀ i t, i + t + 2 ≤ K' + 1 → Present D (Kc F i t))
    (hUp : ∀ i t, i + t + 1 ≤ K' + 1 → Present D (Up F i t))
    (hDn : ∀ i t, i + t + 2 ≤ K' + 1 → Present D (Dn F i t)) :
    (∀ i t, i + t = K' → Present D (Kc F i t)) ∧
    (∀ i t, i + t = K' → Present D (Dn F i t)) ∧
    (∀ i t, i + t = K' + 1 → i ≤ K' → Present D (T2c F i t)) ∧
    (∀ i t, i + t = K' + 1 → Present D (Up F i t)) :=
  s4_frame F (lframe_real F h FC) K' hKf hKc hT2 hK2 hUp hDn

theorem s5_real_all {kk : Fin 3} (h : ApexFrameReal.M1Data D e f α β γ kk)
    (FC : ApexPlacement.FrameCoords F) (n' : ℕ)
    (hnc : ((n' + 1 : ℕ) : ℝ) * (f : ℝ) ^ 2 < (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2))
    (hnc1 : (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) < ((n' + 2 : ℕ) : ℝ) * (f : ℝ) ^ 2)
    (hT2 : ∀ i t, i + t + 1 ≤ n' + 1 → Present D (T2c F i t))
    (hK2 : ∀ i t, i + t + 2 ≤ n' + 1 → Present D (Kc F i t))
    (hU : Present D (Up F n' 0)) : False :=
  s5_frame F (lframe_real F h FC) n' hnc hnc1 hT2 hK2 hU

end Erdos634.Draft.RowWallReal
end PackMod_53_04

section PackMod_53_05
namespace Erdos634.Draft.RowWallReal

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.HalfTurnR3R4
open Erdos634.Draft.HalfTurnR3R4Glue Erdos634.Draft.CornerAdjacency
open Erdos634.Draft.HalfTurnR3R4Order Erdos634.Draft.MirrorStripR2Real
open Erdos634.Draft.HalfTurnR4Real

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ}
variable (F : HFrame D e f α β γ)

def PiK (F : HFrame D e f α β γ) (K : ℕ) : Prop :=
  (∀ i t, i + t + 1 ≤ K → Present D (T2c F i t)) ∧ (∀ i t, i + t + 2 ≤ K → Present D (Kc F i t)) ∧
    (∀ i t, i + t + 1 ≤ K → Present D (Up F i t)) ∧ (∀ i t, i + t + 2 ≤ K → Present D (Dn F i t))

theorem pi_one : PiK F 1 := by
  refine ⟨fun i t hit => ?_, fun i t hit => by omega, fun i t hit => ?_, fun i t hit => by omega⟩
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ t = 0 := by omega
    have : T2c F 0 0 = {F.A, F.V, F.P} := by simp [T2c]
    rw [this]; exact F.hT2
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ t = 0 := by omega
    have : Up F 0 0 = {F.A, F.P, F.A + ((f : ℝ) ^ 2) • F.uL} := by
      simp only [Up, Nat.cast_zero, zero_add]
      rw [Lam_zero_zero, ← P_eq F]
      simp [Lam, vec, v]
    rw [this]; exact F.hT3

include F in

theorem chain_length : ∃ n' : ℕ,
    ((n' + 1 : ℕ) : ℝ) * (f : ℝ) ^ 2 < (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) ∧
      (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) < ((n' + 2 : ℕ) : ℝ) * (f : ℝ) ^ 2 := by
  have he := F.he
  have hef := F.hef
  obtain ⟨b, hb⟩ : ∃ b, b + e ^ 2 = f ^ 2 :=
    ⟨f ^ 2 - e ^ 2, Nat.sub_add_cancel (Nat.pow_le_pow_left (by omega) 2)⟩
  have hbR : (b : ℝ) = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
    have : ((b + e ^ 2 : ℕ) : ℝ) = ((f ^ 2 : ℕ) : ℝ) := by rw [hb]
    push_cast at this; linarith
  have hf4 : 4 ≤ f := by omega
  have hf2 : 0 < f ^ 2 := by positivity
  
  have hndvd : ∀ m : ℕ, m * f ^ 2 ≠ f * b := by
    intro m hm
    have h2 : m * f = b := by
      have : f * (m * f) = f * b := by rw [← hm]; ring
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have h4 : e ^ 2 + m * f = f * f := by
      have : f ^ 2 = f * f := by ring
      omega
    have h5 : f ∣ e ^ 2 + m * f := by rw [h4]; exact dvd_mul_right f f
    have h3 : f ∣ e ^ 2 := by
      have := Nat.dvd_sub h5 (dvd_mul_left f m)
      simpa using this
    have hcop : Nat.Coprime f (e ^ 2) := Nat.Coprime.pow_right 2 F.hco.symm
    have := Nat.Coprime.eq_one_of_dvd hcop h3
    omega
  
  have hfb : f < b := by
    have h1 : e ^ 2 + 4 * f ≤ f ^ 2 + 4 := by nlinarith
    omega
  have hCB : f ^ 2 < f * b := by
    calc f ^ 2 = f * f := by ring
      _ < f * b := Nat.mul_lt_mul_of_pos_left hfb (by omega)
  obtain ⟨n', hn'⟩ : ∃ n', (f * b) / f ^ 2 = n' + 1 := ⟨(f * b) / f ^ 2 - 1, by
    have : 1 ≤ (f * b) / f ^ 2 := (Nat.le_div_iff_mul_le hf2).mpr (by omega)
    omega⟩
  have hlo : (n' + 1) * f ^ 2 ≤ f * b := by rw [← hn']; exact Nat.div_mul_le_self _ _
  have hhi : f * b < (n' + 2) * f ^ 2 := by
    have := Nat.lt_div_mul_add (a := f * b) hf2
    rw [hn'] at this
    have e1 : (n' + 1) * f ^ 2 + f ^ 2 = (n' + 2) * f ^ 2 := by ring
    omega
  have hlt : (n' + 1) * f ^ 2 < f * b := lt_of_le_of_ne hlo (hndvd _)
  refine ⟨n', ?_, ?_⟩
  · have : (((n' + 1) * f ^ 2 : ℕ) : ℝ) < ((f * b : ℕ) : ℝ) := by exact_mod_cast hlt
    push_cast at this; rw [hbR] at this; push_cast; linarith
  · have : ((f * b : ℕ) : ℝ) < (((n' + 2) * f ^ 2 : ℕ) : ℝ) := by exact_mod_cast hhi
    push_cast at this; rw [hbR] at this; push_cast; linarith

set_option maxHeartbeats 1000000 in

theorem lc_phase (L : LFrame F) (n' : ℕ)
    (hnc : ((n' + 1 : ℕ) : ℝ) * (f : ℝ) ^ 2 < (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2))
    (hnc1 : (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) < ((n' + 2 : ℕ) : ℝ) * (f : ℝ) ^ 2) :
    ∃ k' : ℕ, k' < n' ∧ PiK F (k' + 1) ∧ Present D (Sw F ((k' : ℝ) + 1) 0) := by
  by_contra hno
  push Not at hno
  obtain ⟨-, hb0, hc0, -, -⟩ := consts F
  have hnf : n' + 2 ≤ f := by
    have h1 : ((n' + 1 : ℕ) : ℝ) * (f : ℝ) ^ 2 < (f : ℝ) * (f : ℝ) ^ 2 := by
      have : (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) < (f : ℝ) * (f : ℝ) ^ 2 := by
        have : (0 : ℝ) < (e : ℝ) ^ 2 := by
          have : (2 : ℝ) ≤ e := by exact_mod_cast F.he
          positivity
        have : (0 : ℝ) < f := f_pos' F
        nlinarith
      linarith
    have h2 : ((n' + 1 : ℕ) : ℝ) < f := lt_of_mul_lt_mul_right h1 (by positivity)
    have : n' + 1 < f := by exact_mod_cast h2
    omega
  have key : ∀ k', k' ≤ n' → PiK F (k' + 1) := by
    intro k'
    induction k' with
    | zero => intro _; exact pi_one F
    | succ k ih =>
      intro hk
      obtain ⟨hT2, hK2, hUp, hDn⟩ := ih (by omega)
      have hKc : ((k + 1 : ℕ) : ℝ) * (f : ℝ) ^ 2 < (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) := by
        have : ((k + 1 : ℕ) : ℝ) ≤ ((n' + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ n' + 1)
        nlinarith
      obtain ⟨hAD, -, -, -⟩ := s4_frame F L k (by omega) hKc hT2 hK2 hUp hDn
      rcases chain_alpha F L k (fun i hi => hT2 i 0 (by omega)) (hAD k 0 (by omega)) with h | h
      · exact r9_frame F L k (by omega) hKc hT2 hK2 hUp hDn h
      · exact absurd h (hno k (by omega) ⟨hT2, hK2, hUp, hDn⟩)
  obtain ⟨hT2, hK2, hUp, -⟩ := key n' le_rfl
  exact s5_frame F L n' hnc hnc1 hT2 hK2 (hUp n' 0 (by omega))

theorem lc_phase_real {kk : Fin 3} (h : ApexFrameReal.M1Data D e f α β γ kk) :
    ∃ F : HFrame D e f α β γ, ApexPlacement.FrameCoords F ∧ ∃ n' : ℕ,
      ((n' + 1 : ℕ) : ℝ) * (f : ℝ) ^ 2 < (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) ∧
      (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) < ((n' + 2 : ℕ) : ℝ) * (f : ℝ) ^ 2 ∧
      ∃ k' : ℕ, k' < n' ∧ PiK F (k' + 1) ∧ Present D (Sw F ((k' : ℝ) + 1) 0) := by
  obtain ⟨F, FC⟩ := ApexLegWord.exists_hframe_coords_m1 D h.hco h.he h.hef h.hM h.hAng kk
    h.hcorner h.hβ1 h.hβ2 h.hleg1 h.hleg2 h.hbase
  obtain ⟨n', hnc, hnc1⟩ := chain_length F
  exact ⟨F, FC, n', hnc, hnc1, lc_phase F (lframe_real F h FC) n' hnc hnc1⟩

end Erdos634.Draft.RowWallReal
end PackMod_53_05

