import Conjectures.Erdos.P634.Part13
import Conjectures.Erdos.P634.Part15
import Conjectures.Erdos.P634.Part49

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

section PackMod_50_01
namespace Erdos634.Draft.RowWallReal

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.HalfTurnR3R4
open Erdos634.Draft.HalfTurnR3R4Glue Erdos634.Draft.CornerAdjacency
open Erdos634.Draft.HalfTurnR3R4Order Erdos634.Draft.MirrorStripR2Real
open Erdos634.Draft.HalfTurnR4Real

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ}
variable (F : HFrame D e f α β γ)

set_option maxHeartbeats 1000000 in

theorem row_all_gen (L : LFrame F) (J T : ℕ) (hJ : 1 ≤ J) (hjd : J + T + 1 ≤ f)
    (hUp : ∀ i t, i < J → i + t + 1 = J + T → Present D (Up F i t))
    (hs0 : ¬ TraceCovering.Straddled D.toDissection (-(lev F)) (-(lev F F.A + ((J : ℝ) + T)))
      (Lam F (J : ℝ) (T : ℝ))) :
    ∀ ε ∈ rowChain F ((J : ℝ) + T), ∀ p q ℓ : ℝ, 0 < ℓ → p ≤ (J : ℝ) →
      p + q = (J : ℝ) + T →
      EdgeIs D ε (Lam F p q) (Lam F (p - ℓ / ((e : ℝ) * f)) (q + ℓ / ((e : ℝ) * f))) →
      ℓ = (e : ℝ) * f := by
  classical
  have FC := L.FC
  obtain ⟨ha0, hb0, hc0, hbc, hac⟩ := consts F
  have hR : (J : ℝ) + T + 1 ≤ f := by exact_mod_cast hjd
  have hJR : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hur1 : ‖(1 / ((e : ℝ) * f)) • vec F (-1) 1‖ = 1 := by
    rw [norm_smul, norm_vec_m11, Real.norm_of_nonneg (by positivity), one_div_mul_cancel ha0.ne']
  have hur0 := TraceCovering.ne_zero_of_norm hur1
  have hlev_ur : lev F ((1 / ((e : ℝ) * f)) • vec F (-1) 1) = 0 := by
    rw [map_smul, lev_vec F FC]; simp
  have hg : lev F ≠ 0 := lev_ne F FC
  have hg' : (-(lev F) : Plane →ₗ[ℝ] ℝ) ≠ 0 := fun h => hg (neg_eq_zero.mp h)
  have hgd : ∀ y, (-(lev F)) y = -(lev F F.A + ((J : ℝ) + T)) ↔
      lev F y = lev F F.A + ((J : ℝ) + T) := TraceCovering.neg_iff
  have hX : lev F (Lam F (J : ℝ) (T : ℝ)) = lev F F.A + ((J : ℝ) + T) := by
    rw [lev_Lam F FC]
  have hrow : ∀ x : ℝ, Lam F (J : ℝ) (T : ℝ) + x • ((1 / ((e : ℝ) * f)) • vec F (-1) 1)
      = Lam F ((J : ℝ) - x / ((e : ℝ) * f)) ((T : ℝ) + x / ((e : ℝ) * f)) := by
    intro x
    rw [smul_smul, vec_smul]
    apply Lam_add_eq F <;> ring
  have hst : (0 : ℝ) ≤ (J : ℝ) * ((e : ℝ) * f) := by positivity
  have hint : ∀ x ∈ Set.Ioo 0 ((J : ℝ) * ((e : ℝ) * f)),
      Lam F (J : ℝ) (T : ℝ) + x • ((1 / ((e : ℝ) * f)) • vec F (-1) 1)
        ∈ interior D.target.carrier := by
    intro x hx
    rw [hrow]
    have h1 : x / ((e : ℝ) * f) < (J : ℝ) := by rw [div_lt_iff₀ ha0]; exact hx.2
    have h2 : 0 ≤ x / ((e : ℝ) * f) := div_nonneg hx.1.le ha0.le
    exact Lam_interior F FC (by linarith) (by positivity) (by linarith)
  have hwall : ∀ x ∈ Set.Ioo 0 ((J : ℝ) * ((e : ℝ) * f)), ∀ i,
      Lam F (J : ℝ) (T : ℝ) + x • ((1 / ((e : ℝ) * f)) • vec F (-1) 1)
        ∉ interior (D.tile i).carrier := by
    intro x hx i
    have hq0 : 0 ≤ x / ((e : ℝ) * f) := div_nonneg hx.1.le ha0.le
    have hk1 : ((⌊x / ((e : ℝ) * f)⌋₊ : ℕ) : ℝ) ≤ x / ((e : ℝ) * f) := Nat.floor_le hq0
    have hk2 : x / ((e : ℝ) * f) < ((⌊x / ((e : ℝ) * f)⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
    set k := ⌊x / ((e : ℝ) * f)⌋₊ with hk
    have hkx : (k : ℝ) * ((e : ℝ) * f) ≤ x := by rwa [le_div_iff₀ ha0] at hk1
    have hxk : x < ((k : ℝ) + 1) * ((e : ℝ) * f) := by rwa [div_lt_iff₀ ha0] at hk2
    have hkj : k < J := by
      have h1 : (k : ℝ) * ((e : ℝ) * f) < (J : ℝ) * ((e : ℝ) * f) := lt_of_le_of_lt hkx hx.2
      have h2 : (k : ℝ) < (J : ℝ) := lt_of_mul_lt_mul_right h1 ha0.le
      exact_mod_cast h2
    obtain ⟨i', hi'⟩ : ∃ i', i' + k + 1 = J := ⟨J - k - 1, by omega⟩
    have hi'R : (i' : ℝ) = (J : ℝ) - k - 1 := by
      have : ((i' + k + 1 : ℕ) : ℝ) = J := by exact_mod_cast hi'
      push_cast at this; linarith
    obtain ⟨iz, hiz⟩ := hUp i' (T + k) (by omega) (by omega)
    have hP : Lam F ((i' : ℝ) + 1) ((T + k : ℕ) : ℝ) ∈ Set.range (D.tile iz).pts := by
      rw [hiz, Up]; simp
    have hQ : Lam F (i' : ℝ) (((T + k : ℕ) : ℝ) + 1) ∈ Set.range (D.tile iz).pts := by
      rw [hiz, Up]; simp
    have hPQ : Lam F ((i' : ℝ) + 1) ((T + k : ℕ) : ℝ) ≠ Lam F (i' : ℝ) (((T + k : ℕ) : ℝ) + 1) :=
      Lam_ne F FC (Or.inl (by intro h; linarith))
    obtain ⟨m, hm⟩ := edge_idx hP hQ hPQ
    have e1 : Lam F ((i' : ℝ) + 1) ((T + k : ℕ) : ℝ) = Lam F (J : ℝ) (T : ℝ)
        + ((k : ℝ) * ((e : ℝ) * f)) • ((1 / ((e : ℝ) * f)) • vec F (-1) 1) := by
      rw [hrow, mul_div_cancel_right₀ _ ha0.ne']; congr 1
      · linarith
      · push_cast; ring
    have e2 : Lam F (i' : ℝ) (((T + k : ℕ) : ℝ) + 1) = Lam F (J : ℝ) (T : ℝ)
        + (((k : ℝ) + 1) * ((e : ℝ) * f)) • ((1 / ((e : ℝ) * f)) • vec F (-1) 1) := by
      rw [hrow, mul_div_cancel_right₀ _ ha0.ne']; congr 1
      · linarith
      · push_cast; ring
    have hseg : Lam F (J : ℝ) (T : ℝ) + x • ((1 / ((e : ℝ) * f)) • vec F (-1) 1) ∈
        segment ℝ (Lam F ((i' : ℝ) + 1) ((T + k : ℕ) : ℝ))
          (Lam F (i' : ℝ) (((T + k : ℕ) : ℝ) + 1)) := by
      rw [e1, e2, TraceCovering.segment_param]
      exact ⟨x, ⟨le_trans (min_le_left _ _) hkx, le_trans hxk.le (le_max_right _ _)⟩, rfl⟩
    have hmem : Lam F (J : ℝ) (T : ℝ) + x • ((1 / ((e : ℝ) * f)) • vec F (-1) 1)
        ∈ (D.tile iz).edge m := by
      rw [Tri.edge]
      rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hseg
      · rw [h1, h2, segment_symm]; exact hseg
    exact D.toDissection.edge_point_not_interior hmem i
  
  have hs : ¬ TraceCovering.Straddled D.toDissection (-(lev F)) (-(lev F F.A + ((J : ℝ) + T)))
      (Lam F (J : ℝ) (T : ℝ) + (0 : ℝ) • ((1 / ((e : ℝ) * f)) • vec F (-1) 1)) := by
    rw [zero_smul, add_zero]; exact hs0
  have ht : ¬ TraceCovering.Straddled D.toDissection (-(lev F)) (-(lev F F.A + ((J : ℝ) + T)))
      (Lam F (J : ℝ) (T : ℝ) + ((J : ℝ) * ((e : ℝ) * f)) •
        ((1 / ((e : ℝ) * f)) • vec F (-1) 1)) := by
    refine TraceCovering.not_straddled_of_outside_after hgd hg hX hlev_ur hur0 (fun s hs => ?_)
    rw [hrow]
    apply Lam_neg F FC
    have : (J : ℝ) < s / ((e : ℝ) * f) := by rw [lt_div_iff₀ ha0]; exact hs
    linarith
  have hsum := TraceCovering.wall_sum (D := D.toDissection) hg' hgd hg hX hlev_ur hur1 hst hint hwall
    hs ht
  
  intro ε hε p q ℓ hℓ hp hpq hE
  have hpq' : (D.tile ε.1).pts ε.2 ≠ (D.tile ε.1).pts (ε.2 + 1) :=
    pts_ne _ (TraceCovering.fin3_succ_ne ε.2)
  have hPe : Lam F p q = Lam F (J : ℝ) (T : ℝ) +
      (((J : ℝ) - p) * ((e : ℝ) * f)) • ((1 / ((e : ℝ) * f)) • vec F (-1) 1) := by
    rw [hrow, mul_div_cancel_right₀ _ ha0.ne']; congr 1
    · ring
    · linarith
  have hQe : Lam F (p - ℓ / ((e : ℝ) * f)) (q + ℓ / ((e : ℝ) * f)) =
      Lam F (J : ℝ) (T : ℝ) + (((J : ℝ) - p) * ((e : ℝ) * f) + ℓ) •
        ((1 / ((e : ℝ) * f)) • vec F (-1) 1) := by
    rw [hrow, add_div, mul_div_cancel_right₀ _ ha0.ne']; congr 1
    · ring
    · linarith
  by_cases hin : ((J : ℝ) - p) * ((e : ℝ) * f) + ℓ ≤ (J : ℝ) * ((e : ℝ) * f)
  · have hx0 : 0 ≤ ((J : ℝ) - p) * ((e : ℝ) * f) := mul_nonneg (by linarith) ha0.le
    have hseg : ∀ x, 0 ≤ x → x ≤ (J : ℝ) * ((e : ℝ) * f) →
        Lam F (J : ℝ) (T : ℝ) + x • ((1 / ((e : ℝ) * f)) • vec F (-1) 1) ∈
          segment ℝ (Lam F (J : ℝ) (T : ℝ) + (0 : ℝ) • ((1 / ((e : ℝ) * f)) • vec F (-1) 1))
            (Lam F (J : ℝ) (T : ℝ) + ((J : ℝ) * ((e : ℝ) * f)) •
              ((1 / ((e : ℝ) * f)) • vec F (-1) 1)) := by
      intro x hx0 hx1
      rw [TraceCovering.segment_param, min_eq_left hst, max_eq_right hst]
      exact ⟨x, ⟨hx0, hx1⟩, rfl⟩
    have hb1 := hseg _ hx0 (by linarith)
    have hb2 := hseg _ (by linarith) hin
    rw [← hPe] at hb1
    rw [← hQe] at hb2
    have hsub : (D.tile ε.1).edge ε.2 ⊆ segment ℝ
        (Lam F (J : ℝ) (T : ℝ) + (0 : ℝ) • ((1 / ((e : ℝ) * f)) • vec F (-1) 1))
        (Lam F (J : ℝ) (T : ℝ) + ((J : ℝ) * ((e : ℝ) * f)) •
          ((1 / ((e : ℝ) * f)) • vec F (-1) 1)) := by
      rw [Tri.edge]
      rcases pair_cases hE hpq' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact (convex_segment _ _).segment_subset hb1 hb2
      · exact (convex_segment _ _).segment_subset hb2 hb1
    have hd : dist (Lam F p q) (Lam F (p - ℓ / ((e : ℝ) * f)) (q + ℓ / ((e : ℝ) * f))) = ℓ := by
      rw [hPe, hQe, TraceCovering.dist_param hur1, max_eq_right (by linarith),
        min_eq_left (by linarith)]; ring
    have hdM : dist ((D.tile ε.1).pts ε.2) ((D.tile ε.1).pts (ε.2 + 1)) = ℓ := by
      rcases pair_cases hE hpq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hd
      · rw [h1, h2, dist_comm]; exact hd
    set sF := (D.toDissection.lineChain (-(lev F)) (-(lev F F.A + ((J : ℝ) + T)))).filter
      (fun ε' => (D.tile ε'.1).edge ε'.2 ⊆ segment ℝ
        (Lam F (J : ℝ) (T : ℝ) + (0 : ℝ) • ((1 / ((e : ℝ) * f)) • vec F (-1) 1))
        (Lam F (J : ℝ) (T : ℝ) + ((J : ℝ) * ((e : ℝ) * f)) •
          ((1 / ((e : ℝ) * f)) • vec F (-1) 1))) with hsF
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
          = ((J * (e * f) : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hee]; rw [h] at hsum; linarith only [hsum, hPQR]
      have hnat : P' * (e * f) + (Q' + 1) * (f ^ 2 - e ^ 2) + R' * f ^ 2 = J * (e * f) := by
        exact_mod_cast hreal
      have := Inflation.a_side_no_b e f (f ^ 2 - e ^ 2) J P' (Q' + 1) R'
        (by have := F.he; omega) (by have := F.hef; omega) F.hco hb' (by omega) hnat
      omega
    · exfalso
      have hreal : ((P' * (e * f) + Q' * (f ^ 2 - e ^ 2) + (R' + 1) * f ^ 2 : ℕ) : ℝ)
          = ((J * (e * f) : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hee]; rw [h] at hsum; linarith only [hsum, hPQR]
      have hnat : P' * (e * f) + Q' * (f ^ 2 - e ^ 2) + (R' + 1) * f ^ 2 = J * (e * f) := by
        exact_mod_cast hreal
      have hQ0 := Inflation.a_side_no_b e f (f ^ 2 - e ^ 2) J P' Q' (R' + 1)
        (by have := F.he; omega) (by have := F.hef; omega) F.hco hb' (by omega) hnat
      rw [hQ0, zero_mul, add_zero] at hnat
      have := Inflation.a_side_rigid e f J P' (R' + 1) (by have := F.he; omega)
        (by have := F.hef; omega) F.hco (by omega) hnat
      omega
  · 
    exfalso
    have hmem : Lam F (p - ℓ / ((e : ℝ) * f)) (q + ℓ / ((e : ℝ) * f)) ∈ D.target.carrier := by
      have : Lam F (p - ℓ / ((e : ℝ) * f)) (q + ℓ / ((e : ℝ) * f)) ∈
          ({(D.tile ε.1).pts ε.2, (D.tile ε.1).pts (ε.2 + 1)} : Set Plane) := by
        rw [hE]; simp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
      rcases this with h | h <;> rw [h] <;> exact MarchInduction.pts_mem_target D.toDissection _ _
    refine Lam_neg F FC ?_ _ hmem
    push Not at hin
    have : p * ((e : ℝ) * f) < ℓ := by nlinarith
    have : p < ℓ / ((e : ℝ) * f) := by rw [lt_div_iff₀ ha0]; linarith
    linarith

set_option maxHeartbeats 1000000 in

theorem row_one_gen (L : LFrame F) (J T i t : ℕ) (hi : i + 1 ≤ J) (hit : i + 1 + t = J + T)
    (hf : J + T + 1 ≤ f)
    (hall : ∀ ε ∈ rowChain F ((J : ℝ) + T), ∀ p q ℓ : ℝ, 0 < ℓ → p ≤ (J : ℝ) →
      p + q = (J : ℝ) + T →
      EdgeIs D ε (Lam F p q) (Lam F (p - ℓ / ((e : ℝ) * f)) (q + ℓ / ((e : ℝ) * f))) →
      ℓ = (e : ℝ) * f)
    {iG : Fin N} (hrG : Set.range (D.tile iG).pts = Up F i t)
    (hedge : ∀ (z : Fin N) (m' : Fin 3),
      (D.tile z).basis.coord m' (Lam F ((i : ℝ) + 1) (t : ℝ)) = 0 →
      (∀ l, l ≠ m' → 0 < (D.tile z).basis.coord l (Lam F ((i : ℝ) + 1) (t : ℝ))) →
      cross ((D.tile z).pts (m' + 2) - (D.tile z).pts (m' + 1)) (vec F (-1) 1) = 0 → False)
    (hγz : ∀ (z : Fin N), z ≠ iG → ∀ (mz : Fin 3) (U W : Plane) (S : ℝ),
      (D.tile z).pts mz = Lam F ((i : ℝ) + 1) (t : ℝ) →
      IsFlankPair (D.tile z) mz (Lam F ((i : ℝ) + 1) (t : ℝ)) U W → 0 < S →
      vec F (-1) 1 = S • U → (D.tile z).localAngle (Lam F ((i : ℝ) + 1) (t : ℝ)) ≠ γ) :
    Present D (Dn F i t) := by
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
  · exact (hedge z m' hm0 hmpos hcr).elim
  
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
    nlinarith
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
      rw [cross_vec, cross_vec]; nlinarith
    have hr := ident hmz hUW hU1 (by intro h; rw [h, norm_zero] at hU0n; linarith)
      (by have := side_of_across hS hU0 hside hs2; rwa [hU1] at this)
      (by rw [hWc, norm_vec_01]) (by rw [hopp, dist_add_vec, show (-1 : ℝ) - 0 = -1 by ring,
        show (1 : ℝ) - 1 = 0 by ring, norm_vec_m10])
    refine ⟨z, ?_⟩
    rw [hr, Lam_add_eq F (show (i : ℝ) + 1 + -1 = i by ring) rfl,
      Lam_add_eq F (add_zero _) rfl]
    simp only [Dn]
  · exact absurd hz (hγz z hzG mz U W S hmz hUW hS hU0)

noncomputable def cb (e f : ℕ) : ℝ := (f : ℝ) ^ 2 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)

include F in
theorem cb_pos : 0 < cb e f ∧ 1 < cb e f := by
  obtain ⟨ha0, hb0, hc0, hbc, hac⟩ := consts F
  exact ⟨div_pos hc0 hb0, by rw [cb, lt_div_iff₀ hb0, one_mul]; exact hbc⟩

theorem norm_V : ‖vec F (1 + cb e f) (-1)‖ = (f : ℝ) ^ 2 := by
  obtain ⟨ha0, hb0, hc0, hbc, hac⟩ := consts F
  have hf0 : (f : ℝ) ≠ 0 := (f_pos' F).ne'
  apply norm_of_sq hc0.le _ (norm_nonneg _)
  rw [norm_vec_sq, cb]
  field_simp
  ring

theorem norm_VP : ‖vec F (cb e f) (-1)‖ = (e : ℝ) * f := by
  obtain ⟨ha0, hb0, hc0, hbc, hac⟩ := consts F
  have hf0 : (f : ℝ) ≠ 0 := (f_pos' F).ne'
  apply norm_of_sq ha0.le _ (norm_nonneg _)
  rw [norm_vec_sq, cb]
  field_simp
  ring

theorem norm_MN : ‖vec F (cb e f) (-1 - ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2)‖ = (f : ℝ) ^ 2 := by
  obtain ⟨ha0, hb0, hc0, hbc, hac⟩ := consts F
  have hf0 : (f : ℝ) ≠ 0 := (f_pos' F).ne'
  apply norm_of_sq hc0.le _ (norm_nonneg _)
  rw [norm_vec_sq, cb]
  field_simp
  ring

theorem P_eq : F.P = Lam F 1 0 := by simp [Lam, vec, w]

theorem V_eq (FC : ApexPlacement.FrameCoords F) : F.V = Lam F (1 + cb e f) (-1) := by
  obtain ⟨ha0, hb0, hc0, hbc, hac⟩ := consts F
  have hf : (0 : ℝ) < f := f_pos' F
  have heR : (2 : ℝ) ≤ e := by exact_mod_cast F.he
  have hefR : (e : ℝ) + 2 ≤ f := by exact_mod_cast F.hef
  obtain ⟨s3, t3, hs3, ht3, hP, hv3, hsum3⟩ := FC.hP
  obtain ⟨s1, t1, hs1, ht1, hV1, hv1, hsum1⟩ := FC.hV
  have hK3 : 0 < 3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by nlinarith
  have es1 : s1 = t3 := by
    have : s1 * (3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2) = t3 * (3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2) := by
      rw [hv1, hv3]
    exact mul_right_cancel₀ hK3.ne' this
  have et1 : t1 = s3 := by linarith
  have h2t : 0 < 1 - 2 * t3 * f := by
    have : (1 - 2 * t3 * f) * (3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2) = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
      linear_combination (-2 * (f : ℝ)) * hv3
    exact pos_of_mul_pos_left (this ▸ hb0) hK3.le
  have hf0 : (f : ℝ) ≠ 0 := hf.ne'
  have hst : t3 < s3 := by
    have hs3' : s3 = 1 / f - t3 := by linarith
    have : s3 - t3 = (1 - 2 * t3 * f) / f := by rw [hs3']; field_simp; ring
    have : 0 < s3 - t3 := by rw [this]; positivity
    linarith
  set Q : Plane := ((f : ℝ) ^ 3) • F.uL with hQ
  set R' : Plane := F.R - F.A with hR'
  have hX : cross Q R' ≠ 0 := by
    have := FC.hcone.det
    rwa [show F.A + ((f : ℝ) ^ 3) • F.uL - F.A = Q by rw [hQ]; abel] at this
  have huL : F.uL = (1 / (f : ℝ) ^ 3) • Q := by
    rw [hQ, smul_smul, one_div_mul_cancel (by positivity), one_smul]
  have hVA : F.V - F.A = ((f : ℝ) ^ 2 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) • (s1 • Q + t1 • R') := by
    rw [F.hV, add_sub_cancel_left, ← hV1, smul_smul, div_mul_cancel₀ _ hb0.ne']
  have hwA : F.P - F.A = s3 • Q + t3 • R' := hP
  apply third_vertex_cross (X := F.A) (Y := F.P)
  · intro h; have := F.hAP; rw [h, dist_self] at this; linarith
  · have e1 : cross (F.P - F.A) (F.V - F.A) = (f : ℝ) ^ 2 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) *
        ((s3 * s3 - t3 * t3) * cross Q R') := by
      rw [hwA, hVA, es1, et1]
      simp only [cross_add_left', cross_add_right, cross_smul_left', cross_smul_right, cross_self']
      rw [cross_anti Q R']; ring
    have e2 : cross (F.P - F.A) (Lam F (1 + cb e f) (-1) - F.A) = t3 / (f : ℝ) * cross Q R' := by
      have : Lam F (1 + cb e f) (-1) - F.A = vec F (1 + cb e f) (-1) := by
        simp only [Lam]; abel
      rw [this, show F.P - F.A = vec F 1 0 by simp [vec, w], cross_vec]
      rw [show w F = s3 • Q + t3 • R' from hwA, huL]
      simp only [cross_add_left', cross_smul_left', cross_smul_right, cross_self']
      rw [cross_anti Q R']
      field_simp
      ring
    rw [e1, e2]
    have hs : 0 < s3 * s3 - t3 * t3 := by nlinarith
    have : 0 < (f : ℝ) ^ 2 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) * ((s3 * s3 - t3 * t3) * cross Q R') *
        (t3 / (f : ℝ) * cross Q R') ↔ 0 < (f : ℝ) ^ 2 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) *
          (s3 * s3 - t3 * t3) * (t3 / (f : ℝ)) * (cross Q R' * cross Q R') := by
      constructor <;> intro h <;> linarith [h]
    rw [this]
    have := mul_self_pos.mpr hX
    positivity
  · rw [F.hV, HalfTurnR3R4Glue.dist_self_add_unit F.huR hc0.le, dist_eq_norm,
      show F.A - Lam F (1 + cb e f) (-1) = -vec F (1 + cb e f) (-1) by simp only [Lam]; abel,
      norm_neg, norm_V]
  · rw [dist_comm, F.hVP, dist_eq_norm, P_eq F, Lam_sub, show (1 : ℝ) - (1 + cb e f) = -cb e f by
      ring, show (0 : ℝ) - -1 = 1 by ring,
      show vec F (-cb e f) 1 = - vec F (cb e f) (-1) by rw [vec_neg]; norm_num, norm_neg, norm_VP]

def Col (F : HFrame D e f α β γ) (j : ℕ) : Set Plane :=
  {F.A + (j : ℝ) • (F.P - F.A), F.V + (j : ℝ) • (F.P - F.A), F.P + (j : ℝ) • (F.P - F.A)}

def Nq (F : HFrame D e f α β γ) (q : ℕ) : Set Plane :=
  {F.V + ((q : ℝ) - 1) • (F.P - F.A), F.P + ((q : ℝ) - 1) • (F.P - F.A),
    F.P + ((q : ℝ) - 1) • (F.P - F.A) + ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) • F.uL}

theorem Col_eq (FC : ApexPlacement.FrameCoords F) (j : ℕ) :
    Col F j = {Lam F j 0, Lam F ((j : ℝ) + 1 + cb e f) (-1), Lam F ((j : ℝ) + 1) 0} := by
  have e1 : F.A + (j : ℝ) • (F.P - F.A) = Lam F j 0 := by simp [Lam, vec, w]
  have e2 : F.V + (j : ℝ) • (F.P - F.A) = Lam F ((j : ℝ) + 1 + cb e f) (-1) := by
    rw [V_eq F FC]; simp only [Lam, vec, w]; module
  have e3 : F.P + (j : ℝ) • (F.P - F.A) = Lam F ((j : ℝ) + 1) 0 := by
    simp only [Lam, vec, w]; module
  rw [Col, e1, e2, e3]

theorem Nq_eq (FC : ApexPlacement.FrameCoords F) (q : ℕ) :
    Nq F q = {Lam F ((q : ℝ) + cb e f) (-1), Lam F q 0,
      Lam F q (((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2)} := by
  obtain ⟨-, -, hc0, -, -⟩ := consts F
  have hb : ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) • F.uL
      = (((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2) • v F := by
    rw [v, smul_smul, div_mul_cancel₀ _ hc0.ne']
  have e1 : F.V + ((q : ℝ) - 1) • (F.P - F.A) = Lam F ((q : ℝ) + cb e f) (-1) := by
    rw [V_eq F FC]; simp only [Lam, vec, w]; module
  have e2 : F.P + ((q : ℝ) - 1) • (F.P - F.A) = Lam F q 0 := by
    simp only [Lam, vec, w]; module
  have e3 : Lam F q 0 + ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) • F.uL
      = Lam F q (((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2) := by
    rw [hb]; simp only [Lam, vec, w]; module
  rw [Nq, e1, e2, e3]

theorem vec_add (p q r s : ℝ) : vec F p q + vec F r s = vec F (p + r) (q + s) := by
  simp only [vec]; module

include F in

theorem count_ag {x : Plane} (hx : x ∈ interior D.target.carrier) {iA iG1 iG2 : Fin N}
    (h12 : iG1 ≠ iG2) (gA : (D.tile iA).localAngle x = α) (g1 : (D.tile iG1).localAngle x = γ)
    (g2 : (D.tile iG2).localAngle x = γ) :
    (∀ z, (D.tile z).localAngle x ≠ Real.pi ∧ (D.tile z).localAngle x ≠ 2 * Real.pi) ∧
      ({i | (D.tile i).localAngle x = γ} : Finset (Fin N)).card ≤ 2 := by
  obtain ⟨E1, E2⟩ := interior_card_eqs D F.hAng F.hM.hα' F.hM.hβ' F.hM.hγ' hx
  have cA := card_one gA
  have cG := card_two h12 g1 g2
  refine ⟨fun z => ⟨fun h => ?_, fun h => ?_⟩, by omega⟩
  · have := card_one h; omega
  · have := card_one h; omega

include F in

theorem count_ggg {x : Plane} (hx : x ∈ interior D.target.carrier) {i1 i2 i3 : Fin N}
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3) (g1 : (D.tile i1).localAngle x = γ)
    (g2 : (D.tile i2).localAngle x = γ) (g3 : (D.tile i3).localAngle x = γ) :
    (∀ z, (D.tile z).localAngle x ≠ Real.pi ∧ (D.tile z).localAngle x ≠ 2 * Real.pi) ∧
      ∀ z, (D.tile z).localAngle x = γ → z = i1 ∨ z = i2 ∨ z = i3 := by
  classical
  obtain ⟨E1, E2⟩ := interior_card_eqs D F.hAng F.hM.hα' F.hM.hβ' F.hM.hγ' hx
  have hsub : ({i1, i2, i3} : Finset (Fin N)) ⊆
      ({i | (D.tile i).localAngle x = γ} : Finset (Fin N)) := by
    intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact mem_filter_of g1
    · exact mem_filter_of g2
    · exact mem_filter_of g3
  have h3 : ({i1, i2, i3} : Finset (Fin N)).card = 3 :=
    Finset.card_eq_three.mpr ⟨i1, i2, i3, h12, h13, h23, rfl⟩
  have cG := Finset.card_le_card hsub
  rw [h3] at cG
  refine ⟨fun z => ⟨fun h => ?_, fun h => ?_⟩, fun z hz => ?_⟩
  · have := card_one h; omega
  · have := card_one h; omega
  · have heq := Finset.eq_of_subset_of_card_le hsub (by rw [h3]; omega)
    have : z ∈ ({i1, i2, i3} : Finset (Fin N)) := by rw [heq]; exact mem_filter_of hz
    simpa using this

theorem hedge_of_ns {Y : Plane} (hns : ∀ z, (D.tile z).localAngle Y ≠ Real.pi ∧
      (D.tile z).localAngle Y ≠ 2 * Real.pi) (U : Plane) :
    ∀ (z : Fin N) (m' : Fin 3), (D.tile z).basis.coord m' Y = 0 →
      (∀ l, l ≠ m' → 0 < (D.tile z).basis.coord l Y) →
      cross ((D.tile z).pts (m' + 2) - (D.tile z).pts (m' + 1)) U = 0 → False := by
  intro z m' hm0 hmpos _
  have hYz : Y ∈ (D.tile z).carrier := by
    rw [NearBaseVertex.mem_carrier_iff]; intro l
    by_cases hl : l = m'
    · rw [hl, hm0]
    · exact (hmpos l hl).le
  have hznv : ∀ q, (D.tile z).pts q ≠ Y := fun q hq =>
    NearBaseVertex.vertex_not_edge _ q hq m' hmpos
  rcases localAngle_mem_pi_of_mem (D.tile z) hYz hznv with h | h
  · exact (hns z).2 h
  · exact (hns z).1 h

theorem nstr_of_ns {Y : Plane} (hns : ∀ z, (D.tile z).localAngle Y ≠ Real.pi ∧
      (D.tile z).localAngle Y ≠ 2 * Real.pi) (g : Plane →ₗ[ℝ] ℝ) (d : ℝ) :
    ¬ TraceCovering.Straddled D.toDissection g d Y := by
  rintro ⟨ε, -, hx⟩
  rcases straight_count hx with h | h
  · exact (hns _).2 h
  · exact (hns _).1 h

noncomputable def leftChain (F : HFrame D e f α β γ) : Finset (Fin N × Fin 3) :=
  D.toDissection.lineChain (-(rho F)) (-(rho F F.A))

theorem rho_Lam (FC : ApexPlacement.FrameCoords F) (x y : ℝ) :
    rho F (Lam F x y) = rho F F.A + y := by
  rw [Lam, map_add, rho_vec F FC]

theorem rho_ne (FC : ApexPlacement.FrameCoords F) : rho F ≠ 0 := by
  intro h; have := rho_vec F FC 0 1; rw [h, LinearMap.zero_apply] at this; exact zero_ne_one this

theorem matched_word (L : LFrame F) (q : ℕ) (hq1 : 1 ≤ q) (hqf : q + 1 ≤ f)
    (hcol : ∀ j < q, Present D (Col F j)) (hN : Present D (Nq F q)) :
    ∀ ε ∈ leftChain F, ∀ x ℓ : ℝ, 0 ≤ x → x < q → 0 < ℓ →
      EdgeIs D ε (Lam F x 0) (Lam F (x + ℓ / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) 0) →
      ℓ = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
  classical
  have FC := L.FC
  obtain ⟨ha0, hb0, hc0, hbc, hac⟩ := consts F
  have hqR : (q : ℝ) + 1 ≤ f := by exact_mod_cast hqf
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hu1 : ‖(1 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) • vec F 1 0‖ = 1 := by
    rw [norm_smul, norm_vec_10, Real.norm_of_nonneg (by positivity), one_div_mul_cancel hb0.ne']
  have hu0 := TraceCovering.ne_zero_of_norm hu1
  have hrho_u : rho F ((1 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) • vec F 1 0) = 0 := by
    rw [map_smul, rho_vec F FC, smul_zero]
  have hg : rho F ≠ 0 := rho_ne F FC
  have hg' : (-(rho F) : Plane →ₗ[ℝ] ℝ) ≠ 0 := fun h => hg (neg_eq_zero.mp h)
  have hgd : ∀ y, (-(rho F)) y = -(rho F F.A) ↔ rho F y = rho F F.A := TraceCovering.neg_iff
  have hX : rho F (Lam F 0 0) = rho F F.A := by rw [rho_Lam F FC, add_zero]
  have hrow : ∀ x : ℝ, Lam F 0 0 + x • ((1 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) • vec F 1 0)
      = Lam F (x / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) 0 := by
    intro x; rw [smul_smul, vec_smul]; apply Lam_add_eq F <;> ring
  have hst : (0 : ℝ) ≤ (q : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) := by positivity
  have hint : ∀ x ∈ Set.Ioo 0 ((q : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)),
      Lam F 0 0 + x • ((1 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) • vec F 1 0) ∈ interior D.target.carrier := by
    intro x hx
    rw [hrow]
    have h1 : x / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) < q := by rw [div_lt_iff₀ hb0]; exact hx.2
    exact Lam_interior F FC (div_pos hx.1 hb0) le_rfl (by linarith)
  have hwall : ∀ x ∈ Set.Ioo 0 ((q : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)), ∀ i,
      Lam F 0 0 + x • ((1 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) • vec F 1 0)
        ∉ interior (D.tile i).carrier := by
    intro x hx i
    have hq0 : 0 ≤ x / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) := div_nonneg hx.1.le hb0.le
    have hk1 : ((⌊x / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)⌋₊ : ℕ) : ℝ) ≤ x / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) :=
      Nat.floor_le hq0
    have hk2 : x / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) < ((⌊x / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)⌋₊ : ℕ) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    set k := ⌊x / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)⌋₊ with hk
    have hkx : (k : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) ≤ x := by rwa [le_div_iff₀ hb0] at hk1
    have hxk : x < ((k : ℝ) + 1) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) := by rwa [div_lt_iff₀ hb0] at hk2
    have hkq : k < q := by
      have h1 : (k : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) < (q : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) :=
        lt_of_le_of_lt hkx hx.2
      exact_mod_cast lt_of_mul_lt_mul_right h1 hb0.le
    obtain ⟨iz, hiz⟩ := hcol k hkq
    rw [Col_eq F FC] at hiz
    have hP : Lam F k 0 ∈ Set.range (D.tile iz).pts := by rw [hiz]; exact mem3_1
    have hQ : Lam F ((k : ℝ) + 1) 0 ∈ Set.range (D.tile iz).pts := by rw [hiz]; exact mem3_3
    obtain ⟨m, hm⟩ := edge_idx hP hQ (Lam_ne F FC (Or.inl (by intro h; linarith)))
    have e1 : Lam F k 0 = Lam F 0 0 + ((k : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) •
        ((1 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) • vec F 1 0) := by
      rw [hrow, mul_div_cancel_right₀ _ hb0.ne']
    have e2 : Lam F ((k : ℝ) + 1) 0 = Lam F 0 0 + (((k : ℝ) + 1) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) •
        ((1 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) • vec F 1 0) := by
      rw [hrow, mul_div_cancel_right₀ _ hb0.ne']
    have hseg : Lam F 0 0 + x • ((1 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) • vec F 1 0) ∈
        segment ℝ (Lam F k 0) (Lam F ((k : ℝ) + 1) 0) := by
      rw [e1, e2, TraceCovering.segment_param]
      exact ⟨x, ⟨le_trans (min_le_left _ _) hkx, le_trans hxk.le (le_max_right _ _)⟩, rfl⟩
    have hmem : Lam F 0 0 + x • ((1 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) • vec F 1 0)
        ∈ (D.tile iz).edge m := by
      rw [Tri.edge]
      rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hseg
      · rw [h1, h2, segment_symm]; exact hseg
    exact D.toDissection.edge_point_not_interior hmem i
  have hs : ¬ TraceCovering.Straddled D.toDissection (-(rho F)) (-(rho F F.A))
      (Lam F 0 0 + (0 : ℝ) • ((1 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) • vec F 1 0)) := by
    refine TraceCovering.not_straddled_of_outside_before hgd hg hX hrho_u hu0 (fun t ht => ?_)
    rw [hrow]; exact Lam_neg F FC (div_neg_of_neg_of_pos ht hb0) 0
  
  have ht : ¬ TraceCovering.Straddled D.toDissection (-(rho F)) (-(rho F F.A))
      (Lam F 0 0 + ((q : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) •
        ((1 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) • vec F 1 0)) := by
    refine TraceCovering.not_straddled_of_near_interior hgd hg hX hrho_u hu0 (fun δ hδ => ?_)
    obtain ⟨iN, hrN⟩ := hN
    rw [Nq_eq F FC] at hrN
    have rN : Set.range (D.tile iN).pts = {Lam F q 0, Lam F ((q : ℝ) + cb e f) (-1),
        Lam F q (((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2)} := by
      rw [hrN]; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
    obtain ⟨mN, hmN, hflN⟩ := flank_of_range rN
    rw [Lam_sub_eq F (by ring : ((q : ℝ) + cb e f) - q = cb e f) (by ring : (-1 : ℝ) - 0 = -1),
      Lam_sub_eq F (by ring : (q : ℝ) - q = 0)
        (by ring : ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 - 0 =
          ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2)] at hflN
    have hσ : (0 : ℝ) < ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 := by positivity
    set ε' : ℝ := min (δ / (2 * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)))
      (1 / (2 * (((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 + 1))) with hε'
    have hε0 : 0 < ε' := lt_min (by positivity) (by positivity)
    have hε1 : ε' * (((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 + 1) < 1 := by
      have h := min_le_right (δ / (2 * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)))
        (1 / (2 * (((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 + 1)))
      rw [← hε'] at h
      have hp : 0 < ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 + 1 := by positivity
      calc ε' * (((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 + 1)
          ≤ 1 / (2 * (((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 + 1)) *
            (((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 + 1) := mul_le_mul_of_nonneg_right h hp.le
        _ = 1 / 2 := by field_simp
        _ < 1 := by norm_num
    have hεδ : ε' * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) < δ := by
      have h := min_le_left (δ / (2 * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)))
        (1 / (2 * (((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 + 1)))
      rw [← hε'] at h
      calc ε' * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) ≤ δ / (2 * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) *
            ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) := mul_le_mul_of_nonneg_right h hb0.le
        _ = δ / 2 := by field_simp
        _ < δ := by linarith
    refine ⟨(q : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) + ε' * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2), ?_, iN, ?_⟩
    · rw [add_sub_cancel_left, abs_of_pos (by positivity)]; exact hεδ
    have hin := open_dir_interior (D.tile iN) mN hmN hflN hσ one_pos hε0 hε1
    have hcomb : (((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2) • vec F (cb e f) (-1)
        + (1 : ℝ) • vec F 0 (((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2) = vec F 1 0 := by
      have hf0 : (f : ℝ) ≠ 0 := (f_pos' F).ne'
      rw [vec_smul, one_smul, vec_add, cb]
      congr 1
      · field_simp; ring
      · ring
    rw [hcomb, vec_smul, mul_one, mul_zero, Lam_add, add_zero] at hin
    rw [hrow]
    convert hin using 2
    field_simp
  have hsum := TraceCovering.wall_sum (D := D.toDissection) hg' hgd hg hX hrho_u hu1 hst hint hwall
    hs ht
  
  intro ε hε x ℓ hx0 hxq hℓ hE
  have hpq' : (D.tile ε.1).pts ε.2 ≠ (D.tile ε.1).pts (ε.2 + 1) :=
    pts_ne _ (TraceCovering.fin3_succ_ne ε.2)
  have hPe : Lam F x 0 = Lam F 0 0 + (x * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) •
      ((1 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) • vec F 1 0) := by
    rw [hrow, mul_div_cancel_right₀ _ hb0.ne']
  have hQe : Lam F (x + ℓ / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) 0 = Lam F 0 0 +
      (x * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) + ℓ) • ((1 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) • vec F 1 0) := by
    rw [hrow, add_div, mul_div_cancel_right₀ _ hb0.ne']
  by_cases hin : x * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) + ℓ ≤ (q : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)
  · have hx0' : 0 ≤ x * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) := mul_nonneg hx0 hb0.le
    have hseg : ∀ y, 0 ≤ y → y ≤ (q : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) →
        Lam F 0 0 + y • ((1 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) • vec F 1 0) ∈
          segment ℝ (Lam F 0 0 + (0 : ℝ) • ((1 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) • vec F 1 0))
            (Lam F 0 0 + ((q : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) •
              ((1 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) • vec F 1 0)) := by
      intro y hy0 hy1
      rw [TraceCovering.segment_param, min_eq_left hst, max_eq_right hst]
      exact ⟨y, ⟨hy0, hy1⟩, rfl⟩
    have hb1 := hseg _ hx0' (by linarith)
    have hb2 := hseg _ (by linarith) hin
    rw [← hPe] at hb1
    rw [← hQe] at hb2
    have hsub : (D.tile ε.1).edge ε.2 ⊆ segment ℝ
        (Lam F 0 0 + (0 : ℝ) • ((1 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) • vec F 1 0))
        (Lam F 0 0 + ((q : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) •
          ((1 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) • vec F 1 0)) := by
      rw [Tri.edge]
      rcases pair_cases hE hpq' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
      · exact (convex_segment _ _).segment_subset hb1 hb2
      · exact (convex_segment _ _).segment_subset hb2 hb1
    have hd : dist (Lam F x 0) (Lam F (x + ℓ / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) 0) = ℓ := by
      rw [hPe, hQe, TraceCovering.dist_param hu1, max_eq_right (by linarith),
        min_eq_left (by linarith)]; ring
    have hdM : dist ((D.tile ε.1).pts ε.2) ((D.tile ε.1).pts (ε.2 + 1)) = ℓ := by
      rcases pair_cases hE hpq' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hd
      · rw [h1, h2, dist_comm]; exact hd
    set sF := (D.toDissection.lineChain (-(rho F)) (-(rho F F.A))).filter
      (fun ε' => (D.tile ε'.1).edge ε'.2 ⊆ segment ℝ
        (Lam F 0 0 + (0 : ℝ) • ((1 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) • vec F 1 0))
        (Lam F 0 0 + ((q : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) •
          ((1 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) • vec F 1 0))) with hsF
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
    · exfalso
      have hreal : (((P' + 1) * (e * f) + Q' * (f ^ 2 - e ^ 2) + R' * f ^ 2 : ℕ) : ℝ)
          = ((q * (f ^ 2 - e ^ 2) : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hee]; rw [h] at hsum; linarith only [hsum, hPQR]
      have hnat : (P' + 1) * (e * f) + Q' * (f ^ 2 - e ^ 2) + R' * f ^ 2 = q * (f ^ 2 - e ^ 2) := by
        exact_mod_cast hreal
      have := Inflation.b_side_rigid e f (f ^ 2 - e ^ 2) q (P' + 1) Q' R'
        (by have := F.he; omega) (by have := F.hef; omega) F.hco hb' (by omega) hnat
      omega
    · exact h
    · exfalso
      have hreal : ((P' * (e * f) + Q' * (f ^ 2 - e ^ 2) + (R' + 1) * f ^ 2 : ℕ) : ℝ)
          = ((q * (f ^ 2 - e ^ 2) : ℕ) : ℝ) := by
        push_cast [Nat.cast_sub hee]; rw [h] at hsum; linarith only [hsum, hPQR]
      have hnat : P' * (e * f) + Q' * (f ^ 2 - e ^ 2) + (R' + 1) * f ^ 2 = q * (f ^ 2 - e ^ 2) := by
        exact_mod_cast hreal
      have := Inflation.b_side_rigid e f (f ^ 2 - e ^ 2) q P' Q' (R' + 1)
        (by have := F.he; omega) (by have := F.hef; omega) F.hco hb' (by omega) hnat
      omega
  · 
    exfalso
    push Not at hin
    apply ht
    refine ⟨ε, hε, ?_⟩
    have hxq' : x * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) < (q : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) :=
      mul_lt_mul_of_pos_right hxq hb0
    have hopen : Lam F 0 0 + ((q : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) •
        ((1 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) • vec F 1 0) ∈
        openSegment ℝ (Lam F x 0) (Lam F (x + ℓ / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) 0) := by
      rw [hPe, hQe, TraceCovering.openSegment_param (by linarith), min_eq_left (by linarith),
        max_eq_right (by linarith)]
      exact ⟨_, ⟨hxq', hin⟩, rfl⟩
    rcases pair_cases hE hpq' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact hopen
    · rw [openSegment_symm]; exact hopen

theorem mem_leftChain {z : Fin N} {m : Fin 3}
    (h1 : rho F ((D.tile z).pts m) = rho F F.A) (h2 : rho F ((D.tile z).pts (m + 1)) = rho F F.A)
    (hall : ∀ k, rho F F.A ≤ rho F ((D.tile z).pts k)) : (z, m) ∈ leftChain F := by
  rw [leftChain, Dissection.mem_lineChain]
  simp only [LinearMap.neg_apply, neg_inj, neg_le_neg_iff]
  exact ⟨h1, h2, hall⟩

set_option maxHeartbeats 1000000 in

theorem matched_slot (L : LFrame F) (q n : ℕ) (hnq : n + 2 ≤ q) (hqf : q + 1 ≤ f)
    (hword : ∀ ε ∈ leftChain F, ∀ x ℓ : ℝ, 0 ≤ x → x < q → 0 < ℓ →
      EdgeIs D ε (Lam F x 0) (Lam F (x + ℓ / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) 0) →
      ℓ = (f : ℝ) ^ 2 - (e : ℝ) ^ 2)
    (hc1 : Present D (Col F (n + 1))) (hc0 : Present D (Col F n)) (hU : Present D (Up F n 0)) :
    Present D (Up F (n + 1) 0) := by
  classical
  have FC := L.FC
  obtain ⟨ha0, hb0, hc0', hbc, hac⟩ := consts F
  obtain ⟨hab, hac', hbc'⟩ := sides_distinct F.hco F.he (by have := F.hef; omega)
  obtain ⟨hcb0, hcb1⟩ := cb_pos F
  have hK := K_ne F FC
  have hK2 := mul_self_pos.mpr hK
  have hnR : (n : ℝ) + 2 ≤ q := by exact_mod_cast hnq
  have hqR : (q : ℝ) + 1 ≤ f := by exact_mod_cast hqf
  have hXint : Lam F ((n : ℝ) + 1) 0 ∈ interior D.target.carrier :=
    Lam_interior F FC (by positivity) le_rfl (by linarith)
  obtain ⟨i1, hr1⟩ := hc1
  obtain ⟨i0, hr0⟩ := hc0
  obtain ⟨iU, hrU⟩ := hU
  rw [Col_eq F FC] at hr1 hr0
  push_cast at hr1
  have r1 : Set.range (D.tile i1).pts = {Lam F ((n : ℝ) + 1) 0, Lam F ((n : ℝ) + 1 + 1) 0,
      Lam F ((n : ℝ) + 1 + 1 + cb e f) (-1)} := by
    rw [hr1]; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  have r0 : Set.range (D.tile i0).pts = {Lam F ((n : ℝ) + 1) 0, Lam F n 0,
      Lam F ((n : ℝ) + 1 + cb e f) (-1)} := by
    rw [hr0]; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  have rU : Set.range (D.tile iU).pts = {Lam F ((n : ℝ) + 1) 0, Lam F n 0, Lam F n 1} := by
    rw [hrU]; simp only [Up, Nat.cast_zero, zero_add]
    ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  have g1 : (D.tile i1).localAngle (Lam F ((n : ℝ) + 1) 0) = α := by
    apply (angle_of_range F r1).1
    rw [dist_Lam, show (n : ℝ) + 1 + 1 - ((n : ℝ) + 1 + 1 + cb e f) = -cb e f by ring,
      show (0 : ℝ) - -1 = 1 by ring,
      show vec F (-cb e f) 1 = - vec F (cb e f) (-1) by rw [vec_neg]; norm_num, norm_neg, norm_VP]
  have g0 : (D.tile i0).localAngle (Lam F ((n : ℝ) + 1) 0) = γ := by
    apply (angle_of_range F r0).2.2
    rw [dist_Lam, show (n : ℝ) - ((n : ℝ) + 1 + cb e f) = -(1 + cb e f) by ring,
      show (0 : ℝ) - -1 = 1 by ring,
      show vec F (-(1 + cb e f)) 1 = - vec F (1 + cb e f) (-1) by rw [vec_neg]; norm_num,
      norm_neg, norm_V]
  have gU : (D.tile iU).localAngle (Lam F ((n : ℝ) + 1) 0) = γ := by
    have := (Up_angles F hrU).2.1; simp only [Nat.cast_zero] at this; exact this
  have h0U : i0 ≠ iU := (ne_of_range rU r0 (p := Lam F n 1) mem3_3
    (not_mem3 F FC (Or.inr (by norm_num)) (Or.inr (by norm_num)) (Or.inr (by norm_num)))).symm
  obtain ⟨hns, cG⟩ := count_ag F hXint h0U g1 g0 gU
  obtain ⟨m1, hm1, hfl1⟩ := flank_of_range r1
  rw [Lam_sub_eq F (by ring : ((n : ℝ) + 1 + 1) - ((n : ℝ) + 1) = 1) (by ring : (0 : ℝ) - 0 = 0),
    Lam_sub_eq F (by ring : ((n : ℝ) + 1 + 1 + cb e f) - ((n : ℝ) + 1) = 1 + cb e f)
      (by ring : (-1 : ℝ) - 0 = -1)] at hfl1
  obtain ⟨z, hz1, hXz, hcz⟩ := flank_neighbour_dissection D.toDissection hXint hm1 hfl1
  rcases hcz with ⟨mz, hmz, U, W, hUW, S, hS, hU0, hside⟩ | ⟨m', hm0, hmpos, hcr, -⟩
  swap
  · exact (hedge_of_ns hns (vec F 1 0) z m' hm0 hmpos hcr).elim
  have hU0n : ‖vec F 1 0‖ = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := norm_vec_10 F
  have hUne : U ≠ 0 := by
    intro h; rw [h, smul_zero] at hU0; rw [hU0, norm_zero] at hU0n; linarith
  obtain ⟨ℓ, hℓdef⟩ : ∃ ℓ : ℝ, ‖U‖ = ℓ := ⟨_, rfl⟩
  have hℓ : 0 < ℓ := hℓdef ▸ norm_pos_iff.mpr hUne
  have hUe : U = (ℓ / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) • vec F 1 0 := flank_eq hS hU0 hℓdef hU0n hb0
  have hrhoU : rho F U = 0 := by
    have := congrArg (rho F) hU0
    rw [map_smul, rho_vec F FC, smul_eq_mul] at this
    rcases mul_eq_zero.mp (by linarith : S * rho F U = 0) with h | h
    · linarith
    · exact h
  have hrhoW : 0 < rho F W := by
    have hW := vec_coords F FC W
    rw [hW, cross_vec, cross_vec] at hside
    rw [hW, rho_vec F FC]
    nlinarith
  have hY : rho F (Lam F ((n : ℝ) + 1) 0) = rho F F.A := by rw [rho_Lam F FC, add_zero]
  have hall3 : ∀ k, rho F F.A ≤ rho F ((D.tile z).pts k) := by
    intro k
    have hk : (D.tile z).pts k ∈ Set.range (D.tile z).pts := ⟨k, rfl⟩
    rw [ApexPlacement.range_of_flank hmz hUW] at hk
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
    rcases hk with h | h | h <;> rw [h]
    · rw [hY]
    · rw [map_add, hY, hrhoU, add_zero]
    · rw [map_add, hY]; linarith
  obtain ⟨idx, hidx, hE⟩ : ∃ idx : Fin 3, (z, idx) ∈ leftChain F ∧
      EdgeIs D (z, idx) (Lam F ((n : ℝ) + 1) 0) (Lam F ((n : ℝ) + 1) 0 + U) := by
    rcases hUW with ⟨h1, -⟩ | ⟨h1, -⟩
    · have e1 : (D.tile z).pts (mz + 1) = Lam F ((n : ℝ) + 1) 0 + U := by rw [h1]; abel
      refine ⟨mz, mem_leftChain F (by rw [hmz, hY]) (by rw [e1, map_add, hY, hrhoU, add_zero])
        hall3, ?_⟩
      simp only [EdgeIs]; rw [hmz, e1]
    · have e1 : (D.tile z).pts (mz + 2) = Lam F ((n : ℝ) + 1) 0 + U := by rw [h1]; abel
      have e2 : (D.tile z).pts (mz + 2 + 1) = Lam F ((n : ℝ) + 1) 0 := by
        rw [fin3_add_two_add_one]; exact hmz
      refine ⟨mz + 2, mem_leftChain F (by rw [e1, map_add, hY, hrhoU, add_zero])
        (by rw [e2, hY]) hall3, ?_⟩
      simp only [EdgeIs]; rw [e1, e2, Set.pair_comm]
  have hUlam : Lam F ((n : ℝ) + 1) 0 + U =
      Lam F ((n : ℝ) + 1 + ℓ / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)) 0 := by
    rw [hUe, vec_smul]; apply Lam_add_eq F <;> ring
  rw [hUlam] at hE
  have hlb := hword (z, idx) hidx _ _ (by positivity) (by linarith) hℓ hE
  have hU1 : U = vec F 1 0 := by rw [hUe, hlb, div_self hb0.ne', one_smul]
  have hang := localAngle_at_own_vertex_mem D α β γ F.hM.hα' F.hM.hβ' F.hM.hγ' z mz
  rw [hmz] at hang
  rcases hang with hz | hz | hz
  · obtain ⟨hn, hopp⟩ := (corner_dataH F hmz hUW).2 hz
    have hWc : ‖W‖ = (f : ℝ) ^ 2 := by
      rcases hn with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact h2
      · rw [hℓdef, hlb] at h1; exact absurd h1 hbc'
    have hs2 : cross (vec F 1 0) (vec F 0 1) * cross (vec F 1 0) (vec F (1 + cb e f) (-1)) < 0 := by
      rw [cross_vec, cross_vec]; nlinarith
    have hr := ident hmz hUW hU1 (by intro h; rw [h, norm_zero] at hU0n; linarith)
      (by have := side_of_across hS hU0 hside hs2; rwa [hU1] at this)
      (by rw [hWc, norm_vec_01]) (by rw [hopp, dist_add_vec, sub_zero, zero_sub, norm_vec_1m1])
    refine ⟨z, ?_⟩
    rw [hr, Lam_add_eq F rfl (add_zero _), Lam_add_eq F (add_zero _) rfl]
    simp only [Up, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add]
  · exfalso
    obtain ⟨hn, -⟩ := (corner_dataH F hmz hUW).1 hz
    rcases hn with ⟨h1, -⟩ | ⟨h1, -⟩
    · rw [hℓdef, hlb] at h1; exact hab h1.symm
    · rw [hℓdef, hlb] at h1; exact hbc' h1
  · exfalso
    rcases mem_of_card_two h0U g0 gU cG hz with rfl | rfl
    · exact ne_of_flank_lam F FC hmz hUW hS hU0 r0 (d1 := -1) (e1 := 0) (d2 := cb e f) (e2 := -1)
        (by ring) (by ring) (by ring) (by ring) (fun S' hS' h1 h2 => by linarith)
        (fun S' hS' h1 h2 => by linarith) rfl
    · exact ne_of_flank_lam F FC hmz hUW hS hU0 rU (d1 := -1) (e1 := 0) (d2 := -1) (e2 := 1)
        (by ring) (by ring) (by ring) (by ring) (fun S' hS' h1 h2 => by linarith)
        (fun S' hS' h1 h2 => by linarith) rfl

theorem Nq_seed (L : LFrame F) (q : ℕ) (hN : Present D (Nq F q)) :
    ∃ ε ∈ rightChain F q, EdgeIs D ε (Lam F q 0)
      (Lam F q (((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2)) := by
  have FC := L.FC
  obtain ⟨-, hb0, hc0, -, -⟩ := consts F
  obtain ⟨hcb0, -⟩ := cb_pos F
  obtain ⟨iN, hr⟩ := hN
  rw [Nq_eq F FC] at hr
  have hq : (0 : ℝ) < ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 := by positivity
  have hP : Lam F q 0 ∈ Set.range (D.tile iN).pts := by rw [hr]; exact mem3_2
  have hQ : Lam F q (((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2) ∈ Set.range (D.tile iN).pts := by
    rw [hr]; exact mem3_3
  obtain ⟨m, hm⟩ := edge_idx hP hQ (Lam_ne F FC (Or.inr (by intro h; linarith)))
  have hall : ∀ k, col F F.A + q ≤ col F ((D.tile iN).pts k) := by
    intro k
    have : (D.tile iN).pts k ∈ Set.range (D.tile iN).pts := ⟨k, rfl⟩
    rw [hr] at this
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with h | h | h <;> rw [h, col_Lam F FC] <;> linarith
  rcases hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨(iN, m), mem_rightChain F FC h1 h2 hall, by simp only [EdgeIs]; rw [h1, h2]⟩
  · exact ⟨(iN, m), mem_rightChain F FC h1 h2 hall,
      by simp only [EdgeIs]; rw [h1, h2, Set.pair_comm]⟩

theorem start_of_edge (L : LFrame F) (x ℓ : ℝ) (hℓ : 0 < ℓ) {ε : Fin N × Fin 3}
    (hε : ε ∈ rightChain F x) (hE : EdgeIs D ε (Lam F x 0) (Lam F x ℓ)) :
    ¬ RStr F x (Lam F x 0) := by
  classical
  have FC := L.FC
  obtain ⟨-, -, hc0, -, -⟩ := consts F
  have hu0 : F.uL ≠ 0 := TraceCovering.ne_zero_of_norm F.huL
  have hg : col F ≠ 0 := col_ne F FC
  have hg' : (-(col F) : Plane →ₗ[ℝ] ℝ) ≠ 0 := fun h => hg (neg_eq_zero.mp h)
  have hgd : ∀ y, (-(col F)) y = -(col F (Lam F x 0)) ↔ col F y = col F (Lam F x 0) :=
    TraceCovering.neg_iff
  have hgu : col F F.uL = 0 := col_uL F FC
  have hpt : ∀ y : ℝ, Lam F x y = Lam F x 0 + (y * (f : ℝ) ^ 2) • F.uL := fun y => Lam_line F _ y
  have hpq : (D.tile ε.1).pts ε.2 ≠ (D.tile ε.1).pts (ε.2 + 1) :=
    pts_ne _ (TraceCovering.fin3_succ_ne ε.2)
  have hℓc : 0 < ℓ * (f : ℝ) ^ 2 := by positivity
  have hedge : (D.tile ε.1).edge ε.2 = segment ℝ (Lam F x 0 + (0 : ℝ) • F.uL)
      (Lam F x 0 + (ℓ * (f : ℝ) ^ 2) • F.uL) := by
    have e0 : Lam F x 0 + (0 : ℝ) • F.uL = Lam F x 0 := by rw [zero_smul, add_zero]
    rw [Tri.edge, e0, ← hpt ℓ]
    rcases pair_cases hE hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, segment_symm]
  have hin := fun y => TraceCovering.mem_edge_iff hgd hg rfl hgu hu0 hε y
  have hX1 := (hin 0).mp (by rw [hedge]; exact left_mem_segment ℝ _ _)
  have hX2 := (hin (ℓ * (f : ℝ) ^ 2)).mp (by rw [hedge]; exact right_mem_segment ℝ _ _)
  intro hstr
  have hstr' : TraceCovering.Straddled D.toDissection (-(col F)) (-(col F (Lam F x 0)))
      (Lam F x 0 + (0 : ℝ) • F.uL) := by rw [zero_smul, add_zero]; exact hstr
  obtain ⟨ε', hε', hlo, hhi⟩ := (TraceCovering.str_iff hgd hg rfl hgu hu0 0).mp hstr'
  by_cases hεe : ε' = ε
  · subst hεe
    have hlo' := (hin (TraceCovering.lo D.toDissection (Lam F x 0) F.uL ε')).mpr
      ⟨le_rfl, by linarith⟩
    rw [hedge, TraceCovering.segment_param] at hlo'
    obtain ⟨x', hx', hxe⟩ := hlo'
    have := TraceCovering.lm_injective hu0 hxe
    rw [min_eq_left hℓc.le] at hx'
    linarith [hx'.1]
  · have hsub := TraceCovering.meet hg' hgd hg rfl hgu hu0 ε' hε' ε hε hεe
    set δ := min (TraceCovering.hi D.toDissection (Lam F x 0) F.uL ε') (ℓ * (f : ℝ) ^ 2) / 2
      with hδ
    have hδ0 : 0 < δ := by rw [hδ]; exact half_pos (lt_min hhi hℓc)
    have hδ1 : δ < TraceCovering.hi D.toDissection (Lam F x 0) F.uL ε' := by
      have := min_le_left (TraceCovering.hi D.toDissection (Lam F x 0) F.uL ε') (ℓ * (f : ℝ) ^ 2)
      rw [hδ]; linarith
    have hδ2 : δ ≤ ℓ * (f : ℝ) ^ 2 := by
      have := min_le_right (TraceCovering.hi D.toDissection (Lam F x 0) F.uL ε') (ℓ * (f : ℝ) ^ 2)
      rw [hδ]; linarith
    have := hsub ⟨⟨hlo.le, hhi.le⟩, hX1⟩ ⟨⟨by linarith, hδ1.le⟩, ⟨by linarith [hX1.1], by
      linarith [hX2.2]⟩⟩
    linarith

theorem row_down (L : LFrame F) (n : ℕ) (hnf : n + 2 ≤ f)
    (hUp : ∀ i t, i + t ≤ n → Present D (Up F i t))
    (hDn : ∀ i t, i + t + 1 ≤ n → Present D (Dn F i t))
    (hns : ∀ z, (D.tile z).localAngle (Lam F ((n : ℝ) + 1) 0) ≠ Real.pi ∧
      (D.tile z).localAngle (Lam F ((n : ℝ) + 1) 0) ≠ 2 * Real.pi)
    (hγ0 : ∀ iG : Fin N, Set.range (D.tile iG).pts = Up F n 0 → ∀ z : Fin N, z ≠ iG →
      ∀ (mz : Fin 3) (U W : Plane) (S : ℝ), (D.tile z).pts mz = Lam F ((n : ℝ) + 1) 0 →
      IsFlankPair (D.tile z) mz (Lam F ((n : ℝ) + 1) 0) U W → 0 < S → vec F (-1) 1 = S • U →
      (D.tile z).localAngle (Lam F ((n : ℝ) + 1) 0) ≠ γ) :
    ∀ i t, i + t = n → Present D (Dn F i t) := by
  classical
  have FC := L.FC
  have hnfR : (n : ℝ) + 2 ≤ f := by exact_mod_cast hnf
  have hs0 : ¬ TraceCovering.Straddled D.toDissection (-(lev F))
      (-(lev F F.A + (((n + 1 : ℕ) : ℝ) + ((0 : ℕ) : ℝ)))) (Lam F ((n + 1 : ℕ) : ℝ) ((0 : ℕ) : ℝ)) := by
    rw [Nat.cast_zero, Nat.cast_succ]; exact nstr_of_ns hns _ _
  have hall := row_all_gen F L (n + 1) 0 (by omega) (by omega)
    (fun i t hi hit => hUp i t (by omega)) hs0
  have key : ∀ k, ∀ i, i + k = n → Present D (Dn F i k) := by
    intro k
    induction k with
    | zero =>
      intro i hi
      have hin : i = n := by omega
      rw [hin]
      obtain ⟨iG, hrG⟩ := hUp n 0 (by omega)
      exact row_one_gen F L (n + 1) 0 n 0 le_rfl (by omega) (by omega) hall hrG
        (by rw [Nat.cast_zero]; exact hedge_of_ns hns (vec F (-1) 1))
        (by rw [Nat.cast_zero]; exact hγ0 iG hrG)
    | succ k ih =>
      intro i hi
      obtain ⟨iG, hrG⟩ := hUp i (k + 1) (by omega)
      obtain ⟨iA, hrA⟩ := hDn i k (by omega)
      obtain ⟨iG2, hrG2⟩ := ih (i + 1) (by omega)
      have hik : ((i + k + 1 : ℕ) : ℝ) = n := by exact_mod_cast (by omega : i + k + 1 = n)
      push_cast at hik
      have hYint : Lam F ((i : ℝ) + 1) ((k + 1 : ℕ) : ℝ) ∈ interior D.target.carrier :=
        Lam_interior F FC (by positivity) (by positivity) (by push_cast; linarith)
      have gA : (D.tile iA).localAngle (Lam F ((i : ℝ) + 1) ((k + 1 : ℕ) : ℝ)) = α := by
        rw [Nat.cast_succ]; exact (Dn_angles F hrA).2.2
      have gG : (D.tile iG).localAngle (Lam F ((i : ℝ) + 1) ((k + 1 : ℕ) : ℝ)) = γ :=
        (Up_angles F hrG).2.1
      have gG2 : (D.tile iG2).localAngle (Lam F ((i : ℝ) + 1) ((k + 1 : ℕ) : ℝ)) = γ := by
        rw [Nat.cast_succ]; have := (Dn_angles F hrG2).2.1
        simp only [Nat.cast_add, Nat.cast_one] at this; exact this
      have rG2 : Set.range (D.tile iG2).pts = {Lam F ((i : ℝ) + 1) ((k + 1 : ℕ) : ℝ),
          Lam F ((i : ℝ) + 1 + 1) k, Lam F ((i : ℝ) + 1 + 1) ((k + 1 : ℕ) : ℝ)} := by
        rw [hrG2]; simp only [Dn, Nat.cast_add, Nat.cast_one]
        ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
      have hG12 : iG ≠ iG2 := ne_of_range hrG hrG2 (p := Lam F i ((k + 1 : ℕ) : ℝ))
        (by simp only [Up]; exact mem3_1)
        (by simp only [Dn, Nat.cast_add, Nat.cast_one]
            exact not_mem3 F FC (Or.inl (by intro h; linarith)) (Or.inl (by intro h; linarith))
              (Or.inl (by intro h; linarith)))
      obtain ⟨hns', cG⟩ := count_ag F hYint hG12 gA gG gG2
      exact row_one_gen F L (n + 1) 0 i (k + 1) (by omega) (by omega) (by omega) hall hrG
        (hedge_of_ns hns' (vec F (-1) 1))
        (fun z hzG mz U W S hmz hUW hS hU0 hzγ => by
          rcases mem_of_card_two hG12 gG gG2 cG hzγ with h | h
          · exact hzG h
          · exact ne_of_flank_lam F FC hmz hUW hS hU0 rG2 (d1 := 1) (e1 := -1) (d2 := 1)
              (e2 := 0) (by ring) (by push_cast; ring) (by ring) (by ring)
              (fun S' hS' h1 h2 => by linarith) (fun S' hS' h1 h2 => by linarith) h)
  intro i t hit
  exact key t i hit

theorem end_col (L : LFrame F) (n : ℕ) (hnf : n + 3 ≤ f) (hc1 : Present D (Col F (n + 1)))
    (hc0 : Present D (Col F n)) (hU : Present D (Up F n 0)) :
    (∀ z, (D.tile z).localAngle (Lam F ((n : ℝ) + 1) 0) ≠ Real.pi ∧
      (D.tile z).localAngle (Lam F ((n : ℝ) + 1) 0) ≠ 2 * Real.pi) ∧
    (∀ iG : Fin N, Set.range (D.tile iG).pts = Up F n 0 → ∀ z : Fin N, z ≠ iG →
      ∀ (mz : Fin 3) (U W : Plane) (S : ℝ), (D.tile z).pts mz = Lam F ((n : ℝ) + 1) 0 →
      IsFlankPair (D.tile z) mz (Lam F ((n : ℝ) + 1) 0) U W → 0 < S → vec F (-1) 1 = S • U →
      (D.tile z).localAngle (Lam F ((n : ℝ) + 1) 0) ≠ γ) := by
  classical
  have FC := L.FC
  obtain ⟨hcb0, -⟩ := cb_pos F
  have hnR : (n : ℝ) + 3 ≤ f := by exact_mod_cast hnf
  have hXint : Lam F ((n : ℝ) + 1) 0 ∈ interior D.target.carrier :=
    Lam_interior F FC (by positivity) le_rfl (by linarith)
  obtain ⟨i1, hr1⟩ := hc1
  obtain ⟨i0, hr0⟩ := hc0
  rw [Col_eq F FC] at hr1 hr0
  push_cast at hr1
  have r1 : Set.range (D.tile i1).pts = {Lam F ((n : ℝ) + 1) 0, Lam F ((n : ℝ) + 1 + 1) 0,
      Lam F ((n : ℝ) + 1 + 1 + cb e f) (-1)} := by
    rw [hr1]; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  have r0 : Set.range (D.tile i0).pts = {Lam F ((n : ℝ) + 1) 0, Lam F n 0,
      Lam F ((n : ℝ) + 1 + cb e f) (-1)} := by
    rw [hr0]; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  have g1 : (D.tile i1).localAngle (Lam F ((n : ℝ) + 1) 0) = α := by
    apply (angle_of_range F r1).1
    rw [dist_Lam, show (n : ℝ) + 1 + 1 - ((n : ℝ) + 1 + 1 + cb e f) = -cb e f by ring,
      show (0 : ℝ) - -1 = 1 by ring,
      show vec F (-cb e f) 1 = - vec F (cb e f) (-1) by rw [vec_neg]; norm_num, norm_neg, norm_VP]
  have g0 : (D.tile i0).localAngle (Lam F ((n : ℝ) + 1) 0) = γ := by
    apply (angle_of_range F r0).2.2
    rw [dist_Lam, show (n : ℝ) - ((n : ℝ) + 1 + cb e f) = -(1 + cb e f) by ring,
      show (0 : ℝ) - -1 = 1 by ring,
      show vec F (-(1 + cb e f)) 1 = - vec F (1 + cb e f) (-1) by rw [vec_neg]; norm_num,
      norm_neg, norm_V]
  have key : ∀ iG : Fin N, Set.range (D.tile iG).pts = Up F n 0 →
      (D.tile iG).localAngle (Lam F ((n : ℝ) + 1) 0) = γ ∧ i0 ≠ iG := by
    intro iG hrG
    refine ⟨by have := (Up_angles F hrG).2.1; simp only [Nat.cast_zero] at this; exact this, ?_⟩
    have rU : Set.range (D.tile iG).pts = {Lam F ((n : ℝ) + 1) 0, Lam F n 0, Lam F n 1} := by
      rw [hrG]; simp only [Up, Nat.cast_zero, zero_add]
      ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
    exact (ne_of_range rU r0 (p := Lam F n 1) mem3_3
      (not_mem3 F FC (Or.inr (by norm_num)) (Or.inr (by norm_num)) (Or.inr (by norm_num)))).symm
  obtain ⟨iU, hrU⟩ := hU
  obtain ⟨gU, h0U⟩ := key iU hrU
  refine ⟨(count_ag F hXint h0U g1 g0 gU).1, fun iG hrG z hzG mz U W S hmz hUW hS hU0 hzγ => ?_⟩
  obtain ⟨gG, h0G⟩ := key iG hrG
  obtain ⟨-, cG⟩ := count_ag F hXint h0G g1 g0 gG
  rcases mem_of_card_two h0G g0 gG cG hzγ with h | h
  · exact ne_of_flank_lam F FC hmz hUW hS hU0 r0 (d1 := -1) (e1 := 0) (d2 := cb e f) (e2 := -1)
      (by ring) (by ring) (by ring) (by ring) (fun S' hS' h1 h2 => by linarith)
      (fun S' hS' h1 h2 => by nlinarith) h
  · exact hzG h

theorem end_N (L : LFrame F) (q' : ℕ) (hqf : q' + 2 ≤ f) (hc0 : Present D (Col F q'))
    (hN : Present D (Nq F (q' + 1))) (hU : Present D (Up F q' 0)) :
    (∀ z, (D.tile z).localAngle (Lam F ((q' : ℝ) + 1) 0) ≠ Real.pi ∧
      (D.tile z).localAngle (Lam F ((q' : ℝ) + 1) 0) ≠ 2 * Real.pi) ∧
    (∀ iG : Fin N, Set.range (D.tile iG).pts = Up F q' 0 → ∀ z : Fin N, z ≠ iG →
      ∀ (mz : Fin 3) (U W : Plane) (S : ℝ), (D.tile z).pts mz = Lam F ((q' : ℝ) + 1) 0 →
      IsFlankPair (D.tile z) mz (Lam F ((q' : ℝ) + 1) 0) U W → 0 < S → vec F (-1) 1 = S • U →
      (D.tile z).localAngle (Lam F ((q' : ℝ) + 1) 0) ≠ γ) := by
  classical
  have FC := L.FC
  obtain ⟨-, hb0, hc0', -, -⟩ := consts F
  obtain ⟨hcb0, -⟩ := cb_pos F
  have hqR : (q' : ℝ) + 2 ≤ f := by exact_mod_cast hqf
  have hXint : Lam F ((q' : ℝ) + 1) 0 ∈ interior D.target.carrier :=
    Lam_interior F FC (by positivity) le_rfl (by linarith)
  have hbc : (0 : ℝ) < ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 := by positivity
  obtain ⟨i0, hr0⟩ := hc0
  obtain ⟨iN, hrN⟩ := hN
  rw [Col_eq F FC] at hr0
  rw [Nq_eq F FC] at hrN
  push_cast at hrN
  have r0 : Set.range (D.tile i0).pts = {Lam F ((q' : ℝ) + 1) 0, Lam F q' 0,
      Lam F ((q' : ℝ) + 1 + cb e f) (-1)} := by
    rw [hr0]; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  have rN : Set.range (D.tile iN).pts = {Lam F ((q' : ℝ) + 1) 0,
      Lam F ((q' : ℝ) + 1 + cb e f) (-1),
      Lam F ((q' : ℝ) + 1) (((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2)} := by
    rw [hrN]; ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
  have g0 : (D.tile i0).localAngle (Lam F ((q' : ℝ) + 1) 0) = γ := by
    apply (angle_of_range F r0).2.2
    rw [dist_Lam, show (q' : ℝ) - ((q' : ℝ) + 1 + cb e f) = -(1 + cb e f) by ring,
      show (0 : ℝ) - -1 = 1 by ring,
      show vec F (-(1 + cb e f)) 1 = - vec F (1 + cb e f) (-1) by rw [vec_neg]; norm_num,
      norm_neg, norm_V]
  have gN : (D.tile iN).localAngle (Lam F ((q' : ℝ) + 1) 0) = γ := by
    apply (angle_of_range F rN).2.2
    rw [dist_Lam, show (q' : ℝ) + 1 + cb e f - ((q' : ℝ) + 1) = cb e f by ring,
      show (-1 : ℝ) - ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2
        = -1 - ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 by ring, norm_MN]
  have h0N : i0 ≠ iN := ne_of_range r0 rN (p := Lam F q' 0) mem3_2
    (not_mem3 F FC (Or.inl (by intro h; linarith)) (Or.inl (by intro h; linarith))
      (Or.inl (by intro h; linarith)))
  have key : ∀ iG : Fin N, Set.range (D.tile iG).pts = Up F q' 0 →
      (D.tile iG).localAngle (Lam F ((q' : ℝ) + 1) 0) = γ ∧ i0 ≠ iG ∧ iN ≠ iG := by
    intro iG hrG
    refine ⟨by have := (Up_angles F hrG).2.1; simp only [Nat.cast_zero] at this; exact this, ?_, ?_⟩
    · have rU : Set.range (D.tile iG).pts = {Lam F ((q' : ℝ) + 1) 0, Lam F q' 0, Lam F q' 1} := by
        rw [hrG]; simp only [Up, Nat.cast_zero, zero_add]
        ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
      exact (ne_of_range rU r0 (p := Lam F q' 1) mem3_3
        (not_mem3 F FC (Or.inr (by norm_num)) (Or.inr (by norm_num)) (Or.inr (by norm_num)))).symm
    · have rU : Set.range (D.tile iG).pts = {Lam F ((q' : ℝ) + 1) 0, Lam F q' 0, Lam F q' 1} := by
        rw [hrG]; simp only [Up, Nat.cast_zero, zero_add]
        ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_comm, or_left_comm, or_assoc]
      exact (ne_of_range rU rN (p := Lam F q' 0) mem3_2
        (not_mem3 F FC (Or.inl (by intro h; linarith)) (Or.inl (by intro h; linarith))
          (Or.inl (by intro h; linarith)))).symm
  obtain ⟨iU, hrU⟩ := hU
  obtain ⟨gU, h0U, hNU⟩ := key iU hrU
  refine ⟨(count_ggg F hXint h0N h0U hNU g0 gN gU).1,
    fun iG hrG z hzG mz U W S hmz hUW hS hU0 hzγ => ?_⟩
  obtain ⟨gG, h0G, hNG⟩ := key iG hrG
  rcases (count_ggg F hXint h0N h0G hNG g0 gN gG).2 z hzγ with h | h | h
  · exact ne_of_flank_lam F FC hmz hUW hS hU0 r0 (d1 := -1) (e1 := 0) (d2 := cb e f) (e2 := -1)
      (by ring) (by ring) (by ring) (by ring) (fun S' hS' h1 h2 => by linarith)
      (fun S' hS' h1 h2 => by nlinarith) h
  · exact ne_of_flank_lam F FC hmz hUW hS hU0 rN (d1 := cb e f) (e1 := -1) (d2 := 0)
      (e2 := ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2) (by ring) (by ring) (by ring) (by ring)
      (fun S' hS' h1 h2 => by nlinarith) (fun S' hS' h1 h2 => by linarith) h
  · exact hzG h

theorem triangle (L : LFrame F) (q : ℕ) (hq1 : 1 ≤ q) (hqf : q + 1 ≤ f)
    (hcol : ∀ j < q, Present D (Col F j)) (hN : Present D (Nq F q)) :
    ∀ n, 1 ≤ n → n ≤ q → (∀ i t, i + t + 1 ≤ n → Present D (Up F i t)) ∧
      (∀ i t, i + t + 2 ≤ n → Present D (Dn F i t)) := by
  have FC := L.FC
  have hword := matched_word F L q hq1 hqf hcol hN
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro hn1 hnq
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · refine ⟨fun i t hit => ?_, fun i t hit => by omega⟩
      have hi : i = 0 := by omega
      have ht : t = 0 := by omega
      rw [hi, ht]
      obtain ⟨i3, h3⟩ := F.hT3
      refine ⟨i3, ?_⟩
      rw [h3]; simp only [Up, Nat.cast_zero, zero_add]
      rw [Lam_zero_zero, ← P_eq F]
      simp only [Lam, vec, v, zero_smul, zero_add, one_smul]
    · obtain ⟨hU, hD⟩ := ih (by omega) (by omega)
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      
      obtain ⟨hns, hγ0⟩ := end_col F L n' (by omega) (hcol (n' + 1) (by omega)) (hcol n' (by omega))
        (hU n' 0 (by omega))
      have hDnew := row_down F L n' (by omega) (fun i t h => hU i t (by omega))
        (fun i t h => hD i t (by omega)) hns hγ0
      
      have hUnew : ∀ i t, i + t = n' + 1 → Present D (Up F i t) := by
        intro i t hit
        rcases Nat.eq_zero_or_pos i with rfl | hi0
        · have ht : t = n' + 1 := by omega
          rw [ht]
          exact slot_leg F L n' (by omega) (hU 0 n' (by omega)) (hDnew 0 n' (by omega))
        · rcases Nat.eq_zero_or_pos t with rfl | ht0
          · have hi : i = n' + 1 := by omega
            rw [hi]
            exact matched_slot F L q n' (by omega) hqf hword (hcol (n' + 1) (by omega))
              (hcol n' (by omega)) (hU n' 0 (by omega))
          · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
            obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
            rcases slot_int F L i' t' (by omega) (hD i' t' (by omega)) (hU (i' + 1) t' (by omega))
                (hDnew i' (t' + 1) (by omega)) (hU i' (t' + 1) (by omega))
                (hDnew (i' + 1) t' (by omega)) with h | hXs
            · exact h
            · exfalso
              
              apply rw_frame F L (i' + 1) (n' + 1) (by omega) (by omega) (by omega)
              refine ⟨fun i t hi ht => ⟨hU i t ht, ?_⟩, ?_, ?_⟩
              · rcases Nat.lt_or_ge (i + t + 1) (n' + 1) with h | h
                · exact hD i t (by omega)
                · exact hDnew i t (by omega)
              · exact start_of_up F L (i' + 1) (hU (i' + 1) 0 (by omega))
              · obtain ⟨ε, hε, hE⟩ := seed_of_Xs F L _ _ hXs
                refine ⟨ε, by push_cast; exact hε, (t' : ℝ) + 1, by positivity, ?_, by
                  push_cast; exact hE⟩
                have : ((i' + 1 + (t' + 1) : ℕ) : ℝ) = ((n' + 1 : ℕ) : ℝ) := by rw [hit]
                push_cast at this ⊢; linarith
      refine ⟨fun i t hit => ?_, fun i t hit => ?_⟩
      · rcases Nat.lt_or_ge (i + t + 1) (n' + 1 + 1) with h | h
        · exact hU i t (by omega)
        · exact hUnew i t (by omega)
      · rcases Nat.lt_or_ge (i + t + 2) (n' + 1 + 1) with h | h
        · exact hD i t (by omega)
        · exact hDnew i t (by omega)

theorem pka_frame (L : LFrame F) (q : ℕ) (hq1 : 1 ≤ q) (hqf : q + 1 ≤ f)
    (hcol : ∀ j < q, Present D (Col F j)) (hN : Present D (Nq F q)) : False := by
  have FC := L.FC
  obtain ⟨hU, hD⟩ := triangle F L q hq1 hqf hcol hN q hq1 le_rfl
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  obtain ⟨hns, hγ0⟩ := end_N F L q' (by omega) (hcol q' (by omega)) hN (hU q' 0 (by omega))
  have hDq := row_down F L q' (by omega) (fun i t h => hU i t (by omega))
    (fun i t h => hD i t (by omega)) hns hγ0
  obtain ⟨ε, hε, hE⟩ := Nq_seed F L (q' + 1) hN
  obtain ⟨-, hb0, hc0, -, -⟩ := consts F
  have hbc : (0 : ℝ) < ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) / (f : ℝ) ^ 2 := by positivity
  apply rw_frame F L (q' + 1) (q' + 1) hq1 le_rfl hqf
  refine ⟨fun i t hi ht => ⟨hU i t ht, ?_⟩, start_of_edge F L _ _ hbc hε hE,
    ⟨ε, hε, 0, le_rfl, by simp, by rw [zero_add]; exact hE⟩⟩
  rcases Nat.lt_or_ge (i + t + 1) (q' + 1) with h | h
  · exact hD i t (by omega)
  · exact hDq i t (by omega)

theorem pka_real_all {k : Fin 3} (h : ApexFrameReal.M1Data D e f α β γ k)
    (FC : ApexPlacement.FrameCoords F) (q : ℕ) (hq1 : 1 ≤ q) (hqf : q + 1 ≤ f)
    (hcol : ∀ j < q, Present D (Col F j)) : ¬ Present D (Nq F q) :=
  fun hN => pka_frame F (lframe_real F h FC) q hq1 hqf hcol hN

theorem pka_real {k : Fin 3} (h : ApexFrameReal.M1Data D e f α β γ k) :
    ∃ F : HFrame D e f α β γ, ApexPlacement.FrameCoords F ∧
      ∀ q : ℕ, 1 ≤ q → q + 1 ≤ f → (∀ j < q, Present D (Col F j)) → ¬ Present D (Nq F q) := by
  obtain ⟨F, FC⟩ := ApexLegWord.exists_hframe_coords_m1 D h.hco h.he h.hef h.hM h.hAng k
    h.hcorner h.hβ1 h.hβ2 h.hleg1 h.hleg2 h.hbase
  exact ⟨F, FC, fun q hq1 hqf hcol => pka_real_all F h FC q hq1 hqf hcol⟩

theorem pka_mirror (L : LFrame F) {M : Plane} (hMir : IsMirror F.A F.V F.P M) (q : ℕ) (hq1 : 1 ≤ q)
    (hqf : q + 1 ≤ f) (hcol : ∀ j < q, Present D (Col F j)) :
    ¬ Present D {F.V + ((q : ℝ) - 1) • (F.P - F.A), F.P + ((q : ℝ) - 1) • (F.P - F.A),
      M + ((q : ℝ) - 1) • (F.P - F.A)} := by
  intro hN
  apply pka_frame F L q hq1 hqf hcol
  rw [ApexR2Frame.mirror_eq F L.FC hMir, add_right_comm] at hN
  exact hN

end Erdos634.Draft.RowWallReal
end PackMod_50_01

section PackMod_50_02
open Complex MeasureTheory Set

namespace Erdos634.KConj

open Erdos634.Geometry Erdos634.Geometry.CaseA.LemmaV Erdos634.KMoment Erdos634.CertCoord

variable {n m : ℕ} (hn : 0 < n) (σ : Kf n →ₐ[ℚ] ℂ)
  (hσ : σ (IntermediateField.AdjoinSimple.gen ℚ (zeta n)) = zeta n ^ m) (hm4 : (HMod.hMod (m) (4)) = 1)

noncomputable def reK (x : Kf n) : Kf n := (x + conjK n x) / 2

noncomputable def imK (x : Kf n) : Kf n := (x - conjK n x) / (2 * ⟨I, I_mem hn⟩)

theorem coe_reK (x : Kf n) : ((reK x : Kf n) : ℂ) = (((x : ℂ).re : ℝ) : ℂ) := by
  rw [Complex.re_eq_add_conj, reK]; simp [coe_conjK]; norm_cast

theorem coe_imK (x : Kf n) : ((imK hn x : Kf n) : ℂ) = (((x : ℂ).im : ℝ) : ℂ) := by
  rw [Complex.im_eq_sub_conj, imK]; simp [coe_conjK]; norm_cast

include hσ in
theorem sigma_reK (x : Kf n) : σ (reK x) = (((σ x).re : ℝ) : ℂ) := by
  rw [reK, map_div₀, map_add, sigma_conj σ hσ, Complex.re_eq_add_conj, map_ofNat]

include hσ hm4 in
theorem sigma_imK (x : Kf n) : σ (imK hn x) = (((σ x).im : ℝ) : ℂ) := by
  rw [imK, map_div₀, map_sub, sigma_conj σ hσ, map_mul, sigma_I σ hσ hn hm4,
    Complex.im_eq_sub_conj, map_ofNat]

noncomputable def cK (T : Tri) (hT : ∀ k, toC (T.pts k) ∈ Kf n) : Fin 3 → Fin 2 → Kf n :=
  fun k => ![reK ⟨toC (T.pts k), hT k⟩, imK hn ⟨toC (T.pts k), hT k⟩]

theorem alg_cK (T : Tri) (hT : ∀ k, toC (T.pts k) ∈ Kf n) (k : Fin 3) (v : Fin 2) :
    algebraMap (Kf n) ℂ (cK hn T hT k v) = ((cT T k v : ℝ) : ℂ) := by
  fin_cases v
  · show ((reK _ : Kf n) : ℂ) = _; rw [coe_reK]; simp [toC_re, cT]
  · show ((imK hn _ : Kf n) : ℂ) = _; rw [coe_imK]; simp [toC_im, cT]

theorem detc_cK (T : Tri) (hT : ∀ k, toC (T.pts k) ∈ Kf n) :
    algebraMap (Kf n) ℂ (detc (cK hn T hT)) = ((T.det : ℝ) : ℂ) := by
  rw [map_detc, ← detc_cT]
  simp only [alg_cK]
  rw [← Complex.ofRealHom_eq_coe, map_detc]; rfl

theorem alg_Λ (T : Tri) (hT : ∀ k, toC (T.pts k) ∈ Kf n) (i j : ℕ) :
    algebraMap (Kf n) ℂ (Λ (Qm (cK hn T hT) i j)) = ((Λ (Qm (cT T) i j) : ℝ) : ℂ) := by
  rw [map_Λ, map_Qm]
  have h2 := map_Λ Complex.ofRealHom (Qm (cT T) i j)
  rw [map_Qm] at h2
  rw [Complex.ofRealHom_eq_coe] at h2
  rw [h2]
  congr 2
  funext k v
  exact alg_cK hn T hT k v

noncomputable def sw (T : Tri) (hT : ∀ k, toC (T.pts k) ∈ Kf n) (k : Fin 3) : ℂ :=
  σ ⟨toC (T.pts k), hT k⟩

theorem dissection_integral_sum {N : ℕ} (D : Dissection N) {h : Plane → ℝ} (hh : Continuous h) :
    ∑ i, ∫ x in (D.tile i).carrier, h x = ∫ x in D.target.carrier, h x := by
  rw [← D.covers, integral_iUnion_ae (fun i => (D.tile i).nullMeasurableSet)
    (fun i j hij => D.aedisjoint hij), tsum_fintype]
  rw [D.covers]
  exact hh.continuousOn.integrableOn_compact D.target.isCompact

theorem vol_pos_of (T : Tri) {V : Set Plane} (hV : IsOpen V) {x : Plane} (hx : x ∈ V)
    (hxT : x ∈ T.carrier) : 0 < volume (V ∩ interior T.carrier) := by
  have hcl : x ∈ closure (interior T.carrier) := by
    rw [T.convex.closure_interior_eq_closure_of_nonempty_interior T.interior_nonempty]
    exact subset_closure hxT
  obtain ⟨y, hyV, hyI⟩ := mem_closure_iff.mp hcl V hV hx
  exact (hV.inter isOpen_interior).measure_pos volume ⟨y, hyV, hyI⟩

noncomputable def dissectionOfAe {N : ℕ} (tile : Fin N → Tri) (target : Tri) (hN : 0 < N)
    (h : ∀ᵐ x, ∑ i, (tile i).carrier.indicator (1 : Plane → ℝ) x
      = target.carrier.indicator 1 x) : Dissection N where
  target := target
  tile := tile
  covers := by
    have hbad : volume {x | ¬ (∑ i, (tile i).carrier.indicator (1 : Plane → ℝ) x
        = target.carrier.indicator 1 x)} = 0 := ae_iff.mp h
    have hnn : ∀ x i, 0 ≤ (tile i).carrier.indicator (1 : Plane → ℝ) x := fun x i =>
      indicator_nonneg (fun _ _ => zero_le_one) x
    apply Subset.antisymm
    · intro x hx
      by_contra hxT
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have hpos := vol_pos_of (tile i) target.isCompact.isClosed.isOpen_compl hxT hi
      apply (ne_of_gt hpos)
      refine measure_mono_null (fun y hy => ?_) hbad
      intro heq
      rw [indicator_of_notMem hy.1] at heq
      have h1 : (tile i).carrier.indicator (1 : Plane → ℝ) y = 1 :=
        indicator_of_mem (interior_subset hy.2) _
      have := Finset.single_le_sum (fun j _ => hnn y j) (Finset.mem_univ i)
      linarith
    · intro x hx
      by_contra hxU
      have hcl : IsClosed (⋃ i, (tile i).carrier) :=
        isClosed_iUnion_of_finite (fun i => (tile i).isCompact.isClosed)
      have hpos := vol_pos_of target hcl.isOpen_compl hxU hx
      apply (ne_of_gt hpos)
      refine measure_mono_null (fun y hy => ?_) hbad
      intro heq
      rw [indicator_of_mem (interior_subset hy.2)] at heq
      have : ∑ i, (tile i).carrier.indicator (1 : Plane → ℝ) y = 0 := by
        refine Finset.sum_eq_zero (fun i _ => indicator_of_notMem ?_ _)
        exact fun hi => hy.1 (mem_iUnion.mpr ⟨i, hi⟩)
      rw [this] at heq; norm_num at heq
  interiors_disjoint := by
    intro i j hij
    rw [Set.disjoint_iff]
    rintro x ⟨hxi, hxj⟩
    have hbad : volume {x | ¬ (∑ i, (tile i).carrier.indicator (1 : Plane → ℝ) x
        = target.carrier.indicator 1 x)} = 0 := ae_iff.mp h
    have hW : IsOpen (interior (tile i).carrier ∩ interior (tile j).carrier) :=
      isOpen_interior.inter isOpen_interior
    have hpos : 0 < volume (interior (tile i).carrier ∩ interior (tile j).carrier) :=
      hW.measure_pos volume ⟨x, hxi, hxj⟩
    apply (ne_of_gt hpos)
    refine measure_mono_null (fun y hy => ?_) hbad
    intro heq
    have hi1 : (tile i).carrier.indicator (1 : Plane → ℝ) y = 1 :=
      indicator_of_mem (interior_subset hy.1) _
    have hj1 : (tile j).carrier.indicator (1 : Plane → ℝ) y = 1 :=
      indicator_of_mem (interior_subset hy.2) _
    have hle : (tile i).carrier.indicator (1 : Plane → ℝ) y
        + (tile j).carrier.indicator (1 : Plane → ℝ) y
        ≤ ∑ k, (tile k).carrier.indicator (1 : Plane → ℝ) y := by
      rw [← Finset.sum_pair (f := fun k => (tile k).carrier.indicator (1 : Plane → ℝ) y) hij]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k _ _ => indicator_nonneg (fun _ _ => zero_le_one) y)
    have hT1 : target.carrier.indicator (1 : Plane → ℝ) y ≤ 1 := by
      by_cases hy' : y ∈ target.carrier
      · rw [indicator_of_mem hy']; rfl
      · rw [indicator_of_notMem hy']; norm_num
    linarith

section Phi

include hn hσ hm4

theorem sigma_cK (T : Tri) (hT : ∀ k, toC (T.pts k) ∈ Kf n) (k : Fin 3) :
    σ (cK hn T hT k 0) = (((sw σ T hT k).re : ℝ) : ℂ) ∧
    σ (cK hn T hT k 1) = (((sw σ T hT k).im : ℝ) : ℂ) := by
  exact ⟨sigma_reK σ hσ _, sigma_imK hn σ hσ hm4 _⟩

theorem phi_det_eq (T : Tri) (hT : ∀ k, toC (T.pts k) ∈ Kf n) :
    ((det3 (sw σ T hT 0).re (sw σ T hT 0).im (sw σ T hT 1).re (sw σ T hT 1).im
      (sw σ T hT 2).re (sw σ T hT 2).im : ℝ) : ℂ) = σ (detc (cK hn T hT)) := by
  rw [show σ (detc (cK hn T hT)) = σ.toRingHom (detc (cK hn T hT)) from rfl, map_detc]
  have h := fun k => sigma_cK hn σ hσ hm4 T hT k
  simp only [detc, det3]
  change _ = (σ (cK hn T hT 1 0) - σ (cK hn T hT 0 0)) * (σ (cK hn T hT 2 1) - σ (cK hn T hT 0 1))
    - (σ (cK hn T hT 1 1) - σ (cK hn T hT 0 1)) * (σ (cK hn T hT 2 0) - σ (cK hn T hT 0 0))
  rw [(h 0).1, (h 0).2, (h 1).1, (h 1).2, (h 2).1, (h 2).2]
  push_cast; ring

theorem phi_det_ne (T : Tri) (hT : ∀ k, toC (T.pts k) ∈ Kf n) :
    det3 (sw σ T hT 0).re (sw σ T hT 0).im (sw σ T hT 1).re (sw σ T hT 1).im
      (sw σ T hT 2).re (sw σ T hT 2).im ≠ 0 := by
  intro h
  have h1 := phi_det_eq hn σ hσ hm4 T hT
  rw [h, Complex.ofReal_zero] at h1
  have h2 : detc (cK hn T hT) = 0 := σ.toRingHom.injective (by rw [map_zero]; exact h1.symm)
  have h3 := detc_cK hn T hT
  rw [h2, map_zero] at h3
  exact T.det_ne_zero (by exact_mod_cast h3.symm)

noncomputable def phiTri (T : Tri) (hT : ∀ k, toC (T.pts k) ∈ Kf n) : Tri :=
  mkTri (sw σ T hT 0).re (sw σ T hT 0).im (sw σ T hT 1).re (sw σ T hT 1).im
    (sw σ T hT 2).re (sw σ T hT 2).im (phi_det_ne hn σ hσ hm4 T hT)

theorem phiTri_pts (T : Tri) (hT : ∀ k, toC (T.pts k) ∈ Kf n) (k : Fin 3) :
    (phiTri hn σ hσ hm4 T hT).pts k = mkPt (sw σ T hT k).re (sw σ T hT k).im := by
  fin_cases k <;> rfl

theorem toC_phiTri (T : Tri) (hT : ∀ k, toC (T.pts k) ∈ Kf n) (k : Fin 3) :
    toC ((phiTri hn σ hσ hm4 T hT).pts k) = sw σ T hT k := by
  rw [phiTri_pts, toC_apply]; simp [Complex.re_add_im]

theorem sigma_cK_phi (T : Tri) (hT : ∀ k, toC (T.pts k) ∈ Kf n) (k : Fin 3) (v : Fin 2) :
    σ (cK hn T hT k v) = ((cT (phiTri hn σ hσ hm4 T hT) k v : ℝ) : ℂ) := by
  have h := sigma_cK hn σ hσ hm4 T hT k
  fin_cases v
  · simp only [cT, phiTri_pts]; exact h.1
  · simp only [cT, phiTri_pts]; exact h.2

theorem phi_det (T : Tri) (hT : ∀ k, toC (T.pts k) ∈ Kf n) :
    (((phiTri hn σ hσ hm4 T hT).det : ℝ) : ℂ) = σ (detc (cK hn T hT)) := by
  rw [show σ (detc (cK hn T hT)) = σ.toRingHom (detc (cK hn T hT)) from rfl, map_detc, ← detc_cT]
  have e : (fun k v => σ.toRingHom (cK hn T hT k v))
      = fun k v => ((cT (phiTri hn σ hσ hm4 T hT) k v : ℝ) : ℂ) := by
    funext k v; exact sigma_cK_phi hn σ hσ hm4 T hT k v
  rw [e, ← Complex.ofRealHom_eq_coe, map_detc]; rfl

theorem phi_Λ (T : Tri) (hT : ∀ k, toC (T.pts k) ∈ Kf n) (i j : ℕ) :
    σ (Λ (Qm (cK hn T hT) i j)) = ((Λ (Qm (cT (phiTri hn σ hσ hm4 T hT)) i j) : ℝ) : ℂ) := by
  have h1 := map_Λ σ.toRingHom (Qm (cK hn T hT) i j)
  rw [map_Qm] at h1
  have h2 := map_Λ Complex.ofRealHom (Qm (cT (phiTri hn σ hσ hm4 T hT)) i j)
  rw [map_Qm] at h2
  change σ _ = _ at h1
  rw [h1, Complex.ofRealHom_eq_coe] at *
  rw [h2]
  congr 2
  funext k v
  exact sigma_cK_phi hn σ hσ hm4 T hT k v

variable {N : ℕ} (D : Dissection N) (hK : ∀ i k, toC ((D.tile i).pts k) ∈ Kf n)
  (hKT : ∀ k, toC (D.target.pts k) ∈ Kf n) (P : ℝ) (hP : ∀ i, |(D.tile i).det| = P)
  (hPT : |D.target.det| = N * P)

theorem phi_det_mul (T T' : Tri) (hT : ∀ k, toC (T.pts k) ∈ Kf n)
    (hT' : ∀ k, toC (T'.pts k) ∈ Kf n) (c : ℚ) (h : T.det = c * T'.det) :
    (phiTri hn σ hσ hm4 T hT).det = c * (phiTri hn σ hσ hm4 T' hT').det := by
  have hK : detc (cK hn T hT) = (c : Kf n) * detc (cK hn T' hT') := by
    apply (algebraMap (Kf n) ℂ).injective
    rw [map_mul, detc_cK, detc_cK, map_ratCast, h]; push_cast; ring
  have := phi_det hn σ hσ hm4 T hT
  rw [hK, map_mul, map_ratCast, ← phi_det hn σ hσ hm4 T' hT'] at this
  exact_mod_cast this

include hP hPT in

theorem phi_moment (i j : ℕ) :
    ∑ t, ∫ x in (phiTri hn σ hσ hm4 (D.tile t) (hK t)).carrier, (x 0) ^ i * (x 1) ^ j
      = ∫ x in (phiTri hn σ hσ hm4 D.target hKT).carrier, (x 0) ^ i * (x 1) ^ j := by
  have hN := D.pos
  set t0 : Fin N := ⟨0, hN⟩
  have hPpos : 0 < P := by rw [← hP t0]; exact abs_pos.mpr (D.tile t0).det_ne_zero
  
  have hreal : ∑ t, Λ (Qm (cT (D.tile t)) i j) = N * Λ (Qm (cT D.target) i j) := by
    have h := dissection_integral_sum D (h := fun x : Plane => (x 0) ^ i * (x 1) ^ j)
      (((cont_coord 0).pow i).mul ((cont_coord 1).pow j))
    simp only [integral_tri, hP, hPT] at h
    rw [← Finset.mul_sum] at h
    apply mul_left_cancel₀ hPpos.ne'
    rw [h]; ring
  
  have hK' : ∑ t, Λ (Qm (cK hn (D.tile t) (hK t)) i j) = N * Λ (Qm (cK hn D.target hKT) i j) := by
    apply (algebraMap (Kf n) ℂ).injective
    rw [map_sum, map_mul, map_natCast]
    simp only [alg_Λ]
    exact_mod_cast hreal
  
  have hphi : ∑ t, Λ (Qm (cT (phiTri hn σ hσ hm4 (D.tile t) (hK t))) i j)
      = N * Λ (Qm (cT (phiTri hn σ hσ hm4 D.target hKT)) i j) := by
    have := congrArg σ hK'
    rw [map_sum, map_mul, map_natCast] at this
    simp only [phi_Λ hn σ hσ hm4] at this
    exact_mod_cast this
  
  have hdt : ∀ t, ∃ c : ℚ, (c = 1 ∨ c = -1) ∧ (D.tile t).det = c * (D.tile t0).det := by
    intro t
    have := (hP t).trans (hP t0).symm
    rcases abs_eq_abs.mp this with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; simp⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; simp⟩
  have hdT : ∃ c : ℚ, (c = N ∨ c = -N) ∧ D.target.det = c * (D.tile t0).det := by
    have : |D.target.det| = |(N : ℝ) * (D.tile t0).det| := by
      rw [hPT, abs_mul, Nat.abs_cast, hP]
    rcases abs_eq_abs.mp this with h | h
    · exact ⟨N, Or.inl rfl, by rw [h]; simp⟩
    · exact ⟨-N, Or.inr rfl, by rw [h]; push_cast; ring⟩
  set Q := |(phiTri hn σ hσ hm4 (D.tile t0) (hK t0)).det|
  have hQt : ∀ t, |(phiTri hn σ hσ hm4 (D.tile t) (hK t)).det| = Q := by
    intro t
    obtain ⟨c, hc, h⟩ := hdt t
    rw [phi_det_mul hn σ hσ hm4 _ _ (hK t) (hK t0) c h, abs_mul]
    rcases hc with rfl | rfl <;> simp [Q]
  have hQT : |(phiTri hn σ hσ hm4 D.target hKT).det| = N * Q := by
    obtain ⟨c, hc, h⟩ := hdT
    rw [phi_det_mul hn σ hσ hm4 _ _ hKT (hK t0) c h, abs_mul]
    rcases hc with rfl | rfl <;> simp [Q]
  simp only [integral_tri, hQt, hQT]
  rw [← Finset.mul_sum, hphi]; ring

include hP hPT in

theorem phi_ae :
    ∀ᵐ x, ∑ t, (phiTri hn σ hσ hm4 (D.tile t) (hK t)).carrier.indicator (1 : Plane → ℝ) x
      = (phiTri hn σ hσ hm4 D.target hKT).carrier.indicator 1 x := by
  let U : Option (Fin N) → Set Plane := fun o => match o with
    | none => (phiTri hn σ hσ hm4 D.target hKT).carrier
    | some t => (phiTri hn σ hσ hm4 (D.tile t) (hK t)).carrier
  let c : Option (Fin N) → ℝ := fun o => match o with
    | none => -1
    | some _ => 1
  have hU : ∀ o, IsCompact (U o) := by
    intro o; cases o <;> exact Tri.isCompact _
  have hmom : ∀ i j : ℕ, ∑ o, c o * ∫ x in U o, (x 0) ^ i * (x 1) ^ j = 0 := by
    intro i j
    rw [Fintype.sum_option]
    simp only [U, c, one_mul, neg_one_mul]
    rw [phi_moment hn σ hσ hm4 D hK hKT P hP hPT i j]; ring
  filter_upwards [ae_zero_of_moments c hU hmom] with x hx
  rw [comb, Fintype.sum_option] at hx
  simp only [U, c, one_mul, neg_one_mul] at hx
  linarith

include hP hPT in

noncomputable def phiDissection : Dissection N :=
  dissectionOfAe (fun t => phiTri hn σ hσ hm4 (D.tile t) (hK t)) (phiTri hn σ hσ hm4 D.target hKT)
    D.pos (phi_ae hn σ hσ hm4 D hK hKT P hP hPT)

theorem phiDissection_tile (t : Fin N) :
    (phiDissection hn σ hσ hm4 D hK hKT P hP hPT).tile t = phiTri hn σ hσ hm4 (D.tile t) (hK t) :=
  rfl

theorem phiDissection_target :
    (phiDissection hn σ hσ hm4 D hK hKT P hP hPT).target = phiTri hn σ hσ hm4 D.target hKT :=
  rfl

end Phi

end Erdos634.KConj
end PackMod_50_02

