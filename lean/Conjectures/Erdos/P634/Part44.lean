import Conjectures.Erdos.P634.Part15
import Conjectures.Erdos.P634.Part28
import Conjectures.Erdos.P634.Part30
import Conjectures.Erdos.P634.Part35
import Conjectures.Erdos.P634.Part38
import Conjectures.Erdos.P634.Part43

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

section PackMod_44_01
namespace Erdos634.Draft.R1Pierce

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.HalfTurnR3R4Glue
open Erdos634.Draft.R1Frame

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ}

theorem c_lt_fb {e f : ℕ} (he : 1 ≤ e) (hef : e < f) :
    (f : ℝ) ^ 2 < (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) := by
  have heR : (1 : ℝ) ≤ e := by exact_mod_cast he
  have h1 : (e : ℝ) + 1 ≤ f := by exact_mod_cast hef
  have hf1 : (1 : ℝ) < f := by linarith
  have h2 : (f : ℝ) < (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by nlinarith
  nlinarith

theorem T2_indexed (F : R1Frame D e f α β γ) :
    ∃ (i2 : Fin N) (m : Fin 3),
      Set.range (D.tile i2).pts = {F.A, F.V, F.P} ∧
      (((D.tile i2).pts m = F.A ∧ (D.tile i2).pts (m + 1) = F.V) ∨
        ((D.tile i2).pts m = F.V ∧ (D.tile i2).pts (m + 1) = F.A)) ∧
      (D.tile i2).pts (m + 2) = F.P := by
  obtain ⟨i2, hi2⟩ := F.hT2
  obtain ⟨kA, hkA⟩ := MarchInduction.mem_range_of_eq hi2 (Set.mem_insert _ _)
  have hfin1 : kA + 2 + 1 = kA := by fin_cases kA <;> rfl
  have hfin2 : kA + 2 + 2 = kA + 1 := by fin_cases kA <;> rfl
  refine ⟨i2, ?_⟩
  rcases MarchInduction.vertex_data_of_range hi2 hkA with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨kA, hi2, Or.inl ⟨hkA, h1⟩, h2⟩
  · exact ⟨kA + 2, hi2, Or.inr ⟨h2, by rw [hfin1, hkA]⟩, by rw [hfin2, h1]⟩

theorem V_interior (F : R1Frame D e f α β γ) : F.V ∈ interior D.target.carrier := by
  rw [F.hV]
  exact F.hrint _ (pow_pos (by exact_mod_cast (show 0 < f by have := F.hef; omega)) 2)
    (c_lt_fb F.he F.hef)

theorem V_pierced (F : R1Frame D e f α β γ) :
    TraceCovering.Straddled D.toDissection (-F.h) (-(F.h F.A)) F.V := by
  classical
  obtain ⟨i2, m2, -, hm01, -⟩ := T2_indexed F
  have hedgeAV : (D.tile i2).edge m2 = segment ℝ F.A F.V := by
    rw [Tri.edge]
    rcases hm01 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact segment_symm ℝ _ _
  by_contra hns
  have hef := F.hef
  have he := F.he
  have hu1 : ‖F.uR‖ = 1 := F.huR
  have hu0 : F.uR ≠ 0 := TraceCovering.ne_zero_of_norm hu1
  have hgd₂ : ∀ y, (-F.h) y = -(F.h F.A) ↔ F.h y = F.h F.A := TraceCovering.neg_iff
  have hh' : (-F.h : Plane →ₗ[ℝ] ℝ) ≠ 0 := fun h => F.hh0 (neg_eq_zero.mp h)
  have hfR : (0 : ℝ) < f := by exact_mod_cast (show 0 < f by omega)
  have hefR : (e : ℝ) < f := by exact_mod_cast hef
  have heR : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hb_pos : (0 : ℝ) < (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by nlinarith
  have hc_pos : (0 : ℝ) < (f : ℝ) ^ 2 := by positivity
  have hA0 : F.A + (0 : ℝ) • F.uR = F.A := by rw [zero_smul, add_zero]
  have hcfb := c_lt_fb he hef
  have ht0 : (0 : ℝ) ≤ (f : ℝ) ^ 2 := hc_pos.le
  
  have hint : ∀ x ∈ Set.Ioo 0 ((f : ℝ) ^ 2), F.A + x • F.uR ∈ interior D.target.carrier :=
    fun x hx => F.hrint x hx.1 (lt_trans hx.2 hcfb)
  
  have hwall : ∀ x ∈ Set.Ioo 0 ((f : ℝ) ^ 2), ∀ i, F.A + x • F.uR ∉ interior (D.tile i).carrier := by
    intro x hx i
    have hmem : F.A + x • F.uR ∈ (D.tile i2).edge m2 := by
      rw [hedgeAV, F.hV]
      have hs := TraceCovering.segment_param (X := F.A) (u := F.uR) 0 ((f : ℝ) ^ 2)
      rw [hA0, min_eq_left ht0, max_eq_right ht0] at hs
      rw [hs]
      exact ⟨x, ⟨hx.1.le, hx.2.le⟩, rfl⟩
    exact D.toDissection.edge_point_not_interior hmem i
  
  have hback : ∀ s : ℝ, s < 0 → F.A + s • F.uR ∉ D.target.carrier := by
    intro s hs
    obtain ⟨kA, hkA⟩ := MarchInduction.mem_range_of_eq F.htarget (Set.mem_insert _ _)
    have hv : ((f : ℝ) ^ 2 / 2) • F.uR ≠ 0 := smul_ne_zero (by positivity) hu0
    have hin : D.target.pts kA + ((f : ℝ) ^ 2 / 2) • F.uR ∈ D.target.carrier := by
      rw [hkA]; exact interior_subset (hint ((f : ℝ) ^ 2 / 2) ⟨by positivity, by linarith⟩)
    have := TraceCovering.vertex_ray_out D.target kA hv hin (t := s / ((f : ℝ) ^ 2 / 2))
      (div_neg_of_neg_of_pos hs (by positivity))
    rwa [hkA, smul_smul, div_mul_cancel₀ _ (by positivity)] at this
  have hstart := TraceCovering.not_straddled_of_outside_before (D := D.toDissection) (g := -F.h)
    (d := -(F.h F.A)) hgd₂ F.hh0 rfl F.hhuR hu0 (x₀ := 0) hback
  have hns' : ¬ TraceCovering.Straddled D.toDissection (-F.h) (-(F.h F.A))
      (F.A + ((f : ℝ) ^ 2) • F.uR) := by rw [← F.hV]; exact hns
  
  have hsum := TraceCovering.wall_sum (D := D.toDissection) hh' hgd₂ F.hh0 rfl F.hhuR hu1 ht0
    hint hwall hstart hns'
  
  obtain ⟨i1, hi1⟩ := F.hT1
  set Bp := F.A + ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) • F.uR with hBp
  set Rf := F.A + (1 / (f : ℝ)) • (F.R - F.A) with hRf
  obtain ⟨kA1, hkA1⟩ := MarchInduction.mem_range_of_eq hi1 (Set.mem_insert _ _)
  have hfin1 : kA1 + 2 + 1 = kA1 := by fin_cases kA1 <;> rfl
  have hfin2 : kA1 + 2 + 2 = kA1 + 1 := by fin_cases kA1 <;> rfl
  obtain ⟨m, hm01', hm2⟩ : ∃ m : Fin 3,
      (((D.tile i1).pts m = F.A ∧ (D.tile i1).pts (m + 1) = Bp) ∨
        ((D.tile i1).pts m = Bp ∧ (D.tile i1).pts (m + 1) = F.A)) ∧
      (D.tile i1).pts (m + 2) = Rf := by
    rcases MarchInduction.vertex_data_of_range hi1 hkA1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨kA1, Or.inl ⟨hkA1, h1⟩, h2⟩
    · exact ⟨kA1 + 2, Or.inr ⟨h2, by rw [hfin1, hkA1]⟩, by rw [hfin2, h1]⟩
  have hhB : F.h Bp = F.h F.A := TraceCovering.f_param rfl F.hhuR _
  have hhRf : F.h F.A < F.h Rf := by
    rw [hRf, map_add, map_smul, map_sub, smul_eq_mul]
    have := F.hhR
    have : 0 < 1 / (f : ℝ) * (F.h F.R - F.h F.A) := mul_pos (by positivity) (by linarith)
    linarith
  have he1 : (i1, m) ∈ D.toDissection.lineChain (-F.h) (-(F.h F.A)) := by
    rw [Dissection.mem_lineChain]
    have h3 : ∀ i m : Fin 3, i = m ∨ i = m + 1 ∨ i = m + 2 := by decide
    refine ⟨?_, ?_, fun i => ?_⟩
    · rcases hm01' with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> simp [hhB]
    · rcases hm01' with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> simp [hhB]
    · rcases h3 i m with rfl | rfl | rfl
      · rcases hm01' with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> simp [hhB]
      · rcases hm01' with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> simp [hhB]
      · rw [hm2]; simp only [LinearMap.neg_apply, neg_le_neg_iff]; exact hhRf.le
  have hedge1 : (D.tile i1).edge m = segment ℝ F.A Bp := by
    rw [Tri.edge]
    rcases hm01' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact segment_symm ℝ _ _
  have hdist1 : dist ((D.tile i1).pts m) ((D.tile i1).pts (m + 1))
      = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
    have hdb : dist F.A Bp = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
      rw [hBp, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, hu1, mul_one,
        Real.norm_of_nonneg hb_pos.le]
    rcases hm01' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact hdb
    · rw [dist_comm]; exact hdb
  have hbt : (f : ℝ) ^ 2 - (e : ℝ) ^ 2 ≤ (f : ℝ) ^ 2 := by nlinarith
  have hBseg : Bp ∈ segment ℝ (F.A + (0 : ℝ) • F.uR) (F.A + ((f : ℝ) ^ 2) • F.uR) := by
    rw [TraceCovering.segment_param, min_eq_left ht0, max_eq_right ht0]
    exact ⟨_, ⟨hb_pos.le, hbt⟩, rfl⟩
  have hAseg : F.A ∈ segment ℝ (F.A + (0 : ℝ) • F.uR) (F.A + ((f : ℝ) ^ 2) • F.uR) := by
    convert left_mem_segment ℝ (F.A + (0 : ℝ) • F.uR) (F.A + ((f : ℝ) ^ 2) • F.uR) using 1
    exact hA0.symm
  set sF := (D.toDissection.lineChain (-F.h) (-(F.h F.A))).filter
    (fun e => (D.toDissection.tile e.1).edge e.2 ⊆
      segment ℝ (F.A + (0 : ℝ) • F.uR) (F.A + ((f : ℝ) ^ 2) • F.uR)) with hsF
  have hmemF : (i1, m) ∈ sF := by
    refine Finset.mem_filter.mpr ⟨he1, ?_⟩
    show (D.tile i1).edge m ⊆ _
    rw [hedge1]
    exact (convex_segment _ _).segment_subset hAseg hBseg
  rw [← Finset.add_sum_erase sF _ hmemF] at hsum
  obtain ⟨P', Q', R', hPQR, -⟩ := sum_three_values (sF.erase (i1, m))
    (fun e => dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)))
    ((e : ℝ) * f) ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) ((f : ℝ) ^ 2)
    (fun ε _ => edge_len_mem D F.hM.hs0 F.hM.hs1 F.hM.hs2 ε.1 ε.2)
  have hee : e ^ 2 ≤ f ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hnat : P' * (e * f) + (Q' + 1) * (f ^ 2 - e ^ 2) + R' * f ^ 2 = 1 * f ^ 2 := by
    have : ((P' * (e * f) + (Q' + 1) * (f ^ 2 - e ^ 2) + R' * f ^ 2 : ℕ) : ℝ)
        = ((1 * f ^ 2 : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hee]
      simp only at hsum hdist1
      rw [hdist1] at hsum
      linarith
    exact_mod_cast this
  have := Inflation.c_side_no_b e f (f ^ 2 - e ^ 2) 1 P' (Q' + 1) R' (by omega) (by omega) F.hco
    (by omega) (by omega) hnat
  omega

theorem two_gamma_at_pprime (F : R1Frame D e f α β γ) :
    ∃ i2 i3 : Fin N, i2 ≠ i3 ∧ Set.range (D.tile i2).pts = {F.A, F.V, F.P} ∧
      Set.range (D.tile i3).pts = {F.A, F.P, F.A + ((f : ℝ) ^ 2) • F.uL} ∧
      (D.tile i2).localAngle F.P = γ ∧ (D.tile i3).localAngle F.P = γ := by
  obtain ⟨hab, hac, hbc⟩ := sides_distinct1 F.hco F.he F.hef
  have hloc := fun {i : Fin N} {P Q R : Plane} (hr : Set.range (D.tile i).pts = {P, Q, R}) =>
    localAngle_of_rangeE D hab hac hbc F.hM.hs0 F.hM.hs1 F.hM.hs2 F.hM.hα' F.hM.hβ' F.hM.hγ' hr
  have hf2 : (0 : ℝ) ≤ (f : ℝ) ^ 2 := by positivity
  have hAV : dist F.A F.V = (f : ℝ) ^ 2 := by rw [F.hV]; exact dist_self_add_unit F.huR hf2
  have hAJ : dist F.A (F.A + ((f : ℝ) ^ 2) • F.uL) = (f : ℝ) ^ 2 := dist_self_add_unit F.huL hf2
  obtain ⟨i2, h2⟩ := F.hT2
  obtain ⟨i3, h3⟩ := F.hT3
  have h2' : Set.range (D.tile i2).pts = {F.P, F.A, F.V} := by
    rw [h2]; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have h3' : Set.range (D.tile i3).pts = {F.P, F.A, F.A + ((f : ℝ) ^ 2) • F.uL} := by
    rw [h3]; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  refine ⟨i2, i3, ?_, h2, h3, (hloc h2').2.2 hAV, (hloc h3').2.2 hAJ⟩
  intro heq
  subst heq
  have hVmem : F.V ∈ ({F.A, F.P, F.A + ((f : ℝ) ^ 2) • F.uL} : Set Plane) := by
    rw [← h3, h2]; simp
  have hef := F.hef
  have he := F.he
  have heR : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hefR : (e : ℝ) < f := by exact_mod_cast hef
  have hfpos : (0 : ℝ) < f := by linarith
  have he0 : (0 : ℝ) < e := by linarith
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hVmem
  rcases hVmem with hVA | hVP | hVJ
  · rw [hVA, dist_self] at hAV; nlinarith
  · have := F.hVP; rw [hVP, dist_self] at this; nlinarith
  · have huRL : F.uR = F.uL := by
      have h' : ((f : ℝ) ^ 2) • F.uR = ((f : ℝ) ^ 2) • F.uL := by
        have := hVJ; rw [F.hV] at this; exact add_left_cancel this
      exact smul_right_injective _ (by positivity : ((f : ℝ) ^ 2) ≠ 0) h'
    have hJ3 : F.A + ((f : ℝ) ^ 3) • F.uL ∈ D.target.carrier := by
      apply subset_convexHull ℝ _
      rw [F.htarget]; simp
    apply F.hrbase ((f : ℝ) * (e : ℝ) ^ 2) (mul_pos hfpos (pow_pos he0 2))
    have : F.A + ((f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) + (f : ℝ) * (e : ℝ) ^ 2) • F.uR
        = F.A + ((f : ℝ) ^ 3) • F.uL := by
      rw [huRL]; congr 2; ring
    rw [this]; exact hJ3

theorem no_straight_at_pprime (F : R1Frame D e f α β γ) :
    ∀ k, (D.tile k).localAngle F.P ≠ Real.pi := by
  obtain ⟨i2, i3, h23, -, -, h2, h3⟩ := two_gamma_at_pprime F
  have hA := F.hAng
  exact ThickEFminus1Steps.no_straight_at_two_gamma D.toDissection hA.hγdef hA.hrel hA.hα hA.hβ
    hA.hirr F.hPint
    (fun i => Erdos634.Geometry.congruentDissection_localAngle_mem_all D α β γ F.hM.hα' F.hM.hβ'
      F.hM.hγ' F.P i) i2 i3 h23 h2 h3

theorem T2_beta_at_V (F : R1Frame D e f α β γ) {i2 : Fin N}
    (h2 : Set.range (D.tile i2).pts = {F.A, F.V, F.P}) : (D.tile i2).localAngle F.V = β := by
  obtain ⟨hab, hac, hbc⟩ := sides_distinct1 F.hco F.he F.hef
  have h2' : Set.range (D.tile i2).pts = {F.V, F.A, F.P} := by
    rw [h2]; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  exact (localAngle_of_rangeE D hab hac hbc F.hM.hs0 F.hM.hs1 F.hM.hs2 F.hM.hα' F.hM.hβ'
    F.hM.hγ' h2').2.1 F.hAP

theorem piercer (F : R1Frame D e f α β γ) :
    ∃ ε ∈ D.toDissection.lineChain (-F.h) (-(F.h F.A)),
      F.V ∈ openSegment ℝ ((D.tile ε.1).pts ε.2) ((D.tile ε.1).pts (ε.2 + 1)) ∧
      (D.tile ε.1).localAngle F.V = Real.pi ∧
      ∀ y ∈ (D.tile ε.1).carrier, F.h F.A ≤ F.h y := by
  obtain ⟨ε, hε, hV⟩ := V_pierced F
  refine ⟨ε, hε, hV, ?_, ?_⟩
  · have e1 : ε.2 + 2 + 1 = ε.2 := (by decide : ∀ x : Fin 3, x + 2 + 1 = x) _
    have e2 : ε.2 + 2 + 2 = ε.2 + 1 := (by decide : ∀ x : Fin 3, x + 2 + 2 = x + 1) _
    apply Erdos634.RouteOne.openSegment_localAngle_pi (D.tile ε.1) (ε.2 + 2)
    rw [e1, e2]; exact hV
  · intro y hy
    have := (D.tile ε.1).carrier_subset_halfplane (-F.h) (-(F.h F.A))
      (Dissection.mem_lineChain.mp hε).2.2 y hy
    simp only [LinearMap.neg_apply, neg_le_neg_iff] at this
    exact this

theorem fill_at_V (F : R1Frame D e f α β γ) {k t : Fin N}
    (hk : (D.tile k).localAngle F.V = Real.pi) (ht : (D.tile t).localAngle F.V = β) :
    ({i | (D.tile i).localAngle F.V = Real.pi} : Finset (Fin N)).card = 1 ∧
    ({i | (D.tile i).localAngle F.V = 2 * Real.pi} : Finset (Fin N)).card = 0 ∧
    (({i | (D.tile i).localAngle F.V = α} : Finset (Fin N)).card : ℝ) * α
      + ((({i | (D.tile i).localAngle F.V = β} : Finset (Fin N)).card : ℝ) - 1) * β
      + (({i | (D.tile i).localAngle F.V = γ} : Finset (Fin N)).card : ℝ) * γ
      = Real.pi - β := by
  have hA := F.hAng
  exact ThickEFminus1Steps.corners_fill_pi_sub_beta D.toDissection hA.hγdef hA.hrel hA.hα hA.hβ
    hA.hirr (V_interior F)
    (fun i => Erdos634.Geometry.congruentDissection_localAngle_mem_all D α β γ F.hM.hα' F.hM.hβ'
      F.hM.hγ' F.V i) k t hk ht

end Erdos634.Draft.R1Pierce
end PackMod_44_01

section PackMod_44_02
namespace Erdos634.Draft.ApexR2Frame

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.ApexPlacement
open Erdos634.Draft.CornerAdjacency

variable {N : ℕ}

theorem mirror_alg {e f s1 t1 s3 t3 G : ℝ} (he : 0 < e) (hef : e < f)
    (hs1 : s1 * (3 * f ^ 2 - e ^ 2) = f) (ht1 : s1 + t1 = 1 / f)
    (ht3 : t3 * (3 * f ^ 2 - e ^ 2) = f) (hs3 : s3 + t3 = 1 / f)
    (hG : G = f ^ 6 - (e * (3 * f ^ 2 - e ^ 2)) ^ 2 / 2) :
    (s3 + (f ^ 2 - e ^ 2) / f ^ 3 - f ^ 2 / (f ^ 2 - e ^ 2) * s1) ^ 2 * f ^ 6
      + 2 * (s3 + (f ^ 2 - e ^ 2) / f ^ 3 - f ^ 2 / (f ^ 2 - e ^ 2) * s1)
        * (t3 - f ^ 2 / (f ^ 2 - e ^ 2) * t1) * G
      + (t3 - f ^ 2 / (f ^ 2 - e ^ 2) * t1) ^ 2 * f ^ 6 = (f ^ 2) ^ 2 := by
  have hf : 0 < f := by linarith
  have hK : 0 < 3 * f ^ 2 - e ^ 2 := by nlinarith
  have hb : 0 < f ^ 2 - e ^ 2 := by nlinarith
  have es1 : s1 = f / (3 * f ^ 2 - e ^ 2) := by rw [eq_div_iff hK.ne']; exact hs1
  have et3 : t3 = f / (3 * f ^ 2 - e ^ 2) := by rw [eq_div_iff hK.ne']; exact ht3
  have et1 : t1 = 1 / f - f / (3 * f ^ 2 - e ^ 2) := by rw [← es1]; linarith
  have es3 : s3 = 1 / f - f / (3 * f ^ 2 - e ^ 2) := by rw [← et3]; linarith
  subst es1 et3 et1 es3 hG
  have h1 := hK.ne'
  have h1' : f ^ 2 * 3 - e ^ 2 ≠ 0 := by intro h; apply h1; linarith
  have h2 := hb.ne'
  have h3 := hf.ne'
  field_simp
  ring

theorem norm_comb_sq (v u : Plane) (p q : ℝ) :
    ‖p • v + q • u‖ ^ 2 = p ^ 2 * ‖v‖ ^ 2 + 2 * p * q * inner ℝ v u + q ^ 2 * ‖u‖ ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

theorem mirror_eq {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ}
    (F : HalfTurnR3R4Glue.HFrame D e f α β γ) (FC : FrameCoords F) {M : Plane}
    (hMir : HalfTurnR3R4Glue.IsMirror F.A F.V F.P M) :
    M = F.P + ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) • F.uL := by
  have heR : (2 : ℝ) ≤ e := by exact_mod_cast F.he
  have hefR : (e : ℝ) + 2 ≤ f := by exact_mod_cast F.hef
  have he0 : (0 : ℝ) < e := by linarith
  have hf0 : (0 : ℝ) < f := by linarith
  have hb0 : (0 : ℝ) < (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by nlinarith
  obtain ⟨s3, t3, hs3, ht3, hP, hv3, hsum3⟩ := FC.hP
  obtain ⟨s1, t1, hs1, ht1, hV, hv1, hsum1⟩ := FC.hV
  set b : ℝ := (f : ℝ) ^ 2 - (e : ℝ) ^ 2 with hbdef
  obtain ⟨v, hvdef⟩ : ∃ v : Plane, v = ((f : ℝ) ^ 3) • F.uL := ⟨_, rfl⟩
  obtain ⟨u, hudef⟩ : ∃ u : Plane, u = F.R - F.A := ⟨_, rfl⟩
  rw [← hvdef, ← hudef] at hP hV
  set X : Plane := F.P + b • F.uL with hXdef
  have huL : F.uL = (1 / (f : ℝ) ^ 3) • v := by
    rw [hvdef, smul_smul, one_div_mul_cancel (by positivity), one_smul]
  have huR : F.uR = (1 / b) • (s1 • v + t1 • u) := by
    rw [← hV, smul_smul, one_div_mul_cancel hb0.ne', one_smul]
  have hPe : F.P = F.A + (s3 • v + t3 • u) := by rw [← hP]; abel
  
  set p : ℝ := s3 + b / (f : ℝ) ^ 3 - (f : ℝ) ^ 2 / b * s1 with hpdef
  set q : ℝ := t3 - (f : ℝ) ^ 2 / b * t1 with hqdef
  have hXV : X - F.V = p • v + q • u := by
    rw [hXdef, F.hV, hPe, huL, huR, hpdef, hqdef]
    module
  
  have hvn : ‖v‖ = (f : ℝ) ^ 3 := by
    rw [hvdef, norm_smul, F.huL, mul_one, Real.norm_of_nonneg (by positivity)]
  have hun : ‖u‖ = (f : ℝ) ^ 3 := by rw [hudef, ← dist_eq_norm, dist_comm]; exact F.hlegR
  have hvun : ‖v - u‖ = (e : ℝ) * (3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2) := by
    rw [← FC.hbaseLen, dist_eq_norm, hudef, hvdef]; congr 1; abel
  have hinner : inner ℝ v u
      = (f : ℝ) ^ 6 - ((e : ℝ) * (3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2)) ^ 2 / 2 := by
    have h := norm_sub_sq_real v u
    rw [hvn, hun, hvun] at h
    linarith
  have hXVn : dist X F.V = (f : ℝ) ^ 2 := by
    rw [dist_eq_norm, hXV]
    have h2 : ‖p • v + q • u‖ ^ 2 = ((f : ℝ) ^ 2) ^ 2 := by
      rw [norm_comb_sq, hvn, hun, hinner]
      have := mirror_alg (G := (f : ℝ) ^ 6 - ((e : ℝ) * (3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2)) ^ 2 / 2)
        he0 (by linarith) hv1 hsum1 hv3 hsum3 rfl
      rw [hpdef, hqdef, hbdef]
      linear_combination this
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2
  have hAV : dist F.A F.V = (f : ℝ) ^ 2 := by
    rw [F.hV]; exact HalfTurnR3R4Glue.dist_self_add_unit F.huR (by positivity)
  have hXP : dist X F.P = b := by
    rw [hXdef, dist_comm, dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, F.huL, mul_one,
      Real.norm_of_nonneg hb0.le]
  have hXA : F.A ≠ X := by
    intro h
    have h0 : X - F.A = (s3 + b / (f : ℝ) ^ 3) • v + t3 • u := by
      rw [hXdef, hPe, huL]; module
    rw [← h, sub_self] at h0
    have hc := congrArg (cross v) h0
    simp only [cross_add_right, cross_smul_right, cross_self', mul_zero, zero_add] at hc
    have hz : cross v (0 : Plane) = 0 := by simp [cross_apply]
    rw [hz] at hc
    have hd : cross v u ≠ 0 := by
      have := FC.hcone.det
      rw [show F.A + ((f : ℝ) ^ 3) • F.uL - F.A = v by rw [hvdef]; abel, ← hudef] at this
      exact this
    rcases mul_eq_zero.mp hc.symm with h1 | h1
    · linarith
    · exact hd h1
  have hVP : F.V ≠ F.P := by
    intro h
    have := F.hVP
    rw [h, dist_self] at this
    have : (0 : ℝ) < (e : ℝ) * f := by positivity
    linarith
  obtain ⟨hMA, hMV, hMP⟩ := hMir
  have hAPb : dist F.A F.P = b := F.hAP
  have hd2 : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  rcases EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two hd2 hVP hXA
      hAV hXVn (hMV.trans hAV) hAPb hXP (hMP.trans hAPb) with h | h
  · exact absurd h hMA
  · exact h

set_option maxHeartbeats 1000000 in

theorem r2frame_of_mirror {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ}
    (F : HalfTurnR3R4Glue.HFrame D e f α β γ) (FC : FrameCoords F) {M : Plane}
    (hMir : HalfTurnR3R4Glue.IsMirror F.A F.V F.P M)
    (hMP : HalfTurnR3R4Glue.Present D {F.V, F.P, M}) :
    Nonempty (MirrorStripR2Glue.R2Frame D e f α β γ) := by
  classical
  have heR : (2 : ℝ) ≤ e := by exact_mod_cast F.he
  have hefR : (e : ℝ) + 2 ≤ f := by exact_mod_cast F.hef
  have he0 : (0 : ℝ) < e := by linarith
  have hf0 : (0 : ℝ) < f := by linarith
  have hb0 : (0 : ℝ) < (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by nlinarith
  have hK : (0 : ℝ) < 3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by nlinarith
  have hMeq := mirror_eq F FC hMir
  obtain ⟨s3, t3, hs3, ht3, hP, hv3, hsum3⟩ := FC.hP
  obtain ⟨s1, t1, hs1, ht1, hV, hv1, hsum1⟩ := FC.hV
  set b : ℝ := (f : ℝ) ^ 2 - (e : ℝ) ^ 2 with hbdef
  have hbne := hb0.ne'
  obtain ⟨v, hvdef⟩ : ∃ v : Plane, v = ((f : ℝ) ^ 3) • F.uL := ⟨_, rfl⟩
  obtain ⟨u, hudef⟩ : ∃ u : Plane, u = F.R - F.A := ⟨_, rfl⟩
  rw [← hvdef, ← hudef] at hP hV
  have hd : cross v u ≠ 0 := by
    have := FC.hcone.det
    rw [show F.A + ((f : ℝ) ^ 3) • F.uL - F.A = v by rw [hvdef]; abel, ← hudef] at this
    exact this
  have huL : F.uL = (1 / (f : ℝ) ^ 3) • v := by
    rw [hvdef, smul_smul, one_div_mul_cancel (by positivity), one_smul]
  have hPe : F.P - F.A = s3 • v + t3 • u := hP
  have hVe : F.V - F.A = ((f : ℝ) ^ 2 / b) • (s1 • v + t1 • u) := by
    rw [F.hV, add_sub_cancel_left, ← hV, smul_smul, div_mul_cancel₀ _ hbne]
  
  set g : Plane →ₗ[ℝ] ℝ := (cross v u) • Erdos634.Geometry.crossL v with hgdef
  have happ : ∀ w, g w = cross v u * cross v w := fun w => by
    rw [hgdef, LinearMap.smul_apply, Erdos634.Geometry.crossL_apply, smul_eq_mul]
  have hgcomb : ∀ x y : ℝ, g (x • v + y • u) = y * (cross v u) ^ 2 := by
    intro x y
    rw [happ, cross_add_right, cross_smul_right, cross_smul_right, cross_self']; ring
  have hd2 : 0 < (cross v u) ^ 2 := by positivity
  have hgP : g F.P - g F.A = t3 * (cross v u) ^ 2 := by
    rw [← map_sub, hPe, hgcomb]
  have hgV : g F.V - g F.A = (f : ℝ) ^ 2 / b * t1 * (cross v u) ^ 2 := by
    rw [← map_sub, hVe, map_smul, hgcomb, smul_eq_mul]; ring
  
  have hlt : t3 < (f : ℝ) ^ 2 / b * t1 := by
    have es1 : s1 = f / (3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2) := by rw [eq_div_iff hK.ne']; exact hv1
    have et3 : t3 = f / (3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2) := by rw [eq_div_iff hK.ne']; exact hv3
    have et1 : t1 = 1 / (f : ℝ) - f / (3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2) := by rw [← es1]; linarith
    rw [et3, et1, hbdef, div_lt_iff₀ hK]
    have : (f : ℝ) ^ 2 / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2)
        * (1 / (f : ℝ) - f / (3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2)) * (3 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2)
        = (f : ℝ) * (2 * (f : ℝ) ^ 2 - (e : ℝ) ^ 2) / ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) := by
      have hK1 : (f : ℝ) ^ 2 * 3 - (e : ℝ) ^ 2 ≠ 0 := by intro h; linarith
      have hK2 := hK.ne'
      have hb1 := hb0.ne'
      have hf1 := hf0.ne'
      field_simp; ring
    rw [this, lt_div_iff₀ hb0]
    nlinarith only [pow_pos hf0 3]
  
  have hLpt : ∀ x : ℝ, F.P + x • F.uL = F.A + ((s3 + x / (f : ℝ) ^ 3) • v + t3 • u) := by
    intro x
    have : F.P = F.A + (s3 • v + t3 • u) := by rw [← hPe]; abel
    rw [this, huL]; module
  have hgV' : g F.P < g F.V := by
    have := mul_lt_mul_of_pos_right hlt hd2
    linarith
  have hgA' : g F.A < g F.P := by
    have := mul_pos ht3 hd2
    linarith
  obtain ⟨i2, hi2⟩ := F.hT2
  obtain ⟨i3, hi3⟩ := F.hT3
  obtain ⟨iM, hiM⟩ := hMP
  refine ⟨{
    A := F.A
    P := F.P
    V := F.V
    R := F.R
    uL := F.uL
    g := g
    hco := F.hco
    he := by have := F.he; omega
    hef := by have := F.hef; omega
    hM := ⟨F.hM.hs0, F.hM.hs1, F.hM.hs2, F.hM.hα', F.hM.hβ', F.hM.hγ'⟩
    hA := F.hAng
    htarget := F.htarget
    hlegR := F.hlegR
    huL := F.huL
    hAP := F.hAP
    hAV := by rw [F.hV]; exact HalfTurnR3R4Glue.dist_self_add_unit F.huR (by positivity)
    hVP := F.hVP
    hPJ1 := F.hPJ1
    hg0 := ?_
    hguL := ?_
    hgV := hgV'
    hgA := hgA'
    hbase := ?_
    hLint := ?_
    hT2 := ⟨i2, hi2⟩
    hT3 := ⟨i3, hi3⟩
    hMir := ⟨iM, by rw [hiM, hMeq]⟩ }⟩
  · intro h0
    have := congrArg (fun φ : Plane →ₗ[ℝ] ℝ => φ u) h0
    simp only [LinearMap.zero_apply] at this
    have h1 := hgcomb 0 1
    rw [zero_smul, zero_add, one_smul, this] at h1
    linarith
  · rw [huL, map_smul, happ, cross_self', mul_zero, smul_zero]
  · intro t ht hmem
    rw [hLpt, hvdef, hudef] at hmem
    apply FC.hout (s3 + ((((f : ℝ) - 1) * (f : ℝ) ^ 2 + t)) / (f : ℝ) ^ 3) t3 _ hmem
    have : s3 + (((f : ℝ) - 1) * (f : ℝ) ^ 2 + t) / (f : ℝ) ^ 3 + t3
        = 1 + t / (f : ℝ) ^ 3 := by
      have hf3 : (f : ℝ) ^ 3 ≠ 0 := by positivity
      rw [show s3 + (((f : ℝ) - 1) * (f : ℝ) ^ 2 + t) / (f : ℝ) ^ 3 + t3
          = (s3 + t3) + (((f : ℝ) - 1) * (f : ℝ) ^ 2 + t) / (f : ℝ) ^ 3 by ring, hsum3]
      field_simp; ring
    rw [this]
    have : 0 < t / (f : ℝ) ^ 3 := by positivity
    linarith
  · intro t ht ht2
    rw [hLpt]
    have hC := FC.hcone
    have := hC.inter (s3 + t / (f : ℝ) ^ 3) t3 1 (by positivity) ht3 one_pos (by
      rw [one_mul, show s3 + t / (f : ℝ) ^ 3 + t3 = (s3 + t3) + t / (f : ℝ) ^ 3 by ring, hsum3]
      have hf3 : (0 : ℝ) < (f : ℝ) ^ 3 := by positivity
      have : t / (f : ℝ) ^ 3 < ((f : ℝ) - 1) / f := by
        rw [div_lt_div_iff₀ hf3 hf0]; nlinarith only [mul_lt_mul_of_pos_right ht2 hf0]
      have : 1 / (f : ℝ) + ((f : ℝ) - 1) / f = 1 := by field_simp; ring
      linarith)
    rw [show F.A + ((f : ℝ) ^ 3) • F.uL - F.A = v by rw [hvdef]; abel, ← hudef,
      one_smul] at this
    exact this

theorem split_real {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ} {k : Fin 3}
    (h : ApexFrameReal.M1Data D e f α β γ k) :
    ∃ F : HalfTurnR3R4Glue.HFrame D e f α β γ,
      HalfTurnR3R4Glue.Present D F.K ∨ Nonempty (MirrorStripR2Glue.R2Frame D e f α β γ) := by
  obtain ⟨F, FC⟩ := ApexLegWord.exists_hframe_coords_m1 D h.hco h.he h.hef h.hM h.hAng k h.hcorner
    h.hβ1 h.hβ2 h.hleg1 h.hleg2 h.hbase
  refine ⟨F, ?_⟩
  rcases TileIdent.lemmaG_frame F with hK | ⟨M, hMir, hMP⟩
  · exact Or.inl hK
  · exact Or.inr (r2frame_of_mirror F FC hMir hMP)

end Erdos634.Draft.ApexR2Frame
end PackMod_44_02

section PackMod_44_03
namespace Erdos634.Draft.CaseALemmaHPiFour

open Erdos634.Geometry Erdos634.CertCoord Erdos634.AreaDet Erdos634.AngleThreshold
open Erdos634.Draft.FluxGRow3Witness (interior_lt0_of_le0 interior_gt0_of_ge0 convex_le0
  convex_ge0 dist_eq_of_sq)

theorem hdet0 : det3 (-1) 0 0 0 0 1 ≠ 0 := by norm_num [det3]
theorem hdet1 : det3 1 0 0 0 0 1 ≠ 0 := by norm_num [det3]
theorem hDTpos : (0:ℝ) < det3 (-1) 0 1 0 0 1 := by norm_num [det3]

noncomputable def tile0 : Tri := mkTri (-1) 0 0 0 0 1 hdet0
noncomputable def tile1 : Tri := mkTri 1 0 0 0 0 1 hdet1
noncomputable def target : Tri := mkTri (-1) 0 1 0 0 1 hDTpos.ne'
noncomputable def model : Tri := tile0
noncomputable def tileF : Fin 2 → Tri := ![tile0, tile1]

theorem tile0_pts : tile0.pts = ![mkPt (-1) 0, mkPt 0 0, mkPt 0 1] := mkTri_pts _ _ _ _ _ _ _
theorem tile1_pts : tile1.pts = ![mkPt 1 0, mkPt 0 0, mkPt 0 1] := mkTri_pts _ _ _ _ _ _ _
theorem target_pts : target.pts = ![mkPt (-1) 0, mkPt 1 0, mkPt 0 1] := mkTri_pts _ _ _ _ _ _ _

theorem hd01 : ∀ i, dist ((tileF i).pts 0) ((tileF i).pts 1) = dist (model.pts 0) (model.pts 1) := by
  intro i; fin_cases i
  · rfl
  · show dist ((tile1).pts 0) ((tile1).pts 1) = dist ((tile0).pts 0) ((tile0).pts 1)
    rw [tile0_pts, tile1_pts]
    show dist (mkPt 1 0) (mkPt 0 0) = dist (mkPt (-1) 0) (mkPt 0 0)
    apply Erdos634.SssCongruent.dist_of_sq
    rw [dist_sq_mkPt, dist_sq_mkPt]; ring

theorem hd12 : ∀ i, dist ((tileF i).pts 1) ((tileF i).pts 2) = dist (model.pts 1) (model.pts 2) := by
  intro i; fin_cases i
  · rfl
  · show dist ((tile1).pts 1) ((tile1).pts 2) = dist ((tile0).pts 1) ((tile0).pts 2)
    rw [tile0_pts, tile1_pts]
    simp

theorem hd20 : ∀ i, dist ((tileF i).pts 2) ((tileF i).pts 0) = dist (model.pts 2) (model.pts 0) := by
  intro i; fin_cases i
  · rfl
  · show dist ((tile1).pts 2) ((tile1).pts 0) = dist ((tile0).pts 2) ((tile0).pts 0)
    rw [tile0_pts, tile1_pts]
    show dist (mkPt 0 1) (mkPt 1 0) = dist (mkPt 0 1) (mkPt (-1) 0)
    apply Erdos634.SssCongruent.dist_of_sq
    rw [dist_sq_mkPt, dist_sq_mkPt]; ring

theorem memB : mkPt (-1 : ℝ) 0 ∈ target.carrier :=
  mem_carrier_of_dets hDTpos (by norm_num [det3]) (by norm_num [det3]) (by norm_num [det3])
theorem memM : mkPt (0 : ℝ) 0 ∈ target.carrier :=
  mem_carrier_of_dets hDTpos (by norm_num [det3]) (by norm_num [det3]) (by norm_num [det3])
theorem memA : mkPt (0 : ℝ) 1 ∈ target.carrier :=
  mem_carrier_of_dets hDTpos (by norm_num [det3]) (by norm_num [det3]) (by norm_num [det3])
theorem memC : mkPt (1 : ℝ) 0 ∈ target.carrier :=
  mem_carrier_of_dets hDTpos (by norm_num [det3]) (by norm_num [det3]) (by norm_num [det3])

theorem hsub : ∀ i, (tileF i).carrier ⊆ target.carrier := by
  intro i; fin_cases i
  · show Erdos634.Geometry.Tri.carrier tile0 ⊆ target.carrier
    unfold Erdos634.Geometry.Tri.carrier
    rw [tile0_pts]
    apply convexHull_min _ target.convex
    rintro p ⟨i, rfl⟩
    fin_cases i
    · exact memB
    · exact memM
    · exact memA
  · show Erdos634.Geometry.Tri.carrier tile1 ⊆ target.carrier
    unfold Erdos634.Geometry.Tri.carrier
    rw [tile1_pts]
    apply convexHull_min _ target.convex
    rintro p ⟨i, rfl⟩
    fin_cases i
    · exact memC
    · exact memM
    · exact memA

theorem tile0_le0 : tile0.carrier ⊆ {p : Plane | p 0 ≤ 0} := by
  show Erdos634.Geometry.Tri.carrier tile0 ⊆ _
  unfold Erdos634.Geometry.Tri.carrier
  rw [tile0_pts]
  apply convexHull_min _ convex_le0
  rintro p ⟨i, rfl⟩
  fin_cases i <;> simp [mkPt_zero]

theorem tile1_ge0 : tile1.carrier ⊆ {p : Plane | 0 ≤ p 0} := by
  show Erdos634.Geometry.Tri.carrier tile1 ⊆ _
  unfold Erdos634.Geometry.Tri.carrier
  rw [tile1_pts]
  apply convexHull_min _ convex_ge0
  rintro p ⟨i, rfl⟩
  fin_cases i <;> simp [mkPt_zero]

theorem hdisj :
    Pairwise fun i j => Disjoint (interior ((tileF i)).carrier) (interior ((tileF j)).carrier) := by
  have h01 : Disjoint (interior tile0.carrier) (interior tile1.carrier) := by
    rw [Set.disjoint_left]
    intro p hp0 hp1
    have h0 : p 0 < 0 := interior_lt0_of_le0 tile0 tile0_le0 hp0
    have h1 : 0 < p 0 := interior_gt0_of_ge0 tile1 tile1_ge0 hp1
    linarith
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | exact h01
    | exact h01.symm

theorem hdet : ∑ i, |detTri (tileF i)| = |detTri target| := by
  have e0 : detTri tile0 = det3 (-1) 0 0 0 0 1 := detTri_mkTri _ _ _ _ _ _ hdet0
  have e1 : detTri tile1 = det3 1 0 0 0 0 1 := detTri_mkTri _ _ _ _ _ _ hdet1
  have eT : detTri target = det3 (-1) 0 1 0 0 1 := detTri_mkTri _ _ _ _ _ _ hDTpos.ne'
  simp only [tileF, Fin.sum_univ_two]
  show |detTri tile0| + |detTri tile1| = _
  rw [e0, e1, eT]
  norm_num [det3]

noncomputable def dissection : CongruentDissection 2 :=
  Erdos634.CertBridge.ofCert target model tileF hd01 hd12 hd20 hsub hdisj hdet

theorem dist_mk (a b c d s : ℝ) (hs : 0 ≤ s) (h : (a - c) ^ 2 + (b - d) ^ 2 = s ^ 2) :
    dist (mkPt a b) (mkPt c d) = s := dist_eq_of_sq hs (by rw [dist_sq_mkPt]; exact h)

theorem angle_pi4 {P Q R : Plane} (hPQ : dist P Q = 1) (hRQ : dist R Q = Real.sqrt 2)
    (hPR : dist P R = 1) : cornerAngle P Q R = Real.pi / 4 := by
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hs : 0 < Real.sqrt 2 := by positivity
  have hcos : Real.cos (cornerAngle P Q R) = Real.cos (Real.pi / 4) := by
    rw [cos_of_sides _ _ _ (by rw [hPQ]; norm_num) (by rw [hRQ]; exact hs.ne'), hPQ, hRQ, hPR,
      Real.cos_pi_div_four]
    field_simp
    nlinarith
  exact Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos

theorem angle_pi4' {P Q R : Plane} (hPQ : dist P Q = 2) (hRQ : dist R Q = Real.sqrt 2)
    (hPR : dist P R = Real.sqrt 2) : cornerAngle P Q R = Real.pi / 4 := by
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hs : 0 < Real.sqrt 2 := by positivity
  have hcos : Real.cos (cornerAngle P Q R) = Real.cos (Real.pi / 4) := by
    rw [cos_of_sides _ _ _ (by rw [hPQ]; norm_num) (by rw [hRQ]; exact hs.ne'), hPQ, hRQ, hPR,
      Real.cos_pi_div_four]
    field_simp
    nlinarith
  exact Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hcos

theorem model_angleAt0 : dissection.model.angleAt 0 = Real.pi / 4 := by
  show cornerAngle (tile0.pts 1) (tile0.pts 0) (tile0.pts 2) = Real.pi / 4
  rw [tile0_pts]
  show cornerAngle (mkPt 0 0) (mkPt (-1) 0) (mkPt 0 1) = Real.pi / 4
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  exact angle_pi4 (dist_mk _ _ _ _ _ (by norm_num) (by norm_num))
    (dist_mk _ _ _ _ _ (by positivity) (by rw [h2]; norm_num))
    (dist_mk _ _ _ _ _ (by norm_num) (by norm_num))

theorem model_angleAt1 : dissection.model.angleAt 1 = Real.pi / 2 := by
  show cornerAngle (tile0.pts 2) (tile0.pts 1) (tile0.pts 0) = Real.pi / 2
  rw [tile0_pts]
  show cornerAngle (mkPt 0 1) (mkPt 0 0) (mkPt (-1) 0) = Real.pi / 2
  have hcos : Real.cos (cornerAngle (mkPt 0 1) (mkPt 0 0) (mkPt (-1) 0)) = 0 := by
    rw [cos_of_sides _ _ _ (by rw [dist_mk 0 1 0 0 1 (by norm_num) (by norm_num)]; norm_num)
      (by rw [dist_mk (-1) 0 0 0 1 (by norm_num) (by norm_num)]; norm_num),
      dist_mk 0 1 0 0 1 (by norm_num) (by norm_num), dist_mk (-1) 0 0 0 1 (by norm_num) (by norm_num)]
    have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    rw [dist_mk 0 1 (-1) 0 (Real.sqrt 2) (by positivity) (by rw [h2]; norm_num), h2]
    norm_num
  have hmem : cornerAngle (mkPt 0 1) (mkPt (0:ℝ) 0) (mkPt (-1) 0) ∈ Set.Icc 0 Real.pi :=
    ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
  have hres := Real.arccos_cos hmem.1 hmem.2
  rw [hcos, Real.arccos_zero] at hres
  exact hres.symm

theorem target_angleAt0 : dissection.target.angleAt 0 = Real.pi / 4 := by
  show cornerAngle (target.pts 1) (target.pts 0) (target.pts 2) = Real.pi / 4
  rw [target_pts]
  show cornerAngle (mkPt 1 0) (mkPt (-1) 0) (mkPt 0 1) = Real.pi / 4
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  exact angle_pi4' (dist_mk _ _ _ _ _ (by norm_num) (by norm_num))
    (dist_mk _ _ _ _ _ (by positivity) (by rw [h2]; norm_num))
    (dist_mk _ _ _ _ _ (by positivity) (by rw [h2]; norm_num))

theorem target_angleAt1 : dissection.target.angleAt 1 = Real.pi / 4 := by
  show cornerAngle (target.pts 2) (target.pts 1) (target.pts 0) = Real.pi / 4
  rw [target_pts]
  show cornerAngle (mkPt 0 1) (mkPt 1 0) (mkPt (-1) 0) = Real.pi / 4
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  rw [show cornerAngle (mkPt 0 1) (mkPt 1 0) (mkPt (-1) 0)
      = cornerAngle (mkPt (-1) 0) (mkPt 1 0) (mkPt 0 1) from EuclideanGeometry.angle_comm _ _ _]
  exact angle_pi4' (dist_mk _ _ _ _ _ (by norm_num) (by norm_num))
    (dist_mk _ _ _ _ _ (by positivity) (by rw [h2]; norm_num))
    (dist_mk _ _ _ _ _ (by positivity) (by rw [h2]; norm_num))

theorem lemmaH_joint_witness : ¬ (Nat.Prime 2 ∧ 5 ≤ 2) :=
  Erdos634.Geometry.CaseA.LemmaH.lemmaH dissection ⟨1 / 4, by push_cast; ring⟩ (by positivity)
    (by linarith [Real.pi_pos]) (p := 0) (q := 1) (by decide) model_angleAt0 model_angleAt1
    (i := 0) (j := 1) (by decide) target_angleAt0 target_angleAt1

theorem count_eq_witness_pi4 :
    ∃ r x y : ℕ, ((2 : ℕ) : ℝ) = 2 * ((r : ℝ) + x * Real.sin (Real.pi / 4)
      + y * Real.cos (Real.pi / 4)) ^ 2 :=
  Erdos634.Geometry.CaseA.LemmaH.count_eq dissection (by positivity) (by linarith [Real.pi_pos])
    (p := 0) (q := 1) (by decide) model_angleAt0 model_angleAt1
    (i := 0) (j := 1) (by decide) target_angleAt0 target_angleAt1

end Erdos634.Draft.CaseALemmaHPiFour
end PackMod_44_03

section PackMod_44_04
open scoped Classical

namespace Erdos634.Geometry

variable {N : ℕ}

set_option maxHeartbeats 1000000 in

theorem Row15.setup (D : CongruentDissection N) {α β a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    (h : D.model.ThreeAlphaData α β a b c)
    (hP0 : D.target.angleAt 0 = 2 * α) (hP1 : D.target.angleAt 1 = α)
    (hP2 : D.target.angleAt 2 = 2 * β) :
    ∃ (s : ℝ) (S : ℤ), 0 < s ∧ s < 1 ∧ 0 < c ∧ a = s * c ∧ b = (1 - s ^ 2) * c ∧
      D.target.oppLen 0 = (2 - s ^ 2) * D.target.oppLen 1 ∧
      D.target.oppLen 2 = (1 - s ^ 2) * (3 - s ^ 2) * D.target.oppLen 1 ∧
      (S : ℝ) * c = (1 - s) * (2 + s) * D.target.oppLen 1 ∧
      (N : ℝ) * ((1 - s) * (2 + s)) ^ 2 = (S : ℝ) ^ 2 * ((2 - s ^ 2) * (3 - s ^ 2)) := by
  
  set anc := (D.target.leftUnit 0).angle with hancdef
  have e2α : ((2 * α : ℝ) : Real.Angle)
      = ((((-2 : ℤ) : ℝ) * Real.pi + ((4 : ℤ) : ℝ) * (α / 2 + Real.pi / 2) : ℝ) : Real.Angle) := by
    congr 1; push_cast; ring
  have eα : ((α : ℝ) : Real.Angle)
      = ((((-1 : ℤ) : ℝ) * Real.pi + ((2 : ℤ) : ℝ) * (α / 2 + Real.pi / 2) : ℝ) : Real.Angle) := by
    congr 1; push_cast; ring
  have e2β : ((2 * β : ℝ) : Real.Angle)
      = ((((4 : ℤ) : ℝ) * Real.pi + ((-6 : ℤ) : ℝ) * (α / 2 + Real.pi / 2) : ℝ) : Real.Angle) := by
    congr 1; push_cast; linarith
  have htarget : ∀ k, ((D.target.angleAt k : ℝ) : Real.Angle) ∈ (chiAt α hα 1 anc).L := by
    intro k
    fin_cases k
    · show ((D.target.angleAt 0 : ℝ) : Real.Angle) ∈ _
      rw [hP0, e2α]; exact chiAt_mem _ _ _ _ _ _
    · show ((D.target.angleAt 1 : ℝ) : Real.Angle) ∈ _
      rw [hP1, eα]; exact chiAt_mem _ _ _ _ _ _
    · show ((D.target.angleAt 2 : ℝ) : Real.Angle) ∈ _
      rw [hP2, e2β]; exact chiAt_mem _ _ _ _ _ _
  have hmodel : ∀ k, ((D.model.angleAt k : ℝ) : Real.Angle) ∈ (chiAt α hα 1 anc).L :=
    D.model.threeAlpha_angles_mem hα hrel h 1
  have hc2α : (chiAt α hα 1 anc).chi ((2 * α : ℝ) : Real.Angle) = 1 := by
    rw [e2α, chiAt_chi, if_pos (by decide)]
  have hcα : (chiAt α hα 1 anc).chi ((α : ℝ) : Real.Angle) = -1 := by
    rw [eα, chiAt_chi, if_neg (by decide)]
  have hc2β : (chiAt α hα 1 anc).chi ((2 * β : ℝ) : Real.Angle) = 1 := by
    rw [e2β, chiAt_chi, if_pos (by decide)]
  have hPK : (chiAt α hα 1 anc).paperK D.target
      = -(D.target.oppLen 0 - D.target.oppLen 1 + D.target.oppLen 2) := by
    unfold GridChar.paperK
    rw [Fin.sum_univ_three, hP0, hP1, hP2, hc2α, hcα, hc2β]
    ring
  have hMm : (chiAt α hα 1 anc).paperK D.model = a + b + c := by
    rw [← GridChar.tileValue_eq_paperK _ (chiAt_sq _ _ _ _) _ hmodel, chiAt_tileValue]
    exact threeAlpha_tileValue_minus D.model hα hrel h
  obtain ⟨S, -, -, hSe⟩ := D.triangle_boundary_anchor (chiAt α hα 1 anc)
    (chiAt_sq _ _ _ _) hmodel htarget 0 rfl
  have hchi2 : (chiAt α hα 1 anc).chi ((D.target.angleAt (0 + 2) : ℝ) : Real.Angle) = 1 := by
    rw [show (0 : Fin 3) + 2 = 2 from rfl, hP2, hc2β]
  rw [hMm, hchi2, hPK] at hSe
  
  obtain ⟨σ, h0, o0, h1, o1, h2, o2⟩ := h
  obtain ⟨tγ, tα, tβ, t3α⟩ := threeAlpha_sin_table hrel
  have ls1 := D.model.lawSin (σ 0) (σ 2)
  have ls2 := D.model.lawSin (σ 1) (σ 2)
  rw [h0, o2, h2, o0, tα, tγ] at ls1
  rw [h1, o2, h2, o1, tβ, tγ] at ls2
  have hαpos : 0 < α := h0 ▸ D.model.angleAt_pos' (σ 0)
  have hβpos : 0 < β := h1 ▸ D.model.angleAt_pos' (σ 1)
  have hπ := Real.pi_pos
  have hco : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hu0 : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hu1 : Real.sin (α / 2) < 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hcos : Real.cos α = 1 - 2 * Real.sin (α / 2) ^ 2 := by
    have e := Real.cos_two_mul (α / 2)
    rw [show 2 * (α / 2) = α by ring] at e
    have p := Real.sin_sq_add_cos_sq (α / 2)
    linear_combination e + 2 * p
  have h2α : Real.sin (2 * α) = 2 * Real.sin (α / 2) * Real.cos (α / 2) * (2 - 4 * Real.sin (α / 2) ^ 2) := by
    rw [Real.sin_two_mul, tα, hcos]; ring
  have h2β : Real.sin (2 * β) = Real.sin (3 * α) := by
    rw [show 2 * β = Real.pi - 3 * α by linarith, Real.sin_pi_sub]
  have lt0 := D.target.lawSin 0 1
  have lt2 := D.target.lawSin 2 1
  rw [hP0, hP1, h2α, tα] at lt0
  rw [hP2, hP1, h2β, t3α, tα] at lt2
  have hc : 0 < c := o2 ▸ D.model.oppLen_pos (σ 2)
  have hY : 0 < D.target.oppLen 1 := D.target.oppLen_pos 1
  set u := Real.sin (α / 2) with hudef
  set co := Real.cos (α / 2) with hcodef
  set X := D.target.oppLen 0 with hXdef
  set Y := D.target.oppLen 1 with hYdef
  set Z := D.target.oppLen 2 with hZdef
  have hucpos : 0 < 2 * u * co := by positivity
  have ha : a = 2 * u * c :=
    mul_left_cancel₀ hco.ne' (by linear_combination (-1 : ℝ) * ls1)
  have hb : b = (1 - 4 * u ^ 2) * c :=
    mul_left_cancel₀ hco.ne' (by linear_combination (-1 : ℝ) * ls2)
  have hXY : X = (2 - 4 * u ^ 2) * Y :=
    mul_left_cancel₀ hucpos.ne' (by linear_combination (-1 : ℝ) * lt0)
  have hZY : Z = (3 - 4 * u ^ 2) * (1 - 4 * u ^ 2) * Y :=
    mul_left_cancel₀ hucpos.ne' (by linear_combination (-1 : ℝ) * lt2)
  set s := 2 * u with hsdef
  have hs0 : 0 < s := by linarith
  have hs1 : s < 1 := by linarith
  have hfac : 0 < (2 - s) * (1 + s) := mul_pos (by linarith) (by linarith)
  have hSY : (S : ℝ) * c = (1 - s) * (2 + s) * Y := by
    have e : ((2 - s) * (1 + s)) * ((S : ℝ) * c - (1 - s) * (2 + s) * Y) = 0 := by
      rw [ha, hb, hXY, hZY] at hSe
      linear_combination hSe
    have := (mul_eq_zero.mp e).resolve_left hfac.ne'
    linarith
  
  have hA := D.abs_detTri_target
  have hsq : Erdos634.AreaDet.detTri D.target ^ 2
      = (N : ℝ) ^ 2 * Erdos634.AreaDet.detTri D.model ^ 2 := by
    rw [← sq_abs (Erdos634.AreaDet.detTri D.target), hA, mul_pow, sq_abs]
  have hT := D.target.four_detTri_sq_symm
  have hMo := D.model.four_detTri_sq_symm
  rw [Tri.sum_pow_perm' D.model 2 σ, Tri.sum_pow_perm' D.model 4 σ, o0, o1, o2] at hMo
  rw [Fin.sum_univ_three, Fin.sum_univ_three, ← hXdef, ← hYdef, ← hZdef, hXY, hZY] at hT
  rw [ha, hb] at hMo
  have hG : 0 < s ^ 2 * (2 - s) * (1 - s) ^ 2 * (1 + s) ^ 2 * (2 + s) := by
    have e1 : 0 < (1 - s) ^ 2 := pow_pos (by linarith) 2
    have e2 : 0 < (1 + s) ^ 2 := pow_pos (by linarith) 2
    have e3 : 0 < s ^ 2 := pow_pos hs0 2
    have h1 : 0 < 2 - s := by linarith
    have h2 : 0 < 2 + s := by linarith
    exact mul_pos (mul_pos (mul_pos (mul_pos e3 h1) e1) e2) h2
  have hg : 0 < (2 - s ^ 2) * (3 - s ^ 2) := by
    have : s ^ 2 < 1 := by nlinarith only [mul_lt_mul hs1 hs1.le hs0 zero_le_one]
    exact mul_pos (by linarith) (by linarith)
  have key : (s ^ 2 * (2 - s) * (1 - s) ^ 2 * (1 + s) ^ 2 * (2 + s)) *
      ((Y ^ 2 * ((2 - s ^ 2) * (3 - s ^ 2)) - N * c ^ 2) *
        (Y ^ 2 * ((2 - s ^ 2) * (3 - s ^ 2)) + N * c ^ 2)) = 0 := by
    rw [hsdef]
    linear_combination (-1 : ℝ) * hT + (N : ℝ) ^ 2 * hMo + 4 * hsq
  have hsum : 0 < Y ^ 2 * ((2 - s ^ 2) * (3 - s ^ 2)) + N * c ^ 2 := add_pos_of_pos_of_nonneg (mul_pos (pow_pos hY 2) hg)
      (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg c))
  have hArea : Y ^ 2 * ((2 - s ^ 2) * (3 - s ^ 2)) = N * c ^ 2 := by
    rcases mul_eq_zero.mp key with e | e
    · exact absurd e hG.ne'
    · rcases mul_eq_zero.mp e with e' | e'
      · linarith
      · exact absurd e' hsum.ne'
  have hfin : c ^ 2 * ((N : ℝ) * ((1 - s) * (2 + s)) ^ 2
      - (S : ℝ) ^ 2 * ((2 - s ^ 2) * (3 - s ^ 2))) = 0 := by
    linear_combination (-((1 - s) * (2 + s)) ^ 2) * hArea
      - ((2 - s ^ 2) * (3 - s ^ 2)) * ((S : ℝ) * c + (1 - s) * (2 + s) * Y) * hSY
  refine ⟨s, S, hs0, hs1, hc, ?_, ?_, ?_, ?_, hSY, ?_⟩
  · rw [ha]
  · rw [hb]; ring
  · rw [hXY]; ring
  · rw [hZY]; ring
  · exact sub_eq_zero.mp ((mul_eq_zero.mp hfin).resolve_left (pow_pos hc 2).ne')

end Erdos634.Geometry
end PackMod_44_04

section PackMod_44_05
open scoped Classical

namespace Erdos634.Geometry

namespace Row14AnyLabel

private theorem corner_any (T : Tri) (j a b : Fin 3) (ha : a ≠ j) (hb : b ≠ j) (hab : a ≠ b) :
    cornerAngle (T.pts a) (T.pts j) (T.pts b) = T.angleAt j := by
  fin_cases j <;> fin_cases a <;> fin_cases b <;> simp at ha hb hab <;>
    first | rfl | exact EuclideanGeometry.angle_comm (V := Plane) _ _ _

private theorem dist_any (T : Tri) (j a b : Fin 3) (ha : a ≠ j) (hb : b ≠ j) (hab : a ≠ b) :
    dist (T.pts a) (T.pts b) = T.oppLen j := by
  fin_cases j <;> fin_cases a <;> fin_cases b <;> simp at ha hb hab <;>
    first | rfl | exact dist_comm _ _

private theorem succ_ne (k : Fin 3) : k + 1 ≠ k ∧ k + 2 ≠ k ∧ k + 1 ≠ k + 2 := by
  fin_cases k <;> decide

theorem angleAt_of_pts {T U : Tri} (σ : Equiv.Perm (Fin 3)) (h : ∀ k, U.pts k = T.pts (σ k))
    (k : Fin 3) : U.angleAt k = T.angleAt (σ k) := by
  obtain ⟨h1, h2, h12⟩ := succ_ne k
  simp only [Tri.angleAt, h]
  exact corner_any T _ _ _ (σ.injective.ne h1) (σ.injective.ne h2) (σ.injective.ne h12)

theorem oppLen_of_pts {T U : Tri} (σ : Equiv.Perm (Fin 3)) (h : ∀ k, U.pts k = T.pts (σ k))
    (k : Fin 3) : U.oppLen k = T.oppLen (σ k) := by
  obtain ⟨h1, h2, h12⟩ := succ_ne k
  simp only [Tri.oppLen, h]
  exact dist_any T _ _ _ (σ.injective.ne h1) (σ.injective.ne h2) (σ.injective.ne h12)

theorem exists_perm (i j : Fin 3) (hij : i ≠ j) : ∃ τ : Equiv.Perm (Fin 3), τ 0 = i ∧ τ 1 = j := by
  revert i j; decide

theorem third_eq (τ : Equiv.Perm (Fin 3)) (k : Fin 3) (h0 : k ≠ τ 0) (h1 : k ≠ τ 1) : τ 2 = k := by
  have h02 : τ 2 ≠ τ 0 := τ.injective.ne (by decide)
  have h12 : τ 2 ≠ τ 1 := τ.injective.ne (by decide)
  have h01 : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
  revert h0 h1 h02 h12 h01
  generalize τ 0 = x; generalize τ 1 = y; generalize τ 2 = z
  revert x y z k; decide

end Row14AnyLabel

open Row14AnyLabel in

theorem Row14.rational_any_label {N : ℕ} (D : CongruentDissection N) (α β : ℝ)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hrel : 3 * α + 2 * β = Real.pi)
    {m₀ m₁ m₂ : Fin 3} (hm01 : m₀ ≠ m₁) (hm20 : m₂ ≠ m₀) (hm21 : m₂ ≠ m₁)
    (hm0 : D.model.angleAt m₀ = α) (hm1 : D.model.angleAt m₁ = β)
    {t₀ t₁ : Fin 3} (ht01 : t₀ ≠ t₁)
    (hP0 : D.target.angleAt t₀ = 2 * α) (hP1 : D.target.angleAt t₁ = β) :
    ∃ r : ℚ, D.model.oppLen m₀ = (r : ℝ) * D.model.oppLen m₂ := by
  obtain ⟨τ, hτ0, hτ1⟩ := exists_perm m₀ m₁ hm01
  obtain ⟨σ, hσ0, hσ1⟩ := exists_perm t₀ t₁ ht01
  have hτ2 : τ 2 = m₂ := third_eq τ m₂ (hτ0 ▸ hm20) (hτ1 ▸ hm21)
  set D' := (D.relabelTarget' σ).relabelModel τ
  have hM : ∀ k, D'.model.pts k = D.model.pts (τ k) := fun k => rfl
  have hT : ∀ k, D'.target.pts k = D.target.pts (σ k) := fun k => rfl
  obtain ⟨r, hr⟩ := Row14.rational_real D' α β hirr hrel
    (by rw [angleAt_of_pts τ hM, hτ0, hm0]) (by rw [angleAt_of_pts τ hM, hτ1, hm1])
    (by rw [angleAt_of_pts σ hT, hσ0, hP0]) (by rw [angleAt_of_pts σ hT, hσ1, hP1])
  refine ⟨r, ?_⟩
  rw [oppLen_of_pts τ hM, oppLen_of_pts τ hM, hτ0, hτ2] at hr
  exact hr

example : ∃ τ : Equiv.Perm (Fin 3), τ 0 = 1 ∧ τ 1 = 0 ∧ τ 2 = 2 :=
  ⟨Equiv.swap 0 1, by decide, by decide, by decide⟩

end Erdos634.Geometry
end PackMod_44_05

