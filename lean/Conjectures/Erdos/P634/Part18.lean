import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Ring.RingNF
import Conjectures.Erdos.P634.Part02
import Conjectures.Erdos.P634.Part13
import Conjectures.Erdos.P634.Part14
import Conjectures.Erdos.P634.Part15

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

section PackMod_18_01
open scoped Classical

namespace Erdos634.Geometry

def Tri.GridTriData (T : Tri) (α : ℝ) (j0 k0 j1 k1 j2 k2 : ℤ) (s0 s1 s2 : ℝ) : Prop :=
  ∃ σ : Equiv.Perm (Fin 3),
    T.angleAt (σ 0) = (j0 : ℝ) * (Real.pi / 3) + (k0 : ℝ) * α ∧ T.oppLen (σ 0) = s0 ∧
    T.angleAt (σ 1) = (j1 : ℝ) * (Real.pi / 3) + (k1 : ℝ) * α ∧ T.oppLen (σ 1) = s1 ∧
    T.angleAt (σ 2) = (j2 : ℝ) * (Real.pi / 3) + (k2 : ℝ) * α ∧ T.oppLen (σ 2) = s2

theorem Tri.gridTriData_angles_mem {T : Tri} {α : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {j0 k0 j1 k1 j2 k2 : ℤ} {s0 s1 s2 : ℝ} (h : T.GridTriData α j0 k0 j1 k1 j2 k2 s0 s1 s2)
    (b' : ZMod 2) :
    ∀ i, ((T.angleAt i : ℝ) : Real.Angle)
      ∈ (GridChar.rankn 3 (by norm_num) (by decide) α hα b' 0).L := by
  obtain ⟨σ, h0, -, h1, -, h2, -⟩ := h
  intro i
  obtain ⟨m, rfl⟩ := σ.surjective i
  have hm : m = 0 ∨ m = 1 ∨ m = 2 := by fin_cases m <;> simp
  rcases hm with rfl | rfl | rfl
  · rw [h0, show ((j0 : ℝ) * (Real.pi / 3) + (k0 : ℝ) * α : ℝ)
        = (((j0 : ℝ)) * (Real.pi / ((3 : ℕ) : ℝ)) + ((k0 : ℝ)) * α : ℝ) by push_cast; ring]
    exact GridChar.rankn_mem _ _ _ _ _ _ _ _ _
  · rw [h1, show ((j1 : ℝ) * (Real.pi / 3) + (k1 : ℝ) * α : ℝ)
        = (((j1 : ℝ)) * (Real.pi / ((3 : ℕ) : ℝ)) + ((k1 : ℝ)) * α : ℝ) by push_cast; ring]
    exact GridChar.rankn_mem _ _ _ _ _ _ _ _ _
  · rw [h2, show ((j2 : ℝ) * (Real.pi / 3) + (k2 : ℝ) * α : ℝ)
        = (((j2 : ℝ)) * (Real.pi / ((3 : ℕ) : ℝ)) + ((k2 : ℝ)) * α : ℝ) by push_cast; ring]
    exact GridChar.rankn_mem _ _ _ _ _ _ _ _ _

theorem Tri.gridTriData_tileValue (T : Tri) {α : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {j0 k0 j1 k1 j2 k2 : ℤ} {s0 s1 s2 : ℝ}
    (h : T.GridTriData α j0 k0 j1 k1 j2 k2 s0 s1 s2) (b' : ZMod 2) :
    (GridChar.rankn 3 (by norm_num) (by decide) α hα b' 0).tileValue T
      = (if ((3 - j0 : ℤ) : ZMod 2) + b' * ((-k0 : ℤ) : ZMod 2) = 0 then 1 else -1) * s0
        + (if ((3 - j1 : ℤ) : ZMod 2) + b' * ((-k1 : ℤ) : ZMod 2) = 0 then 1 else -1) * s1
        + (if ((3 - j2 : ℤ) : ZMod 2) + b' * ((-k2 : ℤ) : ZMod 2) = 0 then 1 else -1) * s2 := by
  obtain ⟨σ, h0, o0, h1, o1, h2, o2⟩ := h
  unfold GridChar.tileValue
  rw [← Equiv.sum_comp σ (fun i => (GridChar.rankn 3 (by norm_num) (by decide) α hα b' 0).chi
    ((Real.pi - T.angleAt i : ℝ) : Real.Angle) * T.oppLen i), Fin.sum_univ_three]
  rw [h0, o0, h1, o1, h2, o2,
    show Real.pi - ((j0 : ℝ) * (Real.pi / 3) + (k0 : ℝ) * α)
        = ((3 - j0 : ℤ) : ℝ) * (Real.pi / ((3 : ℕ) : ℝ)) + ((-k0 : ℤ) : ℝ) * α by push_cast; ring,
    show Real.pi - ((j1 : ℝ) * (Real.pi / 3) + (k1 : ℝ) * α)
        = ((3 - j1 : ℤ) : ℝ) * (Real.pi / ((3 : ℕ) : ℝ)) + ((-k1 : ℤ) : ℝ) * α by push_cast; ring,
    show Real.pi - ((j2 : ℝ) * (Real.pi / 3) + (k2 : ℝ) * α)
        = ((3 - j2 : ℤ) : ℝ) * (Real.pi / ((3 : ℕ) : ℝ)) + ((-k2 : ℤ) : ℝ) * α by push_cast; ring,
    GridChar.rankn_chi, GridChar.rankn_chi, GridChar.rankn_chi]

theorem Tri.gridTriData_flux_pm (T : Tri) {α : ℝ} (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {j0 k0 j1 k1 j2 k2 : ℤ} {s0 s1 s2 : ℝ}
    (h : T.GridTriData α j0 k0 j1 k1 j2 k2 s0 s1 s2) (b' : ZMod 2) :
    T.flux (GridChar.rankn 3 (by norm_num) (by decide) α hα b' 0).weight
        = (if ((3 - j0 : ℤ) : ZMod 2) + b' * ((-k0 : ℤ) : ZMod 2) = 0 then 1 else -1) * s0
          + (if ((3 - j1 : ℤ) : ZMod 2) + b' * ((-k1 : ℤ) : ZMod 2) = 0 then 1 else -1) * s1
          + (if ((3 - j2 : ℤ) : ZMod 2) + b' * ((-k2 : ℤ) : ZMod 2) = 0 then 1 else -1) * s2
      ∨ T.flux (GridChar.rankn 3 (by norm_num) (by decide) α hα b' 0).weight
        = -((if ((3 - j0 : ℤ) : ZMod 2) + b' * ((-k0 : ℤ) : ZMod 2) = 0 then 1 else -1) * s0
          + (if ((3 - j1 : ℤ) : ZMod 2) + b' * ((-k1 : ℤ) : ZMod 2) = 0 then 1 else -1) * s1
          + (if ((3 - j2 : ℤ) : ZMod 2) + b' * ((-k2 : ℤ) : ZMod 2) = 0 then 1 else -1) * s2) := by
  rcases T.flux_grid_pm (GridChar.rankn 3 (by norm_num) (by decide) α hα b' 0)
      (GridChar.rankn_sq _ _ _ _ _ _ _) (T.gridTriData_angles_mem hα h b') with h1 | h1
  · left; rw [h1, T.gridTriData_tileValue hα h b']
  · right; rw [h1, T.gridTriData_tileValue hα h b']

end Erdos634.Geometry
end PackMod_18_01

section PackMod_18_02
namespace Erdos634.BaseSelection

open Erdos634.Geometry

theorem tile_subset_target {N : ℕ} (D : Dissection N) (i : Fin N) :
    (D.tile i).carrier ⊆ D.target.carrier := by
  rw [← D.covers]
  exact Set.subset_iUnion (fun j => (D.tile j).carrier) i

theorem tile_interior_subset {N : ℕ} (D : Dissection N) (i : Fin N) :
    interior (D.tile i).carrier ⊆ interior D.target.carrier :=
  interior_mono (tile_subset_target D i)

theorem boundary_point_on_edge {N : ℕ} (D : Dissection N) {x : Plane}
    (hx : x ∈ frontier D.target.carrier)
    (hvert : ∀ i k, x ≠ (D.tile i).pts k) :
    ∃ i, Erdos634.Geometry.OnEdge D x i := by
  classical
  
  have hmem : x ∈ D.target.carrier := by
    have hcl : IsClosed D.target.carrier := by
      rw [Tri.carrier]
      exact (Set.finite_range D.target.pts).isClosed_convexHull (𝕜 := ℝ)
    rw [← hcl.closure_eq]; exact hx.1
  obtain ⟨S, ⟨i, rfl⟩, hxi⟩ : ∃ S ∈ Set.range (fun j => (D.tile j).carrier), x ∈ S := by
    have : x ∈ ⋃ j, (D.tile j).carrier := by rw [D.covers]; exact hmem
    simpa [Set.mem_iUnion] using this
  refine ⟨i, ?_⟩
  
  have hnonneg : ∀ k, 0 ≤ (D.tile i).basis.coord k x := by
    have hxi' : x ∈ (D.tile i).carrier := hxi
    rw [(D.tile i).carrier_eq_nonneg_coord] at hxi'
    exact hxi'
  
  have hnotint : ¬ (∀ k, 0 < (D.tile i).basis.coord k x) := by
    intro hpos
    obtain ⟨r, hr, hsub⟩ := (D.tile i).ball_subset_of_pos hpos
    have hint : x ∈ interior (D.tile i).carrier :=
      mem_interior.mpr ⟨Metric.ball x r, hsub, Metric.isOpen_ball, Metric.mem_ball_self hr⟩
    exact hx.2 (tile_interior_subset D i hint)
  rcases (D.tile i).classify (fun k => hvert i k) with h | h | h
  · exact absurd h hnotint
  · exact h
  · obtain ⟨k, hk⟩ := h
    exact absurd (hnonneg k) (not_le.mpr hk)

theorem coord_zero_mem_segment (T : Tri) (k : Fin 3) (x : Plane)
    (h0 : T.basis.coord k x = 0) (hnn : ∀ j, 0 ≤ T.basis.coord j x) :
    x ∈ segment ℝ (T.pts (k+1)) (T.pts (k+2)) := by
  have hx : x = (T.basis.coord 0 x) • T.pts 0 + (T.basis.coord 1 x) • T.pts 1
        + (T.basis.coord 2 x) • T.pts 2 := by
    have h := T.basis.affineCombination_coord_eq_self (k := ℝ) x
    rw [Finset.affineCombination_eq_linear_combination] at h
    · have hba : ∀ i, T.basis i = T.pts i := fun _ => rfl
      rw [Fin.sum_univ_three] at h; simpa [hba] using h.symm
    · exact T.basis.sum_coord_apply_eq_one x
  have hsum : T.basis.coord 0 x + T.basis.coord 1 x + T.basis.coord 2 x = 1 := by
    have := T.basis.sum_coord_apply_eq_one (k := ℝ) x
    rwa [Fin.sum_univ_three] at this
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl
  · refine ⟨T.basis.coord 1 x, T.basis.coord 2 x, hnn 1, hnn 2, by linarith [h0, hsum], ?_⟩
    simp only [show ((0:Fin 3)+1) = 1 from rfl, show ((0:Fin 3)+2) = 2 from rfl]
    conv_rhs => rw [hx]
    rw [h0]; module
  · refine ⟨T.basis.coord 2 x, T.basis.coord 0 x, hnn 2, hnn 0, by linarith [h0, hsum], ?_⟩
    simp only [show ((1:Fin 3)+1) = 2 from rfl, show ((1:Fin 3)+2) = 0 from rfl]
    conv_rhs => rw [hx]
    rw [h0]; module
  · refine ⟨T.basis.coord 0 x, T.basis.coord 1 x, hnn 0, hnn 1, by linarith [h0, hsum], ?_⟩
    simp only [show ((2:Fin 3)+1) = 0 from rfl, show ((2:Fin 3)+2) = 1 from rfl]
    conv_rhs => rw [hx]
    rw [h0]; module

theorem frontier_subset_edges {N : ℕ} (D : Dissection N) {x : Plane}
    (hx : x ∈ frontier D.target.carrier) :
    ∃ i k, x ∈ (D.tile i).edge k := by
  classical
  by_cases hv : ∃ i k, x = (D.tile i).pts k
  · obtain ⟨i, k, rfl⟩ := hv
    exact ⟨i, k, by rw [Tri.edge]; exact left_mem_segment ℝ _ _⟩
  · push_neg at hv
    obtain ⟨i, k, h0, hpos⟩ := boundary_point_on_edge D hx (fun i k => hv i k)
    have hnn : ∀ j, 0 ≤ (D.tile i).basis.coord j x := by
      intro j
      by_cases hjk : j = k
      · exact hjk ▸ le_of_eq h0.symm
      · exact le_of_lt (hpos j hjk)
    refine ⟨i, k + 1, ?_⟩
    rw [Tri.edge, show k + 1 + 1 = k + 2 from by omega]
    exact coord_zero_mem_segment (D.tile i) k x h0 hnn

end Erdos634.BaseSelection
end PackMod_18_02

section PackMod_18_03
namespace Erdos634.Draft.NearBaseKill

open Real Erdos634.Geometry Erdos634.Draft.NearBase Erdos634.Draft.NearBaseVertex

theorem family_point_killed {e f : ℕ} (hcop : Nat.Coprime e f) (he : 2 ≤ e) (hef : e + 2 ≤ f)
    (hdvd : (f + 1) ∣ e ^ 2) {x : ℝ} (hs : sin x = e / (2 * f)) (hx0 : 0 < x) (hx1 : x < π / 2)
    (F : LocalFan ((e : ℝ) ^ 2 / (f + 1) * cos x) (min ((e : ℝ) * f) ((f : ℝ) ^ 2 - e ^ 2))
      ((f : ℝ) ^ 2) (((f : ℝ) ^ 2 - e ^ 2) * sin (2 * x)) ((e : ℝ) / (2 * f))) : False := by
  obtain ⟨h1, h2⟩ := family_nb hcop he hef hdvd hs hx0 hx1
  have heR : (2 : ℝ) ≤ e := by exact_mod_cast he
  have hefR : (e : ℝ) + 2 ≤ f := by exact_mod_cast hef
  have hfR : (0 : ℝ) < f := by linarith
  have hc : 0 < cos x := cos_pos_of_mem_Ioo ⟨by linarith, hx1⟩
  have hb0 : 0 < (f : ℝ) ^ 2 - e ^ 2 := by nlinarith
  set h : ℝ := (e : ℝ) ^ 2 / (f + 1) * cos x with hhdef
  set ℓ : ℝ := min ((e : ℝ) * f) ((f : ℝ) ^ 2 - e ^ 2) with hℓdef
  have hh : 0 < h := by positivity
  have hℓ0 : 0 < ℓ := lt_min (by positivity) hb0
  have hsin2 : 0 < sin (2 * x) := by
    rw [sin_two_mul]
    have : 0 < sin x := by rw [hs]; positivity
    positivity
  have hH0 : 0 ≤ ((f : ℝ) ^ 2 - e ^ 2) * sin (2 * x) := by positivity
  have hgpos := cos_gamma_half_pos hx0 hx1
  have hg := cos_sq_gamma_half (by positivity : (f : ℝ) ≠ 0) hs
  have hsq1 := (cond1_iff_sq hh.le hℓ0 hgpos).mp h1
  rw [hg] at hsq1
  have h1' : 2 * h ^ 2 < ℓ ^ 2 * (1 - (e : ℝ) / (2 * f)) := by
    have : ℓ ^ 2 * ((2 * f - e) / (4 * f)) = ℓ ^ 2 * (1 - (e : ℝ) / (2 * f)) / 2 := by
      field_simp; ring
    linarith
  have hlt : h < ℓ := by
    have : cos ((π / 2 + x) / 2) ≤ 1 := cos_le_one _
    nlinarith
  have h2' := sq_of_cond2 hh.le hℓ0 (by positivity) hH0 hlt h2
  exact nb_of_fan F hh hℓ0 hH0 (by positivity) (by positivity) h1' h2'

theorem family_point_killed_tiles {e f : ℕ} (hcop : Nat.Coprime e f) (he : 2 ≤ e)
    (hef : e + 2 ≤ f) (hdvd : (f + 1) ∣ e ^ 2) {α : ℝ} (hs : sin α = e / (2 * f)) (hx0 : 0 < α)
    (hx1 : α < π / 2) {n : ℕ} (T : Fin n → Tri) (x : Plane) {r : ℝ} (hr : 0 < r)
    (hcov : Metric.ball x r ⊆ ⋃ i, (T i).carrier)
    (hdisj : Pairwise fun i j => Disjoint (interior (T i).carrier) (interior (T j).carrier))
    (hup : ∀ i k, 0 ≤ (T i).pts k 1) (hcorner : ∃ i k, (T i).pts k = x)
    (hx : x 1 = (e : ℝ) ^ 2 / (f + 1) * cos α)
    (hside : ∀ i j k, j ≠ k →
      min ((e : ℝ) * f) ((f : ℝ) ^ 2 - e ^ 2) ≤ dist ((T i).pts j) ((T i).pts k))
    (hlong : ∀ i j k, dist ((T i).pts j) ((T i).pts k) ≤ (f : ℝ) ^ 2)
    (hcos : ∀ i (j : Fin 3), -((e : ℝ) / (2 * f)) * dist ((T i).pts (j + 1)) ((T i).pts j)
        * dist ((T i).pts (j + 2)) ((T i).pts j)
      ≤ ((T i).pts (j + 1) 0 - (T i).pts j 0) * ((T i).pts (j + 2) 0 - (T i).pts j 0)
        + ((T i).pts (j + 1) 1 - (T i).pts j 1) * ((T i).pts (j + 2) 1 - (T i).pts j 1))
    (halt : ∀ i (j : Fin 3), ((f : ℝ) ^ 2 - e ^ 2) * sin (2 * α)
        * dist ((T i).pts (j + 1)) ((T i).pts (j + 2))
      ≤ |cross ((T i).pts (j + 1) - (T i).pts j) ((T i).pts (j + 2) - (T i).pts j)|) : False := by
  obtain ⟨F⟩ := localFan_of_tiles T x hr hcov hdisj hup hcorner hside hlong hcos halt
  rw [hx] at F
  exact family_point_killed hcop he hef hdvd hs hx0 hx1 F

theorem nb_numeric_47 :
    2 * (180 / 49 : ℚ) < 28 ^ 2 * (1 - 4 / (2 * 7)) ∧
    (180 / 49 : ℚ) * ((28 + 49) ^ 2 + 784080 / 2401) < 784080 / 2401 * 28 ^ 2 := by
  norm_num

end Erdos634.Draft.NearBaseKill
end PackMod_18_03

section PackMod_18_04
namespace Erdos634.ChainWalk

open Finset

theorem telescope : ∀ n : ℕ, 1 ≤ n → ∀ L R : ℕ → ℝ, (∀ j, j + 1 < n → R j = L (j + 1)) →
    ∑ j ∈ Finset.range n, (R j - L j) = R (n - 1) - L 0 := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ih =>
    intro _ L R hcontig
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hstep := ih hm L R (fun j hj => hcontig j (by omega))
      rw [Finset.sum_range_succ, hstep]
      have hc : R (m - 1) = L m := by
        have heq : m - 1 + 1 = m := by omega
        have h := hcontig (m - 1) (by omega)
        rwa [heq] at h
      simp only [Nat.add_sub_cancel]
      rw [hc]
      ring

theorem walk_of_chain (n : ℕ) (len : ℕ → ℝ) (a b c : ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hmem : ∀ j ∈ Finset.range n, len j ∈ ({a, b, c} : Finset ℝ)) :
    ∑ j ∈ Finset.range n, len j
      = ((Finset.range n).filter (fun j => len j = a)).card * a
        + ((Finset.range n).filter (fun j => len j = b)).card * b
        + ((Finset.range n).filter (fun j => len j = c)).card * c := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to hmem len]
  rw [show ({a, b, c} : Finset ℝ) = insert a (insert b {c}) from rfl]
  rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_insert (by simp [hbc]),
    Finset.sum_singleton]
  have hgen : ∀ v : ℝ, ∑ i ∈ (Finset.range n).filter (fun j => len j = v), len i
      = ((Finset.range n).filter (fun j => len j = v)).card * v := by
    intro v
    rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.sum_const,
      nsmul_eq_mul]
  rw [hgen a, hgen b, hgen c]
  ring

theorem chain_walk (n : ℕ) (hn : 1 ≤ n) (L R : ℕ → ℝ) (a b c : ℝ)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hcontig : ∀ j, j + 1 < n → R j = L (j + 1))
    (hlen : ∀ j ∈ Finset.range n, R j - L j ∈ ({a, b, c} : Finset ℝ)) :
    R (n - 1) - L 0
      = ((Finset.range n).filter (fun j => R j - L j = a)).card * a
        + ((Finset.range n).filter (fun j => R j - L j = b)).card * b
        + ((Finset.range n).filter (fun j => R j - L j = c)).card * c := by
  rw [← telescope n hn L R hcontig]
  exact walk_of_chain n (fun j => R j - L j) a b c hab hac hbc hlen

theorem count_pos (n : ℕ) (len : ℕ → ℝ) (a : ℝ) (j : ℕ) (hj : j ∈ Finset.range n)
    (hja : len j = a) :
    0 < ((Finset.range n).filter (fun i => len i = a)).card := by
  classical
  refine Finset.card_pos.mpr ⟨j, ?_⟩
  exact Finset.mem_filter.mpr ⟨hj, hja⟩

end Erdos634.ChainWalk
end PackMod_18_04

section PackMod_18_05
namespace Erdos634.TriLawSin

open Erdos634.Geometry Erdos634.TilePlacement

theorem sin_angleAt_mul_sideOpp (T : Tri) (j : Fin 3) :
    Real.sin (angleAt T (j + 1)) * sideOpp T j
      = Real.sin (angleAt T j) * sideOpp T (j + 1) := by
  fin_cases j
  · simpa [angleAt, sideOpp, cornerAngle, EuclideanGeometry.angle_comm] using
      EuclideanGeometry.law_sin (T.pts 0) (T.pts 1) (T.pts 2)
  · simpa [angleAt, sideOpp, cornerAngle, EuclideanGeometry.angle_comm] using
      EuclideanGeometry.law_sin (T.pts 1) (T.pts 2) (T.pts 0)
  · simpa [angleAt, sideOpp, cornerAngle, EuclideanGeometry.angle_comm] using
      EuclideanGeometry.law_sin (T.pts 2) (T.pts 0) (T.pts 1)

theorem b_sin_gamma_eq_c_sin_beta (T : Tri) :
    sideOpp T 1 * Real.sin (angleAt T 2) = sideOpp T 2 * Real.sin (angleAt T 1) := by
  have h := sin_angleAt_mul_sideOpp T 1
  have h1 : (1 : Fin 3) + 1 = 2 := rfl
  rw [h1] at h
  linarith [h]

end Erdos634.TriLawSin
end PackMod_18_05

