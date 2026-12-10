import Mathlib
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic
import Conjectures.Erdos.P634.Part05
import Conjectures.Erdos.P634.Part06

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

section PackMod_07_01
namespace Erdos634.Geometry

open MeasureTheory Set

theorem cross_sub_right (u a b : Plane) : cross u (a - b) = cross u a - cross u b := by
  simp only [cross, PiLp.sub_apply]; ring

theorem cross_smul_left (t : ℝ) (u v : Plane) : cross (t • u) v = t * cross u v := by
  simp only [cross, PiLp.smul_apply, smul_eq_mul]; ring

theorem cross_eq_zero_of_common_ker {n u v : Plane} (hn : n ≠ 0)
    (hu : cross n u = 0) (hv : cross n v = 0) : cross u v = 0 := by
  have hcomp : n 0 ≠ 0 ∨ n 1 ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hn (by ext i; fin_cases i <;> simp [hc.1, hc.2])
  simp only [cross] at hu hv ⊢
  rcases hcomp with h | h
  · have key : n 0 * (u 0 * v 1 - u 1 * v 0) = 0 := by
      linear_combination u 0 * hv - v 0 * hu
    rcases mul_eq_zero.mp key with h' | h'
    · exact absurd h' h
    · exact h'
  · have key : n 1 * (u 0 * v 1 - u 1 * v 0) = 0 := by
      linear_combination u 1 * hv - v 1 * hu
    rcases mul_eq_zero.mp key with h' | h'
    · exact absurd h' h
    · exact h'

theorem parallel_of_cross_eq_zero {a b : Plane} (ha : a ≠ 0) (h : cross a b = 0) :
    ∃ τ : ℝ, b = τ • a := by
  have hcomp : a 0 ≠ 0 ∨ a 1 ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact ha (by ext i; fin_cases i <;> simp [hc.1, hc.2])
  simp only [cross] at h
  rcases hcomp with h0 | h1
  · refine ⟨b 0 / a 0, ?_⟩
    have key0 : b 0 = b 0 / a 0 * a 0 := by field_simp
    have key1 : b 1 = b 0 / a 0 * a 1 := by field_simp; linear_combination h
    ext i
    fin_cases i
    · simpa [smul_eq_mul] using key0
    · simpa [smul_eq_mul] using key1
  · refine ⟨b 1 / a 1, ?_⟩
    have key0 : b 0 = b 1 / a 1 * a 0 := by field_simp; linear_combination -h
    have key1 : b 1 = b 1 / a 1 * a 1 := by field_simp
    ext i
    fin_cases i
    · simpa [smul_eq_mul] using key0
    · simpa [smul_eq_mul] using key1

theorem plane_decomp (y : Plane) :
    y = EuclideanSpace.single (0 : Fin 2) (y 0) + EuclideanSpace.single (1 : Fin 2) (y 1) := by
  ext i
  fin_cases i <;> simp

theorem single_eq_smul (i : Fin 2) (a : ℝ) :
    EuclideanSpace.single i a = a • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  by_cases h : j = i <;> simp [h]

noncomputable def rotVec (f : Plane →ₗ[ℝ] ℝ) : Plane :=
  EuclideanSpace.single (0 : Fin 2) (f (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
    + EuclideanSpace.single (1 : Fin 2) (-(f (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))))

theorem rotVec_spec (f : Plane →ₗ[ℝ] ℝ) (y : Plane) : f y = cross (rotVec f) y := by
  have h0 : EuclideanSpace.single (0 : Fin 2) (y 0)
      = y 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := single_eq_smul 0 (y 0)
  have h1 : EuclideanSpace.single (1 : Fin 2) (y 1)
      = y 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := single_eq_smul 1 (y 1)
  have hf : f y = y 0 * f (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
      + y 1 * f (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) := by
    conv_lhs => rw [plane_decomp y, h0, h1]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hcross : cross (rotVec f) y
      = f (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) * y 1
        + f (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) * y 0 := by
    simp only [cross, rotVec, PiLp.add_apply]
    simp
  rw [hf, hcross]; ring

theorem rotVec_ne_zero {f : Plane →ₗ[ℝ] ℝ} (hf : f ≠ 0) : rotVec f ≠ 0 := by
  intro h
  apply hf
  apply LinearMap.ext
  intro y
  rw [rotVec_spec f y, h]
  simp [cross]

theorem move_in_ball {x v : Plane} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r) :
    x + (r / (2 * ‖v‖)) • v ∈ Metric.ball x r ∧ 0 < r / (2 * ‖v‖) := by
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have htpos : 0 < r / (2 * ‖v‖) := by positivity
  refine ⟨?_, htpos⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hxy : x + (r / (2 * ‖v‖)) • v - x = (r / (2 * ‖v‖)) • v := by abel
  rw [hxy, norm_smul, Real.norm_eq_abs, abs_of_pos htpos]
  have hval : r / (2 * ‖v‖) * ‖v‖ = r / 2 := by field_simp
  rw [hval]; linarith

theorem Tri.interior_coord_pos (T : Tri) {y : Plane} (hy : y ∈ interior T.carrier) :
    ∀ j, 0 < T.basis.coord j y := by
  intro j
  have hnn : 0 ≤ T.basis.coord j y := by
    have hmem := interior_subset hy
    rw [T.carrier_eq_nonneg_coord] at hmem
    exact hmem j
  rcases hnn.lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
    obtain ⟨w, hw⟩ : ∃ w, (T.basis.coord j).linear w ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact T.coord_linear_ne_zero j (LinearMap.ext fun w => by simpa using hc w)
    obtain ⟨v, hv⟩ : ∃ v, (T.basis.coord j).linear v < 0 := by
      rcases lt_or_gt_of_ne hw with h' | h'
      · exact ⟨w, h'⟩
      · exact ⟨-w, by rw [map_neg]; linarith⟩
    have hvne : v ≠ 0 := by
      rintro rfl
      rw [map_zero] at hv
      exact absurd hv (lt_irrefl 0)
    obtain ⟨hmem, htpos⟩ := move_in_ball (x := y) hvne hr
    have hin : y + (r / (2 * ‖v‖)) • v ∈ T.carrier := interior_subset (hball hmem)
    rw [T.carrier_eq_nonneg_coord] at hin
    have hcoord : T.basis.coord j (y + (r / (2 * ‖v‖)) • v)
        = (T.basis.coord j).linear ((r / (2 * ‖v‖)) • v) + T.basis.coord j y := by
      have h1 := (T.basis.coord j).map_vadd y ((r / (2 * ‖v‖)) • v)
      simp only [vadd_eq_add] at h1
      rw [add_comm ((r / (2 * ‖v‖)) • v) y] at h1
      exact h1
    have hneg : T.basis.coord j (y + (r / (2 * ‖v‖)) • v) < 0 := by
      rw [hcoord, map_smul, smul_eq_mul, h.symm, add_zero]
      exact mul_neg_of_pos_of_neg htpos hv
    exact absurd (hin j) (not_le.mpr hneg)

theorem Tri.interior_lt_of_le (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hle : ∀ y ∈ T.carrier, f y ≤ c) {y : Plane} (hy : y ∈ interior T.carrier) : f y < c := by
  rcases (hle y (interior_subset hy)).lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
    obtain ⟨w, hw⟩ : ∃ w, f w ≠ 0 := by
      by_contra hc
      push_neg at hc
      exact hf (LinearMap.ext fun z => by simpa using hc z)
    obtain ⟨v, hv⟩ : ∃ v, 0 < f v := by
      rcases lt_or_gt_of_ne hw with h' | h'
      · exact ⟨-w, by rw [map_neg]; linarith⟩
      · exact ⟨w, h'⟩
    have hvne : v ≠ 0 := by
      rintro rfl
      rw [map_zero] at hv
      exact absurd hv (lt_irrefl 0)
    obtain ⟨hmem, htpos⟩ := move_in_ball (x := y) hvne hr
    have hin : f (y + (r / (2 * ‖v‖)) • v) ≤ c := hle _ (interior_subset (hball hmem))
    rw [map_add, map_smul, smul_eq_mul, h] at hin
    nlinarith [mul_pos htpos hv]

theorem Tri.onEdge_param (T : Tri) {k : Fin 3} {x : Plane} (hx : x ∈ T.edge k)
    (h1 : x ≠ T.pts k) (h2 : x ≠ T.pts (k + 1)) :
    T.basis.coord (k + 2) x = 0 ∧ ∀ j, j ≠ k + 2 → 0 < T.basis.coord j x := by
  have hz := T.coord_eq_zero_of_mem_edge k hx
  rw [Tri.edge] at hx
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hx
  have hca : T.basis.coord k x = a := by
    rw [← hcomb, Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
    have e1 : T.basis.coord k (T.pts k) = 1 := T.basis.coord_apply_eq k
    have e2 : T.basis.coord k (T.pts (k + 1)) = 0 :=
      T.basis.coord_apply_ne (by fin_cases k <;> decide)
    rw [e1, e2]; ring
  have hcb : T.basis.coord (k + 1) x = b := by
    rw [← hcomb, Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
    have e1 : T.basis.coord (k + 1) (T.pts k) = 0 :=
      T.basis.coord_apply_ne (by fin_cases k <;> decide)
    have e2 : T.basis.coord (k + 1) (T.pts (k + 1)) = 1 := T.basis.coord_apply_eq (k + 1)
    rw [e1, e2]; ring
  have hapos : 0 < a := by
    rcases ha.lt_or_eq with h | h
    · exact h
    · exfalso
      apply h2
      have hb1 : b = 1 := by linarith
      rw [← hcomb, ← h, hb1]
      simp
  have hbpos : 0 < b := by
    rcases hb.lt_or_eq with h | h
    · exact h
    · exfalso
      apply h1
      have ha1 : a = 1 := by linarith
      rw [← hcomb, ← h, ha1]
      simp
  refine ⟨hz, fun j hj => ?_⟩
  have hcases : j = k ∨ j = k + 1 := by
    have hall : ∀ j k : Fin 3, j ≠ k + 2 → j = k ∨ j = k + 1 := by decide
    exact hall j k hj
  rcases hcases with rfl | rfl
  · rw [hca]; exact hapos
  · rw [hcb]; exact hbpos

theorem mem_ne_ends_of_avg {A B p q : Plane} (hpq : p ≠ q)
    (hp : p ∈ segment ℝ A B) (hq : q ∈ segment ℝ A B) :
    ((1:ℝ)/2) • p + ((1:ℝ)/2) • q ∈ segment ℝ A B
      ∧ ((1:ℝ)/2) • p + ((1:ℝ)/2) • q ≠ A ∧ ((1:ℝ)/2) • p + ((1:ℝ)/2) • q ≠ B := by
  have hmem : ((1:ℝ)/2) • p + ((1:ℝ)/2) • q ∈ segment ℝ A B :=
    (convex_segment A B) hp hq (by norm_num) (by norm_num) (by norm_num)
  have hAB : A ≠ B := by
    rintro rfl
    rw [segment_same] at hp hq
    rw [Set.mem_singleton_iff] at hp hq
    exact hpq (hp.trans hq.symm)
  rw [segment_eq_image' ℝ A B] at hp hq
  obtain ⟨s, hs, rfl⟩ := hp
  obtain ⟨t, ht, rfl⟩ := hq
  have hmid : ((1:ℝ)/2) • (A + s • (B - A)) + ((1:ℝ)/2) • (A + t • (B - A))
      = A + ((s + t)/2) • (B - A) := by module
  refine ⟨hmem, ?_, ?_⟩
  · intro hcon
    rw [hmid] at hcon
    have hkey : ((s + t)/2) • (B - A) = 0 := by
      have h1 := congrArg (fun y => y - A) hcon
      simpa using h1
    rcases smul_eq_zero.mp hkey with h | h
    · have hs0 : s = 0 := by
        have := hs.1; have := ht.1
        have h2 : s + t = 0 := by linarith
        linarith
      have ht0 : t = 0 := by
        have := hs.1
        have h2 : s + t = 0 := by linarith
        linarith
      exact hpq (by rw [hs0, ht0])
    · exact hAB (sub_eq_zero.mp h).symm
  · intro hcon
    rw [hmid] at hcon
    have hB : A + (1:ℝ) • (B - A) = B := by module
    rw [← hB] at hcon
    have h2 : ((s + t)/2) • (B - A) = (1:ℝ) • (B - A) := by
      have h1 := congrArg (fun y => y - A) hcon
      simpa using h1
    have h3 : ((s + t)/2 - 1) • (B - A) = 0 := by
      rw [sub_smul, h2, sub_self]
    rcases smul_eq_zero.mp h3 with h | h
    · have hs1 : s = 1 := by
        have := hs.2; have := ht.2
        have h4 : s + t = 2 := by linarith
        linarith
      have ht1 : t = 1 := by
        have := hs.2
        have h4 : s + t = 2 := by linarith
        linarith
      exact hpq (by rw [hs1, ht1])
    · exact hAB (sub_eq_zero.mp h).symm

theorem Tri.edge_endpoints_on_line (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ)
    {x : Plane} {m : Fin 3}
    (hm : T.basis.coord m x = 0) (ho : ∀ j, j ≠ m → 0 < T.basis.coord j x)
    (hfx : f x = c) (hle1 : f (T.pts (m + 1)) ≤ c) (hle2 : f (T.pts (m + 2)) ≤ c) :
    f (T.pts (m + 1)) = c ∧ f (T.pts (m + 2)) = c := by
  have hxe := T.mem_edge_of_coord_zero hm ho
  have hidx : (m + 1) + 1 = m + 2 := by fin_cases m <;> rfl
  rw [Tri.edge, hidx] at hxe
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hxe
  have hfxc : a * f (T.pts (m + 1)) + b * f (T.pts (m + 2)) = c := by
    rw [← hfx, ← hcomb, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hca : T.basis.coord (m + 1) x = a := by
    rw [← hcomb, Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
    have e1 : T.basis.coord (m + 1) (T.pts (m + 1)) = 1 := T.basis.coord_apply_eq (m + 1)
    have e2 : T.basis.coord (m + 1) (T.pts (m + 2)) = 0 :=
      T.basis.coord_apply_ne (by fin_cases m <;> decide)
    rw [e1, e2]; ring
  have hcb : T.basis.coord (m + 2) x = b := by
    rw [← hcomb, Convex.combo_affine_apply hab, smul_eq_mul, smul_eq_mul]
    have e1 : T.basis.coord (m + 2) (T.pts (m + 1)) = 0 :=
      T.basis.coord_apply_ne (by fin_cases m <;> decide)
    have e2 : T.basis.coord (m + 2) (T.pts (m + 2)) = 1 := T.basis.coord_apply_eq (m + 2)
    rw [e1, e2]; ring
  have hapos : 0 < a := by
    rw [← hca]; exact ho _ (by fin_cases m <;> decide)
  have hbpos : 0 < b := by
    rw [← hcb]; exact ho _ (by fin_cases m <;> decide)
  have habc : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
  constructor
  · by_contra hne
    have hlt : f (T.pts (m + 1)) < c := lt_of_le_of_ne hle1 hne
    have h1 : a * f (T.pts (m + 1)) < a * c := mul_lt_mul_of_pos_left hlt hapos
    have h2 : b * f (T.pts (m + 2)) ≤ b * c := mul_le_mul_of_nonneg_left hle2 hb
    linarith
  · by_contra hne
    have hlt : f (T.pts (m + 2)) < c := lt_of_le_of_ne hle2 hne
    have h1 : a * f (T.pts (m + 1)) ≤ a * c := mul_le_mul_of_nonneg_left hle1 ha
    have h2 : b * f (T.pts (m + 2)) < b * c := mul_lt_mul_of_pos_left hlt hbpos
    linarith

theorem Tri.edge_inward (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hle : ∀ y ∈ T.carrier, f y ≤ c) {x : Plane} {m : Fin 3}
    (hm : T.basis.coord m x = 0) (ho : ∀ j, j ≠ m → 0 < T.basis.coord j x)
    (hfx : f x = c) {v : Plane} (hv : f v < 0) :
    0 < cross (T.leftDir (m + 1)) v := by
  have hmem : ∀ i, T.pts i ∈ T.carrier := fun i => subset_convexHull ℝ _ ⟨i, rfl⟩
  obtain ⟨hP, hQ⟩ := T.edge_endpoints_on_line f c hm ho hfx
    (hle _ (hmem _)) (hle _ (hmem _))
  have hidx : (m + 1) + 1 = m + 2 := by fin_cases m <;> rfl
  have hfdir : f (T.leftDir (m + 1)) = 0 := by
    rcases T.leftDir_eq_or (m + 1) with h | h
    · rw [h, hidx, map_sub, hP, hQ, sub_self]
    · rw [h, hidx, map_neg, map_sub, hP, hQ, sub_self, neg_zero]
  have hker : ∀ w, f w = 0 → crossL (T.leftDir (m + 1)) w = 0 := by
    intro w hw
    have hn := rotVec_ne_zero hf
    have h1 : cross (rotVec f) (T.leftDir (m + 1)) = 0 := by
      rw [← rotVec_spec]; exact hfdir
    have h2 : cross (rotVec f) w = 0 := by rw [← rotVec_spec]; exact hw
    rw [crossL_apply]
    exact cross_eq_zero_of_common_ker hn h1 h2
  obtain ⟨c₀, hc₀⟩ := proportional_of_ker_le f (crossL (T.leftDir (m + 1))) hf hker
  obtain ⟨y₀, hy₀⟩ := T.interior_nonempty
  have hy₀pos := T.interior_coord_pos hy₀
  have hcpos : 0 < cross (T.leftDir (m + 1)) (y₀ - T.pts (m + 1)) :=
    T.interior_left_of_leftDir (m + 1) hy₀pos
  have hylt : f y₀ < c := T.interior_lt_of_le f c hf hle hy₀
  have hval : cross (T.leftDir (m + 1)) (y₀ - T.pts (m + 1)) = c₀ * (f y₀ - c) := by
    have h1 := hc₀ (y₀ - T.pts (m + 1))
    rw [crossL_apply] at h1
    rw [h1, map_sub, hP]
  have hc₀neg : c₀ < 0 := by
    by_contra hcon
    push_neg at hcon
    have h1 : 0 < c₀ * (f y₀ - c) := hval ▸ hcpos
    nlinarith
  have h2 := hc₀ v
  rw [crossL_apply] at h2
  rw [h2]
  exact mul_pos_of_neg_of_neg hc₀neg hv

theorem Dissection.no_second_tile_same_side {N : ℕ} (D : Dissection N)
    {i₁ i₂ : Fin N} (hne : i₁ ≠ i₂) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    (hle₁ : ∀ y ∈ (D.tile i₁).carrier, f y ≤ c) (hle₂ : ∀ y ∈ (D.tile i₂).carrier, f y ≤ c)
    {x : Plane} (hfx : f x = c) {m₁ m₂ : Fin 3}
    (hm₁ : (D.tile i₁).basis.coord m₁ x = 0)
    (ho₁ : ∀ j, j ≠ m₁ → 0 < (D.tile i₁).basis.coord j x)
    (hm₂ : (D.tile i₂).basis.coord m₂ x = 0)
    (ho₂ : ∀ j, j ≠ m₂ → 0 < (D.tile i₂).basis.coord j x) : False := by
  obtain ⟨w, hw⟩ : ∃ w, f w ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hf (LinearMap.ext fun z => by simpa using hc z)
  obtain ⟨v, hv⟩ : ∃ v, f v < 0 := by
    rcases lt_or_gt_of_ne hw with h' | h'
    · exact ⟨w, h'⟩
    · exact ⟨-w, by rw [map_neg]; linarith⟩
  exact D.cross_disjoint_of_onEdge hne hm₁ ho₁ hm₂ ho₂ v
    ⟨(D.tile i₁).edge_inward f c hf hle₁ hm₁ ho₁ hfx hv,
     (D.tile i₂).edge_inward f c hf hle₂ hm₂ ho₂ hfx hv⟩

theorem Dissection.two_edge_data_clash {N : ℕ} (D : Dissection N)
    (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0) {j₁ j₂ : Fin N} {k₁ k₂ : Fin 3}
    (hne : (j₁, k₁) ≠ (j₂, k₂))
    (hle₁ : ∀ y ∈ (D.tile j₁).carrier, f y ≤ c) (hle₂ : ∀ y ∈ (D.tile j₂).carrier, f y ≤ c)
    {x : Plane} (hfx : f x = c)
    (hz₁ : (D.tile j₁).basis.coord (k₁ + 2) x = 0)
    (hp₁ : ∀ j, j ≠ k₁ + 2 → 0 < (D.tile j₁).basis.coord j x)
    (hz₂ : (D.tile j₂).basis.coord (k₂ + 2) x = 0)
    (hp₂ : ∀ j, j ≠ k₂ + 2 → 0 < (D.tile j₂).basis.coord j x) : False := by
  by_cases hsame : j₁ = j₂
  · subst hsame
    have hk : k₁ ≠ k₂ := fun h => hne (by rw [h])
    have hk2 : k₁ + 2 ≠ k₂ + 2 := fun h => hk (add_right_cancel h)
    exact absurd hz₁ (ne_of_gt (hp₂ _ hk2))
  · exact D.no_second_tile_same_side hsame f c hf hle₁ hle₂ hfx hz₁ hp₁ hz₂ hp₂

theorem Dissection.sameside_edges_subsingleton {N : ℕ} (D : Dissection N)
    (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0)
    {e₁ e₂ : Fin N × Fin 3} (hne : e₁ ≠ e₂)
    (hle₁ : ∀ y ∈ (D.tile e₁.1).carrier, f y ≤ c)
    (hle₂ : ∀ y ∈ (D.tile e₂.1).carrier, f y ≤ c)
    (hE₁ : ∀ y ∈ (D.tile e₁.1).edge e₁.2, f y = c)
    (hE₂ : ∀ y ∈ (D.tile e₂.1).edge e₂.2, f y = c) :
    ((D.tile e₁.1).edge e₁.2 ∩ (D.tile e₂.1).edge e₂.2).Subsingleton := by
  intro p hp q hq
  by_contra hpq
  obtain ⟨hm1, hn1A, hn1B⟩ := mem_ne_ends_of_avg hpq hp.1 hq.1
  obtain ⟨hm2, hn2A, hn2B⟩ := mem_ne_ends_of_avg hpq hp.2 hq.2
  obtain ⟨hz₁, hp₁⟩ := (D.tile e₁.1).onEdge_param hm1 hn1A hn1B
  obtain ⟨hz₂, hp₂⟩ := (D.tile e₂.1).onEdge_param hm2 hn2A hn2B
  have hne' : (e₁.1, e₁.2) ≠ (e₂.1, e₂.2) := by simpa using hne
  exact D.two_edge_data_clash f c hf hne' hle₁ hle₂ (hE₁ _ hm1) hz₁ hp₁ hz₂ hp₂

theorem Dissection.chain_breakpoint_vertex {N : ℕ} (D : Dissection N)
    (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (hf : f ≠ 0) {e₁ e₂ : Fin N × Fin 3} (hne : e₁ ≠ e₂)
    (hle₁ : ∀ y ∈ (D.tile e₁.1).carrier, f y ≤ c)
    (hle₂ : ∀ y ∈ (D.tile e₂.1).carrier, f y ≤ c)
    (hE₁ : ∀ y ∈ (D.tile e₁.1).edge e₁.2, f y = c)
    (hE₂ : ∀ y ∈ (D.tile e₂.1).edge e₂.2, f y = c)
    {x : Plane} (hx₁ : x ∈ (D.tile e₁.1).edge e₁.2) (hx₂ : x ∈ (D.tile e₂.1).edge e₂.2) :
    (∃ v, x = (D.tile e₁.1).pts v) ∨ ∃ v, x = (D.tile e₂.1).pts v := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨hv₁, hv₂⟩ := hcon
  obtain ⟨hz₁, hp₁⟩ := (D.tile e₁.1).onEdge_param hx₁ (hv₁ _) (hv₁ _)
  obtain ⟨hz₂, hp₂⟩ := (D.tile e₂.1).onEdge_param hx₂ (hv₂ _) (hv₂ _)
  have hne' : (e₁.1, e₁.2) ≠ (e₂.1, e₂.2) := by simpa using hne
  exact D.two_edge_data_clash f c hf hne' hle₁ hle₂ (hE₁ _ hx₁) hz₁ hp₁ hz₂ hp₂

theorem sum_hausdorff_of_partition {ι : Type*} (part : Finset ι)
    (E : ι → Set Plane) (S : Set Plane) (F : Set Plane) (hF : F.Finite)
    (hmeas : ∀ e ∈ part, MeasurableSet (E e))
    (hdisj : ∀ e₁ ∈ part, ∀ e₂ ∈ part, e₁ ≠ e₂ → (E e₁ ∩ E e₂).Subsingleton)
    (hsub : ∀ e ∈ part, E e ⊆ S)
    (hcov : S \ F ⊆ ⋃ e ∈ part, E e) :
    ∑ e ∈ part, (MeasureTheory.Measure.hausdorffMeasure 1 : Measure Plane) (E e)
      = (MeasureTheory.Measure.hausdorffMeasure 1 : Measure Plane) S := by
  classical
  haveI : MeasureTheory.NullSingletonClass
      (MeasureTheory.Measure.hausdorffMeasure 1 : Measure Plane) :=
    MeasureTheory.Measure.noAtoms_hausdorff Plane (by norm_num)
  set μ := (MeasureTheory.Measure.hausdorffMeasure 1 : Measure Plane) with hμ
  have hadd := MeasureTheory.measure_biUnion_finset₀ (μ := μ) (s := part) (f := E)
    (fun e₁ h₁ e₂ h₂ hne => ((hdisj e₁ h₁ e₂ h₂ hne).finite.measure_zero μ))
    (fun e he => (hmeas e he).nullMeasurableSet)
  have hle1 : μ (⋃ e ∈ part, E e) ≤ μ S := measure_mono (Set.iUnion₂_subset hsub)
  have hFnull : μ F = 0 := hF.measure_zero μ
  have hle2 : μ S ≤ μ (⋃ e ∈ part, E e) := by
    calc μ S ≤ μ ((⋃ e ∈ part, E e) ∪ F) := by
          refine measure_mono fun x hx => ?_
          by_cases hxF : x ∈ F
          · exact Or.inr hxF
          · exact Or.inl (hcov ⟨hx, hxF⟩)
      _ ≤ μ (⋃ e ∈ part, E e) + μ F := measure_union_le _ _
      _ = μ (⋃ e ∈ part, E e) := by rw [hFnull, add_zero]
  rw [← hadd]
  exact le_antisymm hle1 hle2

theorem Dissection.side_partition {N : ℕ} (D : Dissection N) (i : Fin 3) :
    ∃ part : Finset (Fin N × Fin 3),
      ((⋃ e ∈ part, (D.tile e.1).edge e.2)
          = segment ℝ (D.target.pts i) (D.target.pts (i + 1)))
      ∧ (∀ e₁ ∈ part, ∀ e₂ ∈ part, e₁ ≠ e₂ →
          ((D.tile e₁.1).edge e₁.2 ∩ (D.tile e₂.1).edge e₂.2).Subsingleton)
      ∧ ∑ e ∈ part, edist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))
          = edist (D.target.pts i) (D.target.pts (i + 1)) := by
  classical
  obtain ⟨f, c, hf, hle, hi, hi1, hi2⟩ := exists_supporting D.target i
  obtain ⟨part, hpart⟩ := hasEdgeChains_edge D i
  have hS : {x ∈ D.target.carrier | f x = c}
      = segment ℝ (D.target.pts i) (D.target.pts (i + 1)) :=
    target_contact_side D.target f c hle hi hi1 hi2
  have hsub : ∀ e ∈ part, (D.tile e.1).edge e.2
      ⊆ segment ℝ (D.target.pts i) (D.target.pts (i + 1)) := by
    intro e he y hy
    rw [← hpart]
    exact Set.mem_iUnion₂.mpr ⟨e, he, hy⟩
  have hlineE : ∀ e ∈ part, ∀ y ∈ (D.tile e.1).edge e.2, f y = c := by
    intro e he y hy
    have h1 : y ∈ {x ∈ D.target.carrier | f x = c} := by
      rw [hS]; exact hsub e he hy
    exact h1.2
  have hleT : ∀ e : Fin N × Fin 3, ∀ y ∈ (D.tile e.1).carrier, f y ≤ c :=
    fun e y hy => hle y (tile_subset_target D e.1 hy)
  have hdisj : ∀ e₁ ∈ part, ∀ e₂ ∈ part, e₁ ≠ e₂ →
      ((D.tile e₁.1).edge e₁.2 ∩ (D.tile e₂.1).edge e₂.2).Subsingleton :=
    fun e₁ h₁ e₂ h₂ hne => D.sameside_edges_subsingleton f c hf hne
      (hleT e₁) (hleT e₂) (hlineE e₁ h₁) (hlineE e₂ h₂)
  refine ⟨part, hpart, hdisj, ?_⟩
  have hsum := sum_hausdorff_of_partition part (fun e => (D.tile e.1).edge e.2)
    (segment ℝ (D.target.pts i) (D.target.pts (i + 1))) ∅ Set.finite_empty
    (fun e _ => ((D.tile e.1).isClosed_edge e.2).measurableSet)
    hdisj hsub
    (by
      intro x hx
      rw [← hpart] at hx
      exact hx.1)
  calc ∑ e ∈ part, edist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))
      = ∑ e ∈ part,
          (MeasureTheory.Measure.hausdorffMeasure 1 : Measure Plane)
            ((D.tile e.1).edge e.2) := by
        refine Finset.sum_congr rfl fun e _ => ?_
        exact ((D.tile e.1).hausdorff_edge e.2).symm
    _ = (MeasureTheory.Measure.hausdorffMeasure 1 : Measure Plane)
          (segment ℝ (D.target.pts i) (D.target.pts (i + 1))) := hsum
    _ = edist (D.target.pts i) (D.target.pts (i + 1)) :=
        MeasureTheory.hausdorffMeasure_segment _ _

theorem Dissection.side_walk {N : ℕ} (D : Dissection N) (i : Fin 3) :
    ∃ part : Finset (Fin N × Fin 3),
      ((⋃ e ∈ part, (D.tile e.1).edge e.2)
          = segment ℝ (D.target.pts i) (D.target.pts (i + 1)))
      ∧ (∀ e₁ ∈ part, ∀ e₂ ∈ part, e₁ ≠ e₂ →
          ((D.tile e₁.1).edge e₁.2 ∩ (D.tile e₂.1).edge e₂.2).Subsingleton)
      ∧ ∑ e ∈ part, dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))
          = dist (D.target.pts i) (D.target.pts (i + 1)) := by
  obtain ⟨part, hcov, hdisj, hsum⟩ := D.side_partition i
  refine ⟨part, hcov, hdisj, ?_⟩
  have h1 : ENNReal.ofReal
        (∑ e ∈ part, dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)))
      = ENNReal.ofReal (dist (D.target.pts i) (D.target.pts (i + 1))) := by
    calc ENNReal.ofReal
          (∑ e ∈ part, dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)))
        = ∑ e ∈ part,
            ENNReal.ofReal (dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))) :=
          ENNReal.ofReal_sum_of_nonneg (fun e _ => dist_nonneg)
      _ = ∑ e ∈ part, edist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) :=
          Finset.sum_congr rfl fun e _ => (edist_dist _ _).symm
      _ = edist (D.target.pts i) (D.target.pts (i + 1)) := hsum
      _ = ENNReal.ofReal (dist (D.target.pts i) (D.target.pts (i + 1))) := edist_dist _ _
  exact (ENNReal.ofReal_eq_ofReal_iff
    (Finset.sum_nonneg fun e _ => dist_nonneg) dist_nonneg).mp h1

theorem sum_three_values {ι : Type*} (s : Finset ι) (len : ι → ℝ) (a b c : ℝ)
    (h : ∀ e ∈ s, len e = a ∨ len e = b ∨ len e = c) :
    ∃ P Q R : ℕ, ((P : ℝ) * a + (Q : ℝ) * b + (R : ℝ) * c = ∑ e ∈ s, len e)
      ∧ P + Q + R = s.card := by
  classical
  refine ⟨(s.filter fun e => len e = a).card,
          (s.filter fun e => ¬ len e = a ∧ len e = b).card,
          (s.filter fun e => ¬ len e = a ∧ ¬ len e = b).card, ?_, ?_⟩
  · have hsplit1 := Finset.sum_filter_add_sum_filter_not s (fun e => len e = a) len
    have hsplit2 := Finset.sum_filter_add_sum_filter_not
      (s.filter fun e => ¬ len e = a) (fun e => len e = b) len
    rw [Finset.filter_filter, Finset.filter_filter] at hsplit2
    have hA : ∑ e ∈ s.filter (fun e => len e = a), len e
        = ((s.filter fun e => len e = a).card : ℝ) * a := by
      rw [Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2),
        Finset.sum_const, nsmul_eq_mul]
    have hB : ∑ e ∈ s.filter (fun e => ¬ len e = a ∧ len e = b), len e
        = ((s.filter fun e => ¬ len e = a ∧ len e = b).card : ℝ) * b := by
      rw [Finset.sum_congr rfl (fun e he => (Finset.mem_filter.mp he).2.2),
        Finset.sum_const, nsmul_eq_mul]
    have hC : ∑ e ∈ s.filter (fun e => ¬ len e = a ∧ ¬ len e = b), len e
        = ((s.filter fun e => ¬ len e = a ∧ ¬ len e = b).card : ℝ) * c := by
      rw [Finset.sum_congr rfl (fun e he => ?_), Finset.sum_const, nsmul_eq_mul]
      have hmem := Finset.mem_filter.mp he
      rcases h e hmem.1 with h' | h' | h'
      · exact absurd h' hmem.2.1
      · exact absurd h' hmem.2.2
      · exact h'
    rw [hA] at hsplit1
    rw [hB, hC] at hsplit2
    linarith [hsplit1, hsplit2]
  · have h1 := Finset.card_filter_add_card_filter_not
      (s := s) (p := fun e => len e = a)
    have h2 := Finset.card_filter_add_card_filter_not
      (s := s.filter fun e => ¬ len e = a) (p := fun e => len e = b)
    rw [Finset.filter_filter, Finset.filter_filter] at h2
    omega

theorem Dissection.side_walk_abc {N : ℕ} (D : Dissection N) (i : Fin 3) (a b c : ℝ)
    (habc : ∀ (j : Fin N) (k : Fin 3),
      dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) = a
      ∨ dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) = b
      ∨ dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) = c) :
    ∃ P Q R : ℕ, (P : ℝ) * a + (Q : ℝ) * b + (R : ℝ) * c
      = dist (D.target.pts i) (D.target.pts (i + 1)) ∧ P + Q + R ≤ 3 * N := by
  classical
  obtain ⟨part, -, -, hsum⟩ := D.side_walk i
  obtain ⟨P, Q, R, hPQR, hcard⟩ := sum_three_values part
    (fun e => dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))) a b c
    (fun e _ => habc e.1 e.2)
  refine ⟨P, Q, R, by rw [hPQR, hsum], ?_⟩
  have hle : part.card ≤ Fintype.card (Fin N × Fin 3) := Finset.card_le_univ part
  simp only [Fintype.card_prod, Fintype.card_fin] at hle
  omega

theorem Dissection.side_walk_abc_nat {N : ℕ} (D : Dissection N) (i : Fin 3) (a b c L : ℕ)
    (habc : ∀ (j : Fin N) (k : Fin 3),
      dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) = (a : ℝ)
      ∨ dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) = (b : ℝ)
      ∨ dist ((D.tile j).pts k) ((D.tile j).pts (k + 1)) = (c : ℝ))
    (hL : dist (D.target.pts i) (D.target.pts (i + 1)) = (L : ℝ)) :
    ∃ P Q R : ℕ, P * a + Q * b + R * c = L ∧ P + Q + R ≤ 3 * N := by
  obtain ⟨P, Q, R, hPQR, hb⟩ := D.side_walk_abc i (a : ℝ) (b : ℝ) (c : ℝ) habc
  refine ⟨P, Q, R, ?_, hb⟩
  rw [hL] at hPQR
  exact_mod_cast hPQR

end Erdos634.Geometry
end PackMod_07_01

section PackMod_07_02
open Erdos634.Geometry

namespace Erdos634.ChordTraceReal

theorem Tri.le_iff_forall_vertices_le (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) :
    (∀ x ∈ T.carrier, f x ≤ c) ↔ ∀ i, f (T.pts i) ≤ c := by
  constructor
  · intro h i; exact h _ (subset_convexHull ℝ _ ⟨i, rfl⟩)
  · intro h x hx
    rw [Tri.carrier] at hx
    refine convexHull_min ?_ (convex_halfSpace_le f.isLinear c) hx
    rintro y ⟨i, rfl⟩; exact h i

theorem Tri.ge_iff_forall_vertices_ge (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) :
    (∀ x ∈ T.carrier, c ≤ f x) ↔ ∀ i, c ≤ f (T.pts i) := by
  constructor
  · intro h i; exact h _ (subset_convexHull ℝ _ ⟨i, rfl⟩)
  · intro h x hx
    rw [Tri.carrier] at hx
    refine convexHull_min ?_ (convex_halfSpace_ge f.isLinear c) hx
    rintro y ⟨i, rfl⟩; exact h i

theorem Tri.sign_trichotomy (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) :
    (∀ x ∈ T.carrier, f x ≤ c) ∨ (∀ x ∈ T.carrier, c ≤ f x)
      ∨ ((∃ i, f (T.pts i) < c) ∧ (∃ j, c < f (T.pts j))) := by
  by_cases hlo : ∀ i, f (T.pts i) ≤ c
  · exact Or.inl ((Tri.le_iff_forall_vertices_le T f c).mpr hlo)
  · by_cases hhi : ∀ i, c ≤ f (T.pts i)
    · exact Or.inr (Or.inl ((Tri.ge_iff_forall_vertices_ge T f c).mpr hhi))
    · push Not at hlo hhi
      exact Or.inr (Or.inr ⟨hhi, hlo⟩)

theorem Tri.convex_inter_hyperplane (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) :
    Convex ℝ (T.carrier ∩ {x | f x = c}) := by
  apply Convex.inter (convex_convexHull ℝ _)
  intro x hx y hy a b _ _ hab
  simp only [Set.mem_setOf_eq] at *
  rw [map_add, map_smul, map_smul, hx, hy, smul_eq_mul, smul_eq_mul]
  linear_combination c * hab

theorem Tri.isCompact_inter_hyperplane (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) :
    IsCompact (T.carrier ∩ {x | f x = c}) :=
  T.isCompact.inter_right (isClosed_eq (AffineMap.continuous_of_finiteDimensional f.toAffineMap) continuous_const)

theorem ker_finrank_one (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0) :
    Module.finrank ℝ (LinearMap.ker f) = 1 := by
  have hrange : Module.finrank ℝ (LinearMap.range f) = 1 := by
    have hsurj : Function.Surjective f := by
      obtain ⟨x, hx⟩ : ∃ x, f x ≠ 0 := by
        by_contra h; push Not at h; exact hf (LinearMap.ext fun z => by simp [h z])
      intro y
      exact ⟨(y / f x) • x, by simp [map_smul, smul_eq_mul]; field_simp⟩
    rw [LinearMap.range_eq_top.mpr hsurj]
    simp [Module.finrank_self]
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  have hplane : Module.finrank ℝ Plane = 2 := by simp
  omega

theorem isSegment_of_convex_inter_hyperplane
    {S : Set Plane} (hconv : Convex ℝ S) (hcpt : IsCompact S)
    (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ) (hSf : ∀ x ∈ S, f x = c) (x0 : Plane) (hx0 : x0 ∈ S) :
    ∃ p q, p ∈ S ∧ q ∈ S ∧ S = segment ℝ p q := by
  have hker1 := ker_finrank_one f hf
  have hpos : 0 < Module.finrank ℝ (LinearMap.ker f) := by omega
  obtain ⟨v0, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  set v : Plane := v0.1 with hvdef
  have hvne : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  have hspan : ∀ w : LinearMap.ker f, ∃ t : ℝ, t • v0 = w :=
    (finrank_eq_one_iff_of_nonzero' v0 hv0).mp hker1
  set φ : ℝ → Plane := fun t => x0 + t • v with hφdef
  set S' : Set ℝ := φ ⁻¹' S with hS'def
  have hconv' : Convex ℝ S' := by
    intro a ha b hb s t hs ht hst
    show x0 + (s • a + t • b) • v ∈ S
    have heq : x0 + (s • a + t • b) • v = s • (x0 + a • v) + t • (x0 + b • v) := by
      have hst1 : s + t = 1 := hst
      have hrw : s • (x0 + a • v) + t • (x0 + b • v)
          = (s + t) • x0 + (s • a + t • b) • v := by module
      rw [hrw, hst1, one_smul]
    rw [heq]
    exact hconv ha hb hs ht hst
  have hcont : Continuous φ := by fun_prop
  have hbdd : Bornology.IsBounded S' := by
    obtain ⟨R, hR⟩ := hcpt.isBounded.subset_closedBall 0
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℝ)]
    refine ⟨R / ‖v‖ + ‖x0‖ / ‖v‖, fun t ht => ?_⟩
    have hmemS : x0 + t • v ∈ S := ht
    have hball := hR hmemS
    simp only [Metric.mem_closedBall, dist_zero_right] at hball ⊢
    have htv : ‖t • v‖ ≤ ‖x0 + t • v‖ + ‖x0‖ := by
      have h1 := norm_add_le (x0 + t • v) (-x0)
      rw [show x0 + t • v + -x0 = t • v by abel, norm_neg] at h1
      exact h1
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hvne
    rw [norm_smul, Real.norm_eq_abs] at htv
    rw [Real.norm_eq_abs]
    have hsum : |t| * ‖v‖ ≤ R + ‖x0‖ := by linarith [htv, hball]
    rw [show R / ‖v‖ + ‖x0‖ / ‖v‖ = (R + ‖x0‖) / ‖v‖ from (add_div R ‖x0‖ ‖v‖).symm]
    exact (le_div_iff₀ hvpos).mpr hsum
  have hclosed : IsClosed S' := hcpt.isClosed.preimage hcont
  have hcpt' : IsCompact S' := Metric.isCompact_iff_isClosed_bounded.mpr ⟨hclosed, hbdd⟩
  have hne' : S'.Nonempty := ⟨0, by show x0 + (0 : ℝ) • v ∈ S; simpa using hx0⟩
  have hbdd_below : BddBelow S' := hcpt'.bddBelow
  have hbdd_above : BddAbove S' := hcpt'.bddAbove
  have hinf_mem : sInf S' ∈ S' := hcpt'.isClosed.csInf_mem hne' hbdd_below
  have hsup_mem : sSup S' ∈ S' := hcpt'.isClosed.csSup_mem hne' hbdd_above
  have hab : sInf S' ≤ sSup S' := csInf_le hbdd_below hsup_mem
  have hSicc : S' = Set.Icc (sInf S') (sSup S') := by
    apply Set.Subset.antisymm
    · intro x hx; exact ⟨csInf_le hbdd_below hx, le_csSup hbdd_above hx⟩
    · intro x hx
      obtain ⟨hx1, hx2⟩ := hx
      have hseg := hconv'.segment_subset hinf_mem hsup_mem
      rw [segment_eq_Icc hab] at hseg
      exact hseg ⟨hx1, hx2⟩
  refine ⟨φ (sInf S'), φ (sSup S'), hinf_mem, hsup_mem, ?_⟩
  have hSimg : S = φ '' S' := by
    apply Set.Subset.antisymm
    · intro y hy
      have hfy : f y = c := hSf y hy
      have hfx0 : f x0 = c := hSf x0 hx0
      have hmemker : y - x0 ∈ LinearMap.ker f := by
        simp only [LinearMap.mem_ker, map_sub, hfy, hfx0, sub_self]
      obtain ⟨t, ht⟩ := hspan ⟨y - x0, hmemker⟩
      have hty : y - x0 = t • v := congrArg Subtype.val ht |>.symm
      refine ⟨t, ?_, ?_⟩
      · show φ t ∈ S; show x0 + t • v ∈ S; rw [← hty]; simpa using hy
      · show φ t = y; show x0 + t • v = y; rw [← hty]; abel
    · rintro y ⟨t, ht, rfl⟩; exact ht
  rw [hSimg]
  ext y
  simp only [Set.mem_image, segment]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht1 : sInf S' ≤ t := (hSicc ▸ ht : t ∈ Set.Icc (sInf S') (sSup S')).1
    have ht2 : t ≤ sSup S' := (hSicc ▸ ht : t ∈ Set.Icc (sInf S') (sSup S')).2
    by_cases heq : sInf S' = sSup S'
    · refine ⟨1, 0, by norm_num, le_refl _, by norm_num, ?_⟩
      have htis : t = sInf S' := le_antisymm (heq ▸ ht2) ht1
      simp only [hφdef]
      rw [htis]; module
    · have hlt : sInf S' < sSup S' := lt_of_le_of_ne hab heq
      have hne : sSup S' - sInf S' ≠ 0 := by linarith
      refine ⟨(sSup S' - t) / (sSup S' - sInf S'), (t - sInf S') / (sSup S' - sInf S'), ?_, ?_, ?_, ?_⟩
      · apply div_nonneg <;> linarith
      · apply div_nonneg <;> linarith
      · field_simp; ring
      · simp only [hφdef]
        have hcoef : (sSup S' - t) / (sSup S' - sInf S') * sInf S'
            + (t - sInf S') / (sSup S' - sInf S') * sSup S' = t := by
          field_simp; ring
        have hsum : (sSup S' - t) / (sSup S' - sInf S') + (t - sInf S') / (sSup S' - sInf S') = 1 := by
          field_simp; ring
        have hgoal : ((sSup S' - t) / (sSup S' - sInf S')) • (x0 + sInf S' • v)
              + ((t - sInf S') / (sSup S' - sInf S')) • (x0 + sSup S' • v)
            = (((sSup S' - t) / (sSup S' - sInf S')) + ((t - sInf S') / (sSup S' - sInf S'))) • x0
              + (((sSup S' - t) / (sSup S' - sInf S')) * sInf S'
                + ((t - sInf S') / (sSup S' - sInf S')) * sSup S') • v := by
          module
        rw [hgoal, hsum, hcoef, one_smul]
  · rintro ⟨a, b, ha, hb, hab1, hy⟩
    have hlow : a * sInf S' + b * sInf S' = sInf S' := by rw [← add_mul, hab1, one_mul]
    have hhigh : a * sSup S' + b * sSup S' = sSup S' := by rw [← add_mul, hab1, one_mul]
    refine ⟨a * sInf S' + b * sSup S', ?_, ?_⟩
    · apply hSicc.symm ▸ (Set.mem_Icc.mpr ⟨?_, ?_⟩)
      · linarith [mul_le_mul_of_nonneg_left hab hb]
      · linarith [mul_le_mul_of_nonneg_left hab ha]
    · simp only [hφdef]
      rw [← hy]
      have hgoal : a • (x0 + sInf S' • v) + b • (x0 + sSup S' • v)
          = (a + b) • x0 + (a * sInf S' + b * sSup S') • v := by module
      rw [hgoal, hab1, one_smul]

theorem Tri.straddle_no_edge_on_line (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ)
    (hlo : ∃ i, f (T.pts i) < c) (hhi : ∃ j, c < f (T.pts j)) (k : Fin 3) :
    f (T.pts (k + 1)) ≠ c ∨ f (T.pts (k + 2)) ≠ c := by
  by_contra h
  push Not at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨i, hi⟩ := hlo
  obtain ⟨j, hj⟩ := hhi
  have hcases : ∀ k m : Fin 3, m = k ∨ m = k + 1 ∨ m = k + 2 := by decide
  have hcases' := hcases k
  rcases lt_trichotomy (f (T.pts k)) c with hk | hk | hk
  · have hall : ∀ m, f (T.pts m) ≤ c := by
      intro m; rcases hcases' m with rfl | rfl | rfl
      · exact hk.le
      · exact h1.le
      · exact h2.le
    exact absurd (hall j) (not_le.mpr hj)
  · have hall : ∀ m, f (T.pts m) ≤ c := by
      intro m; rcases hcases' m with rfl | rfl | rfl
      · exact hk.le
      · exact h1.le
      · exact h2.le
    exact absurd (hall j) (not_le.mpr hj)
  · have hall : ∀ m, c ≤ f (T.pts m) := by
      intro m; rcases hcases' m with rfl | rfl | rfl
      · exact hk.le
      · exact h1.ge
      · exact h2.ge
    exact absurd (hall i) (not_le.mpr hi)

theorem Tri.mem_interior_of_pos (T : Tri) {x : Plane} (hpos : ∀ i, 0 < T.basis.coord i x) :
    x ∈ interior T.carrier := by
  obtain ⟨r, hr, hsub⟩ := T.ball_subset_of_pos hpos
  have hxball : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have hballopen : IsOpen (Metric.ball x r) := Metric.isOpen_ball
  exact interior_mono hsub (hballopen.interior_eq.symm ▸ hxball)

theorem eq_of_mem_line_of_agree {g : Plane →ᵃ[ℝ] ℝ} (hg : g.linear ≠ 0)
    {x y z : Plane} (hxy : x ≠ y) (hgx : g x = g y) (hgz : g z = g x)
    {f : Plane →ᵃ[ℝ] ℝ} (hfx : f x = f y) : f z = f x := by
  have hker1 := ChordTraceReal.ker_finrank_one g.linear hg
  have hpos : 0 < Module.finrank ℝ (LinearMap.ker g.linear) := by omega
  obtain ⟨v0, hv0⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  set v : Plane := v0.1 with hvdef
  have hspan : ∀ w : LinearMap.ker g.linear, ∃ t : ℝ, t • v0 = w :=
    (finrank_eq_one_iff_of_nonzero' v0 hv0).mp hker1
  have hyxker : y -ᵥ x ∈ LinearMap.ker g.linear := by
    show g.linear (y -ᵥ x) = 0
    rw [AffineMap.linearMap_vsub]
    simp [hgx]
  have hzxker : z -ᵥ x ∈ LinearMap.ker g.linear := by
    show g.linear (z -ᵥ x) = 0
    rw [AffineMap.linearMap_vsub]
    simp [hgz]
  obtain ⟨ty, hty⟩ := hspan ⟨y -ᵥ x, hyxker⟩
  obtain ⟨tz, htz⟩ := hspan ⟨z -ᵥ x, hzxker⟩
  have hty' : y -ᵥ x = ty • v := congrArg Subtype.val hty |>.symm
  have htz' : z -ᵥ x = tz • v := congrArg Subtype.val htz |>.symm
  have htyne : ty ≠ 0 := by
    intro h; apply hxy
    have : y -ᵥ x = 0 := by rw [hty', h, zero_smul]
    exact (vsub_eq_zero_iff_eq.mp this).symm ▸ rfl
  have hz_eq : z = AffineMap.lineMap x y (tz / ty) := by
    rw [AffineMap.lineMap_apply]
    have : (tz / ty) • (y -ᵥ x) = z -ᵥ x := by
      rw [hty', htz', smul_smul]
      congr 1
      field_simp
    rw [this]
    exact (vsub_vadd z x).symm
  rw [hz_eq, f.apply_lineMap, hfx]
  simp

theorem Tri.straddle_midpoint_interior (T : Tri) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ)
    (hlo : ∃ i, f (T.pts i) < c) (hhi : ∃ j, c < f (T.pts j))
    {x y : Plane} (hx : x ∈ T.carrier) (hfx : f x = c) (hy : y ∈ T.carrier) (hfy : f y = c)
    (hxy : x ≠ y) :
    midpoint ℝ x y ∈ interior T.carrier := by
  apply Tri.mem_interior_of_pos T
  intro k
  have hxk : 0 ≤ T.basis.coord k x := by
    have h := hx; rw [T.carrier_eq_nonneg_coord] at h; exact h k
  have hyk : 0 ≤ T.basis.coord k y := by
    have h := hy; rw [T.carrier_eq_nonneg_coord] at h; exact h k
  have havg : (T.basis.coord k) (midpoint ℝ x y)
      = midpoint ℝ (T.basis.coord k x) (T.basis.coord k y) := AffineMap.map_midpoint _ x y
  rw [havg]
  rcases eq_or_lt_of_le hxk with hxk0 | hxk0
  · rcases eq_or_lt_of_le hyk with hyk0 | hyk0
    · exfalso
      have hfline : (T.basis.coord k : Plane →ᵃ[ℝ] ℝ).linear ≠ 0 := T.coord_linear_ne_zero k
      have hgx : (T.basis.coord k) x = (T.basis.coord k) y := by rw [← hxk0, ← hyk0]
      have hffx : f.toAffineMap x = f.toAffineMap y := hfx.trans hfy.symm
      have h1 := Tri.straddle_no_edge_on_line T f c hlo hhi k
      have hk1ne : (k : Fin 3) ≠ k + 1 := by fin_cases k <;> decide
      have hk2ne : (k : Fin 3) ≠ k + 2 := by fin_cases k <;> decide
      have hpts : ∀ m : Fin 3, T.pts m = (T.basis : Fin 3 → Plane) m := fun _ => rfl
      have hz1 : (T.basis.coord k) (T.pts (k + 1)) = (T.basis.coord k) x := by
        rw [hpts, ← hxk0]
        exact T.basis.coord_apply_ne hk1ne
      have hz2 : (T.basis.coord k) (T.pts (k + 2)) = (T.basis.coord k) x := by
        rw [hpts, ← hxk0]
        exact T.basis.coord_apply_ne hk2ne
      have hres1 : f.toAffineMap (T.pts (k + 1)) = f.toAffineMap x :=
        eq_of_mem_line_of_agree hfline hxy hgx hz1 (f := f.toAffineMap) hffx
      have hres2 : f.toAffineMap (T.pts (k + 2)) = f.toAffineMap x :=
        eq_of_mem_line_of_agree hfline hxy hgx hz2 (f := f.toAffineMap) hffx
      simp only [LinearMap.coe_toAffineMap] at hres1 hres2
      rw [hfx] at hres1 hres2
      rcases h1 with h | h
      · exact h hres1
      · exact h hres2
    · rw [midpoint_eq_smul_add, smul_eq_mul]
      have hsum : 0 < T.basis.coord k x + T.basis.coord k y := by linarith
      have h2 : (0:ℝ) < ⅟(2:ℝ) := by norm_num
      exact mul_pos h2 hsum
  · rw [midpoint_eq_smul_add, smul_eq_mul]
    have hsum : 0 < T.basis.coord k x + T.basis.coord k y := by linarith
    have h2 : (0:ℝ) < ⅟(2:ℝ) := by norm_num
    exact mul_pos h2 hsum

theorem trace_disjoint_of_straddle {N : ℕ} (D : Erdos634.Geometry.Dissection N)
    (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) {i j : Fin N} (hij : i ≠ j)
    (hloj : ∃ a, f ((D.tile j).pts a) < c) (hhij : ∃ b, c < f ((D.tile j).pts b)) :
    (((D.tile i).carrier ∩ {x | f x = c}) ∩ ((D.tile j).carrier ∩ {x | f x = c})).Subsingleton := by
  intro x hx y hy
  by_contra hxy
  have hxi : x ∈ (D.tile i).carrier := hx.1.1
  have hyi : y ∈ (D.tile i).carrier := hy.1.1
  have hxj : x ∈ (D.tile j).carrier := hx.2.1
  have hfxj : f x = c := hx.2.2
  have hyj : y ∈ (D.tile j).carrier := hy.2.1
  have hfyj : f y = c := hy.2.2
  set m := midpoint ℝ x y with hmdef
  have hmj : m ∈ interior (D.tile j).carrier :=
    Tri.straddle_midpoint_interior (D.tile j) f c hloj hhij hxj hfxj hyj hfyj hxy
  have hiconv : Convex ℝ (D.tile i).carrier := convex_convexHull ℝ _
  have hmi : m ∈ (D.tile i).carrier := hiconv.midpoint_mem hxi hyi
  obtain ⟨z0, hz0⟩ := (D.tile i).interior_nonempty
  obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.mp isOpen_interior m hmj
  have hcont : Continuous (fun a : ℝ => a • z0 + (1 - a) • m) := by fun_prop
  have hdcont : Continuous (fun a : ℝ => dist (a • z0 + (1 - a) • m) m) := by fun_prop
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp
    (isOpen_lt hdcont continuous_const) 0
    (by simp only [Set.mem_setOf_eq, zero_smul, sub_zero, one_smul, zero_add, dist_self]; exact hε)
  set a : ℝ := δ / 2 ⊓ (1/2 : ℝ) with hadef
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 := by
    have : a ≤ (1/2:ℝ) := min_le_right _ _
    linarith
  have hqi : a • z0 + (1 - a) • m ∈ interior (D.tile i).carrier :=
    hiconv.combo_interior_self_mem_interior hz0 hmi ha0 (by linarith) (by ring)
  have hqdist : dist (a • z0 + (1 - a) • m) m < ε := by
    have hmem : a ∈ Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ha0]
      calc a ≤ δ / 2 := min_le_left _ _
        _ < δ := by linarith
    exact hδsub hmem
  have hqj : a • z0 + (1 - a) • m ∈ interior (D.tile j).carrier :=
    hεsub (Metric.mem_ball.mpr hqdist)
  exact (D.interiors_disjoint hij).le_bot ⟨hqi, hqj⟩

end Erdos634.ChordTraceReal
end PackMod_07_02

section PackMod_07_03
open scoped BigOperators Topology ComplexConjugate Real
open Complex HurwitzZeta Filter

namespace Erdos634.LemmaSB1H

noncomputable def c (m : ℕ) (s : ℝ) : ℝ := ((m : ℝ) ^ s)⁻¹

theorem c_zero {s : ℝ} (hs : s ≠ 0) : c 0 s = 0 := by
  simp [c, Real.zero_rpow hs]

theorem c_one (s : ℝ) : c 1 s = 1 := by simp [c]

theorem c_diff_bound (n : ℕ) {s : ℝ} (h1 : 1 ≤ s) (h2 : s ≤ 2) :
    0 ≤ c (n + 1) s - c (n + 2) s ∧ c (n + 1) s - c (n + 2) s ≤ 2 / ((n : ℝ) + 1) ^ 2 := by
  set m : ℝ := (n : ℝ) + 1 with hm
  have hm1 : 1 ≤ m := by rw [hm]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hm0 : 0 < m := by linarith
  have hcast1 : ((n + 1 : ℕ) : ℝ) = m := by push_cast; ring
  have hcast2 : ((n + 2 : ℕ) : ℝ) = m + 1 := by push_cast; ring
  unfold c
  rw [hcast1, hcast2]
  set q : ℝ := m / (m + 1) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := by rw [hq, div_le_one (by linarith)]; linarith
  have hsplit : ((m + 1) ^ s)⁻¹ = (m ^ s)⁻¹ * q ^ s := by
    rw [hq, Real.div_rpow hm0.le (by linarith)]
    have : (0 : ℝ) < (m + 1) ^ s := Real.rpow_pos_of_pos (by linarith) s
    have : (0 : ℝ) < m ^ s := Real.rpow_pos_of_pos hm0 s
    field_simp
  rw [hsplit]
  have hms : m ≤ m ^ s := by
    calc m = m ^ (1 : ℝ) := (Real.rpow_one m).symm
      _ ≤ m ^ s := Real.rpow_le_rpow_of_exponent_le hm1 h1
  have hinv : (m ^ s)⁻¹ ≤ m⁻¹ := inv_anti₀ hm0 hms
  have hinv0 : 0 ≤ (m ^ s)⁻¹ := inv_nonneg.mpr (Real.rpow_pos_of_pos hm0 s).le
  have hqs1 : q ^ s ≤ 1 := Real.rpow_le_one hq0.le hq1 (by linarith)
  have hqs2 : q ^ (2 : ℝ) ≤ q ^ s := Real.rpow_le_rpow_of_exponent_ge hq0 hq1 h2
  rw [Real.rpow_two] at hqs2
  constructor
  · nlinarith
  · have e1 : (m ^ s)⁻¹ - (m ^ s)⁻¹ * q ^ s = (m ^ s)⁻¹ * (1 - q ^ s) := by ring
    rw [e1]
    have hb : 1 - q ^ s ≤ 1 - q ^ 2 := by linarith
    have hb0 : 0 ≤ 1 - q ^ s := by linarith
    calc (m ^ s)⁻¹ * (1 - q ^ s) ≤ m⁻¹ * (1 - q ^ 2) :=
          mul_le_mul hinv hb hb0 (inv_nonneg.mpr hm0.le)
      _ ≤ 2 / m ^ 2 := by
          rw [hq]
          have : m + 1 ≠ 0 := by linarith
          rw [div_pow, one_sub_div (by positivity), inv_mul_eq_div, div_div,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith

noncomputable def F (w : ℂ) : ℂ := ∑' n : ℕ, w ^ (n + 2) / (((n : ℂ) + 1) * ((n : ℂ) + 2))

theorem hasSum_F {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ => w ^ (n + 2) / (((n : ℂ) + 1) * ((n : ℂ) + 2)))
      ((1 - w) * log (1 - w) + w) := by
  have h1 := hasSum_taylorSeries_neg_log hw
  have h2 : HasSum (fun n : ℕ => w ^ (n + 1) / ((n : ℂ) + 1)) (-log (1 - w)) := by
    have := (hasSum_nat_add_iff' 1).mpr h1
    simpa using this
  have h3 : HasSum (fun n : ℕ => w ^ (n + 2) / ((n : ℂ) + 2)) (-log (1 - w) - w) := by
    have := (hasSum_nat_add_iff' 1).mpr h2
    convert this using 2 with n
    · push_cast; ring_nf
    · simp
  have h4 := (h2.mul_left w).sub h3
  convert h4 using 1
  · funext n
    have a1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have a2 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
    field_simp
    ring
  · ring

theorem norm_F_term_le {w : ℂ} (hw : ‖w‖ ≤ 1) (n : ℕ) :
    ‖w ^ (n + 2) / (((n : ℂ) + 1) * ((n : ℂ) + 2))‖ ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
  rw [norm_div, norm_pow, norm_mul]
  have e1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by exact_mod_cast Complex.norm_natCast (n + 1)
  have e2 : ‖(n : ℂ) + 2‖ = (n : ℝ) + 2 := by exact_mod_cast Complex.norm_natCast (n + 2)
  rw [e1, e2]
  have hp : ‖w‖ ^ (n + 2) ≤ 1 := pow_le_one₀ (norm_nonneg _) hw
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_nonneg (norm_nonneg w) (n + 2)]

theorem summable_bound : Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  simpa using this

theorem continuousOn_F : ContinuousOn F (Metric.closedBall 0 1) := by
  refine continuousOn_tsum (u := fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) (fun n => ?_) summable_bound
    (fun n w hw => norm_F_term_le (by simpa using hw) n)
  exact ((continuous_pow _).div_const _).continuousOn

theorem slit_of {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) : 0 < (1 - z).re := by
  rw [sub_re, one_re, sub_pos]
  by_contra h
  push_neg at h
  have hre : z.re ≤ 1 := (Complex.re_le_norm z).trans hz.le
  have hre1 : z.re = 1 := le_antisymm hre h
  have hsq := Complex.sq_norm z
  rw [hz, Complex.normSq_apply, hre1] at hsq
  have him : z.im = 0 := by nlinarith
  exact hz1 (Complex.ext (by simp [hre1]) (by simp [him]))

theorem F_boundary {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) :
    F z = (1 - z) * log (1 - z) + z := by
  have hslit : 1 - z ∈ slitPlane := Or.inl (slit_of hz hz1)
  
  have hpath : Tendsto (fun r : ℝ => (r : ℂ) * z) (𝓝[<] 1) (𝓝 z) := by
    have : Tendsto (fun r : ℝ => (r : ℂ) * z) (𝓝 1) (𝓝 ((1 : ℝ) * z)) :=
      ((continuous_ofReal.mul continuous_const).tendsto 1)
    simpa using this.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 := by
    have : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
    filter_upwards [this] with r hr using hr
  have hnorm : ∀ r : ℝ, 0 < r → r < 1 → ‖(r : ℂ) * z‖ < 1 := fun r h0 h1 => by
    rw [norm_mul, hz, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]; exact h1
  
  have hF1 : Tendsto (fun r : ℝ => F ((r : ℂ) * z)) (𝓝[<] 1) (𝓝 (F z)) := by
    have hcw : ContinuousWithinAt F (Metric.closedBall 0 1) z :=
      continuousOn_F z (by simp [hz])
    refine hcw.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hpath, ?_⟩)
    filter_upwards [hev] with r hr
    simpa using (hnorm r hr.1 hr.2).le
  
  have hG : ContinuousAt (fun w : ℂ => (1 - w) * log (1 - w) + w) z := by
    have hlog : ContinuousAt (fun w : ℂ => log (1 - w)) z :=
      (continuousAt_clog hslit).comp (continuous_const.sub continuous_id).continuousAt
    exact ((continuous_const.sub continuous_id).continuousAt.mul hlog).add continuousAt_id
  have hF2 : Tendsto (fun r : ℝ => F ((r : ℂ) * z)) (𝓝[<] 1)
      (𝓝 ((1 - z) * log (1 - z) + z)) := by
    refine (hG.tendsto.comp hpath).congr' ?_
    filter_upwards [hev] with r hr
    exact ((hasSum_F (hnorm r hr.1 hr.2)).tsum_eq).symm
  exact tendsto_nhds_unique hF1 hF2

noncomputable def D (z : ℂ) (s : ℝ) : ℂ :=
  ∑' n : ℕ, z ^ (n + 2) * ((c (n + 1) s - c (n + 2) s : ℝ) : ℂ)

theorem D_one (z : ℂ) : D z 1 = F z := by
  unfold D F
  congr 1; funext n
  simp only [c, Real.rpow_one]
  have a1 : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have a2 : (n : ℂ) + 2 ≠ 0 := by exact_mod_cast (by omega : n + 2 ≠ 0)
  push_cast
  field_simp
  ring

theorem D_tendsto {z : ℂ} (hz : ‖z‖ = 1) : Tendsto (D z) (𝓝[>] 1) (𝓝 (D z 1)) := by
  unfold D
  have hbound : Summable (fun n : ℕ => 2 / ((n : ℝ) + 1) ^ 2) := by
    have := summable_bound.mul_left 2
    simpa [div_eq_mul_inv] using this
  refine tendsto_tsum_of_dominated_convergence hbound (fun n => ?_) ?_
  · 
    have hc : ∀ m : ℕ, 0 < m → Continuous (fun s : ℝ => c m s) := fun m hm => by
      unfold c
      refine Continuous.inv₀ (Real.continuous_const_rpow (by positivity)) fun s => ?_
      exact (Real.rpow_pos_of_pos (by exact_mod_cast hm) s).ne'
    have : Continuous (fun s : ℝ => z ^ (n + 2) * ((c (n + 1) s - c (n + 2) s : ℝ) : ℂ)) :=
      continuous_const.mul (continuous_ofReal.comp ((hc _ (by omega)).sub (hc _ (by omega))))
    exact (this.tendsto 1).mono_left nhdsWithin_le_nhds
  · have : Set.Ioo (1 : ℝ) 2 ∈ 𝓝[>] (1 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [this] with s hs n
    obtain ⟨b0, b1⟩ := c_diff_bound n hs.1.le hs.2.le
    rw [norm_mul, norm_pow, hz, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg b0]
    exact b1

theorem hasSum_expZeta_c (y : ℝ) {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ => cexp (2 * π * I * y) ^ n * (c n s : ℂ)) (expZeta y s) := by
  have h := hasSum_expZeta_of_one_lt_re y (s := (s : ℂ)) (by simpa using hs)
  convert h using 1
  funext n
  rw [← Complex.exp_nat_mul, c, ofReal_inv, ← div_eq_mul_inv]
  congr 1
  · ring_nf
  · rw [ofReal_cpow (Nat.cast_nonneg n)]; simp

theorem expZeta_eq_D (y : ℝ) {s : ℝ} (hs : 1 < s) (hz1 : cexp (2 * π * I * y) ≠ 1) :
    expZeta y s = (D (cexp (2 * π * I * y)) s - cexp (2 * π * I * y)) /
      (cexp (2 * π * I * y) - 1) := by
  set z := cexp (2 * π * I * y) with hzdef
  set S := expZeta y s
  have h0 := hasSum_expZeta_c y hs
  rw [← hzdef] at h0
  have hs0 : s ≠ 0 := by linarith
  have hA : HasSum (fun n : ℕ => z ^ (n + 1) * (c (n + 1) s : ℂ)) S := by
    have := (hasSum_nat_add_iff' 1).mpr h0
    simpa [c_zero hs0] using this
  have hB : HasSum (fun n : ℕ => z ^ (n + 2) * (c (n + 2) s : ℂ)) (S - z) := by
    have := (hasSum_nat_add_iff' 1).mpr hA
    simpa [c_one] using this
  have hC : HasSum (fun n : ℕ => z ^ (n + 2) * ((c (n + 1) s - c (n + 2) s : ℝ) : ℂ))
      (z * S - (S - z)) := by
    have := (hA.mul_left z).sub hB
    convert this using 1
    funext n; push_cast; ring
  have hD : D z s = z * S - (S - z) := hC.tsum_eq
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  rw [hD]; field_simp; ring

theorem expZeta_one (y : ℝ) (hy : (y : UnitAddCircle) ≠ 0) (hz1 : cexp (2 * π * I * y) ≠ 1) :
    expZeta y 1 = -log (1 - cexp (2 * π * I * y)) := by
  set z := cexp (2 * π * I * y) with hzdef
  have hz : ‖z‖ = 1 := by
    rw [hzdef, show 2 * π * I * y = ((2 * π * y : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hcont : Tendsto (fun s : ℝ => expZeta y s) (𝓝[>] 1) (𝓝 (expZeta y 1)) := by
    have hc := (differentiableAt_expZeta (y : UnitAddCircle) 1 (Or.inr hy)).continuousAt
    have : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝 1) (𝓝 (1 : ℂ)) := by
      simpa using (continuous_ofReal.tendsto (1 : ℝ))
    exact (hc.tendsto.comp this).mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun s : ℝ => expZeta y s) (𝓝[>] 1) (𝓝 ((D z 1 - z) / (z - 1))) := by
    refine (((D_tendsto hz).sub_const z).div_const (z - 1)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (expZeta_eq_D y hs hz1).symm
  rw [tendsto_nhds_unique hcont hlim, D_one, F_boundary hz hz1]
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  field_simp
  ring

theorem not_int_facts {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    ((x : UnitAddCircle) ≠ 0) ∧ (((-x : ℝ) : UnitAddCircle) ≠ 0) ∧
      cexp (2 * π * I * x) ≠ 1 ∧ cexp (2 * π * I * ((-x : ℝ) : ℂ)) ≠ 1 := by
  have hint : ∀ n : ℤ, (n : ℝ) ≠ x := fun n hn => by
    have a : (0 : ℝ) < n := hn ▸ h0
    have b : (n : ℝ) < 1 := hn ▸ h1
    have a' : 0 < n := by exact_mod_cast a
    have b' : n < 1 := by exact_mod_cast b
    omega
  have hcirc : ∀ t : ℝ, (∀ n : ℤ, (n : ℝ) ≠ t) → (t : UnitAddCircle) ≠ 0 := fun t ht h => by
    rw [AddCircle.coe_eq_zero_iff] at h
    obtain ⟨n, hn⟩ := h
    exact ht n (by simpa using hn)
  have hexp : ∀ t : ℝ, (∀ n : ℤ, (n : ℝ) ≠ t) → cexp (2 * π * I * t) ≠ 1 := fun t ht h => by
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨n, hn⟩ := h
    have hπ : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
    have : (t : ℂ) = n := by
      have := hn; rw [show (n : ℂ) * (2 * π * I) = 2 * π * I * n by ring] at this
      exact mul_left_cancel₀ hπ this
    exact ht n (by exact_mod_cast this.symm)
  have hint' : ∀ n : ℤ, (n : ℝ) ≠ -x := fun n hn => hint (-n) (by push_cast; linarith)
  exact ⟨hcirc x hint, hcirc (-x) hint', hexp x hint, hexp (-x) hint'⟩

theorem arg_one_sub_exp {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    arg (1 - cexp (2 * π * I * x)) = π * x - π / 2 := by
  set θ : ℝ := π * x - π / 2
  have hsin : 0 < Real.sin (π * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have key : 1 - cexp (2 * π * I * x) =
      ((2 * Real.sin (π * x) : ℝ) : ℂ) * (cos θ + sin θ * I) := by
    have hz : cexp (2 * π * I * x) = ((Real.cos (2 * π * x) : ℝ) : ℂ) +
        ((Real.sin (2 * π * x) : ℝ) : ℂ) * I := by
      rw [show 2 * π * I * x = ((2 * π * x : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
        ← ofReal_cos, ← ofReal_sin]
    have hθ : cos (θ : ℂ) + sin (θ : ℂ) * I = ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * I := by
      rw [ofReal_cos, ofReal_sin]
    have hc : Real.cos θ = Real.sin (π * x) := by simp [θ, Real.cos_sub_pi_div_two]
    have hs : Real.sin θ = -Real.cos (π * x) := by simp [θ, Real.sin_sub_pi_div_two]
    have hc2 : Real.cos (2 * π * x) = 1 - 2 * Real.sin (π * x) ^ 2 := by
      rw [show 2 * π * x = 2 * (π * x) by ring, Real.cos_two_mul, Real.cos_sq']; ring
    have hs2 : Real.sin (2 * π * x) = 2 * Real.sin (π * x) * Real.cos (π * x) := by
      rw [show 2 * π * x = 2 * (π * x) by ring, Real.sin_two_mul]
    rw [hz, hθ, hc, hs, hc2, hs2]
    apply Complex.ext <;>
      simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, sub_re, one_re, add_im, mul_im,
        sub_im, one_im] <;> ring
  rw [key, arg_real_mul _ (by positivity)]
  apply arg_cos_add_sin_mul_I
  constructor <;> simp only [θ] <;>
    nlinarith [Real.pi_pos, mul_pos Real.pi_pos h0, mul_lt_mul_of_pos_left h1 Real.pi_pos]

theorem hurwitzOddZero : Erdos634.LemmaSB1.HurwitzOddZero := by
  intro x h0 h1
  obtain ⟨hx0, hmx0, hz1, hw1⟩ := not_int_facts h0 h1
  
  have hfe := hurwitzZetaOdd_one_sub (x : UnitAddCircle) (s := 1) (fun n h => by
    have := congrArg re h
    simp at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  rw [sub_self, cpow_neg_one, Complex.Gamma_one, mul_one, mul_div_assoc,
    show (π : ℂ) * (1 / 2) = π / 2 by ring, Complex.sin_pi_div_two, mul_one] at hfe
  rw [hfe]
  
  rw [sinZeta_eq, ← AddCircle.coe_neg, expZeta_one x hx0 hz1, expZeta_one (-x) hmx0 hw1]
  set z := cexp (2 * π * I * x) with hzdef
  have hw : cexp (2 * π * I * ((-x : ℝ) : ℂ)) = conj z := by
    rw [hzdef, ← Complex.exp_conj]; congr 1
    simp only [map_mul, map_ofNat, conj_ofReal, conj_I, ofReal_neg]; ring
  rw [hw, show (1 : ℂ) - conj z = conj (1 - z) by simp]
  have hz : ‖z‖ = 1 := by
    rw [hzdef, show 2 * π * I * x = ((2 * π * x : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hre := slit_of hz hz1
  have hargpi : (1 - z).arg ≠ π := fun h => by
    have := (Complex.arg_eq_pi_iff.mp h).1; linarith
  rw [log_conj _ hargpi]
  set L := log (1 - z)
  have him : L.im = π * x - π / 2 := by rw [log_im]; exact arg_one_sub_exp h0 h1
  have hL : L = L.re + L.im * I := (Complex.re_add_im L).symm
  have hcL : conj L = L.re - L.im * I := by
    apply Complex.ext <;> simp
  rw [hcL, hL, him]
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  push_cast
  ring_nf
  simp
  ring

theorem B1 {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hp : χ.IsPrimitive) (ho : χ.Odd) :
    ∑ j : ZMod N, χ j * ((Erdos634.LemmaS.saw ((j.val : ℚ) / N) : ℚ) : ℂ) ≠ 0 :=
  Erdos634.LemmaSB1.B1_of_hurwitzOddZero hurwitzOddZero hp ho

theorem B1_witness_mod3 : ∃ χ : DirichletCharacter ℂ 3,
    ∑ j : ZMod 3, χ j * ((Erdos634.LemmaS.saw ((j.val : ℚ) / 3) : ℚ) : ℂ) ≠ 0 := by
  obtain ⟨χ, hp, ho⟩ := Erdos634.LemmaSB1.exists_odd_primitive_mod3
  exact ⟨χ, by simpa using B1 hp ho⟩

end Erdos634.LemmaSB1H
end PackMod_07_03

section PackMod_07_04
namespace Erdos634.Subdivision

open Erdos634.Geometry

variable (A B C : Plane)

noncomputable def P (i j : ℕ) : Plane := A + (i : ℝ) • (B - A) + (j : ℝ) • (C - A)

theorem P_succ_left (i j : ℕ) : P A B C (i + 1) j = P A B C i j + (B - A) := by
  simp only [P]; push_cast; module

theorem P_succ_right (i j : ℕ) : P A B C i (j + 1) = P A B C i j + (C - A) := by
  simp only [P]; push_cast; module

theorem up_sides (i j : ℕ) :
    dist (P A B C i j) (P A B C (i + 1) j) = dist A B ∧
    dist (P A B C i j) (P A B C i (j + 1)) = dist A C ∧
    dist (P A B C (i + 1) j) (P A B C i (j + 1)) = dist B C := by
  refine ⟨?_, ?_, ?_⟩
  · rw [P_succ_left, dist_eq_norm, dist_eq_norm]
    congr 1
    abel_nf
  · rw [P_succ_right, dist_eq_norm, dist_eq_norm]
    congr 1
    abel_nf
  · rw [P_succ_left, P_succ_right, dist_eq_norm, dist_eq_norm]
    congr 1
    abel_nf

theorem down_sides (i j : ℕ) :
    dist (P A B C (i + 1) j) (P A B C i (j + 1)) = dist B C ∧
    dist (P A B C i (j + 1)) (P A B C (i + 1) (j + 1)) = dist A B ∧
    dist (P A B C (i + 1) j) (P A B C (i + 1) (j + 1)) = dist A C := by
  refine ⟨(up_sides A B C i j).2.2, ?_, ?_⟩
  · rw [P_succ_left, dist_eq_norm, dist_eq_norm]
    congr 1
    abel_nf
  · rw [P_succ_right, dist_eq_norm, dist_eq_norm]
    congr 1
    abel_nf

theorem combo_mem (p q r : Plane) (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) :
    a • p + b • q + c • r ∈ convexHull ℝ ({p, q, r} : Set Plane) := by
  set S : Set Plane := {p, q, r} with hS
  have hcv := convex_convexHull ℝ S
  have hp : p ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [hS])
  have hq : q ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [hS])
  have hr : r ∈ convexHull ℝ S := subset_convexHull ℝ S (by simp [hS])
  rcases eq_or_lt_of_le (show (0:ℝ) ≤ b + c by linarith) with h1 | h1
  · have hb0 : b = 0 := by linarith
    have hc0 : c = 0 := by linarith
    have ha1 : a = 1 := by linarith
    simpa [ha1, hb0, hc0] using hp
  · have hmid : (b/(b+c)) • q + (c/(b+c)) • r ∈ convexHull ℝ S :=
      hcv hq hr (by positivity) (by positivity) (by field_simp)
    have hfin := hcv hp hmid ha (le_of_lt h1) (by linarith : a + (b + c) = 1)
    have heq : a • p + (b + c) • ((b/(b+c)) • q + (c/(b+c)) • r) = a • p + b • q + c • r := by
      rw [smul_add, smul_smul, smul_smul]
      rw [show (b + c) * (b/(b+c)) = b by field_simp, show (b + c) * (c/(b+c)) = c by field_simp]
      abel
    rwa [heq] at hfin

theorem P_succ_both (i j : ℕ) :
    P A B C (i + 1) (j + 1) = P A B C i j + (B - A) + (C - A) := by
  simp only [P]; push_cast; module

theorem mem_up (i j : ℕ) (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1) :
    P A B C i j + u • (B - A) + v • (C - A)
      ∈ convexHull ℝ ({P A B C i j, P A B C (i + 1) j, P A B C i (j + 1)} : Set Plane) := by
  have hpt : P A B C i j + u • (B - A) + v • (C - A)
      = (1 - u - v) • P A B C i j + u • P A B C (i + 1) j + v • P A B C i (j + 1) := by
    rw [P_succ_left, P_succ_right]; module
  rw [hpt]
  exact combo_mem _ _ _ (1 - u - v) u v (by linarith) hu hv (by ring)

theorem mem_down (i j : ℕ) (u v : ℝ) (hu1 : u ≤ 1) (hv1 : v ≤ 1) (huv : 1 ≤ u + v) :
    P A B C i j + u • (B - A) + v • (C - A)
      ∈ convexHull ℝ
        ({P A B C (i + 1) (j + 1), P A B C (i + 1) j, P A B C i (j + 1)} : Set Plane) := by
  have hpt : P A B C i j + u • (B - A) + v • (C - A)
      = (u + v - 1) • P A B C (i + 1) (j + 1) + (1 - v) • P A B C (i + 1) j
        + (1 - u) • P A B C i (j + 1) := by
    rw [P_succ_both, P_succ_left, P_succ_right]; module
  rw [hpt]
  exact combo_mem _ _ _ (u + v - 1) (1 - v) (1 - u) (by linarith) (by linarith) (by linarith)
    (by ring)

theorem cell_index (k : ℕ) (hk : 1 ≤ k) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hst : s + t ≤ (k : ℝ)) :
    ∃ i j : ℕ, i + j + 1 ≤ k ∧ (i : ℝ) ≤ s ∧ s ≤ (i : ℝ) + 1 ∧ (j : ℝ) ≤ t ∧ t ≤ (j : ℝ) + 1 := by
  classical
  set i₀ := ⌊s⌋₊ with hi₀
  set j₀ := ⌊t⌋₊ with hj₀
  have hi₀s : (i₀ : ℝ) ≤ s := Nat.floor_le hs
  have hj₀t : (j₀ : ℝ) ≤ t := Nat.floor_le ht
  have hsi₀ : s < (i₀ : ℝ) + 1 := Nat.lt_floor_add_one s
  have htj₀ : t < (j₀ : ℝ) + 1 := Nat.lt_floor_add_one t
  rcases Nat.lt_or_ge k (i₀ + j₀ + 1) with hgt | hle
  · 
    have hsum : (i₀ : ℝ) + (j₀ : ℝ) ≤ s + t := by linarith
    have hk' : (k : ℝ) ≤ (i₀ : ℝ) + (j₀ : ℝ) := by
      have : k ≤ i₀ + j₀ := by omega
      exact_mod_cast this
    have hseq : s = (i₀ : ℝ) := by linarith
    have hteq : t = (j₀ : ℝ) := by linarith
    have hij : i₀ + j₀ = k := by
      have h1 : (i₀ : ℝ) + (j₀ : ℝ) = (k : ℝ) := by linarith
      exact_mod_cast h1
    rcases Nat.eq_zero_or_pos i₀ with hi0 | hi0
    · refine ⟨0, j₀ - 1, ?_, ?_, ?_, ?_, ?_⟩
      · omega
      · simpa using hs
      · rw [hseq, hi0]; norm_num
      · have : ((j₀ - 1 : ℕ) : ℝ) = (j₀ : ℝ) - 1 := by
          have : 1 ≤ j₀ := by omega
          push_cast [Nat.cast_sub this]; ring
        rw [this, hteq]; linarith
      · have : ((j₀ - 1 : ℕ) : ℝ) = (j₀ : ℝ) - 1 := by
          have : 1 ≤ j₀ := by omega
          push_cast [Nat.cast_sub this]; ring
        rw [this, hteq]; linarith
    · refine ⟨i₀ - 1, j₀, ?_, ?_, ?_, ?_, ?_⟩
      · omega
      · have : ((i₀ - 1 : ℕ) : ℝ) = (i₀ : ℝ) - 1 := by
          push_cast [Nat.cast_sub hi0]; ring
        rw [this, hseq]; linarith
      · have : ((i₀ - 1 : ℕ) : ℝ) = (i₀ : ℝ) - 1 := by
          push_cast [Nat.cast_sub hi0]; ring
        rw [this, hseq]; linarith
      · rw [hteq]
      · rw [hteq]; linarith

  · exact ⟨i₀, j₀, hle, hi₀s, le_of_lt hsi₀, hj₀t, le_of_lt htj₀⟩

def openUp (i j : ℕ) (s t : ℝ) : Prop :=
  (i : ℝ) < s ∧ (j : ℝ) < t ∧ (s - i) + (t - j) < 1

def openDown (i j : ℕ) (s t : ℝ) : Prop :=
  s < (i : ℝ) + 1 ∧ t < (j : ℝ) + 1 ∧ 1 < (s - i) + (t - j)

theorem up_pins_i (i j : ℕ) (s t : ℝ) (h : openUp i j s t) : (i : ℝ) < s ∧ s < (i : ℝ) + 1 :=
  ⟨h.1, by have := h.2.1; have := h.2.2; have hj : (0:ℝ) ≤ t - j := by linarith
           linarith⟩

theorem down_pins_i (i j : ℕ) (s t : ℝ) (h : openDown i j s t) :
    (i : ℝ) < s ∧ s < (i : ℝ) + 1 := by
  refine ⟨?_, h.1⟩
  have h2 := h.2.1
  have h3 := h.2.2
  have : t - (j : ℝ) < 1 := by linarith
  linarith

theorem cells_disjoint_i (i i' j j' : ℕ) (s t : ℝ)
    (h : ((i : ℝ) < s ∧ s < (i : ℝ) + 1)) (h' : ((i' : ℝ) < s ∧ s < (i' : ℝ) + 1)) : i = i' := by
  by_contra hne
  rcases Nat.lt_or_ge i i' with hlt | hge
  · have : (i : ℝ) + 1 ≤ (i' : ℝ) := by exact_mod_cast hlt
    linarith [h.2, h'.1]
  · have hlt' : i' < i := by omega
    have : (i' : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hlt'
    linarith [h'.2, h.1]

theorem up_pins_j (i j : ℕ) (s t : ℝ) (h : openUp i j s t) : (j : ℝ) < t ∧ t < (j : ℝ) + 1 :=
  ⟨h.2.1, by have := h.1; have := h.2.2; have hi : (0:ℝ) ≤ s - i := by linarith
             linarith⟩

theorem down_pins_j (i j : ℕ) (s t : ℝ) (h : openDown i j s t) :
    (j : ℝ) < t ∧ t < (j : ℝ) + 1 := by
  refine ⟨?_, h.2.1⟩
  have h2 := h.1
  have h3 := h.2.2
  have : s - (i : ℝ) < 1 := by linarith
  linarith

theorem cells_disjoint_j (i i' j j' : ℕ) (s t : ℝ)
    (h : ((j : ℝ) < t ∧ t < (j : ℝ) + 1)) (h' : ((j' : ℝ) < t ∧ t < (j' : ℝ) + 1)) : j = j' := by
  by_contra hne
  rcases Nat.lt_or_ge j j' with hlt | hge
  · have : (j : ℝ) + 1 ≤ (j' : ℝ) := by exact_mod_cast hlt
    linarith [h.2, h'.1]
  · have hlt' : j' < j := by omega
    have : (j' : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hlt'
    linarith [h'.2, h.1]

theorem cell_pinned (i i' j j' : ℕ) (s t : ℝ)
    (hi : ((i : ℝ) < s ∧ s < (i : ℝ) + 1)) (hi' : ((i' : ℝ) < s ∧ s < (i' : ℝ) + 1))
    (hj : ((j : ℝ) < t ∧ t < (j : ℝ) + 1)) (hj' : ((j' : ℝ) < t ∧ t < (j' : ℝ) + 1)) :
    i = i' ∧ j = j' :=
  ⟨cells_disjoint_i i i' j j' s t hi hi', cells_disjoint_j i i' j j' s t hj hj'⟩

theorem up_down_disjoint (i j : ℕ) (s t : ℝ) (hu : openUp i j s t) (hd : openDown i j s t) :
    False := by
  have h1 := hu.2.2
  have h2 := hd.2.2
  linarith

theorem bary_expand (T : Tri) (x : Plane) :
    x = (T.basis.coord 0 x) • T.pts 0 + (T.basis.coord 1 x) • T.pts 1
      + (T.basis.coord 2 x) • T.pts 2 := by
  have h := T.basis.affineCombination_coord_eq_self (k := ℝ) x
  rw [Finset.affineCombination_eq_linear_combination] at h
  · have hba : ∀ i, T.basis i = T.pts i := fun _ => rfl
    rw [Fin.sum_univ_three] at h; simpa [hba] using h.symm
  · exact T.basis.sum_coord_apply_eq_one x

theorem lattice_coords (T : Tri) (x : Plane) :
    x = T.pts 0 + (T.basis.coord 1 x) • (T.pts 1 - T.pts 0)
      + (T.basis.coord 2 x) • (T.pts 2 - T.pts 0) := by
  have hb := bary_expand T x
  have hsum : T.basis.coord 0 x + T.basis.coord 1 x + T.basis.coord 2 x = 1 := by
    have := T.basis.sum_coord_apply_eq_one (k := ℝ) x
    rwa [Fin.sum_univ_three] at this
  have h0 : T.basis.coord 0 x = 1 - T.basis.coord 1 x - T.basis.coord 2 x := by linarith
  conv_lhs => rw [hb, h0]
  rw [smul_sub, smul_sub, sub_smul, sub_smul, one_smul]
  abel

theorem P_coords (T : Tri) (i j : ℕ) :
    P (T.pts 0) (T.pts 1) (T.pts 2) i j
      = T.pts 0 + (i : ℝ) • (T.pts 1 - T.pts 0) + (j : ℝ) • (T.pts 2 - T.pts 0) := rfl

theorem up_count (k : ℕ) : (∑ i ∈ Finset.range k, (k - i)) * 2 = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.succ_sub_succ, Nat.sub_zero]
    ring_nf
    ring_nf at ih
    omega

theorem down_shift (k : ℕ) :
    (∑ i ∈ Finset.range k, (k - i - 1)) + k = ∑ i ∈ Finset.range k, (k - i) := by
  have h : ∀ i ∈ Finset.range k, (k - i - 1) + 1 = k - i := by
    intro i hi
    have : i < k := Finset.mem_range.mp hi
    omega
  calc (∑ i ∈ Finset.range k, (k - i - 1)) + k
      = ∑ i ∈ Finset.range k, ((k - i - 1) + 1) := by
        rw [Finset.sum_add_distrib]; simp
    _ = ∑ i ∈ Finset.range k, (k - i) := Finset.sum_congr rfl h

theorem total_count (k : ℕ) :
    ((∑ i ∈ Finset.range k, (k - i)) + (∑ i ∈ Finset.range k, (k - i - 1))) = k * k := by
  have h1 := up_count k
  have h2 := down_shift k
  have hkk : k * (k + 1) = k * k + k := by ring
  rw [hkk] at h1
  omega

noncomputable def cellUp (hindep : AffineIndependent ℝ ![A, B, C]) (i j : ℕ) : Tri where
  pts := ![P A B C i j, P A B C (i + 1) j, P A B C i (j + 1)]
  indep := by
    have heq : (![P A B C i j, P A B C (i + 1) j, P A B C i (j + 1)] : Fin 3 → Plane)
        = (P A B C i j - A) +ᵥ (![A, B, C] : Fin 3 → Plane) := by
      funext x
      fin_cases x <;> simp [P_succ_left, P_succ_right] <;> abel
    rw [heq]
    exact hindep.vadd

theorem cellUp_pts0 (hindep : AffineIndependent ℝ ![A, B, C]) (i j : ℕ) :
    (cellUp A B C hindep i j).pts 0 = P A B C i j := rfl

theorem cellUp_pts1 (hindep : AffineIndependent ℝ ![A, B, C]) (i j : ℕ) :
    (cellUp A B C hindep i j).pts 1 = P A B C (i + 1) j := rfl

theorem cellUp_pts2 (hindep : AffineIndependent ℝ ![A, B, C]) (i j : ℕ) :
    (cellUp A B C hindep i j).pts 2 = P A B C i (j + 1) := rfl

noncomputable def reflMap (v : Plane) : Plane →ᵃ[ℝ] Plane :=
  AffineMap.mk' (fun x => v - x) (-LinearMap.id) 0 (by intro p'; simp; abel)

theorem reflMap_apply (v x : Plane) : reflMap v x = v - x := by
  rw [reflMap, AffineMap.coe_mk']

theorem reflMap_injective (v : Plane) : Function.Injective (reflMap v) := by
  intro a b hab
  rw [reflMap, AffineMap.coe_mk'] at hab
  have h3 : v - (v - a) = v - (v - b) := congrArg (fun t => v - t) hab
  rwa [sub_sub_cancel, sub_sub_cancel] at h3

theorem affineIndependent_reflect {X Y Z : Plane} (hindep : AffineIndependent ℝ ![X, Y, Z])
    (v : Plane) : AffineIndependent ℝ ![v - X, v - Y, v - Z] := by
  have hh := hindep.map' (reflMap v) (reflMap_injective v)
  have heq : ((reflMap v) ∘ ![X, Y, Z] : Fin 3 → Plane) = ![v - X, v - Y, v - Z] := by
    funext x
    fin_cases x <;> simp [reflMap_apply]
  rwa [heq] at hh

set_option maxHeartbeats 800000 in

noncomputable def cellDown (hindep : AffineIndependent ℝ ![A, B, C]) (i j : ℕ) : Tri where
  pts := ![P A B C (i + 1) j, P A B C i (j + 1), P A B C (i + 1) (j + 1)]
  indep := by
    set v : Plane := P A B C (i + 1) (j + 1) + A with hv
    have heq : (![P A B C (i + 1) j, P A B C i (j + 1), P A B C (i + 1) (j + 1)] : Fin 3 → Plane)
        = ![v - C, v - B, v - A] := by
      funext x
      fin_cases x <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons] <;> simp only [P, hv] <;> push_cast <;> module
    rw [heq]
    exact affineIndependent_reflect hindep.reverse_of_three v

theorem cellDown_pts0 (hindep : AffineIndependent ℝ ![A, B, C]) (i j : ℕ) :
    (cellDown A B C hindep i j).pts 0 = P A B C (i + 1) j := rfl

theorem cellDown_pts1 (hindep : AffineIndependent ℝ ![A, B, C]) (i j : ℕ) :
    (cellDown A B C hindep i j).pts 1 = P A B C i (j + 1) := rfl

theorem cellDown_pts2 (hindep : AffineIndependent ℝ ![A, B, C]) (i j : ℕ) :
    (cellDown A B C hindep i j).pts 2 = P A B C (i + 1) (j + 1) := rfl

end Erdos634.Subdivision
end PackMod_07_04

section PackMod_07_05
open scoped BigOperators

namespace Erdos634.LemmaKStar

open Erdos634.LemmaS

variable (n : ℕ) (a : Fin 3 → ℕ) (f : Fin 3 → Fin 3 → ℕ)

def yv (k : ℤ) (i : Fin 3) : ℚ := Int.fract (((k * (a i : ℤ) : ℤ) : ℚ) / n)

def sT (k : ℤ) : ℚ := ∑ i, yv n a k i

def uu (j : Fin 3) : ℕ := ∑ i, f j i * a i

def xv (k : ℤ) (j : Fin 3) : ℚ := Int.fract (((k * (uu a f j : ℤ) : ℤ) : ℚ) / n)

def sABC (k : ℤ) : ℚ := ∑ j, xv n a f k j

def xp (k : ℤ) (i : Fin 3) : ℚ := if sT n a k = 1 then yv n a k i else 1 - yv n a k i

def xpu (k : ℤ) (j : Fin 3) : ℚ := if sT n a k = 1 then xv n a f k j else 1 - xv n a f k j

def K1 (k : ℤ) : Prop := sT n a k = sABC n a f k

def K2 (k : ℤ) : Prop := ∀ j, ∑ i, (f j i : ℚ) * xp n a k i = xpu n a f k j

def FF (i : Fin 3) : ℕ := ∑ j, f j i

def KStar : Prop :=
  ∀ k : ℤ, Int.gcd k n = 1 → sT n a k = 1 → ∑ i, (FF f i : ℚ) * yv n a k i = 1

def dv (i : Fin 3) : ℚ := (FF f i : ℚ) - 1

def δ : ℚ := ∑ i, dv f i

def ev (i : Fin 3) : ℚ := dv f i - δ f

variable {n a f}

theorem a_lt (hsum : ∑ i, a i = n) (ha : ∀ i, 1 ≤ a i) (i : Fin 3) : a i < n := by
  have h0 := ha 0; have h1 := ha 1; have h2 := ha 2
  rw [Fin.sum_univ_three] at hsum
  fin_cases i <;> simp <;> omega

theorem yv_ne (hsum : ∑ i, a i = n) (ha : ∀ i, 1 ≤ a i) {k : ℤ} (hk : Int.gcd k n = 1)
    (i : Fin 3) : yv n a k i ≠ 0 := by
  intro h
  unfold yv at h
  have hn : (0 : ℚ) < n := by
    have := a_lt hsum ha i; exact_mod_cast (show 0 < n by omega)
  set x : ℚ := (((k * (a i : ℤ) : ℤ) : ℚ) / n)
  have hx : x = ⌊x⌋ := by have := Int.floor_add_fract x; rw [h] at this; linarith
  have hq : ((k * (a i : ℤ) : ℤ) : ℚ) = ((⌊x⌋ * (n : ℤ) : ℤ) : ℚ) := by
    have hxn : ((k * (a i : ℤ) : ℤ) : ℚ) = x * n := by simp only [x]; field_simp
    rw [hxn]; push_cast; rw [← hx]
  have hz : k * (a i : ℤ) = ⌊x⌋ * (n : ℤ) := by exact_mod_cast hq
  have hdvd : (n : ℤ) ∣ (a i : ℤ) * k := ⟨⌊x⌋, by rw [mul_comm, hz, mul_comm]⟩
  have hcop : IsCoprime (n : ℤ) k := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hk
  have := Int.le_of_dvd (by have := ha i; omega) (hcop.dvd_of_dvd_mul_right hdvd)
  have := a_lt hsum ha i
  omega

theorem sum_raw (hsum : ∑ i, a i = n) (hn : 0 < n) (k : ℤ) :
    ∑ i, (((k * (a i : ℤ) : ℤ) : ℚ) / n) = k := by
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hs : ((a 0 : ℚ) + a 1 + a 2) = n := by
    rw [Fin.sum_univ_three] at hsum; exact_mod_cast hsum
  rw [Fin.sum_univ_three]; push_cast
  field_simp
  rw [hs]

theorem sT_int (hsum : ∑ i, a i = n) (hn : 0 < n) (k : ℤ) : ∃ z : ℤ, sT n a k = z := by
  refine ⟨k - ∑ i, ⌊(((k * (a i : ℤ) : ℤ) : ℚ) / n)⌋, ?_⟩
  unfold sT yv
  simp only [← Int.self_sub_floor, Finset.sum_sub_distrib, sum_raw hsum hn]
  push_cast; ring

theorem sT_12 (hsum : ∑ i, a i = n) (ha : ∀ i, 1 ≤ a i) {k : ℤ} (hk : Int.gcd k n = 1) :
    sT n a k = 1 ∨ sT n a k = 2 := by
  have hn : 0 < n := by have := a_lt hsum ha 0; omega
  obtain ⟨z, hz⟩ := sT_int hsum hn k
  have hpos : ∀ i, 0 < yv n a k i := fun i =>
    lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm (yv_ne hsum ha hk i))
  have hlt : ∀ i, yv n a k i < 1 := fun i => Int.fract_lt_one _
  have h1 : (0 : ℚ) < z := by
    rw [← hz]; unfold sT; rw [Fin.sum_univ_three]; linarith [hpos 0, hpos 1, hpos 2]
  have h2 : (z : ℚ) < 3 := by
    rw [← hz]; unfold sT; rw [Fin.sum_univ_three]; linarith [hlt 0, hlt 1, hlt 2]
  have h1' : 0 < z := by exact_mod_cast h1
  have h2' : z < 3 := by exact_mod_cast h2
  rw [hz]
  rcases (show z = 1 ∨ z = 2 by omega) with h | h <;> simp [h]

theorem gcd_neg' {k : ℤ} (hk : Int.gcd k n = 1) : Int.gcd (-k) n = 1 := by
  rwa [Int.neg_gcd]

theorem fract_neg_raw (m : ℤ) : (((-m : ℤ) : ℚ) / n) = -(((m : ℤ) : ℚ) / n) := by
  push_cast; ring

theorem yv_neg (hsum : ∑ i, a i = n) (ha : ∀ i, 1 ≤ a i) {k : ℤ} (hk : Int.gcd k n = 1)
    (i : Fin 3) : yv n a (-k) i = 1 - yv n a k i := by
  have := yv_ne hsum ha hk i
  unfold yv at this ⊢
  rw [neg_mul, fract_neg_raw, Int.fract_neg this]

theorem sT_neg (hsum : ∑ i, a i = n) (ha : ∀ i, 1 ≤ a i) {k : ℤ} (hk : Int.gcd k n = 1) :
    sT n a (-k) = 3 - sT n a k := by
  unfold sT; simp only [yv_neg hsum ha hk, Fin.sum_univ_three]; ring

def fy (n : ℕ) (a : Fin 3 → ℕ) (f : Fin 3 → Fin 3 → ℕ) (k : ℤ) (j : Fin 3) : ℚ :=
  ∑ i, (f j i : ℚ) * yv n a k i

theorem FF_dot (k : ℤ) : ∑ i, (FF f i : ℚ) * yv n a k i = ∑ j, fy n a f k j := by
  unfold FF fy; push_cast
  simp only [Finset.sum_mul]; rw [Finset.sum_comm]

theorem fy_pos (hsum : ∑ i, a i = n) (ha : ∀ i, 1 ≤ a i) (hf : ∀ j, f j ≠ 0) {k : ℤ}
    (hk : Int.gcd k n = 1) (j : Fin 3) : 0 < fy n a f k j := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (hf j)
  have hy : ∀ i, 0 < yv n a k i := fun i =>
    lt_of_le_of_ne (Int.fract_nonneg _) (Ne.symm (yv_ne hsum ha hk i))
  apply Finset.sum_pos' (fun i _ => mul_nonneg (by positivity) (hy i).le)
  exact ⟨i, Finset.mem_univ _, mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hi) (hy i)⟩

theorem fy_int (hn : 0 < n) (k : ℤ) (j : Fin 3) :
    ∃ z : ℤ, (((k * (uu a f j : ℤ) : ℤ) : ℚ) / n) - fy n a f k j = z := by
  refine ⟨∑ i, (f j i : ℤ) * ⌊(((k * (a i : ℤ) : ℤ) : ℚ) / n)⌋, ?_⟩
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold fy yv uu
  simp only [← Int.self_sub_floor]
  push_cast
  simp only [Fin.sum_univ_three]
  field_simp; ring

theorem xv_eq_fy (hsum : ∑ i, a i = n) (ha : ∀ i, 1 ≤ a i) (hf : ∀ j, f j ≠ 0) {k : ℤ}
    (hk : Int.gcd k n = 1) (hF1 : ∑ j, fy n a f k j = 1) (j : Fin 3) :
    xv n a f k j = fy n a f k j := by
  have hn : 0 < n := by have := a_lt hsum ha 0; omega
  have hp := fy_pos hsum ha hf hk
  have hlt : fy n a f k j < 1 := by
    rw [Fin.sum_univ_three] at hF1
    fin_cases j <;> simp <;> linarith [hp 0, hp 1, hp 2]
  obtain ⟨z, hz⟩ := fy_int (f := f) hn k j
  unfold xv
  rw [Int.fract_eq_iff]
  exact ⟨(hp j).le, hlt, z, hz⟩

theorem part1 (hsum : ∑ i, a i = n) (ha : ∀ i, 1 ≤ a i) (hf : ∀ j, f j ≠ 0) :
    (∀ k : ℤ, Int.gcd k n = 1 → K1 n a f k ∧ K2 n a f k) ↔ KStar n a f := by
  constructor
  · intro h k hk hs
    obtain ⟨h1, h2⟩ := h k hk
    rw [FF_dot]
    have : ∀ j, fy n a f k j = xv n a f k j := by
      intro j; have := h2 j; unfold xp xpu at this; simp only [hs, if_true] at this; exact this
    simp only [this]
    unfold K1 at h1; unfold sABC at h1; rw [← h1, hs]
  · intro hK k hk
    rcases sT_12 hsum ha hk with hs | hs
    · have hF1 : ∑ j, fy n a f k j = 1 := by rw [← FF_dot]; exact hK k hk hs
      have hx := xv_eq_fy hsum ha hf hk hF1
      refine ⟨?_, ?_⟩
      · unfold K1 sABC; simp only [hx]; rw [hF1, hs]
      · intro j; unfold xp xpu; simp only [hs, if_true]; exact (hx j).symm
    · have hk' := gcd_neg' hk
      have hs' : sT n a (-k) = 1 := by rw [sT_neg hsum ha hk, hs]; norm_num
      have hF1 : ∑ j, fy n a f (-k) j = 1 := by rw [← FF_dot]; exact hK (-k) hk' hs'
      have hx := xv_eq_fy hsum ha hf hk' hF1
      have hp := fy_pos hsum ha hf hk'
      
      have hneg : ∀ j, xv n a f (-k) j = 1 - xv n a f k j := by
        intro j
        have hne : xv n a f (-k) j ≠ 0 := by rw [hx j]; exact (hp j).ne'
        unfold xv at hne ⊢
        rw [neg_mul, fract_neg_raw] at hne ⊢
        rw [Int.fract_neg (fun h0 => hne (Int.fract_neg_eq_zero.mpr h0))]
      have hne1 : sT n a k ≠ 1 := by rw [hs]; norm_num
      refine ⟨?_, ?_⟩
      · unfold K1 sABC
        have : ∀ j, xv n a f k j = 1 - fy n a f (-k) j := by
          intro j; rw [← hx j, hneg j]; ring
        simp only [this, Fin.sum_univ_three] at hF1 ⊢
        rw [hs]; linarith
      · intro j
        unfold xp xpu; simp only [hne1, if_false]
        have e1 : ∑ i, (f j i : ℚ) * (1 - yv n a k i) = fy n a f (-k) j := by
          unfold fy; simp only [yv_neg hsum ha hk]
        rw [e1, ← hx j, hneg j]

theorem G_eq (hsum : ∑ i, a i = n) (ha : ∀ i, 1 ≤ a i) {k : ℤ} (hk : Int.gcd k n = 1) :
    ∑ i, saw (((k * (a i : ℤ) : ℤ) : ℚ) / n) * ev f i
      = ∑ i, (FF f i : ℚ) * yv n a k i - sT n a k - δ f * (sT n a k - 1) := by
  have hsaw : ∀ i, saw (((k * (a i : ℤ) : ℤ) : ℚ) / n) = yv n a k i - 1 / 2 := by
    intro i; unfold saw; rw [if_neg (show Int.fract ((((k * (a i : ℤ) : ℤ) : ℚ) / n)) ≠ 0 from yv_ne hsum ha hk i)]; rfl
  simp only [hsaw]
  unfold ev δ dv sT
  simp only [Fin.sum_univ_three]; ring

theorem part2 (hsum : ∑ i, a i = n) (ha : ∀ i, 1 ≤ a i) :
    KStar n a f ↔ ev f ∈ relSpaceInt n a := by
  rw [mem_relSpaceInt]
  constructor
  · intro hK k hk
    rw [G_eq hsum ha hk]
    rcases sT_12 hsum ha hk with hs | hs
    · rw [hK k hk hs, hs]; ring
    · have hk' := gcd_neg' hk
      have hs' : sT n a (-k) = 1 := by rw [sT_neg hsum ha hk, hs]; norm_num
      have h1 := hK (-k) hk' hs'
      have hy : ∀ i, yv n a k i = 1 - yv n a (-k) i := by
        intro i; rw [yv_neg hsum ha hk]; ring
      simp only [hy, Fin.sum_univ_three] at h1 ⊢
      rw [hs]; unfold δ dv; simp only [Fin.sum_univ_three]; linarith
  · intro hG k hk hs
    have := hG k hk
    rw [G_eq hsum ha hk, hs] at this
    linarith

theorem lemmaKStar (_hn : 3 ≤ n) (ha : ∀ i, 1 ≤ a i) (hsum : ∑ i, a i = n)
    (hf : ∀ j, f j ≠ 0) (_hu : ∑ j, uu a f j = n) :
    ((∀ k : ℤ, Int.gcd k n = 1 → K1 n a f k ∧ K2 n a f k) ↔ KStar n a f) ∧
    (KStar n a f ↔ ev f ∈ relSpaceInt n a) :=
  ⟨part1 hsum ha hf, part2 hsum ha⟩

theorem lemmaKStar_toRel (hn : 3 ≤ n) (ha : ∀ i, 1 ≤ a i) (hsum : ∑ i, a i = n)
    (hf : ∀ j, f j ≠ 0) (hu : ∑ j, uu a f j = n)
    (hK : ∀ k : ℤ, Int.gcd k n = 1 → K1 n a f k ∧ K2 n a f k) : ev f ∈ relSpace n a := by
  have := (lemmaKStar hn ha hsum hf hu).2.mp ((lemmaKStar hn ha hsum hf hu).1.mp hK)
  rwa [relSpaceInt_eq (by omega)] at this

def aW : Fin 3 → ℕ := ![2, 5, 7]
def fW : Fin 3 → Fin 3 → ℕ := ![![1, 0, 0], ![0, 1, 0], ![1, 1, 0]]

theorem witness_hyps :
    3 ≤ 14 ∧ (∀ i, 1 ≤ aW i) ∧ ∑ i, aW i = 14 ∧ (∀ j, fW j ≠ 0) ∧ ∑ j, uu aW fW j = 14 := by
  refine ⟨by norm_num, by decide, by decide, ?_, by decide⟩
  intro j h
  fin_cases j <;> [exact absurd (congrFun h 0) (by simp [fW]);
    exact absurd (congrFun h 1) (by simp [fW]); exact absurd (congrFun h 0) (by simp [fW])]

theorem witness_e : ev fW = (-2 : ℚ) • Pi.single 2 1 := by
  have h0 : FF fW 0 = 2 := by decide
  have h1 : FF fW 1 = 2 := by decide
  have h2 : FF fW 2 = 0 := by decide
  funext i
  fin_cases i <;> simp [ev, dv, δ, Fin.sum_univ_three, h0, h1, h2] <;> norm_num

theorem witness_mem : ev fW ∈ relSpaceInt 14 aW := by
  rw [relSpaceInt_eq (by norm_num)]
  apply trivSpace_le
  rw [witness_e]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  right
  exact ⟨2, by decide, rfl⟩

theorem witness_K1K2 : ∀ k : ℤ, Int.gcd k 14 = 1 → K1 14 aW fW k ∧ K2 14 aW fW k := by
  obtain ⟨h3, ha, hs, hf, hu⟩ := witness_hyps
  exact (lemmaKStar h3 ha hs hf hu).1.mpr ((lemmaKStar h3 ha hs hf hu).2.mpr witness_mem)

def aN : Fin 3 → ℕ := ![1, 2, 2]
def fN : Fin 3 → Fin 3 → ℕ := ![![1, 0, 0], ![1, 0, 0], ![1, 1, 0]]

theorem neg_hyps :
    3 ≤ 5 ∧ (∀ i, 1 ≤ aN i) ∧ ∑ i, aN i = 5 ∧ (∀ j, fN j ≠ 0) ∧ ∑ j, uu aN fN j = 5 := by
  refine ⟨by norm_num, by decide, by decide, ?_, by decide⟩
  intro j h
  fin_cases j <;> exact absurd (congrFun h 0) (by simp [fN])

theorem neg_not_mem : ev fN ∉ relSpaceInt 5 aN := by
  rw [mem_relSpaceInt]
  intro h
  have := h 2 (by decide)
  have h0 : FF fN 0 = 3 := by decide
  have h1 : FF fN 1 = 1 := by decide
  have h2 : FF fN 2 = 0 := by decide
  have hd : δ fN = 1 := by simp [δ, dv, Fin.sum_univ_three, h0, h1, h2]
  have e0 : ev fN 0 = 1 := by simp [ev, dv, hd, h0]; norm_num
  have e1 : ev fN 1 = -1 := by simp [ev, dv, hd, h1]
  have e2 : ev fN 2 = -2 := by simp [ev, dv, hd, h2]; norm_num
  have a0 : aN 0 = 1 := rfl
  have a1 : aN 1 = 2 := rfl
  have a2 : aN 2 = 2 := rfl
  have s1 : saw ((((2 : ℤ) * ((1 : ℕ) : ℤ) : ℤ) : ℚ) / ((5 : ℕ) : ℚ)) = -1 / 10 := by
    unfold saw; norm_num
  have s2 : saw ((((2 : ℤ) * ((2 : ℕ) : ℤ) : ℤ) : ℚ) / ((5 : ℕ) : ℚ)) = 3 / 10 := by
    unfold saw; norm_num
  rw [Fin.sum_univ_three, e0, e1, e2, a0, a1, a2, s1, s2] at this
  norm_num at this

theorem neg_control : ¬ ∀ k : ℤ, Int.gcd k 5 = 1 → K1 5 aN fN k ∧ K2 5 aN fN k := by
  obtain ⟨h3, ha, hs, hf, hu⟩ := neg_hyps
  intro hK
  exact neg_not_mem ((lemmaKStar h3 ha hs hf hu).2.mp ((lemmaKStar h3 ha hs hf hu).1.mp hK))

end Erdos634.LemmaKStar
end PackMod_07_05

section PackMod_07_06
namespace Erdos634.DirichletCRT

open DirichletCharacter

variable {R : Type*} [CommMonoidWithZero R] {m₁ m₂ : ℕ}

noncomputable def unitsCRT (h : m₁.Coprime m₂) : (ZMod (m₁ * m₂))ˣ ≃* (ZMod m₁)ˣ × (ZMod m₂)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

theorem unitsCRT_fst (h : m₁.Coprime m₂) (x : (ZMod (m₁ * m₂))ˣ) :
    (unitsCRT h x).1 = ZMod.unitsMap (Nat.dvd_mul_right m₁ m₂) x := by
  have key : (RingHom.fst (ZMod m₁) (ZMod m₂)).comp (ZMod.chineseRemainder h).toRingHom =
      ZMod.castHom (Nat.dvd_mul_right m₁ m₂) (ZMod m₁) := RingHom.ext_zmod _ _
  ext
  have := congrArg (fun f => f (x : ZMod (m₁ * m₂))) key
  simp only [RingHom.comp_apply, RingHom.coe_fst, ZMod.castHom_apply] at this
  simp [unitsCRT, MulEquiv.prodUnits, ZMod.unitsMap_val, ← this]

theorem unitsCRT_snd (h : m₁.Coprime m₂) (x : (ZMod (m₁ * m₂))ˣ) :
    (unitsCRT h x).2 = ZMod.unitsMap (Nat.dvd_mul_left m₂ m₁) x := by
  have key : (RingHom.snd (ZMod m₁) (ZMod m₂)).comp (ZMod.chineseRemainder h).toRingHom =
      ZMod.castHom (Nat.dvd_mul_left m₂ m₁) (ZMod m₂) := RingHom.ext_zmod _ _
  ext
  have := congrArg (fun f => f (x : ZMod (m₁ * m₂))) key
  simp only [RingHom.comp_apply, RingHom.coe_snd, ZMod.castHom_apply] at this
  simp [unitsCRT, MulEquiv.prodUnits, ZMod.unitsMap_val, ← this]

theorem changeLevel_unit {n m : ℕ} (hm : n ∣ m) (ψ : DirichletCharacter R n) (x : (ZMod m)ˣ) :
    changeLevel hm ψ (x : ZMod m) = ψ (ZMod.unitsMap hm x : ZMod n) := by
  rw [changeLevel_def, MulChar.ofUnitHom_coe]
  simp

noncomputable def comp₁ (h : m₁.Coprime m₂) (χ : DirichletCharacter R (m₁ * m₂)) :
    DirichletCharacter R m₁ :=
  MulChar.ofUnitHom (χ.toUnitHom.comp ((unitsCRT h).symm.toMonoidHom.comp (MonoidHom.inl _ _)))

noncomputable def comp₂ (h : m₁.Coprime m₂) (χ : DirichletCharacter R (m₁ * m₂)) :
    DirichletCharacter R m₂ :=
  MulChar.ofUnitHom (χ.toUnitHom.comp ((unitsCRT h).symm.toMonoidHom.comp (MonoidHom.inr _ _)))

theorem comp₁_unit (h : m₁.Coprime m₂) (χ : DirichletCharacter R (m₁ * m₂)) (a : (ZMod m₁)ˣ) :
    comp₁ h χ (a : ZMod m₁) = χ (((unitsCRT h).symm (a, 1) : (ZMod (m₁ * m₂))ˣ) : ZMod (m₁ * m₂)) := by
  rw [comp₁, MulChar.ofUnitHom_coe]; simp

theorem comp₂_unit (h : m₁.Coprime m₂) (χ : DirichletCharacter R (m₁ * m₂)) (b : (ZMod m₂)ˣ) :
    comp₂ h χ (b : ZMod m₂) = χ (((unitsCRT h).symm (1, b) : (ZMod (m₁ * m₂))ˣ) : ZMod (m₁ * m₂)) := by
  rw [comp₂, MulChar.ofUnitHom_coe]; simp

theorem decomp (h : m₁.Coprime m₂) (χ : DirichletCharacter R (m₁ * m₂)) :
    χ = changeLevel (Nat.dvd_mul_right m₁ m₂) (comp₁ h χ) *
      changeLevel (Nat.dvd_mul_left m₂ m₁) (comp₂ h χ) := by
  ext x
  rw [MulChar.coeToFun_mul, Pi.mul_apply, changeLevel_unit, changeLevel_unit, comp₁_unit,
    comp₂_unit, ← unitsCRT_fst h, ← unitsCRT_snd h, ← map_mul, ← Units.val_mul, ← map_mul]
  simp

theorem prod_unit (h : m₁.Coprime m₂) (ψ : DirichletCharacter R m₁) (η : DirichletCharacter R m₂)
    (x : (ZMod (m₁ * m₂))ˣ) :
    (changeLevel (Nat.dvd_mul_right m₁ m₂) ψ * changeLevel (Nat.dvd_mul_left m₂ m₁) η)
      (x : ZMod (m₁ * m₂)) = ψ ((unitsCRT h x).1 : ZMod m₁) * η ((unitsCRT h x).2 : ZMod m₂) := by
  rw [MulChar.coeToFun_mul, Pi.mul_apply, changeLevel_unit, changeLevel_unit, unitsCRT_fst,
    unitsCRT_snd]

theorem decomp_unique (h : m₁.Coprime m₂) {ψ ψ' : DirichletCharacter R m₁}
    {η η' : DirichletCharacter R m₂}
    (he : changeLevel (Nat.dvd_mul_right m₁ m₂) ψ * changeLevel (Nat.dvd_mul_left m₂ m₁) η =
      changeLevel (Nat.dvd_mul_right m₁ m₂) ψ' * changeLevel (Nat.dvd_mul_left m₂ m₁) η') :
    ψ = ψ' ∧ η = η' := by
  constructor
  · ext a
    have := congrArg (fun χ : DirichletCharacter R (m₁ * m₂) =>
      χ (((unitsCRT h).symm (a, 1) : (ZMod (m₁ * m₂))ˣ) : ZMod (m₁ * m₂))) he
    simpa [prod_unit h] using this
  · ext b
    have := congrArg (fun χ : DirichletCharacter R (m₁ * m₂) =>
      χ (((unitsCRT h).symm (1, b) : (ZMod (m₁ * m₂))ˣ) : ZMod (m₁ * m₂))) he
    simpa [prod_unit h] using this

theorem comp_of_eq (h : m₁.Coprime m₂) {χ : DirichletCharacter R (m₁ * m₂)}
    {ψ : DirichletCharacter R m₁} {η : DirichletCharacter R m₂}
    (hχ : χ = changeLevel (Nat.dvd_mul_right m₁ m₂) ψ * changeLevel (Nat.dvd_mul_left m₂ m₁) η) :
    comp₁ h χ = ψ ∧ comp₂ h χ = η :=
  decomp_unique h ((decomp h χ).symm.trans hχ)

noncomputable def crtEquiv (h : m₁.Coprime m₂) :
    DirichletCharacter R (m₁ * m₂) ≃* DirichletCharacter R m₁ × DirichletCharacter R m₂ where
  toFun χ := (comp₁ h χ, comp₂ h χ)
  invFun p := changeLevel (Nat.dvd_mul_right m₁ m₂) p.1 * changeLevel (Nat.dvd_mul_left m₂ m₁) p.2
  left_inv χ := (decomp h χ).symm
  right_inv p := by
    obtain ⟨h1, h2⟩ := comp_of_eq h (χ := changeLevel (Nat.dvd_mul_right m₁ m₂) p.1 *
      changeLevel (Nat.dvd_mul_left m₂ m₁) p.2) rfl
    exact Prod.ext h1 h2
  map_mul' χ χ' := by
    refine Prod.ext ?_ ?_
    · ext a; simp [comp₁_unit]
    · ext b; simp [comp₂_unit]

section FT
variable (h : m₁.Coprime m₂) {χ : DirichletCharacter R (m₁ * m₂)}
  {ψ : DirichletCharacter R m₁} {η : DirichletCharacter R m₂}
  (hχ : χ = changeLevel (Nat.dvd_mul_right m₁ m₂) ψ * changeLevel (Nat.dvd_mul_left m₂ m₁) η)
include h hχ

theorem factorsThrough_mul_of {d₁ d₂ : ℕ} (h₁ : ψ.FactorsThrough d₁) (h₂ : η.FactorsThrough d₂) :
    χ.FactorsThrough (d₁ * d₂) := by
  obtain ⟨hd₁, ψ₀, rfl⟩ := h₁
  obtain ⟨hd₂, η₀, rfl⟩ := h₂
  refine ⟨Nat.mul_dvd_mul hd₁ hd₂, changeLevel (Nat.dvd_mul_right d₁ d₂) ψ₀ *
    changeLevel (Nat.dvd_mul_left d₂ d₁) η₀, ?_⟩
  rw [hχ, map_mul, ← changeLevel_trans, ← changeLevel_trans, ← changeLevel_trans,
    ← changeLevel_trans]

theorem factorsThrough_of_mul {d₁ d₂ : ℕ} (hd₁ : d₁ ∣ m₁) (hd₂ : d₂ ∣ m₂)
    (hf : χ.FactorsThrough (d₁ * d₂)) : ψ.FactorsThrough d₁ ∧ η.FactorsThrough d₂ := by
  have hd : d₁.Coprime d₂ := (h.coprime_dvd_left hd₁).coprime_dvd_right hd₂
  obtain ⟨hdd, χ₀, hχ₀⟩ := hf
  have e := decomp hd χ₀
  have key : χ = changeLevel (Nat.dvd_mul_right m₁ m₂) (changeLevel hd₁ (comp₁ hd χ₀)) *
      changeLevel (Nat.dvd_mul_left m₂ m₁) (changeLevel hd₂ (comp₂ hd χ₀)) := by
    rw [hχ₀]
    conv_lhs => rw [e]
    rw [map_mul, ← changeLevel_trans, ← changeLevel_trans, ← changeLevel_trans,
      ← changeLevel_trans]
  obtain ⟨e1, e2⟩ := decomp_unique h (hχ.symm.trans key)
  exact ⟨⟨hd₁, _, e1⟩, ⟨hd₂, _, e2⟩⟩

theorem factorsThrough_mul_iff {d₁ d₂ : ℕ} (hd₁ : d₁ ∣ m₁) (hd₂ : d₂ ∣ m₂) :
    χ.FactorsThrough (d₁ * d₂) ↔ ψ.FactorsThrough d₁ ∧ η.FactorsThrough d₂ :=
  ⟨factorsThrough_of_mul h hχ hd₁ hd₂, fun ⟨a, b⟩ => factorsThrough_mul_of h hχ a b⟩

theorem conductor_eq [NeZero m₁] [NeZero m₂] :
    χ.conductor = ψ.conductor * η.conductor := by
  haveI : NeZero (m₁ * m₂) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  apply Nat.dvd_antisymm
  · exact conductor_dvd_of_mem_conductorSet _
      (factorsThrough_mul_of h hχ (factorsThrough_conductor ψ) (factorsThrough_conductor η))
  · set c := χ.conductor
    have hc : c = c.gcd m₁ * c.gcd m₂ := by
      rw [← Nat.Coprime.gcd_mul c h, Nat.gcd_eq_left (conductor_dvd_level χ)]
    have hf : χ.FactorsThrough (c.gcd m₁ * c.gcd m₂) := hc ▸ factorsThrough_conductor χ
    obtain ⟨f1, f2⟩ := factorsThrough_of_mul h hχ (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _) hf
    rw [hc]
    exact Nat.mul_dvd_mul (conductor_dvd_of_mem_conductorSet ψ f1)
      (conductor_dvd_of_mem_conductorSet η f2)

theorem primitiveCharacter_eq [NeZero m₁] [NeZero m₂] :
    χ.primitiveCharacter =
      changeLevel (show ψ.conductor ∣ χ.conductor by
          rw [conductor_eq h hχ]; exact Nat.dvd_mul_right _ _) ψ.primitiveCharacter *
      changeLevel (show η.conductor ∣ χ.conductor by
          rw [conductor_eq h hχ]; exact Nat.dvd_mul_left _ _) η.primitiveCharacter := by
  haveI : NeZero (m₁ * m₂) := ⟨Nat.mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  apply changeLevel_injective (conductor_dvd_level χ)
  rw [changeLevel_primitiveCharacter, map_mul, ← changeLevel_trans, ← changeLevel_trans]
  conv_lhs => rw [hχ]
  congr 1
  · conv_lhs => rw [← changeLevel_primitiveCharacter ψ]
    rw [← changeLevel_trans]
  · conv_lhs => rw [← changeLevel_primitiveCharacter η]
    rw [← changeLevel_trans]

theorem isPrimitive_iff [NeZero m₁] [NeZero m₂] :
    χ.IsPrimitive ↔ ψ.IsPrimitive ∧ η.IsPrimitive := by
  simp only [isPrimitive_def, conductor_eq h hχ]
  have a1 := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m₁)) (conductor_dvd_level ψ)
  have a2 := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne m₂)) (conductor_dvd_level η)
  have p1 : 0 < ψ.conductor := Nat.pos_of_ne_zero (conductor_ne_zero ψ)
  have p2 : 0 < η.conductor := Nat.pos_of_ne_zero (conductor_ne_zero η)
  constructor
  · intro e
    constructor
    · by_contra hne
      have : ψ.conductor < m₁ := lt_of_le_of_ne a1 hne
      have := Nat.mul_lt_mul_of_lt_of_le this a2 (Nat.pos_of_ne_zero (NeZero.ne m₂))
      omega
    · by_contra hne
      have : η.conductor < m₂ := lt_of_le_of_ne a2 hne
      have := Nat.mul_lt_mul_of_le_of_lt a1 this (Nat.pos_of_ne_zero (NeZero.ne m₁))
      omega
  · rintro ⟨e1, e2⟩; rw [e1, e2]

end FT

theorem cop34 : (3 : ℕ).Coprime 4 := by decide

theorem witness_every_char_mod12 (χ : DirichletCharacter ℂ (3 * 4)) :
    ∃ ψ : DirichletCharacter ℂ 3, ∃ η : DirichletCharacter ℂ 4,
      χ = changeLevel (Nat.dvd_mul_right 3 4) ψ * changeLevel (Nat.dvd_mul_left 4 3) η :=
  ⟨_, _, decomp cop34 χ⟩

theorem witness_lift_mod3 : ∃ ψ : DirichletCharacter ℂ 3, ψ.IsPrimitive ∧ ψ.Odd ∧
    (changeLevel (Nat.dvd_mul_right 3 4) ψ *
      changeLevel (Nat.dvd_mul_left 4 3) (1 : DirichletCharacter ℂ 4)).conductor = 3 ∧
    ¬ (changeLevel (Nat.dvd_mul_right 3 4) ψ *
      changeLevel (Nat.dvd_mul_left 4 3) (1 : DirichletCharacter ℂ 4)).IsPrimitive := by
  obtain ⟨ψ, hp, ho⟩ := Erdos634.LemmaSB1.exists_odd_primitive_mod3
  have hc := conductor_eq cop34 (χ := changeLevel (Nat.dvd_mul_right 3 4) ψ *
      changeLevel (Nat.dvd_mul_left 4 3) (1 : DirichletCharacter ℂ 4)) rfl
  have hp' : ψ.conductor = 3 := hp
  rw [conductor_one, mul_one, hp'] at hc
  refine ⟨ψ, hp, ho, hc, ?_⟩
  intro h
  rw [isPrimitive_def, hc] at h
  norm_num at h

theorem unit_val_ne_zero {n : ℕ} (ψ : DirichletCharacter ℂ n) (a : (ZMod n)ˣ) : ψ (a : ZMod n) ≠ 0 := by
  rw [← MulChar.coe_toUnitHom]; exact Units.ne_zero _

theorem const_iff (h : m₁.Coprime m₂) [NeZero m₁] [NeZero m₂] (g : (ZMod (m₁ * m₂))ˣ)
    (hne₁ : ∃ ψ : DirichletCharacter ℂ m₁, ψ.IsPrimitive)
    (hne₂ : ∃ η : DirichletCharacter ℂ m₂, η.IsPrimitive) :
    (∃ c : ℂ, ∀ χ : DirichletCharacter ℂ (m₁ * m₂), χ.IsPrimitive → χ (g : ZMod (m₁ * m₂)) = c) ↔
    (∃ c₁ : ℂ, ∀ ψ : DirichletCharacter ℂ m₁, ψ.IsPrimitive → ψ ((unitsCRT h g).1 : ZMod m₁) = c₁) ∧
    (∃ c₂ : ℂ, ∀ η : DirichletCharacter ℂ m₂, η.IsPrimitive → η ((unitsCRT h g).2 : ZMod m₂) = c₂) := by
  obtain ⟨ψ₀, hψ₀⟩ := hne₁
  obtain ⟨η₀, hη₀⟩ := hne₂
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨⟨c / η₀ ((unitsCRT h g).2 : ZMod m₂), fun ψ hψ => ?_⟩,
      ⟨c / ψ₀ ((unitsCRT h g).1 : ZMod m₁), fun η hη => ?_⟩⟩
    · have := hc _ ((isPrimitive_iff h (ψ := ψ) (η := η₀) rfl).2 ⟨hψ, hη₀⟩)
      rw [prod_unit h] at this
      rw [← this, mul_div_cancel_right₀ _ (unit_val_ne_zero _ _)]
    · have := hc _ ((isPrimitive_iff h (ψ := ψ₀) (η := η) rfl).2 ⟨hψ₀, hη⟩)
      rw [prod_unit h] at this
      rw [← this, mul_div_cancel_left₀ _ (unit_val_ne_zero _ _)]
  · rintro ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩⟩
    refine ⟨c₁ * c₂, fun χ hχ => ?_⟩
    have e := decomp h χ
    obtain ⟨p1, p2⟩ := (isPrimitive_iff h e).1 hχ
    rw [e, prod_unit h, h₁ _ p1, h₂ _ p2]

theorem const_iff_hyp_mod3 : ∃ ψ : DirichletCharacter ℂ 3, ψ.IsPrimitive := by
  obtain ⟨ψ, hp, -⟩ := Erdos634.LemmaSB1.exists_odd_primitive_mod3
  exact ⟨ψ, hp⟩

end Erdos634.DirichletCRT
end PackMod_07_06

section PackMod_07_07
namespace Erdos634.Geometry

noncomputable def Tri.sideSq (T : Tri) (k : Fin 3) : ℝ :=
  dist (T.pts k) (T.pts (k + 1)) ^ 2

def Tri.Congruent (T U : Tri) : Prop :=
  ∃ (f : Plane ≃ᵢ Plane) (σ : Equiv.Perm (Fin 3)), ∀ k, f (T.pts k) = U.pts (σ k)

theorem Tri.Congruent.refl (T : Tri) : T.Congruent T := by
  refine ⟨IsometryEquiv.refl Plane, Equiv.refl _, fun k => ?_⟩
  rfl

theorem Tri.Congruent.symm {T U : Tri} (h : T.Congruent U) : U.Congruent T := by
  obtain ⟨f, σ, hf⟩ := h
  refine ⟨f.symm, σ.symm, fun k => ?_⟩
  have hk := hf (σ.symm k)
  rw [Equiv.apply_symm_apply] at hk
  rw [← hk, IsometryEquiv.symm_apply_apply]

theorem Tri.Congruent.trans {T U V : Tri} (h₁ : T.Congruent U) (h₂ : U.Congruent V) :
    T.Congruent V := by
  obtain ⟨f, σ, hf⟩ := h₁
  obtain ⟨g, τ, hg⟩ := h₂
  exact ⟨f.trans g, σ.trans τ, fun k => by simp [hf k, hg (σ k)]⟩

theorem Tri.Congruent.dist_eq {T U : Tri} (h : T.Congruent U) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i j, dist (T.pts i) (T.pts j) = dist (U.pts (σ i)) (U.pts (σ j)) := by
  obtain ⟨f, σ, hf⟩ := h
  exact ⟨σ, fun i j => by rw [← hf i, ← hf j, f.dist_eq]⟩

theorem Tri.Congruent.sideMultiset_eq {T U : Tri} (h : T.Congruent U) :
    ({dist (T.pts 0) (T.pts 1), dist (T.pts 2) (T.pts 0), dist (T.pts 1) (T.pts 2)} : Multiset ℝ)
    = {dist (U.pts 0) (U.pts 1), dist (U.pts 2) (U.pts 0), dist (U.pts 1) (U.pts 2)} := by
  obtain ⟨σ, hσ⟩ := h.dist_eq
  have h0 := hσ 0 1
  have h1 := hσ 2 0
  have h2 := hσ 1 2
  have hinj := σ.injective
  have hne01 : σ 0 ≠ σ 1 := fun he => by simpa using hinj he
  have hne02 : σ 0 ≠ σ 2 := fun he => by simpa using hinj he
  have hne12 : σ 1 ≠ σ 2 := fun he => by simpa using hinj he
  have hall : σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2
            ∨ σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1
            ∨ σ 0 = 1 ∧ σ 1 = 0 ∧ σ 2 = 2
            ∨ σ 0 = 1 ∧ σ 1 = 2 ∧ σ 2 = 0
            ∨ σ 0 = 2 ∧ σ 1 = 0 ∧ σ 2 = 1
            ∨ σ 0 = 2 ∧ σ 1 = 1 ∧ σ 2 = 0 := by
    have h30 : σ 0 = 0 ∨ σ 0 = 1 ∨ σ 0 = 2 := by omega
    have h31 : σ 1 = 0 ∨ σ 1 = 1 ∨ σ 1 = 2 := by omega
    have h32 : σ 2 = 0 ∨ σ 2 = 1 ∨ σ 2 = 2 := by omega
    rcases h30 with h30 | h30 | h30 <;> rcases h31 with h31 | h31 | h31 <;>
      rcases h32 with h32 | h32 | h32 <;>
      simp_all
  rw [h0, h1, h2]
  rcases hall with ⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩|⟨e0,e1,e2⟩ <;>
    rw [e0, e1, e2] <;>
    simp only [dist_comm (U.pts 1) (U.pts 0), dist_comm (U.pts 2) (U.pts 0),
      dist_comm (U.pts 2) (U.pts 1)] <;>
    show ({_, _, _} : Multiset ℝ) = {_, _, _} <;>
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add] <;>
    simp only [add_comm, add_assoc, add_left_comm]

def Tri.Pos (T : Tri) : Prop := 0 < T.det

theorem Tri.det_pos_or_neg (T : Tri) : 0 < T.det ∨ T.det < 0 :=
  (lt_or_gt_of_ne T.det_ne_zero).symm

def Tri.Unreflected (T model : Tri) : Prop := (0 < T.det) ↔ (0 < model.det)

def Tri.Reflected (T model : Tri) : Prop := (0 < T.det) ↔ (model.det < 0)

theorem Tri.unreflected_or_reflected (T model : Tri) : T.Unreflected model ∨ T.Reflected model := by
  rcases T.det_pos_or_neg with hT | hT <;> rcases model.det_pos_or_neg with hm | hm
  · exact Or.inl ⟨fun _ => hm, fun _ => hT⟩
  · exact Or.inr ⟨fun _ => hm, fun _ => hT⟩
  · exact Or.inr ⟨fun h => absurd h (asymm hT), fun h => absurd h (asymm hm)⟩
  · exact Or.inl ⟨fun h => absurd h (asymm hT), fun h => absurd h (asymm hm)⟩

noncomputable def Tri.relabel (T : Tri) (τ : Equiv.Perm (Fin 3)) : Tri where
  pts := T.pts ∘ τ
  indep := T.indep.comp_embedding τ.toEmbedding

theorem Tri.relabel_pts (T : Tri) (τ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    (T.relabel τ).pts k = T.pts (τ k) := rfl

theorem Tri.congruent_relabel (T : Tri) (τ : Equiv.Perm (Fin 3)) : T.Congruent (T.relabel τ) := by
  refine ⟨IsometryEquiv.refl Plane, τ.symm, fun k => ?_⟩
  show T.pts k = (T.relabel τ).pts (τ.symm k)
  simp [Tri.relabel_pts]

theorem Tri.Congruent.relabel {T U : Tri} (h : T.Congruent U) (τ : Equiv.Perm (Fin 3)) :
    T.Congruent (U.relabel τ) :=
  h.trans (U.congruent_relabel τ)

structure CongruentDissection (N : ℕ) extends Dissection N where
  
  model : Tri
  
  tiles_congruent : ∀ i, (tile i).Congruent model

namespace CongruentDissection

variable {N : ℕ}

def UnreflectedAt (D : CongruentDissection N) (i : Fin N) : Prop :=
  (D.tile i).Unreflected D.model

theorem unreflected_or_reflected (D : CongruentDissection N) (i : Fin N) :
    D.UnreflectedAt i ∨ (D.tile i).Reflected D.model :=
  Tri.unreflected_or_reflected _ _

theorem layer_all_unreflected (D : CongruentDissection N) (idx : ℕ → Fin N)
    (base : D.UnreflectedAt (idx 0))
    (step : ∀ j, D.UnreflectedAt (idx j) → D.UnreflectedAt (idx (j + 1))) :
    ∀ j, D.UnreflectedAt (idx j) :=
  fun j => Nat.rec base step j

noncomputable def relabelModel (D : CongruentDissection N) (τ : Equiv.Perm (Fin 3)) :
    CongruentDissection N where
  toDissection := D.toDissection
  model := D.model.relabel τ
  tiles_congruent := fun i => (D.tiles_congruent i).relabel τ

theorem relabelModel_model_pts (D : CongruentDissection N) (τ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    (D.relabelModel τ).model.pts k = D.model.pts (τ k) := rfl

end CongruentDissection

end Erdos634.Geometry
end PackMod_07_07

