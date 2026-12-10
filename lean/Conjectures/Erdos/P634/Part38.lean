import Mathlib
import Conjectures.Erdos.P634.Part01
import Conjectures.Erdos.P634.Part02
import Conjectures.Erdos.P634.Part03
import Conjectures.Erdos.P634.Part05
import Conjectures.Erdos.P634.Part10
import Conjectures.Erdos.P634.Part11
import Conjectures.Erdos.P634.Part13
import Conjectures.Erdos.P634.Part19
import Conjectures.Erdos.P634.Part21
import Conjectures.Erdos.P634.Part32
import Conjectures.Erdos.P634.Part36
import Conjectures.Erdos.P634.Part37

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

section PackMod_38_01
namespace Erdos634.RunPartition

open Erdos634.Geometry Erdos634.CertCoord Set

def Straddles (E : Set Plane) (P' P Q : Plane) : Prop :=
  (E ∩ openSegment ℝ P' P).Nonempty ∧ (E ∩ openSegment ℝ P Q).Nonempty

theorem lineMap_zero' (u v : Plane) : AffineMap.lineMap u v (0 : ℝ) = u := by simp
theorem lineMap_one' (u v : Plane) : AffineMap.lineMap u v (1 : ℝ) = v := by simp

theorem mem_segment_lineMap_iff {u v : Plane} (huv : u ≠ v) (a b t : ℝ) :
    AffineMap.lineMap u v t ∈ segment ℝ (AffineMap.lineMap u v a) (AffineMap.lineMap u v b)
      ↔ t ∈ segment ℝ a b := by
  rw [← image_segment ℝ (AffineMap.lineMap u v : ℝ →ᵃ[ℝ] Plane)]
  constructor
  · rintro ⟨s, hs, hst⟩
    rwa [← Erdos634.LineParam.lineMap_injective_of_ne huv hst]
  · intro ht; exact ⟨t, ht, rfl⟩

theorem mem_openSegment_lineMap_iff {u v : Plane} (huv : u ≠ v) (a b t : ℝ) :
    AffineMap.lineMap u v t ∈ openSegment ℝ (AffineMap.lineMap u v a) (AffineMap.lineMap u v b)
      ↔ t ∈ openSegment ℝ a b := by
  rw [← image_openSegment ℝ (AffineMap.lineMap u v : ℝ →ᵃ[ℝ] Plane)]
  constructor
  · rintro ⟨s, hs, hst⟩
    rwa [← Erdos634.LineParam.lineMap_injective_of_ne huv hst]
  · intro ht; exact ⟨t, ht, rfl⟩

theorem exists_param_of_mem_segment (u v : Plane) {a b : ℝ} {x : Plane}
    (hx : x ∈ segment ℝ (AffineMap.lineMap u v a) (AffineMap.lineMap u v b)) :
    ∃ t ∈ segment ℝ a b, x = AffineMap.lineMap u v t := by
  rw [← image_segment ℝ (AffineMap.lineMap u v : ℝ →ᵃ[ℝ] Plane)] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  exact ⟨t, ht, rfl⟩

theorem exists_param_of_mem_openSegment (u v : Plane) {a b : ℝ} {x : Plane}
    (hx : x ∈ openSegment ℝ (AffineMap.lineMap u v a) (AffineMap.lineMap u v b)) :
    ∃ t ∈ openSegment ℝ a b, x = AffineMap.lineMap u v t := by
  rw [← image_openSegment ℝ (AffineMap.lineMap u v : ℝ →ᵃ[ℝ] Plane)] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  exact ⟨t, ht, rfl⟩

theorem neg_of_zero_mem_openSegment {t' : ℝ} (h : (0:ℝ) ∈ openSegment ℝ t' 1) : t' < 0 := by
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := h
  simp only [smul_eq_mul, mul_one] at hcomb
  by_contra hc
  push_neg at hc
  nlinarith [mul_nonneg ha.le hc]

theorem one_lt_of_one_mem_openSegment {s' : ℝ} (h : (1:ℝ) ∈ openSegment ℝ 0 s') : 1 < s' := by
  obtain ⟨a, b, ha, hb, hab, hcomb⟩ := h
  simp only [smul_eq_mul, mul_zero, zero_add] at hcomb
  by_contra hc
  push_neg at hc
  nlinarith [mul_le_mul_of_nonneg_left hc hb.le]

theorem mem_openSegment_real {a b t : ℝ} (hab : a ≠ b) (h : t ∈ openSegment ℝ a b) :
    min a b < t ∧ t < max a b := by
  rw [openSegment_eq_Ioo' hab] at h
  exact ⟨h.1, h.2⟩

theorem mem_segment_real {a b t : ℝ} (h : t ∈ segment ℝ a b) :
    min a b ≤ t ∧ t ≤ max a b := by
  rw [segment_eq_uIcc] at h
  exact ⟨h.1, h.2⟩

theorem mem_segment_real_of {a b t : ℝ} (h1 : min a b ≤ t) (h2 : t ≤ max a b) :
    t ∈ segment ℝ a b := by
  rw [segment_eq_uIcc]; exact ⟨h1, h2⟩

theorem mem_openSegment_real_of {a b t : ℝ} (h1 : min a b < t) (h2 : t < max a b) :
    t ∈ openSegment ℝ a b := by
  have hab : a ≠ b := by
    rintro rfl
    simp only [min_self, max_self] at h1 h2; linarith
  rw [openSegment_eq_Ioo' hab]; exact ⟨h1, h2⟩

theorem param_of_left (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ) {P Q P' : Plane} (hPQ : P ≠ Q)
    (hfP : f P = c) (hfQ : f Q = c) (hfP' : f P' = c) (hP' : P ∈ openSegment ℝ P' Q) :
    ∃ t' : ℝ, t' < 0 ∧ P' = AffineMap.lineMap P Q t' := by
  obtain ⟨t', rfl⟩ := Erdos634.TPErdos.line_eq_lineMap f hf c hfP hfQ hPQ hfP'
  refine ⟨t', ?_, rfl⟩
  have h0 : AffineMap.lineMap P Q (0:ℝ) ∈ openSegment ℝ (AffineMap.lineMap P Q t')
      (AffineMap.lineMap P Q (1:ℝ)) := by
    rw [lineMap_zero', lineMap_one']; exact hP'
  rw [mem_openSegment_lineMap_iff hPQ] at h0
  exact neg_of_zero_mem_openSegment h0

theorem param_of_right (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ) {P Q Q' : Plane} (hPQ : P ≠ Q)
    (hfP : f P = c) (hfQ : f Q = c) (hfQ' : f Q' = c) (hQ' : Q ∈ openSegment ℝ P Q') :
    ∃ s' : ℝ, 1 < s' ∧ Q' = AffineMap.lineMap P Q s' := by
  obtain ⟨s', rfl⟩ := Erdos634.TPErdos.line_eq_lineMap f hf c hfP hfQ hPQ hfQ'
  refine ⟨s', ?_, rfl⟩
  have h1 : AffineMap.lineMap P Q (1:ℝ) ∈ openSegment ℝ (AffineMap.lineMap P Q (0:ℝ))
      (AffineMap.lineMap P Q s') := by
    rw [lineMap_zero', lineMap_one']; exact hQ'
  rw [mem_openSegment_lineMap_iff hPQ] at h1
  exact one_lt_of_one_mem_openSegment h1

theorem edge_clamped (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ) {P Q P' Q' : Plane} (hPQ : P ≠ Q)
    (hfP : f P = c) (hfQ : f Q = c) (hfP' : f P' = c) (hfQ' : f Q' = c)
    (hP' : P ∈ openSegment ℝ P' Q) (hQ' : Q ∈ openSegment ℝ P Q')
    {p₁ p₂ : Plane} (h₁ : f p₁ = c) (h₂ : f p₂ = c)
    (hnoP : ¬ Straddles (segment ℝ p₁ p₂) P' P Q)
    (hnoQ : ¬ Straddles (segment ℝ p₁ p₂) Q' Q P) :
    (segment ℝ p₁ p₂ ∩ segment ℝ P Q).Subsingleton ∨ segment ℝ p₁ p₂ ⊆ segment ℝ P Q := by
  obtain ⟨t', ht', rfl⟩ := param_of_left f hf c hPQ hfP hfQ hfP' hP'
  obtain ⟨s', hs', rfl⟩ := param_of_right f hf c hPQ hfP hfQ hfQ' hQ'
  obtain ⟨t₁, rfl⟩ := Erdos634.TPErdos.line_eq_lineMap f hf c hfP hfQ hPQ h₁
  obtain ⟨t₂, rfl⟩ := Erdos634.TPErdos.line_eq_lineMap f hf c hfP hfQ hPQ h₂
  have hP0 : P = AffineMap.lineMap P Q (0:ℝ) := (lineMap_zero' P Q).symm
  have hQ1 : Q = AffineMap.lineMap P Q (1:ℝ) := (lineMap_one' P Q).symm
  
  have hmemI : ∀ t ∈ segment ℝ t₁ t₂, AffineMap.lineMap P Q t ∈ segment ℝ (AffineMap.lineMap P Q t₁) (AffineMap.lineMap P Q t₂) := fun t ht =>
    (mem_segment_lineMap_iff hPQ t₁ t₂ t).mpr ht
  by_cases hmeet : ∃ u ∈ segment ℝ t₁ t₂, 0 < u ∧ u < 1
  · right
    obtain ⟨u, hu, hu0, hu1⟩ := hmeet
    have hlo : ∀ t ∈ segment ℝ t₁ t₂, 0 ≤ t := by
      intro t ht
      by_contra hneg
      push_neg at hneg
      apply hnoP
      set w := max t t' / 2 with hw
      have hwt : t < w := by
        have := le_max_left t t'; rw [hw]; linarith
      have hwt' : t' < w := by
        have := le_max_right t t'; rw [hw]; linarith
      have hw0 : w < 0 := by
        rw [hw]; have := max_lt hneg ht'; linarith
      have hwI : w ∈ segment ℝ t₁ t₂ := by
        obtain ⟨h1, h2⟩ := mem_segment_real ht
        obtain ⟨h3, h4⟩ := mem_segment_real hu
        exact mem_segment_real_of (by linarith) (by linarith)
      refine ⟨⟨AffineMap.lineMap P Q w, hmemI w hwI, ?_⟩, ⟨AffineMap.lineMap P Q u, hmemI u hu, ?_⟩⟩
      · have := (mem_openSegment_lineMap_iff hPQ t' (0:ℝ) w).mpr
          (mem_openSegment_real_of (by rw [min_eq_left ht'.le]; exact hwt')
            (by rw [max_eq_right ht'.le]; exact hw0))
        rwa [lineMap_zero'] at this
      · have := (mem_openSegment_lineMap_iff hPQ (0:ℝ) (1:ℝ) u).mpr
          (mem_openSegment_real_of (by rw [min_eq_left zero_le_one]; exact hu0)
            (by rw [max_eq_right zero_le_one]; exact hu1))
        rwa [lineMap_zero', lineMap_one'] at this
    have hhi : ∀ t ∈ segment ℝ t₁ t₂, t ≤ 1 := by
      intro t ht
      by_contra hgt
      push_neg at hgt
      apply hnoQ
      set w := (min t s' + 1) / 2 with hw
      have hwt : w < t := by
        have := min_le_left t s'; rw [hw]; linarith
      have hws' : w < s' := by
        have := min_le_right t s'; rw [hw]; linarith
      have hw1 : 1 < w := by
        rw [hw]; have := lt_min hgt hs'; linarith
      have hwI : w ∈ segment ℝ t₁ t₂ := by
        obtain ⟨h1, h2⟩ := mem_segment_real ht
        obtain ⟨h3, h4⟩ := mem_segment_real hu
        exact mem_segment_real_of (by linarith) (by linarith)
      refine ⟨⟨AffineMap.lineMap P Q w, hmemI w hwI, ?_⟩, ⟨AffineMap.lineMap P Q u, hmemI u hu, ?_⟩⟩
      · have := (mem_openSegment_lineMap_iff hPQ s' (1:ℝ) w).mpr
          (mem_openSegment_real_of (by rw [min_eq_right hs'.le]; exact hw1)
            (by rw [max_eq_left hs'.le]; exact hws'))
        rwa [lineMap_one'] at this
      · have := (mem_openSegment_lineMap_iff hPQ (1:ℝ) (0:ℝ) u).mpr
          (mem_openSegment_real_of (by rw [min_eq_right zero_le_one]; exact hu0)
            (by rw [max_eq_left zero_le_one]; exact hu1))
        rwa [lineMap_zero', lineMap_one'] at this
    intro x hx
    obtain ⟨t, ht, rfl⟩ := exists_param_of_mem_segment P Q hx
    have := (mem_segment_lineMap_iff hPQ (0:ℝ) (1:ℝ) t).mpr
      (mem_segment_real_of (by rw [min_eq_left zero_le_one]; exact hlo t ht)
        (by rw [max_eq_right zero_le_one]; exact hhi t ht))
    rwa [lineMap_zero', lineMap_one'] at this
  · left
    push_neg at hmeet
    intro x hx y hy
    obtain ⟨s, hs, rfl⟩ := exists_param_of_mem_segment P Q hx.1
    obtain ⟨r, hr, rfl⟩ := exists_param_of_mem_segment P Q hy.1
    have hs01 : 0 ≤ s ∧ s ≤ 1 := by
      have := (mem_segment_lineMap_iff hPQ (0:ℝ) (1:ℝ) s).mp
        (by rw [lineMap_zero', lineMap_one']; exact hx.2)
      obtain ⟨h1, h2⟩ := mem_segment_real this
      rw [min_eq_left zero_le_one] at h1; rw [max_eq_right zero_le_one] at h2
      exact ⟨h1, h2⟩
    have hr01 : 0 ≤ r ∧ r ≤ 1 := by
      have := (mem_segment_lineMap_iff hPQ (0:ℝ) (1:ℝ) r).mp
        (by rw [lineMap_zero', lineMap_one']; exact hy.2)
      obtain ⟨h1, h2⟩ := mem_segment_real this
      rw [min_eq_left zero_le_one] at h1; rw [max_eq_right zero_le_one] at h2
      exact ⟨h1, h2⟩
    by_contra hne
    have hsr : s ≠ r := fun h => hne (by rw [h])
    have hmid : (s + r) / 2 ∈ segment ℝ t₁ t₂ := by
      obtain ⟨h1, h2⟩ := mem_segment_real hs
      obtain ⟨h3, h4⟩ := mem_segment_real hr
      exact mem_segment_real_of (by linarith) (by linarith)
    have h0 : 0 < (s + r) / 2 := by
      rcases lt_or_gt_of_ne hsr with h | h <;> linarith [hs01.1, hr01.1]
    have h1 : (s + r) / 2 < 1 := by
      rcases lt_or_gt_of_ne hsr with h | h <;> linarith [hs01.2, hr01.2]
    exact absurd h1 (not_lt.mpr (hmeet _ hmid h0))

theorem not_straddles_of_interior {N : ℕ} (D : Dissection N) {P' P Q : Plane} {j : Fin N}
    (hj : openSegment ℝ P' P ⊆ interior (D.tile j).carrier) (i : Fin N) (k : Fin 3) :
    ¬ Straddles ((D.tile i).edge k) P' P Q := by
  rintro ⟨⟨y, hyE, hyP⟩, -⟩
  exact D.edge_point_not_interior hyE j (hj hyP)

theorem not_straddles_of_outside {N : ℕ} (D : Dissection N) {P' P Q : Plane}
    (hout : ∀ y ∈ openSegment ℝ P' P, y ∉ D.target.carrier) (i : Fin N) (k : Fin 3) :
    ¬ Straddles ((D.tile i).edge k) P' P Q := by
  rintro ⟨⟨y, hyE, hyP⟩, -⟩
  exact hout y hyP (Erdos634.BaseSelection.tile_subset_target D i
    ((D.tile i).edge_subset_carrier k hyE))

theorem not_straddles_of_sameside_edge {N : ℕ} (D : Dissection N) (f : Plane →ₗ[ℝ] ℝ)
    (hf : f ≠ 0) (c : ℝ) {P Q P' : Plane} (hPQ : P ≠ Q)
    (hfP : f P = c) (hfQ : f Q = c) (hfP' : f P' = c) (hP' : P ∈ openSegment ℝ P' Q)
    {j₁ : Fin N} {k₁ : Fin 3} (hle₁ : ∀ y ∈ (D.tile j₁).carrier, f y ≤ c)
    (hE₁ : ∀ y ∈ (D.tile j₁).edge k₁, f y = c) (hcont : segment ℝ P' P ⊆ (D.tile j₁).edge k₁)
    {e : Fin N × Fin 3} (he : e ∈ D.lineChain f c) (hne : e ≠ (j₁, k₁)) :
    ¬ Straddles ((D.tile e.1).edge e.2) P' P Q := by
  rintro ⟨⟨y, hyE, hyP⟩, ⟨z, hzE, hzQ⟩⟩
  obtain ⟨t', ht', rfl⟩ := param_of_left f hf c hPQ hfP hfQ hfP' hP'
  have hP0 : P = AffineMap.lineMap P Q (0:ℝ) := (lineMap_zero' P Q).symm
  have hQ1 : Q = AffineMap.lineMap P Q (1:ℝ) := (lineMap_one' P Q).symm
  
  have hy' : y ∈ openSegment ℝ (AffineMap.lineMap P Q t') (AffineMap.lineMap P Q (0:ℝ)) := by rw [← hP0]; exact hyP
  have hz' : z ∈ openSegment ℝ (AffineMap.lineMap P Q (0:ℝ)) (AffineMap.lineMap P Q (1:ℝ)) := by rw [← hP0, ← hQ1]; exact hzQ
  obtain ⟨u, hu, rfl⟩ := exists_param_of_mem_openSegment P Q hy'
  obtain ⟨v, hv, rfl⟩ := exists_param_of_mem_openSegment P Q hz'
  obtain ⟨hu1, hu2⟩ := mem_openSegment_real ht'.ne hu
  obtain ⟨hv1, hv2⟩ := mem_openSegment_real zero_ne_one hv
  rw [min_eq_left ht'.le] at hu1; rw [max_eq_right ht'.le] at hu2
  rw [min_eq_left zero_le_one] at hv1; rw [max_eq_right zero_le_one] at hv2
  
  have hPyz : P ∈ segment ℝ (AffineMap.lineMap P Q u) (AffineMap.lineMap P Q v) := by
    have := (mem_segment_lineMap_iff hPQ u v (0:ℝ)).mpr
      (mem_segment_real_of (by rw [min_eq_left (by linarith)]; linarith)
        (by rw [max_eq_right (by linarith)]; linarith))
    rwa [lineMap_zero'] at this
  have hPE : P ∈ (D.tile e.1).edge e.2 :=
    (convex_segment _ _).segment_subset hyE hzE hPyz
  
  have hyE₁ : AffineMap.lineMap P Q u ∈ (D.tile j₁).edge k₁ := hcont (openSegment_subset_segment ℝ _ _ hyP)
  have hPE₁ : P ∈ (D.tile j₁).edge k₁ := hcont (right_mem_segment ℝ _ _)
  obtain ⟨hp, hq, hle⟩ := Dissection.mem_lineChain.mp he
  have hss := D.sameside_edges_subsingleton f c hf hne
    ((D.tile e.1).carrier_subset_halfplane f c hle) hle₁ (D.lineChain_edge_subset he) hE₁
  have heq : AffineMap.lineMap P Q u = P := hss ⟨hyE, hyE₁⟩ ⟨hPE, hPE₁⟩
  have heq' : AffineMap.lineMap P Q u = AffineMap.lineMap P Q (0:ℝ) := by
    rw [lineMap_zero']; exact heq
  have := Erdos634.LineParam.lineMap_injective_of_ne hPQ heq'
  linarith

theorem not_straddles_extension (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ) {P Q P' : Plane}
    (hPQ : P ≠ Q) (hfP : f P = c) (hfQ : f Q = c) (hfP' : f P' = c)
    (hP' : P ∈ openSegment ℝ P' Q) {E : Set Plane} (hE : E ⊆ segment ℝ P' P) :
    ¬ Straddles E P' P Q := by
  rintro ⟨-, ⟨z, hzE, hzQ⟩⟩
  obtain ⟨t', ht', rfl⟩ := param_of_left f hf c hPQ hfP hfQ hfP' hP'
  have hP0 : P = AffineMap.lineMap P Q (0:ℝ) := (lineMap_zero' P Q).symm
  have hQ1 : Q = AffineMap.lineMap P Q (1:ℝ) := (lineMap_one' P Q).symm
  have hz' : z ∈ openSegment ℝ (AffineMap.lineMap P Q (0:ℝ)) (AffineMap.lineMap P Q (1:ℝ)) := by rw [← hP0, ← hQ1]; exact hzQ
  obtain ⟨v, hv, rfl⟩ := exists_param_of_mem_openSegment P Q hz'
  obtain ⟨hv1, hv2⟩ := mem_openSegment_real zero_ne_one hv
  rw [min_eq_left zero_le_one] at hv1
  have hzP : AffineMap.lineMap P Q v ∈ segment ℝ (AffineMap.lineMap P Q t') (AffineMap.lineMap P Q (0:ℝ)) := by rw [← hP0]; exact hE hzE
  rw [mem_segment_lineMap_iff hPQ] at hzP
  obtain ⟨-, h2⟩ := mem_segment_real hzP
  rw [max_eq_right ht'.le] at h2
  linarith

open Classical in

theorem run_partition {N : ℕ} (D : Dissection N) (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ)
    {P Q P' Q' : Plane} (hPQ : P ≠ Q) (hfP' : f P' = c) (hfQ' : f Q' = c)
    (hP' : P ∈ openSegment ℝ P' Q) (hQ' : Q ∈ openSegment ℝ P Q')
    (hS : segment ℝ P Q ⊆ {y | f y = c})
    (hint : openSegment ℝ P Q ⊆ interior D.target.carrier)
    (hwall : ∀ y ∈ openSegment ℝ P Q, ∀ i, y ∉ interior (D.tile i).carrier)
    (hP : ∀ e ∈ D.lineChain f c, ¬ Straddles ((D.tile e.1).edge e.2) P' P Q)
    (hQ : ∀ e ∈ D.lineChain f c, ¬ Straddles ((D.tile e.1).edge e.2) Q' Q P) :
    ∑ e ∈ (D.lineChain f c).filter (fun e => (D.tile e.1).edge e.2 ⊆ segment ℝ P Q),
        dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = dist P Q := by
  have hfP : f P = c := hS (left_mem_segment ℝ P Q)
  have hfQ : f Q = c := hS (right_mem_segment ℝ P Q)
  have hpart := D.wall_partition f c hf hPQ hS hint hwall
  set μ := (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane) with hμ
  have hstep : ∀ e ∈ D.lineChain f c,
      μ ((D.tile e.1).edge e.2 ∩ segment ℝ P Q)
        = if (D.tile e.1).edge e.2 ⊆ segment ℝ P Q then
            ENNReal.ofReal (dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))) else 0 := by
    intro e he
    obtain ⟨hp, hq, -⟩ := Dissection.mem_lineChain.mp he
    by_cases hsub : (D.tile e.1).edge e.2 ⊆ segment ℝ P Q
    · rw [if_pos hsub, Set.inter_eq_self_of_subset_left hsub]
      show μ (segment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))) = _
      rw [hμ, MeasureTheory.hausdorffMeasure_segment, edist_dist]
    · rw [if_neg hsub]
      have hdich := edge_clamped f hf c hPQ hfP hfQ hfP' hfQ' hP' hQ' hp hq (hP e he) (hQ e he)
      have hss : ((D.tile e.1).edge e.2 ∩ segment ℝ P Q).Subsingleton := hdich.resolve_right hsub
      exact Erdos634.ChordTraceReal.hausdorffMeasure_one_subsingleton_eq_zero hss
  rw [Finset.sum_congr rfl hstep, ← Finset.sum_filter, MeasureTheory.hausdorffMeasure_segment,
    edist_dist] at hpart
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)] at hpart
  exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun _ _ => dist_nonneg)
    dist_nonneg).mp hpart

theorem sum_mem_semigroup {ι : Type*} (s : Finset ι) (g : ι → ℝ) (a b c : ℝ)
    (h : ∀ i ∈ s, g i = a ∨ g i = b ∨ g i = c) :
    ∃ x y z : ℕ, (x : ℝ) * a + y * b + z * c = ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, 0, by simp⟩
  | insert i s hi ih =>
    obtain ⟨x, y, z, hxyz⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    rw [Finset.sum_insert hi]
    rcases h i (Finset.mem_insert_self i s) with hg | hg | hg
    · exact ⟨x + 1, y, z, by rw [hg]; push_cast; linarith⟩
    · exact ⟨x, y + 1, z, by rw [hg]; push_cast; linarith⟩
    · exact ⟨x, y, z + 1, by rw [hg]; push_cast; linarith⟩

theorem edge_length_cases {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ}
    (hM : Erdos634.MarchKillsFan.ModelData D f α β γ) (i : Fin N) (k : Fin 3) :
    dist ((D.tile i).pts k) ((D.tile i).pts (k + 1)) = f ∨
    dist ((D.tile i).pts k) ((D.tile i).pts (k + 1)) = f ^ 2 - 1 ∨
    dist ((D.tile i).pts k) ((D.tile i).pts (k + 1)) = f ^ 2 := by
  obtain ⟨σ, hσ⟩ := (D.tiles_congruent i).dist_eq
  obtain ⟨m01, m12, m20⟩ := Erdos634.MarchInduction.model_dists D hM
  have m10 : dist (D.model.pts 1) (D.model.pts 0) = f ^ 2 := by rw [dist_comm]; exact m01
  have m21 : dist (D.model.pts 2) (D.model.pts 1) = f := by rw [dist_comm]; exact m12
  have m02 : dist (D.model.pts 0) (D.model.pts 2) = f ^ 2 - 1 := by rw [dist_comm]; exact m20
  have hk : k ≠ k + 1 := by fin_cases k <;> decide
  have hne : σ k ≠ σ (k + 1) := fun h => hk (σ.injective h)
  rw [hσ]
  generalize σ k = p at hne ⊢
  generalize σ (k + 1) = q at hne ⊢
  fin_cases p <;> fin_cases q <;> simp_all

theorem run_partition_semigroup {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ}
    (hM : Erdos634.MarchKillsFan.ModelData D f α β γ)
    (F : Plane →ₗ[ℝ] ℝ) (hF : F ≠ 0) (c : ℝ)
    {P Q P' Q' : Plane} (hPQ : P ≠ Q) (hfP' : F P' = c) (hfQ' : F Q' = c)
    (hP' : P ∈ openSegment ℝ P' Q) (hQ' : Q ∈ openSegment ℝ P Q')
    (hS : segment ℝ P Q ⊆ {y | F y = c})
    (hint : openSegment ℝ P Q ⊆ interior D.target.carrier)
    (hwall : ∀ y ∈ openSegment ℝ P Q, ∀ i, y ∉ interior (D.tile i).carrier)
    (hP : ∀ e ∈ D.lineChain F c, ¬ Straddles ((D.tile e.1).edge e.2) P' P Q)
    (hQ : ∀ e ∈ D.lineChain F c, ¬ Straddles ((D.tile e.1).edge e.2) Q' Q P) :
    ∃ x y z : ℕ, (x : ℝ) * f + y * (f ^ 2 - 1) + z * f ^ 2 = dist P Q := by
  classical
  have h := run_partition D.toDissection F hF c hPQ hfP' hfQ' hP' hQ' hS hint hwall hP hQ
  rw [← h]
  exact sum_mem_semigroup _ _ f (f ^ 2 - 1) (f ^ 2) (fun e _ => edge_length_cases D hM e.1 e.2)

theorem nat_of_real_combo {n x y z : ℕ} {r : ℕ} (hn : 1 ≤ n)
    (h : (x : ℝ) * n + y * ((n : ℝ) ^ 2 - 1) + z * (n : ℝ) ^ 2 = r) :
    x * n + y * (n * n - 1) + z * (n * n) = r := by
  have h1 : ((n * n - 1 : ℕ) : ℝ) = (n : ℝ) ^ 2 - 1 := by
    rw [Nat.cast_sub (by nlinarith)]; push_cast; ring
  apply Nat.cast_injective (R := ℝ)
  push_cast
  rw [h1]
  linear_combination h

theorem run_b_sub_a_dies {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ}
    (hM : Erdos634.MarchKillsFan.ModelData D f α β γ) {n : ℕ} (hn : (n : ℝ) = f) (hn3 : 3 ≤ n)
    (F : Plane →ₗ[ℝ] ℝ) (hF : F ≠ 0) (c : ℝ)
    {P Q P' Q' : Plane} (hPQ : P ≠ Q) (hfP' : F P' = c) (hfQ' : F Q' = c)
    (hP' : P ∈ openSegment ℝ P' Q) (hQ' : Q ∈ openSegment ℝ P Q')
    (hS : segment ℝ P Q ⊆ {y | F y = c})
    (hint : openSegment ℝ P Q ⊆ interior D.target.carrier)
    (hwall : ∀ y ∈ openSegment ℝ P Q, ∀ i, y ∉ interior (D.tile i).carrier)
    (hP : ∀ e ∈ D.lineChain F c, ¬ Straddles ((D.tile e.1).edge e.2) P' P Q)
    (hQ : ∀ e ∈ D.lineChain F c, ¬ Straddles ((D.tile e.1).edge e.2) Q' Q P)
    (hlen : dist P Q = f ^ 2 - 1 - f) : False := by
  obtain ⟨x, y, z, h⟩ := run_partition_semigroup D hM F hF c hPQ hfP' hfQ' hP' hQ' hS hint hwall hP hQ
  rw [hlen, ← hn] at h
  have h9 : 9 ≤ n * n := by nlinarith
  have hnn : n + 1 ≤ n * n := by nlinarith
  have hr : ((n * n - 1 - n : ℕ) : ℝ) = (n : ℝ) ^ 2 - 1 - n := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [← hr] at h
  exact Erdos634.OrderForcing.east_cover_gap hn3 (nat_of_real_combo (by omega) h)

theorem run_one_dies {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ}
    (hM : Erdos634.MarchKillsFan.ModelData D f α β γ) {n : ℕ} (hn : (n : ℝ) = f) (hn2 : 2 ≤ n)
    (F : Plane →ₗ[ℝ] ℝ) (hF : F ≠ 0) (c : ℝ)
    {P Q P' Q' : Plane} (hPQ : P ≠ Q) (hfP' : F P' = c) (hfQ' : F Q' = c)
    (hP' : P ∈ openSegment ℝ P' Q) (hQ' : Q ∈ openSegment ℝ P Q')
    (hS : segment ℝ P Q ⊆ {y | F y = c})
    (hint : openSegment ℝ P Q ⊆ interior D.target.carrier)
    (hwall : ∀ y ∈ openSegment ℝ P Q, ∀ i, y ∉ interior (D.tile i).carrier)
    (hP : ∀ e ∈ D.lineChain F c, ¬ Straddles ((D.tile e.1).edge e.2) P' P Q)
    (hQ : ∀ e ∈ D.lineChain F c, ¬ Straddles ((D.tile e.1).edge e.2) Q' Q P)
    (hlen : dist P Q = 1) : False := by
  obtain ⟨x, y, z, h⟩ := run_partition_semigroup D hM F hF c hPQ hfP' hfQ' hP' hQ' hS hint hwall hP hQ
  rw [hlen, ← hn] at h
  have h' : (x : ℝ) * n + y * ((n : ℝ) ^ 2 - 1) + z * (n : ℝ) ^ 2 = ((1 : ℕ) : ℝ) := by
    rw [h]; norm_num
  have hnat := nat_of_real_combo (by omega) h'
  refine Erdos634.FanKill.one_is_gap n x y z hn2 ?_
  have e1 : n ^ 2 - 1 = n * n - 1 := by ring_nf
  have e2 : n ^ 2 = n * n := by ring
  rw [e1, e2]; exact hnat

open Erdos634.TPErdos in

theorem wall_left_outside :
    ∀ y ∈ openSegment ℝ (mkPt (-1) (-1)) wallU, y ∉ wallDissection.target.carrier := by
  intro y hy hmem
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
  have h := gBase_bound_target _ hmem
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, wallU, gBase_pt, gBase_pt] at h
  linarith

open Erdos634.TPErdos in

theorem wall_right_outside :
    ∀ y ∈ openSegment ℝ (mkPt 2 2) wallV, y ∉ wallDissection.target.carrier := by
  intro y hy hmem
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
  have h := hHyp_bound _ hmem
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, wallV, hHyp_pt, hHyp_pt] at h
  linarith

open Erdos634.TPErdos in
theorem wallU_mem : wallU ∈ openSegment ℝ (mkPt (-1) (-1)) wallV := by
  refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [wallU, wallV]
  refine Erdos634.MarchInduction.plane_ext ?_ ?_ <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one] <;> norm_num

open Erdos634.TPErdos in
theorem wallV_mem : wallV ∈ openSegment ℝ wallU (mkPt 2 2) := by
  refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [wallU, wallV]
  refine Erdos634.MarchInduction.plane_ext ?_ ?_ <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mkPt_zero, mkPt_one] <;> norm_num

open Classical Erdos634.TPErdos in

theorem run_partition_witness :
    (∑ e ∈ (wallDissection.lineChain wallF 0).filter
        (fun e => (wallDissection.tile e.1).edge e.2 ⊆ segment ℝ wallU wallV),
        dist ((wallDissection.tile e.1).pts e.2) ((wallDissection.tile e.1).pts (e.2 + 1))
      = dist wallU wallV) ∧
    (∃ e ∈ wallDissection.lineChain wallF 0,
      (wallDissection.tile e.1).edge e.2 ⊆ segment ℝ wallU wallV) := by
  have h := run_partition wallDissection wallF wallF_ne 0 wallU_ne_wallV
    (P' := mkPt (-1) (-1)) (Q' := mkPt 2 2) (by rw [wallF_pt]; norm_num)
    (by rw [wallF_pt]; norm_num) wallU_mem wallV_mem wall_hS wall_hint wall_hwall
    (fun e _ => not_straddles_of_outside _ wall_left_outside _ _)
    (fun e _ => not_straddles_of_outside _ wall_right_outside _ _)
  refine ⟨h, ?_⟩
  by_contra hne
  push_neg at hne
  have hempty : (wallDissection.lineChain wallF 0).filter
      (fun e => (wallDissection.tile e.1).edge e.2 ⊆ segment ℝ wallU wallV) = ∅ := by
    apply Finset.filter_eq_empty_iff.mpr
    intro e he; exact hne e he
  rw [hempty, Finset.sum_empty] at h
  exact (dist_pos.mpr wallU_ne_wallV).ne h

namespace CSlot

open Erdos634.MarchCoords Erdos634.MarchKills Erdos634.MarchKillsFan Erdos634.MarchInduction
  Erdos634.MarchSlots Erdos634.BaseBetaTargetCoord

noncomputable def lineF (X Y : ℝ) : Plane →ₗ[ℝ] ℝ where
  toFun p := -(Y * p 0) - X * p 1
  map_add' := by intro a b; simp only [PiLp.add_apply]; ring
  map_smul' := by intro c a; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp] theorem lineF_apply (X Y : ℝ) (p : Plane) : lineF X Y p = -(Y * p 0) - X * p 1 := rfl
theorem lineF_pt (X Y u w : ℝ) : lineF X Y (mkPt u w) = -(Y * u) - X * w := by simp

theorem lineF_ne_zero {X Y : ℝ} (hX : X ≠ 0) : lineF X Y ≠ 0 := by
  intro h
  have := congrArg (fun F : Plane →ₗ[ℝ] ℝ => F (mkPt 0 1)) h
  simp only [lineF_pt, LinearMap.zero_apply, mul_zero, neg_zero, mul_one, zero_sub,
    neg_eq_zero] at this
  exact hX this

theorem segment_subset_level (F : Plane →ₗ[ℝ] ℝ) (c : ℝ) {u v : Plane} (hu : F u = c)
    (hv : F v = c) : segment ℝ u v ⊆ {y | F y = c} := by
  rintro y ⟨a, b, ha, hb, hab, rfl⟩
  simp only [Set.mem_setOf_eq, map_add, map_smul, smul_eq_mul, hu, hv]
  rw [← add_mul, hab, one_mul]

theorem lineMap_mkPt (a b c d t : ℝ) :
    AffineMap.lineMap (mkPt a b) (mkPt c d) t = mkPt (a + t * (c - a)) (b + t * (d - b)) := by
  apply plane_ext <;> simp [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] <;> ring

theorem edge_index_of_range {T : Tri} {P Q R : Plane} (hr : Set.range T.pts = {P, Q, R}) :
    ∃ k : Fin 3, (T.edge k = segment ℝ P Q ∨ T.edge k = segment ℝ Q P) ∧
      ∀ k', k' ≠ k → R ∈ T.edge k' := by
  have hP : P ∈ Set.range T.pts := by rw [hr]; simp
  obtain ⟨k₀, hk₀⟩ := hP
  have h3 : ∀ k : Fin 3, k + 2 + 1 = k := by decide
  have h3' : ∀ k : Fin 3, k + 1 + 1 = k + 2 := by decide
  have hcov : ∀ k k' : Fin 3, k' ≠ k → k' = k + 1 ∨ k' = k + 2 := by decide
  have hcov2 : ∀ k k' : Fin 3, k' ≠ k + 2 → k' = k ∨ k' = k + 1 := by decide
  rcases vertex_data_of_range hr hk₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨k₀, Or.inl ?_, ?_⟩
    · simp only [Tri.edge, hk₀, h1]
    · intro k' hk'
      rcases hcov k₀ k' hk' with rfl | rfl
      · simp only [Tri.edge, h3', h2]; exact right_mem_segment ℝ _ _
      · simp only [Tri.edge, h3, h2, hk₀]; exact left_mem_segment ℝ _ _
  · refine ⟨k₀ + 2, Or.inr ?_, ?_⟩
    · simp only [Tri.edge, h3, h2, hk₀]
    · intro k' hk'
      rcases hcov2 k₀ k' hk' with rfl | rfl
      · simp only [Tri.edge, hk₀, h1]; exact right_mem_segment ℝ _ _
      · simp only [Tri.edge, h3', h1, h2]; exact left_mem_segment ℝ _ _

noncomputable abbrev Xc (f : ℝ) : ℝ := f ^ 2 - dBG f / f

noncomputable abbrev Yc (f : ℝ) : ℝ := 1 / f * apexH f

noncomputable abbrev Vpt (x₀ : ℝ) : Plane := mkPt x₀ 0

noncomputable abbrev Apt (x₀ f : ℝ) : Plane := mkPt (x₀ + (dBG f / f - f ^ 2)) (hC f)

noncomputable abbrev Kpt (x₀ f : ℝ) : Plane :=
  mkPt (x₀ - (2 * f ^ 2 - 1) / (2 * f)) (apexH f / (f ^ 2 - 1))

noncomputable abbrev Apt' (x₀ f : ℝ) : Plane :=
  mkPt (x₀ - (2 * f ^ 2 - 1) ^ 2 / (4 * f ^ 2)) ((2 * f ^ 2 - 1) / (2 * f * (f ^ 2 - 1)) * apexH f)

noncomputable abbrev Fc (f : ℝ) : Plane →ₗ[ℝ] ℝ := lineF (Xc f) (Yc f)
noncomputable abbrev cc (x₀ f : ℝ) : ℝ := -(Yc f * x₀)

noncomputable abbrev Opt (x₀ f : ℝ) : Plane :=
  mkPt (x₀ - f / 2) (f ^ 2 / (f ^ 2 - 1) * apexH f)

noncomputable abbrev Ppt (x₀ f : ℝ) : Plane :=
  mkPt (x₀ + (f ^ 2 - 1) / f ^ 2 * dBG f) ((f ^ 2 - 1) / f ^ 2 * apexH f)

section coords
variable {f : ℝ} (hf : 2 ≤ f) (x₀ : ℝ)
include hf

theorem Xc_pos : 0 < Xc f := by
  have hf0 : (0:ℝ) < f := by linarith
  have : Xc f = (f ^ 2 - 1) * (2 * f ^ 2 - 1) / (2 * f ^ 2) := by
    unfold Xc dBG; field_simp; ring
  rw [this]; have : 0 < f ^ 2 - 1 := by nlinarith
  have : 0 < 2 * f ^ 2 - 1 := by nlinarith
  positivity

theorem Yc_pos : 0 < Yc f := by
  have := apexH_pos (by linarith : 1 < f); unfold Yc; positivity

theorem Fc_V : Fc f (Vpt x₀) = cc x₀ f := by simp [lineF_pt]

theorem Fc_A : Fc f (Apt x₀ f) = cc x₀ f := by
  simp only [Fc, Apt, cc, lineF_pt, Xc, Yc, hC]; ring

theorem Fc_K : Fc f (Kpt x₀ f) = cc x₀ f := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have hb : f ^ 2 - 1 ≠ 0 := (by nlinarith : (0:ℝ) < f ^ 2 - 1).ne'
  simp only [Fc, Kpt, cc, lineF_pt, Xc, Yc]; unfold dBG; field_simp; ring

theorem Fc_A' : Fc f (Apt' x₀ f) = cc x₀ f := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have hb : f ^ 2 - 1 ≠ 0 := (by nlinarith : (0:ℝ) < f ^ 2 - 1).ne'
  simp only [Fc, Apt', cc, lineF_pt, Xc, Yc]; unfold dBG; field_simp; ring

theorem Fc_O_lt : Fc f (Opt x₀ f) < cc x₀ f := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have hb : 0 < f ^ 2 - 1 := by nlinarith
  have hh := apexH_pos (by linarith : 1 < f)
  have e : Fc f (Opt x₀ f) - cc x₀ f = -((f ^ 2 - 1) * apexH f) := by
    simp only [Fc, Opt, cc, lineF_pt, Xc, Yc]; unfold dBG; field_simp; ring
  have : 0 < (f ^ 2 - 1) * apexH f := by positivity
  linarith

theorem Fc_P_lt : Fc f (Ppt x₀ f) < cc x₀ f := by
  have hf0 : (0:ℝ) < f := by linarith
  have hb : 0 < f ^ 2 - 1 := by nlinarith
  have hh := apexH_pos (by linarith : 1 < f)
  have hd := dBG_pos (by linarith : 1 < f)
  have hX := Xc_pos hf
  have hY := Yc_pos hf
  have e : Fc f (Ppt x₀ f) - cc x₀ f
      = -((f ^ 2 - 1) / f ^ 2 * (Yc f * dBG f + Xc f * apexH f)) := by
    simp only [Fc, Ppt, cc, lineF_pt]; ring
  have : 0 < (f ^ 2 - 1) / f ^ 2 * (Yc f * dBG f + Xc f * apexH f) := by positivity
  linarith

theorem Fc_B_gt : cc x₀ f < Fc f (mkPt (x₀ - f ^ 2) 0) := by
  have hY := Yc_pos hf
  have e : Fc f (mkPt (x₀ - f ^ 2) 0) - cc x₀ f = Yc f * f ^ 2 := by
    simp only [Fc, cc, lineF_pt]; ring
  have : 0 < Yc f * f ^ 2 := by positivity
  linarith

theorem K_eq_lineMap : Kpt x₀ f = AffineMap.lineMap (Vpt x₀) (Apt x₀ f) (f / (f ^ 2 - 1)) := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have hb : f ^ 2 - 1 ≠ 0 := (by nlinarith : (0:ℝ) < f ^ 2 - 1).ne'
  simp only [Kpt, Vpt, Apt, lineMap_mkPt, hC]
  exact mkPt_congr (by unfold dBG; field_simp; ring) (by field_simp; ring)

theorem A'_eq_lineMap :
    Apt' x₀ f = AffineMap.lineMap (Vpt x₀) (Apt x₀ f) ((2 * f ^ 2 - 1) / (2 * (f ^ 2 - 1))) := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have hb : f ^ 2 - 1 ≠ 0 := (by nlinarith : (0:ℝ) < f ^ 2 - 1).ne'
  simp only [Apt', Vpt, Apt, lineMap_mkPt, hC]
  exact mkPt_congr (by unfold dBG; field_simp; ring) (by field_simp; ring)

theorem V_ne_A : Vpt x₀ ≠ Apt x₀ f := by
  have := hC_pos hf
  exact mkPt_ne_of_snd this.ne

theorem K_ne_A : Kpt x₀ f ≠ Apt x₀ f := by
  have hh := apexH_pos (by linarith : 1 < f)
  have hf0 : (0:ℝ) < f := by linarith
  have hb : 0 < f ^ 2 - 1 := by nlinarith
  refine mkPt_ne_of_snd ?_
  intro h
  simp only [hC] at h
  have h2 := h
  rw [div_eq_iff hb.ne'] at h2
  have h3 : apexH f * f = apexH f * (f ^ 2 - 1) := by
    calc apexH f * f = (1 / f * apexH f * (f ^ 2 - 1)) * f := by rw [← h2]
      _ = apexH f * (f ^ 2 - 1) := by field_simp
  have h4 := mul_left_cancel₀ hh.ne' h3
  nlinarith

theorem K_mem_open : Kpt x₀ f ∈ openSegment ℝ (Vpt x₀) (Apt x₀ f) := by
  have hb : 0 < f ^ 2 - 1 := by nlinarith
  have hlt : f / (f ^ 2 - 1) < 1 := by rw [div_lt_one hb]; nlinarith
  have hpos : 0 < f / (f ^ 2 - 1) := by positivity
  rw [K_eq_lineMap hf]
  have := (mem_openSegment_lineMap_iff (V_ne_A hf x₀) (0:ℝ) (1:ℝ) (f / (f ^ 2 - 1))).mpr
    (mem_openSegment_real_of (by rw [min_eq_left zero_le_one]; exact hpos)
      (by rw [max_eq_right zero_le_one]; exact hlt))
  rwa [lineMap_zero', lineMap_one'] at this

theorem A_mem_open : Apt x₀ f ∈ openSegment ℝ (Kpt x₀ f) (Apt' x₀ f) := by
  have hb : 0 < f ^ 2 - 1 := by nlinarith
  have hlt : f / (f ^ 2 - 1) < 1 := by rw [div_lt_one hb]; nlinarith
  have hgt : 1 < (2 * f ^ 2 - 1) / (2 * (f ^ 2 - 1)) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  rw [K_eq_lineMap hf, A'_eq_lineMap hf]
  have := (mem_openSegment_lineMap_iff (V_ne_A hf x₀) (f / (f ^ 2 - 1))
    ((2 * f ^ 2 - 1) / (2 * (f ^ 2 - 1))) (1:ℝ)).mpr
    (mem_openSegment_real_of (by rw [min_eq_left (by linarith)]; exact hlt)
      (by rw [max_eq_right (by linarith)]; exact hgt))
  rwa [lineMap_one'] at this

theorem dist_K_A : dist (Kpt x₀ f) (Apt x₀ f) = f ^ 2 - 1 - f := by
  have hf1 : 1 < f := by linarith
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have hb : f ^ 2 - 1 ≠ 0 := (by nlinarith : (0:ℝ) < f ^ 2 - 1).ne'
  refine dist_eq_of_sq_eq ?_ dist_nonneg (by nlinarith)
  simp only [Kpt, Apt, hC]
  rw [dist_sq_mkPt]
  have hsq := apexH_sq hf1
  have e : (apexH f / (f ^ 2 - 1) - 1 / f * apexH f) ^ 2
      = ((1 / (f ^ 2 - 1) - 1 / f)) ^ 2 * apexH f ^ 2 := by ring
  rw [e, hsq]; unfold h2 dBG; field_simp; ring

theorem A_mem_target (hx : f ^ 2 ≤ x₀) (hL : x₀ + f ≤ baseLen 1 f) :
    Apt x₀ f ∈ (baseBetaTarget 1 f one_pos (by linarith)).carrier := by
  have hf1 : 1 < f := by linarith
  have hf0 : (0:ℝ) < f := by linarith
  have hd := dBG_pos hf1
  have hL' := baseLen_one f
  have e : Apt x₀ f = mkPt (x₀ + (dBG f / f - f ^ 2)) (1 / f * apexH f) := rfl
  rw [e]
  have h1 : 1 / f * dBG f = dBG f / f := by ring
  have hdd : dBG f / f ≤ 3 / 2 := by
    unfold dBG; rw [div_div, div_le_iff₀ (by positivity)]; nlinarith
  refine mem_target_at_level hf1 (by positivity) ?_ ?_
  · rw [h1]; linarith
  · rw [h1]; nlinarith

theorem K_mem_interior (hx : f ^ 2 ≤ x₀) (hL : x₀ + f ≤ baseLen 1 f) :
    Kpt x₀ f ∈ interior (baseBetaTarget 1 f one_pos (by linarith)).carrier := by
  have hf1 : 1 < f := by linarith
  have hf0 : (0:ℝ) < f := by linarith
  have hb : 0 < f ^ 2 - 1 := by nlinarith
  have hH := height_pos one_pos hf1
  have hL' := baseLen_one f
  have hapexH : apexH f = height 1 f / f := rfl
  refine Erdos634.ChordChartPlanar.mem_interior_carrier_of_dets_pos (target_det_pos one_pos hf1)
    ?_ ?_ ?_
  · have e : det3 (x₀ - (2 * f ^ 2 - 1) / (2 * f)) (apexH f / (f ^ 2 - 1)) (baseLen 1 f) 0
        (baseLen 1 f / 2) (height 1 f)
        = height 1 f * ((baseLen 1 f - x₀) + (f ^ 4 - 3 * f ^ 2 + 1) / (f * (f ^ 2 - 1))) := by
      unfold det3; rw [hapexH, hL']; field_simp; ring
    rw [e]
    have h1 : 0 < (f ^ 4 - 3 * f ^ 2 + 1) / (f * (f ^ 2 - 1)) := by
      apply div_pos _ (by positivity)
      have h4 : 4 ≤ f ^ 2 := by nlinarith
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ f ^ 2 - 4) (by linarith : (0:ℝ) ≤ f ^ 2)]
    have h2 : 0 < baseLen 1 f - x₀ := by linarith
    positivity
  · have e : det3 0 0 (x₀ - (2 * f ^ 2 - 1) / (2 * f)) (apexH f / (f ^ 2 - 1))
        (baseLen 1 f / 2) (height 1 f)
        = height 1 f * ((x₀ * (f ^ 2 - 1) - f ^ 3) / (f ^ 2 - 1)) := by
      unfold det3; rw [hapexH, hL']; field_simp; ring
    rw [e]
    have h1 : 0 < x₀ * (f ^ 2 - 1) - f ^ 3 := by
      have h5 : f ^ 2 * (f ^ 2 - 1) ≤ x₀ * (f ^ 2 - 1) := mul_le_mul_of_nonneg_right hx hb.le
      have h6 : (1:ℝ) ≤ f ^ 2 - f - 1 := by nlinarith
      have h7 : f ^ 2 * 1 ≤ f ^ 2 * (f ^ 2 - f - 1) := mul_le_mul_of_nonneg_left h6 (by positivity)
      nlinarith
    positivity
  · have e : det3 0 0 (baseLen 1 f) 0 (x₀ - (2 * f ^ 2 - 1) / (2 * f)) (apexH f / (f ^ 2 - 1))
        = baseLen 1 f * (apexH f / (f ^ 2 - 1)) := by unfold det3; ring
    rw [e]; have := apexH_pos hf1; have := baseLen_pos one_pos hf1; positivity

theorem flush_blocks :
    openSegment ℝ (Apt x₀ f) (Apt' x₀ f) ⊆ interior (flushFiller (x₀ - f ^ 2 - f) f (by linarith)).carrier := by
  have hf1 : 1 < f := by linarith
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have hb : 0 < f ^ 2 - 1 := by nlinarith
  have hh := apexH_pos hf1
  have hD : 0 < det3 (x₀ - f ^ 2 - f + f) 0 (x₀ - f ^ 2 - f + f + dBG f) (apexH f)
      (x₀ - f ^ 2 - f + dBG f) (apexH f) := by
    have : det3 (x₀ - f ^ 2 - f + f) 0 (x₀ - f ^ 2 - f + f + dBG f) (apexH f)
      (x₀ - f ^ 2 - f + dBG f) (apexH f) = f * apexH f := by unfold det3; ring
    rw [this]; positivity
  have hA : Apt x₀ f ∈ (flushFiller (x₀ - f ^ 2 - f) f hf1).carrier := by
    unfold flushFiller
    refine mem_carrier_of_dets hD ?_ ?_ ?_
    · have e : det3 (x₀ + (dBG f / f - f ^ 2)) (hC f) (x₀ - f ^ 2 - f + f + dBG f) (apexH f)
          (x₀ - f ^ 2 - f + dBG f) (apexH f) = (f - 1) * apexH f := by
        unfold det3 hC; field_simp; ring
      rw [e]; have : (0:ℝ) ≤ f - 1 := by linarith
      positivity
    · have e : det3 (x₀ - f ^ 2 - f + f) 0 (x₀ + (dBG f / f - f ^ 2)) (hC f)
          (x₀ - f ^ 2 - f + dBG f) (apexH f) = apexH f := by
        unfold det3 hC; field_simp; ring
      rw [e]; exact hh.le
    · have e : det3 (x₀ - f ^ 2 - f + f) 0 (x₀ - f ^ 2 - f + f + dBG f) (apexH f)
          (x₀ + (dBG f / f - f ^ 2)) (hC f) = 0 := by
        unfold det3 hC; field_simp; ring
      rw [e]
  have hA' : Apt' x₀ f ∈ interior (flushFiller (x₀ - f ^ 2 - f) f hf1).carrier := by
    unfold flushFiller
    refine Erdos634.ChordChartPlanar.mem_interior_carrier_of_dets_pos hD ?_ ?_ ?_
    · have e : det3 (x₀ - (2 * f ^ 2 - 1) ^ 2 / (4 * f ^ 2))
          ((2 * f ^ 2 - 1) / (2 * f * (f ^ 2 - 1)) * apexH f)
          (x₀ - f ^ 2 - f + f + dBG f) (apexH f) (x₀ - f ^ 2 - f + dBG f) (apexH f)
          = apexH f * (2 * f ^ 3 - 2 * f ^ 2 - 2 * f + 1) / (2 * (f ^ 2 - 1)) := by
        unfold det3 dBG; field_simp; ring
      rw [e]; have : 0 < 2 * f ^ 3 - 2 * f ^ 2 - 2 * f + 1 := by nlinarith
      positivity
    · have e : det3 (x₀ - f ^ 2 - f + f) 0 (x₀ - (2 * f ^ 2 - 1) ^ 2 / (4 * f ^ 2))
          ((2 * f ^ 2 - 1) / (2 * f * (f ^ 2 - 1)) * apexH f)
          (x₀ - f ^ 2 - f + dBG f) (apexH f) = apexH f / 2 := by
        unfold det3 dBG; field_simp; ring
      rw [e]; positivity
    · have e : det3 (x₀ - f ^ 2 - f + f) 0 (x₀ - f ^ 2 - f + f + dBG f) (apexH f)
          (x₀ - (2 * f ^ 2 - 1) ^ 2 / (4 * f ^ 2))
          ((2 * f ^ 2 - 1) / (2 * f * (f ^ 2 - 1)) * apexH f)
          = f ^ 2 * apexH f / (2 * (f ^ 2 - 1)) := by
        unfold det3 dBG; field_simp; ring
      rw [e]; positivity
  exact (flushFiller (x₀ - f ^ 2 - f) f hf1).convex.openSegment_closure_interior_subset_interior
    (subset_closure hA) hA'

theorem offset_blocks :
    openSegment ℝ (Apt x₀ f) (Apt' x₀ f) ⊆ interior (offsetFiller (x₀ - f ^ 2 - f) f (by linarith)).carrier := by
  have hf1 : 1 < f := by linarith
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have hb : 0 < f ^ 2 - 1 := by nlinarith
  have hh := apexH_pos hf1
  have hD : 0 < det3 (x₀ - f ^ 2 - f + f) 0
      (x₀ - f ^ 2 - f + f + (f ^ 2 - 1) / f ^ 2 * dBG f) ((f ^ 2 - 1) / f ^ 2 * apexH f)
      (x₀ - f ^ 2 - f + f + f ^ 2 / (f ^ 2 - 1) * (dBG f - f)) (f ^ 2 / (f ^ 2 - 1) * apexH f) := by
    have : det3 (x₀ - f ^ 2 - f + f) 0
      (x₀ - f ^ 2 - f + f + (f ^ 2 - 1) / f ^ 2 * dBG f) ((f ^ 2 - 1) / f ^ 2 * apexH f)
      (x₀ - f ^ 2 - f + f + f ^ 2 / (f ^ 2 - 1) * (dBG f - f)) (f ^ 2 / (f ^ 2 - 1) * apexH f)
        = f * apexH f := by unfold det3; field_simp; ring
    rw [this]; positivity
  have hA : Apt x₀ f ∈ (offsetFiller (x₀ - f ^ 2 - f) f hf1).carrier := by
    unfold offsetFiller
    refine mem_carrier_of_dets hD ?_ ?_ ?_
    · have e : det3 (x₀ + (dBG f / f - f ^ 2)) (hC f)
          (x₀ - f ^ 2 - f + f + (f ^ 2 - 1) / f ^ 2 * dBG f) ((f ^ 2 - 1) / f ^ 2 * apexH f)
          (x₀ - f ^ 2 - f + f + f ^ 2 / (f ^ 2 - 1) * (dBG f - f)) (f ^ 2 / (f ^ 2 - 1) * apexH f)
          = f * apexH f * (f ^ 2 - f - 1) / (f ^ 2 - 1) := by
        unfold det3 hC dBG; field_simp; ring
      rw [e]; have : (0:ℝ) ≤ f ^ 2 - f - 1 := by nlinarith
      positivity
    · have e : det3 (x₀ - f ^ 2 - f + f) 0 (x₀ + (dBG f / f - f ^ 2)) (hC f)
          (x₀ - f ^ 2 - f + f + f ^ 2 / (f ^ 2 - 1) * (dBG f - f)) (f ^ 2 / (f ^ 2 - 1) * apexH f)
          = f ^ 2 * apexH f / (f ^ 2 - 1) := by
        unfold det3 hC dBG; field_simp; ring
      rw [e]; positivity
    · have e : det3 (x₀ - f ^ 2 - f + f) 0
          (x₀ - f ^ 2 - f + f + (f ^ 2 - 1) / f ^ 2 * dBG f) ((f ^ 2 - 1) / f ^ 2 * apexH f)
          (x₀ + (dBG f / f - f ^ 2)) (hC f) = 0 := by
        unfold det3 hC dBG; field_simp; ring
      rw [e]
  have hA' : Apt' x₀ f ∈ interior (offsetFiller (x₀ - f ^ 2 - f) f hf1).carrier := by
    unfold offsetFiller
    refine Erdos634.ChordChartPlanar.mem_interior_carrier_of_dets_pos hD ?_ ?_ ?_
    · have e : det3 (x₀ - (2 * f ^ 2 - 1) ^ 2 / (4 * f ^ 2))
          ((2 * f ^ 2 - 1) / (2 * f * (f ^ 2 - 1)) * apexH f)
          (x₀ - f ^ 2 - f + f + (f ^ 2 - 1) / f ^ 2 * dBG f) ((f ^ 2 - 1) / f ^ 2 * apexH f)
          (x₀ - f ^ 2 - f + f + f ^ 2 / (f ^ 2 - 1) * (dBG f - f)) (f ^ 2 / (f ^ 2 - 1) * apexH f)
          = apexH f * (2 * f ^ 3 - 2 * f ^ 2 - 2 * f + 1) / (2 * (f ^ 2 - 1)) := by
        unfold det3 dBG; field_simp; ring
      rw [e]; have : 0 < 2 * f ^ 3 - 2 * f ^ 2 - 2 * f + 1 := by nlinarith
      positivity
    · have e : det3 (x₀ - f ^ 2 - f + f) 0 (x₀ - (2 * f ^ 2 - 1) ^ 2 / (4 * f ^ 2))
          ((2 * f ^ 2 - 1) / (2 * f * (f ^ 2 - 1)) * apexH f)
          (x₀ - f ^ 2 - f + f + f ^ 2 / (f ^ 2 - 1) * (dBG f - f)) (f ^ 2 / (f ^ 2 - 1) * apexH f)
          = f ^ 2 * apexH f / (2 * (f ^ 2 - 1)) := by
        unfold det3 dBG; field_simp; ring
      rw [e]; positivity
    · have e : det3 (x₀ - f ^ 2 - f + f) 0
          (x₀ - f ^ 2 - f + f + (f ^ 2 - 1) / f ^ 2 * dBG f) ((f ^ 2 - 1) / f ^ 2 * apexH f)
          (x₀ - (2 * f ^ 2 - 1) ^ 2 / (4 * f ^ 2))
          ((2 * f ^ 2 - 1) / (2 * f * (f ^ 2 - 1)) * apexH f) = apexH f / 2 := by
        unfold det3 dBG; field_simp; ring
      rw [e]; positivity
  exact (offsetFiller (x₀ - f ^ 2 - f) f hf1).convex.openSegment_closure_interior_subset_interior
    (subset_closure hA) hA'

end coords

theorem bOverMSet_eq (x₀ f : ℝ) : bOverMSet x₀ f = {Vpt x₀, Kpt x₀ f, Opt x₀ f} := by
  unfold bOverMSet; exact congrArg (insert _) (Set.pair_comm _ _)

theorem cSplitSet_eq (x₀ f : ℝ) : cSplitSet x₀ f = {Vpt x₀, Kpt x₀ f, Ppt x₀ f} := rfl

theorem cSlot_range_eq {f : ℝ} (hf : 1 < f) (x₀ : ℝ) :
    Set.range (cSlotTile (x₀ - f ^ 2) f hf).pts = {Vpt x₀, Apt x₀ f, mkPt (x₀ - f ^ 2) 0} := by
  rw [left_cSlot hf]; exact congrArg (insert _) (Set.pair_comm _ _)

theorem cslot_run_kill {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    {n : ℕ} (hn : (n : ℝ) = f) (hn3 : 3 ≤ n)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    {x₀ : ℝ} (hx : f ^ 2 ≤ x₀) (hL : x₀ + f ≤ baseLen 1 f)
    {i l m : Fin N}
    (hi : Set.range (D.tile i).pts = Set.range (cSlotTile (x₀ - f ^ 2) f (by linarith)).pts)
    {W : Plane} (hW : Fc f W < cc x₀ f)
    (hl : Set.range (D.tile l).pts = {Vpt x₀, Kpt x₀ f, W})
    (hm : openSegment ℝ (Apt x₀ f) (Apt' x₀ f) ⊆ interior (D.tile m).carrier) : False := by
  classical
  have hf1 : 1 < f := by linarith
  have hX := Xc_pos hf
  have hF : Fc f ≠ 0 := lineF_ne_zero hX.ne'
  have hFV := Fc_V hf x₀
  have hFA := Fc_A hf x₀
  have hFK := Fc_K hf x₀
  have hFA' := Fc_A' hf x₀
  have hKA := K_ne_A hf x₀
  have hVA := V_ne_A hf x₀
  have hKopen := K_mem_open hf x₀
  have hAopen := A_mem_open hf x₀
  
  rw [cSlot_range_eq hf1] at hi
  obtain ⟨ki, hki, -⟩ := edge_index_of_range hi
  have hVA_edge : segment ℝ (Vpt x₀) (Apt x₀ f) ⊆ (D.tile i).edge ki := by
    rcases hki with h | h
    · rw [h]
    · rw [h, segment_symm]
  
  obtain ⟨kl, hkl, hklW⟩ := edge_index_of_range hl
  have hVK_edge : (D.tile l).edge kl = segment ℝ (Vpt x₀) (Kpt x₀ f) := by
    rcases hkl with h | h
    · exact h
    · rw [h, segment_symm]
  have hle_l : ∀ y ∈ (D.tile l).carrier, Fc f y ≤ cc x₀ f := by
    refine (D.tile l).carrier_subset_halfplane _ _ ?_
    intro idx
    have hmem : (D.tile l).pts idx ∈ ({Vpt x₀, Kpt x₀ f, W} : Set Plane) := hl ▸ ⟨idx, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h <;> rw [h]
    · exact hFV.le
    · exact hFK.le
    · exact hW.le
  have hE_l : ∀ y ∈ (D.tile l).edge kl, Fc f y = cc x₀ f := by
    rw [hVK_edge]; exact fun y hy => segment_subset_level _ _ hFV hFK hy
  
  have hS : segment ℝ (Kpt x₀ f) (Apt x₀ f) ⊆ {y | Fc f y = cc x₀ f} :=
    segment_subset_level _ _ hFK hFA
  have hKA_sub : segment ℝ (Kpt x₀ f) (Apt x₀ f) ⊆ segment ℝ (Vpt x₀) (Apt x₀ f) :=
    (convex_segment _ _).segment_subset (openSegment_subset_segment ℝ _ _ hKopen)
      (right_mem_segment ℝ _ _)
  have hint : openSegment ℝ (Kpt x₀ f) (Apt x₀ f) ⊆ interior D.target.carrier := by
    rw [htgt]
    exact (baseBetaTarget 1 f one_pos hf1).convex.openSegment_interior_closure_subset_interior
      (K_mem_interior hf x₀ hx hL) (subset_closure (A_mem_target hf x₀ hx hL))
  have hwall : ∀ y ∈ openSegment ℝ (Kpt x₀ f) (Apt x₀ f), ∀ j, y ∉ interior (D.tile j).carrier := by
    intro y hy j
    exact D.edge_point_not_interior (hVA_edge (hKA_sub (openSegment_subset_segment ℝ _ _ hy))) j
  
  have hP : ∀ e ∈ D.lineChain (Fc f) (cc x₀ f),
      ¬ Straddles ((D.tile e.1).edge e.2) (Vpt x₀) (Kpt x₀ f) (Apt x₀ f) := by
    intro e he
    by_cases hel : e.1 = l
    · by_cases hek : e.2 = kl
      · have heq : e = (l, kl) := Prod.ext hel hek
        rw [heq]
        exact not_straddles_extension (Fc f) hF (cc x₀ f) hKA hFK hFA hFV hKopen
          (by rw [hVK_edge])
      · exfalso
        have hWe : W ∈ (D.tile e.1).edge e.2 := by rw [hel]; exact hklW e.2 hek
        have := D.lineChain_edge_subset he W hWe
        linarith
    · exact not_straddles_of_sameside_edge D.toDissection (Fc f) hF (cc x₀ f) hKA hFK hFA hFV
        hKopen hle_l hE_l (by rw [hVK_edge]) he (fun h => hel (by rw [h]))
  have hm' : openSegment ℝ (Apt' x₀ f) (Apt x₀ f) ⊆ interior (D.tile m).carrier := by
    rw [openSegment_symm]; exact hm
  have hQ : ∀ e ∈ D.lineChain (Fc f) (cc x₀ f),
      ¬ Straddles ((D.tile e.1).edge e.2) (Apt' x₀ f) (Apt x₀ f) (Kpt x₀ f) :=
    fun e _ => not_straddles_of_interior D.toDissection hm' e.1 e.2
  exact run_b_sub_a_dies D hM hn hn3 (Fc f) hF (cc x₀ f) hKA hFV hFA' hKopen hAopen hS hint hwall
    hP hQ (dist_K_A hf x₀)

def FillerAtB {N : ℕ} (D : CongruentDissection N) (f x₀ : ℝ) (hf : 1 < f) (m : Fin N) : Prop :=
  Set.range (D.tile m).pts = Set.range (flushFiller (x₀ - f ^ 2 - f) f hf).pts ∨
  Set.range (D.tile m).pts = Set.range (offsetFiller (x₀ - f ^ 2 - f) f hf).pts

theorem filler_blocks {N : ℕ} (D : CongruentDissection N) {f : ℝ} (hf : 2 ≤ f) (x₀ : ℝ)
    {m : Fin N} (hm : FillerAtB D f x₀ (by linarith) m) :
    openSegment ℝ (Apt x₀ f) (Apt' x₀ f) ⊆ interior (D.tile m).carrier := by
  have hf1 : 1 < f := by linarith
  rcases hm with h | h
  · have hc : (D.tile m).carrier = (flushFiller (x₀ - f ^ 2 - f) f hf1).carrier := by
      unfold Tri.carrier; rw [h]
    rw [hc]; exact flush_blocks hf x₀
  · have hc : (D.tile m).carrier = (offsetFiller (x₀ - f ^ 2 - f) f hf1).carrier := by
      unfold Tri.carrier; rw [h]
    rw [hc]; exact offset_blocks hf x₀

theorem bOverM_dies {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    {n : ℕ} (hn : (n : ℝ) = f) (hn3 : 3 ≤ n)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    {x₀ : ℝ} (hx : f ^ 2 ≤ x₀) (hL : x₀ + f ≤ baseLen 1 f) {i l m : Fin N}
    (hi : Set.range (D.tile i).pts = Set.range (cSlotTile (x₀ - f ^ 2) f (by linarith)).pts)
    (hl : Set.range (D.tile l).pts = bOverMSet x₀ f)
    (hm : FillerAtB D f x₀ (by linarith) m) : False :=
  cslot_run_kill D hf hn hn3 htgt hM hx hL hi (Fc_O_lt hf x₀) (by rw [hl, bOverMSet_eq])
    (filler_blocks D hf x₀ hm)

theorem cSplit_dies {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    {n : ℕ} (hn : (n : ℝ) = f) (hn3 : 3 ≤ n)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    {x₀ : ℝ} (hx : f ^ 2 ≤ x₀) (hL : x₀ + f ≤ baseLen 1 f) {i l m : Fin N}
    (hi : Set.range (D.tile i).pts = Set.range (cSlotTile (x₀ - f ^ 2) f (by linarith)).pts)
    (hl : Set.range (D.tile l).pts = cSplitSet x₀ f)
    (hm : FillerAtB D f x₀ (by linarith) m) : False :=
  cslot_run_kill D hf hn hn3 htgt hM hx hL hi (Fc_P_lt hf x₀) (by rw [hl, cSplitSet_eq])
    (filler_blocks D hf x₀ hm)

theorem junction_c_a_run {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    {n : ℕ} (hn : (n : ℝ) = f) (hn3 : 3 ≤ n)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    (hA : AngleData α β γ) {x₀ : ℝ} (hx : f ^ 2 ≤ x₀) (hxL : x₀ < baseLen 1 f)
    (hL : x₀ + f ≤ baseLen 1 f)
    {i j m : Fin N}
    (hi : Set.range (D.tile i).pts = Set.range (cSlotTile (x₀ - f ^ 2) f (by linarith)).pts)
    (hm : FillerAtB D f x₀ (by linarith) m)
    {k m' : Fin 3} (hkm : k ≠ m')
    (hk : (D.tile j).pts k = mkPt x₀ 0) (hm' : (D.tile j).pts m' = mkPt (x₀ + f) 0) :
    (Set.range (D.tile j).pts = Set.range (aTileGB x₀ f (by linarith)).pts ∧
      ∃ l : Fin N, l ≠ i ∧ l ≠ j ∧ (D.tile l).localAngle (mkPt x₀ 0) = β ∧
        (∀ l', (D.tile l').localAngle (mkPt x₀ 0) = β → l' = l) ∧
        Set.range (D.tile l).pts = bCapMSet x₀ f) ∨
    (Set.range (D.tile j).pts = Set.range (aTileBG x₀ f (by linarith)).pts ∧
      ((∃ l : Fin N, l ≠ i ∧ l ≠ j ∧ (D.tile l).localAngle (mkPt x₀ 0) = γ ∧
        (∀ l', (D.tile l').localAngle (mkPt x₀ 0) = γ → l' = l) ∧
        Set.range (D.tile l).pts = cCapSet x₀ f) ∨
       (({n | (D.tile n).localAngle (mkPt x₀ 0) = α} : Finset (Fin N)).card = 3 ∧
        ({n | (D.tile n).localAngle (mkPt x₀ 0) = β} : Finset (Fin N)).card = 2 ∧
        ({n | (D.tile n).localAngle (mkPt x₀ 0) = γ} : Finset (Fin N)).card = 0))) := by
  have hx0 : 0 < x₀ := by nlinarith
  rcases junction_c_a D hf htgt hM hA hx0 hxL hi hkm hk hm' with
    ⟨hj, l, hli, hlj, hl, huniq, hcap | hover⟩ | ⟨hj, ⟨l, hli, hlj, hl, huniq, hcap | hsplit⟩ | hfan⟩
  · exact Or.inl ⟨hj, l, hli, hlj, hl, huniq, hcap⟩
  · exact absurd hover (fun h => bOverM_dies D hf hn hn3 htgt hM hx hL hi h hm)
  · exact Or.inr ⟨hj, Or.inl ⟨l, hli, hlj, hl, huniq, hcap⟩⟩
  · exact absurd hsplit (fun h => cSplit_dies D hf hn hn3 htgt hM hx hL hi h hm)
  · exact Or.inr ⟨hj, Or.inr hfan⟩

theorem config_f4 :
    Kpt 20 4 = mkPt (129 / 8) (apexH 4 / 15) ∧
    dist (Kpt 20 4) (Apt 20 4) = 11 ∧
    Kpt 20 4 ∈ interior (baseBetaTarget 1 4 one_pos (by norm_num)).carrier ∧
    (∀ k, (cSlotTile 4 4 (by norm_num)).pts k ∈ (baseBetaTarget 1 4 one_pos (by norm_num)).carrier) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Kpt; exact mkPt_congr (by norm_num) (by norm_num)
  · have := dist_K_A (f := 4) (by norm_num) 20; rw [this]; norm_num
  · exact K_mem_interior (f := 4) (by norm_num) 20 (by norm_num) (by rw [baseLen_one]; norm_num)
  · exact (cslot_config_in_target (f := 4) (by norm_num) (x := 4) (by norm_num)
      (by rw [baseLen_one]; unfold dBG; norm_num)).1

end CSlot

end Erdos634.RunPartition
end PackMod_38_01

section PackMod_38_02
namespace Erdos634.Draft.HalfTurnR3R4

def InS (e f b x : ℕ) : Prop := ∃ na nb nc : ℕ, na * (e * f) + nb * b + nc * f ^ 2 = x

def nStar (f b : ℕ) : ℕ := f * b / f ^ 2

def dStar (f b : ℕ) : ℕ := f * b - nStar f b * f ^ 2

def rho (e f : ℕ) : ℤ := (HMod.hMod ((-(e : ℤ) ^ 2)) ((f : ℤ)))

theorem b_pos {e f b : ℕ} (hef : e < f) (hb : b + e ^ 2 = f ^ 2) : 0 < b := by
  have : e ^ 2 < f ^ 2 := Nat.pow_lt_pow_left hef (by norm_num)
  omega

theorem b_pinning {e f b na nb nc na' nb' nc' x : ℕ} (hcop : Nat.Coprime e f) (hef : e < f)
    (hb : b + e ^ 2 = f ^ 2)
    (h1 : na * (e * f) + nb * b + nc * f ^ 2 = x)
    (h2 : na' * (e * f) + nb' * b + nc' * f ^ 2 = x)
    (hx : x < f * b) : nb = nb' := by
  have hbpos := b_pos hef hb
  have hnb : nb < f := by
    have : nb * b < f * b := by
      have : nb * b ≤ x := by rw [← h1]; omega
      omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hnb' : nb' < f := by
    have : nb' * b < f * b := by
      have : nb' * b ≤ x := by rw [← h2]; omega
      omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hbz : (b : ℤ) = (f : ℤ) ^ 2 - (e : ℤ) ^ 2 := by
    have := congrArg (Nat.cast : ℕ → ℤ) hb
    push_cast at this; linarith
  have h1z : ((x : ℕ) : ℤ) = (na : ℤ) * ((e : ℤ) * f) + (nb : ℤ) * ((f : ℤ) ^ 2 - (e : ℤ) ^ 2)
      + (nc : ℤ) * (f : ℤ) ^ 2 := by
    rw [← hbz, ← h1]; push_cast; ring
  have h2z : ((x : ℕ) : ℤ) = (na' : ℤ) * ((e : ℤ) * f) + (nb' : ℤ) * ((f : ℤ) ^ 2 - (e : ℤ) ^ 2)
      + (nc' : ℤ) * (f : ℤ) ^ 2 := by
    rw [← hbz, ← h2]; push_cast; ring
  have r1 := WallStraddle.residue_mod_f (na : ℤ) nb nc e f x h1z
  have r2 := WallStraddle.residue_mod_f (na' : ℤ) nb' nc' e f x h2z
  have hd : (f : ℤ) ∣ ((nb : ℤ) - nb') * (e : ℤ) ^ 2 := by
    have := dvd_sub r1 r2
    have hrw : ((x : ℤ) + (nb : ℤ) * (e : ℤ) ^ 2 - ((x : ℤ) + (nb' : ℤ) * (e : ℤ) ^ 2))
        = ((nb : ℤ) - nb') * (e : ℤ) ^ 2 := by ring
    rwa [hrw] at this
  have hcopz : IsCoprime (f : ℤ) ((e : ℤ) ^ 2) := by
    have : IsCoprime (f : ℤ) (e : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop.symm
    exact this.pow_right
  obtain ⟨k, hk⟩ := hcopz.dvd_of_dvd_mul_right hd
  have hlt1 : (nb : ℤ) < f := by exact_mod_cast hnb
  have hlt2 : (nb' : ℤ) < f := by exact_mod_cast hnb'
  have hn1 : (0 : ℤ) ≤ nb := Int.natCast_nonneg _
  have hn2 : (0 : ℤ) ≤ nb' := Int.natCast_nonneg _
  rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
  · exfalso
    have : (f : ℤ) * k ≤ (f : ℤ) * (-1) := by
      apply mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith
  · subst hk0
    have : (nb : ℤ) = nb' := by linarith
    exact_mod_cast this
  · exfalso
    have : (f : ℤ) * 1 ≤ (f : ℤ) * k := by
      apply mul_le_mul_of_nonneg_left (by omega) (by omega)
    linarith

theorem b_pinning_window_sharp (e f b : ℕ) (hef : e ≤ f) (hb : b + e ^ 2 = f ^ 2) :
    0 * (e * f) + f * b + 0 * f ^ 2 = f * b ∧
    (f - e) * (e * f) + 0 * b + (f - e) * f ^ 2 = f * b :=
  ⟨by ring, Inflation.b_side_alt_word_at_f e f b hef hb⟩

theorem nStar_mul_le (f b : ℕ) : nStar f b * f ^ 2 ≤ f * b := Nat.div_mul_le_self _ _

theorem dStar_eq_mod (f b : ℕ) : dStar f b = (HMod.hMod (f * b) (f ^ 2)) := by
  unfold dStar nStar
  have h := Nat.div_add_mod (f * b) (f ^ 2)
  rw [Nat.mul_comm (f ^ 2)] at h
  exact Nat.sub_eq_of_eq_add (by rw [Nat.add_comm]; exact h.symm)

theorem dStar_eq_f_mul_mod (f b : ℕ) : dStar f b = f * ((HMod.hMod (b) (f))) := by
  rw [dStar_eq_mod, sq, Nat.mul_mod_mul_left]

theorem mod_f_eq_rho {e f b : ℕ} (hb : b + e ^ 2 = f ^ 2) : (((HMod.hMod (b) (f)) : ℕ) : ℤ) = rho e f := by
  unfold rho
  have hbz : (b : ℤ) = -(e : ℤ) ^ 2 + (f : ℤ) * f := by
    have := congrArg (Nat.cast : ℕ → ℤ) hb
    push_cast at this; nlinarith
  rw [Int.natCast_mod, hbz, Int.add_mul_emod_self_left]

theorem dStar_eq_f_rho {e f b : ℕ} (hb : b + e ^ 2 = f ^ 2) :
    (dStar f b : ℤ) = (f : ℤ) * rho e f := by
  rw [dStar_eq_f_mul_mod, ← mod_f_eq_rho hb]; push_cast; ring

theorem dStar_not_mem {e f b : ℕ} (hcop : Nat.Coprime e f) (he : 2 ≤ e) (hef : e + 2 ≤ f)
    (hb : b + e ^ 2 = f ^ 2) : ¬ InS e f b (dStar f b) := by
  rintro ⟨na, nb, nc, h⟩
  rw [dStar_eq_f_mul_mod] at h
  have hf0 : 0 < f := by omega
  have hrf : (HMod.hMod (b) (f)) < f := Nat.mod_lt _ hf0
  have hdiv := Nat.mod_add_div b f
  have hbf : f < b := by nlinarith
  have hnb : nb = 0 := by
    have h3 : f ∣ na * (e * f) + nc * f ^ 2 :=
      Nat.dvd_add ⟨na * e, by ring⟩ ⟨nc * f, by ring⟩
    have h4 : f ∣ na * (e * f) + nc * f ^ 2 + nb * b := by
      have : na * (e * f) + nc * f ^ 2 + nb * b = f * ((HMod.hMod (b) (f))) := by omega
      rw [this]; exact dvd_mul_right f _
    have h5 : f ∣ nb * b := (Nat.dvd_add_right h3).mp h4
    have h6 : f ∣ nb := Inflation.f_dvd_nb e f b nb hcop hb (by exact_mod_cast h5)
    rcases Nat.eq_zero_or_pos nb with h0 | h0
    · exact h0
    · exfalso
      have hge : f ≤ nb := Nat.le_of_dvd h0 h6
      have k1 : f * b ≤ nb * b := Nat.mul_le_mul_right _ hge
      have k2 : f * ((HMod.hMod (b) (f))) < f * b := Nat.mul_lt_mul_of_pos_left (by omega) hf0
      omega
  subst hnb
  have hnc : nc = 0 := by
    by_contra hc
    have k1 : f ^ 2 ≤ nc * f ^ 2 := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hc)
    have k2 : f * ((HMod.hMod (b) (f))) < f ^ 2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left hrf hf0
    omega
  subst hnc
  have hr_eq : na * e = (HMod.hMod (b) (f)) := by
    have : f * (na * e) = f * ((HMod.hMod (b) (f))) := by rw [← h]; ring
    exact Nat.eq_of_mul_eq_mul_left hf0 this
  have h9 : f * (b / f) + e * (na + e) = f * f := by
    have k1 : e * (na + e) = na * e + e ^ 2 := by ring
    have k2 : f ^ 2 = f * f := sq f
    omega
  have h8 : f ∣ e * (na + e) := by
    have : f ∣ f * (b / f) + e * (na + e) := by rw [h9]; exact dvd_mul_right f f
    exact (Nat.dvd_add_right (dvd_mul_right f _)).mp this
  have h10 : f ∣ na + e := Nat.Coprime.dvd_of_dvd_mul_left hcop.symm h8
  have h11 : f ≤ na + e := Nat.le_of_dvd (by omega) h10
  have hz1 : ((na : ℤ) * e) < f := by
    have : na * e < f := by omega
    exact_mod_cast this
  have hz2 : (f : ℤ) ≤ na + e := by exact_mod_cast h11
  have hz3 : (e : ℤ) + 2 ≤ f := by exact_mod_cast hef
  have hz4 : (2 : ℤ) ≤ e := by exact_mod_cast he
  nlinarith [mul_nonneg (sub_nonneg.mpr hz2) (by linarith : (0 : ℤ) ≤ e),
    mul_nonneg (by linarith : (0 : ℤ) ≤ f - e - 2) (by linarith : (0 : ℤ) ≤ e - 1)]

theorem dStar_mem_edge_cases :
    dStar 5 24 = 20 ∧ InS 1 5 24 20 ∧ dStar 5 9 = 20 ∧ InS 4 5 9 20 ∧
    dStar 7 48 = 42 ∧ InS 1 7 48 42 ∧ dStar 7 13 = 42 ∧ InS 6 7 13 42 := by
  refine ⟨by decide, ⟨4, 0, 0, by norm_num⟩, by decide, ⟨1, 0, 0, by norm_num⟩,
    by decide, ⟨6, 0, 0, by norm_num⟩, by decide, ⟨1, 0, 0, by norm_num⟩⟩

theorem nStar_lt {e f b : ℕ} (he : 1 ≤ e) (hef : e < f) (hb : b + e ^ 2 = f ^ 2) :
    nStar f b < f := by
  have h1 := nStar_mul_le f b
  have hbf : b < f ^ 2 := by have : 0 < e ^ 2 := by positivity
                             omega
  have hf0 : 0 < f := by omega
  have h2 : f * b < f * f ^ 2 := Nat.mul_lt_mul_of_pos_left hbf hf0
  have h3 : nStar f b * f ^ 2 < f * f ^ 2 := lt_of_le_of_lt h1 h2
  exact Nat.lt_of_mul_lt_mul_right h3

theorem r3_kill_below {e f b n ta tb tc na nb nc x0 : ℕ} (hcop : Nat.Coprime e f) (hef : e < f)
    (hb : b + e ^ 2 = f ^ 2) (hn : n = nStar f b)
    (hnear : n * f ^ 2 + (ta * (e * f) + tb * b + tc * f ^ 2) = x0)
    (hfar : na * (e * f) + nb * b + nc * f ^ 2 = x0) (hfarb : 1 ≤ nb)
    (hx0 : x0 < f * b) (hd : dStar f b < b) : False := by
  have hpin : tb = nb := b_pinning (na := ta) (nb := tb) (nc := tc + n) (x := x0) hcop hef hb
    (by rw [← hnear]; ring) hfar hx0
  have hle := nStar_mul_le f b
  have hds : dStar f b = f * b - nStar f b * f ^ 2 := rfl
  subst hn
  have : b ≤ tb * b := Nat.le_mul_of_pos_left b (by omega)
  omega

theorem r3_kill_at_base {e f b n ta tb tc : ℕ} (hcop : Nat.Coprime e f) (he : 2 ≤ e)
    (hef : e + 2 ≤ f) (hb : b + e ^ 2 = f ^ 2) (hn : n = nStar f b)
    (hnear : n * f ^ 2 + (ta * (e * f) + tb * b + tc * f ^ 2) = f * b) : False := by
  apply dStar_not_mem hcop he hef hb
  refine ⟨ta, tb, tc, ?_⟩
  have hle := nStar_mul_le f b
  unfold dStar; subst hn; omega

theorem r3_kill {e f b n ta tb tc na nb nc x0 : ℕ} (hcop : Nat.Coprime e f) (he : 2 ≤ e)
    (hef : e + 2 ≤ f) (hb : b + e ^ 2 = f ^ 2) (hn : n = nStar f b)
    (hnear : n * f ^ 2 + (ta * (e * f) + tb * b + tc * f ^ 2) = x0)
    (hfar : na * (e * f) + nb * b + nc * f ^ 2 = x0) (hfarb : 1 ≤ nb)
    (hx0 : x0 ≤ f * b) (hd : dStar f b < b) : False := by
  rcases Nat.lt_or_eq_of_le hx0 with h | h
  · exact r3_kill_below hcop (by omega) hb hn hnear hfar hfarb h hd
  · subst h; exact r3_kill_at_base hcop he hef hb hn hnear

theorem r3_kill_bpiercer {e f b n ta tb tc na nb nc x0 : ℕ} (hcop : Nat.Coprime e f)
    (he : 2 ≤ e) (hef : e + 2 ≤ f) (hb : b + e ^ 2 = f ^ 2) (hn : n = nStar f b)
    (hnear : n * f ^ 2 + (ta * (e * f) + tb * b + tc * f ^ 2) = x0)
    (hfar : na * (e * f) + nb * b + nc * f ^ 2 = x0) (hfarb : 2 ≤ nb)
    (hx0 : x0 ≤ f * b) (hd : dStar f b < 2 * b) : False := by
  rcases Nat.lt_or_eq_of_le hx0 with h | h
  · have hpin : tb = nb :=
      b_pinning (na := ta) (nb := tb) (nc := tc + n) (x := x0) hcop (by omega) hb
        (by rw [← hnear]; ring) hfar h
    have hle := nStar_mul_le f b
    have hds : dStar f b = f * b - nStar f b * f ^ 2 := rfl
    subst hn
    have : 2 * b ≤ tb * b := Nat.mul_le_mul_right b (by omega)
    omega
  · subst h; exact r3_kill_at_base hcop he hef hb hn hnear

theorem dStar_lt_c (f b : ℕ) (hf : 0 < f) : dStar f b < f ^ 2 := by
  rw [dStar_eq_mod]; exact Nat.mod_lt _ (by positivity)

theorem r3_kill_bpiercer_rung2 {e f b n ta tb tc na nb nc x0 t : ℕ} (hcop : Nat.Coprime e f)
    (he : 2 ≤ e) (hef : e + 2 ≤ f) (hb : b + e ^ 2 = f ^ 2) (hn : n = nStar f b)
    (hnear : n * f ^ 2 + (ta * (e * f) + tb * b + tc * f ^ 2) = x0)
    (hfar : na * (e * f) + nb * b + nc * f ^ 2 = x0) (ht : t + 2 ≤ nb)
    (htc : f ^ 2 < (t + 2) * b) (hx0 : x0 ≤ f * b) : False := by
  rcases Nat.lt_or_eq_of_le hx0 with h | h
  · have hpin : tb = nb :=
      b_pinning (na := ta) (nb := tb) (nc := tc + n) (x := x0) hcop (by omega) hb
        (by rw [← hnear]; ring) hfar h
    have hdc := dStar_lt_c f b (by omega)
    have hle := nStar_mul_le f b
    have hds : dStar f b = f * b - nStar f b * f ^ 2 := rfl
    subst hn
    have : (t + 2) * b ≤ tb * b := Nat.mul_le_mul_right b (by omega)
    omega
  · subst h; exact r3_kill_at_base hcop he hef hb hn hnear

theorem rung2_core {e f b x : ℕ} (he : 1 ≤ e) (hef : e < f) (hb : b + e ^ 2 = f ^ 2)
    (hx : x = e * f ∨ x = b ∨ x = f ^ 2) (hle : x ≤ e ^ 2) : x = b := by
  have h1 : e ^ 2 < e * f := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left hef (by omega)
  have h2 : e ^ 2 < f ^ 2 := Nat.pow_lt_pow_left hef (by norm_num)
  rcases hx with rfl | rfl | rfl <;> omega

theorem r3_rung2_witness_11_13 :
    Nat.Coprime 11 13 ∧ 48 + 11 ^ 2 = 13 ^ 2 ∧ nStar 13 48 = 3 ∧ dStar 13 48 = 117 ∧
      ¬ dStar 13 48 < 2 * 48 ∧ 13 ^ 2 < (2 + 2) * 48 ∧ (2 + 1) * 48 < 13 ^ 2 := by
  refine ⟨by decide, by norm_num, by decide, by decide, by decide, by norm_num, by norm_num⟩

theorem r3_arith {e f b j ta tb tc na nb nc x0 : ℕ} (hcop : Nat.Coprime e f) (he : 2 ≤ e)
    (hef : e + 2 ≤ f) (hb : b + e ^ 2 = f ^ 2) (hj : j ≤ nStar f b)
    (hshort : j < nStar f b → ta = 0 ∧ tb = 0 ∧ tc = 0)
    (hnear : j * f ^ 2 + (ta * (e * f) + tb * b + tc * f ^ 2) = x0)
    (hfar : na * (e * f) + nb * b + nc * f ^ 2 = x0) (hfarb : 1 ≤ nb)
    (hx0 : x0 ≤ f * b) (hd : dStar f b < b) : False := by
  rcases Nat.lt_or_eq_of_le hj with hlt | heq
  · obtain ⟨rfl, rfl, rfl⟩ := hshort hlt
    have hjf : j < f := lt_of_lt_of_le hlt (nStar_lt (by omega) (by omega) hb).le
    have : nb = 0 := Inflation.c_side_no_b e f b j na nb nc (by omega) (by omega) hcop hb hjf
      (by rw [hfar, ← hnear]; ring)
    omega
  · exact r3_kill hcop he hef hb heq hnear hfar hfarb hx0 hd

theorem r3_member_hyps_satisfiable :
    Nat.Coprime 3 5 ∧ 2 ≤ 3 ∧ 3 + 2 ≤ 5 ∧ 16 + 3 ^ 2 = 5 ^ 2 ∧ nStar 5 16 = 3 ∧
      dStar 5 16 = 5 ∧ dStar 5 16 < 16 ∧
    Nat.Coprime 7 10 ∧ 51 + 7 ^ 2 = 10 ^ 2 ∧ nStar 10 51 = 5 ∧ dStar 10 51 = 10 ∧
      dStar 10 51 < 51 := by
  refine ⟨by decide, by norm_num, by norm_num, by norm_num, by decide, by decide, by decide,
    by decide, by norm_num, by decide, by decide, by decide⟩

theorem r3_dstar_hyp_necessary :
    Nat.Coprime 4 7 ∧ 33 + 4 ^ 2 = 7 ^ 2 ∧ nStar 7 33 = 4 ∧ dStar 7 33 = 35 ∧ ¬ dStar 7 33 < 33 ∧
    4 * 7 ^ 2 + (0 * (4 * 7) + 1 * 33 + 0 * 7 ^ 2) = 229 ∧
    0 * (4 * 7) + 1 * 33 + 4 * 7 ^ 2 = 229 ∧ 229 ≤ 7 * 33 := by
  refine ⟨by decide, by norm_num, by decide, by decide, by decide, by norm_num, by norm_num,
    by norm_num⟩

theorem r3_far_b_hyp_necessary :
    3 * 5 ^ 2 + (0 * (3 * 5) + 0 * 16 + 0 * 5 ^ 2) = 75 ∧ 0 * (3 * 5) + 0 * 16 + 3 * 5 ^ 2 = 75 ∧
    75 ≤ 5 * 16 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

theorem r3_fails_m2_N44 :
    3 * 2 ^ 2 = 12 ∧ 0 * (1 * 2) + 4 * 3 + 0 * 2 ^ 2 = 12 ∧ 12 = 2 * (2 * 3) ∧ ¬ (12 < 2 * 3) ∧
    12 - 12 / 2 ^ 2 * 2 ^ 2 = 0 ∧ InS 1 2 3 0 ∧ (0 : ℕ) ≠ 4 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ⟨0, 0, 0, by norm_num⟩,
    by norm_num⟩

theorem pierce_chain_point {e f b k na nb nc : ℕ} (he : 1 ≤ e) (hef : e < f)
    (hcop : Nat.Coprime e f) (hb : b + e ^ 2 = f ^ 2) (hk : k < f)
    (h : na * (e * f) + nb * b + nc * f ^ 2 = k * f ^ 2) : nb = 0 :=
  Inflation.c_side_no_b e f b k na nb nc he hef hcop hb hk h

theorem chain_point_minus_b {e f b k na nb nc : ℕ} (hcop : Nat.Coprime e f)
    (hb : b + e ^ 2 = f ^ 2)
    (h : na * (e * f) + nb * b + nc * f ^ 2 + b = k * f ^ 2) :
    f ≤ nb + 1 ∧ f * b ≤ k * f ^ 2 := by
  have hcast : (na : ℤ) * ((e : ℤ) * f) + (nb : ℤ) * b + (nc : ℤ) * (f : ℤ) ^ 2 + b
      = (k : ℤ) * (f : ℤ) ^ 2 := by exact_mod_cast congrArg (Nat.cast : ℕ → ℤ) h
  have hd : f ∣ nb + 1 := Inflation.f_dvd_nb e f b (nb + 1) hcop hb
    ⟨(k : ℤ) * f - na * e - nc * f, by push_cast; linear_combination hcast⟩
  have h1 : f ≤ nb + 1 := Nat.le_of_dvd (by omega) hd
  refine ⟨h1, ?_⟩
  have h2 : f * b ≤ (nb + 1) * b := Nat.mul_le_mul_right _ h1
  have h3 : (nb + 1) * b = nb * b + b := by ring
  omega

theorem chain_point_minus_b_not_mem {e f b k : ℕ} (hcop : Nat.Coprime e f)
    (hb : b + e ^ 2 = f ^ 2) (hk : k * f ^ 2 < f * b) (hbk : b ≤ k * f ^ 2) :
    ¬ InS e f b (k * f ^ 2 - b) := by
  rintro ⟨na, nb, nc, h⟩
  have := (chain_point_minus_b (k := k) (na := na) (nb := nb) (nc := nc) hcop hb
    (by omega)).2
  omega

theorem two_a_rigid {e f b na nb nc : ℕ} (he : 1 ≤ e) (hef : e < f) (hf3 : 3 ≤ f)
    (hcop : Nat.Coprime e f) (hb : b + e ^ 2 = f ^ 2)
    (h : na * (e * f) + nb * b + nc * f ^ 2 = 2 * (e * f)) : na = 2 ∧ nb = 0 ∧ nc = 0 := by
  have hnb : nb = 0 := Inflation.a_side_no_b e f b 2 na nb nc he hef hcop hb (by omega) h
  subst hnb
  have h' : na * (e * f) + nc * f ^ 2 = 2 * (e * f) := by simpa using h
  obtain ⟨h1, h2⟩ := Inflation.a_side_rigid e f 2 na nc he hef hcop (by omega) h'
  exact ⟨h1, rfl, h2⟩

theorem two_a_eq_c_N44 : 2 * (1 * 2) = 2 ^ 2 := by norm_num

theorem c_rigid {e f b na nb nc : ℕ} (he : 2 ≤ e) (hef : e < f) (hcop : Nat.Coprime e f)
    (hb : b + e ^ 2 = f ^ 2) (h : na * (e * f) + nb * b + nc * f ^ 2 = f ^ 2) :
    na = 0 ∧ nb = 0 ∧ nc = 1 := by
  have hb' : b = f * f - e * e := by rw [← sq, ← sq]; omega
  subst hb'
  exact CChord.c_chord_unique_thick he hef hcop (by rw [← sq]; simpa [sq] using h)

theorem c_nonrigid_e1 (f : ℕ) : f * (1 * f) = f ^ 2 := by ring

theorem chain_bound {e f b k : ℕ} (hb : b + e ^ 2 = f ^ 2) (h : k * f ^ 2 < (f - 1) * b) :
    k ≤ f - 2 := by
  have h1 : (f - 1) * b ≤ (f - 1) * f ^ 2 := Nat.mul_le_mul_left _ (by omega)
  have h2 : k * f ^ 2 < (f - 1) * f ^ 2 := lt_of_lt_of_le h h1
  have h3 : k < f - 1 := Nat.lt_of_mul_lt_mul_right h2
  omega

theorem gamma_fill (x y z p : ℕ) (h1 : x + 2 * z + 3 * p = 2) (h2 : y + z + 2 * p = 1) :
    (x = 0 ∧ y = 0 ∧ z = 1 ∧ p = 0) ∨ (x = 2 ∧ y = 1 ∧ z = 0 ∧ p = 0) := by omega

theorem pi_add_beta_fill (x y z p : ℕ) (h1 : x + 2 * z + 3 * p = 3) (h2 : y + z + 2 * p = 3) :
    (x = 1 ∧ y = 2 ∧ z = 1 ∧ p = 0) ∨ (x = 3 ∧ y = 3 ∧ z = 0 ∧ p = 0) ∨
      (x = 0 ∧ y = 1 ∧ z = 0 ∧ p = 1) := by omega

theorem pi_fill (x y z p : ℕ) (h1 : x + 2 * z + 3 * p = 3) (h2 : y + z + 2 * p = 2) :
    (x = 1 ∧ y = 1 ∧ z = 1 ∧ p = 0) ∨ (x = 3 ∧ y = 2 ∧ z = 0 ∧ p = 0) ∨
      (x = 0 ∧ y = 0 ∧ z = 0 ∧ p = 1) := by omega

theorem pi_sub_alpha_fill (x y z p : ℕ) (h1 : x + 2 * z + 3 * p = 2) (h2 : y + z + 2 * p = 2) :
    (x = 2 ∧ y = 2 ∧ z = 0 ∧ p = 0) ∨ (x = 0 ∧ y = 1 ∧ z = 1 ∧ p = 0) := by omega

theorem beta_fill (x y z p : ℕ) (h1 : x + 2 * z + 3 * p = 0) (h2 : y + z + 2 * p = 1) :
    x = 0 ∧ y = 1 ∧ z = 0 ∧ p = 0 := by omega

theorem two_alpha_fill (x y z p : ℕ) (h1 : x + 2 * z + 3 * p = 2) (h2 : y + z + 2 * p = 0) :
    x = 2 ∧ y = 0 ∧ z = 0 ∧ p = 0 := by omega

theorem alpha_fill (x y z p : ℕ) (h1 : x + 2 * z + 3 * p = 1) (h2 : y + z + 2 * p = 0) :
    x = 1 ∧ y = 0 ∧ z = 0 ∧ p = 0 := by omega

theorem figure_at_pprime_counts (x y z p u : ℕ) (h1 : x + 2 * z + 3 * p + 6 * u = 6)
    (h2 : y + z + 2 * p + 4 * u = 4) (hx : 1 ≤ x) (hy : 1 ≤ y) (hz : 2 ≤ z) :
    x = 2 ∧ y = 2 ∧ z = 2 ∧ p = 0 ∧ u = 0 := by omega

theorem figure_at_pprime_without_alpha :
    0 + 2 * 3 + 3 * 0 + 6 * 0 = 6 ∧ 1 + 3 + 2 * 0 + 4 * 0 = 4 := by norm_num

theorem fill_counts_real {α β : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (x y z p : ℕ) (s t : ℤ)
    (h : (x : ℝ) * α + (y : ℝ) * β + (z : ℝ) * (2 * α + β) + (p : ℝ) * Real.pi
      = (s : ℝ) * α + (t : ℝ) * β) :
    (x : ℤ) + 2 * z + 3 * p = s ∧ (y : ℤ) + z + 2 * p = t := by
  have h' : ((x + 3 * p : ℕ) : ℝ) * α + ((y + 2 * p : ℕ) : ℝ) * β + (z : ℝ) * (2 * α + β)
      = (s : ℝ) * α + (t : ℝ) * β := by
    push_cast; linear_combination h + (p : ℝ) * hrel
  obtain ⟨h1, h2⟩ := Geometry.vertex_multiplicities hrel hirr _ _ _ s t h'
  push_cast at h1 h2
  constructor <;> linarith

theorem gamma_fill_real {α β : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (x y z p : ℕ)
    (h : (x : ℝ) * α + (y : ℝ) * β + (z : ℝ) * (2 * α + β) + (p : ℝ) * Real.pi = 2 * α + β) :
    (x = 0 ∧ y = 0 ∧ z = 1 ∧ p = 0) ∨ (x = 2 ∧ y = 1 ∧ z = 0 ∧ p = 0) := by
  obtain ⟨h1, h2⟩ := fill_counts_real hrel hirr x y z p 2 1 (by push_cast; linarith)
  exact gamma_fill x y z p (by omega) (by omega)

theorem pi_add_beta_fill_real {α β : ℝ} (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (x y z p : ℕ)
    (h : (x : ℝ) * α + (y : ℝ) * β + (z : ℝ) * (2 * α + β) + (p : ℝ) * Real.pi = Real.pi + β) :
    (x = 1 ∧ y = 2 ∧ z = 1 ∧ p = 0) ∨ (x = 3 ∧ y = 3 ∧ z = 0 ∧ p = 0) ∨
      (x = 0 ∧ y = 1 ∧ z = 0 ∧ p = 1) := by
  obtain ⟨h1, h2⟩ := fill_counts_real hrel hirr x y z p 3 3 (by push_cast; linarith)
  exact pi_add_beta_fill x y z p (by omega) (by omega)

theorem two_gamma_add_pi_gt {α β : ℝ} (hrel : 3 * α + 2 * β = Real.pi) (hα : 0 < α) :
    2 * Real.pi < 2 * (2 * α + β) + Real.pi ∧ α + β < 2 * α + β := by
  constructor <;> linarith

theorem two_a_sub_c_eq (e f : ℕ) (h : f ≤ 2 * e) : 2 * (e * f) - f ^ 2 = f * (2 * e - f) := by
  have h1 : f ^ 2 ≤ 2 * (e * f) := by nlinarith
  zify [h, h1]; ring

theorem two_a_sub_c_not_mem {e f b : ℕ} (hcop : Nat.Coprime e f) (hef : e < f) (hfe : f < 2 * e)
    (hb : b + e ^ 2 = f ^ 2) : ¬ InS e f b (f * (2 * e - f)) := by
  rintro ⟨na, nb, nc, h⟩
  have hf0 : 0 < f := by omega
  have hd : 2 * e - f < e := by omega
  have hdpos : 0 < 2 * e - f := by omega
  have hna : na = 0 := by
    by_contra hc
    have k1 : e * f ≤ na * (e * f) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hc)
    have k2 : f * (2 * e - f) < f * e := Nat.mul_lt_mul_of_pos_left hd hf0
    have k3 : f * e = e * f := Nat.mul_comm f e
    omega
  have hnc : nc = 0 := by
    by_contra hc
    have k1 : f ^ 2 ≤ nc * f ^ 2 := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hc)
    have k2 : f * (2 * e - f) < f * f := Nat.mul_lt_mul_of_pos_left (by omega) hf0
    have k3 : f ^ 2 = f * f := sq f
    omega
  subst hna; subst hnc
  have h' : nb * b = f * (2 * e - f) := by simpa using h
  have hdv : f ∣ nb := Inflation.f_dvd_nb e f b nb hcop hb
    (by rw [show ((nb : ℤ) * (b : ℤ)) = ((nb * b : ℕ) : ℤ) by push_cast; ring, h']
        exact_mod_cast dvd_mul_right f _)
  rcases Nat.eq_zero_or_pos nb with h0 | h0
  · subst h0
    have : f * (2 * e - f) = 0 := by omega
    rcases Nat.mul_eq_zero.mp this with h1 | h1 <;> omega
  · have hge : f ≤ nb := Nat.le_of_dvd h0 hdv
    have hbf : 2 * e - f < b := by nlinarith
    have k1 : f * b ≤ nb * b := Nat.mul_le_mul_right _ hge
    have k2 : f * (2 * e - f) < f * b := Nat.mul_lt_mul_of_pos_left hbf hf0
    omega

theorem two_a_ne_c_add {e f b na nb nc : ℕ} (he : 1 ≤ e) (hef : e < f) (hf3 : 3 ≤ f)
    (hcop : Nat.Coprime e f) (hb : b + e ^ 2 = f ^ 2) :
    na * (e * f) + nb * b + nc * f ^ 2 + f ^ 2 ≠ 2 * (e * f) := by
  intro h
  have := (two_a_rigid (na := na) (nb := nb) (nc := nc + 1) he hef hf3 hcop hb
    (by rw [← h]; ring)).2.2
  omega

theorem m2_step_dichotomy {e f b : ℕ} (he : 1 ≤ e) (hcop : Nat.Coprime e f) (hef : e < f)
    (hf3 : 3 ≤ f) (hb : b + e ^ 2 = f ^ 2) :
    2 * (e * f) < f ^ 2 ∨ (f ^ 2 < 2 * (e * f) ∧ ¬ InS e f b (2 * (e * f) - f ^ 2)) := by
  have hne : f ≠ 2 * e := by
    intro h
    have : e ∣ f := ⟨2, by omega⟩
    have := Nat.Coprime.eq_one_of_dvd hcop this
    omega
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · right
    refine ⟨by nlinarith, ?_⟩
    rw [two_a_sub_c_eq e f h.le]
    exact two_a_sub_c_not_mem hcop hef h hb
  · left; nlinarith

theorem m2_step_fails_N44 : 2 * (1 * 2) - 2 ^ 2 = 0 ∧ InS 1 2 3 0 ∧ 2 = 2 * 1 :=
  ⟨by norm_num, ⟨0, 0, 0, by norm_num⟩, rfl⟩

theorem two_a_sub_c_hyps_satisfiable :
    Nat.Coprime 3 5 ∧ 5 < 2 * 3 ∧ 3 < 5 ∧ 16 + 3 ^ 2 = 5 ^ 2 ∧ 5 * (2 * 3 - 5) = 5 ∧
    Nat.Coprime 7 10 ∧ 10 < 2 * 7 ∧ 10 * (2 * 7 - 10) = 40 ∧
    Nat.Coprime 4 7 ∧ 7 < 2 * 4 ∧ 7 * (2 * 4 - 7) = 7 := by
  refine ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num, by decide, by norm_num,
    by norm_num, by decide, by norm_num, by norm_num⟩

theorem a_lt_b_iff {e f b : ℕ} (hb : b + e ^ 2 = f ^ 2) : e * f < b ↔ e ^ 2 + e * f < f ^ 2 := by
  omega

theorem golden_threshold {t : ℝ} (ht : 0 ≤ t) : t < (Real.sqrt 5 - 1) / 2 ↔ t ^ 2 + t < 1 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  constructor
  · intro h
    nlinarith
  · intro h
    by_contra hc
    push_neg at hc
    nlinarith

theorem alpha_flanks_exceed_a {e f b : ℕ} (hef : e < f) (hab : e * f < b) :
    e * f < b ∧ e * f < f ^ 2 := by
  refine ⟨hab, ?_⟩
  have hf : 0 < f := by omega
  rw [sq]; exact Nat.mul_lt_mul_of_pos_right hef hf

theorem p31_threshold_witnesses : 3 * 5 < 16 ∧ ¬ (7 * 10 < 51) := by norm_num

theorem b_pinning_hyps_satisfiable :
    Nat.Coprime 3 5 ∧ 16 + 3 ^ 2 = 5 ^ 2 ∧ 0 * (3 * 5) + 0 * 16 + 3 * 5 ^ 2 = 75 ∧
    5 * (3 * 5) + 0 * 16 + 0 * 5 ^ 2 = 75 ∧ 75 < 5 * 16 := by
  refine ⟨by decide, by norm_num, by norm_num, by norm_num, by norm_num⟩

theorem r3_bpiercer_hyps :
    33 ≤ dStar 7 33 ∧ dStar 7 33 < 2 * 33 ∧
    4 * 7 ^ 2 + (0 * (4 * 7) + 1 * 33 + 0 * 7 ^ 2) = 229 ∧ 0 * (4 * 7) + 1 * 33 + 4 * 7 ^ 2 = 229 :=
  ⟨by decide, by decide, by norm_num, by norm_num⟩

theorem chain_point_minus_b_hyps : 3 * (3 * 5) + 4 * 16 + 0 * 5 ^ 2 + 16 = 5 * 5 ^ 2 := by norm_num

theorem chain_hyps : 16 ≤ 2 * 5 ^ 2 ∧ 2 * 5 ^ 2 < 5 * 16 ∧ 2 * 5 ^ 2 < (5 - 1) * 16 := by norm_num

theorem angle_hyps_satisfiable :
    ∃ α β : ℝ, 3 * α + 2 * β = Real.pi ∧ ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi := by
  obtain ⟨α, β, γ, h⟩ := MarchSlots.angleData_f3
  exact ⟨α, β, h.hrel, h.hirr⟩

theorem figure_counts_hyps : 2 + 2 * 2 + 3 * 0 + 6 * 0 = 6 ∧ 2 + 2 + 2 * 0 + 4 * 0 = 4 := by
  norm_num

theorem m2_dichotomy_both_branches : 2 * (2 * 5) < 5 ^ 2 ∧ 5 ^ 2 < 2 * (3 * 5) := by norm_num

end Erdos634.Draft.HalfTurnR3R4
end PackMod_38_02

section PackMod_38_03
namespace Erdos634.Draft.MirrorStripR2Glue

open Erdos634.Geometry Erdos634.TilePlacement

def Present {N : ℕ} (D : CongruentDissection N) (S : Set Plane) : Prop :=
  ∃ i, Set.range (D.tile i).pts = S

structure ModelDataE {N : ℕ} (D : CongruentDissection N) (e f α β γ : ℝ) : Prop where
  hs0 : sideOpp D.model 0 = e * f
  hs1 : sideOpp D.model 1 = f ^ 2 - e ^ 2
  hs2 : sideOpp D.model 2 = f ^ 2
  hα' : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α
  hβ' : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β
  hγ' : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ

theorem edge_len_mem {N : ℕ} (D : CongruentDissection N) {a b c : ℝ}
    (hs0 : sideOpp D.model 0 = a) (hs1 : sideOpp D.model 1 = b) (hs2 : sideOpp D.model 2 = c)
    (i : Fin N) (k : Fin 3) :
    dist ((D.tile i).pts k) ((D.tile i).pts (k + 1)) = a ∨
    dist ((D.tile i).pts k) ((D.tile i).pts (k + 1)) = b ∨
    dist ((D.tile i).pts k) ((D.tile i).pts (k + 1)) = c := by
  obtain ⟨j, -, hd⟩ :=
    Erdos634.CornerBaseEdgesReal.congruent_opposite_side (D.tiles_congruent i).symm (k + 2)
  have h1 : k + 2 + 1 = k := by fin_cases k <;> rfl
  have h2 : k + 2 + 2 = k + 1 := by fin_cases k <;> rfl
  rw [h1, h2] at hd
  have hd' : sideOpp D.model j = dist ((D.tile i).pts k) ((D.tile i).pts (k + 1)) := hd
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
  rcases hj with rfl | rfl | rfl
  · left; rw [← hd', hs0]
  · right; left; rw [← hd', hs1]
  · right; right; rw [← hd', hs2]

structure R2Frame {N : ℕ} (D : CongruentDissection N) (e f : ℕ) (α β γ : ℝ) where
  A : Plane
  P : Plane
  V : Plane
  R : Plane
  uL : Plane
  g : Plane →ₗ[ℝ] ℝ
  
  hco : Nat.Coprime e f
  he : 1 ≤ e
  hef : e < f
  hM : ModelDataE D e f α β γ
  hA : MarchSlots.AngleData α β γ
  
  htarget : Set.range D.target.pts = {A, A + ((f : ℝ) ^ 3) • uL, R}
  hlegR : dist A R = (f : ℝ) ^ 3
  
  huL : ‖uL‖ = 1
  hAP : dist A P = (f : ℝ) ^ 2 - (e : ℝ) ^ 2
  hAV : dist A V = (f : ℝ) ^ 2
  hVP : dist V P = (e : ℝ) * f
  hPJ1 : dist P (A + ((f : ℝ) ^ 2) • uL) = (e : ℝ) * f
  hg0 : g ≠ 0
  hguL : g uL = 0
  hgV : g P < g V
  hgA : g A < g P
  
  hbase : ∀ t : ℝ, 0 < t → P + (((f : ℝ) - 1) * (f : ℝ) ^ 2 + t) • uL ∉ D.target.carrier
  
  
  hLint : ∀ t : ℝ, 0 < t → t < ((f : ℝ) - 1) * (f : ℝ) ^ 2 → P + t • uL ∈ interior D.target.carrier
  
  hT2 : Present D {A, V, P}
  hT3 : Present D {A, P, A + ((f : ℝ) ^ 2) • uL}
  hMir : Present D {V, P, P + ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) • uL}

namespace R2Frame

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ}

noncomputable def J (F : R2Frame D e f α β γ) (k : ℕ) : Plane := F.A + ((k : ℝ) * (f : ℝ) ^ 2) • F.uL

noncomputable def Q (F : R2Frame D e f α β γ) (k : ℕ) : Plane := F.P + ((k : ℝ) * (f : ℝ) ^ 2) • F.uL

noncomputable def Z (F : R2Frame D e f α β γ) (k : ℕ) : Set Plane := {F.Q k, F.J (k + 1), F.Q (k + 1)}

noncomputable def Z' (F : R2Frame D e f α β γ) (k : ℕ) : Set Plane := {F.J (k + 1), F.J (k + 2), F.Q (k + 1)}

noncomputable def band (F : R2Frame D e f α β γ) : Finset (Fin N × Fin 3) :=
  D.toDissection.lineChain (-F.g) (-(F.g F.P))

def Straddles (X : Plane) (ε : Fin N × Fin 3) : Prop :=
  X ∈ openSegment ℝ ((D.tile ε.1).pts ε.2) ((D.tile ε.1).pts (ε.2 + 1))

theorem band_junction_rep (F : R2Frame D e f α β γ) (k : ℕ) (hk1 : 1 ≤ k) (hkf : k ≤ f - 1)
    (hprev : ∀ j < k, Present D (F.Z j) ∧ Present D (F.Z' j))
    (hjunc : ∀ ε ∈ F.band, ¬ Straddles (D := D) (F.Q k) ε) :
    ∃ na nb nc : ℕ, 1 ≤ nb ∧ na * (e * f) + nb * (f ^ 2 - e ^ 2) + nc * f ^ 2 = k * f ^ 2 := by
  classical
  have hef := F.hef
  have hu1 : ‖F.uL‖ = 1 := F.huL
  have hu0 : F.uL ≠ 0 := TraceCovering.ne_zero_of_norm hu1
  have hg' : (-F.g : Plane →ₗ[ℝ] ℝ) ≠ 0 := fun h => F.hg0 (neg_eq_zero.mp h)
  have hgd : ∀ y, (-F.g) y = -(F.g F.P) ↔ F.g y = F.g F.P := TraceCovering.neg_iff
  have hcR : (0 : ℝ) < (f : ℝ) ^ 2 := by
    have : (0 : ℝ) < f := by exact_mod_cast (show 0 < f by omega)
    positivity
  set t : ℝ := (k : ℝ) * (f : ℝ) ^ 2 with ht
  have hkfR : (k : ℝ) ≤ (f : ℝ) - 1 := by
    have h1 : k + 1 ≤ f := by omega
    have h2 : ((k + 1 : ℕ) : ℝ) ≤ f := by exact_mod_cast h1
    push_cast at h2; linarith
  have ht0 : 0 ≤ t := by positivity
  have hP0 : F.P + (0 : ℝ) • F.uL = F.P := by rw [zero_smul, add_zero]
  have hQ : ∀ j : ℕ, F.Q j = F.P + ((j : ℝ) * (f : ℝ) ^ 2) • F.uL := fun j => rfl
  
  have hint : ∀ x ∈ Set.Ioo 0 t, F.P + x • F.uL ∈ interior D.target.carrier := fun x hx =>
    F.hLint x hx.1 (lt_of_lt_of_le hx.2 (mul_le_mul_of_nonneg_right hkfR hcR.le))
  
  have hwall : ∀ x ∈ Set.Ioo 0 t, ∀ i, F.P + x • F.uL ∉ interior (D.tile i).carrier := by
    intro x hx i
    set j := ⌊x / (f : ℝ) ^ 2⌋₊ with hj
    have hq0 : 0 ≤ x / (f : ℝ) ^ 2 := div_nonneg hx.1.le hcR.le
    have hj1 : (j : ℝ) ≤ x / (f : ℝ) ^ 2 := Nat.floor_le hq0
    have hj2 : x / (f : ℝ) ^ 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    have hjx : (j : ℝ) * (f : ℝ) ^ 2 ≤ x := by rwa [le_div_iff₀ hcR] at hj1
    have hxj : x < ((j : ℝ) + 1) * (f : ℝ) ^ 2 := by rwa [div_lt_iff₀ hcR] at hj2
    have hjk : j < k := by
      have h1 : (j : ℝ) * (f : ℝ) ^ 2 < (k : ℝ) * (f : ℝ) ^ 2 := lt_of_le_of_lt hjx hx.2
      exact_mod_cast lt_of_mul_lt_mul_right h1 hcR.le
    obtain ⟨iz, hiz⟩ := (hprev j hjk).1
    obtain ⟨k0, hk0⟩ := MarchInduction.mem_range_of_eq hiz
      (show F.Q j ∈ F.Z j by simp [R2Frame.Z])
    obtain ⟨k1, hk1'⟩ := MarchInduction.mem_range_of_eq hiz
      (show F.Q (j + 1) ∈ F.Z j by simp [R2Frame.Z])
    have hQne : F.Q j ≠ F.Q (j + 1) := by
      rw [hQ, hQ]; intro h
      have h' := TraceCovering.lm_injective hu0 h
      push_cast at h'
      nlinarith
    have hkne : k0 ≠ k1 := by rintro rfl; exact hQne (hk0.symm.trans hk1')
    obtain ⟨m, hm⟩ := (D.tile iz).pair_eq_edge hkne
    have hmem : F.P + x • F.uL ∈ (D.tile iz).edge m := by
      rw [← hm, hk0, hk1', hQ, hQ, TraceCovering.segment_param]
      refine ⟨x, ⟨?_, ?_⟩, rfl⟩
      · push_cast; exact le_trans (min_le_left _ _) hjx
      · push_cast; exact le_trans hxj.le (le_max_right _ _)
    exact D.toDissection.edge_point_not_interior hmem i
  
  have hs : ¬ TraceCovering.Straddled D.toDissection (-F.g) (-(F.g F.P))
      (F.P + (0 : ℝ) • F.uL) := by
    obtain ⟨i2, h2⟩ := F.hT2
    have hmemT : ∀ y ∈ ({F.A, F.V, F.P} : Set Plane), y ∈ (D.tile i2).carrier := by
      intro y hy; rw [← h2] at hy; obtain ⟨k, rfl⟩ := hy
      exact subset_convexHull ℝ _ ⟨k, rfl⟩
    refine TraceCovering.not_straddled_of_near_interior hgd F.hg0 rfl F.hguL hu0 ?_
    intro δ hδ
    obtain ⟨x, hx, hxi⟩ := TraceCovering.near_interior_of_across (D.tile i2) F.hg0 rfl F.hguL hu0
      (by rw [hP0]; exact hmemT _ (by simp)) (hmemT F.A (by simp)) (hmemT F.V (by simp))
      F.hgA F.hgV δ hδ
    exact ⟨x, hx, i2, hxi⟩
  
  have ht' : ¬ TraceCovering.Straddled D.toDissection (-F.g) (-(F.g F.P)) (F.P + t • F.uL) := by
    rintro ⟨ε, hε, hstr⟩; exact hjunc ε hε hstr
  
  have hsum := TraceCovering.wall_sum (D := D.toDissection) hg' hgd F.hg0 rfl F.hguL hu1 ht0
    hint hwall hs ht'
  
  obtain ⟨iM, hiM⟩ := F.hMir
  set Bp := F.P + ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) • F.uL with hBp
  have hr' : Set.range (D.tile iM).pts = {F.P, F.V, Bp} := by
    rw [hiM]; ext y; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  obtain ⟨kP, hkP⟩ := MarchInduction.mem_range_of_eq hr' (Set.mem_insert _ _)
  have hfin1 : kP + 2 + 1 = kP := by fin_cases kP <;> rfl
  have hfin2 : kP + 2 + 2 = kP + 1 := by fin_cases kP <;> rfl
  obtain ⟨m, hm01, hm2⟩ : ∃ m : Fin 3,
      (((D.tile iM).pts m = F.P ∧ (D.tile iM).pts (m + 1) = Bp) ∨
        ((D.tile iM).pts m = Bp ∧ (D.tile iM).pts (m + 1) = F.P)) ∧
      (D.tile iM).pts (m + 2) = F.V := by
    rcases MarchInduction.vertex_data_of_range hr' hkP with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨kP + 2, Or.inr ⟨h2, by rw [hfin1, hkP]⟩, by rw [hfin2, h1]⟩
    · exact ⟨kP, Or.inl ⟨hkP, h1⟩, h2⟩
  have hgB : F.g Bp = F.g F.P := TraceCovering.f_param rfl F.hguL _
  have hb0 : (0 : ℝ) ≤ (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
    have : (e : ℝ) ≤ f := by exact_mod_cast hef.le
    nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
  have hbt : (f : ℝ) ^ 2 - (e : ℝ) ^ 2 ≤ t := by
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    nlinarith [sq_nonneg (e : ℝ)]
  have heM : (iM, m) ∈ D.toDissection.lineChain (-F.g) (-(F.g F.P)) := by
    rw [Dissection.mem_lineChain]
    have h3 : ∀ i m : Fin 3, i = m ∨ i = m + 1 ∨ i = m + 2 := by decide
    have hPl : ∀ y, y = F.P ∨ y = Bp → (-F.g) y = -(F.g F.P) := by
      rintro y (rfl | rfl) <;> simp [hgB]
    refine ⟨?_, ?_, fun i => ?_⟩
    · rcases hm01 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> simp [hgB]
    · rcases hm01 with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> simp [hgB]
    · rcases h3 i m with rfl | rfl | rfl
      · rcases hm01 with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> simp [hgB]
      · rcases hm01 with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> simp [hgB]
      · rw [hm2]; simp only [LinearMap.neg_apply, neg_le_neg_iff]; exact F.hgV.le
  have hSeg : ∀ y, y = F.P ∨ y = Bp →
      y ∈ segment ℝ (F.P + (0 : ℝ) • F.uL) (F.P + t • F.uL) := by
    rintro y (rfl | rfl)
    · convert left_mem_segment ℝ (F.P + (0 : ℝ) • F.uL) (F.P + t • F.uL) using 1
      exact hP0.symm
    · rw [TraceCovering.segment_param, min_eq_left ht0, max_eq_right ht0]
      exact ⟨_, ⟨hb0, hbt⟩, rfl⟩
  have hin : (D.tile iM).edge m ⊆ segment ℝ (F.P + (0 : ℝ) • F.uL) (F.P + t • F.uL) := by
    rw [Tri.edge]
    rcases hm01 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;>
      exact (convex_segment _ _).segment_subset (hSeg _ (by simp)) (hSeg _ (by simp))
  have hdM : dist ((D.tile iM).pts m) ((D.tile iM).pts (m + 1)) = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
    have hdb : dist F.P Bp = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
      rw [hBp, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, hu1, mul_one,
        Real.norm_of_nonneg hb0]
    rcases hm01 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact hdb
    · rw [dist_comm]; exact hdb
  set s := (D.toDissection.lineChain (-F.g) (-(F.g F.P))).filter
    (fun e => (D.tile e.1).edge e.2 ⊆ segment ℝ (F.P + (0 : ℝ) • F.uL) (F.P + t • F.uL)) with hs_def
  have hmemS : (iM, m) ∈ s := Finset.mem_filter.mpr ⟨heM, hin⟩
  rw [← Finset.add_sum_erase s _ hmemS] at hsum
  obtain ⟨P', Q', R', hPQR, -⟩ := sum_three_values (s.erase (iM, m))
    (fun e => dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)))
    ((e : ℝ) * f) ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) ((f : ℝ) ^ 2)
    (fun ε _ => edge_len_mem D F.hM.hs0 F.hM.hs1 F.hM.hs2 ε.1 ε.2)
  refine ⟨P', Q' + 1, R', by omega, ?_⟩
  have hee : e ^ 2 ≤ f ^ 2 := Nat.pow_le_pow_left hef.le 2
  have hreal : ((P' * (e * f) + (Q' + 1) * (f ^ 2 - e ^ 2) + R' * f ^ 2 : ℕ) : ℝ)
      = ((k * f ^ 2 : ℕ) : ℝ) := by
    push_cast [Nat.cast_sub hee]
    simp only at hsum hdM
    rw [hdM] at hsum
    linarith
  exact_mod_cast hreal

theorem base_is_junction (F : R2Frame D e f α β γ) :
    ∀ ε ∈ F.band, ¬ Straddles (D := D) (F.Q (f - 1)) ε := by
  intro ε hε hstr
  have hε' : ε ∈ D.toDissection.lineChain (-F.g) (-(F.g F.P)) := hε
  obtain ⟨h0, h1, -⟩ := Dissection.mem_lineChain.mp hε'
  have hmem : ∀ k, (D.tile ε.1).pts k ∈ D.target.carrier := fun k =>
    tile_subset_target D.toDissection ε.1 (subset_convexHull ℝ _ (Set.mem_range_self k))
  have hne : (D.tile ε.1).pts ε.2 ≠ (D.tile ε.1).pts (ε.2 + 1) :=
    pts_ne _ (by have : ∀ x : Fin 3, x ≠ x + 1 := by decide
                 exact this _)
  unfold Straddles at hstr
  generalize hp0 : (D.tile ε.1).pts ε.2 = p0 at h0 hstr hne
  generalize hp1 : (D.tile ε.1).pts (ε.2 + 1) = p1 at h1 hstr hne
  rw [LinearMap.neg_apply] at h0 h1
  have hg0 : F.g p0 = F.g F.P := by linarith
  have hg1 : F.g p1 = F.g F.P := by linarith
  
  have huL0 : F.uL ≠ 0 := by
    intro h; have := F.huL; rw [h, norm_zero] at this; exact zero_ne_one this
  have hker : ∀ w, F.g w = 0 → ∃ s : ℝ, s • F.uL = w := by
    have hrank := LinearMap.finrank_range_add_finrank_ker F.g
    have hdim : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
    have hrange : Module.finrank ℝ (LinearMap.range F.g) = 1 := by
      have htop : LinearMap.range F.g = ⊤ := by
        obtain ⟨v, hv⟩ : ∃ v, F.g v ≠ 0 := by
          by_contra h; push_neg at h; exact F.hg0 (LinearMap.ext h)
        rw [eq_top_iff]; intro r _
        exact ⟨(r / F.g v) • v, by simp [hv]⟩
      rw [htop, finrank_top, Module.finrank_self]
    have hk1 : Module.finrank ℝ (LinearMap.ker F.g) = 1 := by omega
    intro w hw
    obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_nonzero'
      (⟨F.uL, LinearMap.mem_ker.mpr F.hguL⟩ : LinearMap.ker F.g)
      (by simpa using huL0)).mp hk1 ⟨w, LinearMap.mem_ker.mpr hw⟩
    exact ⟨s, by simpa using congrArg Subtype.val hs⟩
  have hline : ∀ y, F.g y = F.g F.P → ∃ s : ℝ, y = F.P + s • F.uL := by
    intro y hy
    obtain ⟨s, hs⟩ := hker (y - F.P) (by rw [map_sub, hy, sub_self])
    exact ⟨s, by rw [hs]; abel⟩
  obtain ⟨s0, hs0⟩ := hline p0 hg0
  obtain ⟨s1, hs1⟩ := hline p1 hg1
  obtain ⟨q, hqdef⟩ : ∃ q : ℝ, q = ((f - 1 : ℕ) : ℝ) * (f : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨a, b, ha, hb, hab, hQ⟩ := hstr
  unfold R2Frame.Q at hQ
  rw [← hqdef, hs0, hs1] at hQ
  have hq : a * s0 + b * s1 = q := by
    have e1 : a • (F.P + s0 • F.uL) + b • (F.P + s1 • F.uL)
        = (a + b) • F.P + (a * s0 + b * s1) • F.uL := by module
    rw [e1, hab, one_smul] at hQ
    exact smul_left_injective ℝ huL0 (add_left_cancel hQ)
  have hs01 : s0 ≠ s1 := fun h => hne (by rw [hs0, hs1, h])
  have hf1 : 1 ≤ f := by have := F.hef; omega
  have hqv : q = ((f : ℝ) - 1) * (f : ℝ) ^ 2 := by
    rw [hqdef, Nat.cast_sub hf1, Nat.cast_one]
  have hbeyond : q < s0 ∨ q < s1 := by
    by_contra hc
    push_neg at hc
    obtain ⟨hc0, hc1⟩ := hc
    rcases lt_or_gt_of_ne hs01 with h | h
    · have k1 := mul_lt_mul_of_pos_left h ha
      have k2 : a * s1 + b * s1 = s1 := by rw [← add_mul, hab, one_mul]
      linarith
    · have k1 := mul_lt_mul_of_pos_left h hb
      have k2 : a * s0 + b * s0 = s0 := by rw [← add_mul, hab, one_mul]
      linarith
  rcases hbeyond with h | h
  · apply F.hbase (s0 - q) (by linarith)
    have : F.P + (((f : ℝ) - 1) * (f : ℝ) ^ 2 + (s0 - q)) • F.uL = p0 := by
      rw [hs0, ← hqv]; congr 2; ring
    rw [this, ← hp0]; exact hmem ε.2
  · apply F.hbase (s1 - q) (by linarith)
    have : F.P + (((f : ℝ) - 1) * (f : ℝ) ^ 2 + (s1 - q)) • F.uL = p1 := by
      rw [hs1, ← hqv]; congr 2; ring
    rw [this, ← hp1]; exact hmem (ε.2 + 1)

end R2Frame

end Erdos634.Draft.MirrorStripR2Glue
end PackMod_38_03

section PackMod_38_04
namespace Erdos634.Geometry.CaseA.LemmaH

open Real Erdos634.Geometry Erdos634.Geometry.Row3.RP

theorem third_eq : ∀ p q r s : Fin 3, p ≠ q → p ≠ r → q ≠ r → s ≠ p → s ≠ q → s = r := by
  intro p q r s; fin_cases p <;> fin_cases q <;> fin_cases r <;> fin_cases s <;> simp

theorem sum_three (f : Fin 3 → ℝ) : ∀ p q s : Fin 3, p ≠ q → p ≠ s → q ≠ s →
    ∑ k, f k = f p + f q + f s := by
  intro p q s hpq hps hqs
  rw [Fin.sum_univ_three]
  fin_cases p <;> fin_cases q <;> fin_cases s <;> simp at hpq hps hqs ⊢ <;> ring

theorem model_legs (T : Tri) {θ : ℝ} {p q s : Fin 3} (hpq : p ≠ q) (hps : p ≠ s) (hqs : q ≠ s)
    (hp : T.angleAt p = θ) (hq : T.angleAt q = Real.pi / 2) :
    T.oppLen p = T.oppLen q * Real.sin θ ∧ T.oppLen s = T.oppLen q * Real.cos θ := by
  obtain ⟨τ, hτ0, hτ2⟩ := perm_exists p q 0 2 hpq (by decide)
  have hτ1 : τ 1 = s := by
    refine third_eq p q s (τ 1) hpq hps hqs ?_ ?_
    · intro h; rw [← hτ0] at h; exact absurd (τ.injective h) (by decide)
    · intro h; rw [← hτ2] at h; exact absurd (τ.injective h) (by decide)
  set U := T.relabel τ
  have hU : ∀ k, U.pts k = T.pts (τ k) := fun k => rfl
  have hU2 : U.angleAt 2 = Real.pi / 2 := by rw [angleAt_of_pts τ hU, hτ2, hq]
  have hU0 : U.angleAt 0 = θ := by rw [angleAt_of_pts τ hU, hτ0, hp]
  obtain ⟨h1, h0⟩ := right_sides U hU2
  rw [hU0, oppLen_of_pts τ hU, oppLen_of_pts τ hU, hτ2, hτ1] at h1
  rw [hU0, oppLen_of_pts τ hU, oppLen_of_pts τ hU, hτ2, hτ0] at h0
  exact ⟨h0, h1⟩

theorem count_eq {N : ℕ} (D : CongruentDissection N) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ2 : θ < Real.pi / 2)
    {p q : Fin 3} (hpq : p ≠ q) (hmp : D.model.angleAt p = θ) (hmq : D.model.angleAt q = Real.pi / 2)
    {i j : Fin 3} (hij : i ≠ j) (hi : D.target.angleAt i = θ) (hj : D.target.angleAt j = θ) :
    ∃ r x y : ℕ, (N : ℝ) = 2 * ((r : ℝ) + x * Real.sin θ + y * Real.cos θ) ^ 2 := by
  obtain ⟨s, hps, hqs⟩ : ∃ s : Fin 3, p ≠ s ∧ q ≠ s := by
    fin_cases p <;> fin_cases q <;> simp at hpq ⊢ <;> decide
  have harea := row3_RP_area_any_label D hθ0 hθ2 hpq hmp hmq (Or.inl rfl) hij hi hj
  obtain ⟨hlp, hls⟩ := model_legs D.model hpq hps hqs hmp hmq
  obtain ⟨n, hn⟩ := D.oppLen_word j
  rw [sum_three _ p q s hpq hps hqs, hlp, hls] at hn
  have hc := oppLen_pos D.model q
  refine ⟨n q, n p, n s, ?_⟩
  rw [harea, hn]
  congr 2
  field_simp
  ring

noncomputable abbrev QI : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {Complex.I}

def GenericIndep (θ : ℝ) : Prop :=
  LinearIndependent QI (fun k : Fin 5 => Complex.exp (θ * Complex.I) ^ (k : ℕ))

def HCore (θ : ℝ) : Prop :=
  ∀ r x y p : ℕ, p.Prime → 5 ≤ p → 2 * ((r : ℝ) + x * Real.sin θ + y * Real.cos θ) ^ 2 ≠ p

theorem I_mem : Complex.I ∈ QI := IntermediateField.mem_adjoin_simple_self ℚ Complex.I

theorem two_sq_ne_prime {r p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 2 * r ^ 2 ≠ p := by
  intro h
  have : 2 ∣ p := ⟨r ^ 2, h.symm⟩
  rcases hp.eq_one_or_self_of_dvd 2 this with h1 | h1 <;> omega

theorem generic_kill {θ : ℝ} (hind : GenericIndep θ) : HCore θ := by
  intro r x y p hp hp5 hX
  have hp2 : p ≠ 2 := by omega
  set e := Complex.exp (θ * Complex.I) with he_def
  set e' := Complex.exp (-(θ : ℂ) * Complex.I) with he'_def
  have hee : e * e' = 1 := by rw [he_def, he'_def, ← Complex.exp_add]; ring_nf; simp
  have hXc : 2 * ((r : ℂ) + x * Complex.sin θ + y * Complex.cos θ) ^ 2 = p := by
    have := congrArg (fun t : ℝ => (t : ℂ)) hX
    push_cast at this
    exact this
  have hsin : Complex.sin θ = (e' - e) * Complex.I / 2 := rfl
  have hcos : Complex.cos θ = (e + e') / 2 := rfl
  rw [hsin, hcos] at hXc
  set Xc := (r : ℂ) + x * ((e' - e) * Complex.I / 2) + y * ((e + e') / 2) with hXc_def
  have hXc' : 2 * Xc ^ 2 = p := hXc
  set iQ : QI := ⟨Complex.I, I_mem⟩
  set A : QI := ((y : QI) - iQ * (x : QI)) / 2
  set B : QI := ((y : QI) + iQ * (x : QI)) / 2
  have hc2 : ((2 : QI) : ℂ) = 2 := by
    rw [show (2 : QI) = ((2 : ℕ) : QI) from (Nat.cast_ofNat).symm]; push_cast; rfl
  have hA : (A : ℂ) = ((y : ℂ) - Complex.I * x) / 2 := by simp [A, iQ, hc2]
  have hB : (B : ℂ) = ((y : ℂ) + Complex.I * x) / 2 := by simp [B, iQ, hc2]
  have hXe : Xc * e = r * e + (A : ℂ) * e ^ 2 + (B : ℂ) := by
    rw [hA, hB, hXc_def]
    linear_combination (↑x * Complex.I / 2 + ↑y / 2) * hee
  set g : Fin 5 → QI := ![B ^ 2, 2 * (r : QI) * B, (r : QI) ^ 2 + 2 * A * B - (p : QI) / 2,
    2 * (r : QI) * A, A ^ 2]
  have hsum : ∑ k, g k • (fun k : Fin 5 => e ^ (k : ℕ)) k = 0 := by
    rw [Fin.sum_univ_five]
    simp only [IntermediateField.smul_def, smul_eq_mul]
    have g0 : g 0 = B ^ 2 := rfl
    have g1 : g 1 = 2 * (r : QI) * B := rfl
    have g2 : g 2 = (r : QI) ^ 2 + 2 * A * B - (p : QI) / 2 := rfl
    have g3 : g 3 = 2 * (r : QI) * A := rfl
    have g4 : g 4 = A ^ 2 := rfl
    have c0 : ((0 : Fin 5) : ℕ) = 0 := rfl
    have c1 : ((1 : Fin 5) : ℕ) = 1 := rfl
    have c2 : ((2 : Fin 5) : ℕ) = 2 := rfl
    have c3 : ((3 : Fin 5) : ℕ) = 3 := rfl
    have c4 : ((4 : Fin 5) : ℕ) = 4 := rfl
    rw [g0, g1, g2, g3, g4, c0, c1, c2, c3, c4]
    push_cast
    simp only [hc2]
    linear_combination (-(Xc * e + (r * e + (A : ℂ) * e ^ 2 + (B : ℂ)))) * hXe
      + (e ^ 2 / 2) * hXc'
  have hg4 := Fintype.linearIndependent_iff.mp hind g hsum 4
  have hA0 : (A : ℂ) = 0 := by
    have : A = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (by simpa [g] using hg4)
    simp [this]
  rw [hA] at hA0
  have hre := congrArg Complex.re hA0
  have him := congrArg Complex.im hA0
  simp at hre him
  subst hre; subst him
  apply two_sq_ne_prime (r := r) hp hp2
  exact_mod_cast (by simpa using hX : (2 * (r : ℝ) ^ 2 = p))

theorem core_pi_div_four : HCore (Real.pi / 4) := by
  intro r x y p hp hp5 hX
  have hp2 : p ≠ 2 := by omega
  rw [Real.sin_pi_div_four, Real.cos_pi_div_four] at hX
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hkey : (2 * (r : ℝ) ^ 2 + ((x : ℝ) + y) ^ 2 - p) + 2 * r * (x + y) * Real.sqrt 2 = 0 := by
    linear_combination hX - (((x : ℝ) + y) ^ 2 / 2) * hs
  have hirr : Irrational (Real.sqrt 2) := irrational_sqrt_two
  have hrt : (r : ℝ) * (x + y) = 0 := by
    by_contra hne
    apply hirr
    have hne' : (2 * (r : ℝ) * (x + y)) ≠ 0 := by
      intro h0; apply hne; linarith
    refine ⟨(p - 2 * r ^ 2 - ((x : ℚ) + y) ^ 2) / (2 * r * (x + y)), ?_⟩
    push_cast
    rw [div_eq_iff hne']
    linear_combination -hkey
  rcases mul_eq_zero.mp hrt with h | h
  · have hr : r = 0 := by exact_mod_cast h
    subst hr
    have ht : ((x + y : ℕ) : ℝ) ^ 2 = p := by push_cast; simp at hkey; linarith
    have ht' : (x + y) ^ 2 = p := by exact_mod_cast ht
    exact hp.not_isSquare ⟨x + y, by rw [← ht']; ring⟩
  · have hxy : x + y = 0 := by exact_mod_cast h
    have ht : 2 * ((r : ℝ)) ^ 2 = p := by
      have : ((x : ℝ) + y) = 0 := h
      linear_combination hkey - (((x : ℝ) + y) + 2 * r * Real.sqrt 2) * this
    exact two_sq_ne_prime hp hp2 (by exact_mod_cast ht)

theorem lemmaH_conditional {N : ℕ} (D : CongruentDissection N) {θ : ℝ} (hθ0 : 0 < θ)
    (hθ2 : θ < Real.pi / 2) (hcore : GenericIndep θ ∨ HCore θ)
    {p q : Fin 3} (hpq : p ≠ q) (hmp : D.model.angleAt p = θ) (hmq : D.model.angleAt q = Real.pi / 2)
    {i j : Fin 3} (hij : i ≠ j) (hi : D.target.angleAt i = θ) (hj : D.target.angleAt j = θ) :
    ¬ (N.Prime ∧ 5 ≤ N) := by
  rintro ⟨hN, hN5⟩
  obtain ⟨r, x, y, h⟩ := count_eq D hθ0 hθ2 hpq hmp hmq hij hi hj
  have hC : HCore θ := hcore.elim generic_kill id
  exact hC r x y N hN hN5 h.symm

theorem lemmaH_pi_div_four {N : ℕ} (D : CongruentDissection N)
    {p q : Fin 3} (hpq : p ≠ q) (hmp : D.model.angleAt p = Real.pi / 4)
    (hmq : D.model.angleAt q = Real.pi / 2)
    {i j : Fin 3} (hij : i ≠ j) (hi : D.target.angleAt i = Real.pi / 4)
    (hj : D.target.angleAt j = Real.pi / 4) :
    ¬ (N.Prime ∧ 5 ≤ N) :=
  lemmaH_conditional D (by positivity) (by linarith [Real.pi_pos]) (Or.inr core_pi_div_four)
    hpq hmp hmq hij hi hj

end Erdos634.Geometry.CaseA.LemmaH
end PackMod_38_04

section PackMod_38_05
open scoped Classical
open Erdos634.Geometry Erdos634.BaseBetaTargetCoord Erdos634.CertCoord

namespace Erdos634.Draft.RWPieces

theorem eq_of_sq_eq {d v : ℝ} (hd : 0 ≤ d) (hv : 0 ≤ v) (h : d ^ 2 = v ^ 2) : d = v := by
  nlinarith [sq_nonneg (d - v), sq_nonneg (d + v)]

variable {e f : ℝ}

noncomputable def xP (e f : ℝ) : ℝ := baseLen e f - e * f ^ 2

theorem xP_eq (e f : ℝ) : xP e f = e * (2 * f ^ 2 - e ^ 2) := by
  unfold xP baseLen Nq; ring

theorem xP_pos (he : 0 < e) (hef : e < f) : 0 < xP e f := by
  rw [xP_eq]; have : 0 < f := lt_trans he hef
  exact mul_pos he (by nlinarith)

theorem xP_lt (he : 0 < e) (hef : e < f) : xP e f < baseLen e f := by
  unfold xP; have : 0 < f := lt_trans he hef; nlinarith [mul_pos he (pow_pos this 2)]

theorem det_w (he : 0 < e) (hef : e < f) :
    det3 (baseLen e f / 2) (height e f) 0 0 (xP e f) 0 ≠ 0 := by
  have := mul_pos (xP_pos he hef) (height_pos he hef)
  unfold det3; nlinarith

theorem det_e (he : 0 < e) (hef : e < f) :
    det3 (baseLen e f / 2) (height e f) (xP e f) 0 (baseLen e f) 0 ≠ 0 := by
  have := mul_pos (sub_pos.mpr (xP_lt he hef)) (height_pos he hef)
  unfold det3; nlinarith

noncomputable def wTri (he : 0 < e) (hef : e < f) : Tri :=
  mkTri (baseLen e f / 2) (height e f) 0 0 (xP e f) 0 (det_w he hef)

noncomputable def eTri (he : 0 < e) (hef : e < f) : Tri :=
  mkTri (baseLen e f / 2) (height e f) (xP e f) 0 (baseLen e f) 0 (det_e he hef)

theorem d_AW (he : 0 < e) (hef : e < f) :
    dist (mkPt (baseLen e f / 2) (height e f)) (mkPt 0 0) = f ^ 3 := by
  rw [dist_comm]; exact dist_leg₀ he hef

theorem d_AE (he : 0 < e) (hef : e < f) :
    dist (mkPt (baseLen e f / 2) (height e f)) (mkPt (baseLen e f) 0) = f ^ 3 := by
  rw [dist_comm]; exact dist_leg₁ he hef

theorem d_WP (he : 0 < e) (hef : e < f) :
    dist (mkPt 0 0) (mkPt (xP e f) 0) = e * (2 * f ^ 2 - e ^ 2) := by
  have hx := xP_pos he hef
  have hf : 0 < f := lt_trans he hef
  refine eq_of_sq_eq dist_nonneg (by rw [← xP_eq]; exact hx.le) ?_
  rw [dist_sq_mkPt, ← xP_eq]; ring

theorem d_PE (he : 0 < e) (hef : e < f) :
    dist (mkPt (xP e f) 0) (mkPt (baseLen e f) 0) = e * f ^ 2 := by
  have hf : 0 < f := lt_trans he hef
  refine eq_of_sq_eq dist_nonneg (by positivity) ?_
  rw [dist_sq_mkPt]
  have : baseLen e f - xP e f = e * f ^ 2 := by unfold xP; ring
  have h2 : (xP e f - baseLen e f) ^ 2 = (e * f ^ 2) ^ 2 := by rw [← this]; ring
  rw [h2]; ring

theorem d_AP (he : 0 < e) (hef : e < f) :
    dist (mkPt (baseLen e f / 2) (height e f)) (mkPt (xP e f) 0) = f * (f ^ 2 - e ^ 2) := by
  have hf : 0 < f := lt_trans he hef
  have hD := sq_sqrtD he hef
  refine eq_of_sq_eq dist_nonneg (mul_nonneg hf.le (by nlinarith)) ?_
  rw [dist_sq_mkPt]
  have hH : height e f ^ 2 = (f ^ 2 - e ^ 2) ^ 2 * (4 * f ^ 2 - e ^ 2) / 4 := by
    unfold height
    rw [div_pow, mul_pow, hD]; unfold Dr; ring
  have hx : baseLen e f / 2 - xP e f = -(e * (f ^ 2 - e ^ 2) / 2) := by
    rw [xP_eq]; unfold baseLen Nq; ring
  rw [hx]
  have : (height e f - 0) ^ 2 = height e f ^ 2 := by ring
  rw [this, hH]; ring

end Erdos634.Draft.RWPieces
end PackMod_38_05

