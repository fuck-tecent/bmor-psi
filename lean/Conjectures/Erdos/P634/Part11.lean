import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic
import Conjectures.Erdos.P634.Part03
import Conjectures.Erdos.P634.Part05
import Conjectures.Erdos.P634.Part07
import Conjectures.Erdos.P634.Part08
import Conjectures.Erdos.P634.Part09
import Conjectures.Erdos.P634.Part10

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

section PackMod_11_01
namespace Erdos634.Draft.TraceCovering

open Erdos634.Geometry Set MeasureTheory

section OneD

variable {ι : Type*}

def PStr (S : Finset ι) (lo hi : ι → ℝ) (x : ℝ) : Prop := ∃ i ∈ S, lo i < x ∧ x < hi i

def PCov (S : Finset ι) (lo hi : ι → ℝ) (x : ℝ) : Prop := ∃ i ∈ S, lo i ≤ x ∧ x ≤ hi i

theorem pstr_iff_mem_iUnion (S : Finset ι) (lo hi : ι → ℝ) (x : ℝ) :
    PStr S lo hi x ↔ x ∈ ⋃ i ∈ S, Ioo (lo i) (hi i) := by
  simp only [PStr, Set.mem_iUnion, Set.mem_Ioo, exists_prop]

theorem isClosed_not_pstr (S : Finset ι) (lo hi : ι → ℝ) :
    IsClosed {x | ¬ PStr S lo hi x} := by
  have : {x | ¬ PStr S lo hi x} = (⋃ i ∈ S, Ioo (lo i) (hi i))ᶜ := by
    ext x; rw [Set.mem_setOf_eq, Set.mem_compl_iff, ← pstr_iff_mem_iUnion]
  rw [this, isClosed_compl_iff]
  exact isOpen_biUnion fun i _ => isOpen_Ioo

open Classical in

theorem sum_inside_eq (S : Finset ι) (lo hi : ι → ℝ) (hle : ∀ i ∈ S, lo i ≤ hi i)
    (hmeet : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (Icc (lo i) (hi i) ∩ Icc (lo j) (hi j)).Subsingleton)
    {s t : ℝ} (hst : s ≤ t) (F : Set ℝ) (hF : F.Finite)
    (hcov : ∀ x ∈ Ioo s t, x ∉ F → PCov S lo hi x)
    (hs : ¬ PStr S lo hi s) (ht : ¬ PStr S lo hi t) :
    ∑ i ∈ S.filter (fun i => s ≤ lo i ∧ hi i ≤ t), (hi i - lo i) = t - s := by
  set I := S.filter (fun i => s ≤ lo i ∧ hi i ≤ t) with hI
  set U : Set ℝ := ⋃ i ∈ I, Icc (lo i) (hi i) with hU
  have hmeas : volume U = ∑ i ∈ I, volume (Icc (lo i) (hi i)) := by
    refine measure_biUnion_finset₀ ?_ (fun i _ => measurableSet_Icc.nullMeasurableSet)
    intro i hi j hj hij
    exact (hmeet i (Finset.mem_filter.mp hi).1 j (Finset.mem_filter.mp hj).1 hij).measure_zero volume
  have hsub : U ⊆ Icc s t := by
    intro x hx
    obtain ⟨i, hiI, hxi⟩ := Set.mem_iUnion₂.mp hx
    have := (Finset.mem_filter.mp hiI).2
    exact ⟨this.1.trans hxi.1, hxi.2.trans this.2⟩
  have hsup : Icc s t ⊆ U ∪ (F ∪ {s, t}) := by
    intro x hx
    by_cases hxs : x = s
    · exact Or.inr (Or.inr (by simp [hxs]))
    by_cases hxt : x = t
    · exact Or.inr (Or.inr (by simp [hxt]))
    by_cases hxF : x ∈ F
    · exact Or.inr (Or.inl hxF)
    left
    have hxo : x ∈ Ioo s t := ⟨lt_of_le_of_ne hx.1 (Ne.symm hxs), lt_of_le_of_ne hx.2 hxt⟩
    obtain ⟨i, hiS, h1, h2⟩ := hcov x hxo hxF
    refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_filter.mpr ⟨hiS, ?_, ?_⟩, h1, h2⟩
    · by_contra hc
      push Not at hc
      exact hs ⟨i, hiS, hc, lt_of_lt_of_le hxo.1 h2⟩
    · by_contra hc
      push Not at hc
      exact ht ⟨i, hiS, lt_of_le_of_lt h1 hxo.2, hc⟩
  have hnull : volume (F ∪ {s, t}) = 0 :=
    (hF.union ((Set.finite_singleton t).insert s)).measure_zero volume
  have hU_eq : volume U = ENNReal.ofReal (t - s) := by
    apply le_antisymm
    · rw [← Real.volume_Icc]; exact measure_mono hsub
    · rw [← Real.volume_Icc]
      calc volume (Icc s t) ≤ volume (U ∪ (F ∪ {s, t})) := measure_mono hsup
        _ ≤ volume U + volume (F ∪ {s, t}) := measure_union_le _ _
        _ = volume U := by rw [hnull, add_zero]
  rw [hmeas] at hU_eq
  simp only [Real.volume_Icc] at hU_eq
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi =>
    sub_nonneg.mpr (hle i (Finset.mem_filter.mp hi).1))] at hU_eq
  exact (ENNReal.ofReal_eq_ofReal_iff (Finset.sum_nonneg fun i hi =>
    sub_nonneg.mpr (hle i (Finset.mem_filter.mp hi).1)) (sub_nonneg.mpr hst)).mp hU_eq

open Classical in

theorem first_common_junction_1d (S₁ S₂ : Finset ι) (lo hi : ι → ℝ)
    (hle₁ : ∀ i ∈ S₁, lo i ≤ hi i) (hle₂ : ∀ i ∈ S₂, lo i ≤ hi i)
    (hmeet₁ : ∀ i ∈ S₁, ∀ j ∈ S₁, i ≠ j → (Icc (lo i) (hi i) ∩ Icc (lo j) (hi j)).Subsingleton)
    (hmeet₂ : ∀ i ∈ S₂, ∀ j ∈ S₂, i ≠ j → (Icc (lo i) (hi i) ∩ Icc (lo j) (hi j)).Subsingleton)
    {ℓ L : ℝ} (hℓ : 0 < ℓ) (hℓL : ℓ ≤ L)
    (hseed : ∀ y ∈ Ioo 0 ℓ, PStr S₁ lo hi y ∨ PStr S₂ lo hi y)
    (h0 : ¬ PStr S₁ lo hi 0 ∧ ¬ PStr S₂ lo hi 0)
    (hL : ¬ PStr S₁ lo hi L ∧ ¬ PStr S₂ lo hi L)
    (F : Set ℝ) (hF : F.Finite)
    (hwall : ∀ a b, 0 ≤ a → b ≤ L → (∀ y ∈ Ioo a b, PStr S₁ lo hi y ∨ PStr S₂ lo hi y) →
      ∀ x ∈ Ioo a b, x ∉ F → PCov S₁ lo hi x ∧ PCov S₂ lo hi x) :
    ∃ x₀, ℓ ≤ x₀ ∧ x₀ ≤ L ∧ ¬ PStr S₁ lo hi x₀ ∧ ¬ PStr S₂ lo hi x₀ ∧
      (∀ y ∈ Ioo 0 x₀, PStr S₁ lo hi y ∨ PStr S₂ lo hi y) ∧
      ∑ i ∈ S₁.filter (fun i => 0 ≤ lo i ∧ hi i ≤ x₀), (hi i - lo i) = x₀ ∧
      ∑ i ∈ S₂.filter (fun i => 0 ≤ lo i ∧ hi i ≤ x₀), (hi i - lo i) = x₀ := by
  set G : Set ℝ := Icc ℓ L ∩ ({x | ¬ PStr S₁ lo hi x} ∩ {x | ¬ PStr S₂ lo hi x}) with hG
  have hGc : IsCompact G :=
    isCompact_Icc.inter_right ((isClosed_not_pstr S₁ lo hi).inter (isClosed_not_pstr S₂ lo hi))
  have hLG : L ∈ G := ⟨⟨hℓL, le_rfl⟩, hL.1, hL.2⟩
  have hGne : G.Nonempty := ⟨L, hLG⟩
  set x₀ := sInf G with hx₀
  have hx₀G : x₀ ∈ G := hGc.sInf_mem hGne
  have hbdd : BddBelow G := hGc.bddBelow
  obtain ⟨⟨hℓx, hxL⟩, hn₁, hn₂⟩ := hx₀G
  have hmin : ∀ y ∈ Ioo 0 x₀, PStr S₁ lo hi y ∨ PStr S₂ lo hi y := by
    intro y hy
    by_cases hyℓ : y < ℓ
    · exact hseed y ⟨hy.1, hyℓ⟩
    · by_contra hc
      push Not at hc
      have hyG : y ∈ G := ⟨⟨not_lt.mp hyℓ, (le_of_lt hy.2).trans hxL⟩, hc.1, hc.2⟩
      exact absurd (csInf_le hbdd hyG) (not_le.mpr hy.2)
  have hx0pos : 0 < x₀ := lt_of_lt_of_le hℓ hℓx
  have hcov := hwall 0 x₀ le_rfl hxL hmin
  refine ⟨x₀, hℓx, hxL, hn₁, hn₂, hmin, ?_, ?_⟩
  · have := sum_inside_eq S₁ lo hi hle₁ hmeet₁ hx0pos.le F hF (fun x hx hxF => (hcov x hx hxF).1)
      h0.1 hn₁
    rwa [sub_zero] at this
  · have := sum_inside_eq S₂ lo hi hle₂ hmeet₂ hx0pos.le F hF (fun x hx hxF => (hcov x hx hxF).2)
      h0.2 hn₂
    rwa [sub_zero] at this

end OneD

section Line

variable {N : ℕ} {f : Plane →ₗ[ℝ] ℝ} {c : ℝ} {X u : Plane}

theorem exists_param (hf : f ≠ 0) (hX : f X = c) (hu : f u = 0) (hu0 : u ≠ 0)
    {y : Plane} (hy : f y = c) : ∃ s : ℝ, y = X + s • u := by
  have hrank := LinearMap.finrank_range_add_finrank_ker f
  have hdim : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin
  have hrange : Module.finrank ℝ (LinearMap.range f) = 1 := by
    have htop : LinearMap.range f = ⊤ := by
      obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
        by_contra h; push Not at h; exact hf (LinearMap.ext h)
      rw [eq_top_iff]; intro r _
      exact ⟨(r / f v) • v, by simp [hv]⟩
    rw [htop, finrank_top, Module.finrank_self]
  have hk1 : Module.finrank ℝ (LinearMap.ker f) = 1 := by omega
  obtain ⟨s, hs⟩ := (finrank_eq_one_iff_of_nonzero'
      (⟨u, LinearMap.mem_ker.mpr hu⟩ : LinearMap.ker f) (by simpa using hu0)).mp hk1
      ⟨y - X, LinearMap.mem_ker.mpr (by rw [map_sub, hy, hX, sub_self])⟩
  have h2 : s • u = y - X := by simpa using congrArg Subtype.val hs
  exact ⟨s, by rw [h2]; abel⟩

open Classical in

noncomputable def par (X u y : Plane) : ℝ := if h : ∃ s : ℝ, y = X + s • u then h.choose else 0

theorem par_spec {y : Plane} (h : ∃ s : ℝ, y = X + s • u) : y = X + par X u y • u := by
  unfold par; rw [dif_pos h]; exact h.choose_spec

theorem par_add (hu0 : u ≠ 0) (s : ℝ) : par X u (X + s • u) = s := by
  have h : ∃ t : ℝ, X + s • u = X + t • u := ⟨s, rfl⟩
  have := add_left_cancel (par_spec h)
  exact (smul_left_injective ℝ hu0 this).symm

noncomputable def lm (X u : Plane) : ℝ →ᵃ[ℝ] Plane := AffineMap.lineMap X (X + u)

theorem lm_apply (s : ℝ) : lm X u s = X + s • u := by
  simp only [lm, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left]
  abel

theorem lm_injective (hu0 : u ≠ 0) : Function.Injective (fun s : ℝ => X + s • u) := by
  intro s t h
  exact smul_left_injective ℝ hu0 (add_left_cancel h)

theorem segment_param (s t : ℝ) :
    segment ℝ (X + s • u) (X + t • u) = (fun x : ℝ => X + x • u) '' Icc (min s t) (max s t) := by
  have h := image_segment ℝ (lm X u) s t
  simp only [lm_apply] at h
  rw [← h, segment_eq_Icc']

theorem openSegment_param {s t : ℝ} (hst : s ≠ t) :
    openSegment ℝ (X + s • u) (X + t • u) =
      (fun x : ℝ => X + x • u) '' Ioo (min s t) (max s t) := by
  have h := image_openSegment ℝ (lm X u) s t
  simp only [lm_apply] at h
  rw [← h, openSegment_eq_Ioo' hst]

theorem dist_param (hu1 : ‖u‖ = 1) (s t : ℝ) :
    dist (X + s • u) (X + t • u) = max s t - min s t := by
  rw [dist_eq_norm, show X + s • u - (X + t • u) = (s - t) • u by module, norm_smul, hu1,
    mul_one, Real.norm_eq_abs, max_sub_min_eq_abs']

end Line

theorem fin3_succ_ne : ∀ x : Fin 3, x ≠ x + 1 := by decide

section Edges

variable {N : ℕ} (D : Dissection N) (X u : Plane)

noncomputable def lo (e : Fin N × Fin 3) : ℝ :=
  min (par X u ((D.tile e.1).pts e.2)) (par X u ((D.tile e.1).pts (e.2 + 1)))

noncomputable def hi (e : Fin N × Fin 3) : ℝ :=
  max (par X u ((D.tile e.1).pts e.2)) (par X u ((D.tile e.1).pts (e.2 + 1)))

def Straddled (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) (y : Plane) : Prop :=
  ∃ e ∈ D.lineChain f c, y ∈ openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1))

variable {D X u} {f : Plane →ₗ[ℝ] ℝ} {c : ℝ}

theorem edge_data (hf : f ≠ 0) (hX : f X = c) (hu : f u = 0) (hu0 : u ≠ 0)
    {e : Fin N × Fin 3}
    (h0 : f ((D.tile e.1).pts e.2) = c) (h1 : f ((D.tile e.1).pts (e.2 + 1)) = c) :
    lo D X u e < hi D X u e ∧
    (D.tile e.1).edge e.2 = (fun x : ℝ => X + x • u) '' Icc (lo D X u e) (hi D X u e) ∧
    openSegment ℝ ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) =
      (fun x : ℝ => X + x • u) '' Ioo (lo D X u e) (hi D X u e) ∧
    (‖u‖ = 1 → dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) =
      hi D X u e - lo D X u e) := by
  have e0 := par_spec (exists_param hf hX hu hu0 h0)
  have e1 := par_spec (exists_param hf hX hu hu0 h1)
  have hne : (D.tile e.1).pts e.2 ≠ (D.tile e.1).pts (e.2 + 1) :=
    (D.tile e.1).indep.injective.ne (fin3_succ_ne e.2)
  have hpne : par X u ((D.tile e.1).pts e.2) ≠ par X u ((D.tile e.1).pts (e.2 + 1)) := by
    intro h; apply hne; rw [e0, e1, h]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [lo, hi]; exact min_lt_max.mpr hpne
  · rw [Tri.edge, e0, e1, segment_param]; rfl
  · rw [e0, e1, openSegment_param hpne]; rfl
  · intro hu1
    rw [e0, e1, dist_param hu1]; rfl

end Edges

section Dictionary

variable {N : ℕ} {D : Dissection N} {X u : Plane} {f g : Plane →ₗ[ℝ] ℝ} {c d : ℝ}

theorem f_param (hX : f X = c) (hu : f u = 0) (s : ℝ) : f (X + s • u) = c := by
  rw [map_add, map_smul, hX, hu, smul_zero, add_zero]

theorem ne_zero_of_norm (hu1 : ‖u‖ = 1) : u ≠ 0 := by
  intro h; rw [h, norm_zero] at hu1; exact zero_ne_one hu1

theorem onLine (hgd : ∀ y, g y = d ↔ f y = c) {e : Fin N × Fin 3} (he : e ∈ D.lineChain g d) :
    f ((D.tile e.1).pts e.2) = c ∧ f ((D.tile e.1).pts (e.2 + 1)) = c := by
  obtain ⟨h0, h1, -⟩ := Dissection.mem_lineChain.mp he
  exact ⟨(hgd _).mp h0, (hgd _).mp h1⟩

theorem str_iff (hgd : ∀ y, g y = d ↔ f y = c) (hf : f ≠ 0) (hX : f X = c) (hu : f u = 0)
    (hu0 : u ≠ 0) (x : ℝ) :
    Straddled D g d (X + x • u) ↔ PStr (D.lineChain g d) (lo D X u) (hi D X u) x := by
  constructor
  · rintro ⟨e, he, hx⟩
    obtain ⟨h0, h1⟩ := onLine hgd he
    rw [(edge_data hf hX hu hu0 h0 h1).2.2.1, (lm_injective hu0).mem_set_image] at hx
    exact ⟨e, he, hx.1, hx.2⟩
  · rintro ⟨e, he, hx1, hx2⟩
    obtain ⟨h0, h1⟩ := onLine hgd he
    refine ⟨e, he, ?_⟩
    rw [(edge_data hf hX hu hu0 h0 h1).2.2.1, (lm_injective hu0).mem_set_image]
    exact ⟨hx1, hx2⟩

theorem mem_edge_iff (hgd : ∀ y, g y = d ↔ f y = c) (hf : f ≠ 0) (hX : f X = c) (hu : f u = 0)
    (hu0 : u ≠ 0) {e : Fin N × Fin 3} (he : e ∈ D.lineChain g d) (x : ℝ) :
    X + x • u ∈ (D.tile e.1).edge e.2 ↔ lo D X u e ≤ x ∧ x ≤ hi D X u e := by
  obtain ⟨h0, h1⟩ := onLine hgd he
  rw [(edge_data hf hX hu hu0 h0 h1).2.1, (lm_injective hu0).mem_set_image]
  rfl

theorem meet (hg : g ≠ 0) (hgd : ∀ y, g y = d ↔ f y = c) (hf : f ≠ 0) (hX : f X = c)
    (hu : f u = 0) (hu0 : u ≠ 0) :
    ∀ e ∈ D.lineChain g d, ∀ e' ∈ D.lineChain g d, e ≠ e' →
      (Icc (lo D X u e) (hi D X u e) ∩ Icc (lo D X u e') (hi D X u e')).Subsingleton := by
  intro e he e' he' hne x hx y hy
  have hle : ∀ {e : Fin N × Fin 3}, e ∈ D.lineChain g d → ∀ z ∈ (D.tile e.1).carrier, g z ≤ d :=
    fun he => (D.tile _).carrier_subset_halfplane g d (Dissection.mem_lineChain.mp he).2.2
  have hsub := D.sameside_edges_subsingleton g d hg hne (hle he) (hle he')
    (D.lineChain_edge_subset he) (D.lineChain_edge_subset he')
  have hmx : X + x • u ∈ (D.tile e.1).edge e.2 ∩ (D.tile e'.1).edge e'.2 :=
    ⟨(mem_edge_iff hgd hf hX hu hu0 he x).mpr hx.1, (mem_edge_iff hgd hf hX hu hu0 he' x).mpr hx.2⟩
  have hmy : X + y • u ∈ (D.tile e.1).edge e.2 ∩ (D.tile e'.1).edge e'.2 :=
    ⟨(mem_edge_iff hgd hf hX hu hu0 he y).mpr hy.1, (mem_edge_iff hgd hf hX hu hu0 he' y).mpr hy.2⟩
  exact lm_injective hu0 (hsub hmx hmy)

theorem inside_iff (hgd : ∀ y, g y = d ↔ f y = c) (hf : f ≠ 0) (hX : f X = c) (hu : f u = 0)
    (hu0 : u ≠ 0) {e : Fin N × Fin 3} (he : e ∈ D.lineChain g d) {s t : ℝ} (hst : s ≤ t) :
    (D.tile e.1).edge e.2 ⊆ segment ℝ (X + s • u) (X + t • u) ↔
      s ≤ lo D X u e ∧ hi D X u e ≤ t := by
  obtain ⟨h0, h1⟩ := onLine hgd he
  obtain ⟨hlt, hedge, -, -⟩ := edge_data hf hX hu hu0 h0 h1
  rw [hedge, segment_param, min_eq_left hst, max_eq_right hst,
    Set.image_subset_image_iff (lm_injective hu0), Set.Icc_subset_Icc_iff hlt.le]

theorem wall_cover_param (hg : g ≠ 0) (hgd : ∀ y, g y = d ↔ f y = c) (hf : f ≠ 0)
    (hX : f X = c) (hu : f u = 0) (hu0 : u ≠ 0) {a b : ℝ} (hab : a < b)
    (hint : ∀ x ∈ Ioo a b, X + x • u ∈ interior D.target.carrier)
    (hwall : ∀ x ∈ Ioo a b, ∀ i, X + x • u ∉ interior (D.tile i).carrier)
    {x : ℝ} (hx : x ∈ Ioo a b) (hxv : X + x • u ∉ D.vertexSet) :
    PCov (D.lineChain g d) (lo D X u) (hi D X u) x := by
  have hne : X + a • u ≠ X + b • u := fun h => hab.ne (lm_injective hu0 h)
  have hopen := openSegment_param (X := X) (u := u) hab.ne
  rw [min_eq_left hab.le, max_eq_right hab.le] at hopen
  have hS : segment ℝ (X + a • u) (X + b • u) ⊆ {y | g y = d} := by
    intro y hy
    rw [segment_param] at hy
    obtain ⟨s, -, rfl⟩ := hy
    exact (hgd _).mpr (f_param hX hu s)
  have hint' : openSegment ℝ (X + a • u) (X + b • u) ⊆ interior D.target.carrier := by
    rw [hopen]; rintro y ⟨s, hs, rfl⟩; exact hint s hs
  have hwall' : ∀ y ∈ openSegment ℝ (X + a • u) (X + b • u), ∀ i,
      y ∉ interior (D.tile i).carrier := by
    rw [hopen]; rintro y ⟨s, hs, rfl⟩; exact hwall s hs
  have hx' : X + x • u ∈ openSegment ℝ (X + a • u) (X + b • u) := by
    rw [hopen]; exact ⟨x, hx, rfl⟩
  obtain ⟨e, he, hxe⟩ := D.wall_cover g d hg hne hS hint' hwall' hx' hxv
  exact ⟨e, he, (mem_edge_iff hgd hf hX hu hu0 he x).mp hxe⟩

theorem finite_vertex_params (hu0 : u ≠ 0) :
    {x : ℝ | X + x • u ∈ D.vertexSet}.Finite :=
  D.vertexSet_finite.preimage (lm_injective hu0).injOn

end Dictionary

section Main

variable {N : ℕ} {D : Dissection N} {X u : Plane} {f g : Plane →ₗ[ℝ] ℝ} {c d : ℝ}

open Classical in

theorem wall_sum (hg : g ≠ 0) (hgd : ∀ y, g y = d ↔ f y = c) (hf : f ≠ 0) (hX : f X = c)
    (hu : f u = 0) (hu1 : ‖u‖ = 1) {s t : ℝ} (hst : s ≤ t)
    (hint : ∀ x ∈ Ioo s t, X + x • u ∈ interior D.target.carrier)
    (hwall : ∀ x ∈ Ioo s t, ∀ i, X + x • u ∉ interior (D.tile i).carrier)
    (hs : ¬ Straddled D g d (X + s • u)) (ht : ¬ Straddled D g d (X + t • u)) :
    ∑ e ∈ (D.lineChain g d).filter
        (fun e => (D.tile e.1).edge e.2 ⊆ segment ℝ (X + s • u) (X + t • u)),
      dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = t - s := by
  have hu0 := ne_zero_of_norm hu1
  have hle : ∀ e ∈ D.lineChain g d, lo D X u e ≤ hi D X u e := fun e he =>
    (edge_data hf hX hu hu0 (onLine hgd he).1 (onLine hgd he).2).1.le
  have key := sum_inside_eq (D.lineChain g d) (lo D X u) (hi D X u) hle
    (meet hg hgd hf hX hu hu0) hst _ (finite_vertex_params hu0)
    (fun x hx hxv => wall_cover_param hg hgd hf hX hu hu0 (lt_trans hx.1 hx.2) hint hwall hx hxv)
    ((str_iff hgd hf hX hu hu0 s).not.mp hs) ((str_iff hgd hf hX hu hu0 t).not.mp ht)
  rw [← key]
  rw [Finset.filter_congr (fun e he => inside_iff hgd hf hX hu hu0 he hst)]
  refine Finset.sum_congr rfl fun e he => ?_
  have he' := (Finset.mem_filter.mp he).1
  exact (edge_data hf hX hu hu0 (onLine hgd he').1 (onLine hgd he').2).2.2.2 hu1

theorem neg_iff (y : Plane) : (-f) y = -c ↔ f y = c := by
  rw [LinearMap.neg_apply, neg_inj]

open Classical in

theorem trace_covering (hf : f ≠ 0) (hX : f X = c) (hu : f u = 0) (hu1 : ‖u‖ = 1)
    {ℓ L : ℝ} (hℓ : 0 < ℓ) (hℓL : ℓ ≤ L)
    (hint : ∀ x ∈ Ioo 0 L, X + x • u ∈ interior D.target.carrier)
    (hstart : ¬ Straddled D f c X ∧ ¬ Straddled D (-f) (-c) X)
    (hend : ¬ Straddled D f c (X + L • u) ∧ ¬ Straddled D (-f) (-c) (X + L • u))
    (hseed : ∃ e ∈ D.lineChain f c ∪ D.lineChain (-f) (-c),
      (D.tile e.1).edge e.2 = segment ℝ X (X + ℓ • u)) :
    ∃ x₀, ℓ ≤ x₀ ∧ x₀ ≤ L ∧
      ¬ Straddled D f c (X + x₀ • u) ∧ ¬ Straddled D (-f) (-c) (X + x₀ • u) ∧
      (∀ y ∈ Ioo 0 x₀, Straddled D f c (X + y • u) ∨ Straddled D (-f) (-c) (X + y • u)) ∧
      ∑ e ∈ (D.lineChain f c).filter
          (fun e => (D.tile e.1).edge e.2 ⊆ segment ℝ X (X + x₀ • u)),
        dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = x₀ ∧
      ∑ e ∈ (D.lineChain (-f) (-c)).filter
          (fun e => (D.tile e.1).edge e.2 ⊆ segment ℝ X (X + x₀ • u)),
        dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = x₀ := by
  have hu0 := ne_zero_of_norm hu1
  have hf' : (-f : Plane →ₗ[ℝ] ℝ) ≠ 0 := fun h => hf (neg_eq_zero.mp h)
  have hgd₁ : ∀ y, f y = c ↔ f y = c := fun _ => Iff.rfl
  have hgd₂ : ∀ y, (-f) y = -c ↔ f y = c := neg_iff
  have hX0 : X = X + (0 : ℝ) • u := by rw [zero_smul, add_zero]
  set S₁ := D.lineChain f c
  set S₂ := D.lineChain (-f) (-c)
  have hs₁ := str_iff (D := D) hgd₁ hf hX hu hu0
  have hs₂ := str_iff (D := D) hgd₂ hf hX hu hu0
  have hle₁ : ∀ e ∈ S₁, lo D X u e ≤ hi D X u e := fun e he =>
    (edge_data hf hX hu hu0 (onLine hgd₁ he).1 (onLine hgd₁ he).2).1.le
  have hle₂ : ∀ e ∈ S₂, lo D X u e ≤ hi D X u e := fun e he =>
    (edge_data hf hX hu hu0 (onLine hgd₂ he).1 (onLine hgd₂ he).2).1.le
  
  have hseed' : ∀ y ∈ Ioo 0 ℓ, PStr S₁ (lo D X u) (hi D X u) y ∨ PStr S₂ (lo D X u) (hi D X u) y := by
    obtain ⟨e, he, hedge⟩ := hseed
    have hseg : segment ℝ X (X + ℓ • u) = (fun x : ℝ => X + x • u) '' Icc 0 ℓ := by
      have h1 : segment ℝ X (X + ℓ • u) = segment ℝ (X + (0 : ℝ) • u) (X + ℓ • u) := by
        rw [zero_smul, add_zero]
      rw [h1, segment_param, min_eq_left hℓ.le, max_eq_right hℓ.le]
    intro y hy
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨h0, h1⟩ := onLine hgd₁ he
      obtain ⟨hlt, hE, -, -⟩ := edge_data hf hX hu hu0 h0 h1
      rw [hE, hseg, Set.image_eq_image (lm_injective hu0), Set.Icc_eq_Icc_iff hlt.le] at hedge
      exact Or.inl ⟨e, he, by rw [hedge.1]; exact hy.1, by rw [hedge.2]; exact hy.2⟩
    · obtain ⟨h0, h1⟩ := onLine hgd₂ he
      obtain ⟨hlt, hE, -, -⟩ := edge_data hf hX hu hu0 h0 h1
      rw [hE, hseg, Set.image_eq_image (lm_injective hu0), Set.Icc_eq_Icc_iff hlt.le] at hedge
      exact Or.inr ⟨e, he, by rw [hedge.1]; exact hy.1, by rw [hedge.2]; exact hy.2⟩
  have h0 : ¬ PStr S₁ (lo D X u) (hi D X u) 0 ∧ ¬ PStr S₂ (lo D X u) (hi D X u) 0 := by
    rw [← (hs₁ 0).not, ← (hs₂ 0).not, ← hX0]; exact hstart
  have hL : ¬ PStr S₁ (lo D X u) (hi D X u) L ∧ ¬ PStr S₂ (lo D X u) (hi D X u) L := by
    rw [← (hs₁ L).not, ← (hs₂ L).not]; exact hend
  
  have hwall : ∀ a b, 0 ≤ a → b ≤ L →
      (∀ y ∈ Ioo a b, PStr S₁ (lo D X u) (hi D X u) y ∨ PStr S₂ (lo D X u) (hi D X u) y) →
      ∀ x ∈ Ioo a b, x ∉ {x : ℝ | X + x • u ∈ D.vertexSet} →
        PCov S₁ (lo D X u) (hi D X u) x ∧ PCov S₂ (lo D X u) (hi D X u) x := by
    intro a b ha hb hstr x hx hxv
    have hint' : ∀ y ∈ Ioo a b, X + y • u ∈ interior D.target.carrier := fun y hy =>
      hint y ⟨lt_of_le_of_lt ha hy.1, lt_of_lt_of_le hy.2 hb⟩
    have hwall' : ∀ y ∈ Ioo a b, ∀ i, X + y • u ∉ interior (D.tile i).carrier := by
      intro y hy
      rcases hstr y hy with h | h
      · obtain ⟨e, he, hy'⟩ := (hs₁ y).mpr h
        exact D.edge_point_not_interior (openSegment_subset_segment ℝ _ _ hy')
      · obtain ⟨e, he, hy'⟩ := (hs₂ y).mpr h
        exact D.edge_point_not_interior (openSegment_subset_segment ℝ _ _ hy')
    exact ⟨wall_cover_param hf hgd₁ hf hX hu hu0 (lt_trans hx.1 hx.2) hint' hwall' hx hxv,
      wall_cover_param hf' hgd₂ hf hX hu hu0 (lt_trans hx.1 hx.2) hint' hwall' hx hxv⟩
  obtain ⟨x₀, hℓx, hxL, hn₁, hn₂, hmin, hsum₁, hsum₂⟩ :=
    first_common_junction_1d S₁ S₂ (lo D X u) (hi D X u) hle₁ hle₂
      (meet hf hgd₁ hf hX hu hu0) (meet hf' hgd₂ hf hX hu hu0) hℓ hℓL hseed' h0 hL
      _ (finite_vertex_params hu0) hwall
  have hx0 : (0 : ℝ) ≤ x₀ := hℓ.le.trans hℓx
  have conv : ∀ {g : Plane →ₗ[ℝ] ℝ} {d : ℝ} (hgd : ∀ y, g y = d ↔ f y = c),
      ∑ e ∈ (D.lineChain g d).filter (fun e => 0 ≤ lo D X u e ∧ hi D X u e ≤ x₀),
        (hi D X u e - lo D X u e) = x₀ →
      ∑ e ∈ (D.lineChain g d).filter
          (fun e => (D.tile e.1).edge e.2 ⊆ segment ℝ X (X + x₀ • u)),
        dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)) = x₀ := by
    intro g d hgd hsum
    have hfil : (D.lineChain g d).filter
          (fun e => (D.tile e.1).edge e.2 ⊆ segment ℝ X (X + x₀ • u)) =
        (D.lineChain g d).filter (fun e => 0 ≤ lo D X u e ∧ hi D X u e ≤ x₀) := by
      refine Finset.filter_congr (fun e he => ?_)
      have := inside_iff hgd hf hX hu hu0 he hx0
      rwa [← hX0] at this
    rw [hfil]
    refine Eq.trans (Finset.sum_congr rfl fun e he => ?_) hsum
    have he' := (Finset.mem_filter.mp he).1
    exact (edge_data hf hX hu hu0 (onLine hgd he').1 (onLine hgd he').2).2.2.2 hu1
  refine ⟨x₀, hℓx, hxL, (hs₁ x₀).not.mpr hn₁, (hs₂ x₀).not.mpr hn₂, fun y hy => ?_,
    conv hgd₁ hsum₁, conv hgd₂ hsum₂⟩
  rcases hmin y hy with h | h
  · exact Or.inl ((hs₁ y).mpr h)
  · exact Or.inr ((hs₂ y).mpr h)

end Main

section Start

variable {N : ℕ} {D : Dissection N} {X u : Plane} {f g : Plane →ₗ[ℝ] ℝ} {c d : ℝ}

theorem not_straddled_of_outside_after (hgd : ∀ y, g y = d ↔ f y = c) (hf : f ≠ 0) (hX : f X = c)
    (hu : f u = 0) (hu0 : u ≠ 0) {x₀ : ℝ}
    (hout : ∀ t, x₀ < t → X + t • u ∉ D.target.carrier) :
    ¬ Straddled D g d (X + x₀ • u) := by
  rw [str_iff hgd hf hX hu hu0]
  rintro ⟨e, he, h1, h2⟩
  apply hout ((x₀ + hi D X u e) / 2) (by linarith)
  have hm : X + ((x₀ + hi D X u e) / 2) • u ∈ (D.tile e.1).edge e.2 :=
    (mem_edge_iff hgd hf hX hu hu0 he _).mpr ⟨by linarith, by linarith⟩
  exact tile_subset_target D e.1 ((D.tile e.1).edge_subset_carrier e.2 hm)

theorem not_straddled_of_outside_before (hgd : ∀ y, g y = d ↔ f y = c) (hf : f ≠ 0)
    (hX : f X = c) (hu : f u = 0) (hu0 : u ≠ 0) {x₀ : ℝ}
    (hout : ∀ t, t < x₀ → X + t • u ∉ D.target.carrier) :
    ¬ Straddled D g d (X + x₀ • u) := by
  rw [str_iff hgd hf hX hu hu0]
  rintro ⟨e, he, h1, h2⟩
  apply hout ((x₀ + lo D X u e) / 2) (by linarith)
  have hm : X + ((x₀ + lo D X u e) / 2) • u ∈ (D.tile e.1).edge e.2 :=
    (mem_edge_iff hgd hf hX hu hu0 he _).mpr ⟨by linarith, by linarith⟩
  exact tile_subset_target D e.1 ((D.tile e.1).edge_subset_carrier e.2 hm)

theorem not_straddled_of_near_interior (hgd : ∀ y, g y = d ↔ f y = c) (hf : f ≠ 0)
    (hX : f X = c) (hu : f u = 0) (hu0 : u ≠ 0) {x₀ : ℝ}
    (hnear : ∀ δ > 0, ∃ x, |x - x₀| < δ ∧ ∃ i, X + x • u ∈ interior (D.tile i).carrier) :
    ¬ Straddled D g d (X + x₀ • u) := by
  rw [str_iff hgd hf hX hu hu0]
  rintro ⟨e, he, h1, h2⟩
  obtain ⟨x, hx, i, hi⟩ := hnear (min (x₀ - lo D X u e) (hi D X u e - x₀))
    (lt_min (by linarith) (by linarith))
  have hx1 := lt_of_lt_of_le hx (min_le_left _ _)
  have hx2 := lt_of_lt_of_le hx (min_le_right _ _)
  rw [abs_lt] at hx1 hx2
  have hm : X + x • u ∈ (D.tile e.1).edge e.2 :=
    (mem_edge_iff hgd hf hX hu hu0 he _).mpr ⟨by linarith, by linarith⟩
  exact D.edge_point_not_interior hm i hi

theorem near_interior_of_across (T : Tri) (hf : f ≠ 0) (hX : f X = c) (hu : f u = 0) (hu0 : u ≠ 0)
    {x₀ : ℝ} (hY : X + x₀ • u ∈ T.carrier) {p q : Plane} (hp : p ∈ T.carrier) (hq : q ∈ T.carrier)
    (hpc : f p < c) (hqc : c < f q) :
    ∀ δ > 0, ∃ x, |x - x₀| < δ ∧ X + x • u ∈ interior T.carrier := by
  intro δ hδ
  have hcl : closure (interior T.carrier) = T.carrier := by
    rw [T.convex.closure_interior_eq_closure_of_nonempty_interior T.interior_nonempty,
      T.isCompact.isClosed.closure_eq]
  have hfc : Continuous f := LinearMap.continuous_of_finiteDimensional f
  obtain ⟨p', hp'1, hp'2⟩ := mem_closure_iff.mp (hcl.symm ▸ hp : p ∈ closure (interior T.carrier))
    {y | f y < c} (isOpen_lt hfc continuous_const) hpc
  obtain ⟨q', hq'1, hq'2⟩ := mem_closure_iff.mp (hcl.symm ▸ hq : q ∈ closure (interior T.carrier))
    {y | c < f y} (isOpen_lt continuous_const hfc) hqc
  simp only [Set.mem_setOf_eq] at hp'1 hq'1
  set l := (c - f p') / (f q' - f p') with hl
  have hden : 0 < f q' - f p' := by linarith
  have hl0 : 0 < l := div_pos (by linarith) hden
  have hl1 : l < 1 := (div_lt_one hden).mpr (by linarith)
  set W := (1 - l) • p' + l • q' with hW
  have hWint : W ∈ interior T.carrier :=
    T.convex.interior hp'2 hq'2 (by linarith) hl0.le (by ring)
  have hfW : f W = c := by
    rw [hW, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hl]
    field_simp
    ring
  obtain ⟨w, hw⟩ := exists_param hf hX hu hu0 hfW
  by_cases hwx : w = x₀
  · exact ⟨x₀, by simp [hδ], by rw [← hwx, ← hw]; exact hWint⟩
  · have hseg := T.convex.openSegment_closure_interior_subset_interior (subset_closure hY) hWint
    have hwpos : 0 < |w - x₀| := abs_pos.mpr (sub_ne_zero.mpr hwx)
    set r := min (1 / 2) (δ / (2 * |w - x₀|)) with hr
    have hr0 : 0 < r := lt_min (by norm_num) (div_pos hδ (by positivity))
    have hr1 : r < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    refine ⟨x₀ + r * (w - x₀), ?_, hseg ⟨1 - r, r, by linarith, hr0, by ring, ?_⟩⟩
    · rw [add_sub_cancel_left, abs_mul, abs_of_pos hr0]
      have : r * |w - x₀| ≤ δ / 2 := by
        calc r * |w - x₀| ≤ δ / (2 * |w - x₀|) * |w - x₀| :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hwpos.le
          _ = δ / 2 := by field_simp
      linarith
    · rw [hw]; module

theorem vertex_ray_out (T : Tri) (k : Fin 3) {v : Plane} (hv : v ≠ 0)
    (hin : T.pts k + v ∈ T.carrier) {t : ℝ} (ht : t < 0) : T.pts k + t • v ∉ T.carrier := by
  intro hy
  have hnn : ∀ y ∈ T.carrier, ∀ i, 0 ≤ T.basis.coord i y := by
    intro y hy' i; rw [T.carrier_eq_nonneg_coord] at hy'; exact hy' i
  have hsplit : ∀ y, T.basis.coord k y + ∑ i ∈ Finset.univ.erase k, T.basis.coord i y = 1 := by
    intro y
    rw [Finset.add_sum_erase _ (fun i => T.basis.coord i y) (Finset.mem_univ k)]
    exact T.basis.sum_coord_apply_eq_one y
  have hle1 : ∀ y ∈ T.carrier, T.basis.coord k y ≤ 1 := by
    intro y hy'
    have := hsplit y
    have := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ.erase k) => hnn y hy' i)
    linarith
  have hgk : T.basis.coord k (T.pts k) = 1 := T.basis.coord_apply_eq k
  set a := 1 / (1 - t) with ha
  set b := -t / (1 - t) with hb
  have h1t : 0 < 1 - t := by linarith
  have hab : a + b = 1 := by rw [ha, hb]; field_simp; ring
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := div_pos (by linarith) h1t
  have hcomb : a • (T.pts k + t • v) + b • (T.pts k + v) = T.pts k := by
    have e1 : a • (T.pts k + t • v) + b • (T.pts k + v) = (a + b) • T.pts k + (a * t + b) • v := by
      module
    have e2 : a * t + b = 0 := by rw [ha, hb]; field_simp; ring
    rw [e1, hab, e2, one_smul, zero_smul, add_zero]
  have hval := Convex.combo_affine_apply (f := T.basis.coord k) (x := T.pts k + t • v)
    (y := T.pts k + v) hab
  rw [hcomb, hgk] at hval
  simp only [smul_eq_mul] at hval
  have hy1 := hle1 _ hy
  have hz1 := hle1 _ hin
  have hz : T.basis.coord k (T.pts k + v) = 1 := by nlinarith
  have hz0 : ∑ i ∈ Finset.univ.erase k, T.basis.coord i (T.pts k + v) = 0 := by
    have := hsplit (T.pts k + v); linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn _ hin i)).mp hz0
  obtain ⟨j, m, hjk, hmk, hjm⟩ : ∃ j m : Fin 3, j ≠ k ∧ m ≠ k ∧ j ≠ m := by
    fin_cases k <;> decide
  obtain ⟨m', hm'⟩ := T.eq_vertex_of_two_coords_zero hjm
    (hzero j (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩))
    (hzero m (Finset.mem_erase.mpr ⟨hmk, Finset.mem_univ m⟩))
  have hc : T.basis.coord k (T.basis m') = 1 := by
    have hbm : T.basis m' = T.pts m' := rfl
    rw [hbm, ← hm']; exact hz
  rw [AffineBasis.coord_apply] at hc
  split_ifs at hc with hkm
  · subst hkm
    exact hv (by simpa using hm')
  · norm_num at hc

end Start

section Prefix

variable {N : ℕ} {D : Dissection N} {X u : Plane} {f g : Plane →ₗ[ℝ] ℝ} {c d : ℝ}

open Classical in

theorem junction_partial_sum (hg : g ≠ 0) (hgd : ∀ y, g y = d ↔ f y = c) (hf : f ≠ 0)
    (hX : f X = c) (hu : f u = 0) (hu1 : ‖u‖ = 1) {x₀ : ℝ} (hx0 : 0 ≤ x₀)
    (hint : ∀ x ∈ Ioo 0 x₀, X + x • u ∈ interior D.target.carrier)
    (hwall : ∀ x ∈ Ioo 0 x₀, ∀ i, X + x • u ∉ interior (D.tile i).carrier)
    (h0 : ¬ Straddled D g d X) {e : Fin N × Fin 3} (he : e ∈ D.lineChain g d)
    (hin : (D.tile e.1).edge e.2 ⊆ segment ℝ X (X + x₀ • u)) {p : Plane}
    (hp : p = (D.tile e.1).pts e.2 ∨ p = (D.tile e.1).pts (e.2 + 1)) :
    ∑ e' ∈ (D.lineChain g d).filter (fun e' => (D.tile e'.1).edge e'.2 ⊆ segment ℝ X p),
      dist ((D.tile e'.1).pts e'.2) ((D.tile e'.1).pts (e'.2 + 1)) = dist X p := by
  have hu0 := ne_zero_of_norm hu1
  have hX0 : X + (0 : ℝ) • u = X := by rw [zero_smul, add_zero]
  obtain ⟨h0e, h1e⟩ := onLine hgd he
  obtain ⟨hlt, hedge, -, -⟩ := edge_data hf hX hu hu0 h0e h1e
  
  have hpline : f p = c := by rcases hp with rfl | rfl <;> assumption
  have hpe := par_spec (exists_param hf hX hu hu0 hpline)
  set t := par X u p with ht
  have htlo : t = lo D X u e ∨ t = hi D X u e := by
    have e0 := par_spec (exists_param hf hX hu hu0 h0e)
    have e1 := par_spec (exists_param hf hX hu hu0 h1e)
    rcases hp with rfl | rfl
    · rcases le_total (par X u ((D.tile e.1).pts e.2)) (par X u ((D.tile e.1).pts (e.2 + 1))) with
        h | h
      · left; simp only [lo, ht]; rw [min_eq_left h]
      · right; simp only [hi, ht]; rw [max_eq_left h]
    · rcases le_total (par X u ((D.tile e.1).pts e.2)) (par X u ((D.tile e.1).pts (e.2 + 1))) with
        h | h
      · right; simp only [hi, ht]; rw [max_eq_right h]
      · left; simp only [lo, ht]; rw [min_eq_right h]
  have hin' := (inside_iff hgd hf hX hu hu0 he hx0).mp (by rwa [hX0])
  have ht0 : 0 ≤ t := by rcases htlo with h | h <;> rw [h] <;> linarith [hin'.1]
  have htx : t ≤ x₀ := by rcases htlo with h | h <;> rw [h] <;> linarith [hin'.2]
  
  have hpns : ¬ Straddled D g d (X + t • u) := by
    rw [str_iff hgd hf hX hu hu0]
    rintro ⟨e', he', h1, h2⟩
    have hne : e ≠ e' := by
      rintro rfl; rcases htlo with h | h <;> rw [h] at h1 h2 <;> linarith
    have hm := meet hg hgd hf hX hu hu0 e he e' he' hne
    rcases htlo with h | h
    · 
      have hq : t < min (hi D X u e) (hi D X u e') := lt_min (by rw [h]; exact hlt) h2
      have ht1 : t ∈ Icc (lo D X u e) (hi D X u e) ∩ Icc (lo D X u e') (hi D X u e') :=
        ⟨⟨by rw [h], by rw [h]; exact hlt.le⟩, h1.le, h2.le⟩
      have hq1 : min (hi D X u e) (hi D X u e') ∈
          Icc (lo D X u e) (hi D X u e) ∩ Icc (lo D X u e') (hi D X u e') :=
        ⟨⟨by linarith, min_le_left _ _⟩, by linarith, min_le_right _ _⟩
      exact absurd (hm ht1 hq1) (ne_of_lt hq)
    · 
      have hq : max (lo D X u e) (lo D X u e') < t := max_lt (by rw [h]; exact hlt) h1
      have ht1 : t ∈ Icc (lo D X u e) (hi D X u e) ∩ Icc (lo D X u e') (hi D X u e') :=
        ⟨⟨by rw [h]; exact hlt.le, by rw [h]⟩, h1.le, h2.le⟩
      have hq1 : max (lo D X u e) (lo D X u e') ∈
          Icc (lo D X u e) (hi D X u e) ∩ Icc (lo D X u e') (hi D X u e') :=
        ⟨⟨le_max_left _ _, by linarith⟩, le_max_right _ _, by linarith⟩
      exact absurd (hm ht1 hq1).symm (ne_of_lt hq)
  have hwall' : ∀ x ∈ Ioo 0 t, ∀ i, X + x • u ∉ interior (D.tile i).carrier := fun x hx =>
    hwall x ⟨hx.1, lt_of_lt_of_le hx.2 htx⟩
  have hint' : ∀ x ∈ Ioo 0 t, X + x • u ∈ interior D.target.carrier := fun x hx =>
    hint x ⟨hx.1, lt_of_lt_of_le hx.2 htx⟩
  have key := wall_sum hg hgd hf hX hu hu1 ht0 hint' hwall' (by rwa [hX0]) hpns
  rw [hX0, ← hpe] at key
  rw [key, sub_zero, hpe, dist_comm, dist_eq_norm, add_sub_cancel_left, norm_smul, hu1, mul_one,
    Real.norm_of_nonneg ht0]

end Prefix

end Erdos634.Draft.TraceCovering
end PackMod_11_01

section PackMod_11_02
namespace Erdos634.Subdivision

open Erdos634.Geometry

variable (A B C : Plane)

theorem Tri.coord_eq_of_combo (T : Tri) (x : Plane) (w : Fin 3 → ℝ)
    (hsum : w 0 + w 1 + w 2 = 1)
    (hx : x = w 0 • T.pts 0 + w 1 • T.pts 1 + w 2 • T.pts 2) (k : Fin 3) :
    T.basis.coord k x = w k := by
  have hw : Finset.univ.sum w = 1 := by rw [Fin.sum_univ_three]; exact hsum
  have hcomb : Finset.univ.affineCombination ℝ T.pts w = x := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw, Fin.sum_univ_three, hx]
  have hcoe : (⇑T.basis : Fin 3 → Plane) = T.pts := rfl
  have h2 := T.basis.coord_apply_combination_of_mem (i := k) (Finset.mem_univ k) hw
  rw [hcoe, hcomb] at h2
  exact h2

theorem cellUp_coord (hindep : AffineIndependent ℝ ![A, B, C]) (i j : ℕ) (x : Plane)
    (s t : ℝ) (hs : s = (⟨![A,B,C], hindep⟩ : Tri).basis.coord 1 x)
    (ht : t = (⟨![A,B,C], hindep⟩ : Tri).basis.coord 2 x) :
    (cellUp A B C hindep i j).basis.coord 0 x = 1 - (s - i) - (t - j) ∧
    (cellUp A B C hindep i j).basis.coord 1 x = s - i ∧
    (cellUp A B C hindep i j).basis.coord 2 x = t - j := by
  set T : Tri := ⟨![A,B,C], hindep⟩ with hT
  have hA : T.pts 0 = A := rfl
  have hB : T.pts 1 = B := rfl
  have hC : T.pts 2 = C := rfl
  
  have hlat : x = A + s • (B - A) + t • (C - A) := by
    rw [hs, ht]
    have := lattice_coords T x
    rw [hA, hB, hC] at this
    exact this
  set w : Fin 3 → ℝ := ![1 - (s - i) - (t - j), s - i, t - j] with hw
  have hsum : w 0 + w 1 + w 2 = 1 := by simp [hw]; ring
  have hcomb : x = w 0 • (cellUp A B C hindep i j).pts 0
      + w 1 • (cellUp A B C hindep i j).pts 1 + w 2 • (cellUp A B C hindep i j).pts 2 := by
    rw [cellUp_pts0, cellUp_pts1, cellUp_pts2]
    simp only [hw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, P]
    rw [hlat]
    push_cast
    module
  refine ⟨?_, ?_, ?_⟩ <;>
    [ have := Tri.coord_eq_of_combo _ x w hsum hcomb 0;
      have := Tri.coord_eq_of_combo _ x w hsum hcomb 1;
      have := Tri.coord_eq_of_combo _ x w hsum hcomb 2 ] <;>
    simpa [hw] using this

theorem mem_interior_cellUp_iff (hindep : AffineIndependent ℝ ![A, B, C]) (i j : ℕ) (x : Plane) :
    x ∈ interior (cellUp A B C hindep i j).carrier ↔
      openUp i j ((⟨![A,B,C], hindep⟩ : Tri).basis.coord 1 x)
        ((⟨![A,B,C], hindep⟩ : Tri).basis.coord 2 x) := by
  set s := (⟨![A,B,C], hindep⟩ : Tri).basis.coord 1 x with hs
  set t := (⟨![A,B,C], hindep⟩ : Tri).basis.coord 2 x with ht
  obtain ⟨h0, h1, h2⟩ := cellUp_coord A B C hindep i j x s t hs ht
  rw [Tri.interior_iff_pos_coord]
  constructor
  · intro h
    have p0 := h 0; have p1 := h 1; have p2 := h 2
    rw [h0] at p0; rw [h1] at p1; rw [h2] at p2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hi, hj, hij⟩ k
    have htri : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
    rcases htri k with rfl | rfl | rfl
    · rw [h0]; linarith
    · rw [h1]; linarith
    · rw [h2]; linarith

theorem cellDown_coord (hindep : AffineIndependent ℝ ![A, B, C]) (i j : ℕ) (x : Plane)
    (s t : ℝ) (hs : s = (⟨![A,B,C], hindep⟩ : Tri).basis.coord 1 x)
    (ht : t = (⟨![A,B,C], hindep⟩ : Tri).basis.coord 2 x) :
    (cellDown A B C hindep i j).basis.coord 0 x = 1 - (t - j) ∧
    (cellDown A B C hindep i j).basis.coord 1 x = 1 - (s - i) ∧
    (cellDown A B C hindep i j).basis.coord 2 x = (s - i) + (t - j) - 1 := by
  set T : Tri := ⟨![A,B,C], hindep⟩ with hT
  have hA : T.pts 0 = A := rfl
  have hB : T.pts 1 = B := rfl
  have hC : T.pts 2 = C := rfl
  have hlat : x = A + s • (B - A) + t • (C - A) := by
    rw [hs, ht]
    have := lattice_coords T x
    rw [hA, hB, hC] at this
    exact this
  set w : Fin 3 → ℝ := ![1 - (t - j), 1 - (s - i), (s - i) + (t - j) - 1] with hw
  have hsum : w 0 + w 1 + w 2 = 1 := by simp [hw]; ring
  have hcomb : x = w 0 • (cellDown A B C hindep i j).pts 0
      + w 1 • (cellDown A B C hindep i j).pts 1 + w 2 • (cellDown A B C hindep i j).pts 2 := by
    rw [cellDown_pts0, cellDown_pts1, cellDown_pts2]
    simp only [hw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, P]
    rw [hlat]
    push_cast
    module
  refine ⟨?_, ?_, ?_⟩ <;>
    [ have := Tri.coord_eq_of_combo _ x w hsum hcomb 0;
      have := Tri.coord_eq_of_combo _ x w hsum hcomb 1;
      have := Tri.coord_eq_of_combo _ x w hsum hcomb 2 ] <;>
    simpa [hw] using this

theorem mem_interior_cellDown_iff (hindep : AffineIndependent ℝ ![A, B, C]) (i j : ℕ) (x : Plane) :
    x ∈ interior (cellDown A B C hindep i j).carrier ↔
      openDown i j ((⟨![A,B,C], hindep⟩ : Tri).basis.coord 1 x)
        ((⟨![A,B,C], hindep⟩ : Tri).basis.coord 2 x) := by
  set s := (⟨![A,B,C], hindep⟩ : Tri).basis.coord 1 x with hs
  set t := (⟨![A,B,C], hindep⟩ : Tri).basis.coord 2 x with ht
  obtain ⟨h0, h1, h2⟩ := cellDown_coord A B C hindep i j x s t hs ht
  rw [Tri.interior_iff_pos_coord]
  constructor
  · intro h
    have p0 := h 0; have p1 := h 1; have p2 := h 2
    rw [h0] at p0; rw [h1] at p1; rw [h2] at p2
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hi, hj, hij⟩ k
    have htri : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
    rcases htri k with rfl | rfl | rfl
    · rw [h0]; linarith
    · rw [h1]; linarith
    · rw [h2]; linarith

theorem cellUp_interiors_disjoint (hindep : AffineIndependent ℝ ![A, B, C]) (i j i' j' : ℕ)
    (hne : (i, j) ≠ (i', j')) :
    Disjoint (interior (cellUp A B C hindep i j).carrier)
      (interior (cellUp A B C hindep i' j').carrier) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  rw [mem_interior_cellUp_iff] at hx hx'
  obtain ⟨hii, hjj⟩ := cell_pinned i i' j j' _ _
    (up_pins_i i j _ _ hx) (up_pins_i i' j' _ _ hx')
    (up_pins_j i j _ _ hx) (up_pins_j i' j' _ _ hx')
  exact hne (by rw [hii, hjj])

theorem cellDown_interiors_disjoint (hindep : AffineIndependent ℝ ![A, B, C]) (i j i' j' : ℕ)
    (hne : (i, j) ≠ (i', j')) :
    Disjoint (interior (cellDown A B C hindep i j).carrier)
      (interior (cellDown A B C hindep i' j').carrier) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  rw [mem_interior_cellDown_iff] at hx hx'
  obtain ⟨hii, hjj⟩ := cell_pinned i i' j j' _ _
    (down_pins_i i j _ _ hx) (down_pins_i i' j' _ _ hx')
    (down_pins_j i j _ _ hx) (down_pins_j i' j' _ _ hx')
  exact hne (by rw [hii, hjj])

theorem cellUp_cellDown_disjoint (hindep : AffineIndependent ℝ ![A, B, C]) (i j i' j' : ℕ) :
    Disjoint (interior (cellUp A B C hindep i j).carrier)
      (interior (cellDown A B C hindep i' j').carrier) := by
  rw [Set.disjoint_left]
  intro x hx hx'
  rw [mem_interior_cellUp_iff] at hx
  rw [mem_interior_cellDown_iff] at hx'
  obtain ⟨hii, hjj⟩ := cell_pinned i i' j j' _ _
    (up_pins_i i j _ _ hx) (down_pins_i i' j' _ _ hx')
    (up_pins_j i j _ _ hx) (down_pins_j i' j' _ _ hx')
  subst hii; subst hjj
  exact up_down_disjoint i j _ _ hx hx'

noncomputable def bigMap (k : ℝ) : Plane →ᵃ[ℝ] Plane := AffineMap.homothety A k

theorem bigMap_injective {k : ℝ} (hk : k ≠ 0) : Function.Injective (bigMap A k) := by
  intro x y hxy
  simp only [bigMap, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add] at hxy
  have h : k • (x - A) = k • (y - A) := by
    have := congrArg (fun z => z - A) hxy
    simpa using this
  have hx : x - A = y - A := smul_right_injective Plane hk h
  exact sub_left_inj.mp hx

noncomputable def bigTri (hindep : AffineIndependent ℝ ![A, B, C]) (k : ℕ) (hk : 0 < k) : Tri where
  pts := ![A, P A B C k 0, P A B C 0 k]
  indep := by
    have hmap : (![A, P A B C k 0, P A B C 0 k] : Fin 3 → Plane)
        = (bigMap A (k : ℝ)) ∘ ![A, B, C] := by
      funext x
      have htri : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
      rcases htri x with rfl | rfl | rfl <;>
        simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, bigMap,
          AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, P] <;>
        push_cast <;> module
    rw [hmap]
    exact hindep.map' _ (bigMap_injective A (by exact_mod_cast hk.ne'))

theorem bigTri_pts0 (hindep : AffineIndependent ℝ ![A, B, C]) (k : ℕ) (hk : 0 < k) :
    (bigTri A B C hindep k hk).pts 0 = A := rfl

theorem bigTri_pts1 (hindep : AffineIndependent ℝ ![A, B, C]) (k : ℕ) (hk : 0 < k) :
    (bigTri A B C hindep k hk).pts 1 = P A B C k 0 := rfl

theorem bigTri_pts2 (hindep : AffineIndependent ℝ ![A, B, C]) (k : ℕ) (hk : 0 < k) :
    (bigTri A B C hindep k hk).pts 2 = P A B C 0 k := rfl

theorem P_mem_bigTri (hindep : AffineIndependent ℝ ![A, B, C]) (k : ℕ) (hk : 0 < k)
    (i j : ℕ) (hij : i + j ≤ k) :
    P A B C i j ∈ (bigTri A B C hindep k hk).carrier := by
  set G : Tri := bigTri A B C hindep k hk with hG
  have hkR : (0:ℝ) < (k : ℝ) := by exact_mod_cast hk
  set w : Fin 3 → ℝ := ![1 - i / k - j / k, i / k, j / k] with hw
  have hsum : w 0 + w 1 + w 2 = 1 := by simp [hw]; ring
  have hcomb : P A B C i j = w 0 • G.pts 0 + w 1 • G.pts 1 + w 2 • G.pts 2 := by
    rw [bigTri_pts0, bigTri_pts1, bigTri_pts2]
    simp only [hw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, P]
    match_scalars <;> (field_simp; try ring)
  rw [G.carrier_eq_nonneg_coord]
  intro m
  rw [Tri.coord_eq_of_combo G _ w hsum hcomb m]
  have hijR : (i : ℝ) + (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast hij
  have htri : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
  rcases htri m with rfl | rfl | rfl <;> simp only [hw, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons]
  · have h1 : ((i:ℝ) + (j:ℝ)) / (k:ℝ) ≤ 1 := (div_le_one hkR).mpr hijR
    have h2 : (i:ℝ)/(k:ℝ) + (j:ℝ)/(k:ℝ) = ((i:ℝ) + (j:ℝ))/(k:ℝ) := by ring
    linarith
  · positivity
  · positivity

theorem cellUp_subset_bigTri (hindep : AffineIndependent ℝ ![A, B, C]) (k : ℕ) (hk : 0 < k)
    (i j : ℕ) (hij : i + j + 1 ≤ k) :
    (cellUp A B C hindep i j).carrier ⊆ (bigTri A B C hindep k hk).carrier := by
  refine convexHull_min ?_ (bigTri A B C hindep k hk).convex
  rintro y ⟨m, rfl⟩
  have htri : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  rcases htri m with rfl | rfl | rfl
  · rw [cellUp_pts0]; exact P_mem_bigTri A B C hindep k hk i j (by omega)
  · rw [cellUp_pts1]; exact P_mem_bigTri A B C hindep k hk (i+1) j (by omega)
  · rw [cellUp_pts2]; exact P_mem_bigTri A B C hindep k hk i (j+1) (by omega)

theorem cellDown_subset_bigTri (hindep : AffineIndependent ℝ ![A, B, C]) (k : ℕ) (hk : 0 < k)
    (i j : ℕ) (hij : i + j + 2 ≤ k) :
    (cellDown A B C hindep i j).carrier ⊆ (bigTri A B C hindep k hk).carrier := by
  refine convexHull_min ?_ (bigTri A B C hindep k hk).convex
  rintro y ⟨m, rfl⟩
  have htri : ∀ z : Fin 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
  rcases htri m with rfl | rfl | rfl
  · rw [cellDown_pts0]; exact P_mem_bigTri A B C hindep k hk (i+1) j (by omega)
  · rw [cellDown_pts1]; exact P_mem_bigTri A B C hindep k hk i (j+1) (by omega)
  · rw [cellDown_pts2]; exact P_mem_bigTri A B C hindep k hk (i+1) (j+1) (by omega)

noncomputable def transIso (c : Plane) : Plane ≃ᵢ Plane where
  toEquiv := Equiv.addRight c
  isometry_toFun := Isometry.of_dist_eq (by intro x y; simp [Equiv.addRight, dist_eq_norm])

noncomputable def reflIso (v : Plane) : Plane ≃ᵢ Plane where
  toEquiv := (Equiv.neg Plane).trans (Equiv.addRight v)
  isometry_toFun := Isometry.of_dist_eq (by
    intro x y
    show dist (-x + v) (-y + v) = dist x y
    rw [dist_eq_norm, dist_eq_norm, show -x + v - (-y + v) = -(x - y) by abel, norm_neg])

theorem cellUp_congruent (hindep : AffineIndependent ℝ ![A, B, C]) (i j : ℕ) :
    Tri.Congruent (⟨![A,B,C], hindep⟩ : Tri) (cellUp A B C hindep i j) :=
  ⟨transIso (P A B C i j - A), Equiv.refl _, by
    intro m
    have htri : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
    rcases htri m with rfl | rfl | rfl
    · show A + (P A B C i j - A) = P A B C i j
      abel
    · show B + (P A B C i j - A) = P A B C (i+1) j
      simp only [P]; push_cast; module
    · show C + (P A B C i j - A) = P A B C i (j+1)
      simp only [P]; push_cast; module⟩

theorem cellDown_congruent (hindep : AffineIndependent ℝ ![A, B, C]) (i j : ℕ) :
    Tri.Congruent (⟨![A,B,C], hindep⟩ : Tri) (cellDown A B C hindep i j) :=
  ⟨reflIso (P A B C (i+1) (j+1) + A), Equiv.swap 0 2, by
    intro m
    have htri : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
    have s0 : (Equiv.swap (0:Fin 3) 2) 0 = 2 := by decide
    have s1 : (Equiv.swap (0:Fin 3) 2) 1 = 1 := by decide
    have s2 : (Equiv.swap (0:Fin 3) 2) 2 = 0 := by decide
    rcases htri m with rfl | rfl | rfl
    · rw [s0]
      show -A + (P A B C (i+1) (j+1) + A) = P A B C (i+1) (j+1)
      abel
    · rw [s1]
      show -B + (P A B C (i+1) (j+1) + A) = P A B C i (j+1)
      simp only [P]; push_cast; module
    · rw [s2]
      show -C + (P A B C (i+1) (j+1) + A) = P A B C (i+1) j
      simp only [P]; push_cast; module⟩

theorem volume_cellUp (hindep : AffineIndependent ℝ ![A, B, C]) (i j : ℕ) :
    MeasureTheory.volume (cellUp A B C hindep i j).carrier
      = MeasureTheory.volume (⟨![A,B,C], hindep⟩ : Tri).carrier :=
  (Erdos634.CongruentArea.volume_congruent (cellUp_congruent A B C hindep i j)).symm

theorem volume_cellDown (hindep : AffineIndependent ℝ ![A, B, C]) (i j : ℕ) :
    MeasureTheory.volume (cellDown A B C hindep i j).carrier
      = MeasureTheory.volume (⟨![A,B,C], hindep⟩ : Tri).carrier :=
  (Erdos634.CongruentArea.volume_congruent (cellDown_congruent A B C hindep i j)).symm

open Finset in

def upSet (k : ℕ) : Finset (ℕ × ℕ) :=
  (range k).biUnion (fun i => (range (k - i)).image (fun j => (i, j)))

open Finset in

def downSet (k : ℕ) : Finset (ℕ × ℕ) :=
  (range k).biUnion (fun i => (range (k - i - 1)).image (fun j => (i, j)))

open Finset in
theorem mem_upSet {k i j : ℕ} : (i, j) ∈ upSet k ↔ i + j + 1 ≤ k := by
  simp only [upSet, mem_biUnion, mem_range, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩; omega
  · intro h; exact ⟨i, by omega, j, by omega, rfl, rfl⟩

open Finset in
theorem mem_downSet {k i j : ℕ} : (i, j) ∈ downSet k ↔ i + j + 2 ≤ k := by
  simp only [downSet, mem_biUnion, mem_range, mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ha, b, hb, rfl, rfl⟩; omega
  · intro h; exact ⟨i, by omega, j, by omega, rfl, rfl⟩

open Finset in
theorem card_upSet (k : ℕ) : (upSet k).card = ∑ i ∈ range k, (k - i) := by
  rw [upSet, card_biUnion]
  · exact sum_congr rfl fun i _ => by
      rw [card_image_of_injective _ (fun a b h => by simpa using h), card_range]
  · intro a _ b _ hab
    simp only [disjoint_left, mem_image]
    rintro x ⟨p, _, rfl⟩ ⟨q, _, hq⟩
    exact hab (congrArg Prod.fst hq).symm

open Finset in
theorem card_downSet (k : ℕ) : (downSet k).card = ∑ i ∈ range k, (k - i - 1) := by
  rw [downSet, card_biUnion]
  · exact sum_congr rfl fun i _ => by
      rw [card_image_of_injective _ (fun a b h => by simpa using h), card_range]
  · intro a _ b _ hab
    simp only [disjoint_left, mem_image]
    rintro x ⟨p, _, rfl⟩ ⟨q, _, hq⟩
    exact hab (congrArg Prod.fst hq).symm

open Finset in

def cellSet (k : ℕ) : Finset (Bool × ℕ × ℕ) :=
  (upSet k).image (fun p => (true, p)) ∪ (downSet k).image (fun p => (false, p))

open Finset in

theorem card_cellSet (k : ℕ) : (cellSet k).card = k * k := by
  have hdisj : Disjoint ((upSet k).image (fun p => (true, p)))
      ((downSet k).image (fun p => (false, p))) := by
    simp only [disjoint_left, mem_image]
    rintro x ⟨p, _, rfl⟩ ⟨q, _, hq⟩
    exact absurd (congrArg Prod.fst hq) (by simp)
  rw [cellSet, card_union_of_disjoint hdisj,
    card_image_of_injective _ (fun a b h => by simpa using h),
    card_image_of_injective _ (fun a b h => by simpa using h),
    card_upSet, card_downSet]
  exact total_count k

theorem bigTri_carrier (hindep : AffineIndependent ℝ ![A, B, C]) (k : ℕ) (hk : 0 < k) :
    (bigTri A B C hindep k hk).carrier
      = (bigMap A (k:ℝ)) '' (⟨![A,B,C], hindep⟩ : Tri).carrier := by
  have hmap : (![A, P A B C k 0, P A B C 0 k] : Fin 3 → Plane)
      = (bigMap A (k : ℝ)) ∘ ![A, B, C] := by
    funext x
    have htri : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
    rcases htri x with rfl | rfl | rfl <;>
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, bigMap,
        AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, P] <;>
      push_cast <;> module
  show convexHull ℝ (Set.range (![A, P A B C k 0, P A B C 0 k] : Fin 3 → Plane)) = _
  rw [hmap, Set.range_comp, ← AffineMap.image_convexHull]
  rfl

theorem volume_bigTri (hindep : AffineIndependent ℝ ![A, B, C]) (k : ℕ) (hk : 0 < k) :
    MeasureTheory.volume (bigTri A B C hindep k hk).carrier
      = (k * k : ℕ) * MeasureTheory.volume (⟨![A,B,C], hindep⟩ : Tri).carrier := by
  rw [bigTri_carrier]
  show MeasureTheory.volume (AffineMap.homothety A (k:ℝ) '' _) = _
  rw [MeasureTheory.Measure.addHaar_image_homothety]
  congr 1
  have hfr : Module.finrank ℝ Plane = 2 := by simp
  rw [hfr]
  rw [show |((k:ℝ) ^ 2)| = ((k * k : ℕ) : ℝ) by
    push_cast; rw [abs_of_nonneg (by positivity)]; ring]
  simp

noncomputable def cellOf (hindep : AffineIndependent ℝ ![A, B, C]) (p : Bool × ℕ × ℕ) : Tri :=
  if p.1 then cellUp A B C hindep p.2.1 p.2.2 else cellDown A B C hindep p.2.1 p.2.2

theorem cellOf_subset (hindep : AffineIndependent ℝ ![A, B, C]) (k : ℕ) (hk : 0 < k)
    (p : Bool × ℕ × ℕ) (hp : p ∈ cellSet k) :
    (cellOf A B C hindep p).carrier ⊆ (bigTri A B C hindep k hk).carrier := by
  obtain ⟨tag, i, j⟩ := p
  simp only [cellSet, Finset.mem_union, Finset.mem_image] at hp
  rcases tag
  · have hd : (i, j) ∈ downSet k := by
      rcases hp with ⟨q, _, hq⟩ | ⟨q, hq, hq'⟩
      · exact absurd (congrArg Prod.fst hq) (by simp)
      · have : q = (i, j) := by simpa using congrArg Prod.snd hq'
        exact this ▸ hq
    simpa [cellOf] using cellDown_subset_bigTri A B C hindep k hk i j (mem_downSet.mp hd)
  · have hu : (i, j) ∈ upSet k := by
      rcases hp with ⟨q, hq, hq'⟩ | ⟨q, _, hq⟩
      · have : q = (i, j) := by simpa using congrArg Prod.snd hq'
        exact this ▸ hq
      · exact absurd (congrArg Prod.fst hq) (by simp)
    simpa [cellOf] using cellUp_subset_bigTri A B C hindep k hk i j (mem_upSet.mp hu)

theorem cellOf_disjoint (hindep : AffineIndependent ℝ ![A, B, C])
    (p q : Bool × ℕ × ℕ) (hpq : p ≠ q) :
    Disjoint (interior (cellOf A B C hindep p).carrier)
      (interior (cellOf A B C hindep q).carrier) := by
  obtain ⟨t1, i1, j1⟩ := p
  obtain ⟨t2, i2, j2⟩ := q
  rcases t1 <;> rcases t2 <;> simp only [cellOf, Bool.false_eq_true, if_false, if_true]
  · refine cellDown_interiors_disjoint A B C hindep i1 j1 i2 j2 ?_
    intro h; exact hpq (by simp only [Prod.mk.injEq] at h ⊢; exact ⟨trivial, h.1, h.2⟩)
  · exact (cellUp_cellDown_disjoint A B C hindep i2 j2 i1 j1).symm
  · exact cellUp_cellDown_disjoint A B C hindep i1 j1 i2 j2
  · refine cellUp_interiors_disjoint A B C hindep i1 j1 i2 j2 ?_
    intro h; exact hpq (by simp only [Prod.mk.injEq] at h ⊢; exact ⟨trivial, h.1, h.2⟩)

theorem volume_cellOf (hindep : AffineIndependent ℝ ![A, B, C]) (p : Bool × ℕ × ℕ) :
    MeasureTheory.volume (cellOf A B C hindep p).carrier
      = MeasureTheory.volume (⟨![A,B,C], hindep⟩ : Tri).carrier := by
  obtain ⟨tag, i, j⟩ := p
  rcases tag <;> simp only [cellOf, Bool.false_eq_true, if_false, if_true]
  · exact volume_cellDown A B C hindep i j
  · exact volume_cellUp A B C hindep i j

noncomputable def cellIdx (k : ℕ) : Fin (k * k) ≃ (cellSet k) :=
  (finCongr (card_cellSet k).symm).trans (cellSet k).equivFin.symm

noncomputable def ladderDissection (hindep : AffineIndependent ℝ ![A, B, C]) (k : ℕ) (hk : 0 < k) :
    Dissection (k * k) :=
  Erdos634.ConvexCover.ofCertificate (bigTri A B C hindep k hk)
    (fun n => cellOf A B C hindep ((cellIdx k n : Bool × ℕ × ℕ)))
    (fun n => cellOf_subset A B C hindep k hk _ (cellIdx k n).2)
    (fun n m hnm => cellOf_disjoint A B C hindep _ _
      (fun h => hnm ((cellIdx k).injective (Subtype.ext h))))
    (by
      rw [Finset.sum_congr rfl (fun n _ => volume_cellOf A B C hindep
        ((cellIdx k n : Bool × ℕ × ℕ))), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, volume_bigTri]
      simp [nsmul_eq_mul])

theorem ladderDissection_congruent (hindep : AffineIndependent ℝ ![A, B, C]) (k : ℕ) (hk : 0 < k)
    (n : Fin (k * k)) :
    Tri.Congruent (⟨![A,B,C], hindep⟩ : Tri) ((ladderDissection A B C hindep k hk).tile n) := by
  show Tri.Congruent _ (cellOf A B C hindep ((cellIdx k n : Bool × ℕ × ℕ)))
  obtain ⟨tag, i, j⟩ := ((cellIdx k n : Bool × ℕ × ℕ))
  rcases tag <;> simp only [cellOf, Bool.false_eq_true, if_false, if_true]
  · exact cellDown_congruent A B C hindep i j
  · exact cellUp_congruent A B C hindep i j

end Erdos634.Subdivision
end PackMod_11_02

section PackMod_11_03
namespace Erdos634.LineParam

open Erdos634.Geometry Set

theorem dist_lineMap_lineMap (u v : Plane) (s t : ℝ) :
    dist (AffineMap.lineMap u v s) (AffineMap.lineMap u v t) = |s - t| * dist u v := by
  simp only [AffineMap.lineMap_apply, vadd_eq_add]
  rw [dist_eq_norm]
  have hexpand : s • (v -ᵥ u) + u - (t • (v -ᵥ u) + u) = (s - t) • (v -ᵥ u) := by
    simp only [vsub_eq_sub]
    module
  rw [hexpand, norm_smul, Real.norm_eq_abs, vsub_eq_sub, ← dist_eq_norm, dist_comm v u]

theorem lineMap_injective_of_ne {u v : Plane} (huv : u ≠ v) :
    Function.Injective (AffineMap.lineMap u v : ℝ → Plane) := by
  intro s t hst
  have hd := dist_lineMap_lineMap u v s t
  rw [hst, dist_self] at hd
  have hdne : dist u v ≠ 0 := dist_ne_zero.mpr huv
  have : |s - t| = 0 := by
    by_contra hne
    exact hdne (by
      rcases (mul_eq_zero.mp hd.symm) with h1 | h2
      · exact absurd h1 hne
      · exact h2)
  have := abs_eq_zero.mp this
  linarith

theorem hausdorffMeasure_segment_lineMap (u v : Plane) (p q : ℝ) :
    (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane)
        (segment ℝ (AffineMap.lineMap u v p) (AffineMap.lineMap u v q))
      = ENNReal.ofReal (|p - q| * dist u v) := by
  rw [MeasureTheory.hausdorffMeasure_segment, edist_dist, dist_lineMap_lineMap]

open Erdos634.ChordTraceReal Erdos634.Contiguity in

theorem trace_eq_param_segment {S : Set Plane} (hconv : Convex ℝ S) (hcpt : IsCompact S)
    (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ) (hSf : ∀ x ∈ S, f x = c)
    (x0 : Plane) (hx0 : x0 ∈ S) (u v : Plane) (huv : u ≠ v)
    (hSsub : S ⊆ segment ℝ u v) :
    ∃ tp ∈ Icc (0:ℝ) 1, ∃ tq ∈ Icc (0:ℝ) 1,
      S = segment ℝ (AffineMap.lineMap u v tp) (AffineMap.lineMap u v tq) ∧
      (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane) S
        = ENNReal.ofReal (|tp - tq| * dist u v) := by
  obtain ⟨p, q, hpS, hqS, hSpq⟩ :=
    isSegment_of_convex_inter_hyperplane hconv hcpt f hf c hSf x0 hx0
  have hpseg : p ∈ segment ℝ u v := hSsub hpS
  have hqseg : q ∈ segment ℝ u v := hSsub hqS
  rw [segment_eq_image_lineMap] at hpseg hqseg
  obtain ⟨tp, htp, hptp⟩ := hpseg
  obtain ⟨tq, htq, hqtq⟩ := hqseg
  refine ⟨tp, htp, tq, htq, ?_, ?_⟩
  · rw [hSpq, ← hptp, ← hqtq]
  · rw [hSpq, ← hptp, ← hqtq, hausdorffMeasure_segment_lineMap]

theorem isCompact_segment (x y : Plane) : IsCompact (segment ℝ x y) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

theorem wall_trace_param_or_empty {E : Set Plane} (hEconv : Convex ℝ E) (hEcpt : IsCompact E)
    (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ) (hEf : ∀ x ∈ E, f x = c)
    (u v : Plane) (huv : u ≠ v) (hu : f u = c) (hv : f v = c) :
    E ∩ segment ℝ u v = ∅ ∨
    ∃ tp ∈ Icc (0:ℝ) 1, ∃ tq ∈ Icc (0:ℝ) 1,
      E ∩ segment ℝ u v = segment ℝ (AffineMap.lineMap u v tp) (AffineMap.lineMap u v tq) ∧
      (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane) (E ∩ segment ℝ u v)
        = ENNReal.ofReal (|tp - tq| * dist u v) := by
  by_cases hne : (E ∩ segment ℝ u v).Nonempty
  · right
    obtain ⟨x0, hx0⟩ := hne
    have hconv : Convex ℝ (E ∩ segment ℝ u v) := hEconv.inter (convex_segment u v)
    have hcpt : IsCompact (E ∩ segment ℝ u v) := hEcpt.inter_right (isCompact_segment u v).isClosed
    have hSf : ∀ x ∈ E ∩ segment ℝ u v, f x = c := fun x hx => hEf x hx.1
    exact trace_eq_param_segment hconv hcpt f hf c hSf x0 hx0 u v huv Set.inter_subset_right
  · left
    exact Set.not_nonempty_iff_eq_empty.mp hne

theorem lineMap_lineMap_comb (u v : Plane) (p q t : ℝ) :
    AffineMap.lineMap (AffineMap.lineMap u v p) (AffineMap.lineMap u v q) t
      = AffineMap.lineMap u v (p + t * (q - p)) := by
  simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, smul_eq_mul]
  have : v - u = v - u := rfl
  match u, v with
  | u, v => module

theorem openSegment_lineMap_eq_image_Ioo (u v : Plane) {p q : ℝ} (hpq : p < q) :
    openSegment ℝ (AffineMap.lineMap u v p) (AffineMap.lineMap u v q)
      = (AffineMap.lineMap u v) '' Ioo p q := by
  rw [openSegment_eq_image_lineMap]
  ext y
  simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, hty⟩
    refine ⟨p + t * (q - p), ⟨by nlinarith, by nlinarith⟩, ?_⟩
    rw [← lineMap_lineMap_comb, hty]
  · rintro ⟨s, ⟨hsp, hsq⟩, hsy⟩
    refine ⟨(s - p) / (q - p), ⟨by
      apply div_pos <;> linarith, by
      rw [div_lt_one (by linarith)]; linarith⟩, ?_⟩
    rw [lineMap_lineMap_comb]
    have hne : q - p ≠ 0 := by linarith
    have hst : p + (s - p) / (q - p) * (q - p) = s := by
      rw [div_mul_cancel₀ _ hne]; ring
    rw [hst]
    exact hsy

theorem Ioo_disjoint_of_subsingleton_inter (u v : Plane) (huv : u ≠ v) {p1 q1 p2 q2 : ℝ}
    (hsub : (segment ℝ (AffineMap.lineMap u v p1) (AffineMap.lineMap u v q1) ∩
        segment ℝ (AffineMap.lineMap u v p2) (AffineMap.lineMap u v q2)).Subsingleton) :
    Ioo p1 q1 ∩ Ioo p2 q2 = ∅ := by
  by_contra hne
  have hne' : (Ioo p1 q1 ∩ Ioo p2 q2).Nonempty := Set.nonempty_iff_ne_empty.mpr hne
  rw [Set.Ioo_inter_Ioo, Set.nonempty_Ioo] at hne'
  obtain ⟨x, hx1, hx2⟩ := exists_between hne'
  obtain ⟨y, hy1, hy2⟩ := exists_between hx2
  have hxy : x ≠ y := hy1.ne
  have hxmem : x ∈ Ioo p1 q1 ∩ Ioo p2 q2 := by
    rw [Set.Ioo_inter_Ioo]; exact ⟨hx1, hx2⟩
  have hymem : y ∈ Ioo p1 q1 ∩ Ioo p2 q2 := by
    rw [Set.Ioo_inter_Ioo]; exact ⟨hx1.trans hy1, hy2⟩
  have hp1q1 : p1 < q1 := hxmem.1.1.trans hxmem.1.2
  have hp2q2 : p2 < q2 := hxmem.2.1.trans hxmem.2.2
  have hxseg1 : AffineMap.lineMap u v x ∈
      segment ℝ (AffineMap.lineMap u v p1) (AffineMap.lineMap u v q1) :=
    openSegment_subset_segment ℝ _ _
      ((openSegment_lineMap_eq_image_Ioo u v hp1q1).symm ▸ ⟨x, hxmem.1, rfl⟩)
  have hyseg1 : AffineMap.lineMap u v y ∈
      segment ℝ (AffineMap.lineMap u v p1) (AffineMap.lineMap u v q1) :=
    openSegment_subset_segment ℝ _ _
      ((openSegment_lineMap_eq_image_Ioo u v hp1q1).symm ▸ ⟨y, hymem.1, rfl⟩)
  have hxseg2 : AffineMap.lineMap u v x ∈
      segment ℝ (AffineMap.lineMap u v p2) (AffineMap.lineMap u v q2) :=
    openSegment_subset_segment ℝ _ _
      ((openSegment_lineMap_eq_image_Ioo u v hp2q2).symm ▸ ⟨x, hxmem.2, rfl⟩)
  have hyseg2 : AffineMap.lineMap u v y ∈
      segment ℝ (AffineMap.lineMap u v p2) (AffineMap.lineMap u v q2) :=
    openSegment_subset_segment ℝ _ _
      ((openSegment_lineMap_eq_image_Ioo u v hp2q2).symm ▸ ⟨y, hymem.2, rfl⟩)
  have hxy' : AffineMap.lineMap u v x ≠ AffineMap.lineMap u v y :=
    fun h => hxy (lineMap_injective_of_ne huv h)
  exact hxy' (hsub ⟨hxseg1, hxseg2⟩ ⟨hyseg1, hyseg2⟩)

open MeasureTheory in

theorem iUnion_Icc_eq_of_sum_eq_length {ι : Type*} (a b : ℝ) (hab : a < b) (s : Finset ι)
    (lo hi : ι → ℝ) (hle : ∀ i ∈ s, lo i ≤ hi i)
    (hsub : ∀ i ∈ s, Icc (lo i) (hi i) ⊆ Icc a b)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (Icc (lo i) (hi i) ∩ Icc (lo j) (hi j)).Subsingleton)
    (hsum : ∑ i ∈ s, (hi i - lo i) = b - a) :
    (⋃ i ∈ s, Icc (lo i) (hi i)) = Icc a b := by
  classical
  have hmeas : ∀ i ∈ s, volume (Icc (lo i) (hi i)) = ENNReal.ofReal (hi i - lo i) := fun i hi' => by
    rw [Real.volume_Icc]
  have hadd : volume (⋃ i ∈ s, Icc (lo i) (hi i)) = ∑ i ∈ s, volume (Icc (lo i) (hi i)) :=
    measure_biUnion_finset₀
      (fun i h1 j h2 hij => (hdisj i h1 j h2 hij).finite.measure_zero volume)
      (fun i _ => measurableSet_Icc.nullMeasurableSet)
  have hsum' : ∑ i ∈ s, volume (Icc (lo i) (hi i)) = ENNReal.ofReal (b - a) := by
    rw [Finset.sum_congr rfl hmeas, ← ENNReal.ofReal_sum_of_nonneg (fun i hi' => by linarith [hle i hi']),
      hsum]
  have hvol : volume (⋃ i ∈ s, Icc (lo i) (hi i)) = volume (Icc a b) := by
    rw [hadd, hsum', Real.volume_Icc]
  have hclosed : IsClosed (⋃ i ∈ s, Icc (lo i) (hi i)) :=
    Set.Finite.isClosed_biUnion s.finite_toSet (fun i _ => isClosed_Icc)
  have hsub' : (⋃ i ∈ s, Icc (lo i) (hi i)) ⊆ Icc a b := Set.iUnion₂_subset hsub
  exact Erdos634.Contiguity.closed_full_measure_eq hab _ hclosed hsub' hvol

theorem mem_segment_lineMap_of_mem_Icc (u v : Plane) {p q x : ℝ} (hpq : p ≤ q)
    (hx : x ∈ Icc p q) :
    AffineMap.lineMap u v x ∈ segment ℝ (AffineMap.lineMap u v p) (AffineMap.lineMap u v q) := by
  rcases eq_or_lt_of_le hpq with heq | hlt
  · have : x = p := le_antisymm (heq ▸ hx.2) hx.1
    rw [this, heq]; exact left_mem_segment ℝ _ _
  · set t := (x - p) / (q - p) with htdef
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hx.1]) (by linarith)
    have ht1 : t ≤ 1 := by
      rw [htdef, div_le_one (by linarith)]; linarith [hx.2]
    have hne : q - p ≠ 0 := by linarith
    have htx : p + t * (q - p) = x := by
      rw [htdef, div_mul_cancel₀ _ hne]; ring
    rw [segment_eq_image_lineMap]
    refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
    rw [lineMap_lineMap_comb, htx]

theorem Icc_subsingleton_of_subsingleton_inter (u v : Plane) (huv : u ≠ v) {p1 q1 p2 q2 : ℝ}
    (hpq1 : p1 ≤ q1) (hpq2 : p2 ≤ q2)
    (hsub : (segment ℝ (AffineMap.lineMap u v p1) (AffineMap.lineMap u v q1) ∩
        segment ℝ (AffineMap.lineMap u v p2) (AffineMap.lineMap u v q2)).Subsingleton) :
    (Icc p1 q1 ∩ Icc p2 q2).Subsingleton := by
  intro x hx y hy
  have hx1 := mem_segment_lineMap_of_mem_Icc u v hpq1 hx.1
  have hx2 := mem_segment_lineMap_of_mem_Icc u v hpq2 hx.2
  have hy1 := mem_segment_lineMap_of_mem_Icc u v hpq1 hy.1
  have hy2 := mem_segment_lineMap_of_mem_Icc u v hpq2 hy.2
  have heq := hsub ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
  exact lineMap_injective_of_ne huv heq

open Erdos634.Geometry Erdos634.Contiguity in

theorem lineChain_trace_convex_compact_online {N : ℕ} (D : Dissection N)
    (f : Plane →ₗ[ℝ] ℝ) (c : ℝ) {e : Fin N × Fin 3} (he : e ∈ D.lineChain f c) :
    Convex ℝ ((D.tile e.1).edge e.2) ∧ IsCompact ((D.tile e.1).edge e.2) ∧
      ∀ x ∈ (D.tile e.1).edge e.2, f x = c :=
  ⟨convex_segment _ _, isCompact_segment _ _, D.lineChain_edge_subset he⟩

open scoped Classical in

noncomputable def edgeParam {N : ℕ} (D : Dissection N) (f : Plane →ₗ[ℝ] ℝ) (c : ℝ)
    (u v : Plane) (e : Fin N × Fin 3) : ℝ × ℝ :=
  if h : ∃ tp ∈ Icc (0:ℝ) 1, ∃ tq ∈ Icc (0:ℝ) 1,
      (D.tile e.1).edge e.2 ∩ segment ℝ u v =
        segment ℝ (AffineMap.lineMap u v tp) (AffineMap.lineMap u v tq) ∧
      (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane)
          ((D.tile e.1).edge e.2 ∩ segment ℝ u v)
        = ENNReal.ofReal (|tp - tq| * dist u v)
  then (h.choose, h.choose_spec.2.choose)
  else (0, 0)

open Erdos634.Geometry in

theorem edgeParam_spec {N : ℕ} (D : Dissection N) (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0) (c : ℝ)
    (u v : Plane) (huv : u ≠ v) {e : Fin N × Fin 3} (he : e ∈ D.lineChain f c)
    (hu : f u = c) (hv : f v = c) :
    (D.tile e.1).edge e.2 ∩ segment ℝ u v = ∅ ∧ edgeParam D f c u v e = (0, 0) ∨
    (edgeParam D f c u v e).1 ∈ Icc (0:ℝ) 1 ∧ (edgeParam D f c u v e).2 ∈ Icc (0:ℝ) 1 ∧
      (D.tile e.1).edge e.2 ∩ segment ℝ u v =
        segment ℝ (AffineMap.lineMap u v (edgeParam D f c u v e).1)
          (AffineMap.lineMap u v (edgeParam D f c u v e).2) ∧
      (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane)
          ((D.tile e.1).edge e.2 ∩ segment ℝ u v)
        = ENNReal.ofReal (|(edgeParam D f c u v e).1 - (edgeParam D f c u v e).2| * dist u v) := by
  obtain ⟨hconv, hcpt, hline⟩ := lineChain_trace_convex_compact_online D f c he
  rcases wall_trace_param_or_empty hconv hcpt f hf c hline u v huv hu hv
    with hempty | ⟨tp, htp, tq, htq, heq, hmeas⟩
  · left
    have hnex : ¬ ∃ tp ∈ Icc (0:ℝ) 1, ∃ tq ∈ Icc (0:ℝ) 1,
        (D.tile e.1).edge e.2 ∩ segment ℝ u v =
          segment ℝ (AffineMap.lineMap u v tp) (AffineMap.lineMap u v tq) ∧
        (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane)
            ((D.tile e.1).edge e.2 ∩ segment ℝ u v)
          = ENNReal.ofReal (|tp - tq| * dist u v) := by
      rintro ⟨tp, -, tq, -, heq', -⟩
      rw [hempty] at heq'
      exact Set.notMem_empty (AffineMap.lineMap u v tp)
        (heq' ▸ left_mem_segment ℝ (AffineMap.lineMap u v tp) (AffineMap.lineMap u v tq))
    exact ⟨hempty, by unfold edgeParam; rw [dif_neg hnex]⟩
  · right
    have hex : ∃ tp' ∈ Icc (0:ℝ) 1, ∃ tq' ∈ Icc (0:ℝ) 1,
        (D.tile e.1).edge e.2 ∩ segment ℝ u v =
          segment ℝ (AffineMap.lineMap u v tp') (AffineMap.lineMap u v tq') ∧
        (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane)
            ((D.tile e.1).edge e.2 ∩ segment ℝ u v)
          = ENNReal.ofReal (|tp' - tq'| * dist u v) := ⟨tp, htp, tq, htq, heq, hmeas⟩
    have hparam : edgeParam D f c u v e = (hex.choose, hex.choose_spec.2.choose) := by
      unfold edgeParam; rw [dif_pos hex]
    rw [hparam]
    exact ⟨hex.choose_spec.1, hex.choose_spec.2.choose_spec.1,
      hex.choose_spec.2.choose_spec.2.1, hex.choose_spec.2.choose_spec.2.2⟩

theorem edgeParam_Icc_subsingleton {N : ℕ} (D : Dissection N) (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0)
    (c : ℝ) (u v : Plane) (huv : u ≠ v) {e₁ e₂ : Fin N × Fin 3}
    (he₁ : e₁ ∈ D.lineChain f c) (he₂ : e₂ ∈ D.lineChain f c) (hne : e₁ ≠ e₂)
    (hu : f u = c) (hv : f v = c)
    (hle₁ : ∀ y ∈ (D.tile e₁.1).carrier, f y ≤ c) (hle₂ : ∀ y ∈ (D.tile e₂.1).carrier, f y ≤ c) :
    (Icc (min (edgeParam D f c u v e₁).1 (edgeParam D f c u v e₁).2)
        (max (edgeParam D f c u v e₁).1 (edgeParam D f c u v e₁).2) ∩
      Icc (min (edgeParam D f c u v e₂).1 (edgeParam D f c u v e₂).2)
        (max (edgeParam D f c u v e₂).1 (edgeParam D f c u v e₂).2)).Subsingleton := by
  rcases edgeParam_spec D f hf c u v huv he₁ hu hv with ⟨-, hz₁⟩ | ⟨hb1, hb2, heq1, -⟩
  · rw [hz₁]; simp only [min_self, max_self]
    exact fun x hx y hy => (le_antisymm hx.1.2 hx.1.1).trans (le_antisymm hy.1.2 hy.1.1).symm
  · rcases edgeParam_spec D f hf c u v huv he₂ hu hv with ⟨-, hz₂⟩ | ⟨hc1, hc2, heq2, -⟩
    · rw [hz₂]; simp only [min_self, max_self]
      exact fun x hx y hy => (le_antisymm hx.2.2 hx.2.1).trans (le_antisymm hy.2.2 hy.2.1).symm
    · have hedgesub := D.sameside_edges_subsingleton f c hf hne hle₁ hle₂
        (D.lineChain_edge_subset he₁) (D.lineChain_edge_subset he₂)
      have htracesub : ((D.tile e₁.1).edge e₁.2 ∩ segment ℝ u v ∩
          ((D.tile e₂.1).edge e₂.2 ∩ segment ℝ u v)).Subsingleton :=
        hedgesub.anti (by intro x hx; exact ⟨hx.1.1, hx.2.1⟩)
      rw [heq1, heq2] at htracesub
      have hsymm1 : segment ℝ (AffineMap.lineMap u v (edgeParam D f c u v e₁).1)
          (AffineMap.lineMap u v (edgeParam D f c u v e₁).2) =
          segment ℝ (AffineMap.lineMap u v (min (edgeParam D f c u v e₁).1 (edgeParam D f c u v e₁).2))
            (AffineMap.lineMap u v (max (edgeParam D f c u v e₁).1 (edgeParam D f c u v e₁).2)) := by
        rcases le_total (edgeParam D f c u v e₁).1 (edgeParam D f c u v e₁).2 with h1 | h1
        · rw [min_eq_left h1, max_eq_right h1]
        · rw [min_eq_right h1, max_eq_left h1]; exact segment_symm (𝕜 := ℝ) _ _
      have hsymm2 : segment ℝ (AffineMap.lineMap u v (edgeParam D f c u v e₂).1)
          (AffineMap.lineMap u v (edgeParam D f c u v e₂).2) =
          segment ℝ (AffineMap.lineMap u v (min (edgeParam D f c u v e₂).1 (edgeParam D f c u v e₂).2))
            (AffineMap.lineMap u v (max (edgeParam D f c u v e₂).1 (edgeParam D f c u v e₂).2)) := by
        rcases le_total (edgeParam D f c u v e₂).1 (edgeParam D f c u v e₂).2 with h2 | h2
        · rw [min_eq_left h2, max_eq_right h2]
        · rw [min_eq_right h2, max_eq_left h2]; exact segment_symm (𝕜 := ℝ) _ _
      rw [hsymm1, hsymm2] at htracesub
      exact Icc_subsingleton_of_subsingleton_inter u v huv min_le_max min_le_max htracesub

theorem lineChain_param_sum {N : ℕ} (D : Dissection N) (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0)
    (c : ℝ) (u v : Plane) (huv : u ≠ v)
    (hS : segment ℝ u v ⊆ {y | f y = c})
    (hint : openSegment ℝ u v ⊆ interior D.target.carrier)
    (hwall : ∀ y ∈ openSegment ℝ u v, ∀ i, y ∉ interior (D.tile i).carrier) :
    ∑ e ∈ D.lineChain f c,
        (max (edgeParam D f c u v e).1 (edgeParam D f c u v e).2
          - min (edgeParam D f c u v e).1 (edgeParam D f c u v e).2)
      = 1 := by
  have hu : f u = c := hS (left_mem_segment ℝ u v)
  have hv : f v = c := hS (right_mem_segment ℝ u v)
  have hpart := D.wall_partition f c hf huv hS hint hwall
  have hstep : ∀ e ∈ D.lineChain f c,
      (MeasureTheory.Measure.hausdorffMeasure 1 : MeasureTheory.Measure Plane)
          ((D.tile e.1).edge e.2 ∩ segment ℝ u v)
        = ENNReal.ofReal
          ((max (edgeParam D f c u v e).1 (edgeParam D f c u v e).2
            - min (edgeParam D f c u v e).1 (edgeParam D f c u v e).2) * dist u v) := by
    intro e he
    rcases edgeParam_spec D f hf c u v huv he hu hv with ⟨hempty', hz⟩ | ⟨-, -, -, hmeas⟩
    · rw [hz, hempty']
      simp
    · rw [hmeas]
      congr 2
      rcases le_total (edgeParam D f c u v e).1 (edgeParam D f c u v e).2 with h | h
      · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith), neg_sub]
      · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
  rw [Finset.sum_congr rfl hstep] at hpart
  rw [← ENNReal.ofReal_sum_of_nonneg (fun e _ => by
    have := min_le_max (a := (edgeParam D f c u v e).1) (b := (edgeParam D f c u v e).2)
    positivity)] at hpart
  rw [MeasureTheory.hausdorffMeasure_segment, edist_dist] at hpart
  rw [← Finset.sum_mul] at hpart
  have hdpos : 0 < dist u v := dist_pos.mpr huv
  have hkey : (∑ e ∈ D.lineChain f c,
      (max (edgeParam D f c u v e).1 (edgeParam D f c u v e).2
        - min (edgeParam D f c u v e).1 (edgeParam D f c u v e).2)) * dist u v
      = 1 * dist u v := by
    have hnn : (0:ℝ) ≤ ∑ e ∈ D.lineChain f c,
        (max (edgeParam D f c u v e).1 (edgeParam D f c u v e).2
          - min (edgeParam D f c u v e).1 (edgeParam D f c u v e).2) :=
      Finset.sum_nonneg (fun e _ => sub_nonneg.mpr min_le_max)
    have := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp hpart
    simpa using this
  have hfin := mul_right_cancel₀ hdpos.ne' hkey
  linarith [hfin]

theorem lineChain_covers_Icc {N : ℕ} (D : Dissection N) (f : Plane →ₗ[ℝ] ℝ) (hf : f ≠ 0)
    (c : ℝ) (u v : Plane) (huv : u ≠ v)
    (hS : segment ℝ u v ⊆ {y | f y = c})
    (hint : openSegment ℝ u v ⊆ interior D.target.carrier)
    (hwall : ∀ y ∈ openSegment ℝ u v, ∀ i, y ∉ interior (D.tile i).carrier)
    (hle : ∀ e ∈ D.lineChain f c, ∀ y ∈ (D.tile e.1).carrier, f y ≤ c) :
    (⋃ e ∈ D.lineChain f c,
        Icc (min (edgeParam D f c u v e).1 (edgeParam D f c u v e).2)
          (max (edgeParam D f c u v e).1 (edgeParam D f c u v e).2))
      = Icc (0:ℝ) 1 := by
  have hu : f u = c := hS (left_mem_segment ℝ u v)
  have hv : f v = c := hS (right_mem_segment ℝ u v)
  refine iUnion_Icc_eq_of_sum_eq_length 0 1 zero_lt_one (D.lineChain f c)
    (fun e => min (edgeParam D f c u v e).1 (edgeParam D f c u v e).2)
    (fun e => max (edgeParam D f c u v e).1 (edgeParam D f c u v e).2)
    (fun e _ => min_le_max) (fun e he => ?_) (fun e₁ he₁ e₂ he₂ hne =>
      edgeParam_Icc_subsingleton D f hf c u v huv he₁ he₂ hne hu hv
        (hle e₁ he₁) (hle e₂ he₂))
    (by rw [sub_zero]; exact lineChain_param_sum D f hf c u v huv hS hint hwall)
  rcases edgeParam_spec D f hf c u v huv he hu hv with ⟨-, hz⟩ | ⟨hb1, hb2, -, -⟩
  · rw [hz]; intro x hx; simp only [min_self, max_self, Icc_self, Set.mem_singleton_iff] at hx
    subst hx; exact ⟨le_refl 0, zero_le_one⟩
  · intro x hx
    exact ⟨(le_min hb1.1 hb2.1).trans hx.1, hx.2.trans (max_le hb1.2 hb2.2)⟩

theorem lineChain_sortedPositions_valid {N : ℕ} (D : Dissection N) (f : Plane →ₗ[ℝ] ℝ)
    (c : ℝ) (u v : Plane) {e : Fin N × Fin 3} (he : e ∈ D.lineChain f c) :
    (min (edgeParam D f c u v e).1 (edgeParam D f c u v e).2) ∈
      Erdos634.Contiguity.sortedPositions (D.lineChain f c)
        (fun e => min (edgeParam D f c u v e).1 (edgeParam D f c u v e).2) ∧
    (Erdos634.Contiguity.sortedPositions (D.lineChain f c)
      (fun e => min (edgeParam D f c u v e).1 (edgeParam D f c u v e).2)).SortedLT :=
  ⟨Erdos634.Contiguity.mem_sortedPositions (D.lineChain f c) _ he,
    Erdos634.Contiguity.sortedPositions_sorted (D.lineChain f c) _⟩

end Erdos634.LineParam
end PackMod_11_03

section PackMod_11_04
namespace Erdos634.AreaDet

open Erdos634.Geometry MeasureTheory

noncomputable def pb : Module.Basis (Fin 2) ℝ Plane := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis

noncomputable def edgeMap (T : Tri) : Plane →ₗ[ℝ] Plane :=
  pb.constr ℝ (fun i : Fin 2 => T.pts i.succ - T.pts 0)

noncomputable def detTri (T : Tri) : ℝ := LinearMap.det (edgeMap T)

noncomputable def stdCarrier : Set Plane :=
  convexHull ℝ (Set.range ![(0 : Plane), pb 0, pb 1])

noncomputable def placeMap (T : Tri) : Plane →ᵃ[ℝ] Plane :=
  (AffineEquiv.constVAdd ℝ Plane (T.pts 0)).toAffineMap.comp (edgeMap T).toAffineMap

theorem placeMap_apply (T : Tri) (x : Plane) : placeMap T x = T.pts 0 + edgeMap T x := rfl

theorem edgeMap_basis (T : Tri) (i : Fin 2) : edgeMap T (pb i) = T.pts i.succ - T.pts 0 := by
  simp [edgeMap, Module.Basis.constr_basis]

theorem placeMap_range (T : Tri) :
    (placeMap T) '' (Set.range ![(0 : Plane), pb 0, pb 1]) = Set.range T.pts := by
  have htri : ∀ y : Fin 3, y = 0 ∨ y = 1 ∨ y = 2 := by decide
  have hv : ∀ i : Fin 3, placeMap T (![(0 : Plane), pb 0, pb 1] i) = T.pts i := by
    intro i
    rcases htri i with rfl | rfl | rfl
    · show placeMap T 0 = T.pts 0
      simp [placeMap_apply]
    · show placeMap T (pb 0) = T.pts 1
      rw [placeMap_apply, edgeMap_basis]
      show T.pts 0 + (T.pts 1 - T.pts 0) = T.pts 1
      abel
    · show placeMap T (pb 1) = T.pts 2
      rw [placeMap_apply, edgeMap_basis]
      show T.pts 0 + (T.pts 2 - T.pts 0) = T.pts 2
      abel
  rw [← Set.range_comp]
  exact congrArg Set.range (funext hv)

theorem placeMap_stdCarrier (T : Tri) : (placeMap T) '' stdCarrier = T.carrier := by
  rw [stdCarrier, AffineMap.image_convexHull, placeMap_range, Erdos634.Geometry.Tri.carrier]

theorem volume_eq_det_mul (T : Tri) :
    volume T.carrier = ENNReal.ofReal |detTri T| * volume stdCarrier := by
  rw [← placeMap_stdCarrier T]
  have hcomp : (placeMap T) '' stdCarrier
      = (fun h => T.pts 0 + h) '' (edgeMap T '' stdCarrier) := by
    rw [← Set.image_comp]
    exact congrArg (· '' stdCarrier) (funext fun x => placeMap_apply T x)
  have hpre : (fun h : Plane => T.pts 0 + h) '' (edgeMap T '' stdCarrier)
      = (fun h : Plane => (-T.pts 0) + h) ⁻¹' (edgeMap T '' stdCarrier) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨(-T.pts 0) + y, hy, by abel⟩
  rw [hcomp, hpre, measure_preimage_add, Measure.addHaar_image_linearMap]
  rfl

theorem pb_repr (v : Plane) (i : Fin 2) : pb.repr v i = v i := by
  simp [pb]

theorem detTri_eq (T : Tri) :
    detTri T = (T.pts 1 - T.pts 0) 0 * (T.pts 2 - T.pts 0) 1
             - (T.pts 2 - T.pts 0) 0 * (T.pts 1 - T.pts 0) 1 := by
  rw [detTri, ← LinearMap.det_toMatrix pb, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, edgeMap_basis, pb_repr]

theorem area_identity_of_det {N : ℕ} (target : Tri) (tile : Fin N → Tri)
    (h : ∑ i, |detTri (tile i)| = |detTri target|) :
    ∑ i, volume (tile i).carrier = volume target.carrier := by
  simp only [volume_eq_det_mul]
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _), h]

noncomputable def ofDetCertificate {N : ℕ} (target : Tri) (tile : Fin N → Tri)
    (hsub : ∀ i, (tile i).carrier ⊆ target.carrier)
    (hdisj : Pairwise fun i j =>
      Disjoint (interior (tile i).carrier) (interior (tile j).carrier))
    (hdet : ∑ i, |detTri (tile i)| = |detTri target|) :
    Dissection N :=
  Erdos634.ConvexCover.ofCertificate target tile hsub hdisj
    (area_identity_of_det target tile hdet)

noncomputable def reflC : Plane := pb 0 + pb 1

noncomputable def reflMap (x : Plane) : Plane := reflC - x

theorem volume_neg_image (S : Set Plane) :
    volume ((fun x : Plane => -x) '' S) = volume S := by
  have hcomp : (fun x : Plane => -x) '' S = (-LinearMap.id : Plane →ₗ[ℝ] Plane) '' S := by
    ext y; simp
  rw [hcomp, Measure.addHaar_image_linearMap]
  rw [show LinearMap.det (-LinearMap.id : Plane →ₗ[ℝ] Plane) = 1 by
    rw [show (-LinearMap.id : Plane →ₗ[ℝ] Plane) = (-1:ℝ) • LinearMap.id by ext x; simp,
      LinearMap.det_smul]; simp]
  simp

theorem volume_reflMap_image (S : Set Plane) : volume (reflMap '' S) = volume S := by
  have hfun : reflMap = (fun y : Plane => reflC + y) ∘ (fun x : Plane => -x) := by
    funext x
    show reflC - x = reflC + (-x)
    abel
  rw [show reflMap '' S = (fun y : Plane => reflC + y) '' ((fun x : Plane => -x) '' S) from
    hfun ▸ Set.image_comp _ _ S]
  have hpre : (fun y : Plane => reflC + y) '' ((fun x : Plane => -x) '' S)
      = (fun y : Plane => (-reflC) + y) ⁻¹' ((fun x : Plane => -x) '' S) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨(-reflC) + y, hy, by abel⟩
  rw [hpre, measure_preimage_add, volume_neg_image]

noncomputable def reflAff : Plane →ᵃ[ℝ] Plane :=
  (AffineEquiv.constVAdd ℝ Plane reflC).toAffineMap.comp
    ((-LinearMap.id : Plane →ₗ[ℝ] Plane).toAffineMap)

theorem reflAff_apply (x : Plane) : reflAff x = reflC - x := by
  show reflC +ᵥ (-x) = reflC - x
  rw [vadd_eq_add]; abel

theorem reflAff_eq_reflMap : (reflAff : Plane → Plane) = reflMap := by
  funext x; rw [reflAff_apply]; rfl

theorem reflMap_stdCarrier :
    reflMap '' stdCarrier = convexHull ℝ (Set.range ![reflC, pb 1, pb 0]) := by
  rw [← reflAff_eq_reflMap, stdCarrier, AffineMap.image_convexHull]
  congr 1
  rw [← Set.range_comp]
  apply congrArg Set.range
  funext i
  fin_cases i
  · show reflAff 0 = reflC
    rw [reflAff_apply]; abel
  · show reflAff (pb 0) = pb 1
    rw [reflAff_apply]
    show reflC - pb 0 = pb 1
    show (pb 0 + pb 1) - pb 0 = pb 1
    abel
  · show reflAff (pb 1) = pb 0
    rw [reflAff_apply]
    show reflC - pb 1 = pb 0
    show (pb 0 + pb 1) - pb 1 = pb 0
    abel

noncomputable def stdCarrier2 : Set Plane := convexHull ℝ (Set.range ![reflC, pb 1, pb 0])

theorem volume_stdCarrier2_eq : volume stdCarrier2 = volume stdCarrier := by
  rw [stdCarrier2, ← reflMap_stdCarrier, volume_reflMap_image]

theorem pb_apply_self (i j : Fin 2) : (pb i : Plane) j = if j = i then 1 else 0 := by
  rw [← pb_repr, Module.Basis.repr_self]
  simp [Finsupp.single_apply, eq_comm]

theorem mem_stdCarrier_iff (x : Plane) :
    x ∈ stdCarrier ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1 := by
  constructor
  · intro hx
    have hlin0 : IsLinearMap ℝ (fun y : Plane => y 0) := ⟨fun a b => rfl, fun c a => rfl⟩
    have hlin1 : IsLinearMap ℝ (fun y : Plane => y 1) := ⟨fun a b => rfl, fun c a => rfl⟩
    have hlinsum : IsLinearMap ℝ (fun y : Plane => y 0 + y 1) :=
      ⟨fun a b => by show a 0 + b 0 + (a 1 + b 1) = a 0 + a 1 + (b 0 + b 1); ring,
       fun c a => by show c * a 0 + c * a 1 = c * (a 0 + a 1); ring⟩
    have hconv : Convex ℝ {y : Plane | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ 1} := by
      have h0 : Convex ℝ {y : Plane | 0 ≤ y 0} := convex_halfSpace_ge hlin0 0
      have h1 : Convex ℝ {y : Plane | 0 ≤ y 1} := convex_halfSpace_ge hlin1 0
      have h2 : Convex ℝ {y : Plane | y 0 + y 1 ≤ 1} := convex_halfSpace_le hlinsum 1
      have := (h0.inter h1).inter h2
      convert this using 1
      ext y; simp [and_assoc]
    have hmem : (0:Plane) ∈ {y : Plane | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ 1} ∧
        (pb 0 : Plane) ∈ {y : Plane | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ 1} ∧
        (pb 1 : Plane) ∈ {y : Plane | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ 1} := by
      refine ⟨?_, ?_, ?_⟩ <;> simp [pb_apply_self]
    have hsub : stdCarrier ⊆ {y : Plane | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + y 1 ≤ 1} := by
      apply convexHull_min _ hconv
      rintro y ⟨i, rfl⟩
      fin_cases i
      · exact hmem.1
      · exact hmem.2.1
      · exact hmem.2.2
    exact hsub hx
  · rintro ⟨h0, h1, h2⟩
    refine mem_convexHull_of_exists_fintype (ι := Fin 3)
      ![1 - x 0 - x 1, x 0, x 1] ![(0:Plane), pb 0, pb 1]
      ?_ ?_ ?_ ?_
    · intro i; fin_cases i <;> simp_all <;> linarith
    · rw [Fin.sum_univ_three]
      show 1 - x 0 - x 1 + x 0 + x 1 = 1
      ring
    · intro i; fin_cases i <;> simp
    · rw [Fin.sum_univ_three]
      show (1 - x 0 - x 1) • (0:Plane) + x 0 • pb 0 + x 1 • pb 1 = x
      have hxrepr : x = x 0 • pb 0 + x 1 • pb 1 := by
        conv_lhs => rw [← pb.sum_repr x]
        rw [Fin.sum_univ_two]
        simp [pb_repr]
      conv_rhs => rw [hxrepr]
      module

noncomputable def stdSquare : Set Plane :=
  {x : Plane | x 0 ∈ Set.Icc (0:ℝ) 1 ∧ x 1 ∈ Set.Icc (0:ℝ) 1}

theorem stdSquare_eq_preimage :
    stdSquare = (WithLp.ofLp : Plane → (Fin 2 → ℝ)) ⁻¹' (Set.Icc (0 : Fin 2 → ℝ) 1) := by
  ext x
  simp only [stdSquare, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def, Pi.zero_apply,
    Pi.one_apply]
  constructor
  · rintro ⟨h0, h1⟩
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp_all
  · rintro ⟨h0, h1⟩
    exact ⟨⟨h0 0, h1 0⟩, ⟨h0 1, h1 1⟩⟩

theorem volume_stdSquare : volume stdSquare = 1 := by
  rw [stdSquare_eq_preimage, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage]
  · rw [Real.volume_Icc_pi]; simp
  · exact measurableSet_Icc.nullMeasurableSet

theorem mem_stdCarrier2_iff (x : Plane) :
    x ∈ stdCarrier2 ↔ x 0 ≤ 1 ∧ x 1 ≤ 1 ∧ 1 ≤ x 0 + x 1 := by
  have hrefl : x ∈ stdCarrier2 ↔ reflMap x ∈ stdCarrier := by
    constructor
    · intro hx
      rw [stdCarrier2, ← reflMap_stdCarrier] at hx
      obtain ⟨y, hy, hxy⟩ := hx
      have heq : reflMap (reflMap y) = reflMap x := by rw [hxy]
      have hinv : reflMap (reflMap y) = y := by show reflC - (reflC - y) = y; abel
      rw [hinv] at heq
      rw [← heq]; exact hy
    · intro hx
      rw [stdCarrier2, ← reflMap_stdCarrier]
      refine ⟨reflMap x, hx, ?_⟩
      show reflC - (reflC - x) = x
      abel
  rw [hrefl, mem_stdCarrier_iff]
  have h0 : (reflMap x) 0 = reflC 0 - x 0 := rfl
  have h1 : (reflMap x) 1 = reflC 1 - x 1 := rfl
  rw [h0, h1]
  have hc0 : (reflC : Plane) 0 = 1 := by show (pb 0 + pb 1 : Plane) 0 = 1; simp [pb_apply_self]
  have hc1 : (reflC : Plane) 1 = 1 := by show (pb 0 + pb 1 : Plane) 1 = 1; simp [pb_apply_self]
  rw [hc0, hc1]
  constructor
  · rintro ⟨p0, p1, p2⟩; exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨p0, p1, p2⟩; exact ⟨by linarith, by linarith, by linarith⟩

theorem stdCarrier_union_stdCarrier2 : stdCarrier ∪ stdCarrier2 = stdSquare := by
  ext x
  simp only [Set.mem_union, mem_stdCarrier_iff, mem_stdCarrier2_iff, stdSquare, Set.mem_setOf_eq,
    Set.mem_Icc]
  constructor
  · rintro (⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩)
    · exact ⟨⟨h0, by linarith⟩, ⟨h1, by linarith⟩⟩
    · exact ⟨⟨by linarith, h0⟩, ⟨by linarith, h1⟩⟩
  · rintro ⟨⟨h00, h01⟩, ⟨h10, h11⟩⟩
    rcases le_total (x 0 + x 1) 1 with h | h
    · exact Or.inl ⟨h00, h10, h⟩
    · exact Or.inr ⟨h01, h11, by linarith⟩

theorem interior_stdCarrier_disjoint :
    Disjoint (interior stdCarrier) (interior stdCarrier2) := by
  have hf : IsLinearMap ℝ (fun y : Plane => y 0 + y 1) :=
    ⟨fun a b => by show a 0 + b 0 + (a 1 + b 1) = a 0 + a 1 + (b 0 + b 1); ring,
     fun c a => by show c * a 0 + c * a 1 = c * (a 0 + a 1); ring⟩
  set fl : Plane →ₗ[ℝ] ℝ := hf.mk' with hfldef
  set f : Plane →ᵃ[ℝ] ℝ := fl.toAffineMap with hfdef
  have hflin : f.linear ≠ 0 := by
    intro h
    have h' : fl = (0 : Plane →ₗ[ℝ] ℝ) := h
    have hh : (fl (pb 0) : ℝ) = 0 := by rw [h']; rfl
    rw [show (fl (pb 0) : ℝ) = (pb 0 : Plane) 0 + (pb 0 : Plane) 1 from rfl] at hh
    simp [pb_apply_self] at hh
  have h1 : ∀ x ∈ stdCarrier, f x ≤ 1 := by
    intro x hx; rw [mem_stdCarrier_iff] at hx; exact hx.2.2
  have h2 : ∀ x ∈ stdCarrier2, 1 ≤ f x := by
    intro x hx; rw [mem_stdCarrier2_iff] at hx; exact hx.2.2
  rw [Set.disjoint_left]
  intro x hx1 hx2
  have hxt : x ∈ stdCarrier := interior_subset hx1
  have hxu : x ∈ stdCarrier2 := interior_subset hx2
  have hxc : f x = 1 := le_antisymm (h1 x hxt) (h2 x hxu)
  set g : Plane →ᵃ[ℝ] ℝ := AffineMap.const ℝ Plane 1 - f with hg
  have hglin : g.linear ≠ 0 := by
    intro hcon
    apply hflin
    have hz : (AffineMap.const ℝ Plane (1:ℝ)).linear - f.linear = 0 := hcon
    have hzero : (AffineMap.const ℝ Plane (1:ℝ)).linear = 0 := rfl
    rw [hzero, zero_sub, neg_eq_zero] at hz
    exact hz
  have hgx : g x = 0 := by simp [hg, hxc]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx1)
  obtain ⟨y, hy, hyneg⟩ := Erdos634.Geometry.exists_neg_near_of_affine_zero g hglin hgx hr
  have hyt : y ∈ stdCarrier := hball hy
  have hcy : 1 < f y := by
    have hgy : g y = 1 - f y := rfl
    rw [hgy] at hyneg
    linarith
  exact absurd (h1 y hyt) (not_le.mpr hcy)

theorem volume_frontier_stdCarrier : volume (frontier stdCarrier) = 0 :=
  (convex_convexHull ℝ _ : Convex ℝ stdCarrier).addHaar_frontier volume

theorem convex_stdCarrier2 : Convex ℝ stdCarrier2 := convex_convexHull ℝ _

theorem volume_frontier_stdCarrier2 : volume (frontier stdCarrier2) = 0 :=
  convex_stdCarrier2.addHaar_frontier volume

theorem isCompact_stdCarrier : IsCompact stdCarrier :=
  (Set.finite_range _).isCompact_convexHull ℝ

theorem isCompact_stdCarrier2 : IsCompact stdCarrier2 :=
  (Set.finite_range _).isCompact_convexHull ℝ

theorem aedisjoint_stdCarrier : AEDisjoint volume stdCarrier stdCarrier2 := by
  have hsub : stdCarrier ∩ stdCarrier2 ⊆ frontier stdCarrier ∪ frontier stdCarrier2 := by
    rintro x ⟨hx1, hx2⟩
    by_cases h1 : x ∈ interior stdCarrier
    · by_cases h2 : x ∈ interior stdCarrier2
      · exact absurd h2 (Set.disjoint_left.mp interior_stdCarrier_disjoint h1)
      · exact Or.inr ⟨subset_closure hx2, h2⟩
    · exact Or.inl ⟨subset_closure hx1, h1⟩
  refine measure_mono_null hsub ?_
  exact measure_union_null volume_frontier_stdCarrier volume_frontier_stdCarrier2

theorem volume_stdCarrier_half : volume stdCarrier = 1 / 2 := by
  have hunion : volume (stdCarrier ∪ stdCarrier2) = volume stdCarrier + volume stdCarrier2 :=
    measure_union₀ isCompact_stdCarrier2.measurableSet.nullMeasurableSet aedisjoint_stdCarrier
  rw [stdCarrier_union_stdCarrier2, volume_stdSquare, volume_stdCarrier2_eq] at hunion
  have h2 : volume stdCarrier + volume stdCarrier = 1 := by rw [← hunion]
  rw [ENNReal.eq_div_iff (by norm_num) (by norm_num)]
  rw [← h2]; ring

end Erdos634.AreaDet
end PackMod_11_04

section PackMod_11_05
namespace Erdos634.Geometry

open MeasureTheory Set Metric
open scoped ENNReal

open Classical in

noncomputable def Tri.localAngle (T : Tri) (p : Plane) : ℝ :=
  if h : ∃ j, p = T.pts j then
    cornerAngle (T.pts (h.choose + 1)) (T.pts h.choose) (T.pts (h.choose + 2))
  else if ∀ j, 0 < T.basis.coord j p then 2 * Real.pi
  else if ∃ k, T.basis.coord k p = 0 ∧ ∀ j, j ≠ k → 0 < T.basis.coord j p then Real.pi
  else 0

theorem Tri.localAngle_nonneg (T : Tri) (p : Plane) : 0 ≤ T.localAngle p := by
  classical
  rw [Tri.localAngle]
  split
  · exact EuclideanGeometry.angle_nonneg _ _ _
  · split
    · positivity
    · split
      · exact Real.pi_pos.le
      · exact le_refl 0

theorem Tri.volume_inter_ball_localAngle (T : Tri) (p : Plane) :
    ∃ r > 0, ∀ r', 0 < r' → r' ≤ r →
      volume (T.carrier ∩ Metric.ball p r')
        = ENNReal.ofReal (T.localAngle p / 2 * r' ^ 2) := by
  classical
  by_cases hv : ∃ j, p = T.pts j
  · 
    obtain ⟨r, hr, h⟩ := T.volume_inter_ball_vertex hv.choose
    refine ⟨r, hr, fun r' h1 h2 => ?_⟩
    rw [Tri.localAngle, dif_pos hv]
    have hspec := hv.choose_spec
    set j0 := hv.choose with hj0
    rw [hspec]
    exact h r' h1 h2
  · push_neg at hv
    rcases T.classify hv with hpos | ⟨k, hk0, hkpos⟩ | ⟨k, hkneg⟩
    · 
      obtain ⟨r, hr, h⟩ := T.volume_inter_ball_interior hpos
      refine ⟨r, hr, fun r' h1 h2 => ?_⟩
      rw [Tri.localAngle, dif_neg (not_exists.mpr hv), if_pos hpos,
        h r' h1 h2, volume_ball_plane p h1.le]
      congr 1
      ring
    · 
      have hne : ∀ j : Fin 3, j + 1 ≠ j ∧ j + 2 ≠ j := by decide
      obtain ⟨r, hr, h⟩ := T.volume_inter_ball_edge k hk0
        (hkpos _ (hne k).1) (hkpos _ (hne k).2)
      refine ⟨r, hr, fun r' h1 h2 => ?_⟩
      have hIn : ¬ ∀ j, 0 < T.basis.coord j p := fun hI => absurd hk0 (ne_of_gt (hI k))
      rw [Tri.localAngle, dif_neg (not_exists.mpr hv), if_neg hIn,
        if_pos ⟨k, hk0, hkpos⟩]
      have h2v := h r' h1 h2
      rw [volume_ball_plane p h1.le] at h2v
      have hhalf : (2 : ℝ≥0∞) * ENNReal.ofReal (Real.pi / 2 * r' ^ 2)
          = ENNReal.ofReal (Real.pi * r' ^ 2) := by
        rw [show ((2 : ℝ≥0∞)) = ENNReal.ofReal (2 : ℝ) by simp,
          ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
        congr 1
        ring
      rw [← hhalf] at h2v
      exact (ENNReal.mul_right_inj (by norm_num) (by norm_num)).mp h2v
    · 
      obtain ⟨r, hr, h⟩ := T.volume_inter_ball_exterior hkneg
      refine ⟨r, hr, fun r' h1 h2 => ?_⟩
      have hIn : ¬ ∀ j, 0 < T.basis.coord j p := fun hI =>
        absurd (hI k) (not_lt.mpr hkneg.le)
      have hOn : ¬ ∃ m, T.basis.coord m p = 0 ∧ ∀ j, j ≠ m → 0 < T.basis.coord j p := by
        rintro ⟨m, hm, hrest⟩
        by_cases hmk : k = m
        · rw [hmk] at hkneg; exact absurd hm (ne_of_lt hkneg)
        · exact absurd (hrest k hmk) (not_lt.mpr hkneg.le)
      rw [Tri.localAngle, dif_neg (not_exists.mpr hv), if_neg hIn, if_neg hOn,
        h r' h1 h2]
      simp

theorem Tri.mem_interior_iff_coord_pos (T : Tri) (p : Plane) :
    p ∈ interior T.carrier ↔ ∀ j, 0 < T.basis.coord j p := by
  constructor
  · exact fun hp => T.interior_coord_pos hp
  · intro hpos
    obtain ⟨r, hr, hsub⟩ := T.ball_subset_of_pos hpos
    exact mem_interior.mpr ⟨Metric.ball p r, hsub, Metric.isOpen_ball, Metric.mem_ball_self hr⟩

theorem Tri.localAngle_interior (T : Tri) {p : Plane} (hp : p ∈ interior T.carrier) :
    T.localAngle p = 2 * Real.pi := by
  classical
  have hpos := T.interior_coord_pos hp
  have hv : ¬ ∃ j, p = T.pts j := by
    rintro ⟨j, rfl⟩
    have hne : ∀ m : Fin 3, m + 1 ≠ m := by decide
    have h0 : T.basis.coord (j + 1) (T.pts j) = 0 := T.basis.coord_apply_ne (hne j)
    exact absurd h0 (ne_of_gt (hpos (j + 1)))
  rw [Tri.localAngle, dif_neg hv, if_pos hpos]

theorem Tri.localAngle_frontier (T : Tri) {p : Plane} (hp : p ∈ frontier T.carrier)
    (hv : p ∉ Set.range T.pts) : T.localAngle p = Real.pi := by
  classical
  have hv' : ∀ k, p ≠ T.pts k := fun k h => hv ⟨k, h.symm⟩
  have hcar : p ∈ T.carrier := by
    have h1 : p ∈ closure T.carrier := frontier_subset_closure hp
    rwa [T.isCompact.isClosed.closure_eq] at h1
  have hnint : p ∉ interior T.carrier := fun h => hp.2 h
  rcases T.classify hv' with hpos | ⟨k, hk0, hkpos⟩ | ⟨k, hkneg⟩
  · exact absurd ((T.mem_interior_iff_coord_pos p).mpr hpos) hnint
  · have hIn : ¬ ∀ j, 0 < T.basis.coord j p := fun hI => absurd hk0 (ne_of_gt (hI k))
    rw [Tri.localAngle, dif_neg (not_exists.mpr hv'), if_neg hIn,
      if_pos ⟨k, hk0, hkpos⟩]
  · rw [T.carrier_eq_nonneg_coord] at hcar
    exact absurd (hcar k) (not_le.mpr hkneg)

theorem Tri.localAngle_vertex (T : Tri) (k : Fin 3) :
    T.localAngle (T.pts k)
      = cornerAngle (T.pts (k + 1)) (T.pts k) (T.pts (k + 2)) := by
  classical
  have hv : ∃ j, T.pts k = T.pts j := ⟨k, rfl⟩
  rw [Tri.localAngle, dif_pos hv]
  have hk : hv.choose = k := T.indep.injective hv.choose_spec.symm
  rw [hk]

theorem Dissection.volume_inter_ball_eq_sum {N : ℕ} (D : Dissection N) (x : Plane) (r : ℝ) :
    volume (D.target.carrier ∩ Metric.ball x r)
      = ∑ i, volume ((D.tile i).carrier ∩ Metric.ball x r) := by
  have h := measure_biUnion_finset₀ (μ := volume)
    (s := (Finset.univ : Finset (Fin N)))
    (f := fun i => (D.tile i).carrier ∩ Metric.ball x r)
    (fun i _ j _ hij => measure_mono_null
      (Set.inter_subset_inter Set.inter_subset_left Set.inter_subset_left) (D.aedisjoint hij))
    (fun i _ => ((D.tile i).nullMeasurableSet).inter
      Metric.isOpen_ball.measurableSet.nullMeasurableSet)
  have hU : (⋃ i ∈ (Finset.univ : Finset (Fin N)), ((D.tile i).carrier ∩ Metric.ball x r))
          = D.target.carrier ∩ Metric.ball x r := by
    simp only [Finset.mem_univ, Set.iUnion_true]
    rw [← Set.iUnion_inter, D.covers]
  rw [hU] at h
  exact h

theorem Dissection.sum_localAngle_eq {N : ℕ} (D : Dissection N) (p : Plane) :
    ∑ i, (D.tile i).localAngle p = D.target.localAngle p := by
  classical
  obtain ⟨rT, hrT, hT⟩ := D.target.volume_inter_ball_localAngle p
  choose ri hri hcontrib using fun i => (D.tile i).volume_inter_ball_localAngle p
  obtain ⟨r0, hr0, hr0le⟩ := exists_common_radius D.pos ri hri
  set r : ℝ := min rT r0 with hrdef
  have hrpos : 0 < r := lt_min hrT hr0
  have hsum := D.volume_inter_ball_eq_sum p r
  rw [hT r hrpos (min_le_left _ _)] at hsum
  have htiles : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      volume ((D.tile i).carrier ∩ Metric.ball p r)
        = ENNReal.ofReal ((D.tile i).localAngle p / 2 * r ^ 2) := fun i _ =>
    hcontrib i r hrpos ((min_le_right _ _).trans (hr0le i))
  rw [Finset.sum_congr rfl htiles,
    ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by
      have := (D.tile i).localAngle_nonneg p
      positivity)] at hsum
  have hreal := (ENNReal.ofReal_eq_ofReal_iff
    (by have := D.target.localAngle_nonneg p; positivity)
    (Finset.sum_nonneg fun i _ => by
      have := (D.tile i).localAngle_nonneg p
      positivity)).mp hsum
  have hfact : ∑ i, (D.tile i).localAngle p / 2 * r ^ 2
      = (∑ i, (D.tile i).localAngle p) * (r ^ 2 / 2) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hfact] at hreal
  have hr2 : (0:ℝ) < r ^ 2 / 2 := by positivity
  have hkey : (∑ i, (D.tile i).localAngle p) * (r ^ 2 / 2)
      = D.target.localAngle p * (r ^ 2 / 2) := by
    rw [← hreal]; ring
  exact mul_right_cancel₀ hr2.ne' hkey

theorem Dissection.hasAngleSums {N : ℕ} (D : Dissection N) :
    HasAngleSums D (fun p i => (D.tile i).localAngle p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    rw [D.sum_localAngle_eq v, D.target.localAngle_interior hv]
  · intro v hv hnv
    rw [D.sum_localAngle_eq v, D.target.localAngle_frontier hv hnv]
  · intro k
    rw [D.sum_localAngle_eq (D.target.pts k), D.target.localAngle_vertex k]

end Erdos634.Geometry
end PackMod_11_05

section PackMod_11_06
open scoped Classical

namespace Erdos634.Geometry

open MeasureTheory Set

variable {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

noncomputable def Dissection.overlap (D : Dissection N) (e e' : Fin N × Fin 3) : ℝ :=
  ((Measure.hausdorffMeasure 1 : Measure Plane) (D.eSet e ∩ D.eSet e')).toReal

theorem Dissection.overlap_comm (D : Dissection N) (e e' : Fin N × Fin 3) :
    D.overlap e e' = D.overlap e' e := by
  unfold Dissection.overlap
  rw [Set.inter_comm]

theorem Dissection.opposite_cover (D : Dissection N) {e : Fin N × Fin 3} (he : e ∈ D.intEdges) :
    ∑ e' ∈ D.intEdges.filter (fun e' => D.eDir e' = Dir.neg (D.eDir e)),
        (Measure.hausdorffMeasure 1 : Measure Plane) (D.eSet e' ∩ D.eSet e)
      = (Measure.hausdorffMeasure 1 : Measure Plane) (D.eSet e) := by
  refine sum_hausdorff_of_partition _ (fun e' => D.eSet e' ∩ D.eSet e) (D.eSet e) D.vertexSet
    D.vertexSet_finite ?_ ?_ ?_ ?_
  · intro e' _
    exact (((D.tile e'.1).isClosed_edge e'.2).inter
      ((D.tile e.1).isClosed_edge e.2)).measurableSet
  · intro e₁ h₁ e₂ h₂ hne
    have hd₁ := (Finset.mem_filter.mp h₁).2
    have hd₂ := (Finset.mem_filter.mp h₂).2
    exact (D.sameDir_subsingleton hne (hd₁.trans hd₂.symm)).anti
      (fun y hy => ⟨hy.1.1, hy.2.1⟩)
  · intro e' _
    exact Set.inter_subset_right
  · rintro x ⟨hx, hxv⟩
    have hnv := D.notMem_vertexSet hxv
    have hxint : x ∈ interior D.target.carrier :=
      D.mem_interior_of_mem_intEdges he hx (hnv _ _) (hnv _ _)
    have hxd : x ∈ D.dirSet (D.eDir e) := by
      unfold Dissection.dirSet
      exact ⟨Set.mem_iUnion.mpr ⟨e.1, Set.mem_iUnion.mpr ⟨e.2, Set.mem_iUnion.mpr ⟨rfl, hx⟩⟩⟩,
        hxint⟩
    have hxd' := (D.dirSet_sub D.pos (D.eDir e) ⟨hxd, hxv⟩).1
    obtain ⟨i, k, hik, hxik⟩ := D.mem_dirSet _ hxd'
    refine Set.mem_iUnion₂.mpr ⟨(i, k), ?_, hxik, hx⟩
    rw [Finset.mem_filter]
    exact ⟨D.mem_intEdges_of_interior (e := (i, k)) hxik hxint, hik⟩

theorem Dissection.opposite_cover_real (D : Dissection N) {e : Fin N × Fin 3}
    (he : e ∈ D.intEdges) :
    ∑ e' ∈ D.intEdges, (if D.eDir e' = Dir.neg (D.eDir e) then D.overlap e' e else 0)
      = D.eLen e := by
  rw [← Finset.sum_filter]
  have hfin : ∀ e' ∈ D.intEdges.filter (fun e' => D.eDir e' = Dir.neg (D.eDir e)),
      (Measure.hausdorffMeasure 1 : Measure Plane) (D.eSet e' ∩ D.eSet e) ≠ ⊤ := by
    intro e' _
    refine ne_top_of_le_ne_top ?_ (measure_mono Set.inter_subset_right)
    rw [show D.eSet e = (D.tile e.1).edge e.2 from rfl, Tri.hausdorff_edge]
    exact edist_ne_top _ _
  unfold Dissection.overlap
  rw [← ENNReal.toReal_sum hfin, D.opposite_cover he,
    show D.eSet e = (D.tile e.1).edge e.2 from rfl, Tri.hausdorff_edge, edist_dist,
    ENNReal.toReal_ofReal dist_nonneg]
  rfl

theorem Dissection.interior_flux_zero (D : Dissection N) (f : Dir → E)
    (hodd : ∀ d, f (Dir.neg d) = - f d) :
    ∑ e ∈ D.intEdges, D.eLen e • f (D.eDir e) = 0 := by
  set I := D.intEdges with hI
  let A : Fin N × Fin 3 → Fin N × Fin 3 → ℝ := fun e e' =>
    if D.eDir e' = Dir.neg (D.eDir e) then D.overlap e' e else 0
  set X := ∑ e ∈ I, D.eLen e • f (D.eDir e) with hX
  have h1 : X = ∑ e ∈ I, ∑ e' ∈ I, A e e' • f (D.eDir e) := by
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← Finset.sum_smul]
    congr 1
    exact (D.opposite_cover_real he).symm
  have hterm : ∀ e e', A e e' • f (D.eDir e) = -(A e' e • f (D.eDir e')) := by
    intro e e'
    by_cases h : D.eDir e' = Dir.neg (D.eDir e)
    · have h' : D.eDir e = Dir.neg (D.eDir e') := by rw [h, Dir.neg_involutive (D.eDir e)]
      have hA : A e e' = D.overlap e' e := if_pos h
      have hA' : A e' e = D.overlap e e' := if_pos h'
      rw [hA, hA', h', hodd, D.overlap_comm e' e, smul_neg]
    · have h' : ¬ D.eDir e = Dir.neg (D.eDir e') := fun h'' =>
        h (by rw [h'', Dir.neg_involutive (D.eDir e')])
      have hA : A e e' = 0 := if_neg h
      have hA' : A e' e = 0 := if_neg h'
      rw [hA, hA', zero_smul, zero_smul, neg_zero]
  have h2 : X = -X := by
    calc X = ∑ e ∈ I, ∑ e' ∈ I, A e e' • f (D.eDir e) := h1
      _ = ∑ e' ∈ I, ∑ e ∈ I, A e e' • f (D.eDir e) := Finset.sum_comm
      _ = ∑ e' ∈ I, ∑ e ∈ I, -(A e' e • f (D.eDir e')) :=
          Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun e _ => hterm e e'
      _ = -∑ e' ∈ I, ∑ e ∈ I, A e' e • f (D.eDir e') := by
          simp only [Finset.sum_neg_distrib]
      _ = -X := by rw [h1]
  have h3 : (2:ℝ) • X = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h2]
    exact neg_add_cancel X
  calc X = (2:ℝ)⁻¹ • ((2:ℝ) • X) := by
        rw [smul_smul, inv_mul_cancel₀ (two_ne_zero), one_smul]
    _ = 0 := by rw [h3, smul_zero]

end Erdos634.Geometry
end PackMod_11_06

