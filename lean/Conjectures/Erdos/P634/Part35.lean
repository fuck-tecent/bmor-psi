import Mathlib.Data.Fin.Tuple.Sort
import Conjectures.Erdos.P634.Part02
import Conjectures.Erdos.P634.Part10
import Conjectures.Erdos.P634.Part12
import Conjectures.Erdos.P634.Part14
import Conjectures.Erdos.P634.Part15
import Conjectures.Erdos.P634.Part17
import Conjectures.Erdos.P634.Part18
import Conjectures.Erdos.P634.Part27
import Conjectures.Erdos.P634.Part31
import Conjectures.Erdos.P634.Part32
import Conjectures.Erdos.P634.Part33
import Conjectures.Erdos.P634.Part34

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

section PackMod_35_01
namespace Erdos634.MarchInduction

open Erdos634.Geometry Erdos634.CertCoord Erdos634.MarchCoords Erdos634.BaseBetaTargetCoord
  Erdos634.MarchKills Erdos634.MarchKillsFan Erdos634.TilePlacement Erdos634.DissectionMap
  Erdos634.TranslateDissection

theorem plane_ext {u w : Plane} (h0 : u 0 = w 0) (h1 : u 1 = w 1) : u = w := by
  ext i; fin_cases i <;> simpa

theorem mkPt_add (a b c d : ℝ) : mkPt a b + mkPt c d = mkPt (a + c) (b + d) := by
  apply plane_ext <;> simp

theorem mkPt_sub (a b c d : ℝ) : mkPt a b - mkPt c d = mkPt (a - c) (b - d) := by
  apply plane_ext <;> simp

theorem mkPt_inj {a b c d : ℝ} (h : mkPt a b = mkPt c d) : a = c ∧ b = d :=
  ⟨by have := congrArg (fun p : Plane => p 0) h; simpa using this,
   by have := congrArg (fun p : Plane => p 1) h; simpa using this⟩

theorem Tri.ext' {T U : Tri} (h : T.pts = U.pts) : T = U := by
  cases T; cases U; simp only at h; subst h; rfl

theorem range_pts_eq (T : Tri) : Set.range T.pts = {T.pts 0, T.pts 1, T.pts 2} := by
  ext x; constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp
  · intro hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

theorem range_pts_eq_cyclic (T : Tri) (k : Fin 3) :
    Set.range T.pts = {T.pts k, T.pts (k + 1), T.pts (k + 2)} := by
  rw [range_pts_eq]; fin_cases k <;> ext x <;>
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, zero_add, Fin.reduceAdd] <;> tauto

theorem pts_ne_succ (T : Tri) (k : Fin 3) : T.pts k ≠ T.pts (k + 1) := by
  intro h; have h' := T.indep.injective h
  have : ∀ k : Fin 3, k ≠ k + 1 := by decide
  exact this k h'

theorem pts_ne_succ_succ (T : Tri) (k : Fin 3) : T.pts k ≠ T.pts (k + 2) := by
  intro h; have h' := T.indep.injective h
  have : ∀ k : Fin 3, k ≠ k + 2 := by decide
  exact this k h'

theorem pts_succ_ne_succ_succ (T : Tri) (k : Fin 3) : T.pts (k + 1) ≠ T.pts (k + 2) := by
  intro h; have h' := T.indep.injective h
  have : ∀ k : Fin 3, k + 1 ≠ k + 2 := by decide
  exact this k h'

theorem vertex_data_of_range {T : Tri} {P Q R : Plane}
    (hr : Set.range T.pts = {P, Q, R}) {k : Fin 3} (hk : T.pts k = P) :
    (T.pts (k + 1) = Q ∧ T.pts (k + 2) = R) ∨ (T.pts (k + 1) = R ∧ T.pts (k + 2) = Q) := by
  have h1 : T.pts (k + 1) ∈ ({P, Q, R} : Set Plane) := hr ▸ ⟨_, rfl⟩
  have h2 : T.pts (k + 2) ∈ ({P, Q, R} : Set Plane) := hr ▸ ⟨_, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
  have n1 := pts_ne_succ T k
  have n2 := pts_ne_succ_succ T k
  have n12 := pts_succ_ne_succ_succ T k
  rw [hk] at n1 n2
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2
  all_goals first
    | exact absurd h1.symm n1
    | exact absurd h2.symm n2
    | exact absurd (h1.trans h2.symm) n12
    | exact Or.inl ⟨h1, h2⟩
    | exact Or.inr ⟨h1, h2⟩

theorem pts_mem_target {N : ℕ} (D : Dissection N) (i : Fin N) (k : Fin 3) :
    (D.tile i).pts k ∈ D.target.carrier :=
  Erdos634.Geometry.tile_subset_target D i (subset_convexHull ℝ _ ⟨k, rfl⟩)

noncomputable def filler (b : Bool) (t f : ℝ) (hf : 1 < f) : Tri :=
  if b then flushFiller t f hf else offsetFiller t f hf

noncomputable def block (t f : ℝ) (hf : 1 < f) (b : Bool) : Set Tri :=
  {aTileBG t f hf, aTileBG (t + f) f hf, filler b t f hf}

def marchConfig (t f : ℝ) (hf : 1 < f) (k : ℕ) (s : ℕ → Bool) : Set Tri :=
  {T | ∃ j, j < k ∧ T ∈ block (t + j * f) f hf (s j)}

def NoTwoOffsets (s : ℕ → Bool) (k : ℕ) : Prop := ∀ j, j + 1 < k → s j = true ∨ s (j + 1) = true

theorem marchConfig_zero (t f : ℝ) (hf : 1 < f) (s : ℕ → Bool) : marchConfig t f hf 0 s = ∅ := by
  ext T; simp [marchConfig]

theorem marchConfig_succ (t f : ℝ) (hf : 1 < f) (k : ℕ) (s : ℕ → Bool) :
    marchConfig t f hf (k + 1) s = marchConfig t f hf k s ∪ block (t + k * f) f hf (s k) := by
  ext T
  simp only [marchConfig, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro ⟨j, hj, hT⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
    · exact Or.inl ⟨j, hj, hT⟩
    · exact Or.inr hT
  · rintro (⟨j, hj, hT⟩ | hT)
    · exact ⟨j, by omega, hT⟩
    · exact ⟨k, by omega, hT⟩

noncomputable def translateTri (v : Plane) (T : Tri) : Tri :=
  mapTri (transEquiv v).toAffineEquiv T

theorem translateTri_pts (v : Plane) (T : Tri) (i : Fin 3) :
    (translateTri v T).pts i = v + T.pts i := by
  show (transEquiv v).toAffineEquiv (T.pts i) = v + T.pts i
  simp [transEquiv]

theorem translateTri_carrier (v : Plane) (T : Tri) :
    (translateTri v T).carrier = (fun p => v + p) '' T.carrier := by
  unfold translateTri; rw [mapTri_carrier]; rfl

theorem translateTri_mkTri (v₀ v₁ x₀ y₀ x₁ y₁ x₂ y₂ : ℝ) (h : det3 x₀ y₀ x₁ y₁ x₂ y₂ ≠ 0)
    (h' : det3 (v₀ + x₀) (v₁ + y₀) (v₀ + x₁) (v₁ + y₁) (v₀ + x₂) (v₁ + y₂) ≠ 0) :
    translateTri (mkPt v₀ v₁) (mkTri x₀ y₀ x₁ y₁ x₂ y₂ h)
      = mkTri (v₀ + x₀) (v₁ + y₀) (v₀ + x₁) (v₁ + y₁) (v₀ + x₂) (v₁ + y₂) h' := by
  apply Tri.ext'
  funext i
  rw [translateTri_pts]
  fin_cases i <;> simp [mkTri_pts, mkPt_add]

theorem aTileBG_translate (t f d : ℝ) (hf : 1 < f) :
    translateTri (mkPt d 0) (aTileBG t f hf) = aTileBG (t + d) f hf := by
  unfold aTileBG
  rw [translateTri_mkTri _ _ _ _ _ _ _ _ _ (by
    have := det_aTileBG (t + d) f hf
    convert this using 2 <;> ring)]
  congr 1 <;> ring

theorem aTileGB_translate (t f d : ℝ) (hf : 1 < f) :
    translateTri (mkPt d 0) (aTileGB t f hf) = aTileGB (t + d) f hf := by
  unfold aTileGB
  rw [translateTri_mkTri _ _ _ _ _ _ _ _ _ (by
    have := det_aTileGB (t + d) f hf
    convert this using 2 <;> ring)]
  congr 1 <;> ring

theorem flushFiller_translate (t f d : ℝ) (hf : 1 < f) :
    translateTri (mkPt d 0) (flushFiller t f hf) = flushFiller (t + d) f hf := by
  unfold flushFiller
  rw [translateTri_mkTri _ _ _ _ _ _ _ _ _ (by
    have := det_flushFiller (t + d) f hf
    convert this using 2 <;> ring)]
  congr 1 <;> ring

theorem offsetFiller_translate (t f d : ℝ) (hf : 1 < f) :
    translateTri (mkPt d 0) (offsetFiller t f hf) = offsetFiller (t + d) f hf := by
  unfold offsetFiller
  rw [translateTri_mkTri _ _ _ _ _ _ _ _ _ (by
    have := det_offsetFiller (t + d) f hf
    convert this using 2 <;> ring)]
  congr 1 <;> ring

theorem filler_translate (b : Bool) (t f d : ℝ) (hf : 1 < f) :
    translateTri (mkPt d 0) (filler b t f hf) = filler b (t + d) f hf := by
  cases b <;> simp [filler, flushFiller_translate, offsetFiller_translate]

theorem block_translate (t f d : ℝ) (hf : 1 < f) (b : Bool) :
    block (t + d) f hf b = translateTri (mkPt d 0) '' block t f hf b := by
  unfold block
  rw [Set.image_insert_eq, Set.image_insert_eq, Set.image_singleton, aTileBG_translate,
    aTileBG_translate, filler_translate, show t + f + d = t + d + f by ring]

theorem marchConfig_translate (t f d : ℝ) (hf : 1 < f) (k : ℕ) (s : ℕ → Bool) :
    marchConfig (t + d) f hf k s = translateTri (mkPt d 0) '' marchConfig t f hf k s := by
  ext T
  simp only [marchConfig, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨j, hj, hT⟩
    rw [show t + d + j * f = t + j * f + d by ring, block_translate] at hT
    obtain ⟨U, hU, rfl⟩ := hT
    exact ⟨U, ⟨j, hj, hU⟩, rfl⟩
  · rintro ⟨U, ⟨j, hj, hU⟩, rfl⟩
    refine ⟨j, hj, ?_⟩
    rw [show t + d + j * f = t + j * f + d by ring, block_translate]
    exact ⟨U, hU, rfl⟩

theorem marchConfig_add (t f : ℝ) (hf : 1 < f) (k m : ℕ) (s : ℕ → Bool) :
    marchConfig t f hf (k + m) s
      = marchConfig t f hf k s
        ∪ translateTri (mkPt (k * f) 0) '' marchConfig t f hf m (fun j => s (j + k)) := by
  rw [← marchConfig_translate]
  ext T
  simp only [marchConfig, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro ⟨j, hj, hT⟩
    by_cases hjk : j < k
    · exact Or.inl ⟨j, hjk, hT⟩
    · refine Or.inr ⟨j - k, by omega, ?_⟩
      have : (t + k * f + ((j - k : ℕ) : ℝ) * f) = t + j * f := by
        rw [Nat.cast_sub (by omega)]; ring
      rw [this, show j - k + k = j by omega]; exact hT
  · rintro (⟨j, hj, hT⟩ | ⟨j, hj, hT⟩)
    · exact ⟨j, by omega, hT⟩
    · refine ⟨j + k, by omega, ?_⟩
      have : t + ((j + k : ℕ) : ℝ) * f = t + k * f + j * f := by push_cast; ring
      rw [this]; exact hT

theorem block_k_eq_translate (t f : ℝ) (hf : 1 < f) (k : ℕ) (s : ℕ → Bool) :
    block (t + k * f) f hf (s k) = translateTri (mkPt (k * f) 0) '' block t f hf (s k) :=
  block_translate t f _ hf _

theorem block_subset_marchConfig (t f : ℝ) (hf : 1 < f) (k : ℕ) (s : ℕ → Bool) :
    block (t + k * f) f hf (s k) ⊆ marchConfig t f hf (k + 1) s := by
  intro T hT; exact ⟨k, by omega, hT⟩

theorem marchConfig_confined {f : ℝ} (hf : 2 ≤ f) (t : ℝ) (k : ℕ) (s : ℕ → Bool) :
    ∀ T ∈ marchConfig t f (by linarith) k s, ∀ i, 0 ≤ (T.pts i) 1 ∧ (T.pts i) 1 ≤ overshootH f := by
  have hf1 : 1 < f := by linarith
  have hpos := apexH_pos hf1
  have hb : 0 < f ^ 2 - 1 := by nlinarith
  rintro T ⟨j, -, hT⟩ i
  have hc := march_confined hf (t + j * f) 0
  simp only [block, filler, Set.mem_insert_iff, Set.mem_singleton_iff] at hT
  rcases hT with rfl | rfl | rfl
  · refine ⟨?_, hc.1 i⟩
    fin_cases i <;> simp [aTileBG, mkTri_pts, hpos.le]
  · refine ⟨?_, (march_confined hf (t + j * f + f) 0).1 i⟩
    fin_cases i <;> simp [aTileBG, mkTri_pts, hpos.le]
  · cases s j
    · refine ⟨?_, hc.2.2.2.1 i⟩
      fin_cases i <;> simp [offsetFiller, mkTri_pts] <;> positivity
    · refine ⟨?_, hc.2.2.1 i⟩
      fin_cases i <;> simp [flushFiller, mkTri_pts, hpos.le]

theorem target_height_nonneg {e f : ℝ} (he : 0 < e) (hef : e < f) :
    ∀ q : Plane, q ∈ (baseBetaTarget e f he hef).carrier → 0 ≤ q 1 := by
  have hconv : Convex ℝ {q : Plane | 0 ≤ q 1} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    have : (a • x + b • y) 1 = a * x 1 + b * y 1 := by simp
    rw [this]; positivity
  have hsub : (baseBetaTarget e f he hef).carrier ⊆ {q : Plane | 0 ≤ q 1} := by
    refine convexHull_min ?_ hconv
    rintro _ ⟨k, rfl⟩
    fin_cases k <;> simp [baseBetaTarget, mkTri_pts, mkPt_one, (height_pos he hef).le]
  exact fun q hq => hsub hq

theorem mem_target_at_level {f : ℝ} (hf : 1 < f) {a μ : ℝ} (hμ : 0 ≤ μ)
    (hl : μ * dBG f ≤ a) (hr : a + μ * dBG f ≤ baseLen 1 f) :
    mkPt a (μ * apexH f) ∈ (baseBetaTarget 1 f one_pos hf).carrier := by
  have hH := height_pos one_pos hf
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have hL := baseLen_pos one_pos hf
  have hL' := baseLen_one f
  refine mem_carrier_of_dets (target_det_pos one_pos hf) ?_ ?_ ?_
  · have e : det3 a (μ * apexH f) (baseLen 1 f) 0 (baseLen 1 f / 2) (height 1 f)
        = height 1 f * (baseLen 1 f - a - μ * dBG f) := by
      unfold det3 apexH dBG; rw [hL']; field_simp; ring
    rw [e]; exact mul_nonneg hH.le (by linarith)
  · have e : det3 0 0 a (μ * apexH f) (baseLen 1 f / 2) (height 1 f)
        = height 1 f * (a - μ * dBG f) := by
      unfold det3 apexH dBG; rw [hL']; field_simp; ring
    rw [e]; exact mul_nonneg hH.le (by linarith)
  · have e : det3 0 0 (baseLen 1 f) 0 a (μ * apexH f) = baseLen 1 f * (μ * apexH f) := by
      unfold det3; ring
    rw [e]; exact mul_nonneg hL.le (mul_nonneg hμ (apexH_pos hf).le)

theorem base_mem_target {f : ℝ} (hf : 1 < f) {a : ℝ} (h0 : 0 ≤ a) (hL : a ≤ baseLen 1 f) :
    mkPt a 0 ∈ (baseBetaTarget 1 f one_pos hf).carrier := by
  have := mem_target_at_level hf (a := a) (μ := 0) le_rfl (by simpa) (by simpa)
  simpa using this

theorem dBG_pos {f : ℝ} (hf : 1 < f) : 0 < dBG f := (gb_then_bg_separates f hf).2

theorem dBG_gt_f {f : ℝ} (hf : 1 < f) : f < dBG f := by
  have := (bg_then_gb_straddles f hf).1; linarith

theorem marchConfig_subset_target {f : ℝ} (hf : 2 ≤ f) {t : ℝ} (ht : f / (f ^ 2 - 1) ≤ t)
    (k : ℕ) (s : ℕ → Bool) (hk : t + k * f + 2 * dBG f ≤ baseLen 1 f) :
    ∀ T ∈ marchConfig t f (by linarith) k s,
      T.carrier ⊆ (baseBetaTarget 1 f one_pos (by linarith)).carrier := by
  have hf1 : 1 < f := by linarith
  have hf0 : (0:ℝ) < f := by linarith
  have hb : 0 < f ^ 2 - 1 := by nlinarith
  have hq := dBG_pos hf1
  have hqf := dBG_gt_f hf1
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have hbc : (f ^ 2 - 1) / f ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have hbc0 : 0 ≤ (f ^ 2 - 1) / f ^ 2 := by positivity
  have hcb0 : 0 ≤ f ^ 2 / (f ^ 2 - 1) := by positivity
  
  have hover : f ^ 2 / (f ^ 2 - 1) * (2 * dBG f - f) ≤ 2 * dBG f := by
    have h2 : 2 * dBG f = (3 * f ^ 2 - 1) / f := by unfold dBG; field_simp
    rw [h2, div_mul_eq_mul_div, div_le_div_iff₀ hb (by positivity)]
    have : (0:ℝ) ≤ f ^ 4 - 3 * f ^ 2 + 1 := by nlinarith [sq_nonneg (f ^ 2 - 2), sq_nonneg f]
    field_simp
    nlinarith [pow_pos hf0 2, pow_pos hf0 3, pow_pos hf0 4]
  
  have hleft : f ^ 2 / (f ^ 2 - 1) * f ≤ t + f := by
    have : f ^ 2 / (f ^ 2 - 1) * f = f + f / (f ^ 2 - 1) := by field_simp; ring
    rw [this]; linarith
  rintro T ⟨j, hj, hT⟩
  have hjk : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
  have hj0 : (0:ℝ) ≤ j := by positivity
  refine convexHull_min ?_ (baseBetaTarget 1 f one_pos hf1).convex
  rintro _ ⟨i, rfl⟩
  simp only [block, filler, Set.mem_insert_iff, Set.mem_singleton_iff] at hT
  have base : ∀ a, 0 ≤ a → a ≤ baseLen 1 f → mkPt a 0 ∈ (baseBetaTarget 1 f one_pos hf1).carrier :=
    fun a h0 hL => base_mem_target hf1 h0 hL
  have apex : ∀ a, 0 ≤ a → a + 2 * dBG f ≤ baseLen 1 f →
      mkPt (a + dBG f) (apexH f) ∈ (baseBetaTarget 1 f one_pos hf1).carrier := by
    intro a h0 hL
    have := mem_target_at_level hf1 (a := a + dBG f) (μ := 1) zero_le_one (by linarith) (by linarith)
    simpa using this
  rcases hT with rfl | rfl | rfl
  · fin_cases i <;> simp only [aTileBG, mkTri_pts, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk]
    · exact base _ (by positivity) (by nlinarith)
    · exact base _ (by positivity) (by nlinarith)
    · exact apex _ (by positivity) (by nlinarith)
  · fin_cases i <;> simp only [aTileBG, mkTri_pts, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Matrix.cons_val_two, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk]
    · exact base _ (by positivity) (by nlinarith)
    · exact base _ (by positivity) (by nlinarith)
    · exact apex _ (by positivity) (by nlinarith)
  · cases s j
    · fin_cases i <;> simp only [offsetFiller, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact base _ (by positivity) (by nlinarith)
      · refine mem_target_at_level hf1 hbc0 ?_ ?_
        · nlinarith
        · nlinarith
      · refine mem_target_at_level hf1 hcb0 ?_ ?_
        · nlinarith
        · nlinarith
    · fin_cases i <;> simp only [flushFiller, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact base _ (by positivity) (by nlinarith)
      · have := apex (t + j * f + f) (by positivity) (by nlinarith)
        exact this
      · exact apex _ (by positivity) (by nlinarith)

theorem combo_dies {N : ℕ} (D : Dissection N) {i j : Fin N} (hij : i ≠ j) {k₁ k₂ : Fin 3}
    (hshare : (D.tile i).pts k₁ = (D.tile j).pts k₂) {ε a b : ℝ} (hε : 0 < ε) (ha : 0 < a)
    (hb : 0 < b)
    (h : ((D.tile j).pts (k₂ + 1) - (D.tile j).pts k₂)
          + ε • ((D.tile j).pts (k₂ + 2) - (D.tile j).pts k₂)
        = a • ((D.tile i).pts (k₁ + 1) - (D.tile i).pts k₁)
          + b • ((D.tile i).pts (k₁ + 2) - (D.tile i).pts k₁)) : False :=
  Erdos634.MarchOverlap.Dissection.wedge_disjoint_combo D hij hshare ha hb one_pos hε h
    (by rw [one_smul])

theorem combo_dies_pts {N : ℕ} (D : Dissection N) {i j : Fin N} (hij : i ≠ j) {k₁ k₂ : Fin 3}
    {v0 v1 X0 X1 Y0 Y1 E0 E1 E0' E1' : ℝ}
    (hv : (D.tile i).pts k₁ = mkPt v0 v1) (hv' : (D.tile j).pts k₂ = mkPt v0 v1)
    (hx : (D.tile i).pts (k₁ + 1) = mkPt X0 X1) (hy : (D.tile i).pts (k₁ + 2) = mkPt Y0 Y1)
    (he : (D.tile j).pts (k₂ + 1) = mkPt E0 E1) (he' : (D.tile j).pts (k₂ + 2) = mkPt E0' E1')
    {ε ε' a b : ℝ} (hε : 0 < ε) (hε' : 0 < ε') (ha : 0 < a) (hb : 0 < b)
    (h0 : ε * (E0 - v0) + ε' * (E0' - v0) = a * (X0 - v0) + b * (Y0 - v0))
    (h1 : ε * (E1 - v1) + ε' * (E1' - v1) = a * (X1 - v1) + b * (Y1 - v1)) : False := by
  refine Erdos634.MarchOverlap.Dissection.wedge_disjoint_combo D hij (hv.trans hv'.symm) ha hb hε hε'
    (v := ε • ((D.tile j).pts (k₂ + 1) - (D.tile j).pts k₂)
      + ε' • ((D.tile j).pts (k₂ + 2) - (D.tile j).pts k₂)) (plane_ext ?_ ?_) rfl
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, hv, hv', hx, hy, he,
      he', mkPt_zero]; exact h0
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, hv, hv', hx, hy, he,
      he', mkPt_one]; exact h1

theorem range_aTileBG (x₀ f : ℝ) (hf : 1 < f) :
    Set.range (aTileBG x₀ f hf).pts
      = {mkPt (x₀ + f) 0, mkPt x₀ 0, mkPt (x₀ + dBG f) (apexH f)} := by
  rw [range_pts_eq]; rfl

theorem range_aTileGB (x₀ f : ℝ) (hf : 1 < f) :
    Set.range (aTileGB x₀ f hf).pts
      = {mkPt x₀ 0, mkPt (x₀ + f) 0, mkPt (x₀ + dGB f) (apexH f)} := by
  rw [range_pts_eq]; rfl

theorem range_flushFiller (t f : ℝ) (hf : 1 < f) :
    Set.range (flushFiller t f hf).pts
      = {mkPt (t + f) 0, mkPt (t + f + dBG f) (apexH f), mkPt (t + dBG f) (apexH f)} := by
  rw [range_pts_eq]; rfl

theorem range_offsetFiller (t f : ℝ) (hf : 1 < f) :
    Set.range (offsetFiller t f hf).pts
      = {mkPt (t + f) 0, mkPt (t + f + (f ^ 2 - 1) / f ^ 2 * dBG f) ((f ^ 2 - 1) / f ^ 2 * apexH f),
         mkPt (t + f + f ^ 2 / (f ^ 2 - 1) * (dBG f - f)) (f ^ 2 / (f ^ 2 - 1) * apexH f)} := by
  rw [range_pts_eq]; rfl

theorem mkPt_ne_of_fst {a b c d : ℝ} (h : a ≠ c) : mkPt a b ≠ mkPt c d :=
  fun he => h (mkPt_inj he).1

theorem mkPt_ne_of_snd {a b c d : ℝ} (h : b ≠ d) : mkPt a b ≠ mkPt c d :=
  fun he => h (mkPt_inj he).2

theorem bg_data_right {T : Tri} {x₀ f : ℝ} (hf : 1 < f)
    (hr : Set.range T.pts = Set.range (aTileBG x₀ f hf).pts) {k : Fin 3}
    (hk : T.pts k = mkPt (x₀ + f) 0) :
    (T.pts (k + 1) = mkPt x₀ 0 ∧ T.pts (k + 2) = mkPt (x₀ + dBG f) (apexH f)) ∨
    (T.pts (k + 1) = mkPt (x₀ + dBG f) (apexH f) ∧ T.pts (k + 2) = mkPt x₀ 0) := by
  rw [range_aTileBG] at hr
  exact vertex_data_of_range hr hk

theorem bg_data_left {T : Tri} {x₀ f : ℝ} (hf : 1 < f)
    (hr : Set.range T.pts = Set.range (aTileBG x₀ f hf).pts) {k : Fin 3}
    (hk : T.pts k = mkPt x₀ 0) :
    (T.pts (k + 1) = mkPt (x₀ + f) 0 ∧ T.pts (k + 2) = mkPt (x₀ + dBG f) (apexH f)) ∨
    (T.pts (k + 1) = mkPt (x₀ + dBG f) (apexH f) ∧ T.pts (k + 2) = mkPt (x₀ + f) 0) := by
  rw [range_aTileBG, Set.insert_comm] at hr
  exact vertex_data_of_range hr hk

theorem gb_data_left {T : Tri} {x₀ f : ℝ} (hf : 1 < f)
    (hr : Set.range T.pts = Set.range (aTileGB x₀ f hf).pts) {k : Fin 3}
    (hk : T.pts k = mkPt x₀ 0) :
    (T.pts (k + 1) = mkPt (x₀ + f) 0 ∧ T.pts (k + 2) = mkPt (x₀ + dGB f) (apexH f)) ∨
    (T.pts (k + 1) = mkPt (x₀ + dGB f) (apexH f) ∧ T.pts (k + 2) = mkPt (x₀ + f) 0) := by
  rw [range_aTileGB] at hr
  exact vertex_data_of_range hr hk

theorem mem_range_of_eq {T : Tri} {P : Plane} {S : Set Plane} (hr : Set.range T.pts = S)
    (hP : P ∈ S) : ∃ k, T.pts k = P := by
  rw [← hr] at hP; exact hP

theorem gb_after_bg_dies {N : ℕ} (D : Dissection N) {f : ℝ} (hf : 1 < f) {i j : Fin N}
    (hij : i ≠ j) {x₀ : ℝ}
    (hA : Set.range (D.tile i).pts = Set.range (aTileBG (x₀ - f) f hf).pts)
    (hB : Set.range (D.tile j).pts = Set.range (aTileGB x₀ f hf).pts) : False := by
  have hf0 : (0:ℝ) < f := by linarith
  have hb1 : (0:ℝ) < f ^ 2 - 1 := by nlinarith
  have hsh : dBG f - dGB f = 2 * f - 1 / f := derived_run_shift f hf0.ne'
  obtain ⟨k₁, hk₁'⟩ := mem_range_of_eq hA (by rw [range_aTileBG]; left; rfl)
  obtain ⟨k₂, hk₂⟩ := mem_range_of_eq hB (by rw [range_aTileGB]; left; rfl)
  have hk₁ : (D.tile i).pts k₁ = mkPt x₀ 0 := by rw [hk₁']; congr 1; ring
  set a₀ : ℝ := 1 - 1 / f ^ 2 with ha₀
  have ha₀pos : 0 < a₀ := by
    rw [ha₀, sub_pos, div_lt_one (by positivity)]; nlinarith
  have hkey : a₀ * f = f - 1 / f := by rw [ha₀]; field_simp
  have hε : (0:ℝ) < 2 * f ^ 2 / (f ^ 2 - 1) := by positivity
  rcases bg_data_right hf hA hk₁' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  rcases gb_data_left hf hB hk₂ with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
  · 
    refine combo_dies_pts D hij hk₁ hk₂ h1 h2 h1' h2'
      (ε := 1) (ε' := 2 * f ^ 2 / (f ^ 2 - 1)) (a := 1) (b := 2 * f ^ 2 / (f ^ 2 - 1))
      one_pos hε one_pos hε ?_ ?_
    · unfold dBG dGB; field_simp; ring
    · ring
  · 
    refine combo_dies_pts D hij hk₁ hk₂ h1 h2 h1' h2'
      (ε := 1) (ε' := a₀ / 2) (a := a₀ / 2) (b := 1) one_pos (by positivity) (by positivity)
      one_pos ?_ ?_
    · rw [ha₀]; unfold dBG dGB; field_simp; ring
    · ring
  · 
    refine combo_dies_pts D hij hk₁ hk₂ h1 h2 h1' h2'
      (ε := 1) (ε' := 2 * f ^ 2 / (f ^ 2 - 1)) (a := 2 * f ^ 2 / (f ^ 2 - 1)) (b := 1)
      one_pos hε hε one_pos ?_ ?_
    · unfold dBG dGB; field_simp; ring
    · ring
  · refine combo_dies_pts D hij hk₁ hk₂ h1 h2 h1' h2'
      (ε := 1) (ε' := a₀ / 2) (a := 1) (b := a₀ / 2) one_pos (by positivity) one_pos
      (by positivity) ?_ ?_
    · rw [ha₀]; unfold dBG dGB; field_simp; ring
    · ring

theorem fin3_cover : ∀ k m n : Fin 3, k ≠ m → k ≠ n → m ≠ n → ∀ i, i = k ∨ i = m ∨ i = n := by
  decide

theorem fin3_third : ∀ k m : Fin 3, k ≠ m → ∃ n, n ≠ k ∧ n ≠ m := by decide

theorem fin3_succ : ∀ k m n : Fin 3, k ≠ m → k ≠ n → m ≠ n →
    (k + 1 = m ∧ k + 2 = n) ∨ (k + 1 = n ∧ k + 2 = m) := by decide

theorem third_not_on_line (T : Tri) {k m n : Fin 3} (hkm : k ≠ m) (hkn : k ≠ n) (hmn : m ≠ n)
    (hk : (T.pts k) 1 = 0) (hm : (T.pts m) 1 = 0) : (T.pts n) 1 ≠ 0 := by
  intro hn
  have hall : ∀ i : Fin 3, (T.pts i) 1 = 0 := by
    intro i
    rcases fin3_cover k m n hkm hkn hmn i with rfl | rfl | rfl <;> assumption
  apply T.det_ne_zero
  unfold Tri.det
  simp only [PiLp.sub_apply, hall]; ring

theorem dist_sq_pts (p q : Plane) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]

theorem dist_sq_pt_mkPt (p : Plane) (a b : ℝ) :
    dist p (mkPt a b) ^ 2 = (p 0 - a) ^ 2 + (p 1 - b) ^ 2 := by
  have : p = mkPt (p 0) (p 1) := plane_ext (by simp) (by simp)
  conv_lhs => rw [this]
  rw [dist_sq_mkPt]

theorem dist_mkPt_base (a b : ℝ) (h : 0 ≤ b) : dist (mkPt a 0) (mkPt (a + b) 0) = b := by
  refine dist_eq_of_sq_eq ?_ dist_nonneg h
  rw [dist_sq_mkPt]; ring

theorem model_dists {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hM : ModelData D f α β γ) :
    dist (D.model.pts 0) (D.model.pts 1) = f ^ 2 ∧ dist (D.model.pts 1) (D.model.pts 2) = f ∧
    dist (D.model.pts 2) (D.model.pts 0) = f ^ 2 - 1 := by
  have h0 := hM.hs0; have h1 := hM.hs1; have h2 := hM.hs2
  simp only [sideOpp] at h0 h1 h2
  refine ⟨?_, ?_, ?_⟩
  · simpa using h2
  · simpa using h0
  · simpa using h1

theorem sides_of_a_edge {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (hM : ModelData D f α β γ) (j : Fin N) {k m n : Fin 3} (hkm : k ≠ m) (hkn : k ≠ n)
    (hmn : m ≠ n) (hd : dist ((D.tile j).pts k) ((D.tile j).pts m) = f) :
    (dist ((D.tile j).pts n) ((D.tile j).pts k) = f ^ 2 ∧
      dist ((D.tile j).pts n) ((D.tile j).pts m) = f ^ 2 - 1) ∨
    (dist ((D.tile j).pts n) ((D.tile j).pts k) = f ^ 2 - 1 ∧
      dist ((D.tile j).pts n) ((D.tile j).pts m) = f ^ 2) := by
  obtain ⟨σ, hσ⟩ := (D.tiles_congruent j).dist_eq
  obtain ⟨m01, m12, m20⟩ := model_dists D hM
  have m10 : dist (D.model.pts 1) (D.model.pts 0) = f ^ 2 := by rw [dist_comm]; exact m01
  have m21 : dist (D.model.pts 2) (D.model.pts 1) = f := by rw [dist_comm]; exact m12
  have m02 : dist (D.model.pts 0) (D.model.pts 2) = f ^ 2 - 1 := by rw [dist_comm]; exact m20
  have hinj := σ.injective
  have hkm' : σ k ≠ σ m := fun h => hkm (hinj h)
  have hkn' : σ k ≠ σ n := fun h => hkn (hinj h)
  have hmn' : σ m ≠ σ n := fun h => hmn (hinj h)
  rw [hσ] at hd; rw [hσ, hσ]
  generalize σ k = sk at hd hkm' hkn' ⊢
  generalize σ m = sm at hd hkm' hmn' ⊢
  generalize σ n = sn at hkn' hmn' ⊢
  have hff : f ^ 2 ≠ f := by nlinarith
  have hff' : f ^ 2 - 1 ≠ f := by nlinarith
  fin_cases sk <;> fin_cases sm <;> fin_cases sn <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, m01, m12, m20, m10, m21, m02,
      dist_self] at hd hkm' hkn' hmn' ⊢ <;>
    first
    | exact absurd rfl hkm'
    | exact absurd rfl hkn'
    | exact absurd rfl hmn'
    | exact absurd hd hff
    | exact absurd hd hff'
    | simp

theorem a_letter_tile {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    {j : Fin N} {x₀ : ℝ} {k m : Fin 3} (hkm : k ≠ m)
    (hk : (D.tile j).pts k = mkPt x₀ 0) (hm : (D.tile j).pts m = mkPt (x₀ + f) 0) :
    Set.range (D.tile j).pts = Set.range (aTileBG x₀ f (by linarith)).pts ∨
    Set.range (D.tile j).pts = Set.range (aTileGB x₀ f (by linarith)).pts := by
  have hf1 : 1 < f := by linarith
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  obtain ⟨n, hnk, hnm⟩ := fin3_third k m hkm
  have hd : dist ((D.tile j).pts k) ((D.tile j).pts m) = f := by
    rw [hk, hm]; exact dist_mkPt_base _ _ (by linarith)
  have hX0 : 0 ≤ ((D.tile j).pts n) 1 := by
    have := pts_mem_target D.toDissection j n
    rw [htgt] at this
    exact target_height_nonneg one_pos hf1 _ this
  have hXne : ((D.tile j).pts n) 1 ≠ 0 :=
    third_not_on_line (D.tile j) hkm (Ne.symm hnk) (Ne.symm hnm) (by rw [hk]; simp)
      (by rw [hm]; simp)
  have hXpos : 0 < ((D.tile j).pts n) 1 := lt_of_le_of_ne hX0 (Ne.symm hXne)
  have hsq : ((D.tile j).pts n) 1 ^ 2 = h2 f → ((D.tile j).pts n) 1 = apexH f := by
    intro h
    exact (sq_eq_sq₀ hXpos.le (apexH_pos hf1).le).mp (by rw [h, apexH_sq hf1])
  have hcyc := fin3_succ k m n hkm (Ne.symm hnk) (Ne.symm hnm)
  rcases sides_of_a_edge D hf hM j hkm (Ne.symm hnk) (Ne.symm hnm) hd with ⟨hXk, hXm⟩ | ⟨hXk, hXm⟩
  · 
    have e1 : (((D.tile j).pts n) 0 - x₀) ^ 2 + ((D.tile j).pts n) 1 ^ 2 = (f ^ 2) ^ 2 := by
      have := congrArg (· ^ 2) hXk
      rw [hk, dist_sq_pt_mkPt] at this; simpa using this
    have e2 : (((D.tile j).pts n) 0 - x₀ - f) ^ 2 + ((D.tile j).pts n) 1 ^ 2 = (f ^ 2 - 1) ^ 2 := by
      have := congrArg (· ^ 2) hXm
      rw [hm, dist_sq_pt_mkPt] at this
      convert this using 2 <;> ring
    have hx := Erdos634.MarchRunStep.bg_abscissa _ _ f hf1 e1 e2
    have hy : ((D.tile j).pts n) 1 = apexH f := by
      apply hsq; have := bg_left f hf0; rw [hx] at e1; linarith
    have hX : (D.tile j).pts n = mkPt (x₀ + dBG f) (apexH f) :=
      plane_ext (by simp; linarith) (by simpa using hy)
    left
    rw [range_pts_eq_cyclic _ k, range_aTileBG]
    rcases hcyc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, hk, hm, hX] <;>
      (ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
  · 
    have e1 : (((D.tile j).pts n) 0 - x₀) ^ 2 + ((D.tile j).pts n) 1 ^ 2 = (f ^ 2 - 1) ^ 2 := by
      have := congrArg (· ^ 2) hXk
      rw [hk, dist_sq_pt_mkPt] at this; simpa using this
    have e2 : (((D.tile j).pts n) 0 - x₀ - f) ^ 2 + ((D.tile j).pts n) 1 ^ 2 = (f ^ 2) ^ 2 := by
      have := congrArg (· ^ 2) hXm
      rw [hm, dist_sq_pt_mkPt] at this
      convert this using 2 <;> ring
    have hx := Erdos634.MarchRunStep.gb_abscissa _ _ f hf1 e1 e2
    have hy : ((D.tile j).pts n) 1 = apexH f := by
      apply hsq; have := gb_left f hf0; rw [hx] at e1; linarith
    have hX : (D.tile j).pts n = mkPt (x₀ + dGB f) (apexH f) :=
      plane_ext (by simp; linarith) (by simpa using hy)
    right
    rw [range_pts_eq_cyclic _ k, range_aTileGB]
    rcases hcyc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, hk, hm, hX]
    all_goals (ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)

theorem a_letter_after_bg {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    {i j : Fin N} (hij : i ≠ j) {x₀ : ℝ}
    (hA : Set.range (D.tile i).pts = Set.range (aTileBG (x₀ - f) f (by linarith)).pts)
    {k m : Fin 3} (hkm : k ≠ m)
    (hk : (D.tile j).pts k = mkPt x₀ 0) (hm : (D.tile j).pts m = mkPt (x₀ + f) 0) :
    Set.range (D.tile j).pts = Set.range (aTileBG x₀ f (by linarith)).pts := by
  rcases a_letter_tile D hf htgt hM hkm hk hm with h | h
  · exact h
  · exact absurd h (fun h => gb_after_bg_dies D.toDissection (by linarith) hij hA h)

theorem dist_apex_left {f : ℝ} (hf : 1 < f) (x₀ : ℝ) :
    dist (mkPt x₀ 0) (mkPt (x₀ + dBG f) (apexH f)) = f ^ 2 := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  refine dist_eq_of_sq_eq ?_ dist_nonneg (by positivity)
  rw [dist_sq_mkPt, show (x₀ - (x₀ + dBG f)) ^ 2 = dBG f ^ 2 by ring,
    show (0 - apexH f) ^ 2 = apexH f ^ 2 by ring, apexH_sq hf]
  exact bg_left f hf0

theorem dist_apex_right {f : ℝ} (hf : 1 < f) (x₀ : ℝ) :
    dist (mkPt (x₀ + f) 0) (mkPt (x₀ + dBG f) (apexH f)) = f ^ 2 - 1 := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  refine dist_eq_of_sq_eq ?_ dist_nonneg (by nlinarith)
  rw [dist_sq_mkPt, show (x₀ + f - (x₀ + dBG f)) ^ 2 = (dBG f - f) ^ 2 by ring,
    show (0 - apexH f) ^ 2 = apexH f ^ 2 by ring, apexH_sq hf]
  exact bg_right f hf0

theorem bg_localAngle_right {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (hM : ModelData D f α β γ) {i : Fin N} {x₀ : ℝ}
    (hA : Set.range (D.tile i).pts = Set.range (aTileBG x₀ f (by linarith)).pts) :
    (D.tile i).localAngle (mkPt (x₀ + f) 0) = γ := by
  have hf1 : 1 < f := by linarith
  obtain ⟨k, hk⟩ := mem_range_of_eq hA (by rw [range_aTileBG]; left; rfl)
  rw [← hk]
  refine (localAngle_of_oppSide D hf hM.hs0 hM.hs1 hM.hs2 hM.hα' hM.hβ' hM.hγ' i k).2.2 ?_
  rcases bg_data_right hf1 hA hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact dist_apex_left hf1 x₀
  · rw [dist_comm]; exact dist_apex_left hf1 x₀

theorem bg_localAngle_left {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (hM : ModelData D f α β γ) {i : Fin N} {x₀ : ℝ}
    (hA : Set.range (D.tile i).pts = Set.range (aTileBG x₀ f (by linarith)).pts) :
    (D.tile i).localAngle (mkPt x₀ 0) = β := by
  have hf1 : 1 < f := by linarith
  obtain ⟨k, hk⟩ := mem_range_of_eq hA (by rw [range_aTileBG]; right; left; rfl)
  rw [← hk]
  refine (localAngle_of_oppSide D hf hM.hs0 hM.hs1 hM.hs2 hM.hα' hM.hβ' hM.hγ' i k).2.1 ?_
  rcases bg_data_left hf1 hA hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact dist_apex_right hf1 x₀
  · rw [dist_comm]; exact dist_apex_right hf1 x₀

theorem junction_alpha_tile {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    (hα : 0 < α) (hβpos : 0 < β) (hαβ : α ≠ β) (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {x₀ : ℝ} (hx0 : 0 < x₀) (hxL : x₀ < baseLen 1 f) {i j : Fin N}
    (hA : Set.range (D.tile i).pts = Set.range (aTileBG (x₀ - f) f (by linarith)).pts)
    (hB : Set.range (D.tile j).pts = Set.range (aTileBG x₀ f (by linarith)).pts) :
    ∃ l : Fin N, l ≠ i ∧ l ≠ j ∧ (D.tile l).localAngle (mkPt x₀ 0) = α ∧
      ∀ l', (D.tile l').localAngle (mkPt x₀ 0) = α → l' = l := by
  classical
  have hf1 : 1 < f := by linarith
  obtain ⟨hαβ', hαγ, hαπ, hα0, hβγ, hβπ, hβ0, hγπ, hγ0, hπ0⟩ := distinct_of_pos_ne hα hβpos hαβ hγdef hrel
  have hv : mkPt x₀ 0 ∈ frontier D.target.carrier := by
    rw [htgt]; exact base_point_mem_frontier hf1 hx0.le hxL.le
  have hnv : mkPt x₀ 0 ∉ Set.range D.target.pts := by
    rw [htgt]; exact base_point_not_vertex hf1 hx0 hxL
  have hiγ : (D.tile i).localAngle (mkPt x₀ 0) = γ := by
    have := bg_localAngle_right D hf hM hA
    rwa [show x₀ - f + f = x₀ by ring] at this
  have hjβ : (D.tile j).localAngle (mkPt x₀ 0) = β := bg_localAngle_left D hf hM hB
  have hγpos : 0 < ({m | (D.tile m).localAngle (mkPt x₀ 0) = γ} : Finset (Fin N)).card :=
    Finset.card_pos.mpr ⟨i, by simp [hiγ]⟩
  rcases Erdos634.Geometry.Dissection.congruentDissection_boundary_figure_cases D α β γ hαβ' hαγ
      hαπ hα0 hβγ hβπ hβ0 hγπ hγ0 hπ0 hγdef hrel hirr hM.hα' hM.hβ' hM.hγ' hv hnv with
    ⟨_, _, _, hG⟩ | ⟨_, _, hG⟩ | ⟨hAc, _, _⟩
  · omega
  · omega
  · obtain ⟨l, hl⟩ := Finset.card_eq_one.mp hAc
    have hlmem : l ∈ ({m | (D.tile m).localAngle (mkPt x₀ 0) = α} : Finset (Fin N)) := by
      rw [hl]; exact Finset.mem_singleton_self l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hlmem
    refine ⟨l, ?_, ?_, hlmem, ?_⟩
    · rintro rfl; rw [hlmem] at hiγ; exact hαγ hiγ
    · rintro rfl; rw [hlmem] at hjβ; exact hαβ' hjβ
    · intro l' hl'
      have : l' ∈ ({m | (D.tile m).localAngle (mkPt x₀ 0) = α} : Finset (Fin N)) := by
        simp [hl']
      rw [hl] at this; exact Finset.mem_singleton.mp this

theorem alpha_corner_data {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (hM : ModelData D f α β γ) (hα : 0 < α) (hβpos : 0 < β) (hαβ : α ≠ β) (hγdef : γ = 2 * α + β)
    (hrel : 3 * α + 2 * β = Real.pi) {l : Fin N} {v : Plane}
    (hl : (D.tile l).localAngle v = α) :
    ∃ k : Fin 3, (D.tile l).pts k = v ∧
      dist ((D.tile l).pts (k + 1)) ((D.tile l).pts (k + 2)) = f ∧
      ((dist ((D.tile l).pts k) ((D.tile l).pts (k + 1)) = f ^ 2 ∧
        dist ((D.tile l).pts k) ((D.tile l).pts (k + 2)) = f ^ 2 - 1) ∨
       (dist ((D.tile l).pts k) ((D.tile l).pts (k + 1)) = f ^ 2 - 1 ∧
        dist ((D.tile l).pts k) ((D.tile l).pts (k + 2)) = f ^ 2)) := by
  have hπ := Real.pi_pos
  have hαπ : α < Real.pi := by nlinarith
  rcases Erdos634.PinPlumbing.localAngle_cases (D.tile l) v with ⟨k, hk, hang⟩ | h | h | h
  · rw [hang] at hl
    
    obtain ⟨k', hk'ang, hk'd⟩ :=
      Erdos634.CornerBaseEdgesReal.congruent_opposite_side (D.tiles_congruent l).symm k
    rw [hl] at hk'ang
    have hk'0 : k' = 0 := by
      by_contra hne
      have hαγ : α ≠ γ := by rw [hγdef]; intro h; linarith
      fin_cases k'
      · exact hne rfl
      · exact hαβ (hk'ang.trans hM.hβ')
      · exact hαγ (hk'ang.trans hM.hγ')
    subst hk'0
    have hopp : dist ((D.tile l).pts (k + 1)) ((D.tile l).pts (k + 2)) = f := by
      rw [← hk'd]; exact (model_dists D hM).2.1
    refine ⟨k, hk.symm, hopp, ?_⟩
    have hne1 : k + 1 ≠ k + 2 := by
      have : ∀ k : Fin 3, k + 1 ≠ k + 2 := by decide
      exact this k
    have hne2 : k + 1 ≠ k := by
      have : ∀ k : Fin 3, k + 1 ≠ k := by decide
      exact this k
    have hne3 : k + 2 ≠ k := by
      have : ∀ k : Fin 3, k + 2 ≠ k := by decide
      exact this k
    rcases sides_of_a_edge D hf hM l hne1 hne2 hne3 hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨h1, h2⟩
    · right; exact ⟨h1, h2⟩
  · rw [h] at hl; linarith
  · rw [h] at hl; linarith
  · rw [h] at hl; linarith

theorem cross_edges_ne_zero (T : Tri) (k : Fin 3) :
    ((T.pts (k + 1)) 0 - (T.pts k) 0) * ((T.pts (k + 2)) 1 - (T.pts k) 1)
      - ((T.pts (k + 1)) 1 - (T.pts k) 1) * ((T.pts (k + 2)) 0 - (T.pts k) 0) ≠ 0 := by
  have := T.det_ne_zero
  rw [← T.det_cyclic k] at this
  simpa [cross] using this

theorem push_eps {δ m : ℝ} (hδ : 0 < δ) :
    0 < δ / (2 * (|m| + 1)) ∧ δ / (2 * (|m| + 1)) * m < δ := by
  have hm : 0 < |m| + 1 := by positivity
  refine ⟨by positivity, ?_⟩
  have h1 : δ / (2 * (|m| + 1)) * m ≤ δ / (2 * (|m| + 1)) * |m| :=
    mul_le_mul_of_nonneg_left (le_abs_self m) (by positivity)
  have h2 : δ / (2 * (|m| + 1)) * |m| < δ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [abs_nonneg m]
  linarith

theorem edge_in_wedge {N : ℕ} (D : CongruentDissection N) {f : ℝ} (hf : 2 ≤ f)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith))
    {x₀ : ℝ} {i j l : Fin N} (hli : l ≠ i) (hlj : l ≠ j)
    (hA : Set.range (D.tile i).pts = Set.range (aTileBG (x₀ - f) f (by linarith)).pts)
    (hB : Set.range (D.tile j).pts = Set.range (aTileBG x₀ f (by linarith)).pts)
    {k : Fin 3} (hk : (D.tile l).pts k = mkPt x₀ 0) {E E' : Plane}
    (hEE' : ((D.tile l).pts (k + 1) = E ∧ (D.tile l).pts (k + 2) = E') ∨
            ((D.tile l).pts (k + 1) = E' ∧ (D.tile l).pts (k + 2) = E)) :
    (dBG f - f) * (E 1) ≤ apexH f * (E 0 - x₀) ∧ apexH f * (E 0 - x₀) ≤ dBG f * (E 1) := by
  have hf1 : 1 < f := by linarith
  have hf0 : (0:ℝ) < f := by linarith
  have hh := apexH_pos hf1
  set p := dBG f - f with hp
  set q := dBG f with hq
  set h := apexH f with hh'
  have hpq : q - p = f := by rw [hp]; ring
  
  have hE1 : 0 ≤ E 1 := by
    have h1 := pts_mem_target D.toDissection l (k + 1)
    have h2 := pts_mem_target D.toDissection l (k + 2)
    rw [htgt] at h1 h2
    rcases hEE' with ⟨h, -⟩ | ⟨-, h⟩
    · rw [h] at h1; exact target_height_nonneg one_pos hf1 _ h1
    · rw [h] at h2; exact target_height_nonneg one_pos hf1 _ h2
  have hE1' : 0 ≤ E' 1 := by
    have h1 := pts_mem_target D.toDissection l (k + 1)
    have h2 := pts_mem_target D.toDissection l (k + 2)
    rw [htgt] at h1 h2
    rcases hEE' with ⟨-, h⟩ | ⟨h, -⟩
    · rw [h] at h2; exact target_height_nonneg one_pos hf1 _ h2
    · rw [h] at h1; exact target_height_nonneg one_pos hf1 _ h1
  
  have hcross : (E 0 - x₀) * (E' 1) - (E 1) * (E' 0 - x₀) ≠ 0 := by
    have := cross_edges_ne_zero (D.tile l) k
    rw [hk] at this
    simp only [mkPt_zero, mkPt_one, sub_zero] at this
    rcases hEE' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at this; exact this
    · rw [h1, h2] at this; intro hc; apply this; linear_combination -hc
  
  obtain ⟨kA, hkA'⟩ := mem_range_of_eq hA (by rw [range_aTileBG]; left; rfl)
  have hkA : (D.tile i).pts kA = mkPt x₀ 0 := by rw [hkA']; congr 1; ring
  obtain ⟨kB, hkB⟩ := mem_range_of_eq hB (by rw [range_aTileBG]; right; left; rfl)
  have hEpt : E = mkPt (E 0) (E 1) := plane_ext (by simp) (by simp)
  have hEpt' : E' = mkPt (E' 0) (E' 1) := plane_ext (by simp) (by simp)
  
  have hw : ∀ ε : ℝ, 0 < ε → 0 < E 1 + ε * E' 1 := by
    intro ε hε
    rcases lt_or_eq_of_le hE1 with h1 | h1
    · positivity
    · rcases lt_or_eq_of_le hE1' with h2 | h2
      · rw [← h1]; simp; positivity
      · exfalso; apply hcross; rw [← h1, ← h2]; ring
  constructor
  · 
    by_contra hlt
    have hlt := not_le.mp hlt
    set δ := p * E 1 - h * (E 0 - x₀) with hδ
    have hδpos : 0 < δ := by rw [hδ]; linarith
    obtain ⟨hε, hεm⟩ := push_eps (m := h * (E' 0 - x₀) - p * E' 1) hδpos
    set ε := δ / (2 * (|h * (E' 0 - x₀) - p * E' 1| + 1)) with hεdef
    have hwpos := hw ε hε
    
    have hb : 0 < (E 1 + ε * E' 1) / h := by positivity
    have ha : 0 < (p * (E 1 + ε * E' 1) - h * (E 0 - x₀ + ε * (E' 0 - x₀))) / (f * h) := by
      apply div_pos _ (by positivity)
      nlinarith
    rcases bg_data_right hf1 hA hkA' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hEE' with ⟨hE, hE'⟩ | ⟨hE, hE'⟩
    · refine combo_dies_pts D.toDissection (Ne.symm hli) hkA hk h1 h2 (hE.trans hEpt) (hE'.trans hEpt')
        (ε := 1) (ε' := ε) one_pos hε ha hb ?_ ?_
      · rw [hp]; field_simp; ring
      · field_simp; ring
    · refine combo_dies_pts D.toDissection (Ne.symm hli) hkA hk h1 h2 (hE.trans hEpt') (hE'.trans hEpt)
        (ε := ε) (ε' := 1) hε one_pos ha hb ?_ ?_
      · rw [hp]; field_simp; ring
      · field_simp; ring
    · refine combo_dies_pts D.toDissection (Ne.symm hli) hkA hk h1 h2 (hE.trans hEpt) (hE'.trans hEpt')
        (ε := 1) (ε' := ε) one_pos hε hb ha ?_ ?_
      · rw [hp]; field_simp; ring
      · field_simp; ring
    · refine combo_dies_pts D.toDissection (Ne.symm hli) hkA hk h1 h2 (hE.trans hEpt') (hE'.trans hEpt)
        (ε := ε) (ε' := 1) hε one_pos hb ha ?_ ?_
      · rw [hp]; field_simp; ring
      · field_simp; ring
  · 
    by_contra hlt
    have hlt := not_le.mp hlt
    set δ := h * (E 0 - x₀) - q * E 1 with hδ
    have hδpos : 0 < δ := by rw [hδ]; linarith
    obtain ⟨hε, hεm⟩ := push_eps (m := q * E' 1 - h * (E' 0 - x₀)) hδpos
    set ε := δ / (2 * (|q * E' 1 - h * (E' 0 - x₀)| + 1)) with hεdef
    have hwpos := hw ε hε
    
    have hb : 0 < (E 1 + ε * E' 1) / h := by positivity
    have ha : 0 < (h * (E 0 - x₀ + ε * (E' 0 - x₀)) - q * (E 1 + ε * E' 1)) / (f * h) := by
      apply div_pos _ (by positivity)
      nlinarith
    rcases bg_data_left hf1 hB hkB with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hEE' with ⟨hE, hE'⟩ | ⟨hE, hE'⟩
    · refine combo_dies_pts D.toDissection (Ne.symm hlj) hkB hk h1 h2 (hE.trans hEpt) (hE'.trans hEpt')
        (ε := 1) (ε' := ε) one_pos hε ha hb ?_ ?_
      · field_simp; ring
      · field_simp; ring
    · refine combo_dies_pts D.toDissection (Ne.symm hlj) hkB hk h1 h2 (hE.trans hEpt') (hE'.trans hEpt)
        (ε := ε) (ε' := 1) hε one_pos ha hb ?_ ?_
      · field_simp; ring
      · field_simp; ring
    · refine combo_dies_pts D.toDissection (Ne.symm hlj) hkB hk h1 h2 (hE.trans hEpt) (hE'.trans hEpt')
        (ε := 1) (ε' := ε) one_pos hε hb ha ?_ ?_
      · field_simp; ring
      · field_simp; ring
    · refine combo_dies_pts D.toDissection (Ne.symm hlj) hkB hk h1 h2 (hE.trans hEpt') (hE'.trans hEpt)
        (ε := ε) (ε' := 1) hε one_pos hb ha ?_ ?_
      · field_simp; ring
      · field_simp; ring

theorem gram_extremal {B C κ a₁ b₁ a₂ b₂ : ℝ} (hB : 0 < B) (hC : 0 < C) (hκ : 0 < κ)
    (hdet : 0 < B * C - κ ^ 2)
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (G1 : a₁ ^ 2 * B + 2 * a₁ * b₁ * κ + b₁ ^ 2 * C = B)
    (G2 : a₂ ^ 2 * B + 2 * a₂ * b₂ * κ + b₂ ^ 2 * C = C)
    (G3 : a₁ * a₂ * B + (a₁ * b₂ + a₂ * b₁) * κ + b₁ * b₂ * C = κ) :
    (a₁ = 1 ∧ b₁ = 0 ∧ a₂ = 0 ∧ b₂ = 1) ∨
    (a₁ = 0 ∧ b₂ = 0 ∧ b₁ ^ 2 * C = B ∧ a₂ ^ 2 * B = C) := by
  have hgram : (a₁ * b₂ - a₂ * b₁) ^ 2 * (B * C - κ ^ 2) = 1 * (B * C - κ ^ 2) := by
    have e : (a₁ ^ 2 * B + 2 * a₁ * b₁ * κ + b₁ ^ 2 * C) * (a₂ ^ 2 * B + 2 * a₂ * b₂ * κ + b₂ ^ 2 * C)
        - (a₁ * a₂ * B + (a₁ * b₂ + a₂ * b₁) * κ + b₁ * b₂ * C) ^ 2
        = (a₁ * b₂ - a₂ * b₁) ^ 2 * (B * C - κ ^ 2) := by ring
    rw [G1, G2, G3] at e; linarith
  have hd2 : (a₁ * b₂ - a₂ * b₁) ^ 2 = 1 := mul_right_cancel₀ hdet.ne' hgram
  have hfac : (a₁ * b₂ - a₂ * b₁ - 1) * (a₁ * b₂ - a₂ * b₁ + 1) = 0 := by linear_combination hd2
  rcases mul_eq_zero.mp hfac with h | h
  · 
    have Gd : a₁ * b₂ - a₂ * b₁ = 1 := by linarith
    have hsum : a₂ * B + b₁ * C = 0 := by
      linear_combination b₂ * G3 - (b₂ * κ + a₂ * B) * Gd - b₁ * G2
    have ha₂0 : a₂ = 0 := by nlinarith [mul_nonneg ha₂ hB.le, mul_nonneg hb₁ hC.le]
    have hb₁0 : b₁ = 0 := by nlinarith [mul_nonneg ha₂ hB.le, mul_nonneg hb₁ hC.le]
    subst ha₂0; subst hb₁0
    have h1 : a₁ ^ 2 = 1 := by
      have : (a₁ ^ 2 - 1) * B = 0 := by linear_combination G1
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hB.ne'
    have h2 : b₂ ^ 2 = 1 := by
      have : (b₂ ^ 2 - 1) * C = 0 := by linear_combination G2
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hC.ne'
    left
    refine ⟨?_, rfl, rfl, ?_⟩
    · exact (sq_eq_sq₀ ha₁ zero_le_one).mp (by rw [h1]; norm_num)
    · exact (sq_eq_sq₀ hb₂ zero_le_one).mp (by rw [h2]; norm_num)
  · 
    have Gd : a₁ * b₂ - a₂ * b₁ = -1 := by linarith
    have h1 : b₁ * C = a₂ * B - 2 * a₁ * κ := by
      linear_combination a₂ * G1 - a₁ * G3 + (a₁ * κ + b₁ * C) * Gd
    have h2 : a₂ * B = b₁ * C - 2 * b₂ * κ := by
      linear_combination b₁ * G2 - b₂ * G3 + (b₂ * κ + a₂ * B) * Gd
    have hsum : 2 * κ * (a₁ + b₂) = 0 := by linear_combination h1 + h2
    have hab : a₁ + b₂ = 0 := by
      rcases mul_eq_zero.mp hsum with h | h
      · linarith
      · exact h
    have ha₁0 : a₁ = 0 := by linarith
    have hb₂0 : b₂ = 0 := by linarith
    subst ha₁0; subst hb₂0
    right
    refine ⟨rfl, rfl, by linear_combination G1, by linear_combination G2⟩

theorem wedge_extremal_coords {f : ℝ} (hf : 1 < f) {u w u' w' : ℝ}
    (hw1 : (dBG f - f) * w ≤ apexH f * u) (hw2 : apexH f * u ≤ dBG f * w)
    (hw1' : (dBG f - f) * w' ≤ apexH f * u') (hw2' : apexH f * u' ≤ dBG f * w')
    (hb : u ^ 2 + w ^ 2 = (f ^ 2 - 1) ^ 2) (hc : u' ^ 2 + w' ^ 2 = (f ^ 2) ^ 2)
    (ha : (u - u') ^ 2 + (w - w') ^ 2 = f ^ 2) :
    (u = dBG f - f ∧ w = apexH f ∧ u' = dBG f ∧ w' = apexH f) ∨
    (u = (f ^ 2 - 1) / f ^ 2 * dBG f ∧ w = (f ^ 2 - 1) / f ^ 2 * apexH f ∧
     u' = f ^ 2 / (f ^ 2 - 1) * (dBG f - f) ∧ w' = f ^ 2 / (f ^ 2 - 1) * apexH f) := by
  have hf0 : (0:ℝ) < f := by linarith
  have hfne : f ≠ 0 := hf0.ne'
  have hb1 : (0:ℝ) < f ^ 2 - 1 := by nlinarith
  obtain ⟨p, hp⟩ : ∃ p, p = dBG f - f := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = dBG f := ⟨_, rfl⟩
  obtain ⟨h, hhdef⟩ : ∃ h, h = apexH f := ⟨_, rfl⟩
  have hppos : 0 < p := by rw [hp]; linarith [dBG_gt_f hf]
  have hqpos : 0 < q := by rw [hq]; exact dBG_pos hf
  have hh : 0 < h := by rw [hhdef]; exact apexH_pos hf
  have hqp : q - p = f := by rw [hp, hq]; ring
  have hB : p ^ 2 + h ^ 2 = (f ^ 2 - 1) ^ 2 := by
    rw [hhdef, apexH_sq hf, hp]; exact bg_right f hfne
  have hC : q ^ 2 + h ^ 2 = (f ^ 2) ^ 2 := by
    rw [hhdef, apexH_sq hf, hq]; exact bg_left f hfne
  rw [← hp] at hw1 hw1' ⊢
  rw [← hq] at hw2 hw2' ⊢
  rw [← hhdef] at hw1 hw2 hw1' hw2' ⊢
  
  obtain ⟨a₁, ha₁⟩ : ∃ a, a = (q * w - h * u) / (h * f) := ⟨_, rfl⟩
  obtain ⟨b₁, hb₁⟩ : ∃ b, b = (h * u - p * w) / (h * f) := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a, a = (q * w' - h * u') / (h * f) := ⟨_, rfl⟩
  obtain ⟨b₂, hb₂⟩ : ∃ b, b = (h * u' - p * w') / (h * f) := ⟨_, rfl⟩
  have ha₁0 : 0 ≤ a₁ := by rw [ha₁]; exact div_nonneg (by linarith) (by positivity)
  have hb₁0 : 0 ≤ b₁ := by rw [hb₁]; exact div_nonneg (by linarith) (by positivity)
  have ha₂0 : 0 ≤ a₂ := by rw [ha₂]; exact div_nonneg (by linarith) (by positivity)
  have hb₂0 : 0 ≤ b₂ := by rw [hb₂]; exact div_nonneg (by linarith) (by positivity)
  have hhf : h * f ≠ 0 := by positivity
  have eu : u = a₁ * p + b₁ * q := by
    rw [ha₁, hb₁]; field_simp; rw [← hqp]; ring
  have ew : w = (a₁ + b₁) * h := by
    rw [ha₁, hb₁]; field_simp; rw [← hqp]; ring
  have eu' : u' = a₂ * p + b₂ * q := by
    rw [ha₂, hb₂]; field_simp; rw [← hqp]; ring
  have ew' : w' = (a₂ + b₂) * h := by
    rw [ha₂, hb₂]; field_simp; rw [← hqp]; ring
  
  have hκ : p * q + h ^ 2 = ((f ^ 2 - 1) ^ 2 + (f ^ 2) ^ 2 - f ^ 2) / 2 := by
    rw [← hB, ← hC, ← hqp]; ring
  have hκpos : 0 < p * q + h ^ 2 := by positivity
  have hdet : 0 < (p ^ 2 + h ^ 2) * (q ^ 2 + h ^ 2) - (p * q + h ^ 2) ^ 2 := by
    have : (p ^ 2 + h ^ 2) * (q ^ 2 + h ^ 2) - (p * q + h ^ 2) ^ 2 = h ^ 2 * (q - p) ^ 2 := by ring
    rw [this, hqp]; positivity
  
  have hb' := hb; rw [eu, ew] at hb'
  have hc' := hc; rw [eu', ew'] at hc'
  have hinner : u * u' + w * w' = ((f ^ 2 - 1) ^ 2 + (f ^ 2) ^ 2 - f ^ 2) / 2 := by
    linear_combination (1/2 : ℝ) * hb + (1/2 : ℝ) * hc - (1/2 : ℝ) * ha
  rw [eu, ew, eu', ew'] at hinner
  have G1 : a₁ ^ 2 * (p ^ 2 + h ^ 2) + 2 * a₁ * b₁ * (p * q + h ^ 2) + b₁ ^ 2 * (q ^ 2 + h ^ 2)
      = p ^ 2 + h ^ 2 := by
    have key : a₁ ^ 2 * (p ^ 2 + h ^ 2) + 2 * a₁ * b₁ * (p * q + h ^ 2) + b₁ ^ 2 * (q ^ 2 + h ^ 2)
        = (a₁ * p + b₁ * q) ^ 2 + ((a₁ + b₁) * h) ^ 2 := by ring
    rw [key, hb']; exact hB.symm
  have G2 : a₂ ^ 2 * (p ^ 2 + h ^ 2) + 2 * a₂ * b₂ * (p * q + h ^ 2) + b₂ ^ 2 * (q ^ 2 + h ^ 2)
      = q ^ 2 + h ^ 2 := by
    have key : a₂ ^ 2 * (p ^ 2 + h ^ 2) + 2 * a₂ * b₂ * (p * q + h ^ 2) + b₂ ^ 2 * (q ^ 2 + h ^ 2)
        = (a₂ * p + b₂ * q) ^ 2 + ((a₂ + b₂) * h) ^ 2 := by ring
    rw [key, hc']; exact hC.symm
  have G3 : a₁ * a₂ * (p ^ 2 + h ^ 2) + (a₁ * b₂ + a₂ * b₁) * (p * q + h ^ 2)
      + b₁ * b₂ * (q ^ 2 + h ^ 2) = p * q + h ^ 2 := by
    have key : a₁ * a₂ * (p ^ 2 + h ^ 2) + (a₁ * b₂ + a₂ * b₁) * (p * q + h ^ 2)
        + b₁ * b₂ * (q ^ 2 + h ^ 2)
        = (a₁ * p + b₁ * q) * (a₂ * p + b₂ * q) + (a₁ + b₁) * h * ((a₂ + b₂) * h) := by ring
    rw [key, hinner]; exact hκ.symm
  rcases gram_extremal (by positivity) (by positivity) hκpos hdet ha₁0 hb₁0 ha₂0 hb₂0 G1 G2 G3 with
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  · left
    rw [eu, ew, eu', ew', h1, h2, h3, h4]
    refine ⟨by ring, by ring, by ring, by ring⟩
  · right
    have hb₁v : b₁ = (f ^ 2 - 1) / f ^ 2 := by
      have hsq : b₁ ^ 2 = ((f ^ 2 - 1) / f ^ 2) ^ 2 := by
        rw [hB, hC] at h3; field_simp; linear_combination h3
      exact (sq_eq_sq₀ hb₁0 (by positivity)).mp hsq
    have ha₂v : a₂ = f ^ 2 / (f ^ 2 - 1) := by
      have hsq : a₂ ^ 2 = (f ^ 2 / (f ^ 2 - 1)) ^ 2 := by
        rw [hB, hC] at h4; field_simp; linear_combination h4
      exact (sq_eq_sq₀ ha₂0 (by positivity)).mp hsq
    rw [eu, ew, eu', ew', h1, h2, hb₁v, ha₂v]
    refine ⟨by ring, by ring, by ring, by ring⟩

theorem alpha_tile_is_filler {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    (hα : 0 < α) (hβpos : 0 < β) (hαβ : α ≠ β) (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    {x₀ : ℝ} {i j l : Fin N} (hli : l ≠ i) (hlj : l ≠ j)
    (hA : Set.range (D.tile i).pts = Set.range (aTileBG (x₀ - f) f (by linarith)).pts)
    (hB : Set.range (D.tile j).pts = Set.range (aTileBG x₀ f (by linarith)).pts)
    (hl : (D.tile l).localAngle (mkPt x₀ 0) = α) :
    Set.range (D.tile l).pts = Set.range (flushFiller (x₀ - f) f (by linarith)).pts ∨
    Set.range (D.tile l).pts = Set.range (offsetFiller (x₀ - f) f (by linarith)).pts := by
  have hf1 : 1 < f := by linarith
  obtain ⟨k, hk, hopp, hsides⟩ := alpha_corner_data D hf hM hα hβpos hαβ hγdef hrel hl
  have hw1 := edge_in_wedge D hf htgt hli hlj hA hB hk
    (E := (D.tile l).pts (k + 1)) (E' := (D.tile l).pts (k + 2)) (Or.inl ⟨rfl, rfl⟩)
  have hw2 := edge_in_wedge D hf htgt hli hlj hA hB hk
    (E := (D.tile l).pts (k + 2)) (E' := (D.tile l).pts (k + 1)) (Or.inr ⟨rfl, rfl⟩)
  set E := (D.tile l).pts (k + 1) with hE
  set E' := (D.tile l).pts (k + 2) with hE'
  have hEpt : E = mkPt (E 0) (E 1) := plane_ext (by simp) (by simp)
  have hEpt' : E' = mkPt (E' 0) (E' 1) := plane_ext (by simp) (by simp)
  
  have hd1 : dist ((D.tile l).pts k) E ^ 2 = (E 0 - x₀) ^ 2 + E 1 ^ 2 := by
    rw [dist_comm, hk, dist_sq_pt_mkPt]; ring
  have hd2 : dist ((D.tile l).pts k) E' ^ 2 = (E' 0 - x₀) ^ 2 + E' 1 ^ 2 := by
    rw [dist_comm, hk, dist_sq_pt_mkPt]; ring
  have hd12 : dist E E' ^ 2 = ((E 0 - x₀) - (E' 0 - x₀)) ^ 2 + (E 1 - E' 1) ^ 2 := by
    rw [dist_sq_pts]; ring
  have hopp2 : ((E 0 - x₀) - (E' 0 - x₀)) ^ 2 + (E 1 - E' 1) ^ 2 = f ^ 2 := by
    rw [← hd12, hopp]
  have hrange : Set.range (D.tile l).pts = {mkPt x₀ 0, E, E'} := by
    rw [range_pts_eq_cyclic _ k, hk]
  rcases hsides with ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
  · 
    have hb' : (E' 0 - x₀) ^ 2 + E' 1 ^ 2 = (f ^ 2 - 1) ^ 2 := by rw [← hd2, hs2]
    have hc' : (E 0 - x₀) ^ 2 + E 1 ^ 2 = (f ^ 2) ^ 2 := by rw [← hd1, hs1]
    have ha' : ((E' 0 - x₀) - (E 0 - x₀)) ^ 2 + (E' 1 - E 1) ^ 2 = f ^ 2 := by
      rw [← hopp2]; ring
    rcases wedge_extremal_coords hf1 hw2.1 hw2.2 hw1.1 hw1.2 hb' hc' ha' with
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · left
      rw [hrange, range_flushFiller, hEpt, hEpt', h2, h4,
        show E 0 = x₀ - f + f + dBG f by linarith, show E' 0 = x₀ - f + dBG f by linarith,
        show x₀ - f + f = x₀ by ring]
    · right
      rw [hrange, range_offsetFiller, hEpt, hEpt', h2, h4,
        show E 0 = x₀ - f + f + f ^ 2 / (f ^ 2 - 1) * (dBG f - f) by linarith,
        show E' 0 = x₀ - f + f + (f ^ 2 - 1) / f ^ 2 * dBG f by linarith,
        show x₀ - f + f = x₀ by ring]
      ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  · 
    have hb' : (E 0 - x₀) ^ 2 + E 1 ^ 2 = (f ^ 2 - 1) ^ 2 := by rw [← hd1, hs1]
    have hc' : (E' 0 - x₀) ^ 2 + E' 1 ^ 2 = (f ^ 2) ^ 2 := by rw [← hd2, hs2]
    rcases wedge_extremal_coords hf1 hw1.1 hw1.2 hw2.1 hw2.2 hb' hc' hopp2 with
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · left
      rw [hrange, range_flushFiller, hEpt, hEpt', h2, h4,
        show E 0 = x₀ - f + dBG f by linarith, show E' 0 = x₀ - f + f + dBG f by linarith,
        show x₀ - f + f = x₀ by ring]
      ext p; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    · right
      rw [hrange, range_offsetFiller, hEpt, hEpt', h2, h4,
        show E 0 = x₀ - f + f + (f ^ 2 - 1) / f ^ 2 * dBG f by linarith,
        show E' 0 = x₀ - f + f + f ^ 2 / (f ^ 2 - 1) * (dBG f - f) by linarith,
        show x₀ - f + f = x₀ by ring]

theorem ne_of_vertex {N : ℕ} (D : Dissection N) {i j : Fin N} {S : Set Plane}
    (hi : Set.range (D.tile i).pts = S) {k : Fin 3} {P : Plane} (hk : (D.tile j).pts k = P)
    (hP : P ∉ S) : i ≠ j := by
  rintro rfl
  exact hP (hi ▸ hk ▸ ⟨k, rfl⟩)

theorem next_letter_ne {N : ℕ} (D : Dissection N) {f : ℝ} (hf : 1 < f) {i j : Fin N} {t : ℝ}
    (hA : Set.range (D.tile i).pts = Set.range (aTileBG t f hf).pts) {m : Fin 3}
    (hm : (D.tile j).pts m = mkPt (t + f + f) 0) : i ≠ j := by
  refine ne_of_vertex D hA hm ?_
  rw [range_aTileBG]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  have hpos := apexH_pos hf
  refine ⟨mkPt_ne_of_fst (by linarith), mkPt_ne_of_fst (by linarith), mkPt_ne_of_snd hpos.ne⟩

theorem junction_step {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    (hα : 0 < α) (hβpos : 0 < β) (hαβ : α ≠ β) (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {t : ℝ} (ht : 0 < t) (htL : t + 2 * f ≤ baseLen 1 f) {i j : Fin N}
    (hA : Set.range (D.tile i).pts = Set.range (aTileBG t f (by linarith)).pts)
    {k m : Fin 3} (hkm : k ≠ m)
    (hk : (D.tile j).pts k = mkPt (t + f) 0) (hm : (D.tile j).pts m = mkPt (t + f + f) 0) :
    Set.range (D.tile j).pts = Set.range (aTileBG (t + f) f (by linarith)).pts ∧
    ∃ l : Fin N, l ≠ i ∧ l ≠ j ∧ (D.tile l).localAngle (mkPt (t + f) 0) = α ∧
      (∀ l', (D.tile l').localAngle (mkPt (t + f) 0) = α → l' = l) ∧
      (Set.range (D.tile l).pts = Set.range (flushFiller t f (by linarith)).pts ∨
       Set.range (D.tile l).pts = Set.range (offsetFiller t f (by linarith)).pts) := by
  have hf1 : 1 < f := by linarith
  have hij : i ≠ j := next_letter_ne D.toDissection hf1 hA hm
  have hA' : Set.range (D.tile i).pts = Set.range (aTileBG (t + f - f) f hf1).pts := by
    rw [show t + f - f = t by ring]; exact hA
  have hB : Set.range (D.tile j).pts = Set.range (aTileBG (t + f) f hf1).pts :=
    a_letter_after_bg D hf htgt hM hij hA' hkm hk hm
  refine ⟨hB, ?_⟩
  obtain ⟨l, hli, hlj, hl, huniq⟩ := junction_alpha_tile D hf htgt hM hα hβpos hαβ hγdef hrel hirr
    (by linarith) (by linarith) hA' hB
  refine ⟨l, hli, hlj, hl, huniq, ?_⟩
  have := alpha_tile_is_filler D hf htgt hM hα hβpos hαβ hγdef hrel hli hlj hA' hB hl
  rwa [show t + f - f = t by ring] at this

def LaysARun {N : ℕ} (D : CongruentDissection N) (f t : ℝ) (n : ℕ) : Prop :=
  ∀ j, j < n → ∃ (i : Fin N) (k m : Fin 3), k ≠ m ∧
    (D.tile i).pts k = mkPt (t + j * f) 0 ∧ (D.tile i).pts m = mkPt (t + j * f + f) 0

def MarchUpTo {N : ℕ} (D : CongruentDissection N) (f : ℝ) (hf : 1 < f) (t : ℝ) (k : ℕ) : Prop :=
  (∀ j, j ≤ k → ∃ i, Set.range (D.tile i).pts = Set.range (aTileBG (t + j * f) f hf).pts) ∧
  (∀ j, j < k → ∃ l, Set.range (D.tile l).pts = Set.range (flushFiller (t + j * f) f hf).pts ∨
    Set.range (D.tile l).pts = Set.range (offsetFiller (t + j * f) f hf).pts)

theorem march_step {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    (hα : 0 < α) (hβpos : 0 < β) (hαβ : α ≠ β) (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {t : ℝ} (ht : 0 < t) {k : ℕ} (hkL : t + (k + 2) * f ≤ baseLen 1 f)
    (hrun : ∃ (i : Fin N) (k' m : Fin 3), k' ≠ m ∧
      (D.tile i).pts k' = mkPt (t + (k + 1) * f) 0 ∧
      (D.tile i).pts m = mkPt (t + (k + 1) * f + f) 0)
    (hMk : MarchUpTo D f (by linarith) t k) : MarchUpTo D f (by linarith) t (k + 1) := by
  obtain ⟨i, hi⟩ := hMk.1 k le_rfl
  obtain ⟨j, k', m, hk'm, hk', hm⟩ := hrun
  have hk'' : (D.tile j).pts k' = mkPt (t + k * f + f) 0 := by rw [hk']; congr 1; ring
  have hm' : (D.tile j).pts m = mkPt (t + k * f + f + f) 0 := by rw [hm]; congr 1; ring
  obtain ⟨hB, l, -, -, -, -, hl⟩ := junction_step D hf htgt hM hα hβpos hαβ hγdef hrel hirr
    (t := t + k * f) (by positivity) (by linarith) hi hk'm hk'' hm'
  refine ⟨fun j' hj' => ?_, fun j' hj' => ?_⟩
  · rcases Nat.lt_or_ge j' (k + 1) with h | h
    · exact hMk.1 j' (by omega)
    · have : j' = k + 1 := by omega
      subst this
      exact ⟨j, by rw [hB]; congr 3; push_cast; ring⟩
  · rcases Nat.lt_or_ge j' k with h | h
    · exact hMk.2 j' h
    · have : j' = k := by omega
      subst this
      exact ⟨l, hl⟩

theorem run_rigid {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    (hα : 0 < α) (hβpos : 0 < β) (hαβ : α ≠ β) (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi)
    {t : ℝ} (ht : 0 < t) {n : ℕ} (hnL : t + n * f ≤ baseLen 1 f)
    (hrun : LaysARun D f t n)
    (hbase : ∃ i, Set.range (D.tile i).pts = Set.range (aTileBG t f (by linarith)).pts) :
    ∀ k, k + 1 ≤ n → MarchUpTo D f (by linarith) t k := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun j hj => ?_, fun j hj => absurd hj (by omega)⟩
    have : j = 0 := by omega
    subst this
    obtain ⟨i, hi⟩ := hbase
    exact ⟨i, by rw [hi]; congr 3; ring⟩
  | succ k ih =>
    intro hk
    have hf0 : (0:ℝ) < f := by linarith
    have hkn : ((k : ℝ) + 2) ≤ n := by exact_mod_cast (by omega : k + 2 ≤ n)
    refine march_step D hf htgt hM hα hβpos hαβ hγdef hrel hirr ht (k := k) ?_ ?_ (ih (by omega))
    · nlinarith
    · obtain ⟨i, k', m, hk'm, hk', hm⟩ := hrun (k + 1) (by omega)
      exact ⟨i, k', m, hk'm, by rw [hk']; congr 3; push_cast; ring,
        by rw [hm]; congr 3; push_cast; ring⟩

theorem far_corner_kill' {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    {i j : Fin N}
    (hA : Set.range (D.tile i).pts = Set.range (aTileBG (baseLen 1 f - 3 * f) f (by linarith)).pts)
    {k m : Fin 3} (hkm : k ≠ m)
    (hk : (D.tile j).pts k = mkPt (baseLen 1 f - 2 * f) 0)
    (hm : (D.tile j).pts m = mkPt (baseLen 1 f - 2 * f + f) 0) : False := by
  have hf1 : 1 < f := by linarith
  have hA' : Set.range (D.tile i).pts
      = Set.range (aTileBG (baseLen 1 f - 2 * f - f) f hf1).pts := by
    rw [show baseLen 1 f - 2 * f - f = baseLen 1 f - 3 * f by ring]; exact hA
  have hij : i ≠ j := by
    refine ne_of_vertex D.toDissection hA hm ?_
    rw [range_aTileBG]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    have hpos := apexH_pos hf1
    exact ⟨mkPt_ne_of_fst (by linarith), mkPt_ne_of_fst (by linarith), mkPt_ne_of_snd hpos.ne⟩
  have hB := a_letter_after_bg D hf htgt hM hij hA' hkm hk hm
  obtain ⟨n, hn⟩ := mem_range_of_eq hB (by rw [range_aTileBG]; right; right; rfl)
  have hmem := pts_mem_target D.toDissection j n
  rw [hn, htgt] at hmem
  exact bg_apex_second_to_last_outside hf1 hmem

theorem first_letter_bg {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    {j : Fin N} {k m : Fin 3} (hkm : k ≠ m)
    (hk : (D.tile j).pts k = mkPt 0 0) (hm : (D.tile j).pts m = mkPt (0 + f) 0) :
    Set.range (D.tile j).pts = Set.range (aTileBG 0 f (by linarith)).pts := by
  have hf1 : 1 < f := by linarith
  rcases a_letter_tile D hf htgt hM hkm hk hm with h | h
  · exact h
  · exfalso
    obtain ⟨n, hn⟩ := mem_range_of_eq h (by rw [range_aTileGB]; right; right; rfl)
    have hmem := pts_mem_target D.toDissection j n
    rw [hn, htgt] at hmem
    have := leftFunctional_carrier one_pos hf1 _ hmem
    simp only [mkPt_zero, mkPt_one, zero_add] at this
    have hH := height_pos one_pos hf1
    have hL := baseLen_pos one_pos hf1
    have hpos := apexH_pos hf1
    have hneg : dGB f < 0 := (bg_then_gb_straddles f hf1).2.1
    nlinarith [mul_pos hL hpos]

theorem offset_at_corner_junction_outside {f : ℝ} (hf : 1 < f) :
    (offsetFiller 0 f hf).pts 2 ∉ (baseBetaTarget 1 f one_pos hf).carrier := by
  intro hmem
  have := leftFunctional_carrier one_pos hf _ hmem
  simp only [offsetFiller, mkTri_pts, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    mkPt_zero, mkPt_one, zero_add] at this
  have hH := height_pos one_pos hf
  have hf0 : (0:ℝ) < f := by linarith
  have hb : (0:ℝ) < f ^ 2 - 1 := by nlinarith
  have hL' := baseLen_one f
  have e : (f + f ^ 2 / (f ^ 2 - 1) * (dBG f - f)) * height 1 f
      - baseLen 1 f / 2 * (f ^ 2 / (f ^ 2 - 1) * apexH f) = -(f / (f ^ 2 - 1)) * height 1 f := by
    unfold apexH dBG; rw [hL']; field_simp; ring
  rw [e] at this
  have : 0 < f / (f ^ 2 - 1) * height 1 f := by positivity
  linarith

theorem corner_junction_flush {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    (hα : 0 < α) (hβpos : 0 < β) (hαβ : α ≠ β) (hγdef : γ = 2 * α + β) (hrel : 3 * α + 2 * β = Real.pi)
    (hirr : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (hL : 2 * f ≤ baseLen 1 f)
    {i j : Fin N}
    (hA : Set.range (D.tile i).pts = Set.range (aTileBG 0 f (by linarith)).pts)
    {k m : Fin 3} (hkm : k ≠ m)
    (hk : (D.tile j).pts k = mkPt (0 + f) 0) (hm : (D.tile j).pts m = mkPt (0 + f + f) 0) :
    ∃ l : Fin N, Set.range (D.tile l).pts = Set.range (flushFiller 0 f (by linarith)).pts := by
  have hf1 : 1 < f := by linarith
  
  
  have hij : i ≠ j := next_letter_ne D.toDissection hf1 hA hm
  have hA' : Set.range (D.tile i).pts = Set.range (aTileBG (0 + f - f) f hf1).pts := by
    rw [show (0:ℝ) + f - f = 0 by ring]; exact hA
  have hB : Set.range (D.tile j).pts = Set.range (aTileBG (0 + f) f hf1).pts :=
    a_letter_after_bg D hf htgt hM hij hA' hkm hk hm
  obtain ⟨l, hli, hlj, hl, -⟩ := junction_alpha_tile D hf htgt hM hα hβpos hαβ hγdef hrel hirr
    (by linarith) (by linarith) hA' hB
  rcases alpha_tile_is_filler D hf htgt hM hα hβpos hαβ hγdef hrel hli hlj hA' hB hl with h | h
  · exact ⟨l, by rw [h, show (0:ℝ) + f - f = 0 by ring]⟩
  · exfalso
    rw [show (0:ℝ) + f - f = 0 by ring] at h
    obtain ⟨n, hn⟩ := mem_range_of_eq h ⟨2, rfl⟩
    have hmem := pts_mem_target D.toDissection l n
    rw [hn, htgt] at hmem
    exact offset_at_corner_junction_outside hf1 hmem

theorem block_subset_target {f : ℝ} (hf : 2 ≤ f) {t : ℝ} (ht : f / (f ^ 2 - 1) ≤ t)
    (hL : t + f + 2 * dBG f ≤ baseLen 1 f) (b : Bool) :
    ∀ T ∈ block t f (by linarith) b, T.carrier ⊆ (baseBetaTarget 1 f one_pos (by linarith)).carrier := by
  intro T hT
  refine marchConfig_subset_target hf ht 1 (fun _ => b) (by simpa using hL) T ⟨0, by omega, ?_⟩
  simpa using hT

theorem config_f3 :
    dBG 3 = 13 / 3 ∧ baseLen 1 3 = 26 ∧ overshootH 3 = 9 / 8 * apexH 3 ∧
    (aTileBG 1 3 (by norm_num)).pts 0 = mkPt 4 0 ∧
    (aTileBG 1 3 (by norm_num)).pts 1 = mkPt 1 0 ∧
    (aTileBG 1 3 (by norm_num)).pts 2 = mkPt (16 / 3) (apexH 3) ∧
    (aTileBG (1 + 3) 3 (by norm_num)).pts 2 = mkPt (25 / 3) (apexH 3) ∧
    (flushFiller 1 3 (by norm_num)).pts 0 = mkPt 4 0 ∧
    (flushFiller 1 3 (by norm_num)).pts 1 = mkPt (25 / 3) (apexH 3) ∧
    (flushFiller 1 3 (by norm_num)).pts 2 = mkPt (16 / 3) (apexH 3) ∧
    (offsetFiller 1 3 (by norm_num)).pts 1 = mkPt (212 / 27) (8 / 9 * apexH 3) ∧
    (offsetFiller 1 3 (by norm_num)).pts 2 = mkPt (11 / 2) (9 / 8 * apexH 3) ∧
    (3 : ℝ) / (3 ^ 2 - 1) ≤ 1 ∧ (1 : ℝ) + 2 * 3 + 2 * dBG 3 ≤ baseLen 1 3 ∧
    block (1 + 3) 3 (by norm_num) true
      = translateTri (mkPt 3 0) '' block 1 3 (by norm_num) true := by
  have hd : dBG 3 = 13 / 3 := by unfold dBG; norm_num
  have hL : baseLen 1 3 = 26 := by rw [baseLen_one]; norm_num
  refine ⟨hd, hL, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num, ?_, ?_⟩
  · unfold overshootH; norm_num
  · show mkPt (1 + 3) 0 = _; norm_num
  · show mkPt (1 + dBG 3) (apexH 3) = _; rw [hd]; norm_num
  · show mkPt (1 + 3 + dBG 3) (apexH 3) = _; rw [hd]; norm_num
  · show mkPt (1 + 3) 0 = _; norm_num
  · show mkPt (1 + 3 + dBG 3) (apexH 3) = _; rw [hd]; norm_num
  · show mkPt (1 + dBG 3) (apexH 3) = _; rw [hd]; norm_num
  · show mkPt (1 + 3 + (3 ^ 2 - 1) / 3 ^ 2 * dBG 3) ((3 ^ 2 - 1) / 3 ^ 2 * apexH 3) = _
    rw [hd]; norm_num
  · show mkPt (1 + 3 + 3 ^ 2 / (3 ^ 2 - 1) * (dBG 3 - 3)) (3 ^ 2 / (3 ^ 2 - 1) * apexH 3) = _
    rw [hd]; norm_num
  · rw [hd, hL]; norm_num
  · exact block_translate 1 3 3 (by norm_num) true

theorem junction_step_hyps_f3 :
    (0 : ℝ) < 1 ∧ (1 : ℝ) + 2 * 3 ≤ baseLen 1 3 ∧
    ∃ α β γ : ℝ, γ = 2 * α + β ∧ 3 * α + 2 * β = Real.pi ∧
      (¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) ∧ 0 < α ∧ α < β := by
  refine ⟨one_pos, ?_, angle_bundle_nonvacuous_f3⟩
  rw [baseLen_one]; norm_num

end Erdos634.MarchInduction
end PackMod_35_01

section PackMod_35_02
namespace Erdos634.Draft.NearBaseBridge

open Real Erdos634.Geometry Erdos634.CertCoord Erdos634.DissectionMap Erdos634.Ladder
open Erdos634.TilePlacement Erdos634.Draft.NearBaseVertex

def Perm3 (x y z a b c : ℝ) : Prop :=
  (x = a ∧ y = b ∧ z = c) ∨ (x = b ∧ y = a ∧ z = c) ∨ (x = a ∧ y = c ∧ z = b) ∨
  (x = c ∧ y = a ∧ z = b) ∨ (x = b ∧ y = c ∧ z = a) ∨ (x = c ∧ y = b ∧ z = a)

theorem model_dist_mem (M : Tri) {a b c : ℝ} (h0 : sideOpp M 0 = a) (h1 : sideOpp M 1 = b)
    (h2 : sideOpp M 2 = c) (p q : Fin 3) (hpq : p ≠ q) :
    dist (M.pts p) (M.pts q) = a ∨ dist (M.pts p) (M.pts q) = b ∨
      dist (M.pts p) (M.pts q) = c := by
  have e12 : dist (M.pts 1) (M.pts 2) = a := h0
  have e20 : dist (M.pts 2) (M.pts 0) = b := h1
  have e01 : dist (M.pts 0) (M.pts 1) = c := h2
  have e21 : dist (M.pts 2) (M.pts 1) = a := by rw [dist_comm]; exact e12
  have e02 : dist (M.pts 0) (M.pts 2) = b := by rw [dist_comm]; exact e20
  have e10 : dist (M.pts 1) (M.pts 0) = c := by rw [dist_comm]; exact e01
  fin_cases p <;> fin_cases q <;> simp_all

theorem model_triple (M : Tri) {a b c : ℝ} (h0 : sideOpp M 0 = a) (h1 : sideOpp M 1 = b)
    (h2 : sideOpp M 2 = c) (p q r : Fin 3) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    Perm3 (dist (M.pts q) (M.pts p)) (dist (M.pts r) (M.pts p)) (dist (M.pts q) (M.pts r))
      a b c := by
  have e12 : dist (M.pts 1) (M.pts 2) = a := h0
  have e20 : dist (M.pts 2) (M.pts 0) = b := h1
  have e01 : dist (M.pts 0) (M.pts 1) = c := h2
  have e21 : dist (M.pts 2) (M.pts 1) = a := by rw [dist_comm]; exact e12
  have e02 : dist (M.pts 0) (M.pts 2) = b := by rw [dist_comm]; exact e20
  have e10 : dist (M.pts 1) (M.pts 0) = c := by rw [dist_comm]; exact e01
  unfold Perm3
  fin_cases p <;> fin_cases q <;> fin_cases r <;> simp_all

theorem fin3_succ_ne_succ_succ (j : Fin 3) : j + 1 ≠ j + 2 := by fin_cases j <;> decide

theorem tile_triple {T M : Tri} (hT : T.Congruent M) {a b c : ℝ} (h0 : sideOpp M 0 = a)
    (h1 : sideOpp M 1 = b) (h2 : sideOpp M 2 = c) (j : Fin 3) :
    Perm3 (dist (T.pts (j + 1)) (T.pts j)) (dist (T.pts (j + 2)) (T.pts j))
      (dist (T.pts (j + 1)) (T.pts (j + 2))) a b c := by
  obtain ⟨σ, hσ⟩ := hT.dist_eq
  rw [hσ, hσ, hσ]
  exact model_triple M h0 h1 h2 _ _ _ (σ.injective.ne (succ_ne' j).symm)
    (σ.injective.ne (succ_succ_ne' j).symm) (σ.injective.ne (fin3_succ_ne_succ_succ j))

theorem tile_dist_mem {T M : Tri} (hT : T.Congruent M) {a b c : ℝ} (h0 : sideOpp M 0 = a)
    (h1 : sideOpp M 1 = b) (h2 : sideOpp M 2 = c) (j k : Fin 3) (hjk : j ≠ k) :
    dist (T.pts j) (T.pts k) = a ∨ dist (T.pts j) (T.pts k) = b ∨
      dist (T.pts j) (T.pts k) = c := by
  obtain ⟨σ, hσ⟩ := hT.dist_eq
  rw [hσ]
  exact model_dist_mem M h0 h1 h2 _ _ (σ.injective.ne hjk)

theorem perm3_cos {e f x y z : ℝ} (he : 0 < e) (hef : e < f)
    (hP : Perm3 x y z (e * f) (f ^ 2 - e ^ 2) (f ^ 2)) :
    -(e / (2 * f)) * x * y ≤ (x ^ 2 + y ^ 2 - z ^ 2) / 2 := by
  have hf : 0 < f := lt_trans he hef
  have hb : 0 < f ^ 2 - e ^ 2 := by nlinarith
  have hc0 : 0 ≤ e / (2 * f) := by positivity
  have hkey : -(e / (2 * f)) * (e * f) * (f ^ 2 - e ^ 2)
      = ((e * f) ^ 2 + (f ^ 2 - e ^ 2) ^ 2 - (f ^ 2) ^ 2) / 2 := by
    field_simp; ring
  have hkey' : -(e / (2 * f)) * (f ^ 2 - e ^ 2) * (e * f)
      = ((f ^ 2 - e ^ 2) ^ 2 + (e * f) ^ 2 - (f ^ 2) ^ 2) / 2 := by
    field_simp; ring
  have hab : e * f ≤ f ^ 2 := by nlinarith
  have hbc : f ^ 2 - e ^ 2 ≤ f ^ 2 := by nlinarith
  rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact hkey.le
  · exact hkey'.le
  · have : 0 ≤ -(-(e / (2 * f)) * (e * f) * f ^ 2) := by
      have := mul_nonneg (mul_nonneg hc0 (by positivity : (0:ℝ) ≤ e * f)) (sq_nonneg f)
      linarith
    nlinarith [pow_le_pow_left₀ hb.le hbc 2]
  · have : 0 ≤ -(-(e / (2 * f)) * f ^ 2 * (e * f)) := by
      have := mul_nonneg (mul_nonneg hc0 (sq_nonneg f)) (by positivity : (0:ℝ) ≤ e * f)
      linarith
    nlinarith [pow_le_pow_left₀ hb.le hbc 2]
  · have : 0 ≤ -(-(e / (2 * f)) * (f ^ 2 - e ^ 2) * f ^ 2) := by
      have := mul_nonneg (mul_nonneg hc0 hb.le) (sq_nonneg f)
      linarith
    nlinarith [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ e * f) hab 2]
  · have : 0 ≤ -(-(e / (2 * f)) * f ^ 2 * (f ^ 2 - e ^ 2)) := by
      have := mul_nonneg (mul_nonneg hc0 (sq_nonneg f)) hb.le
      linarith
    nlinarith [pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ e * f) hab 2]

theorem perm3_heron {e f x y z : ℝ} (hP : Perm3 x y z (e * f) (f ^ 2 - e ^ 2) (f ^ 2)) :
    x ^ 2 * y ^ 2 - ((x ^ 2 + y ^ 2 - z ^ 2) / 2) ^ 2
      = (f ^ 2 - e ^ 2) ^ 2 * e ^ 2 * (4 * f ^ 2 - e ^ 2) / 4 := by
  rcases hP with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> ring

theorem perm3_le_c {e f x y z : ℝ} (he : 0 < e) (hef : e < f)
    (hP : Perm3 x y z (e * f) (f ^ 2 - e ^ 2) (f ^ 2)) : z ≤ f ^ 2 := by
  have hf : 0 < f := lt_trans he hef
  rcases hP with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  all_goals nlinarith

theorem tile_metrics {T M : Tri} (hT : T.Congruent M) {e f H : ℝ} (he : 0 < e) (hef : e < f)
    (h0 : sideOpp M 0 = e * f) (h1 : sideOpp M 1 = f ^ 2 - e ^ 2) (h2 : sideOpp M 2 = f ^ 2)
    (hH0 : 0 ≤ H) (hH : 4 * H ^ 2 * f ^ 4 ≤ (f ^ 2 - e ^ 2) ^ 2 * e ^ 2 * (4 * f ^ 2 - e ^ 2)) :
    (∀ j k, j ≠ k → min (e * f) (f ^ 2 - e ^ 2) ≤ dist (T.pts j) (T.pts k)) ∧
    (∀ j k, dist (T.pts j) (T.pts k) ≤ f ^ 2) ∧
    (∀ j : Fin 3, -(e / (2 * f)) * dist (T.pts (j + 1)) (T.pts j) * dist (T.pts (j + 2)) (T.pts j)
      ≤ (T.pts (j + 1) 0 - T.pts j 0) * (T.pts (j + 2) 0 - T.pts j 0)
        + (T.pts (j + 1) 1 - T.pts j 1) * (T.pts (j + 2) 1 - T.pts j 1)) ∧
    (∀ j : Fin 3, H * dist (T.pts (j + 1)) (T.pts (j + 2))
      ≤ |cross (T.pts (j + 1) - T.pts j) (T.pts (j + 2) - T.pts j)|) := by
  have hf : 0 < f := lt_trans he hef
  have hab : e * f ≤ f ^ 2 := by nlinarith
  have hbc : f ^ 2 - e ^ 2 ≤ f ^ 2 := by nlinarith
  refine ⟨fun j k hjk => ?_, fun j k => ?_, fun j => ?_, fun j => ?_⟩
  · rcases tile_dist_mem hT h0 h1 h2 j k hjk with h | h | h <;> rw [h]
    · exact min_le_left _ _
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans hab
  · by_cases hjk : j = k
    · rw [hjk, dist_self]; positivity
    · rcases tile_dist_mem hT h0 h1 h2 j k hjk with h | h | h <;> rw [h]
      · exact hab
      · exact hbc
  · have hP := tile_triple hT h0 h1 h2 j
    have hc := perm3_cos he hef hP
    have dx := dist_sq' (T.pts (j + 1)) (T.pts j)
    have dy := dist_sq' (T.pts (j + 2)) (T.pts j)
    have dz := dist_sq' (T.pts (j + 1)) (T.pts (j + 2))
    have : (dist (T.pts (j + 1)) (T.pts j) ^ 2 + dist (T.pts (j + 2)) (T.pts j) ^ 2
        - dist (T.pts (j + 1)) (T.pts (j + 2)) ^ 2) / 2
        = (T.pts (j + 1) 0 - T.pts j 0) * (T.pts (j + 2) 0 - T.pts j 0)
          + (T.pts (j + 1) 1 - T.pts j 1) * (T.pts (j + 2) 1 - T.pts j 1) := by
      rw [dx, dy, dz]; ring
    linarith
  · have hP := tile_triple hT h0 h1 h2 j
    have hz := perm3_le_c he hef hP
    have hHe := perm3_heron hP
    have dx := dist_sq' (T.pts (j + 1)) (T.pts j)
    have dy := dist_sq' (T.pts (j + 2)) (T.pts j)
    have dz := dist_sq' (T.pts (j + 1)) (T.pts (j + 2))
    set C := cross (T.pts (j + 1) - T.pts j) (T.pts (j + 2) - T.pts j) with hCdef
    have hC : C ^ 2 = (f ^ 2 - e ^ 2) ^ 2 * e ^ 2 * (4 * f ^ 2 - e ^ 2) / 4 := by
      rw [← hHe, dx, dy, dz, hCdef, cross_apply]
      simp only [PiLp.sub_apply]
      ring
    have h1' : H * dist (T.pts (j + 1)) (T.pts (j + 2)) ≤ H * f ^ 2 :=
      mul_le_mul_of_nonneg_left hz hH0
    have h2' : (H * f ^ 2) ^ 2 ≤ |C| ^ 2 := by
      rw [sq_abs, hC]; nlinarith
    have h3' : H * f ^ 2 ≤ |C| :=
      (pow_le_pow_iff_left₀ (by positivity) (abs_nonneg C) two_ne_zero).mp h2'
    linarith

theorem localFan_of_dissection {N : ℕ} (D : CongruentDissection N) {e f H : ℝ} (he : 0 < e)
    (hef : e < f) (hs0 : sideOpp D.model 0 = e * f) (hs1 : sideOpp D.model 1 = f ^ 2 - e ^ 2)
    (hs2 : sideOpp D.model 2 = f ^ 2) (hH0 : 0 ≤ H)
    (hH : 4 * H ^ 2 * f ^ 4 ≤ (f ^ 2 - e ^ 2) ^ 2 * e ^ 2 * (4 * f ^ 2 - e ^ 2))
    (g : Plane ≃ᵢ Plane) (hup : ∀ k, 0 ≤ g (D.target.pts k) 1)
    {x : Plane} (hxv : ∃ i k, (D.tile i).pts k = x) (hxint : x ∈ interior D.target.carrier) :
    Nonempty (LocalFan (g x 1) (min (e * f) (f ^ 2 - e ^ 2)) (f ^ 2) H (e / (2 * f))) := by
  set T : Fin N → Tri := fun i => mapTri (isoAff g) (D.tile i) with hTdef
  have hTpts : ∀ i k, (T i).pts k = g ((D.tile i).pts k) := fun _ _ => rfl
  have hTc : ∀ i, (T i).Congruent D.model := fun i =>
    (congruent_mapTri g (D.tile i)).symm.trans (D.tiles_congruent i)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxint)
  have hcov : Metric.ball (g x) r ⊆ ⋃ i, (T i).carrier := by
    intro y hy
    have hy' : g.symm y ∈ Metric.ball x r := by
      rw [Metric.mem_ball] at hy ⊢
      rw [← g.dist_eq (g.symm y) x, g.apply_symm_apply]; exact hy
    have hmem := hball hy'
    rw [← D.covers] at hmem
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    rw [hTdef]; simp only
    rw [mapTri_carrier]
    exact ⟨g.symm y, hi, by simp⟩
  have hdisj : Pairwise fun i j => Disjoint (interior (T i).carrier) (interior (T j).carrier) :=
    fun i j hij => mapTri_interiors_disjoint _ (D.interiors_disjoint hij)
  have hupT : ∀ i k, 0 ≤ (T i).pts k 1 := by
    intro i k
    have hsub : ∀ y ∈ (mapTri (isoAff g) D.target).carrier, 0 ≤ 0 * y 0 + 1 * y 1 :=
      carrier_sub (fun m => by
        show 0 ≤ 0 * g (D.target.pts m) 0 + 1 * g (D.target.pts m) 1
        have := hup m; linarith)
    have hin : (T i).pts k ∈ (mapTri (isoAff g) D.target).carrier := by
      rw [mapTri_carrier, hTpts]
      exact ⟨_, tile_subset_target D.toDissection i
        (subset_convexHull ℝ _ (Set.mem_range_self k)), by simp⟩
    have := hsub _ hin; linarith
  have hcorner : ∃ i k, (T i).pts k = g x := by
    obtain ⟨i, k, hk⟩ := hxv; exact ⟨i, k, by rw [hTpts, hk]⟩
  exact localFan_of_tiles T (g x) hr hcov hdisj hupT hcorner
    (fun i => (tile_metrics (hTc i) he hef hs0 hs1 hs2 hH0 hH).1)
    (fun i => (tile_metrics (hTc i) he hef hs0 hs1 hs2 hH0 hH).2.1)
    (fun i => (tile_metrics (hTc i) he hef hs0 hs1 hs2 hH0 hH).2.2.1)
    (fun i => (tile_metrics (hTc i) he hef hs0 hs1 hs2 hH0 hH).2.2.2)

theorem nb_dissection {N : ℕ} (D : CongruentDissection N) {e f H : ℝ} (he : 0 < e)
    (hef : e < f) (hs0 : sideOpp D.model 0 = e * f) (hs1 : sideOpp D.model 1 = f ^ 2 - e ^ 2)
    (hs2 : sideOpp D.model 2 = f ^ 2) (hH0 : 0 ≤ H)
    (hH : 4 * H ^ 2 * f ^ 4 ≤ (f ^ 2 - e ^ 2) ^ 2 * e ^ 2 * (4 * f ^ 2 - e ^ 2))
    (g : Plane ≃ᵢ Plane) (hup : ∀ k, 0 ≤ g (D.target.pts k) 1)
    {x : Plane} (hxv : ∃ i k, (D.tile i).pts k = x) (hxint : x ∈ interior D.target.carrier)
    (hh : 0 < g x 1)
    (h1 : 2 * g x 1 ^ 2 < min (e * f) (f ^ 2 - e ^ 2) ^ 2 * (1 - e / (2 * f)))
    (h2 : g x 1 ^ 2 * ((min (e * f) (f ^ 2 - e ^ 2) + f ^ 2) ^ 2 + H ^ 2)
      < H ^ 2 * min (e * f) (f ^ 2 - e ^ 2) ^ 2) : False := by
  obtain ⟨F⟩ := localFan_of_dissection D he hef hs0 hs1 hs2 hH0 hH g hup hxv hxint
  have hf : 0 < f := lt_trans he hef
  have hb : 0 < f ^ 2 - e ^ 2 := by nlinarith
  exact nb_of_fan F hh (lt_min (by positivity) hb) hH0 (by positivity) (by positivity) h1 h2

noncomputable def Hsq (e f : ℝ) : ℝ := (f ^ 2 - e ^ 2) ^ 2 * e ^ 2 * (4 * f ^ 2 - e ^ 2) / (4 * f ^ 4)

theorem Hsq_nonneg {e f : ℝ} (he : 0 < e) (hef : e < f) : 0 ≤ Hsq e f := by
  have hf : 0 < f := lt_trans he hef
  unfold Hsq
  have : 0 ≤ 4 * f ^ 2 - e ^ 2 := by nlinarith
  positivity

theorem four_Hsq {e f : ℝ} (he : 0 < e) (hef : e < f) :
    4 * √(Hsq e f) ^ 2 * f ^ 4 = (f ^ 2 - e ^ 2) ^ 2 * e ^ 2 * (4 * f ^ 2 - e ^ 2) := by
  have hf : 0 < f := lt_trans he hef
  rw [Real.sq_sqrt (Hsq_nonneg he hef)]
  unfold Hsq; field_simp

theorem nb_baseBeta {N : ℕ} (D : CongruentDissection N) {e f : ℝ} (he : 0 < e) (hef : e < f)
    (hs0 : sideOpp D.model 0 = e * f) (hs1 : sideOpp D.model 1 = f ^ 2 - e ^ 2)
    (hs2 : sideOpp D.model 2 = f ^ 2) {g : Plane ≃ᵢ Plane} {σ : Equiv.Perm (Fin 3)}
    (hg : ∀ k, g (D.target.pts k) = (BaseBetaTargetCoord.baseBetaTarget e f he hef).pts (σ k))
    {x : Plane} (hxv : ∃ i k, (D.tile i).pts k = x) (hxint : x ∈ interior D.target.carrier)
    (hh : 0 < g x 1)
    (h1 : 2 * g x 1 ^ 2 < min (e * f) (f ^ 2 - e ^ 2) ^ 2 * (1 - e / (2 * f)))
    (h2 : g x 1 ^ 2 * ((min (e * f) (f ^ 2 - e ^ 2) + f ^ 2) ^ 2 + Hsq e f)
      < Hsq e f * min (e * f) (f ^ 2 - e ^ 2) ^ 2) : False := by
  have hup : ∀ k, 0 ≤ g (D.target.pts k) 1 := by
    intro k
    rw [hg k]
    generalize σ k = m
    have hH := BaseBetaTargetCoord.height_pos he hef
    fin_cases m <;> simp [BaseBetaTargetCoord.baseBetaTarget, mkTri] <;> linarith
  have hS := Real.sq_sqrt (Hsq_nonneg he hef)
  exact nb_dissection D he hef hs0 hs1 hs2 (Real.sqrt_nonneg _) (four_Hsq he hef).le g hup hxv
    hxint hh h1 (by rw [hS]; exact h2)

theorem family_point_killed_dissection {e f : ℕ} (hcop : Nat.Coprime e f) (he : 2 ≤ e)
    (hef : e + 2 ≤ f) (hdvd : (f + 1) ∣ e ^ 2) {α : ℝ} (hs : sin α = e / (2 * f)) (hx0 : 0 < α)
    (hx1 : α < π / 2) {N : ℕ} (D : CongruentDissection N)
    (hs0 : sideOpp D.model 0 = (e : ℝ) * f) (hs1 : sideOpp D.model 1 = (f : ℝ) ^ 2 - (e : ℝ) ^ 2)
    (hs2 : sideOpp D.model 2 = (f : ℝ) ^ 2)
    (g : Plane ≃ᵢ Plane) (hup : ∀ k, 0 ≤ g (D.target.pts k) 1)
    {x : Plane} (hxv : ∃ i k, (D.tile i).pts k = x) (hxint : x ∈ interior D.target.carrier)
    (hx : g x 1 = (e : ℝ) ^ 2 / (f + 1) * cos α) : False := by
  have heR : (2 : ℝ) ≤ e := by exact_mod_cast he
  have hefR : (e : ℝ) + 2 ≤ f := by exact_mod_cast hef
  have he0 : (0 : ℝ) < e := by linarith
  have hlt : (e : ℝ) < f := by linarith
  have hf0 : (0 : ℝ) < f := by linarith
  have hc : 0 < cos α := cos_pos_of_mem_Ioo ⟨by linarith, hx1⟩
  have hsin : 0 < sin α := by rw [hs]; positivity
  have hb0 : 0 ≤ (f : ℝ) ^ 2 - e ^ 2 := by nlinarith
  have hH0 : 0 ≤ ((f : ℝ) ^ 2 - e ^ 2) * sin (2 * α) := by
    rw [sin_two_mul]; positivity
  have hH : 4 * (((f : ℝ) ^ 2 - e ^ 2) * sin (2 * α)) ^ 2 * (f : ℝ) ^ 4
      ≤ ((f : ℝ) ^ 2 - e ^ 2) ^ 2 * e ^ 2 * (4 * f ^ 2 - e ^ 2) := by
    have hcs : cos α ^ 2 = 1 - sin α ^ 2 := by rw [← sin_sq_add_cos_sq α]; ring
    rw [sin_two_mul]
    have : 4 * (((f : ℝ) ^ 2 - e ^ 2) * (2 * sin α * cos α)) ^ 2 * (f : ℝ) ^ 4
        = ((f : ℝ) ^ 2 - e ^ 2) ^ 2 * e ^ 2 * (4 * f ^ 2 - e ^ 2) := by
      have e1 : 4 * (((f : ℝ) ^ 2 - e ^ 2) * (2 * sin α * cos α)) ^ 2 * (f : ℝ) ^ 4
          = 16 * ((f : ℝ) ^ 2 - e ^ 2) ^ 2 * sin α ^ 2 * cos α ^ 2 * (f : ℝ) ^ 4 := by ring
      rw [e1, hcs, hs]; field_simp; ring
    exact this.le
  obtain ⟨F⟩ := localFan_of_dissection D he0 hlt hs0 hs1 hs2 hH0 hH g hup hxv hxint
  rw [hx] at F
  exact NearBaseKill.family_point_killed hcop he hef hdvd hs hx0 hx1 F

end Erdos634.Draft.NearBaseBridge
end PackMod_35_02

section PackMod_35_03
open Erdos634.Geometry Erdos634.ChordTraceReal

namespace Erdos634.RouteOneCrossing

noncomputable def yHeight : Plane →ₗ[ℝ] ℝ where
  toFun p := p 1
  map_add' p q := by simp [PiLp.add_apply]
  map_smul' c p := by simp [PiLp.smul_apply]

@[simp] theorem yHeight_apply (p : Plane) : yHeight p = p 1 := rfl

theorem yHeight_ne_zero : yHeight ≠ 0 := by
  intro h
  have h1 : yHeight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 1 := by
    simp [yHeight_apply]
  rw [h] at h1
  simp at h1

theorem pts_mem_carrier (T : Tri) (a : Fin 3) : T.pts a ∈ T.carrier :=
  subset_convexHull ℝ _ ⟨a, rfl⟩

def UpRightNear {N : ℕ} (D : Dissection N) (V : Plane) (ρ : ℝ) (k : Fin N) : Prop :=
  ∃ q : Plane, q ∈ (D.tile k).carrier ∧ 0 < (q - V) 0 ∧ 0 < (q - V) 1 ∧ dist q V < ρ

def WeaklyAbove {N : ℕ} (D : Dissection N) (V : Plane) (k : Fin N) : Prop :=
  ∀ q : Plane, q ∈ (D.tile k).carrier → 0 ≤ (q - V) 1

def WallAt {N : ℕ} (D : Dissection N) (V : Plane) (ρ : ℝ) : Prop :=
  ∀ k : Fin N, UpRightNear D V ρ k → WeaklyAbove D V k

def Wall {N : ℕ} (D : Dissection N) (V : Plane) : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ WallAt D V ρ

theorem above_iff_not_straddle (T : Tri) (V : Plane)
    (hup : ∃ q : Plane, q ∈ T.carrier ∧ 0 < (q - V) 1) :
    (∀ q : Plane, q ∈ T.carrier → 0 ≤ (q - V) 1) ↔
      ¬ ((∃ a, yHeight (T.pts a) < V 1) ∧ (∃ b, V 1 < yHeight (T.pts b))) := by
  constructor
  · rintro habove ⟨⟨a, ha⟩, -⟩
    have := habove (T.pts a) (pts_mem_carrier T a)
    rw [PiLp.sub_apply] at this
    simp only [yHeight_apply] at ha
    linarith
  · intro hns q hq
    rcases Tri.sign_trichotomy T yHeight (V 1) with hle | hge | hstr
    · obtain ⟨z, hz, hzpos⟩ := hup
      have := hle z hz
      simp only [yHeight_apply] at this
      rw [PiLp.sub_apply] at hzpos
      linarith
    · have := hge q hq
      simp only [yHeight_apply] at this
      rw [PiLp.sub_apply]
      linarith
    · exact absurd hstr hns

theorem wall_iff_no_straddler {N : ℕ} (D : Dissection N) (V : Plane) (ρ : ℝ) :
    WallAt D V ρ ↔ ∀ k : Fin N, UpRightNear D V ρ k → k ∉ straddlers D yHeight (V 1) := by
  classical
  constructor
  · intro hw k hk hmem
    simp only [straddlers, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have habove := hw k hk
    obtain ⟨q, hq, -, hqy, -⟩ := hk
    exact ((above_iff_not_straddle (D.tile k) V ⟨q, hq, hqy⟩).mp habove) hmem
  · intro hw k hk
    have hk' := hk
    obtain ⟨q, hq, -, hqy, -⟩ := hk
    refine (above_iff_not_straddle (D.tile k) V ⟨q, hq, hqy⟩).mpr ?_
    intro hstr
    refine hw k hk' ?_
    simp only [straddlers, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hstr

theorem wallAt_of_no_straddlers {N : ℕ} (D : Dissection N) (V : Plane)
    (h : ∀ k : Fin N, k ∉ straddlers D yHeight (V 1)) (ρ : ℝ) : WallAt D V ρ :=
  (wall_iff_no_straddler D V ρ).mpr (fun k _ => h k)

theorem wall_of_no_straddlers {N : ℕ} (D : Dissection N) (V : Plane)
    (h : ∀ k : Fin N, k ∉ straddlers D yHeight (V 1)) : Wall D V :=
  ⟨1, one_pos, wallAt_of_no_straddlers D V h 1⟩

theorem wall_constrains_only_selected {N : ℕ} (D : Dissection N) (V : Plane) (ρ : ℝ)
    (hw : WallAt D V ρ) (k : Fin N) (hk : UpRightNear D V ρ k) :
    k ∉ straddlers D yHeight (V 1) :=
  (wall_iff_no_straddler D V ρ).mp hw k hk

theorem no_straddlers_of_all_above {N : ℕ} (D : Dissection N) (c : ℝ)
    (h : ∀ (k : Fin N) (a : Fin 3), c ≤ (D.tile k).pts a 1) (k : Fin N) :
    k ∉ straddlers D yHeight c := by
  classical
  intro hmem
  simp only [straddlers, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
  obtain ⟨⟨a, ha⟩, -⟩ := hmem
  simp only [yHeight_apply] at ha
  exact absurd (h k a) (not_le.mpr ha)

def selfDissection (T : Tri) : Dissection 1 where
  target := T
  tile := fun _ => T
  covers := Set.iUnion_const _
  interiors_disjoint := by intro i j hij; exact absurd (Subsingleton.elim i j) hij

theorem no_crossing_nonvacuous (T : Tri) :
    ∀ k : Fin 1,
      k ∉ straddlers (selfDissection T) yHeight (min (min (T.pts 0 1) (T.pts 1 1)) (T.pts 2 1)) := by
  refine no_straddlers_of_all_above (selfDissection T) _ ?_
  intro k a
  fin_cases a <;>
    simp only [selfDissection] <;>
    first
      | exact le_trans (min_le_left _ _) (min_le_left _ _)
      | exact le_trans (min_le_left _ _) (min_le_right _ _)
      | exact min_le_right _ _

open Erdos634.CertCoord Erdos634.BaseBetaTargetCoord

theorem flank_at_route1uniform_of_no_crossing {N : ℕ} (D : Dissection N) {e f : ℝ}
    (he : 1 ≤ e) (hef : e < f) (hf2 : 2 ≤ f)
    (htgt : D.target = baseBetaTarget e f (by linarith) hef)
    (j : Fin N) (mj : Fin 3)
    (hjseg : openSegment ℝ (mkPt (escapeV e f).1 (escapeV e f).2)
        (mkPt (sideA e f).1 (sideA e f).2)
      ⊆ openSegment ℝ ((D.tile j).pts (mj + 1)) ((D.tile j).pts (mj + 2)))
    (habovej : ∀ q : Plane, q ∈ (D.tile j).carrier →
      0 ≤ (q - mkPt (escapeV e f).1 (escapeV e f).2) 1)
    (hjleft : ∀ q : Plane, q ∈ (D.tile j).carrier →
      (q - mkPt (escapeV e f).1 (escapeV e f).2) 0 ≤ 0)
    (hcross : ∀ k : Fin N,
      k ∉ straddlers D yHeight ((mkPt (escapeV e f).1 (escapeV e f).2) 1)) :
    ∃ (i : Fin N) (m : Fin 3),
      (D.tile i).pts m = mkPt (escapeV e f).1 (escapeV e f).2 ∧
      (((D.tile i).pts (m + 1) - mkPt (escapeV e f).1 (escapeV e f).2) 1 = 0 ∧
          0 < ((D.tile i).pts (m + 1) - mkPt (escapeV e f).1 (escapeV e f).2) 0 ∨
        ((D.tile i).pts (m + 2) - mkPt (escapeV e f).1 (escapeV e f).2) 1 = 0 ∧
          0 < ((D.tile i).pts (m + 2) - mkPt (escapeV e f).1 (escapeV e f).2) 0) :=
  Erdos634.RouteOneBoundaryA.flank_at_route1uniform D he hef hf2 htgt j mj hjseg habovej hjleft
    (wall_of_no_straddlers D (mkPt (escapeV e f).1 (escapeV e f).2) hcross)

open Erdos634.DissectionMap Erdos634.Ladder in

theorem wall_through_isometry_of_no_crossing {N : ℕ} (D : Dissection N) (g : Plane ≃ᵢ Plane)
    (V : Plane)
    (hcross : ∀ k : Fin N,
      ¬ ((∃ a, yHeight (g ((D.tile k).pts a)) < V 1) ∧
         (∃ b, V 1 < yHeight (g ((D.tile k).pts b))))) (ρ : ℝ) :
    ∀ k : Fin N,
      (∃ q : Plane, q ∈ (D.tile k).carrier ∧
        0 < (g q - V) 0 ∧ 0 < (g q - V) 1 ∧ dist (g q) V < ρ) →
      ∀ q : Plane, q ∈ (D.tile k).carrier → 0 ≤ (g q - V) 1 := by
  intro k hk q hq
  obtain ⟨z, hz, -, hzy, -⟩ := hk
  have hmem : ∀ w : Plane, w ∈ (D.tile k).carrier →
      g w ∈ (mapTri (isoAff g) (D.tile k)).carrier := by
    intro w hw
    rw [mapTri_carrier, isoAff_coe]
    exact ⟨w, hw, rfl⟩
  have hup : ∃ p : Plane, p ∈ (mapTri (isoAff g) (D.tile k)).carrier ∧ 0 < (p - V) 1 :=
    ⟨g z, hmem z hz, hzy⟩
  refine (above_iff_not_straddle (mapTri (isoAff g) (D.tile k)) V hup).mpr ?_
    (g q) (hmem q hq)
  simpa [mapTri, isoAff_coe] using hcross k

open Erdos634.CertCoord Erdos634.BaseBetaTargetCoord in

theorem flank_of_no_crossing_of_congruent {N : ℕ} (D : Dissection N) {e f : ℝ}
    (he : 1 ≤ e) (hef : e < f) (hf2 : 2 ≤ f)
    (g : Plane ≃ᵢ Plane) (σ : Equiv.Perm (Fin 3))
    (hg : ∀ k, g (D.target.pts k) = (baseBetaTarget e f (by linarith) hef).pts (σ k))
    (j : Fin N) (mj : Fin 3)
    (hjseg : openSegment ℝ (mkPt (escapeV e f).1 (escapeV e f).2)
        (mkPt (sideA e f).1 (sideA e f).2)
      ⊆ openSegment ℝ (g ((D.tile j).pts (mj + 1))) (g ((D.tile j).pts (mj + 2))))
    (habovej : ∀ q : Plane, q ∈ (D.tile j).carrier →
      0 ≤ (g q - mkPt (escapeV e f).1 (escapeV e f).2) 1)
    (hjleft : ∀ q : Plane, q ∈ (D.tile j).carrier →
      (g q - mkPt (escapeV e f).1 (escapeV e f).2) 0 ≤ 0)
    (hcross : ∀ k : Fin N,
      ¬ ((∃ a, yHeight (g ((D.tile k).pts a)) < (mkPt (escapeV e f).1 (escapeV e f).2) 1) ∧
         (∃ b, (mkPt (escapeV e f).1 (escapeV e f).2) 1 < yHeight (g ((D.tile k).pts b))))) :
    ∃ (i : Fin N) (m : Fin 3),
      g ((D.tile i).pts m) = mkPt (escapeV e f).1 (escapeV e f).2 ∧
      ((g ((D.tile i).pts (m + 1)) - mkPt (escapeV e f).1 (escapeV e f).2) 1 = 0 ∧
          0 < (g ((D.tile i).pts (m + 1)) - mkPt (escapeV e f).1 (escapeV e f).2) 0 ∨
        (g ((D.tile i).pts (m + 2)) - mkPt (escapeV e f).1 (escapeV e f).2) 1 = 0 ∧
          0 < (g ((D.tile i).pts (m + 2)) - mkPt (escapeV e f).1 (escapeV e f).2) 0) :=
  Erdos634.NormalPosition.flank_at_route1uniform_of_congruent D he hef hf2 g σ hg j mj hjseg
    habovej hjleft
    ⟨1, one_pos, wall_through_isometry_of_no_crossing D g _ hcross 1⟩

end Erdos634.RouteOneCrossing
end PackMod_35_03

section PackMod_35_04
open scoped Classical

namespace Erdos634.Geometry

open Real

variable {N : ℕ}

theorem Row2.fin3_rot : ∀ a b c : Fin 3, b ≠ a → c ≠ a → b ≠ c →
    (b = a + 1 ∧ c = a + 2) ∨ (b = a + 2 ∧ c = a + 1) := by decide

theorem Row2.perm_succ (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    (σ (k + 1) = σ k + 1 ∧ σ (k + 2) = σ k + 2) ∨ (σ (k + 1) = σ k + 2 ∧ σ (k + 2) = σ k + 1) := by
  have h1 : k + 1 ≠ k := by
    have : ∀ a : Fin 3, a + 1 ≠ a := by decide
    exact this k
  have h2 : k + 2 ≠ k := by
    have : ∀ a : Fin 3, a + 2 ≠ a := by decide
    exact this k
  have h12 : k + 1 ≠ k + 2 := by
    have : ∀ a : Fin 3, a + 1 ≠ a + 2 := by decide
    exact this k
  exact Row2.fin3_rot _ _ _ (fun h => h1 (σ.injective h)) (fun h => h2 (σ.injective h))
    (fun h => h12 (σ.injective h))

theorem Row2.angleAt_comp (T U : Tri) (σ : Equiv.Perm (Fin 3)) (hU : ∀ k, U.pts k = T.pts (σ k))
    (k : Fin 3) : U.angleAt k = T.angleAt (σ k) ∧ U.oppLen k = T.oppLen (σ k) := by
  unfold Tri.angleAt Tri.oppLen
  simp only [hU]
  rcases Row2.perm_succ σ k with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; exact ⟨rfl, rfl⟩
  · rw [h1, h2]; exact ⟨EuclideanGeometry.angle_comm _ _ _, dist_comm _ _⟩

theorem Row2.sq_add_sq_mod_four (x y : ℕ) : (HMod.hMod ((x ^ 2 + y ^ 2)) (4)) ≠ 3 := by
  have hx : (HMod.hMod (x) (4)) = 0 ∨ (HMod.hMod (x) (4)) = 1 ∨ (HMod.hMod (x) (4)) = 2 ∨ (HMod.hMod (x) (4)) = 3 := by omega
  have hy : (HMod.hMod (y) (4)) = 0 ∨ (HMod.hMod (y) (4)) = 1 ∨ (HMod.hMod (y) (4)) = 2 ∨ (HMod.hMod (y) (4)) = 3 := by omega
  rw [Nat.add_mod, Nat.pow_mod, Nat.pow_mod y]
  rcases hx with h | h | h | h <;> rcases hy with h' | h' | h' | h' <;> rw [h, h'] <;> norm_num

theorem Row2.theoremS_sorted (D : CongruentDissection N) (μ : ℝ)
    (hsim : ∀ k, D.target.angleAt k = D.model.angleAt k ∧ D.target.oppLen k = μ * D.model.oppLen k)
    (hN : N.Prime) (hN4 : (HMod.hMod (N) (4)) = 3)
    (h01 : D.model.angleAt 0 < D.model.angleAt 1) (h12 : D.model.angleAt 1 < D.model.angleAt 2)
    (hmult : ∀ k : ℕ, D.model.angleAt 1 ≠ k * D.model.angleAt 0)
    (hscal : ∀ k k', k ≠ k' → D.model.oppLen k ≠ D.model.oppLen k') : False := by
  have hsq : ¬ IsSquare N := hN.prime.not_isSquare
  have hside : ∀ k, D.target.oppLen k = μ * D.model.oppLen k := fun k => (hsim k).2
  have hang : ∀ k, D.target.angleAt k = D.model.angleAt k := fun k => (hsim k).1
  have hA := Row2.cornerA D hang h01 h12
  have hB := Row2.cornerB D hang h01 h12 hmult
  obtain ⟨-, -, -, -, h22, -⟩ := Row2.lemmaD_tiling D μ hside hscal hsq hA hB
  have hR := Row2.lemmaR D hang h01 h12 (Row2.noc_of_sideCount D h22)
  obtain ⟨hμ, hp⟩ := Row2.mu_irrational D μ hside hsq
  obtain ⟨e0, e1, -⟩ := Row2.lemmaD_scale D.sideCount D.model.oppLen D.model.oppLen_pos hμ hp
    (Row2.sideCount_eigen D μ hside hscal) (Row2.sideCount_rows D hscal) hA hB
  have hμ2 : μ ^ 2 = N := by rw [hp]; push_cast; ring
  
  have hcos : Real.cos (D.model.angleAt 2) = 0 := by
    rw [show D.model.angleAt 2 = π / 2 by linarith]; exact Real.cos_pi_div_two
  have hl := D.model.lawCos 2
  rw [hcos] at hl
  simp only [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at hl
  have hc := D.model.oppLen_pos 2
  have hpy : D.model.oppLen 2 ^ 2 = D.model.oppLen 0 ^ 2 + D.model.oppLen 1 ^ 2 := by
    linarith [hl]
  
  have key : (N : ℝ) * D.model.oppLen 2 ^ 2
      = (((D.sideCount 0 2 : ℕ) : ℝ) ^ 2 + ((D.sideCount 1 2 : ℕ) : ℝ) ^ 2)
        * D.model.oppLen 2 ^ 2 := by
    have h1 : (N : ℝ) * D.model.oppLen 2 ^ 2
        = (μ * D.model.oppLen 0) ^ 2 + (μ * D.model.oppLen 1) ^ 2 := by
      rw [← hμ2, hpy]; ring
    rw [h1, e0, e1]; ring
  have hN' : (N : ℝ) = ((D.sideCount 0 2 : ℕ) : ℝ) ^ 2 + ((D.sideCount 1 2 : ℕ) : ℝ) ^ 2 :=
    mul_right_cancel₀ (pow_ne_zero 2 hc.ne') key
  have hNnat : N = D.sideCount 0 2 ^ 2 + D.sideCount 1 2 ^ 2 := by exact_mod_cast hN'
  rw [hNnat] at hN4
  exact Row2.sq_add_sq_mod_four _ _ hN4

theorem Row2.theoremS (D : CongruentDissection N) (μ : ℝ)
    (hsim : ∀ k, D.target.angleAt k = D.model.angleAt k ∧ D.target.oppLen k = μ * D.model.oppLen k)
    (hN : N.Prime) : (HMod.hMod (N) (4)) ≠ 3 ∨ N = 3 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hN4, hN3⟩ := hcon
  have hN7 : 7 ≤ N := by have := hN.two_le; omega
  have hside : ∀ k, D.target.oppLen k = μ * D.model.oppLen k := fun k => (hsim k).2
  
  have hπ : ∃ y ∈ AddSubgroup.closure ({D.model.angleAt 0, D.model.angleAt 1, π} : Set ℝ),
      π = 2 * y := by
    by_contra hc
    push Not at hc
    exact Row2.lemmaW_not_prime D μ hsim hc hN
  
  obtain ⟨hE, hscal⟩ := Row2.lemmaE D μ hside hN hN4 hN7 hπ
  have hdist : ∀ i j : Fin 3, i ≠ j → D.model.angleAt i ≠ D.model.angleAt j := fun i j hij h =>
    hE i j hij 1 (by rw [h]; simp)
  
  obtain ⟨σ, hmono⟩ : ∃ σ : Equiv.Perm (Fin 3), Monotone (D.model.angleAt ∘ σ) :=
    ⟨_, Tuple.monotone_sort _⟩
  have h01 : D.model.angleAt (σ 0) < D.model.angleAt (σ 1) :=
    lt_of_le_of_ne (hmono (show (0 : Fin 3) ≤ 1 by decide))
      (hdist _ _ (σ.injective.ne (by decide)))
  have h12 : D.model.angleAt (σ 1) < D.model.angleAt (σ 2) :=
    lt_of_le_of_ne (hmono (show (1 : Fin 3) ≤ 2 by decide))
      (hdist _ _ (σ.injective.ne (by decide)))
  
  let D' : CongruentDissection N :=
    { toDissection := Erdos634.NormalPosition.relabelTarget D.toDissection σ
      model := D.model.relabel σ
      tiles_congruent := fun i => (D.tiles_congruent i).relabel σ }
  have hTa := Row2.angleAt_comp D.target D'.target σ (fun k => rfl)
  have hMa := Row2.angleAt_comp D.model D'.model σ (fun k => rfl)
  have hsim' : ∀ k, D'.target.angleAt k = D'.model.angleAt k ∧
      D'.target.oppLen k = μ * D'.model.oppLen k := by
    intro k
    rw [(hTa k).1, (hMa k).1, (hTa k).2, (hMa k).2]
    exact hsim (σ k)
  refine Row2.theoremS_sorted D' μ hsim' hN hN4 ?_ ?_ ?_ ?_
  · rw [(hMa 0).1, (hMa 1).1]; exact h01
  · rw [(hMa 1).1, (hMa 2).1]; exact h12
  · intro k
    rw [(hMa 1).1, (hMa 0).1]
    exact hE (σ 0) (σ 1) (σ.injective.ne (by decide)) k
  · intro k k' hkk'
    rw [(hMa k).2, (hMa k').2]
    exact hscal _ _ (σ.injective.ne hkk')

theorem Row2.theoremS_perm (D : CongruentDissection N) (μ : ℝ) (τ : Equiv.Perm (Fin 3))
    (hsim : ∀ k, D.target.angleAt k = D.model.angleAt (τ k) ∧
      D.target.oppLen k = μ * D.model.oppLen (τ k))
    (hN : N.Prime) : (HMod.hMod (N) (4)) ≠ 3 ∨ N = 3 := by
  have hMa := Row2.angleAt_comp D.model (D.relabelModel τ).model τ (fun k => rfl)
  refine Row2.theoremS (D.relabelModel τ) μ (fun k => ?_) hN
  rw [(hMa k).1, (hMa k).2]
  exact hsim k

end Erdos634.Geometry
end PackMod_35_04

section PackMod_35_05
open scoped Classical
open Erdos634.Geometry

namespace Erdos634.Draft.CutGen

theorem cut_carrier (T T1 T2 : Tri) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1)
    (h1 : T1.pts 0 = T.pts 0) (h2 : T1.pts 1 = T.pts 1)
    (h3 : T1.pts 2 = AffineMap.lineMap (T.pts 1) (T.pts 2) t)
    (g1 : T2.pts 0 = T.pts 0) (g2 : T2.pts 1 = AffineMap.lineMap (T.pts 1) (T.pts 2) t)
    (g3 : T2.pts 2 = T.pts 2) :
    T1.carrier ∪ T2.carrier = T.carrier ∧
      Disjoint (interior T1.carrier) (interior T2.carrier) := by
  have hP : AffineMap.lineMap (T.pts 1) (T.pts 2) t
      = (0 : ℝ) • T.pts 0 + (1 - t) • T.pts 1 + t • T.pts 2 := by
    rw [AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add, zero_smul, zero_add, smul_sub, sub_smul, one_smul]
    abel
  have hPmem : AffineMap.lineMap (T.pts 1) (T.pts 2) t ∈ T.carrier :=
    Erdos634.CertGeom.mem_carrier_of_combo T _ ![0, 1 - t, t] (by simp) (by
      intro k; fin_cases k <;> simp <;> linarith) (by simpa using hP)
  have hvert : ∀ k, T.pts k ∈ T.carrier := fun k => subset_convexHull ℝ _ ⟨k, rfl⟩
  have hconv : Convex ℝ T.carrier := convex_convexHull ℝ _
  have hsub1 : T1.carrier ⊆ T.carrier := by
    refine convexHull_min ?_ hconv
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact h1 ▸ hvert 0
    · exact h2 ▸ hvert 1
    · exact h3 ▸ hPmem
  have hsub2 : T2.carrier ⊆ T.carrier := by
    refine convexHull_min ?_ hconv
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact g1 ▸ hvert 0
    · exact g2 ▸ hPmem
    · exact g3 ▸ hvert 2
  refine ⟨?_, ?_⟩
  · refine Set.Subset.antisymm (Set.union_subset hsub1 hsub2) ?_
    · intro x hx
      rw [T.carrier_eq_nonneg_coord] at hx
      have hx' : ∀ i, 0 ≤ T.basis.coord i x := hx
      set u0 := T.basis.coord 0 x with hu0
      set u1 := T.basis.coord 1 x with hu1
      set u2 := T.basis.coord 2 x with hu2
      have hsum : u0 + u1 + u2 = 1 := by
        have := T.basis.sum_coord_apply_eq_one x
        rwa [Fin.sum_univ_three] at this
      have hxeq : x = u0 • T.pts 0 + u1 • T.pts 1 + u2 • T.pts 2 := by
        have := T.basis.linear_combination_coord_eq_self x
        rw [Fin.sum_univ_three] at this
        exact this.symm
      by_cases hcase : u2 * (1 - t) ≤ u1 * t
      · left
        refine Erdos634.CertGeom.mem_carrier_of_combo T1 x ![u0, u1 - u2 * (1 - t) / t, u2 / t]
          (by simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; field_simp; linear_combination t * hsum) (by
            intro k; fin_cases k
            · simpa using hx' 0
            · show 0 ≤ u1 - u2 * (1 - t) / t
              have : u2 * (1 - t) / t ≤ u1 := by rw [div_le_iff₀ ht0]; linarith
              linarith
            · show 0 ≤ u2 / t
              exact div_nonneg (hx' 2) ht0.le) (by
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons]
            rw [h1, h2, h3, hP, hxeq]
            ext i
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            field_simp
            ring)
      · right
        push Not at hcase
        refine Erdos634.CertGeom.mem_carrier_of_combo T2 x ![u0, u1 / (1 - t), u2 - u1 * t / (1 - t)]
          (by simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; have : (1 - t) ≠ 0 := by linarith
              field_simp; linear_combination (1 - t) * hsum) (by
            intro k; fin_cases k
            · simpa using hx' 0
            · show 0 ≤ u1 / (1 - t)
              exact div_nonneg (hx' 1) (by linarith)
            · show 0 ≤ u2 - u1 * t / (1 - t)
              have : u1 * t / (1 - t) ≤ u2 := by rw [div_le_iff₀ (by linarith)]; linarith
              linarith) (by
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons]
            rw [g1, g2, g3, hP, hxeq]
            ext i
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            have : (1 - t) ≠ 0 := by linarith
            field_simp
            ring)
  · 
    have hcoord : ∀ i j : Fin 3, T.basis.coord i (T.pts j) = if i = j then 1 else 0 := by
      intro i j
      by_cases hij : i = j
      · subst hij; rw [if_pos rfl]; exact T.basis.coord_apply_eq i
      · rw [if_neg hij]; exact T.basis.coord_apply_ne hij
    set f : Plane →ᵃ[ℝ] ℝ := t • T.basis.coord 1 - (1 - t) • T.basis.coord 2 with hf
    have fapp : ∀ x, f x = t * T.basis.coord 1 x - (1 - t) * T.basis.coord 2 x := by
      intro x; simp [hf]
    have f0 : f (T.pts 0) = 0 := by rw [fapp, hcoord, hcoord]; simp
    have f1 : f (T.pts 1) = t := by rw [fapp, hcoord, hcoord]; simp
    have f2 : f (T.pts 2) = -(1 - t) := by rw [fapp, hcoord, hcoord]; simp
    have fP : f (AffineMap.lineMap (T.pts 1) (T.pts 2) t) = 0 := by
      rw [AffineMap.apply_lineMap, f1, f2, AffineMap.lineMap_apply]
      simp only [vsub_eq_sub, vadd_eq_add, smul_eq_mul]; ring
    have hflin : f.linear ≠ 0 := by
      intro h0
      have := f.linearMap_vsub (T.pts 1) (T.pts 0)
      rw [h0] at this
      simp only [LinearMap.zero_apply] at this
      rw [f1, f0, vsub_eq_sub, sub_zero] at this
      linarith
    have hT1 : ∀ x ∈ T1.carrier, -f x ≤ 0 := by
      refine Erdos634.CertGeom.le_of_forall_pts_le (t := T1) (-f) (c := 0) ?_
      intro k; fin_cases k
      · show -f (T1.pts 0) ≤ 0; rw [h1, f0]; simp
      · show -f (T1.pts 1) ≤ 0; rw [h2, f1]; linarith
      · show -f (T1.pts 2) ≤ 0; rw [h3, fP]; simp
    have hT2 : ∀ x ∈ T2.carrier, f x ≤ 0 := by
      refine Erdos634.CertGeom.le_of_forall_pts_le (t := T2) f (c := 0) ?_
      intro k; fin_cases k
      · show f (T2.pts 0) ≤ 0; rw [g1, f0]
      · show f (T2.pts 1) ≤ 0; rw [g2, fP]
      · show f (T2.pts 2) ≤ 0; rw [g3, f2]; linarith
    exact (Erdos634.CertGeom.interiors_disjoint_of_separating (t := T2) (u := T1) f hflin 0 hT2
      (fun x hx => by have := hT1 x hx; linarith)).symm

end Erdos634.Draft.CutGen
end PackMod_35_05

section PackMod_35_06
open scoped Classical
open Erdos634.Geometry Erdos634.Draft.LemmaCFigures

namespace Erdos634.Draft.LemmaCAssemble

noncomputable def cnt {N : ℕ} (D : CongruentDissection N) (θ : ℝ) (v : Plane) : ℕ :=
  ({i | (D.tile i).localAngle v = θ} : Finset (Fin N)).card

noncomputable def cfig {N : ℕ} (D : CongruentDissection N) (x : Fin 3 → ℝ) (j : Fin 3) : ℕ :=
  ∑ k : Fin 3, cnt D (x j) (D.target.pts k)

theorem lemmaC_geometric {N : ℕ} (D : CongruentDissection N) (α β γ : ℝ)
    (hmα : cornerAngle (D.model.pts 1) (D.model.pts 0) (D.model.pts 2) = α)
    (hmβ : cornerAngle (D.model.pts 2) (D.model.pts 1) (D.model.pts 0) = β)
    (hmγ : cornerAngle (D.model.pts 0) (D.model.pts 2) (D.model.pts 1) = γ)
    (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ)
    (hα0 : 0 < α) (hβ0 : 0 < β) (hγ0 : 0 < γ)
    (hαπ : α < Real.pi) (hβπ : β < Real.pi) (hγπ : γ < Real.pi)
    (hirr : ∃ i, ¬ ∃ r : ℚ, ![α, β, γ] i = (r : ℝ) * Real.pi)
    (hne : ¬ (cfig D ![α, β, γ] 0 = 1 ∧ cfig D ![α, β, γ] 1 = 1 ∧ cfig D ![α, β, γ] 2 = 1)) :
    ∃ d : Fin 3 → ℤ, (∀ j, (cfig D ![α, β, γ] j : ℤ) = 1 + d j) ∧ (∀ j, -1 ≤ d j ∧ d j ≤ 2) ∧
      (∃ j, d j = -1) ∧ (∃ j, 0 < d j) ∧ 0 ≤ d 0 + d 1 + d 2 ∧
      (d 0 : ℝ) * α + d 1 * β + d 2 * γ = 0 := by
  have hpi := Real.pi_pos
  set x : Fin 3 → ℝ := ![α, β, γ] with hx
  have hsum : x 0 + x 1 + x 2 = Real.pi := by
    have := Erdos634.Geometry.cornerAngle_sum D.model
    simp only [hx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    linarith
  have hpos : ∀ i, 0 < x i := by intro i; fin_cases i <;> simp [hx, hα0, hβ0, hγ0]
  
  set s : Finset Plane := (cornerPts D.toDissection).filter (fun v => v ∉ Set.range D.target.pts)
    with hs
  have hF1 : ∀ v ∈ s, ∃ k : ℕ, (k = 1 ∨ k = 2) ∧
      (cnt D α v : ℝ) * α + (cnt D β v : ℝ) * β + (cnt D γ v : ℝ) * γ = (k : ℝ) * Real.pi := by
    intro v hv
    obtain ⟨hv1, hv2⟩ := Finset.mem_filter.mp hv
    exact vertex_figure_sum D α β γ hmα hmβ hmγ hαβ hαγ hβγ hα0 hβ0 hγ0 hαπ hβπ hγπ hv1 hv2
  choose! k hk hf using hF1
  
  have hcorner := fun kk => corner_figure D α β γ hmα hmβ hmγ hαβ hαγ hβγ hα0 hβ0 hγ0 hαπ hβπ hγπ kk
  
  have hxk : ∀ kk : Fin 3, cornerAngle (D.model.pts (kk + 1)) (D.model.pts kk)
      (D.model.pts (kk + 2)) = x kk := by
    intro kk; fin_cases kk
    · simpa [hx] using hmα
    · simpa [hx] using hmβ
    · simpa [hx] using hmγ
  have hxinj : ∀ a b : Fin 3, x a = x b → a = b := by
    intro a b h
    have hd : ∀ u v : ℝ, u = v → v = u → u ≠ v → False := fun u v h _ hn => hn h
    fin_cases a <;> fin_cases b <;> simp [hx] at h ⊢ <;> simp_all [eq_comm]
  
  have htotal : ∀ j : Fin 3, ∑ v ∈ cornerPts D.toDissection, cnt D (x j) v = N := by
    intro j
    have := congruentDissection_corner_balance D
      (fun a b h => hxinj a b (by rw [← hxk a, ← hxk b]; exact h)) j
      (by rw [hxk j]; exact (hpos j).ne')
      (by rw [hxk j]; fin_cases j <;> simp [hx] <;> linarith)
      (by rw [hxk j]; fin_cases j <;> simp [hx] <;> linarith)
    rw [hxk j] at this
    exact this
  have hcorn_mem : ∀ kk, D.target.pts kk ∈ cornerPts D.toDissection := fun kk => (hcorner kk).1
  have himg : (cornerPts D.toDissection).filter (fun v => v ∈ Set.range D.target.pts)
      = Finset.univ.image D.target.pts := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range]
    constructor
    · rintro ⟨_, kk, hkk⟩; exact ⟨kk, hkk⟩
    · rintro ⟨kk, rfl⟩; exact ⟨hcorn_mem kk, kk, rfl⟩
  have hsplit : ∀ j, ∑ v ∈ s, cnt D (x j) v + cfig D x j = N := by
    intro j
    have h1 := Finset.sum_filter_add_sum_filter_not (cornerPts D.toDissection)
      (fun v => v ∈ Set.range D.target.pts) (fun v => cnt D (x j) v)
    rw [himg, Finset.sum_image (fun a _ b _ hab => Erdos634.CertNode.pts_injective D.target hab),
      htotal j] at h1
    have h2 : cfig D x j = ∑ kk : Fin 3, cnt D (x j) (D.target.pts kk) := rfl
    have h3 : s = (cornerPts D.toDissection).filter (fun v => ¬ v ∈ Set.range D.target.pts) := rfl
    rw [h3]; omega
  have e0 := (hcorner 0).2
  have e1 := (hcorner 1).2
  have e2 := (hcorner 2).2
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at e0 e1 e2
  have hT := Erdos634.Geometry.cornerAngle_sum D.target
  have hc3 : 3 ≤ cfig D x 0 + cfig D x 1 + cfig D x 2 := by
    obtain ⟨-, a0⟩ := e0
    obtain ⟨-, a1⟩ := e1
    obtain ⟨-, a2⟩ := e2
    simp only [cfig, cnt, Fin.sum_univ_three, hx, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    omega
  have hc : (cfig D x 0 : ℝ) * x 0 + cfig D x 1 * x 1 + cfig D x 2 * x 2 = Real.pi := by
    obtain ⟨b0, -⟩ := e0
    obtain ⟨b1, -⟩ := e1
    obtain ⟨b2, -⟩ := e2
    simp only [cfig, cnt, Fin.sum_univ_three, hx, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    push_cast
    linarith
  have hf' : ∀ v ∈ s, (cnt D (x 0) v : ℝ) * x 0 + (cnt D (x 1) v : ℝ) * x 1
      + (cnt D (x 2) v : ℝ) * x 2 = (k v : ℝ) * Real.pi := by
    intro v hv
    have := (hf v hv)
    simpa [hx] using this
  obtain ⟨d, hd1, hd2, hd3, hd4, hd5, hd6⟩ := Erdos634.Draft.LemmaCArith.lemmaC_arith x hpos hsum
    hirr (fun j => cfig D x j) hc3 hc hne s (fun v j => cnt D (x j) v) k (fun v hv => hk v hv)
    hf' N hsplit
  refine ⟨d, hd1, hd2, hd3, hd4, hd5, ?_⟩
  simpa [hx] using hd6

end Erdos634.Draft.LemmaCAssemble
end PackMod_35_06

section PackMod_35_07
open scoped Classical

namespace Erdos634.Geometry

open Erdos634.NormalPosition in

noncomputable def CongruentDissection.relabelTarget' {N : ℕ} (D : CongruentDissection N)
    (σ : Equiv.Perm (Fin 3)) : CongruentDissection N :=
  { toDissection := relabelTarget D.toDissection σ, model := D.model,
    tiles_congruent := D.tiles_congruent }

private theorem cA (p q r : Plane) : cornerAngle p q r = cornerAngle r q p :=
  EuclideanGeometry.angle_comm (V := Plane) p q r

theorem Row4.not_prime_any_label {N : ℕ} (D : CongruentDissection N) {α a b c : ℝ}
    (hα : ¬ ∃ r : ℚ, α = (r : ℝ) * Real.pi) (h : D.model.TwoAlphaData α a b c)
    {i j : Fin 3} (hij : i ≠ j) (hi : D.target.angleAt i = α) (hj : D.target.angleAt j = α) :
    ¬ N.Prime := by
  have key : ∀ σ : Equiv.Perm (Fin 3),
      (D.relabelTarget' σ).target.angleAt 0 = α → (D.relabelTarget' σ).target.angleAt 1 = α →
      ¬ N.Prime := fun σ h0 h1 => Row4.not_prime (D.relabelTarget' σ) hα h h0 h1
  
  have p01 : D.target.angleAt 0 = α → D.target.angleAt 1 = α → ¬ N.Prime := fun h0 h1 =>
    key 1 (by simpa [CongruentDissection.relabelTarget', Erdos634.NormalPosition.relabelTri,
        Tri.angleAt] using h0)
      (by simpa [CongruentDissection.relabelTarget', Erdos634.NormalPosition.relabelTri,
        Tri.angleAt] using h1)
  have p02 : D.target.angleAt 0 = α → D.target.angleAt 2 = α → ¬ N.Prime := fun h0 h2 =>
    key (Equiv.swap 1 2)
      (by
        have := h0; simp only [Tri.angleAt] at this ⊢
        simp [CongruentDissection.relabelTarget', Erdos634.NormalPosition.relabelTri,
          Equiv.swap_apply_of_ne_of_ne] at this ⊢
        rw [cA]; simpa using this)
      (by
        have := h2; simp only [Tri.angleAt] at this ⊢
        simp [CongruentDissection.relabelTarget', Erdos634.NormalPosition.relabelTri,
          Equiv.swap_apply_of_ne_of_ne] at this ⊢
        rw [cA]; simpa using this)
  have p12 : D.target.angleAt 1 = α → D.target.angleAt 2 = α → ¬ N.Prime := fun h1 h2 =>
    key (Equiv.swap 0 2)
      (by
        have := h2; simp only [Tri.angleAt] at this ⊢
        simp [CongruentDissection.relabelTarget', Erdos634.NormalPosition.relabelTri,
          Equiv.swap_apply_of_ne_of_ne] at this ⊢
        rw [cA]; simpa using this)
      (by
        have := h1; simp only [Tri.angleAt] at this ⊢
        simp [CongruentDissection.relabelTarget', Erdos634.NormalPosition.relabelTri,
          Equiv.swap_apply_of_ne_of_ne] at this ⊢
        rw [cA]; simpa using this)
  fin_cases i <;> fin_cases j <;> simp at hij
  · exact p01 hi hj
  · exact p02 hi hj
  · exact p01 hj hi
  · exact p12 hi hj
  · exact p02 hj hi
  · exact p12 hj hi

end Erdos634.Geometry
end PackMod_35_07

