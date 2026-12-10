import Conjectures.Erdos.P634.Part03
import Conjectures.Erdos.P634.Part17
import Conjectures.Erdos.P634.Part27
import Conjectures.Erdos.P634.Part40
import Conjectures.Erdos.P634.Part41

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

section PackMod_42_01
namespace Erdos634.E1BaseWord

open Erdos634.Geometry Erdos634.CertCoord Erdos634.MarchKillsFan Erdos634.MarchSlots
  Erdos634.MarchInduction Erdos634.MarchKills Erdos634.BaseBetaTargetCoord Erdos634.MarchCompose
  Erdos634.RunPartition Erdos634.RunPartition.CSlot Erdos634.WallEndpoints Erdos634.BaseChain
  Erdos634.Placement Erdos634.OrientBridge Erdos634.ChainInstance Erdos634.TilePlacement
  Erdos634.Geometry.Dissection Set

noncomputable def negY : Plane →ₗ[ℝ] ℝ where
  toFun p := -(p 1)
  map_add' := by intro a b; simp only [PiLp.add_apply]; ring
  map_smul' := by intro c a; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

noncomputable def xco : Plane →ₗ[ℝ] ℝ where
  toFun p := p 0
  map_add' := by intro a b; simp only [PiLp.add_apply]
  map_smul' := by intro c a; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]

@[simp] theorem negY_apply (p : Plane) : negY p = -(p 1) := rfl
@[simp] theorem xco_apply (p : Plane) : xco p = p 0 := rfl

noncomputable def gY : Plane →ᵃ[ℝ] ℝ := negY.toAffineMap

@[simp] theorem gY_apply (p : Plane) : gY p = -(p 1) := rfl
theorem gY_linear : gY.linear = negY := rfl

theorem negY_ne_zero : negY ≠ 0 := by
  intro h
  have := congrArg (fun F : Plane →ₗ[ℝ] ℝ => F (mkPt 0 1)) h
  simp at this

theorem hker_base : ∀ v : Plane, gY.linear v = 0 → xco v = 0 → v = 0 := by
  intro v h1 h2
  rw [gY_linear, negY_apply] at h1
  rw [xco_apply] at h2
  exact plane_ext (by simpa using h2) (by simp; linarith)

theorem eq_mkPt_of_y_zero {p : Plane} (h : p 1 = 0) : p = mkPt (p 0) 0 :=
  plane_ext (by simp) (by simp [h])

theorem hiso_base : ∀ p q : Plane, gY p = 0 → gY q = 0 → dist p q = |xco p - xco q| := by
  intro p q hp hq
  rw [gY_apply, neg_eq_zero] at hp hq
  have h := dist_sq_pts p q
  rw [hp, hq, sub_zero] at h
  simp only [xco_apply]
  rw [← Real.sqrt_sq dist_nonneg, h, zero_pow two_ne_zero, add_zero, Real.sqrt_sq_eq_abs]

theorem lineMap_base (L t : ℝ) :
    AffineMap.lineMap (mkPt 0 0) (mkPt L 0) t = mkPt (t * L) 0 := by
  rw [lineMap_mkPt]; exact mkPt_congr (by ring) (by ring)

theorem mem_base_segment_iff {L : ℝ} (hL : 0 < L) (y : Plane) :
    y ∈ segment ℝ (mkPt 0 0) (mkPt L 0) ↔ y 1 = 0 ∧ 0 ≤ y 0 ∧ y 0 ≤ L := by
  rw [segment_eq_image_lineMap]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    rw [lineMap_base]
    refine ⟨by simp, by simp; positivity, by simp; nlinarith⟩
  · rintro ⟨h1, h0, hL'⟩
    refine ⟨y 0 / L, ⟨by positivity, by rw [div_le_one hL]; exact hL'⟩, ?_⟩
    rw [lineMap_base, div_mul_cancel₀ _ hL.ne']
    exact (eq_mkPt_of_y_zero h1).symm

theorem edgeWest_edgeEast_pts {N : ℕ} (D : Dissection N) (dir : Plane →ₗ[ℝ] ℝ)
    (e : Fin N × Fin 3) :
    (edgeWest D dir e = (D.tile e.1).pts e.2 ∧ edgeEast D dir e = (D.tile e.1).pts (e.2 + 1)) ∨
    (edgeWest D dir e = (D.tile e.1).pts (e.2 + 1) ∧ edgeEast D dir e = (D.tile e.1).pts e.2) := by
  classical
  unfold edgeWest edgeEast
  split
  · left; exact ⟨rfl, rfl⟩
  · right; exact ⟨rfl, rfl⟩

theorem base_chain {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ) :
    ∃ (n : ℕ) (X : ℕ → ℝ), 0 < n ∧ X 0 = 0 ∧ X n = baseLen 1 f ∧
      (∀ m, m < n → X (m + 1) - X m = f ∨ X (m + 1) - X m = f ^ 2 - 1 ∨
        X (m + 1) - X m = f ^ 2) ∧
      (∀ m, m < n → ∃ (i : Fin N) (k k' : Fin 3), k ≠ k' ∧
        (D.tile i).pts k = mkPt (X m) 0 ∧ (D.tile i).pts k' = mkPt (X (m + 1)) 0) := by
  classical
  have hf1 : 1 < f := by linarith
  have hN : 0 < N := D.toDissection.pos
  have hL := baseLen_pos one_pos hf1
  have hH := height_pos one_pos hf1
  
  have hwall : ∀ y ∈ D.target.carrier, gY y ≤ 0 := by
    intro y hy
    rw [htgt] at hy
    have := target_height_nonneg one_pos hf1 y hy
    rw [gY_apply]; linarith
  have hab : (mkPt 0 0 : Plane) ≠ mkPt (baseLen 1 f) 0 := mkPt_ne_of_fst hL.ne
  have hdirab : xco (mkPt 0 0) ≤ xco (mkPt (baseLen 1 f) 0) := by
    simp only [xco_apply, mkPt_zero]; exact hL.le
  have hbase : segment ℝ (mkPt 0 0) (mkPt (baseLen 1 f) 0) ⊆ frontier D.target.carrier := by
    intro y hy
    obtain ⟨h1, h0, hL'⟩ := (mem_base_segment_iff hL y).mp hy
    rw [htgt, eq_mkPt_of_y_zero h1]
    exact base_point_mem_frontier hf1 h0 hL'
  have hline : ∀ y ∈ segment ℝ (mkPt 0 0) (mkPt (baseLen 1 f) 0), gY y = 0 := by
    intro y hy
    obtain ⟨h1, -, -⟩ := (mem_base_segment_iff hL y).mp hy
    rw [gY_apply, h1, neg_zero]
  have hface : ∀ y ∈ D.target.carrier, gY y = 0 →
      y ∈ segment ℝ (mkPt 0 0) (mkPt (baseLen 1 f) 0) := by
    intro y hy hgy
    rw [gY_apply, neg_eq_zero] at hgy
    rw [htgt] at hy
    have hl := leftFunctional_carrier one_pos hf1 y hy
    have hr := rightFunctional_carrier one_pos hf1 y hy
    rw [hgy, mul_zero, sub_zero] at hl hr
    refine (mem_base_segment_iff hL y).mpr ⟨hgy, ?_, ?_⟩
    · by_contra h; push Not at h; nlinarith
    · by_contra h; push Not at h; nlinarith
  have hthird := hthird_general D.toDissection gY 0 (by rw [gY_linear]; exact negY_ne_zero) hwall
  obtain ⟨E, n, hneq, hn0, hwest, heast, hjunc, hmem, -, -, -, -, -⟩ :=
    chain_endpoints hN D.toDissection gY 0 xco hker_base hwall (mkPt 0 0) (mkPt (baseLen 1 f) 0)
      hab hdirab hbase hline hface hthird
  
  have hW0 : ∀ m, m < n → (edgeWest D.toDissection xco (E m)) 1 = 0 ∧
      (edgeEast D.toDissection xco (E m)) 1 = 0 := by
    intro m hm
    obtain ⟨hw1, hw2⟩ := (mem_wallList D.toDissection gY 0 (E m)).mp (hmem m hm)
    rw [gY_apply, neg_eq_zero] at hw1 hw2
    rcases edgeWest_edgeEast_pts D.toDissection xco (E m) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact ⟨hw1, hw2⟩
    · rw [h1, h2]; exact ⟨hw2, hw1⟩
  have hWeq : ∀ m, m < n → edgeWest D.toDissection xco (E m)
      = mkPt (edgePos D.toDissection xco (E m)) 0 := by
    intro m hm
    rw [← dir_edgeWest, xco_apply]
    exact eq_mkPt_of_y_zero (hW0 m hm).1
  have hEeq : ∀ m, m < n → edgeEast D.toDissection xco (E m)
      = mkPt (edgeEnd D.toDissection xco (E m)) 0 := by
    intro m hm
    rw [← dir_edgeEast, xco_apply]
    exact eq_mkPt_of_y_zero (hW0 m hm).2
  have hlen : ∀ m, m < n → edgeEnd D.toDissection xco (E m) - edgePos D.toDissection xco (E m)
      = dist ((D.tile (E m).1).pts (E m).2) ((D.tile (E m).1).pts ((E m).2 + 1)) := by
    intro m hm
    obtain ⟨hw1, hw2⟩ := (mem_wallList D.toDissection gY 0 (E m)).mp (hmem m hm)
    rw [hiso_base _ _ hw1 hw2]
    show _ = |xco ((D.tile (E m).1).pts (E m).2) - xco ((D.tile (E m).1).pts ((E m).2 + 1))|
    unfold edgeEnd edgePos
    rcases le_total (xco ((D.tile (E m).1).pts (E m).2))
        (xco ((D.tile (E m).1).pts ((E m).2 + 1))) with h | h
    · rw [min_eq_left h, max_eq_right h, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (by linarith)]
  set X : ℕ → ℝ := fun m => if m < n then edgePos D.toDissection xco (E m) else baseLen 1 f
    with hXdef
  have hXlt : ∀ m, m < n → X m = edgePos D.toDissection xco (E m) := fun m hm => if_pos hm
  have hXsucc : ∀ m, m < n → X (m + 1) = edgeEnd D.toDissection xco (E m) := by
    intro m hm
    rcases Nat.lt_or_ge (m + 1) n with h | h
    · rw [hXlt _ h, ← dir_edgeWest, ← hjunc m h, dir_edgeEast]
    · have hmn : m = n - 1 := by omega
      show (if m + 1 < n then _ else baseLen 1 f) = _
      rw [if_neg (by omega), ← dir_edgeEast, hmn, heast, xco_apply, mkPt_zero]
  refine ⟨n, X, hn0, ?_, ?_, ?_, ?_⟩
  · rw [hXlt 0 hn0, ← dir_edgeWest, hwest, xco_apply, mkPt_zero]
  · show (if n < n then _ else baseLen 1 f) = _
    rw [if_neg (lt_irrefl n)]
  · intro m hm
    rw [hXsucc m hm, hXlt m hm, hlen m hm]
    exact edge_length_cases D hM (E m).1 (E m).2
  · intro m hm
    have hne := fin3_succ_ne (E m).2
    rcases edgeWest_edgeEast_pts D.toDissection xco (E m) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨(E m).1, (E m).2, (E m).2 + 1, hne.2.1.symm, ?_, ?_⟩
      · rw [← h1, hWeq m hm, hXlt m hm]
      · rw [← h2, hEeq m hm, hXsucc m hm]
    · refine ⟨(E m).1, (E m).2 + 1, (E m).2, hne.2.1, ?_, ?_⟩
      · rw [← h1, hWeq m hm, hXlt m hm]
      · rw [← h2, hEeq m hm, hXsucc m hm]

theorem chain_sum {n : ℕ} (hn : 0 < n) (X : ℕ → ℝ) :
    ∑ m ∈ Finset.range n, (X (m + 1) - X m) = X n - X 0 := by
  have := Erdos634.ChainWalk.telescope n hn X (fun m => X (m + 1)) (fun _ _ => rfl)
  rw [this]; show X (n - 1 + 1) - X 0 = X n - X 0; rw [Nat.sub_add_cancel hn]

theorem base_counts_of_chain {f : ℝ} {n₀ : ℕ} (hn : (n₀ : ℝ) = f) (hn3 : 3 ≤ n₀)
    {n : ℕ} (hn0 : 0 < n) (X : ℕ → ℝ) (hX0 : X 0 = 0) (hXn : X n = baseLen 1 f)
    (hℓ : ∀ m, m < n → X (m + 1) - X m = f ∨ X (m + 1) - X m = f ^ 2 - 1 ∨
        X (m + 1) - X m = f ^ 2) :
    ((Finset.range n).filter (fun m => X (m + 1) - X m = f ^ 2 - 1)).card = 1 ∧
    ((((Finset.range n).filter (fun m => X (m + 1) - X m = f)).card = 0 ∧
        ((Finset.range n).filter (fun m => X (m + 1) - X m = f ^ 2)).card = 2) ∨
      (((Finset.range n).filter (fun m => X (m + 1) - X m = f)).card = n₀ ∧
        ((Finset.range n).filter (fun m => X (m + 1) - X m = f ^ 2)).card = 1) ∨
      (((Finset.range n).filter (fun m => X (m + 1) - X m = f)).card = 2 * n₀ ∧
        ((Finset.range n).filter (fun m => X (m + 1) - X m = f ^ 2)).card = 0)) := by
  classical
  subst hn
  have hf : (3:ℝ) ≤ n₀ := by exact_mod_cast hn3
  have h1 : (n₀ : ℝ) ≠ (n₀ : ℝ) ^ 2 - 1 := by nlinarith
  have h2 : (n₀ : ℝ) ≠ (n₀ : ℝ) ^ 2 := by nlinarith
  have h3 : (n₀ : ℝ) ^ 2 - 1 ≠ (n₀ : ℝ) ^ 2 := by linarith
  have hwalk := Erdos634.ChainWalk.chain_walk n hn0 X (fun m => X (m + 1)) (n₀ : ℝ)
    ((n₀ : ℝ) ^ 2 - 1) ((n₀ : ℝ) ^ 2) h1 h2 h3 (fun _ _ => rfl)
    (fun m hm => by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hℓ m (Finset.mem_range.mp hm))
  rw [show n - 1 + 1 = n by omega, hXn, hX0, baseLen_one, sub_zero] at hwalk
  set na := ((Finset.range n).filter (fun m => X (m + 1) - X m = (n₀ : ℝ))).card
  set nb := ((Finset.range n).filter (fun m => X (m + 1) - X m = (n₀ : ℝ) ^ 2 - 1)).card
  set nc := ((Finset.range n).filter (fun m => X (m + 1) - X m = (n₀ : ℝ) ^ 2)).card
  have hint : (na : ℤ) * n₀ + (nb : ℤ) * ((n₀ : ℤ) ^ 2 - 1) + (nc : ℤ) * (n₀ : ℤ) ^ 2
      = 3 * (n₀ : ℤ) ^ 2 - 1 := by
    have : ((na : ℤ) * n₀ + (nb : ℤ) * ((n₀ : ℤ) ^ 2 - 1) + (nc : ℤ) * (n₀ : ℤ) ^ 2 : ℤ)
        = ((3 * (n₀ : ℤ) ^ 2 - 1 : ℤ) : ℝ) := by
      push_cast; linarith [hwalk]
    exact_mod_cast this
  obtain ⟨hb, hcases⟩ := Erdos634.BaseCountsE1.base_counts n₀ na nb nc (by exact_mod_cast hn3)
    (by positivity) (by positivity) (by positivity) hint
  refine ⟨by exact_mod_cast hb, ?_⟩
  rcases hcases with ⟨ha, hc⟩ | ⟨ha, hc⟩ | ⟨ha, hc⟩
  · left; exact ⟨by exact_mod_cast ha, by exact_mod_cast hc⟩
  · right; left; exact ⟨by exact_mod_cast ha, by exact_mod_cast hc⟩
  · right; right; exact ⟨by exact_mod_cast ha, by exact_mod_cast hc⟩

theorem beta_eq_modelBeta {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (hM : ModelData D f α β γ) : β = modelBeta 1 f := by
  have hf1 : 1 < f := by linarith
  have hf0 : (0:ℝ) < f := by linarith
  have hs0 : dist (D.model.pts 1) (D.model.pts 2) = f := hM.hs0
  have hs1 : dist (D.model.pts 2) (D.model.pts 0) = f ^ 2 - 1 := hM.hs1
  have hs2 : dist (D.model.pts 0) (D.model.pts 1) = f ^ 2 := hM.hs2
  have hcos := Erdos634.AngleThreshold.cos_of_sides (D.model.pts 2) (D.model.pts 1) (D.model.pts 0)
    (by rw [dist_comm, hs0]; exact hf0.ne') (by rw [hs2]; positivity)
  rw [hM.hβ', dist_comm (D.model.pts 2), hs0, hs2, hs1] at hcos
  have hb := cos_modelBeta one_pos hf1
  rw [← hM.hβ']
  refine cornerAngle_eq_of_cos (modelBeta_mem one_pos hf1).1.le
    (by linarith [(modelBeta_mem one_pos hf1).2, Real.pi_pos]) ?_
  rw [hM.hβ', hcos, hb, baseLen_one]
  field_simp
  ring

theorem distinct_of_angleData {α β γ : ℝ} (hA : AngleData α β γ) :
    α ≠ β ∧ α ≠ γ ∧ α ≠ Real.pi ∧ α ≠ 0 ∧ β ≠ γ ∧ β ≠ Real.pi ∧ β ≠ 0 ∧ β ≠ 2 * Real.pi ∧
      γ ≠ Real.pi ∧ γ ≠ 0 ∧ Real.pi ≠ 0 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    distinct_of_pos_ne hA.hα hA.hβ hA.hαβ hA.hγdef hA.hrel
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_, h8, h9, h10⟩
  have := hA.hrel; have := hA.hα; have := Real.pi_pos
  intro h; linarith

theorem corner_tile_beta {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    (hA : AngleData α β γ) {i : Fin N} {k : Fin 3} (hk : (D.tile i).pts k = mkPt 0 0) :
    (D.tile i).localAngle (mkPt 0 0) = β := by
  have hf1 : 1 < f := by linarith
  obtain ⟨hαβ, hαγ, hαπ, hα0, hβγ, hβπ, hβ0, hβ2π, hγπ, hγ0, hπ0⟩ := distinct_of_angleData hA
  have hcorner : cornerAngle (D.target.pts (0 + 1)) (D.target.pts 0) (D.target.pts (0 + 2)) = β := by
    rw [htgt, beta_eq_modelBeta D hf hM]
    exact cornerAngle_base₀ one_pos hf1
  obtain ⟨i₀, j₀, hij, hang, huniq⟩ := congruentDissection_base_corner_tile_vertex D α β γ hαβ hαγ
    hαπ hα0 hβγ hβπ hβ0 hβ2π hγπ hγ0 hπ0 hA.hγdef hA.hrel hA.hirr hM.hα' hM.hβ' hM.hγ' 0 hcorner
  have h0 : D.target.pts 0 = mkPt 0 0 := by rw [htgt]; rfl
  rw [h0] at hang huniq
  have hi : i = i₀ := huniq i (by rw [← hk]; exact subset_convexHull ℝ _ ⟨k, rfl⟩)
  rw [hi]; exact hang

theorem corner_tile_beta' {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    (hA : AngleData α β γ) {i : Fin N} {k : Fin 3}
    (hk : (D.tile i).pts k = mkPt (baseLen 1 f) 0) :
    (D.tile i).localAngle (mkPt (baseLen 1 f) 0) = β := by
  have hf1 : 1 < f := by linarith
  obtain ⟨hαβ, hαγ, hαπ, hα0, hβγ, hβπ, hβ0, hβ2π, hγπ, hγ0, hπ0⟩ := distinct_of_angleData hA
  have hcorner : cornerAngle (D.target.pts (1 + 1)) (D.target.pts 1) (D.target.pts (1 + 2)) = β := by
    rw [htgt, beta_eq_modelBeta D hf hM]
    have h := cornerAngle_base₁ one_pos hf1
    rwa [show ((1 : Fin 3) + 1) = 2 by decide, show ((1 : Fin 3) + 2) = 0 by decide]
  obtain ⟨i₀, j₀, hij, hang, huniq⟩ := congruentDissection_base_corner_tile_vertex D α β γ hαβ hαγ
    hαπ hα0 hβγ hβπ hβ0 hβ2π hγπ hγ0 hπ0 hA.hγdef hA.hrel hA.hirr hM.hα' hM.hβ' hM.hγ' 1 hcorner
  have h1 : D.target.pts 1 = mkPt (baseLen 1 f) 0 := by rw [htgt]; rfl
  rw [h1] at hang huniq
  have hi : i = i₀ := huniq i (by rw [← hk]; exact subset_convexHull ℝ _ ⟨k, rfl⟩)
  rw [hi]; exact hang

theorem edge_at_beta_vertex {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (hM : ModelData D f α β γ) (hA : AngleData α β γ) {i : Fin N} {k k' : Fin 3} (hkk : k ≠ k')
    (hβ : (D.tile i).localAngle ((D.tile i).pts k) = β) :
    dist ((D.tile i).pts k) ((D.tile i).pts k') = f ∨
    dist ((D.tile i).pts k) ((D.tile i).pts k') = f ^ 2 := by
  obtain ⟨k₀, hk₀, -, hsides⟩ := beta_corner_data D hf hM hA hβ
  have hkk₀ : k₀ = k := (D.tile i).indep.injective hk₀
  subst hkk₀
  have hcov : ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ b = a + 2 := by decide
  rcases hcov k₀ k' hkk with rfl | rfl
  · rcases hsides with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h
  · rcases hsides with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inr h
    · exact Or.inl h

theorem first_edge_not_b {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    (hA : AngleData α β γ) {i : Fin N} {k k' : Fin 3} (hkk : k ≠ k')
    (hk : (D.tile i).pts k = mkPt 0 0) {x : ℝ} (hk' : (D.tile i).pts k' = mkPt x 0) :
    x = f ∨ x = f ^ 2 := by
  have hβ : (D.tile i).localAngle ((D.tile i).pts k) = β := by
    rw [hk]; exact corner_tile_beta D hf htgt hM hA hk
  have h := edge_at_beta_vertex D hf hM hA hkk hβ
  have hx : 0 ≤ x := by
    have := pts_mem_target D.toDissection i k'
    rw [hk', htgt] at this
    have := leftFunctional_carrier one_pos (by linarith) _ this
    simp only [mkPt_zero, mkPt_one, mul_zero, sub_zero] at this
    have hH := height_pos one_pos (by linarith : 1 < f)
    by_contra hc; push Not at hc; nlinarith
  rw [hk, hk', show x = 0 + x by ring, dist_mkPt_base 0 x hx] at h
  rcases h with h | h
  · left; linarith
  · right; linarith

theorem last_edge_not_b {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    (hA : AngleData α β γ) {i : Fin N} {k k' : Fin 3} (hkk : k ≠ k') {x : ℝ}
    (hk : (D.tile i).pts k = mkPt x 0) (hk' : (D.tile i).pts k' = mkPt (baseLen 1 f) 0) :
    baseLen 1 f - x = f ∨ baseLen 1 f - x = f ^ 2 := by
  have hβ : (D.tile i).localAngle ((D.tile i).pts k') = β := by
    rw [hk']; exact corner_tile_beta' D hf htgt hM hA hk'
  have h := edge_at_beta_vertex D hf hM hA hkk.symm hβ
  have hx : x ≤ baseLen 1 f := by
    have := pts_mem_target D.toDissection i k
    rw [hk, htgt] at this
    have := rightFunctional_carrier one_pos (by linarith) _ this
    simp only [mkPt_zero, mkPt_one, mul_zero, sub_zero] at this
    have hH := height_pos one_pos (by linarith : 1 < f)
    by_contra hc; push Not at hc; nlinarith
  rw [hk, hk', dist_comm, show baseLen 1 f = x + (baseLen 1 f - x) by ring,
    dist_mkPt_base x _ (by linarith)] at h
  rcases h with h | h
  · left; linarith
  · right; linarith

noncomputable def leftF (f : ℝ) (p : Plane) : ℝ := p 0 * height 1 f - baseLen 1 f / 2 * p 1

theorem leftF_A' {f : ℝ} (hf : 2 ≤ f) :
    leftF f (Apt' (f ^ 2) f) = -(height 1 f * f ^ 2 / (2 * (f ^ 2 - 1))) := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have hb : f ^ 2 - 1 ≠ 0 := (by nlinarith : (0:ℝ) < f ^ 2 - 1).ne'
  simp only [leftF, Apt', mkPt_zero, mkPt_one]; unfold apexH; rw [baseLen_one]; field_simp; ring

theorem leftF_A {f : ℝ} (hf : 2 ≤ f) : leftF f (Apt (f ^ 2) f) = 0 := by
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  simp only [leftF, Apt, mkPt_zero, mkPt_one, hC]; unfold apexH Erdos634.MarchCoords.dBG; rw [baseLen_one]
  field_simp; ring

theorem leftF_smul_add (f a b : ℝ) (p q : Plane) :
    leftF f (a • p + b • q) = a * leftF f p + b * leftF f q := by
  simp only [leftF, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem corner_ext_outside {N : ℕ} (D : CongruentDissection N) {f : ℝ} (hf : 2 ≤ f)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) :
    ∀ y ∈ openSegment ℝ (Apt' (f ^ 2) f) (Apt (f ^ 2) f), y ∉ D.target.carrier := by
  have hf1 : 1 < f := by linarith
  rintro y ⟨a, b, ha, hb, hab, rfl⟩ hmem
  rw [htgt] at hmem
  have h := leftFunctional_carrier one_pos hf1 _ hmem
  change 0 ≤ leftF f (a • Apt' (f ^ 2) f + b • Apt (f ^ 2) f) at h
  rw [leftF_smul_add, leftF_A' hf, leftF_A hf] at h
  have hb2 : (0:ℝ) < f ^ 2 - 1 := by nlinarith
  have hH := height_pos one_pos hf1
  have : 0 < height 1 f * f ^ 2 / (2 * (f ^ 2 - 1)) := by positivity
  nlinarith

theorem corner_bCapM_dies {N : ℕ} (D : CongruentDissection N) {f : ℝ} (hf : 2 ≤ f)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith))
    {l : Fin N} (hl : Set.range (D.tile l).pts = bCapMSet (f ^ 2) f) : False := by
  have hf1 : 1 < f := by linarith
  have hf0 : f ≠ 0 := (by linarith : (0:ℝ) < f).ne'
  have hb : (0:ℝ) < f ^ 2 - 1 := by nlinarith
  obtain ⟨k, hk⟩ := mem_range_of_eq hl
    (P := mkPt (f ^ 2 - (f ^ 2 - 1) - 1 / 2) (hB f)) (by simp [bCapMSet])
  have hmem := pts_mem_target D.toDissection l k
  rw [hk, htgt] at hmem
  have h := leftFunctional_carrier one_pos hf1 _ hmem
  simp only [mkPt_zero, mkPt_one] at h
  have e : (f ^ 2 - (f ^ 2 - 1) - 1 / 2) * height 1 f - baseLen 1 f / 2 * hB f
      = -(height 1 f * f ^ 2 / (f ^ 2 - 1)) := by
    simp only [hB]; unfold apexH; rw [baseLen_one]; field_simp; ring
  rw [e] at h
  have hH := height_pos one_pos hf1
  have : 0 < height 1 f * f ^ 2 / (f ^ 2 - 1) := by positivity
  linarith

theorem cslot_run_kill_outside {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    {n : ℕ} (hn : (n : ℝ) = f) (hn3 : 3 ≤ n)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    {x₀ : ℝ} (hx : f ^ 2 ≤ x₀) (hL : x₀ + f ≤ baseLen 1 f) {i l : Fin N}
    (hi : Set.range (D.tile i).pts = Set.range (cSlotTile (x₀ - f ^ 2) f (by linarith)).pts)
    {W : Plane} (hW : Fc f W < cc x₀ f)
    (hl : Set.range (D.tile l).pts = {Vpt x₀, Kpt x₀ f, W})
    (hout : ∀ y ∈ openSegment ℝ (Apt' x₀ f) (Apt x₀ f), y ∉ D.target.carrier) : False := by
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
  have hQ : ∀ e ∈ D.lineChain (Fc f) (cc x₀ f),
      ¬ Straddles ((D.tile e.1).edge e.2) (Apt' x₀ f) (Apt x₀ f) (Kpt x₀ f) :=
    fun e _ => not_straddles_of_outside D.toDissection hout e.1 e.2
  exact run_b_sub_a_dies D hM hn hn3 (Fc f) hF (cc x₀ f) hKA hFV hFA' hKopen hAopen hS hint hwall
    hP hQ (dist_K_A hf x₀)

theorem corner_bOverM_dies {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    {n : ℕ} (hn : (n : ℝ) = f) (hn3 : 3 ≤ n)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    {i l : Fin N}
    (hi : Set.range (D.tile i).pts = Set.range (cSlotTile (f ^ 2 - f ^ 2) f (by linarith)).pts)
    (hl : Set.range (D.tile l).pts = bOverMSet (f ^ 2) f) : False :=
  cslot_run_kill_outside D hf hn hn3 htgt hM le_rfl (by rw [baseLen_one]; nlinarith) hi
    (Fc_O_lt hf _) (by rw [hl, bOverMSet_eq]) (corner_ext_outside D hf htgt)

theorem corner_c_tile {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    (hA : AngleData α β γ) {i : Fin N} {k m : Fin 3} (hkm : k ≠ m)
    (hk : (D.tile i).pts k = mkPt 0 0) (hm : (D.tile i).pts m = mkPt (f ^ 2) 0) :
    Set.range (D.tile i).pts = Set.range (cSlotTile (f ^ 2 - f ^ 2) f (by linarith)).pts := by
  have hm' : (D.tile i).pts m = mkPt (0 + f ^ 2) 0 := by rw [hm, zero_add]
  rcases c_letter_tile D hf htgt hM hkm hk hm' with h | h
  · rw [h]; congr 3; ring
  · exfalso
    have hβ := corner_tile_beta D hf htgt hM hA hk
    have hα := (cSlot'_angles D hf hM h).1
    exact hA.hαβ (hα.symm.trans hβ)

theorem word_aba_dies {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    {n : ℕ} (hn : (n : ℝ) = f) (hn3 : 3 ≤ n)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    (hA : AngleData α β γ) {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : p + q = 2 * n)
    (hrun1 : LaysARun D f 0 p)
    {jb : Fin N} {kb mb : Fin 3} (hkmb : kb ≠ mb)
    (hkb : (D.tile jb).pts kb = mkPt (p * f) 0)
    (hmb : (D.tile jb).pts mb = mkPt (p * f + (f ^ 2 - 1)) 0)
    (hrun2 : LaysARun D f (p * f + (f ^ 2 - 1)) q) : False := by
  have hf1 : 1 < f := by linarith
  have hf0 : (0:ℝ) < f := by linarith
  have hb : (0:ℝ) < f ^ 2 - 1 := by nlinarith
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hsum : (p:ℝ) + q = 2 * f := by rw [← hn]; exact_mod_cast hpq
  have hL' := baseLen_one f
  have hfit : p * f + (f ^ 2 - 1) + q * f = baseLen 1 f := by
    rw [hL']; linear_combination f * hsum
  have hpf : f ≤ p * f := by nlinarith
  have hqf : f ≤ q * f := by nlinarith
  obtain ⟨-, ⟨i1, hi1⟩, -⟩ := first_run D hf htgt hM hA hp (by linarith) hrun1
  have hi1' : Set.range (D.tile i1).pts = Set.range (aTileBG (p * f - f) f hf1).pts := hi1
  obtain ⟨hjb, -⟩ := junction_a_b D hf htgt hM hA (x₀ := p * f) (by linarith) (by linarith)
    hi1' hkmb hkb hmb
  exact bslot'_then_run_dies D hf htgt hM hA (Y := p * f) (by linarith) hq hfit hrun2 hjb

theorem word_c_p0_dies {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    {n : ℕ} (hn : (n : ℝ) = f) (hn3 : 3 ≤ n)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    (hA : AngleData α β γ) {q r : ℕ} (hr : 1 ≤ r) (hqr : q + r = n)
    {jc : Fin N} {kc mc : Fin 3} (hkmc : kc ≠ mc)
    (hkc : (D.tile jc).pts kc = mkPt 0 0) (hmc : (D.tile jc).pts mc = mkPt (f ^ 2) 0)
    (hrun2 : LaysARun D f (f ^ 2) q)
    {jb : Fin N} {kb mb : Fin 3} (hkmb : kb ≠ mb)
    (hkb : (D.tile jb).pts kb = mkPt (f ^ 2 + q * f) 0)
    (hmb : (D.tile jb).pts mb = mkPt (f ^ 2 + q * f + (f ^ 2 - 1)) 0)
    (hrun3 : LaysARun D f (f ^ 2 + q * f + (f ^ 2 - 1)) r) : False := by
  have hf1 : 1 < f := by linarith
  have hf0 : (0:ℝ) < f := by linarith
  have hb : (0:ℝ) < f ^ 2 - 1 := by nlinarith
  have hc0 : (0:ℝ) < f ^ 2 := by positivity
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hqf : 0 ≤ (q:ℝ) * f := by positivity
  have hrf : f ≤ r * f := by nlinarith
  have hsum : (q:ℝ) + r = f := by rw [← hn]; exact_mod_cast hqr
  have hL' := baseLen_one f
  have hfit : f ^ 2 + q * f + (f ^ 2 - 1) + r * f = baseLen 1 f := by
    rw [hL']; linear_combination f * hsum
  have hc := corner_c_tile D hf htgt hM hA hkmc hkc hmc
  have hxL : f ^ 2 < baseLen 1 f := by linarith
  rcases Nat.eq_zero_or_pos q with hq0 | hq1
  · subst hq0
    simp only [Nat.cast_zero, zero_mul, add_zero] at hkb hmb hrun3 hfit
    rcases junction_c_b D hf htgt hM hA (x₀ := f ^ 2) hc0 hxL hc hkmb hkb hmb with
      ⟨-, l, -, -, -, -, hcap | hover⟩ | ⟨hjb, -⟩
    · exact corner_bCapM_dies D hf htgt hcap
    · exact corner_bOverM_dies D hf hn hn3 htgt hM hc hover
    · exact bslot'_then_run_dies D hf htgt hM hA (Y := f ^ 2) hc0 hr hfit hrun3 hjb
  · obtain ⟨ja, ka, ma, hkma, hka, hma⟩ := run_first D hq1 hrun2
    rcases junction_c_a D hf htgt hM hA (x₀ := f ^ 2) hc0 hxL hc hkma hka hma with
      ⟨-, l, -, -, -, -, hcap | hover⟩ | ⟨hja, -⟩
    · exact corner_bCapM_dies D hf htgt hcap
    · exact corner_bOverM_dies D hf hn hn3 htgt hM hc hover
    · exact bg_then_b_then_run_dies D hf htgt hM hA (x₀ := f ^ 2) hc0 hq1 hrun2 ⟨ja, hja⟩
        hkmb hkb hmb hr hfit hrun3

theorem cbc_bslot_dies {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    {n : ℕ} (hn : (n : ℝ) = f) (hn3 : 3 ≤ n)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    (hA : AngleData α β γ) {i j : Fin N}
    (hi : Set.range (D.tile i).pts = Set.range (cSlotTile (f ^ 2 - f ^ 2) f (by linarith)).pts)
    {kb mb : Fin 3} (hkmb : kb ≠ mb)
    (hkb : (D.tile j).pts kb = mkPt (f ^ 2) 0)
    (hmb : (D.tile j).pts mb = mkPt (f ^ 2 + (f ^ 2 - 1)) 0)
    (hj : Set.range (D.tile j).pts = Set.range (bSlotTile (f ^ 2) f (by linarith)).pts) :
    False := by
  have hf1 : 1 < f := by linarith
  have hc0 : (0:ℝ) < f ^ 2 := by positivity
  have hxL : f ^ 2 < baseLen 1 f := by rw [baseLen_one]; nlinarith
  rcases junction_c_b D hf htgt hM hA (x₀ := f ^ 2) hc0 hxL hi hkmb hkb hmb with
    ⟨-, l, -, -, -, -, hcap | hover⟩ | ⟨hj', -⟩
  · exact corner_bCapM_dies D hf htgt hcap
  · exact corner_bOverM_dies D hf hn hn3 htgt hM hi hover
  · rw [hj, range_bSlotTile, range_bSlotTile'] at hj'
    have hmem : mkPt (f ^ 2 - 1 / 2) (f / (f ^ 2 - 1) * apexH f) ∈
        ({mkPt (f ^ 2) 0, mkPt (f ^ 2 + (f ^ 2 - 1)) 0,
          mkPt (f ^ 2 + (f ^ 2 - 1) + 1 / 2) (f / (f ^ 2 - 1) * apexH f)} : Set Plane) := by
      rw [← hj']; simp
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h
    · exact absurd h (mkPt_ne_of_fst (by linarith))
    · exact absurd h (mkPt_ne_of_fst (by nlinarith))
    · exact absurd h (mkPt_ne_of_fst (by nlinarith))

theorem reflCD_pts {N : ℕ} (D : CongruentDissection N) {f : ℝ} (hf1 : 1 < f)
    (htgt : D.target = baseBetaTarget 1 f one_pos hf1) (t : Fin N) (k : Fin 3) :
    ((reflCD D hf1 htgt).tile t).pts k
      = (reflX (baseLen 1 f)).toAffineEquiv ((D.tile t).pts k) := rfl

theorem reflCD_pts_base {N : ℕ} (D : CongruentDissection N) {f : ℝ} (hf1 : 1 < f)
    (htgt : D.target = baseBetaTarget 1 f one_pos hf1) {t : Fin N} {k : Fin 3} {x : ℝ}
    (h : (D.tile t).pts k = mkPt x 0) :
    ((reflCD D hf1 htgt).tile t).pts k = mkPt (baseLen 1 f - x) 0 := by
  rw [reflCD_pts, h, reflX_toAffineEquiv_apply]

theorem laysARun_reflCD {N : ℕ} (D : CongruentDissection N) {f : ℝ} (hf1 : 1 < f)
    (htgt : D.target = baseBetaTarget 1 f one_pos hf1) {t : ℝ} {m : ℕ}
    (h : LaysARun D f t m) :
    LaysARun (reflCD D hf1 htgt) f (baseLen 1 f - t - m * f) m := by
  intro j hj
  obtain ⟨i, k, k', hkk, hk, hk'⟩ := h (m - 1 - j) (by omega)
  have hcast : ((m - 1 - j : ℕ) : ℝ) = m - 1 - j := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  refine ⟨i, k', k, hkk.symm, ?_, ?_⟩
  · rw [reflCD_pts_base D hf1 htgt hk', hcast]; exact mkPt_congr (by ring) rfl
  · rw [reflCD_pts_base D hf1 htgt hk, hcast]; exact mkPt_congr (by ring) rfl

theorem word_cbc_dies {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    {n : ℕ} (hn : (n : ℝ) = f) (hn3 : 3 ≤ n)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    (hA : AngleData α β γ)
    {i : Fin N} {ki mi : Fin 3} (hkmi : ki ≠ mi)
    (hki : (D.tile i).pts ki = mkPt 0 0) (hmi : (D.tile i).pts mi = mkPt (f ^ 2) 0)
    {j : Fin N} {kj mj : Fin 3} (hkmj : kj ≠ mj)
    (hkj : (D.tile j).pts kj = mkPt (f ^ 2) 0)
    (hmj : (D.tile j).pts mj = mkPt (f ^ 2 + (f ^ 2 - 1)) 0)
    {i' : Fin N} {ki' mi' : Fin 3} (hkmi' : ki' ≠ mi')
    (hki' : (D.tile i').pts ki' = mkPt (f ^ 2 + (f ^ 2 - 1)) 0)
    (hmi' : (D.tile i').pts mi' = mkPt (f ^ 2 + (f ^ 2 - 1) + f ^ 2) 0) : False := by
  have hf1 : 1 < f := by linarith
  have hc := corner_c_tile D hf htgt hM hA hkmi hki hmi
  rcases b_letter_tile D hf htgt hM hkmj hkj hmj with hj | hj
  · exact cbc_bslot_dies D hf hn hn3 htgt hM hA hc hkmj hkj hmj hj
  · have hL := baseLen_one f
    have hM' := reflCD_modelData D hf1 htgt hM
    have hki'' : ((reflCD D hf1 htgt).tile i').pts mi' = mkPt 0 0 := by
      rw [reflCD_pts_base D hf1 htgt hmi', hL]; exact mkPt_congr (by ring) rfl
    have hmi'' : ((reflCD D hf1 htgt).tile i').pts ki' = mkPt (f ^ 2) 0 := by
      rw [reflCD_pts_base D hf1 htgt hki', hL]; exact mkPt_congr (by ring) rfl
    have hc' := corner_c_tile (reflCD D hf1 htgt) hf rfl hM' hA hkmi'.symm hki'' hmi''
    have hkj' : ((reflCD D hf1 htgt).tile j).pts mj = mkPt (f ^ 2) 0 := by
      rw [reflCD_pts_base D hf1 htgt hmj, hL]; exact mkPt_congr (by ring) rfl
    have hmj' : ((reflCD D hf1 htgt).tile j).pts kj = mkPt (f ^ 2 + (f ^ 2 - 1)) 0 := by
      rw [reflCD_pts_base D hf1 htgt hkj, hL]; exact mkPt_congr (by ring) rfl
    have hj' : Set.range ((reflCD D hf1 htgt).tile j).pts
        = Set.range (bSlotTile (f ^ 2) f hf1).pts := by
      rw [reflCD_range, hj, range_bSlotTile', image_triple, range_bSlotTile]
      simp only [reflX_toAffineEquiv_apply]
      rw [Set.insert_comm]
      exact triple_congr (mkPt_congr (by rw [hL]; ring) rfl) (mkPt_congr (by rw [hL]; ring) rfl)
        (mkPt_congr (by rw [hL]; ring) rfl)
    exact cbc_bslot_dies (reflCD D hf1 htgt) hf hn hn3 rfl hM' hA hc' hkmj.symm hkj' hmj' hj'

theorem word_bfirst_r0_dies {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    {n : ℕ} (hn : (n : ℝ) = f) (hn3 : 3 ≤ n)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    (hA : AngleData α β γ) {p q : ℕ} (hp : 1 ≤ p) (hpq : p + q = n)
    (hrun1 : LaysARun D f 0 p)
    {jb : Fin N} {kb mb : Fin 3} (hkmb : kb ≠ mb)
    (hkb : (D.tile jb).pts kb = mkPt (p * f) 0)
    (hmb : (D.tile jb).pts mb = mkPt (p * f + (f ^ 2 - 1)) 0)
    (hrun2 : LaysARun D f (p * f + (f ^ 2 - 1)) q)
    {jc : Fin N} {kc mc : Fin 3} (hkmc : kc ≠ mc)
    (hkc : (D.tile jc).pts kc = mkPt (p * f + (f ^ 2 - 1) + q * f) 0)
    (hmc : (D.tile jc).pts mc = mkPt (p * f + (f ^ 2 - 1) + q * f + f ^ 2) 0) : False := by
  have hf1 : 1 < f := by linarith
  have hL := baseLen_one f
  have hsum : (p:ℝ) + q = f := by rw [← hn]; exact_mod_cast hpq
  have hfit : p * f + (f ^ 2 - 1) + q * f + f ^ 2 = baseLen 1 f := by
    rw [hL]; linear_combination f * hsum
  have hM' := reflCD_modelData D hf1 htgt hM
  have hkc' : ((reflCD D hf1 htgt).tile jc).pts mc = mkPt 0 0 := by
    rw [reflCD_pts_base D hf1 htgt hmc]; exact mkPt_congr (by linarith) rfl
  have hmc' : ((reflCD D hf1 htgt).tile jc).pts kc = mkPt (f ^ 2) 0 := by
    rw [reflCD_pts_base D hf1 htgt hkc]; exact mkPt_congr (by linarith) rfl
  have hrun2' := laysARun_reflCD D hf1 htgt hrun2
  rw [show baseLen 1 f - (p * f + (f ^ 2 - 1)) - q * f = f ^ 2 by linarith] at hrun2'
  have hkb' : ((reflCD D hf1 htgt).tile jb).pts mb = mkPt (f ^ 2 + q * f) 0 := by
    rw [reflCD_pts_base D hf1 htgt hmb]; exact mkPt_congr (by linarith) rfl
  have hmb' : ((reflCD D hf1 htgt).tile jb).pts kb
      = mkPt (f ^ 2 + q * f + (f ^ 2 - 1)) 0 := by
    rw [reflCD_pts_base D hf1 htgt hkb]; exact mkPt_congr (by linarith) rfl
  have hrun1' := laysARun_reflCD D hf1 htgt hrun1
  rw [show baseLen 1 f - 0 - p * f = f ^ 2 + q * f + (f ^ 2 - 1) by linarith] at hrun1'
  exact word_c_p0_dies (reflCD D hf1 htgt) hf hn hn3 rfl hM' hA hp (by omega) hkmc.symm hkc'
    hmc' hrun2' hkmb.symm hkb' hmb' hrun1'

theorem X_run {X : ℕ → ℝ} {f : ℝ} {s t : ℕ}
    (h : ∀ m, s ≤ m → m < t → X (m + 1) - X m = f) :
    ∀ j, s + j ≤ t → X (s + j) = X s + j * f := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := h (s + j) (by omega) (by omega)
    rw [← add_assoc]; push_cast; linear_combination h1 + h2

theorem laysARun_of_chain {N : ℕ} (D : CongruentDissection N) {f : ℝ} {n : ℕ} {X : ℕ → ℝ}
    (hT : ∀ m, m < n → ∃ (i : Fin N) (k k' : Fin 3), k ≠ k' ∧
      (D.tile i).pts k = mkPt (X m) 0 ∧ (D.tile i).pts k' = mkPt (X (m + 1)) 0)
    {s t : ℕ} (ht : t ≤ n) (h : ∀ m, s ≤ m → m < t → X (m + 1) - X m = f) :
    LaysARun D f (X s) (t - s) := by
  intro j hj
  obtain ⟨i, k, k', hkk, hk, hk'⟩ := hT (s + j) (by omega)
  refine ⟨i, k, k', hkk, ?_, ?_⟩
  · rw [hk, X_run h j (by omega)]
  · have := X_run h (j + 1) (by omega)
    rw [← add_assoc] at this
    rw [hk', this]; exact mkPt_congr (by push_cast; ring) rfl

theorem e1_family_f_ge_3 {N : ℕ} (D : CongruentDissection N) {f α β γ : ℝ} (hf : 2 ≤ f)
    {n₀ : ℕ} (hn : (n₀ : ℝ) = f) (hn3 : 3 ≤ n₀)
    (htgt : D.target = baseBetaTarget 1 f one_pos (by linarith)) (hM : ModelData D f α β γ)
    (hA : AngleData α β γ) : False := by
  have hf1 : 1 < f := by linarith
  have hb : (0:ℝ) < f ^ 2 - 1 := by nlinarith
  have hfb : f ≠ f ^ 2 - 1 := by nlinarith
  have hfc : f ≠ f ^ 2 := by nlinarith
  have hbc : f ^ 2 - 1 ≠ f ^ 2 := by linarith
  obtain ⟨n, X, hn0, hX0, hXn, hℓ, hT⟩ := base_chain D hf htgt hM
  obtain ⟨hb1, hcases⟩ := base_counts_of_chain hn hn3 hn0 X hX0 hXn hℓ
  set Sa := (Finset.range n).filter (fun m => X (m + 1) - X m = f) with hSa
  set Sb := (Finset.range n).filter (fun m => X (m + 1) - X m = f ^ 2 - 1) with hSb
  set Sc := (Finset.range n).filter (fun m => X (m + 1) - X m = f ^ 2) with hSc
  
  have hpart : n = Sa.card + Sb.card + Sc.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := Finset.range n)
      (fun m => X (m + 1) - X m = f)
    have h2 := Finset.card_filter_add_card_filter_not
      (s := (Finset.range n).filter (fun m => ¬ (X (m + 1) - X m = f)))
      (fun m => X (m + 1) - X m = f ^ 2 - 1)
    rw [Finset.filter_filter, Finset.filter_filter] at h2
    have e1 : (Finset.range n).filter
        (fun m => ¬ (X (m + 1) - X m = f) ∧ X (m + 1) - X m = f ^ 2 - 1) = Sb := by
      rw [hSb]; apply Finset.filter_congr; intro m _; constructor
      · exact fun h => h.2
      · intro h; exact ⟨by rw [h]; exact hfb.symm, h⟩
    have e2 : (Finset.range n).filter
        (fun m => ¬ (X (m + 1) - X m = f) ∧ ¬ (X (m + 1) - X m = f ^ 2 - 1)) = Sc := by
      rw [hSc]; apply Finset.filter_congr; intro m hm; constructor
      · rintro ⟨h1, h2⟩
        rcases hℓ m (Finset.mem_range.mp hm) with h | h | h
        · exact absurd h h1
        · exact absurd h h2
        · exact h
      · intro h; exact ⟨by rw [h]; exact hfc.symm, by rw [h]; exact hbc.symm⟩
    rw [e1, e2] at h2
    rw [Finset.card_range, ← hSa] at h1
    omega
  
  obtain ⟨ib, hib⟩ := Finset.card_eq_one.mp hb1
  have hstep_b : ∀ m, m < n → (X (m + 1) - X m = f ^ 2 - 1 ↔ m = ib) := by
    intro m hm; constructor
    · intro h
      have hm' : m ∈ Sb := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, h⟩
      rw [hib, Finset.mem_singleton] at hm'; exact hm'
    · rintro rfl
      have : m ∈ Sb := by rw [hib]; exact Finset.mem_singleton_self _
      exact (Finset.mem_filter.mp this).2
  have hibn : ib < n := by
    have : ib ∈ Sb := by rw [hib]; exact Finset.mem_singleton_self _
    exact Finset.mem_range.mp (Finset.mem_filter.mp this).1
  have hstep_ib : X (ib + 1) - X ib = f ^ 2 - 1 := (hstep_b ib hibn).mpr rfl
  have hnotb : ∀ m, m < n → m ≠ ib → X (m + 1) - X m ≠ f ^ 2 - 1 :=
    fun m hm hne h => hne ((hstep_b m hm).mp h)
  
  have hib0 : ib ≠ 0 := by
    intro h
    obtain ⟨i, k, k', hkk, hk, hk'⟩ := hT 0 hn0
    rw [hX0] at hk
    have h1 := first_edge_not_b D hf htgt hM hA hkk hk hk'
    have h2 : X (0 + 1) - X 0 = f ^ 2 - 1 := (hstep_b 0 hn0).mpr h.symm
    rw [hX0, sub_zero, zero_add] at h2
    rcases h1 with h1 | h1
    · exact hfb (by linarith)
    · exact hbc (by linarith)
  have hibl : ib ≠ n - 1 := by
    intro h
    obtain ⟨i, k, k', hkk, hk, hk'⟩ := hT (n - 1) (by omega)
    rw [Nat.sub_add_cancel hn0, hXn] at hk'
    have h1 := last_edge_not_b D hf htgt hM hA hkk hk hk'
    have h2 : X (n - 1 + 1) - X (n - 1) = f ^ 2 - 1 := (hstep_b (n - 1) (by omega)).mpr h.symm
    rw [Nat.sub_add_cancel hn0, hXn] at h2
    rcases h1 with h1 | h1
    · exact hfb (by linarith)
    · exact hbc (by linarith)
  rcases hcases with ⟨ha0, hc2⟩ | ⟨haf, hc1⟩ | ⟨ha2, hc0⟩
  · 
    have hn3' : n = 3 := by omega
    have hnota : ∀ m, m < n → X (m + 1) - X m ≠ f := by
      intro m hm h
      have : m ∈ Sa := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, h⟩
      rw [Finset.card_eq_zero.mp ha0] at this
      exact Finset.notMem_empty m this
    have hib1 : ib = 1 := by omega
    subst hib1
    have e01 : (0:ℕ) + 1 = 1 := rfl
    have e12 : (1:ℕ) + 1 = 2 := rfl
    have e23 : (2:ℕ) + 1 = 3 := rfl
    have hs0 : X 1 - X 0 = f ^ 2 := by
      rcases hℓ 0 (by omega) with h | h | h
      · exact absurd h (hnota 0 (by omega))
      · exact absurd h (hnotb 0 (by omega) (by omega))
      · exact h
    have hs1 : X 2 - X 1 = f ^ 2 - 1 := hstep_ib
    have hs2 : X 3 - X 2 = f ^ 2 := by
      rcases hℓ 2 (by omega) with h | h | h
      · exact absurd h (hnota 2 (by omega))
      · exact absurd h (hnotb 2 (by omega) (by omega))
      · exact h
    have hX1 : X 1 = f ^ 2 := by linarith
    have hX2 : X 2 = f ^ 2 + (f ^ 2 - 1) := by linarith
    have hX3 : X 3 = f ^ 2 + (f ^ 2 - 1) + f ^ 2 := by linarith
    obtain ⟨i, ki, mi, hkmi, hki, hmi⟩ := hT 0 (by omega)
    obtain ⟨j, kj, mj, hkmj, hkj, hmj⟩ := hT 1 (by omega)
    obtain ⟨i', ki', mi', hkmi', hki', hmi'⟩ := hT 2 (by omega)
    rw [e01] at hmi; rw [e12] at hmj; rw [e23] at hmi'
    rw [hX0] at hki; rw [hX1] at hmi hkj; rw [hX2] at hmj hki'; rw [hX3] at hmi'
    exact word_cbc_dies D hf hn hn3 htgt hM hA hkmi hki hmi hkmj hkj hmj hkmi' hki' hmi'
  · 
    obtain ⟨ic, hic⟩ := Finset.card_eq_one.mp hc1
    have hstep_c : ∀ m, m < n → (X (m + 1) - X m = f ^ 2 ↔ m = ic) := by
      intro m hm; constructor
      · intro h
        have hm' : m ∈ Sc := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, h⟩
        rw [hic, Finset.mem_singleton] at hm'; exact hm'
      · rintro rfl
        have : m ∈ Sc := by rw [hic]; exact Finset.mem_singleton_self _
        exact (Finset.mem_filter.mp this).2
    have hicn : ic < n := by
      have : ic ∈ Sc := by rw [hic]; exact Finset.mem_singleton_self _
      exact Finset.mem_range.mp (Finset.mem_filter.mp this).1
    have hstep_ic : X (ic + 1) - X ic = f ^ 2 := (hstep_c ic hicn).mpr rfl
    have hne : ib ≠ ic := by
      intro h; rw [h] at hstep_ib; exact hbc (hstep_ib.symm.trans hstep_ic)
    have hna : ∀ m, m < n → m ≠ ib → m ≠ ic → X (m + 1) - X m = f := by
      intro m hm h1 h2
      rcases hℓ m hm with h | h | h
      · exact h
      · exact absurd h (hnotb m hm h1)
      · exact absurd ((hstep_c m hm).mp h) h2
    have hn' : n = n₀ + 2 := by omega
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · 
      have hA1 : ∀ m, 0 ≤ m → m < ib → X (m + 1) - X m = f :=
        fun m _ hm => hna m (by omega) (by omega) (by omega)
      have hA2 : ∀ m, ib + 1 ≤ m → m < ic → X (m + 1) - X m = f :=
        fun m hm hm' => hna m (by omega) (by omega) (by omega)
      have hA3 : ∀ m, ic + 1 ≤ m → m < n → X (m + 1) - X m = f :=
        fun m hm hm' => hna m hm' (by omega) (by omega)
      have hrun1 : LaysARun D f 0 ib := by
        have := laysARun_of_chain D hT (s := 0) (t := ib) (by omega) hA1
        rwa [hX0, Nat.sub_zero] at this
      have hXib : X ib = ib * f := by
        have := X_run hA1 ib (by omega)
        rwa [zero_add, hX0, zero_add] at this
      have hXib1 : X (ib + 1) = ib * f + (f ^ 2 - 1) := by linarith
      obtain ⟨jb, kb, mb, hkmb, hkb, hmb⟩ := hT ib hibn
      rw [hXib] at hkb; rw [hXib1] at hmb
      have hrun2 : LaysARun D f (ib * f + (f ^ 2 - 1)) (ic - (ib + 1)) := by
        have := laysARun_of_chain D hT (s := ib + 1) (t := ic) hicn.le hA2
        rwa [hXib1] at this
      have hXic : X ic = ib * f + (f ^ 2 - 1) + ((ic - (ib + 1) : ℕ) : ℝ) * f := by
        have := X_run hA2 (ic - (ib + 1)) (by omega)
        rwa [show ib + 1 + (ic - (ib + 1)) = ic by omega, hXib1] at this
      have hXic1 : X (ic + 1)
          = ib * f + (f ^ 2 - 1) + ((ic - (ib + 1) : ℕ) : ℝ) * f + f ^ 2 := by linarith
      obtain ⟨jc, kc, mc, hkmc, hkc, hmc⟩ := hT ic hicn
      rw [hXic] at hkc; rw [hXic1] at hmc
      have hrun3 : LaysARun D f (ib * f + (f ^ 2 - 1) + ((ic - (ib + 1) : ℕ) : ℝ) * f + f ^ 2)
          (n - (ic + 1)) := by
        have := laysARun_of_chain D hT (s := ic + 1) (t := n) le_rfl hA3
        rwa [hXic1] at this
      rcases Nat.eq_zero_or_pos (n - (ic + 1)) with hr0 | hr1
      · exact word_bfirst_r0_dies D hf hn hn3 htgt hM hA (p := ib) (q := ic - (ib + 1))
          (by omega) (by omega) hrun1 hkmb hkb hmb hrun2 hkmc hkc hmc
      · exact base_word_dies D hf hn hn3 htgt hM hA (p := ib) (q := ic - (ib + 1))
          (r := n - (ic + 1)) (by omega) hr1 (by omega)
          (Or.inl ⟨hrun1, ⟨jb, kb, mb, hkmb, hkb, hmb⟩, hrun2, ⟨jc, kc, mc, hkmc, hkc, hmc⟩,
            hrun3⟩)
    · 
      have hA1 : ∀ m, 0 ≤ m → m < ic → X (m + 1) - X m = f :=
        fun m _ hm => hna m (by omega) (by omega) (by omega)
      have hA2 : ∀ m, ic + 1 ≤ m → m < ib → X (m + 1) - X m = f :=
        fun m hm hm' => hna m (by omega) (by omega) (by omega)
      have hA3 : ∀ m, ib + 1 ≤ m → m < n → X (m + 1) - X m = f :=
        fun m hm hm' => hna m hm' (by omega) (by omega)
      have hrun1 : LaysARun D f 0 ic := by
        have := laysARun_of_chain D hT (s := 0) (t := ic) (by omega) hA1
        rwa [hX0, Nat.sub_zero] at this
      have hXic : X ic = ic * f := by
        have := X_run hA1 ic (by omega)
        rwa [zero_add, hX0, zero_add] at this
      have hXic1 : X (ic + 1) = ic * f + f ^ 2 := by linarith
      obtain ⟨jc, kc, mc, hkmc, hkc, hmc⟩ := hT ic hicn
      rw [hXic] at hkc; rw [hXic1] at hmc
      have hrun2 : LaysARun D f (ic * f + f ^ 2) (ib - (ic + 1)) := by
        have := laysARun_of_chain D hT (s := ic + 1) (t := ib) hibn.le hA2
        rwa [hXic1] at this
      have hXib : X ib = ic * f + f ^ 2 + ((ib - (ic + 1) : ℕ) : ℝ) * f := by
        have := X_run hA2 (ib - (ic + 1)) (by omega)
        rwa [show ic + 1 + (ib - (ic + 1)) = ib by omega, hXic1] at this
      have hXib1 : X (ib + 1)
          = ic * f + f ^ 2 + ((ib - (ic + 1) : ℕ) : ℝ) * f + (f ^ 2 - 1) := by linarith
      obtain ⟨jb, kb, mb, hkmb, hkb, hmb⟩ := hT ib hibn
      rw [hXib] at hkb; rw [hXib1] at hmb
      have hrun3 : LaysARun D f (ic * f + f ^ 2 + ((ib - (ic + 1) : ℕ) : ℝ) * f + (f ^ 2 - 1))
          (n - (ib + 1)) := by
        have := laysARun_of_chain D hT (s := ib + 1) (t := n) le_rfl hA3
        rwa [hXib1] at this
      have hr1 : 1 ≤ n - (ib + 1) := by omega
      rcases Nat.eq_zero_or_pos ic with hp0 | hp1
      · subst hp0
        simp only [Nat.cast_zero, zero_mul, zero_add] at hkc hmc hrun2 hkb hmb hrun3
        exact word_c_p0_dies D hf hn hn3 htgt hM hA hr1 (by omega) hkmc hkc hmc hrun2 hkmb hkb
          hmb hrun3
      · exact base_word_dies D hf hn hn3 htgt hM hA (p := ic) (q := ib - (ic + 1))
          (r := n - (ib + 1)) hp1 hr1 (by omega)
          (Or.inr ⟨hrun1, ⟨jc, kc, mc, hkmc, hkc, hmc⟩, hrun2, ⟨jb, kb, mb, hkmb, hkb, hmb⟩,
            hrun3⟩)
  · 
    have hnotc : ∀ m, m < n → X (m + 1) - X m ≠ f ^ 2 := by
      intro m hm h
      have : m ∈ Sc := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hm, h⟩
      rw [Finset.card_eq_zero.mp hc0] at this
      exact Finset.notMem_empty m this
    have hna : ∀ m, m < n → m ≠ ib → X (m + 1) - X m = f := by
      intro m hm hne
      rcases hℓ m hm with h | h | h
      · exact h
      · exact absurd h (hnotb m hm hne)
      · exact absurd h (hnotc m hm)
    have hn' : n = 2 * n₀ + 1 := by omega
    have hA1 : ∀ m, 0 ≤ m → m < ib → X (m + 1) - X m = f :=
      fun m _ hm => hna m (by omega) (by omega)
    have hA3 : ∀ m, ib + 1 ≤ m → m < n → X (m + 1) - X m = f :=
      fun m hm hm' => hna m hm' (by omega)
    have hrun1 : LaysARun D f 0 ib := by
      have := laysARun_of_chain D hT (s := 0) (t := ib) (by omega) hA1
      rwa [hX0, Nat.sub_zero] at this
    have hXib : X ib = ib * f := by
      have := X_run hA1 ib (by omega)
      rwa [zero_add, hX0, zero_add] at this
    have hXib1 : X (ib + 1) = ib * f + (f ^ 2 - 1) := by linarith
    obtain ⟨jb, kb, mb, hkmb, hkb, hmb⟩ := hT ib hibn
    rw [hXib] at hkb; rw [hXib1] at hmb
    have hrun2 : LaysARun D f (ib * f + (f ^ 2 - 1)) (n - (ib + 1)) := by
      have := laysARun_of_chain D hT (s := ib + 1) (t := n) le_rfl hA3
      rwa [hXib1] at this
    exact word_aba_dies D hf hn hn3 htgt hM hA (p := ib) (q := n - (ib + 1)) (by omega)
      (by omega) (by omega) hrun1 hkmb hkb hmb hrun2

theorem e1_family_f_ge_3_congruent {N : ℕ} (D₀ : CongruentDissection N) {n : ℕ} (hn3 : 3 ≤ n)
    (htgt : D₀.target.Congruent
      (baseBetaTarget 1 n one_pos (by exact_mod_cast (show 1 < n by omega))))
    (hmod : D₀.model.Congruent (modelTri n (by exact_mod_cast (show 1 < n by omega)))) :
    False := by
  obtain ⟨g, D, hD, -, hM, hA, -⟩ := Erdos634.E1NormalForm.normal_form D₀ n (by omega) htgt hmod
  exact e1_family_f_ge_3 D (f := (n : ℝ)) (by exact_mod_cast (show 2 ≤ n by omega)) rfl hn3 hD
    hM hA

theorem e1_family_f_ge_3_of_sides {N : ℕ} (D₀ : CongruentDissection N) {n : ℕ} (hn3 : 3 ≤ n)
    (htgt : D₀.target.Congruent
      (baseBetaTarget 1 n one_pos (by exact_mod_cast (show 1 < n by omega))))
    (h0 : sideOpp D₀.model 0 = n) (h1 : sideOpp D₀.model 1 = (n : ℝ) ^ 2 - 1)
    (h2 : sideOpp D₀.model 2 = (n : ℝ) ^ 2) : False :=
  e1_family_f_ge_3_congruent D₀ hn3 htgt
    (Erdos634.E1NormalForm.congruent_modelTri_of_sides n (by omega) _ h0 h1 h2)

theorem hyps_f4 : (2:ℝ) ≤ ((4:ℕ):ℝ) ∧ ((4:ℕ):ℝ) = (4:ℝ) ∧ 3 ≤ (4:ℕ) ∧
    ∃ α β γ : ℝ, AngleData α β γ := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_⟩
  obtain ⟨T, α, β, γ, -, -, -, -, -, -, hA, -⟩ := bundle_witness 4 (by norm_num)
  exact ⟨α, β, γ, hA⟩

end Erdos634.E1BaseWord
end PackMod_42_01

section PackMod_42_02
namespace Erdos634.Draft.TileIdent

open Erdos634.Geometry Erdos634.TilePlacement Erdos634.Draft.HalfTurnR3R4
open Erdos634.Draft.HalfTurnR3R4Glue Erdos634.Draft.CornerAdjacency Erdos634.Draft.HalfTurnR3R4Order

theorem dist_sq_coord (x y : Plane) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]

theorem third_vertex_unique (h : Plane →ₗ[ℝ] ℝ) {X Y Z Z' : Plane} (hXY : X ≠ Y)
    (hhXY : h X = h Y) (hZ : h X < h Z) (hZ' : h X < h Z')
    (d1 : dist X Z = dist X Z') (d2 : dist Y Z = dist Y Z') : Z = Z' := by
  by_contra hne
  have e1 : (X 0 - Z 0) ^ 2 + (X 1 - Z 1) ^ 2 = (X 0 - Z' 0) ^ 2 + (X 1 - Z' 1) ^ 2 := by
    rw [← dist_sq_coord, ← dist_sq_coord, d1]
  have e2 : (Y 0 - Z 0) ^ 2 + (Y 1 - Z 1) ^ 2 = (Y 0 - Z' 0) ^ 2 + (Y 1 - Z' 1) ^ 2 := by
    rw [← dist_sq_coord, ← dist_sq_coord, d2]
  have hh : ∀ v : Plane, h v = rotVec h 0 * v 1 - rotVec h 1 * v 0 := fun v => by
    rw [rotVec_spec, Erdos634.Draft.NearBaseVertex.cross_apply]
  rw [hh, hh] at hhXY hZ hZ'
  set r0 := rotVec h 0
  set r1 := rotVec h 1
  
  have hpw : (Y 0 - X 0) * (Z 0 - Z' 0) + (Y 1 - X 1) * (Z 1 - Z' 1) = 0 := by
    linear_combination (e1 - e2) / 2
  have hmw : (Z 0 + Z' 0 - 2 * X 0) * (Z 0 - Z' 0) + (Z 1 + Z' 1 - 2 * X 1) * (Z 1 - Z' 1) = 0 := by
    linear_combination e1
  set p0 := Y 0 - X 0
  set p1 := Y 1 - X 1
  set m0 := Z 0 + Z' 0 - 2 * X 0
  set m1 := Z 1 + Z' 1 - 2 * X 1
  set w0 := Z 0 - Z' 0
  set w1 := Z 1 - Z' 1
  have hc0 : w0 * (p0 * m1 - p1 * m0) = 0 := by linear_combination m1 * hpw - p1 * hmw
  have hc1 : w1 * (p0 * m1 - p1 * m0) = 0 := by linear_combination p0 * hmw - m0 * hpw
  have hw : w0 ≠ 0 ∨ w1 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hne
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]; linarith [hc.1]
    · simp only [Fin.mk_one, Fin.isValue]; linarith [hc.2]
  have hcross : p0 * m1 - p1 * m0 = 0 := by
    rcases hw with hw | hw
    · exact (mul_eq_zero.mp hc0).resolve_left hw
    · exact (mul_eq_zero.mp hc1).resolve_left hw
  have hrp : r0 * p1 - r1 * p0 = 0 := by linear_combination hhXY.symm
  have hp : p0 ≠ 0 ∨ p1 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hXY
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]; linarith [hc.1]
    · simp only [Fin.mk_one, Fin.isValue]; linarith [hc.2]
  have hrm : r0 * m1 - r1 * m0 = 0 := by
    rcases hp with hp | hp
    · have : p0 * (r0 * m1 - r1 * m0) = 0 := by linear_combination r0 * hcross + m0 * hrp
      exact (mul_eq_zero.mp this).resolve_left hp
    · have : p1 * (r0 * m1 - r1 * m0) = 0 := by linear_combination r1 * hcross + m1 * hrp
      exact (mul_eq_zero.mp this).resolve_left hp
  have : (r0 * Z 1 - r1 * Z 0) + (r0 * Z' 1 - r1 * Z' 0) = 2 * (r0 * X 1 - r1 * X 0) := by
    linear_combination hrm
  linarith

theorem tile_ident (T : Tri) (h : Plane →ₗ[ℝ] ℝ) {X Y Z Z₀ : Plane}
    (hr : Set.range T.pts = {X, Y, Z}) (hXY : X ≠ Y) (hhXY : h X = h Y) (hZ : h X < h Z)
    (hZ₀ : h X < h Z₀) (d1 : dist X Z = dist X Z₀) (d2 : dist Y Z = dist Y Z₀) :
    Set.range T.pts = {X, Y, Z₀} := by
  rw [hr, third_vertex_unique h hXY hhXY hZ hZ₀ d1 d2]

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ}

theorem pprime_alpha_ident (F : HFrame D e f α β γ) {j : Fin N} {m' : Fin 3} {W' : Plane}
    (hm' : (D.tile j).pts m' = F.P)
    (hUW : IsFlankPair (D.tile j) m' F.P (((f : ℝ) ^ 2) • F.uR) W')
    (hband : ∀ q, F.h ((D.tile j).pts q) ≤ F.h F.P)
    (hα : (D.tile j).localAngle F.P = α) : Present D F.T2P := by
  obtain ⟨hab, hac, hbc⟩ := sides_distinct F.hco F.he (by have := F.hef; omega)
  have hef := F.hef
  have hfR : (0 : ℝ) < f := by exact_mod_cast (show 0 < f by omega)
  have hc0 : (0 : ℝ) ≤ (f : ℝ) ^ 2 := by positivity
  have hnc : ‖((f : ℝ) ^ 2) • F.uR‖ = (f : ℝ) ^ 2 := by
    rw [norm_smul, F.huR, mul_one, Real.norm_of_nonneg hc0]
  
  have hW : ‖W'‖ = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
    rcases (flank_lengths F hm' hUW).2.2 hα with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact absurd (hnc.symm.trans h1) hbc.symm
    · exact h2
  set Y := F.P + ((f : ℝ) ^ 2) • F.uR with hY
  set Z := F.P + W' with hZ
  have hYV : Y = F.V + F.P - F.A := by rw [hY, F.hV]; abel
  
  have hverts : ((D.tile j).pts (m' + 1) = Y ∧ (D.tile j).pts (m' + 2) = Z) ∨
      ((D.tile j).pts (m' + 1) = Z ∧ (D.tile j).pts (m' + 2) = Y) := by
    rcases hUW with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; constructor
      · rw [hY, h1]; abel
      · rw [hZ, h2]; abel
    · right; constructor
      · rw [hZ, h2]; abel
      · rw [hY, h1]; abel
  have hr : Set.range (D.tile j).pts = {F.P, Y, Z} := by
    ext x; constructor
    · rintro ⟨q, rfl⟩
      rcases fin3_cases3 m' q with rfl | rfl | rfl
      · rw [hm']; simp
      · rcases hverts with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> simp
      · rcases hverts with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> simp
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨m', hm'⟩
      · rcases hverts with ⟨h1, -⟩ | ⟨-, h1⟩
        · exact ⟨m' + 1, h1⟩
        · exact ⟨m' + 2, h1⟩
      · rcases hverts with ⟨-, h1⟩ | ⟨h1, -⟩
        · exact ⟨m' + 2, h1⟩
        · exact ⟨m' + 1, h1⟩
  
  have dPY : dist F.P Y = (f : ℝ) ^ 2 := by
    rw [hY, dist_comm, dist_eq_norm, add_sub_cancel_left, hnc]
  have dPZ : dist F.P Z = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
    rw [hZ, dist_comm, dist_eq_norm, add_sub_cancel_left, hW]
  have hP3 := NearBaseBridge.tile_triple (D.tiles_congruent j) F.hM.hs0 F.hM.hs1 F.hM.hs2 m'
  rw [hm'] at hP3
  have dYZ : dist Y Z = (e : ℝ) * f := by
    unfold NearBaseBridge.Perm3 at hP3
    rw [dist_comm F.P] at dPY dPZ
    rcases hverts with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, dPY, dPZ] at hP3
      simpa [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc] using hP3
    · rw [h1, h2, dPY, dPZ, dist_comm Z Y] at hP3
      simpa [hab, hac, hbc, Ne.symm hab, Ne.symm hac, Ne.symm hbc] using hP3

  have hhY : F.h Y = F.h F.P := by
    rw [hY, map_add, map_smul, F.hhuR, smul_zero, add_zero]
  have hZlt : F.h Z < F.h F.P := by
    have hZle : F.h Z ≤ F.h F.P := by
      rcases hverts with ⟨-, h2⟩ | ⟨h2, -⟩
      · rw [← h2]; exact hband _
      · rw [← h2]; exact hband _
    refine lt_of_le_of_ne hZle fun heq => ?_
    apply two_vertices_on_line (D.tile j) F.h (F.h F.P) F.hh0
    intro q
    rcases fin3_cases3 m' q with rfl | rfl | rfl
    · rw [hm']
    · rcases hverts with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> assumption
    · rcases hverts with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> assumption
  
  set Z₀ := F.P + F.P - F.A with hZ₀
  have dPZ₀ : dist F.P Z₀ = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
    rw [hZ₀, ← F.hAP, dist_comm F.P, dist_comm F.A, dist_eq_norm, dist_eq_norm]
    congr 1; abel
  have dYZ₀ : dist Y Z₀ = (e : ℝ) * f := by
    rw [hYV, hZ₀, ← F.hVP, dist_eq_norm, dist_eq_norm]
    congr 1; abel
  have hZ₀lt : F.h Z₀ < F.h F.P := by
    rw [hZ₀, map_sub, map_add]; linarith [F.hhP]
  have hPY : F.P ≠ Y := by
    intro h'; rw [← h', dist_self] at dPY; nlinarith
  have hZZ₀ : Z = Z₀ :=
    third_vertex_unique (-F.h) hPY (by simp [hhY]) (by simp [hZlt]) (by simp [hZ₀lt])
      (dPZ.trans dPZ₀.symm) (dYZ.trans dYZ₀.symm)
  refine ⟨j, ?_⟩
  rw [hr, hZZ₀, hYV]
  unfold HFrame.T2P
  rfl

theorem pprime_band_alpha_T2P (F : HFrame D e f α β γ) (hK : Present D F.K) :
    ∃ (j : Fin N) (Lε : ℝ), 0 < Lε ∧ (∃ ε ∈ F.band, EdgeIs D ε F.P (F.P + Lε • F.uR)) ∧
      (∃ m' : Fin 3, (D.tile j).pts m' = F.P) ∧
      (Lε = (f : ℝ) ^ 2 → (D.tile j).localAngle F.P = α → Present D F.T2P) := by
  obtain ⟨j, m', W', Lε, hm', hUW, hLpos, hband, hε⟩ := pprime_band_tile F hK
  refine ⟨j, Lε, hLpos, hε, ⟨m', hm'⟩, fun hL hα => ?_⟩
  subst hL
  exact pprime_alpha_ident F hm' hUW hband hα

theorem lemmaG {N : ℕ} (D : CongruentDissection N) {e f : ℕ} (hco : Nat.Coprime e f) (he : 1 ≤ e)
    (hef : e < f)
    (hs0 : sideOpp D.model 0 = (e : ℝ) * f) (hs1 : sideOpp D.model 1 = (f : ℝ) ^ 2 - (e : ℝ) ^ 2)
    (hs2 : sideOpp D.model 2 = (f : ℝ) ^ 2)
    (g : Plane →ₗ[ℝ] ℝ) {A V P : Plane} (hgVP : g V = g P) (hgA : g A < g V)
    (hAV : dist A V = (f : ℝ) ^ 2) (hAP : dist A P = (f : ℝ) ^ 2 - (e : ℝ) ^ 2)
    (hVP : dist V P = (e : ℝ) * f)
    (hT2 : ∃ i k, (D.tile i).edge k = segment ℝ V P)
    (hint : openSegment ℝ V P ⊆ interior D.target.carrier)
    (hpierce : ∃ i, V ∈ (D.tile i).carrier ∧ ∃ p ∈ (D.tile i).carrier, ∃ q ∈ (D.tile i).carrier,
      g p < g V ∧ g V < g q)
    (hPrig : ¬ TraceCovering.Straddled D.toDissection (-g) (-(g V)) P) :
    ∃ j : Fin N, Set.range (D.tile j).pts = {V, P, V + P - A} ∨
      ∃ M : Plane, M ≠ A ∧ dist M V = dist A V ∧ dist M P = dist A P ∧
        Set.range (D.tile j).pts = {V, P, M} := by
  classical
  have heR : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hefR : (e : ℝ) < f := by exact_mod_cast hef
  have hab : (e : ℝ) * f ≠ (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by
    intro h
    have hN : e * f + e ^ 2 = f ^ 2 := by
      have : ((e * f + e ^ 2 : ℕ) : ℝ) = ((f ^ 2 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hdvd : e ∣ f ^ 2 := ⟨f + e, by rw [← hN]; ring⟩
    have he1 := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.pow_right 2 hco) hdvd
    subst he1
    have : f * f = f + 1 := by nlinarith
    rcases Nat.lt_or_ge f 2 with h2 | h2
    · interval_cases f <;> omega
    · nlinarith
  have hac : (e : ℝ) * f ≠ (f : ℝ) ^ 2 := by
    intro h; have : (e : ℝ) = f := by
      have h' : (e : ℝ) * f = f * f := by rw [h]; ring
      exact mul_right_cancel₀ (by linarith) h'
    linarith
  have hbc : (f : ℝ) ^ 2 - (e : ℝ) ^ 2 ≠ (f : ℝ) ^ 2 := by intro h; nlinarith
  have hg0 : g ≠ 0 := by intro h; rw [h] at hgA; simp at hgA
  have hg' : (-g : Plane →ₗ[ℝ] ℝ) ≠ 0 := fun h => hg0 (neg_eq_zero.mp h)
  have hgd : ∀ y, (-g) y = -(g V) ↔ g y = g V := TraceCovering.neg_iff
  
  set d := dist V P with hd
  have hd0 : 0 < d := by rw [hVP]; exact mul_pos (by linarith) (by linarith)
  set u : Plane := d⁻¹ • (P - V) with hu
  have hgu : g u = 0 := by rw [hu, map_smul, map_sub, hgVP, sub_self, smul_zero]
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_smul, norm_inv, Real.norm_of_nonneg hd0.le, ← dist_eq_norm, dist_comm, ← hd,
      inv_mul_cancel₀ hd0.ne']
  have hu0 : u ≠ 0 := TraceCovering.ne_zero_of_norm hu1
  have hPd : V + d • u = P := by rw [hu, smul_smul, mul_inv_cancel₀ hd0.ne', one_smul]; abel
  have hV0 : V + (0 : ℝ) • u = V := by rw [zero_smul, add_zero]
  have hopen : openSegment ℝ V P = (fun x : ℝ => V + x • u) '' Set.Ioo 0 d := by
    have := TraceCovering.openSegment_param (X := V) (u := u) hd0.ne
    rw [hV0, hPd, min_eq_left hd0.le, max_eq_right hd0.le] at this
    exact this
  have hsegVP : segment ℝ V P = (fun x : ℝ => V + x • u) '' Set.Icc 0 d := by
    have := TraceCovering.segment_param (X := V) (u := u) 0 d
    rw [hV0, hPd, min_eq_left hd0.le, max_eq_right hd0.le] at this
    exact this
  have hint' : ∀ x ∈ Set.Ioo 0 d, V + x • u ∈ interior D.target.carrier := fun x hx =>
    hint (hopen ▸ ⟨x, hx, rfl⟩)
  obtain ⟨i2, k2, hk2⟩ := hT2
  have hwall' : ∀ x ∈ Set.Ioo 0 d, ∀ i, V + x • u ∉ interior (D.tile i).carrier := by
    intro x hx
    have hm : V + x • u ∈ (D.tile i2).edge k2 := by
      rw [hk2]; exact openSegment_subset_segment ℝ _ _ (hopen ▸ ⟨x, hx, rfl⟩)
    exact D.toDissection.edge_point_not_interior hm
  
  have hs : ¬ TraceCovering.Straddled D.toDissection (-g) (-(g V)) (V + (0 : ℝ) • u) := by
    obtain ⟨ip, hVp, p, hp, q, hq, hpg, hqg⟩ := hpierce
    refine TraceCovering.not_straddled_of_near_interior hgd hg0 rfl hgu hu0 ?_
    intro δ hδ
    obtain ⟨x, hx, hxi⟩ := TraceCovering.near_interior_of_across (D.tile ip) hg0 rfl hgu hu0
      (by rw [hV0]; exact hVp) hp hq hpg hqg δ hδ
    exact ⟨x, hx, ip, hxi⟩
  have ht : ¬ TraceCovering.Straddled D.toDissection (-g) (-(g V)) (V + d • u) := by
    rw [hPd]; exact hPrig
  
  have hsum := TraceCovering.wall_sum (D := D.toDissection) hg' hgd hg0 rfl hgu hu1 hd0.le
    hint' hwall' hs ht
  set sF := (D.toDissection.lineChain (-g) (-(g V))).filter
    (fun e => (D.toDissection.tile e.1).edge e.2 ⊆ segment ℝ (V + (0 : ℝ) • u) (V + d • u))
    with hsF
  obtain ⟨na, nb, nc, hPQR, hcard⟩ := sum_three_values sF
    (fun e => dist ((D.tile e.1).pts e.2) ((D.tile e.1).pts (e.2 + 1)))
    ((e : ℝ) * f) ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) ((f : ℝ) ^ 2)
    (fun ε _ => edge_len_mem D hs0 hs1 hs2 ε.1 ε.2)
  have hee : e ^ 2 ≤ f ^ 2 := Nat.pow_le_pow_left hef.le 2
  have hnat : na * (e * f) + nb * (f ^ 2 - e ^ 2) + nc * f ^ 2 = e * f := by
    have : ((na * (e * f) + nb * (f ^ 2 - e ^ 2) + nc * f ^ 2 : ℕ) : ℝ) = ((e * f : ℕ) : ℝ) := by
      push_cast [Nat.cast_sub hee]
      rw [hPQR, hsum, hVP]; ring
    exact_mod_cast this
  obtain ⟨hna, hnb, hnc⟩ := Inflation.a_unsplittable e f (f ^ 2 - e ^ 2) na nb nc he hef hco
    (by omega) hnat
  have hcard1 : sF.card = 1 := by omega
  obtain ⟨ε, hε⟩ := Finset.card_eq_one.mp hcard1
  have hεS : ε ∈ sF := by rw [hε]; exact Finset.mem_singleton_self ε
  have hεF := (Finset.mem_filter.mp hεS).1
  have hεin := (Finset.mem_filter.mp hεS).2
  have hdε : dist ((D.tile ε.1).pts ε.2) ((D.tile ε.1).pts (ε.2 + 1)) = d := by
    have := hsum; rw [hε, Finset.sum_singleton] at this; linarith
  
  obtain ⟨h0, h1⟩ := TraceCovering.onLine hgd hεF
  have e0 := TraceCovering.par_spec (TraceCovering.exists_param hg0 rfl hgu hu0 h0)
  have e1 := TraceCovering.par_spec (TraceCovering.exists_param hg0 rfl hgu hu0 h1)
  set s0 := TraceCovering.par V u ((D.tile ε.1).pts ε.2)
  set s1 := TraceCovering.par V u ((D.tile ε.1).pts (ε.2 + 1))
  have hs0m : s0 ∈ Set.Icc 0 d := by
    have hm : (D.tile ε.1).pts ε.2 ∈ segment ℝ V P := by
      rw [hV0, hPd] at hεin; exact hεin (left_mem_segment ℝ _ _)
    rw [hsegVP, e0] at hm
    exact (TraceCovering.lm_injective hu0).mem_set_image.mp hm
  have hs1m : s1 ∈ Set.Icc 0 d := by
    have hm : (D.tile ε.1).pts (ε.2 + 1) ∈ segment ℝ V P := by
      rw [hV0, hPd] at hεin; exact hεin (right_mem_segment ℝ _ _)
    rw [hsegVP, e1] at hm
    exact (TraceCovering.lm_injective hu0).mem_set_image.mp hm
  have hds : max s0 s1 - min s0 s1 = d := by
    rw [← TraceCovering.dist_param (X := V) hu1, ← e0, ← e1, hdε]
  have hends : ((D.tile ε.1).pts ε.2 = V ∧ (D.tile ε.1).pts (ε.2 + 1) = P) ∨
      ((D.tile ε.1).pts ε.2 = P ∧ (D.tile ε.1).pts (ε.2 + 1) = V) := by
    rcases le_total s0 s1 with h | h
    · rw [max_eq_right h, min_eq_left h] at hds
      have hs0z : s0 = 0 := by linarith [hs0m.1, hs1m.2]
      have hs1d : s1 = d := by linarith [hs0m.1, hs1m.2]
      left; exact ⟨by rw [e0, hs0z, hV0], by rw [e1, hs1d, hPd]⟩
    · rw [max_eq_left h, min_eq_right h] at hds
      have hs1z : s1 = 0 := by linarith [hs1m.1, hs0m.2]
      have hs0d : s0 = d := by linarith [hs1m.1, hs0m.2]
      right; exact ⟨by rw [e0, hs0d, hPd], by rw [e1, hs1z, hV0]⟩
  
  set j := ε.1
  set Z := (D.tile j).pts (ε.2 + 2) with hZ
  have hr : Set.range (D.tile j).pts = {V, P, Z} := by
    ext x; constructor
    · rintro ⟨q, rfl⟩
      rcases fin3_cases3 ε.2 q with rfl | rfl | rfl
      · rcases hends with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> simp
      · rcases hends with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> simp
      · simp [hZ]
    · intro hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · rcases hends with ⟨h1, -⟩ | ⟨-, h1⟩
        · exact ⟨ε.2, h1⟩
        · exact ⟨ε.2 + 1, h1⟩
      · rcases hends with ⟨-, h1⟩ | ⟨h1, -⟩
        · exact ⟨ε.2 + 1, h1⟩
        · exact ⟨ε.2, h1⟩
      · exact ⟨ε.2 + 2, rfl⟩
  have hZfar : g V < g Z := by
    have hle : g V ≤ g Z := by
      have := (Dissection.mem_lineChain.mp hεF).2.2 (ε.2 + 2)
      simp only [LinearMap.neg_apply, neg_le_neg_iff] at this
      exact this
    refine lt_of_le_of_ne hle fun heq => ?_
    apply two_vertices_on_line (D.tile j) g (g V) hg0
    intro q
    rcases fin3_cases3 ε.2 q with rfl | rfl | rfl
    · rcases hends with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] <;> exact hgVP.symm
    · rcases hends with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rw [h1] <;> exact hgVP.symm
    · exact heq.symm
  
  have hP3 := NearBaseBridge.tile_triple (D.tiles_congruent j) hs0 hs1 hs2 ε.2
  have hVPa : dist V P = (e : ℝ) * f := hVP
  have hcases : (dist V Z = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 ∧ dist P Z = (f : ℝ) ^ 2) ∨
      (dist V Z = (f : ℝ) ^ 2 ∧ dist P Z = (f : ℝ) ^ 2 - (e : ℝ) ^ 2) := by
    unfold NearBaseBridge.Perm3 at hP3
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2, ← hZ] at hP3
    · rw [dist_comm P V, dist_comm Z V] at hP3
      rcases hP3 with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ |
        ⟨k1, k2, k3⟩
      · exact Or.inl ⟨k2, k3⟩
      · exact absurd (hVPa.symm.trans k1) hab
      · exact Or.inr ⟨k2, k3⟩
      · exact absurd (hVPa.symm.trans k1) hac
      · exact absurd (hVPa.symm.trans k1) hab
      · exact absurd (hVPa.symm.trans k1) hac
    · rw [dist_comm Z P] at hP3
      rcases hP3 with ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ | ⟨k1, k2, k3⟩ |
        ⟨k1, k2, k3⟩
      · exact Or.inr ⟨k3, k2⟩
      · exact absurd (hVPa.symm.trans k1) hab
      · exact Or.inl ⟨k3, k2⟩
      · exact absurd (hVPa.symm.trans k1) hac
      · exact absurd (hVPa.symm.trans k1) hab
      · exact absurd (hVPa.symm.trans k1) hac
  have hVPne : V ≠ P := by intro h; rw [h, dist_self] at hVPa; nlinarith
  rcases hcases with ⟨hVZ, hPZ⟩ | ⟨hVZ, hPZ⟩
  · 
    refine ⟨j, Or.inl ?_⟩
    have hK0 : g V < g (V + P - A) := by rw [map_sub, map_add, ← hgVP]; linarith
    have dVK : dist V (V + P - A) = dist A P := by
      rw [dist_comm, dist_eq_norm, dist_comm, dist_eq_norm]; congr 1; abel
    have dPK : dist P (V + P - A) = dist A V := by
      rw [dist_comm, dist_eq_norm, dist_comm, dist_eq_norm]; congr 1; abel
    rw [hr, third_vertex_unique g hVPne hgVP hZfar hK0 (by rw [hVZ, dVK, hAP])
      (by rw [hPZ, dPK, hAV])]
  · 
    refine ⟨j, Or.inr ⟨Z, ?_, ?_, ?_, hr⟩⟩
    · intro hZA; rw [hZA] at hZfar; linarith
    · rw [dist_comm, hVZ, hAV]
    · rw [dist_comm, hPZ, hAP]

section Frame

variable {N : ℕ} {D : CongruentDissection N} {e f : ℕ} {α β γ : ℝ}

theorem t2_t3_gamma (F : HFrame D e f α β γ) :
    ∃ i2 i3 : Fin N, i2 ≠ i3 ∧ (D.tile i2).localAngle F.P = γ ∧ (D.tile i3).localAngle F.P = γ := by
  obtain ⟨hab, hac, hbc⟩ := sides_distinct F.hco F.he (by have := F.hef; omega)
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
  refine ⟨i2, i3, ?_, (hloc h2').2.2 hAV, (hloc h3').2.2 hAJ⟩
  intro heq
  subst heq
  have hVmem : F.V ∈ ({F.A, F.P, F.A + ((f : ℝ) ^ 2) • F.uL} : Set Plane) := by
    rw [← h3, h2]; simp
  have hef := F.hef
  have he := F.he
  have heR : (2 : ℝ) ≤ e := by exact_mod_cast he
  have hefR : (e : ℝ) + 2 ≤ f := by exact_mod_cast hef
  have hfpos : (0 : ℝ) < f := by linarith
  have hepos : (0 : ℝ) < e := by linarith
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
    apply F.hrbase ((f : ℝ) * (e : ℝ) ^ 2) (by positivity)
    have : F.A + ((f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) + (f : ℝ) * (e : ℝ) ^ 2) • F.uR
        = F.A + ((f : ℝ) ^ 3) • F.uL := by
      rw [huRL]; congr 2; ring
    rw [this]; exact hJ3

theorem pprime_vertex_of_mem' (F : HFrame D e f α β γ) (i : Fin N)
    (hi : F.P ∈ (D.tile i).carrier) : ∃ m, (D.tile i).pts m = F.P := by
  classical
  by_contra hv
  push Not at hv
  have hang := localAngle_mem_pi_of_mem (D.tile i) hi hv
  obtain ⟨i2, i3, h23, h2, h3⟩ := t2_t3_gamma F
  have hAD := F.hAng
  have hπ := Real.pi_pos
  have hα := hAD.hα
  have hβ := hAD.hβ
  have hγd := hAD.hγdef
  have hrel := hAD.hrel
  have hvals : ∀ i, (D.tile i).localAngle F.P ∈ ({α, β, γ, Real.pi, 2 * Real.pi, 0} : Finset ℝ) :=
    fun i => congruentDissection_localAngle_mem_all D α β γ F.hM.hα' F.hM.hβ' F.hM.hγ' F.P i
  have key := VertexFigureReal.interior_multiplicities_cards D.toDissection α β γ hAD.hαβ
    (by intro h; linarith) (by intro h; linarith) (by intro h; linarith) (by intro h; linarith)
    (by intro h; linarith) (by intro h; linarith) (by intro h; linarith) (by intro h; linarith)
    (by intro h; linarith) (by intro h; linarith) (by intro h; linarith)
    (by intro h; linarith) (by intro h; linarith) (by intro h; linarith) F.hPint hvals
  set nA := ({i | (D.tile i).localAngle F.P = α} : Finset (Fin N)).card with hnA
  set nB := ({i | (D.tile i).localAngle F.P = β} : Finset (Fin N)).card with hnB
  set nC := ({i | (D.tile i).localAngle F.P = γ} : Finset (Fin N)).card with hnC
  set nP := ({i | (D.tile i).localAngle F.P = Real.pi} : Finset (Fin N)).card with hnP
  set nU := ({i | (D.tile i).localAngle F.P = 2 * Real.pi} : Finset (Fin N)).card with hnU
  have h' : ((nA + 3 * nP + 6 * nU : ℕ) : ℝ) * α + ((nB + 2 * nP + 4 * nU : ℕ) : ℝ) * β
      + (nC : ℝ) * (2 * α + β) = ((6 : ℤ) : ℝ) * α + ((4 : ℤ) : ℝ) * β := by
    rw [hγd] at key
    push_cast
    linear_combination key + ((nP : ℝ) + 2 * (nU : ℝ) - 2) * hrel
  obtain ⟨e1, e2⟩ := Geometry.vertex_multiplicities hrel hAD.hirr _ _ _ 6 4 h'
  push_cast at e1 e2
  have hC2 : 2 ≤ nC := by
    have hsub : ({i2, i3} : Finset (Fin N)) ⊆
        ({i | (D.tile i).localAngle F.P = γ} : Finset (Fin N)) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [h2, h3]
    have := Finset.card_le_card hsub
    rwa [Finset.card_pair h23] at this
  rcases hang with h | h
  · have : 1 ≤ nU := Finset.card_pos.mpr ⟨i, by simp [h]⟩
    omega
  · have : 1 ≤ nP := Finset.card_pos.mpr ⟨i, by simp [h]⟩
    omega

theorem lemmaG_frame (F : HFrame D e f α β γ) :
    Present D F.K ∨ ∃ M : Plane, IsMirror F.A F.V F.P M ∧ Present D {F.V, F.P, M} := by
  classical
  have hef := F.hef
  have he := F.he
  have hco := F.hco
  obtain ⟨i2, hi2⟩ := F.hT2
  have hmemT2 : ∀ y ∈ ({F.A, F.V, F.P} : Set Plane), y ∈ (D.tile i2).carrier := by
    intro y hy; rw [← hi2] at hy; obtain ⟨k, rfl⟩ := hy
    exact subset_convexHull ℝ _ ⟨k, rfl⟩
  
  obtain ⟨kV, hkV⟩ := MarchInduction.mem_range_of_eq hi2 (show F.V ∈ ({F.A, F.V, F.P} : Set Plane)
    by simp)
  obtain ⟨kP, hkP⟩ := MarchInduction.mem_range_of_eq hi2 (show F.P ∈ ({F.A, F.V, F.P} : Set Plane)
    by simp)
  have hVPne : F.V ≠ F.P := by
    intro h; have := F.hVP; rw [h, dist_self] at this
    have : (0 : ℝ) < (e : ℝ) * f := by
      have : (0 : ℝ) < e := by exact_mod_cast (show 0 < e by omega)
      have : (0 : ℝ) < f := by exact_mod_cast (show 0 < f by omega)
      positivity
    linarith
  have hkne : kV ≠ kP := by rintro rfl; exact hVPne (hkV.symm.trans hkP)
  obtain ⟨k2, hk2⟩ := (D.tile i2).pair_eq_edge hkne
  rw [hkV, hkP] at hk2
  
  have hVint : F.V ∈ interior D.target.carrier := by
    have hfR : (0 : ℝ) < f := by exact_mod_cast (show 0 < f by omega)
    have heR : (2 : ℝ) ≤ e := by exact_mod_cast he
    have hefR : (e : ℝ) + 2 ≤ f := by exact_mod_cast hef
    have h1 : (f : ℝ) < (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := by nlinarith
    have h2 : (f : ℝ) ^ 2 < (f : ℝ) * ((f : ℝ) ^ 2 - (e : ℝ) ^ 2) := by
      have := mul_lt_mul_of_pos_left h1 hfR
      nlinarith
    rw [F.hV]
    exact F.hrint _ (by positivity) h2
  have hint : openSegment ℝ F.V F.P ⊆ interior D.target.carrier :=
    D.target.convex.openSegment_closure_interior_subset_interior
      (subset_closure (interior_subset hVint)) F.hPint
  
  have hcrA : cross (F.P - F.V) (F.A - F.V) ≠ 0 := by
    intro h0
    obtain ⟨t, ht⟩ := parallel_of_cross_eq_zero (sub_ne_zero.mpr hVPne.symm) h0
    
    have hhV : F.h F.V = F.h F.A := by rw [F.hV]; exact TraceCovering.f_param rfl F.hhuR _
    have := congrArg F.h ht
    rw [map_sub, map_smul, map_sub, hhV, sub_self, smul_eq_mul] at this
    have hP := F.hhP
    have ht1 : t ≠ 0 := by
      rintro rfl
      rw [zero_smul, sub_eq_zero] at ht
      exact (Ne.symm hVPne) (by
        exfalso
        have hAP : dist F.A F.P = (f : ℝ) ^ 2 - (e : ℝ) ^ 2 := F.hAP
        have hAV : F.A = F.V := ht
        have := F.hV; rw [← hAV] at this
        have h2 : ((f : ℝ) ^ 2) • F.uR = 0 := by
          have := congrArg (fun x => x - F.A) this; simpa using this.symm
        rcases smul_eq_zero.mp h2 with h | h
        · have : (0 : ℝ) < f := by exact_mod_cast (show 0 < f by omega)
          nlinarith
        · have := F.huR; rw [h, norm_zero] at this; norm_num at this)
    have : t * (F.h F.P - F.h F.A) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact ht1 h
    · linarith
  
  have core : ∀ g : Plane →ₗ[ℝ] ℝ, g F.V = g F.P → g F.A < g F.V →
      Present D F.K ∨ ∃ M : Plane, IsMirror F.A F.V F.P M ∧ Present D {F.V, F.P, M} := by
    intro g hgVP hgA
    have hg0 : g ≠ 0 := by intro h; rw [h] at hgA; simp at hgA
    
    have hpierce : ∃ i, F.V ∈ (D.tile i).carrier ∧ ∃ p ∈ (D.tile i).carrier,
        ∃ q ∈ (D.tile i).carrier, g p < g F.V ∧ g F.V < g q := by
      obtain ⟨ε, hε, hVε⟩ := F.V_pierced
      obtain ⟨h0, h1⟩ := TraceCovering.onLine (TraceCovering.neg_iff (f := F.h) (c := F.h F.A)) hε
      have hp0c : (D.tile ε.1).pts ε.2 ∈ (D.tile ε.1).carrier := subset_convexHull ℝ _ ⟨ε.2, rfl⟩
      have hp1c : (D.tile ε.1).pts (ε.2 + 1) ∈ (D.tile ε.1).carrier :=
        subset_convexHull ℝ _ ⟨ε.2 + 1, rfl⟩
      have hVc : F.V ∈ (D.tile ε.1).carrier :=
        (D.tile ε.1).edge_subset_carrier ε.2 (openSegment_subset_segment ℝ _ _ hVε)
      have hp01 : (D.tile ε.1).pts ε.2 ≠ (D.tile ε.1).pts (ε.2 + 1) :=
        (D.tile ε.1).indep.injective.ne (TraceCovering.fin3_succ_ne ε.2)
      generalize hp0 : (D.tile ε.1).pts ε.2 = p0 at hVε h0 hp0c hp01
      generalize hp1 : (D.tile ε.1).pts (ε.2 + 1) = p1 at hVε h1 hp1c hp01
      have hVne0 : F.V ≠ p0 := by
        intro hc; rw [hc] at hVε; exact hp01 (left_mem_openSegment_iff.mp hVε)
      have hVne1 : F.V ≠ p1 := by
        intro hc; rw [hc] at hVε; exact hp01 (right_mem_openSegment_iff.mp hVε)
      have hhV : F.h F.V = F.h F.A := by rw [F.hV]; exact TraceCovering.f_param rfl F.hhuR _
      obtain ⟨s0, hs0⟩ := TraceCovering.exists_param F.hh0 hhV F.hhuR
        (TraceCovering.ne_zero_of_norm F.huR) h0
      obtain ⟨s1, hs1⟩ := TraceCovering.exists_param F.hh0 hhV F.hhuR
        (TraceCovering.ne_zero_of_norm F.huR) h1
      
      have hguR : g F.uR ≠ 0 := by
        intro hgu
        obtain ⟨t, ht⟩ := TraceCovering.exists_param hg0 rfl (show g (F.P - F.V) = 0 by
          rw [map_sub, hgVP, sub_self]) (sub_ne_zero.mpr hVPne.symm)
          (show g (F.V + F.uR) = g F.V by rw [map_add, hgu, add_zero])
        have hu : F.uR = t • (F.P - F.V) := add_left_cancel ht
        have := congrArg F.h hu
        rw [F.hhuR, map_smul, map_sub, hhV, smul_eq_mul] at this
        have hP := F.hhP
        rcases mul_eq_zero.mp this.symm with h | h
        · rw [h, zero_smul] at hu
          have := F.huR; rw [hu, norm_zero] at this; norm_num at this
        · linarith
      have hs0ne : s0 ≠ 0 := by rintro rfl; apply hVne0; rw [hs0, zero_smul, add_zero]
      have hs1ne : s1 ≠ 0 := by rintro rfl; apply hVne1; rw [hs1, zero_smul, add_zero]
      obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hVε
      have hg0' : g p0 = g F.V + s0 * g F.uR := by rw [hs0, map_add, map_smul, smul_eq_mul]
      have hg1' : g p1 = g F.V + s1 * g F.uR := by rw [hs1, map_add, map_smul, smul_eq_mul]
      have hlin : a * (s0 * g F.uR) + b * (s1 * g F.uR) = 0 := by
        have := congrArg g hcomb
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hg0', hg1'] at this
        have h2 : (a + b) * g F.V + (a * (s0 * g F.uR) + b * (s1 * g F.uR)) = g F.V := by
          linarith
        rw [hab, one_mul] at h2; linarith
      have hne0 : s0 * g F.uR ≠ 0 := mul_ne_zero hs0ne hguR
      rcases lt_or_gt_of_ne hne0 with hneg | hpos
      · have : 0 < s1 * g F.uR := by
          by_contra hc; push Not at hc
          have h3 : a * (s0 * g F.uR) < 0 := mul_neg_of_pos_of_neg ha hneg
          have h4 : b * (s1 * g F.uR) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.le hc
          linarith
        exact ⟨ε.1, hVc, p0, hp0c, p1, hp1c, by linarith, by linarith⟩
      · have : s1 * g F.uR < 0 := by
          by_contra hc; push Not at hc
          have h3 : 0 < a * (s0 * g F.uR) := mul_pos ha hpos
          have h4 : 0 ≤ b * (s1 * g F.uR) := mul_nonneg hb.le hc
          linarith
        exact ⟨ε.1, hVc, p1, hp1c, p0, hp0c, by linarith, by linarith⟩
    
    have hPrig : ¬ TraceCovering.Straddled D.toDissection (-g) (-(g F.V)) F.P := by
      rintro ⟨ε, -, hPε⟩
      have hp01 : (D.tile ε.1).pts ε.2 ≠ (D.tile ε.1).pts (ε.2 + 1) :=
        (D.tile ε.1).indep.injective.ne (TraceCovering.fin3_succ_ne ε.2)
      have hPe : F.P ∈ (D.tile ε.1).edge ε.2 := openSegment_subset_segment ℝ _ _ hPε
      obtain ⟨m, hm⟩ := pprime_vertex_of_mem' F ε.1 ((D.tile ε.1).edge_subset_carrier ε.2 hPe)
      have hne0 : F.P ≠ (D.tile ε.1).pts ε.2 := by
        intro hc; rw [hc] at hPε; exact hp01 (left_mem_openSegment_iff.mp hPε)
      have hne1 : F.P ≠ (D.tile ε.1).pts (ε.2 + 1) := by
        intro hc; rw [hc] at hPε; exact hp01 (right_mem_openSegment_iff.mp hPε)
      rcases fin3_cases3 ε.2 m with rfl | rfl | rfl
      · exact hne0 hm.symm
      · exact hne1 hm.symm
      · have hz := (D.tile ε.1).coord_eq_zero_of_mem_edge ε.2 hPe
        rw [← hm, show (D.tile ε.1).pts (ε.2 + 2) = (D.tile ε.1).basis (ε.2 + 2) from rfl,
          AffineBasis.coord_apply_eq] at hz
        exact one_ne_zero hz
    have hAV' : dist F.A F.V = (f : ℝ) ^ 2 := by
      rw [F.hV]; exact dist_self_add_unit F.huR (by positivity)
    obtain ⟨j, hj⟩ := lemmaG D hco (by omega) (by omega) F.hM.hs0 F.hM.hs1 F.hM.hs2 g hgVP hgA
      hAV' F.hAP F.hVP ⟨i2, k2, hk2.symm⟩ hint hpierce hPrig
    rcases hj with hK | ⟨M, hMA, hMV, hMP, hM⟩
    · left; exact ⟨j, by rw [hK]; unfold HFrame.K; rfl⟩
    · right; exact ⟨M, ⟨hMA, hMV, hMP⟩, j, hM⟩
  
  rcases lt_or_gt_of_ne hcrA with hneg | hpos
  · refine core (crossL (F.P - F.V)) ?_ ?_
    · show cross (F.P - F.V) F.V = cross (F.P - F.V) F.P
      have : cross (F.P - F.V) (F.P - F.V) = 0 := by simp [cross]; ring
      rw [cross_sub_right] at this; linarith
    · show cross (F.P - F.V) F.A < cross (F.P - F.V) F.V
      rw [cross_sub_right] at hneg; linarith
  · refine core (-crossL (F.P - F.V)) ?_ ?_
    · show -cross (F.P - F.V) F.V = -cross (F.P - F.V) F.P
      have : cross (F.P - F.V) (F.P - F.V) = 0 := by simp [cross]; ring
      rw [cross_sub_right] at this; linarith
    · show -cross (F.P - F.V) F.A < -cross (F.P - F.V) F.V
      rw [cross_sub_right] at hpos; linarith

end Frame

end Erdos634.Draft.TileIdent
end PackMod_42_02

section PackMod_42_03
namespace Erdos634.Draft.ApexWitness44

open Erdos634.Geometry Erdos634.Z15Real Erdos634.Tiling44Bridge Erdos634.BaseBetaTargetCoord
open Erdos634.Draft.ApexPlacement

theorem cornerAngle_eq_of_cos {p q r : Plane} {a b d θ : ℝ} (ha : dist p q = a)
    (hb : dist r q = b) (hd : dist p r = d) (ha0 : 0 < a) (hb0 : 0 < b) (hθ0 : 0 ≤ θ)
    (hθπ : θ ≤ Real.pi) (hcos : Real.cos θ = (a ^ 2 + b ^ 2 - d ^ 2) / (2 * a * b)) :
    cornerAngle p q r = θ := by
  have hlaw :=
    EuclideanGeometry.dist_sq_eq_dist_sq_add_dist_sq_sub_two_mul_dist_mul_dist_mul_cos_angle p q r
  rw [ha, hb, hd] at hlaw
  have hc : Real.cos (cornerAngle p q r) = Real.cos θ := by
    rw [hcos]; unfold cornerAngle; field_simp; linarith
  exact Real.injOn_cos ⟨EuclideanGeometry.angle_nonneg _ _ _, EuclideanGeometry.angle_le_pi _ _ _⟩
    ⟨hθ0, hθπ⟩ hc

theorem dist_of_sq {x y : Plane} {v s : ℝ} (hs : 0 ≤ s) (h : dist x y ^ 2 = v) (hv : v = s ^ 2) :
    dist x y = s := by
  rw [hv] at h; exact (pow_left_inj₀ dist_nonneg hs two_ne_zero).mp h

def τ : Equiv.Perm (Fin 3) := (finRotate 3).symm

theorem τ0 : τ 0 = 2 := by decide
theorem τ1 : τ 1 = 0 := by decide
theorem τ2 : τ 2 = 1 := by decide

noncomputable def D44 : CongruentDissection Tiling44.tiles.length := dissection.relabelModel τ

theorem piece_d01 : dist ((pieceTri headI_mem_tiles).pts 0) ((pieceTri headI_mem_tiles).pts 1)
    = 16 := by
  have e01 : Tiling44.dist2 (vertexOf Tiling44.tiles.headI 0) (vertexOf Tiling44.tiles.headI 1)
      = ((256:ℤ),(0:ℤ)) := by decide
  apply dist_of_sq (v := 256) (by norm_num) _ (by norm_num)
  rw [pieceTri_dist_sq _ headI_mem_tiles 0 1, e01]; simp [toR]

theorem piece_d12 : dist ((pieceTri headI_mem_tiles).pts 1) ((pieceTri headI_mem_tiles).pts 2)
    = 24 := by
  have e12 : Tiling44.dist2 (vertexOf Tiling44.tiles.headI 1) (vertexOf Tiling44.tiles.headI 2)
      = ((576:ℤ),(0:ℤ)) := by decide
  apply dist_of_sq (v := 576) (by norm_num) _ (by norm_num)
  rw [pieceTri_dist_sq _ headI_mem_tiles 1 2, e12]; simp [toR]

theorem piece_d20 : dist ((pieceTri headI_mem_tiles).pts 2) ((pieceTri headI_mem_tiles).pts 0)
    = 32 := by
  have e20 : Tiling44.dist2 (vertexOf Tiling44.tiles.headI 2) (vertexOf Tiling44.tiles.headI 0)
      = ((1024:ℤ),(0:ℤ)) := by decide
  apply dist_of_sq (v := 1024) (by norm_num) _ (by norm_num)
  rw [pieceTri_dist_sq _ headI_mem_tiles 2 0, e20]; simp [toR]

theorem tgt_d01 : dist (targetTri.pts 0) (targetTri.pts 1) = 176 :=
  dist_of_sq (by norm_num) targetTri_sides.1 (by norm_num)
theorem tgt_d12 : dist (targetTri.pts 1) (targetTri.pts 2) = 128 :=
  dist_of_sq (by norm_num) targetTri_sides.2.1 (by norm_num)
theorem tgt_d20 : dist (targetTri.pts 2) (targetTri.pts 0) = 128 :=
  dist_of_sq (by norm_num) targetTri_sides.2.2 (by norm_num)

theorem hf12 : (1 : ℝ) < ((2 : ℕ) : ℝ) := by norm_num

theorem alpha_bounds : 0 ≤ modelAlpha 1 ((2 : ℕ) : ℝ) ∧ modelAlpha 1 ((2 : ℕ) : ℝ) ≤ Real.pi := by
  have h0 := Erdos634.MarchKillsFan.modelAlpha_pos hf12
  have hβ := (modelBeta_mem one_pos hf12)
  have hrel := modelAngle_rel 1 ((2 : ℕ) : ℝ)
  constructor <;> linarith [Real.pi_pos]

theorem cos_alpha12 : Real.cos (modelAlpha 1 ((2 : ℕ) : ℝ)) = 7 / 8 := by
  rw [cos_modelAlpha one_pos hf12]; norm_num

theorem cos_beta12 : Real.cos (modelBeta 1 ((2 : ℕ) : ℝ)) = 11 / 16 := by
  unfold modelBeta baseLen Nq
  rw [Real.cos_arccos (by norm_num) (by norm_num)]; norm_num

theorem beta_bounds : 0 ≤ modelBeta 1 ((2 : ℕ) : ℝ) ∧ modelBeta 1 ((2 : ℕ) : ℝ) ≤ Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

theorem D44_hα : cornerAngle (D44.model.pts 1) (D44.model.pts 0) (D44.model.pts 2)
    = modelAlpha 1 ((2 : ℕ) : ℝ) := by
  show cornerAngle ((pieceTri headI_mem_tiles).pts (τ 1)) ((pieceTri headI_mem_tiles).pts (τ 0))
    ((pieceTri headI_mem_tiles).pts (τ 2)) = _
  rw [τ0, τ1, τ2]
  have h1 : dist ((pieceTri headI_mem_tiles).pts 0) ((pieceTri headI_mem_tiles).pts 2) = 32 := by
    rw [dist_comm]; exact piece_d20
  refine cornerAngle_eq_of_cos (a := 32) (b := 24) (d := 16) h1 piece_d12 piece_d01
    (by norm_num) (by norm_num) alpha_bounds.1 alpha_bounds.2 ?_
  rw [cos_alpha12]; norm_num

theorem D44_hβ : cornerAngle (D44.model.pts 2) (D44.model.pts 1) (D44.model.pts 0)
    = modelBeta 1 ((2 : ℕ) : ℝ) := by
  show cornerAngle ((pieceTri headI_mem_tiles).pts (τ 2)) ((pieceTri headI_mem_tiles).pts (τ 1))
    ((pieceTri headI_mem_tiles).pts (τ 0)) = _
  rw [τ0, τ1, τ2]
  have h1 : dist ((pieceTri headI_mem_tiles).pts 1) ((pieceTri headI_mem_tiles).pts 0) = 16 := by
    rw [dist_comm]; exact piece_d01
  refine cornerAngle_eq_of_cos (a := 16) (b := 32) (d := 24) h1 piece_d20 piece_d12
    (by norm_num) (by norm_num) beta_bounds.1 beta_bounds.2 ?_
  rw [cos_beta12]; norm_num

theorem D44_hγ : cornerAngle (D44.model.pts 0) (D44.model.pts 2) (D44.model.pts 1)
    = 2 * modelAlpha 1 ((2 : ℕ) : ℝ) + modelBeta 1 ((2 : ℕ) : ℝ) := by
  have hsum := Erdos634.Geometry.cornerAngle_sum D44.model
  rw [D44_hα, D44_hβ] at hsum
  have hrel := modelAngle_rel 1 ((2 : ℕ) : ℝ)
  linarith

theorem D44_angleData : MarchSlots.AngleData (modelAlpha 1 ((2 : ℕ) : ℝ))
    (modelBeta 1 ((2 : ℕ) : ℝ)) (2 * modelAlpha 1 ((2 : ℕ) : ℝ) + modelBeta 1 ((2 : ℕ) : ℝ)) :=
  Erdos634.E1NormalForm.angleData_model 2 le_rfl

theorem D44_hcorner : cornerAngle (D44.target.pts (2 + 1)) (D44.target.pts 2)
    (D44.target.pts (2 + 2)) = 3 * modelAlpha 1 ((2 : ℕ) : ℝ) := by
  show cornerAngle (targetTri.pts 0) (targetTri.pts 2) (targetTri.pts 1) = _
  have hb0 : cornerAngle (targetTri.pts 1) (targetTri.pts 0) (targetTri.pts 2)
      = modelBeta 1 ((2 : ℕ) : ℝ) := by
    have h1 : dist (targetTri.pts 1) (targetTri.pts 0) = 176 := by rw [dist_comm]; exact tgt_d01
    have h2 : dist (targetTri.pts 1) (targetTri.pts 2) = 128 := tgt_d12
    refine cornerAngle_eq_of_cos (a := 176) (b := 128) (d := 128) h1 tgt_d20 h2
      (by norm_num) (by norm_num) beta_bounds.1 beta_bounds.2 ?_
    rw [cos_beta12]; norm_num
  have hb1 : cornerAngle (targetTri.pts 2) (targetTri.pts 1) (targetTri.pts 0)
      = modelBeta 1 ((2 : ℕ) : ℝ) := by
    have h1 : dist (targetTri.pts 2) (targetTri.pts 1) = 128 := by rw [dist_comm]; exact tgt_d12
    refine cornerAngle_eq_of_cos (a := 128) (b := 176) (d := 128) h1 tgt_d01 tgt_d20
      (by norm_num) (by norm_num) beta_bounds.1 beta_bounds.2 ?_
    rw [cos_beta12]; norm_num
  have hsum := Erdos634.Geometry.cornerAngle_sum targetTri
  rw [hb0, hb1] at hsum
  have hrel := modelAngle_rel 1 ((2 : ℕ) : ℝ)
  linarith

theorem witness44_three_tiles :
    ∃ i₁ i₂ i₃ : Fin Tiling44.tiles.length, i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ ∧
      (∀ i, D44.target.pts 2 ∈ (D44.tile i).carrier ↔ (i = i₁ ∨ i = i₂ ∨ i = i₃)) ∧
      (∀ i, D44.target.pts 2 ∈ (D44.tile i).carrier →
        (D44.tile i).localAngle (D44.target.pts 2) = modelAlpha 1 ((2 : ℕ) : ℝ) ∧
          ∃ j, (D44.tile i).pts j = D44.target.pts 2) :=
  apex_three_tiles D44 D44_angleData D44_hα D44_hβ D44_hγ 2 D44_hcorner

theorem witness44_leg_tile :
    ∃ i m, (D44.tile i).pts m = D44.target.pts 2 ∧ ∃ U' W' : Plane,
      CornerAdjacency.IsFlankPair (D44.tile i) m (D44.target.pts 2) U' W' ∧
      ∃ S : ℝ, 0 < S ∧ D44.target.pts (2 + 1) - D44.target.pts 2 = S • U' ∧
        cross (D44.target.pts (2 + 1) - D44.target.pts 2) W' *
          cross (D44.target.pts (2 + 1) - D44.target.pts 2)
            (-(D44.target.pts (2 + 2) - D44.target.pts 2)) < 0 := by
  obtain ⟨-, -, -, -, -, -, -, hAt⟩ := witness44_three_tiles
  exact leg_tile D44.toDissection (apexCone_target D44.target 2) (fun i hi => (hAt i hi).2)

theorem m1_target_witness {e f : ℝ} (he : 0 < e) (hef : e < f) :
    let T := baseBetaTarget e f he hef
    cornerAngle (T.pts (2 + 1)) (T.pts 2) (T.pts (2 + 2)) = 3 * modelAlpha e f ∧
      cornerAngle (T.pts (2 + 2)) (T.pts (2 + 1)) (T.pts 2) = modelBeta e f ∧
      cornerAngle (T.pts 2) (T.pts (2 + 2)) (T.pts (2 + 1)) = modelBeta e f ∧
      dist (T.pts 2) (T.pts (2 + 1)) = f ^ 3 ∧ dist (T.pts 2) (T.pts (2 + 2)) = f ^ 3 ∧
      dist (T.pts (2 + 1)) (T.pts (2 + 2)) = e * (3 * f ^ 2 - e ^ 2) := by
  intro T
  have e1 : (2 : Fin 3) + 1 = 0 := rfl
  have e2 : (2 : Fin 3) + 2 = 1 := rfl
  rw [e1, e2]
  refine ⟨cornerAngle_apex he hef, cornerAngle_base₀ he hef, cornerAngle_base₁ he hef, ?_, ?_, ?_⟩
  · rw [dist_comm]; exact baseBetaTarget_dist_leg₀ he hef
  · rw [dist_comm]; exact baseBetaTarget_dist_leg₁ he hef
  · rw [baseBetaTarget_dist_base he hef]

theorem angleData_member (e f : ℕ) (he : 1 ≤ e) (hef : e < f) :
    MarchSlots.AngleData (modelAlpha e f) (modelBeta e f)
      (2 * modelAlpha e f + modelBeta e f) := by
  have heR : (1 : ℝ) ≤ e := by exact_mod_cast he
  have hefR : (e : ℝ) < f := by exact_mod_cast hef
  have he0 : (0 : ℝ) < e := by linarith
  have hf0 : (0 : ℝ) < f := by linarith
  obtain ⟨hb0, hb2⟩ := modelBeta_mem he0 hefR
  have hrel := modelAngle_rel (e : ℝ) f
  have hα0 : 0 < modelAlpha e f := by unfold modelAlpha; linarith
  have hαπ : modelAlpha e f < Real.pi := by unfold modelAlpha; linarith [Real.pi_pos]
  
  have hcos := cos_modelAlpha he0 hefR
  have hsin : Real.sin (modelAlpha e f / 2) = (e : ℝ) / (2 * (f : ℝ)) := by
    have hs2 : Real.sin (modelAlpha e f / 2) ^ 2 = ((e : ℝ) / (2 * (f : ℝ))) ^ 2 := by
      have h2 := Real.cos_two_mul (modelAlpha e f / 2)
      rw [show 2 * (modelAlpha e f / 2) = modelAlpha e f by ring, hcos] at h2
      have hpy := Real.sin_sq_add_cos_sq (modelAlpha e f / 2)
      have hs : Real.sin (modelAlpha e f / 2) ^ 2 = (e : ℝ) ^ 2 / (4 * (f : ℝ) ^ 2) := by
        field_simp at h2 ⊢
        nlinarith [h2, hpy]
      rw [hs]; field_simp; ring
    have hpos : 0 < Real.sin (modelAlpha e f / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    exact (pow_left_inj₀ hpos.le (by positivity) two_ne_zero).mp hs2
  have hirr := Erdos634.BaseBetaE1.tile_alpha_irrational e f he hef _ hsin
  refine ⟨hα0, hb0, fun h => hirr ⟨1 / 5, ?_⟩, rfl, hrel, hirr⟩
  have : 5 * modelAlpha e f = Real.pi := by rw [← h] at hrel; linarith
  push_cast; linarith

end Erdos634.Draft.ApexWitness44
end PackMod_42_03

section PackMod_42_04
open scoped Classical
open Erdos634.Geometry Erdos634.BaseBetaTargetCoord Erdos634.CertCoord Erdos634.Draft.RWPieces
  Erdos634.Draft.RWGlue Erdos634.Draft.RWEast Erdos634.Draft.RAPieces Erdos634.TilePlacement
open Erdos634.RouteOneCrossing (selfDissection)

namespace Erdos634.Draft.RAAssemble

theorem west_dissection (e f : ℝ) (fN : ℕ) (hfN : (fN : ℝ) = f) (hfpos : 0 < fN)
    (he : 0 < e) (hef : e < f) (M : Tri)
    (hM0 : M.oppLen 0 = e * f) (hM1 : M.oppLen 1 = f ^ 2 - e ^ 2) (hM2 : M.oppLen 2 = f ^ 2) :
    ∃ E : CongruentDissection (fN * fN * 1), E.target.Congruent (westTri he hef) ∧ E.model = M := by
  obtain ⟨hind, heta⟩ := tri_eta M
  set D0 : CongruentDissection 1 :=
    { toDissection := selfDissection M
      model := M
      tiles_congruent := fun _ => Tri.Congruent.refl M } with hD0
  obtain ⟨E, hEt, hEm⟩ := Erdos634.Ladder.ladder (M.pts 0) (M.pts 1) (M.pts 2) hind D0
    (heta) fN hfpos
  refine ⟨E, ?_, hEm⟩
  rw [hEt]
  have hd := dist_bigTri (M.pts 0) (M.pts 1) (M.pts 2) hind fN hfpos
  have o0 : dist (M.pts 1) (M.pts 2) = e * f := hM0
  have o1 : dist (M.pts 2) (M.pts 0) = f ^ 2 - e ^ 2 := hM1
  have o2 : dist (M.pts 0) (M.pts 1) = f ^ 2 := hM2
  refine SssCongruent.congruent_of_dist_three ?_ ?_ ?_
  · rw [hd 0 1]
    show (fN : ℝ) * dist (M.pts 0) (M.pts 1) = dist ((westTri he hef).pts 0) ((westTri he hef).pts 1)
    rw [o2, hfN]
    show f * f ^ 2 = dist (mkPt (baseLen e f / 2) (height e f)) (mkPt 0 0)
    rw [d_AW he hef]; ring
  · rw [hd 1 2]
    show (fN : ℝ) * dist (M.pts 1) (M.pts 2) = dist ((westTri he hef).pts 1) ((westTri he hef).pts 2)
    rw [o0, hfN]
    show f * (e * f) = dist (mkPt 0 0) (mkPt (xQ e f) 0)
    rw [d_WQ he hef]; ring
  · rw [hd 2 0]
    show (fN : ℝ) * dist (M.pts 2) (M.pts 0) = dist ((westTri he hef).pts 2) ((westTri he hef).pts 0)
    rw [o1, hfN]
    show f * (f ^ 2 - e ^ 2) = dist (mkPt (xQ e f) 0) (mkPt (baseLen e f / 2) (height e f))
    rw [dist_comm, d_AQ he hef]

theorem atom_dissection (e f : ℝ) (he : 0 < e) (hef : e < f) {N : ℕ} (D : CongruentDissection N)
    (σ : ℕ) (hσ : 0 < σ)
    (h01 : (σ : ℝ) * dist (D.target.pts 0) (D.target.pts 1) = f * (f ^ 2 - e ^ 2))
    (h12 : (σ : ℝ) * dist (D.target.pts 1) (D.target.pts 2) = e * (f ^ 2 - e ^ 2))
    (h20 : (σ : ℝ) * dist (D.target.pts 2) (D.target.pts 0) = f * (f ^ 2 - e ^ 2)) :
    ∃ E : CongruentDissection (σ * σ * N), E.target.Congruent (atomTri he hef) ∧ E.model = D.model := by
  obtain ⟨hind, heta⟩ := tri_eta D.target
  obtain ⟨E, hEt, hEm⟩ := Erdos634.Ladder.ladder (D.target.pts 0) (D.target.pts 1) (D.target.pts 2)
    hind D heta σ hσ
  refine ⟨E, ?_, hEm⟩
  rw [hEt]
  have hd := dist_bigTri (D.target.pts 0) (D.target.pts 1) (D.target.pts 2) hind σ hσ
  refine SssCongruent.congruent_of_dist_three ?_ ?_ ?_
  · rw [hd 0 1]
    show (σ : ℝ) * dist (D.target.pts 0) (D.target.pts 1) = dist ((atomTri he hef).pts 0) ((atomTri he hef).pts 1)
    rw [h01]
    show f * (f ^ 2 - e ^ 2) = dist (mkPt (baseLen e f / 2) (height e f)) (mkPt (xQ e f) 0)
    rw [d_AQ he hef]
  · rw [hd 1 2]
    show (σ : ℝ) * dist (D.target.pts 1) (D.target.pts 2) = dist ((atomTri he hef).pts 1) ((atomTri he hef).pts 2)
    rw [h12]
    show e * (f ^ 2 - e ^ 2) = dist (mkPt (xQ e f) 0) (mkPt (xP e f) 0)
    rw [d_QP he hef]
  · rw [hd 2 0]
    show (σ : ℝ) * dist (D.target.pts 2) (D.target.pts 0) = dist ((atomTri he hef).pts 2) ((atomTri he hef).pts 0)
    rw [h20]
    show f * (f ^ 2 - e ^ 2) = dist (mkPt (xP e f) 0) (mkPt (baseLen e f / 2) (height e f))
    rw [dist_comm, d_AP he hef]

theorem lm (a b t : ℝ) :
    AffineMap.lineMap (mkPt a 0) (mkPt b 0) t = mkPt (a + t * (b - a)) 0 := by
  rw [AffineMap.lineMap_apply]
  ext i
  fin_cases i
  · simp; ring
  · simp

theorem ra_tiled {N : ℕ} (eN fN σ : ℕ) (he : 0 < eN) (hef : eN < fN) (hσ : 0 < σ)
    (D : CongruentDissection N)
    (h01 : (σ : ℝ) * dist (D.target.pts 0) (D.target.pts 1) = (fN : ℝ) * ((fN : ℝ) ^ 2 - (eN : ℝ) ^ 2))
    (h12 : (σ : ℝ) * dist (D.target.pts 1) (D.target.pts 2) = (eN : ℝ) * ((fN : ℝ) ^ 2 - (eN : ℝ) ^ 2))
    (h20 : (σ : ℝ) * dist (D.target.pts 2) (D.target.pts 0) = (fN : ℝ) * ((fN : ℝ) ^ 2 - (eN : ℝ) ^ 2))
    (hM0 : sideOpp D.model 0 = (eN : ℝ) * fN) (hM1 : sideOpp D.model 1 = (fN : ℝ) ^ 2 - (eN : ℝ) ^ 2)
    (hM2 : sideOpp D.model 2 = (fN : ℝ) ^ 2) :
    ∃ (N' : ℕ) (D' : CongruentDissection N'),
      D'.target.Congruent (baseBetaTarget (eN : ℝ) fN (by exact_mod_cast he) (by exact_mod_cast hef)) ∧
      sideOpp D'.model 0 = (eN : ℝ) * fN ∧ sideOpp D'.model 1 = (fN : ℝ) ^ 2 - (eN : ℝ) ^ 2 ∧
      sideOpp D'.model 2 = (fN : ℝ) ^ 2 := by
  have he' : (0 : ℝ) < eN := by exact_mod_cast he
  have hef' : (eN : ℝ) < fN := by exact_mod_cast hef
  have hfpos : 0 < fN := lt_trans he hef
  obtain ⟨Dw, hDw, hDwm⟩ := west_dissection (eN : ℝ) (fN : ℝ) fN rfl hfpos he' hef' D.model hM0 hM1 hM2
  obtain ⟨De, hDe, hDem⟩ := east_dissection (eN : ℝ) (fN : ℝ) fN rfl hfpos he' hef' D.model hM0 hM1 hM2
  obtain ⟨Da, hDa, hDam⟩ := atom_dissection (eN : ℝ) (fN : ℝ) he' hef' D σ hσ h01 h12 h20
  set Δ := baseBetaTarget (eN : ℝ) fN he' hef' with hΔ
  set T : Tri := Δ.relabel (finRotate 3).symm with hT
  have hL := baseLen_pos he' hef'
  have hxQ := xQ_pos he' hef'
  have hxP := xP_pos he' hef'
  have hxQP := xQ_lt_xP he' hef'
  have hxPL := xP_lt he' hef'
  
  set t1 : ℝ := xQ (eN : ℝ) fN / baseLen (eN : ℝ) fN with ht1
  have ht10 : 0 < t1 := div_pos hxQ hL
  have ht11 : t1 < 1 := (div_lt_one hL).mpr (by linarith)
  have hlm1 : AffineMap.lineMap (mkPt 0 0) (mkPt (baseLen (eN : ℝ) fN) 0) t1
      = mkPt (xQ (eN : ℝ) fN) 0 := by
    rw [show (mkPt 0 0 : Plane) = mkPt (0 : ℝ) 0 from rfl, lm]
    congr 1; rw [ht1]; field_simp; ring
  have hTp0 : T.pts 0 = mkPt (baseLen (eN : ℝ) fN / 2) (height (eN : ℝ) fN) := rfl
  have hTp1 : T.pts 1 = mkPt 0 0 := rfl
  have hTp2 : T.pts 2 = mkPt (baseLen (eN : ℝ) fN) 0 := rfl
  
  set t2 : ℝ := (xP (eN : ℝ) fN - xQ (eN : ℝ) fN) / (baseLen (eN : ℝ) fN - xQ (eN : ℝ) fN) with ht2
  have hLQ : 0 < baseLen (eN : ℝ) fN - xQ (eN : ℝ) fN := by linarith
  have ht20 : 0 < t2 := div_pos (by linarith) hLQ
  have ht21 : t2 < 1 := (div_lt_one hLQ).mpr (by linarith)
  have hlm2 : AffineMap.lineMap (mkPt (xQ (eN : ℝ) fN) 0) (mkPt (baseLen (eN : ℝ) fN) 0) t2
      = mkPt (xP (eN : ℝ) fN) 0 := by
    rw [lm]
    congr 1; rw [ht2]; field_simp; ring
  have hMp0 : (midTri he' hef').pts 0 = mkPt (baseLen (eN : ℝ) fN / 2) (height (eN : ℝ) fN) := rfl
  have hMp1 : (midTri he' hef').pts 1 = mkPt (xQ (eN : ℝ) fN) 0 := rfl
  have hMp2 : (midTri he' hef').pts 2 = mkPt (baseLen (eN : ℝ) fN) 0 := rfl
  obtain ⟨Dr, hDrt, hDrm⟩ := glue_two (midTri he' hef') (atomTri he' hef') (eTri he' hef') t2 ht20 ht21
    (by rw [hMp0]; rfl) (by rw [hMp1]; rfl) (by rw [hMp1, hMp2, hlm2]; rfl)
    (by rw [hMp0]; rfl) (by rw [hMp1, hMp2, hlm2]; rfl) (by rw [hMp2]; rfl)
    Da De (by rw [hDem, hDam]; exact Tri.Congruent.refl _) hDa hDe
  obtain ⟨D', hDt, hDm⟩ := glue_two T (westTri he' hef') (midTri he' hef') t1 ht10 ht11
    (by rw [hTp0]; rfl) (by rw [hTp1]; rfl) (by rw [hTp1, hTp2, hlm1]; rfl)
    (by rw [hTp0, hMp0]) (by rw [hTp1, hTp2, hlm1, hMp1]) (by rw [hTp2, hMp2])
    Dw Dr (by rw [hDrm, hDwm, hDam]; exact Tri.Congruent.refl _) hDw (by rw [hDrt]; exact Tri.Congruent.refl _)
  refine ⟨_, D', ?_, ?_⟩
  · rw [hDt]; exact (Δ.congruent_relabel _).symm
  · rw [hDm, hDwm]; exact ⟨hM0, hM1, hM2⟩

end Erdos634.Draft.RAAssemble
end PackMod_42_04

