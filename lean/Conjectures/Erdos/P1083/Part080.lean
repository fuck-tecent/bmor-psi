import Mathlib
import Conjectures.Erdos.P1083.Part077

-- Adapted and regrouped for 4.36.0 for the distance exponent problem.
-- Portions from distinct-distances-lean4, Copyright 2026 Yao Xu, and openai/math.
-- Apache License, Version 2.0. See LICENSE and the notices in P1083.

-- DistinctDistances.TrackC.MotionLocal
noncomputable section
open scoped BigOperators
open Classical
noncomputable section
namespace DistinctDistances.TrackC
theorem mot_beck : ∃ δ γ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < γ ∧
    ∀ (d : ℕ) (X : Finset (E d)), 2 ≤ X.card → cloudLineCap X (δ * X.card) →
      FiniteCardBound (spannedLines X) ((X.card : ℝ) ^ 2) ∧
      γ * (X.card : ℝ) ^ 2 ≤ (spannedLines X).ncard ∧
      γ * X.card ≤ (anchors X γ).card := by
  obtain ⟨C, hC, hRich⟩ := ci_st_rich
  obtain ⟨K, hK⟩ := exists_nat_gt (16*(C+1))
  have hKpos : (0 : ℝ) < K := by linarith
  refine ⟨1/(16*(C+1)), 1/(8*(K : ℝ)^2), by positivity, ?_, by positivity, ?_⟩
  · apply (div_lt_one (by positivity : (0 : ℝ) < 16*(C+1))).mpr
    linarith
  · intro d X hn hcap
    have hR (k : ℕ) (hk : 2 ≤ k) :
        FiniteCardBound {l : Line d | k ≤ (X.filter (fun x => x ∈ l.1)).card}
          (C*((X.card : ℝ)^2/(k : ℝ)^3+(X.card : ℝ)/k)) := by
      have heq : {l : Line d | k ≤ (X.filter (fun x => x ∈ l.1)).card} =
          richLines X (k : ℝ) := by
        ext l
        simp [richLines, pointsOn]
      rw [heq]
      exact (hRich d X ∅ k hk).2
    have heq : {l : Line d | 2 ≤ (X.filter (fun x => x ∈ l.1)).card} =
        spannedLines X := by
      ext l
      simp [spannedLines, richLines, pointsOn]
    have hh := beck_of_rich C K hC hK.le X (fun (x : E d) (l : Line d) => x ∈ l.1) hn
      (fun x y hxy => beck_affine_pair x y hxy) hcap hR
    simpa only [heq, anchors] using hh
theorem mot_beck_projective : ∃ δ γ : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < γ ∧
    ∀ X : Finset (PFlat ℝ 3 1), 2 ≤ X.card →
      (∀ l : PFlat ℝ 3 2, ((X.filter (fun x => x.1 ≤ l.1)).card : ℝ) ≤ δ * X.card) →
      let S : Set (PFlat ℝ 3 2) := {l | 2 ≤ (X.filter (fun x => x.1 ≤ l.1)).card}
      S.Finite ∧ γ * (X.card : ℝ) ^ 2 ≤ S.ncard ∧
        γ * X.card ≤ ((X.filter (fun x => γ * X.card ≤
          ({l : PFlat ℝ 3 2 | l ∈ S ∧ x.1 ≤ l.1}.ncard : ℝ))).card : ℝ) := by
  obtain ⟨C, hC, hRich⟩ := ci_st_rich_projective
  obtain ⟨K, hK⟩ := exists_nat_gt (16*(C+1))
  have hKpos : (0 : ℝ) < K := by linarith
  refine ⟨1/(16*(C+1)), 1/(8*(K : ℝ)^2), by positivity, ?_, by positivity, ?_⟩
  · apply (div_lt_one (by positivity : (0 : ℝ) < 16*(C+1))).mpr
    linarith
  · intro X hn hcap
    have hR (k : ℕ) (hk : 2 ≤ k) :
        FiniteCardBound {l : PFlat ℝ 3 2 | k ≤ (X.filter (fun x => x.1 ≤ l.1)).card}
          (C*((X.card : ℝ)^2/(k : ℝ)^3+(X.card : ℝ)/k)) :=
      (hRich 2 X ∅ k hk).2
    have hh := beck_of_rich C K hC hK.le X
      (fun (x : PFlat ℝ 3 1) (l : PFlat ℝ 3 2) => x.1 ≤ l.1) hn
      (fun x y hxy => beck_projective_pair x y hxy) hcap hR
    exact ⟨hh.1.1, hh.2⟩
theorem aux1222_plane_intersection_is_line (H H' : Plane 3) (hne : H ≠ H')
    (hinter : ((H.1 : Set (E 3)) ∩ (H'.1 : Set (E 3))).Nonempty) :
    ∃ l : Line 3, (l.1 : Set (E 3)) = (H.1 : Set (E 3)) ∩ (H'.1 : Set (E 3)) := by
  rcases hinter with ⟨x, hx⟩
  have hxH : x ∈ H.1 := hx.1
  have hxH' : x ∈ H'.1 := hx.2
  let V : Submodule ℝ (E 3) := H.1.direction
  let W : Submodule ℝ (E 3) := H'.1.direction
  let I : AffineSubspace ℝ (E 3) := H.1 ⊓ H'.1
  have hdir : I.direction = (V ⊓ W : Submodule ℝ (E 3)) := by
    exact AffineSubspace.direction_inf_of_mem hxH hxH'
  have hHdim : Module.finrank ℝ V = 2 := H.2.2
  have hH'dim : Module.finrank ℝ W = 2 := H'.2.2
  have hsup : Module.finrank ℝ (V ⊔ W : Submodule ℝ (E 3)) ≤ 3 := by
    calc
      Module.finrank ℝ (V ⊔ W : Submodule ℝ (E 3)) ≤
          Module.finrank ℝ (⊤ : Submodule ℝ (E 3)) := Submodule.finrank_mono le_top
      _ = 3 := by simp [E]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq V W
  rw [hHdim, hH'dim] at hsum
  have hIlo : 1 ≤ Module.finrank ℝ I.direction := by
    rw [hdir]
    omega
  have hIhi : Module.finrank ℝ I.direction ≤ 1 := by
    by_contra hnot
    have hIge2 : 2 ≤ Module.finrank ℝ I.direction := by omega
    have hIeq2 : Module.finrank ℝ (V ⊓ W : Submodule ℝ (E 3)) = 2 := by
      apply le_antisymm
      · exact le_trans (Submodule.finrank_mono inf_le_left) (by rw [hHdim])
      · rw [← hdir]
        exact hIge2
    have hsubeqH : (V ⊓ W : Submodule ℝ (E 3)) = V :=
      Submodule.eq_of_le_of_finrank_eq inf_le_left (by rw [hIeq2, hHdim])
    have hsubeqH' : (V ⊓ W : Submodule ℝ (E 3)) = W :=
      Submodule.eq_of_le_of_finrank_eq inf_le_right (by rw [hIeq2, hH'dim])
    have hdirs : H.1.direction = H'.1.direction := by
      change V = W
      exact hsubeqH.symm.trans hsubeqH'
    have hplanes : H.1 = H'.1 :=
      (AffineSubspace.eq_iff_direction_eq_of_mem hxH hxH').2 hdirs
    exact hne (Subtype.ext hplanes)
  have hIdim : Module.finrank ℝ I.direction = 1 := by omega
  refine ⟨⟨I, ⟨?_, hIdim⟩⟩, ?_⟩
  · exact ⟨x, (AffineSubspace.mem_inf_iff x H.1 H'.1).2 ⟨hxH, hxH'⟩⟩
  · change (I : Set (E 3)) = (H.1 : Set (E 3)) ∩ (H'.1 : Set (E 3))
    exact AffineSubspace.coe_inf H.1 H'.1
theorem aux1222_plane_meet_eq_common_line (H H' : Plane 3) (hne : H ≠ H')
    (l : Line 3) (hl : l.1 ≤ H.1) (hl' : l.1 ≤ H'.1) :
    H.1 ⊓ H'.1 = l.1 := by
  classical
  obtain ⟨x, hx⟩ := l.2.1
  obtain ⟨j, hj⟩ := aux1222_plane_intersection_is_line H H' hne
    ⟨x, hl hx, hl' hx⟩
  have hj' : j.1 = H.1 ⊓ H'.1 := by
    apply SetLike.coe_injective
    simpa only [AffineSubspace.coe_inf] using hj
  have hsub : l.1 ≤ H.1 ⊓ H'.1 := by
    intro y hy
    exact AffineSubspace.mem_inf_iff y H.1 H'.1 |>.2 ⟨hl hy, hl' hy⟩
  have hdim : Module.finrank ℝ (H.1 ⊓ H'.1).direction = 1 := by
    rw [← hj']
    exact j.2.2
  have hdirs : l.1.direction = (H.1 ⊓ H'.1).direction :=
    Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hsub)
      (by rw [l.2.2, hdim])
  exact (AffineSubspace.eq_of_direction_eq_of_nonempty_of_le hdirs l.2.1 hsub).symm
theorem aux1222_st_rpow_scale (K A n L : ℝ) (hK : 1 ≤ K) (hA : 1 ≤ A)
    (hn0 : 0 ≤ n) (hn : n ≤ 2 * K) (hL0 : 0 ≤ L)
    (hL : L ≤ A * Real.sqrt K) :
    n ^ ((2 : ℝ) / 3) * L ^ ((2 : ℝ) / 3) + n + L ≤ (2 * A + 2 + A) * K := by
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hspos : 0 < Real.sqrt K := Real.sqrt_pos.2 hKpos
  have hs2 : Real.sqrt K ^ 2 = K := Real.sq_sqrt hKpos.le
  have hsle : Real.sqrt K ≤ K := by nlinarith [hs2]
  have hnPow : n ^ ((2 : ℝ) / 3) ≤ (2 * K) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow hn0 hn (by norm_num)
  have hLPow : L ^ ((2 : ℝ) / 3) ≤
      (A * Real.sqrt K) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow hL0 hL (by norm_num)
  have hscale : (2 * K) ^ ((2 : ℝ) / 3) *
      (A * Real.sqrt K) ^ ((2 : ℝ) / 3) ≤ 2 * A * K := by
    have hcoeff : (2 * A) ^ ((2 : ℝ) / 3) ≤ 2 * A := by
      have h := Real.rpow_le_rpow_of_exponent_le (x := 2 * A)
        (by nlinarith [hA]) (y := (2 : ℝ) / 3) (z := 1) (by norm_num)
      simpa only [Real.rpow_one] using h
    have hKtimes : K * Real.sqrt K = Real.sqrt K ^ 3 := by
      calc
        K * Real.sqrt K = Real.sqrt K ^ 2 * Real.sqrt K := by rw [hs2]
        _ = Real.sqrt K ^ 3 := by ring
    have hrootpow : (Real.sqrt K ^ 3) ^ ((2 : ℝ) / 3) = Real.sqrt K ^ 2 := by
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul (le_of_lt hspos)]
      norm_num
    have hpowEq : (2 * K) ^ ((2 : ℝ) / 3) *
        (A * Real.sqrt K) ^ ((2 : ℝ) / 3) =
        (2 * A) ^ ((2 : ℝ) / 3) * K := by
      calc
        _ = (2 ^ ((2 : ℝ) / 3) * K ^ ((2 : ℝ) / 3)) *
            (A ^ ((2 : ℝ) / 3) * Real.sqrt K ^ ((2 : ℝ) / 3)) := by
          rw [Real.mul_rpow (by norm_num) (by positivity),
            Real.mul_rpow (by positivity) (by positivity)]
        _ = (2 ^ ((2 : ℝ) / 3) * A ^ ((2 : ℝ) / 3)) *
            (K ^ ((2 : ℝ) / 3) * Real.sqrt K ^ ((2 : ℝ) / 3)) := by ring
        _ = (2 * A) ^ ((2 : ℝ) / 3) * (K * Real.sqrt K) ^ ((2 : ℝ) / 3) := by
          rw [← Real.mul_rpow (by norm_num) (by positivity),
            ← Real.mul_rpow (by positivity) (by positivity)]
        _ = (2 * A) ^ ((2 : ℝ) / 3) * (Real.sqrt K ^ 3) ^ ((2 : ℝ) / 3) := by
          rw [hKtimes]
        _ = (2 * A) ^ ((2 : ℝ) / 3) * K := by
          rw [hrootpow, hs2]
    rw [hpowEq]
    exact mul_le_mul_of_nonneg_right hcoeff hKpos.le
  have hprod : n ^ ((2 : ℝ) / 3) * L ^ ((2 : ℝ) / 3) ≤ 2 * A * K :=
    (mul_le_mul hnPow hLPow (Real.rpow_nonneg hL0 _) (by positivity)).trans hscale
  calc
    n ^ ((2 : ℝ) / 3) * L ^ ((2 : ℝ) / 3) + n + L ≤
        2 * A * K + 2 * K + A * Real.sqrt K := by nlinarith [hprod, hn, hL]
    _ ≤ (2 * A + 2 + A) * K := by nlinarith [hsle, hA]
theorem aux1222_rich_line_sqrt_bound (C K n : ℝ) (hC : 0 < C) (hK : 1 ≤ K)
    (hn0 : 0 ≤ n) (hn : n ≤ 2 * K) (k : ℕ) (hk : Real.sqrt K ≤ (k : ℝ)) :
    C * (n ^ 2 / (k : ℝ) ^ 3 + n / (k : ℝ)) ≤ 6 * C * Real.sqrt K := by
  have hspos : 0 < Real.sqrt K := Real.sqrt_pos.2 (lt_of_lt_of_le zero_lt_one hK)
  have hs2 : Real.sqrt K ^ 2 = K := Real.sq_sqrt (by linarith : 0 ≤ K)
  have hkpos : 0 < (k : ℝ) := lt_of_lt_of_le hspos hk
  have hk3 : Real.sqrt K ^ 3 ≤ (k : ℝ) ^ 3 := by gcongr
  have hnum : n ^ 2 ≤ 4 * (Real.sqrt K) ^ 4 := by
    have hKsq : K = Real.sqrt K ^ 2 := hs2.symm
    nlinarith [hn0, hn]
  have hfirst : n ^ 2 / (k : ℝ) ^ 3 ≤ 4 * Real.sqrt K := by
    rw [div_le_iff₀ (by positivity : 0 < (k : ℝ) ^ 3)]
    calc
      n ^ 2 ≤ 4 * Real.sqrt K ^ 4 := hnum
      _ = 4 * Real.sqrt K * Real.sqrt K ^ 3 := by ring
      _ ≤ 4 * Real.sqrt K * (k : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left hk3 (by positivity)
  have hsecond : n / (k : ℝ) ≤ 2 * Real.sqrt K := by
    rw [div_le_iff₀ hkpos]
    have hKsqrt : K = Real.sqrt K ^ 2 := hs2.symm
    nlinarith [hn]
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hfirst hsecond) hC.le]
theorem aux1222_finset_sum_const_real {α : Type*} (s : Finset α) (c : ℝ) :
    (∑ _ ∈ s, c) = (s.card : ℝ) * c := by
  simp [mul_comm]
noncomputable def aux1222_planePairPoints (X : Finset (E 3)) (H H' : Plane 3) : Finset (E 3) :=
  (pointsOn X H).filter (fun x => x ∈ H'.1)
theorem aux1222_planePairEnergy_sum_filter (X : Finset (E 3)) (P : Finset (Plane 3)) :
    (planePairEnergy X P : ℝ) =
      ∑ H ∈ P, ∑ H' ∈ P,
        if H ≠ H' then ((aux1222_planePairPoints X H H').card : ℝ) else 0 := by
  classical
  have hoff : P.offDiag = (P ×ˢ P).filter (fun ab => ab.1 ≠ ab.2) := by
    ext ab
    simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨ha, hb, hab⟩
      exact ⟨⟨ha, hb⟩, hab⟩
    · rintro ⟨⟨ha, hb⟩, hab⟩
      exact ⟨ha, hb, hab⟩
  simp only [planePairEnergy]
  rw [hoff, Finset.sum_filter]
  push_cast
  rw [Finset.sum_product]
  simp [aux1222_planePairPoints, pointsOn, Finset.filter_filter, and_assoc, and_left_comm, and_comm]
theorem aux1222_exists_noncollinear_triple_for_plane_aux (S : Finset (E 3))
    (hS : ¬ Collinear ℝ (S : Set (E 3))) :
    ∃ p₀ ∈ S, ∃ p₁ ∈ S, ∃ p₂ ∈ S, ¬ Collinear ℝ ({p₀, p₁, p₂} : Set (E 3)) := by
  classical
  have hne : S.Nonempty := by
    by_contra h
    have hzero : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hempty : Collinear ℝ (S : Set (E 3)) := by
      simpa [hzero] using (collinear_empty ℝ (E 3))
    exact hS hempty
  obtain ⟨p₀, hp₀⟩ := hne
  have hp₁ : ∃ p₁ ∈ S, p₁ ≠ p₀ := by
    by_contra h
    have hall : ∀ p ∈ S, p = p₀ := by
      intro p hp
      by_contra hpne
      exact h ⟨p, hp, hpne⟩
    apply hS
    rw [collinear_iff_of_mem hp₀]
    refine ⟨0, ?_⟩
    intro p hp
    rw [hall p hp]
    exact ⟨0, by simp⟩
  obtain ⟨p₁, hp₁S, hp₁ne⟩ := hp₁
  let L : AffineSubspace ℝ (E 3) := line[ℝ, p₀, p₁]
  have hp₂ : ∃ p₂ ∈ S, p₂ ∉ L := by
    by_contra h
    have hall : ∀ p ∈ S, p ∈ L := by
      intro p hp
      by_contra hpL
      exact h ⟨p, hp, hpL⟩
    apply hS
    rw [collinear_iff_of_mem hp₀]
    refine ⟨p₁ -ᵥ p₀, ?_⟩
    intro p hp
    obtain ⟨t, ht⟩ :=
      (mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hall p hp))
    refine ⟨t, ?_⟩
    rw [AffineMap.lineMap_apply] at ht
    exact ht.symm
  obtain ⟨p₂, hp₂S, hp₂L⟩ := hp₂
  refine ⟨p₀, hp₀, p₁, hp₁S, p₂, hp₂S, ?_⟩
  rw [← affineIndependent_iff_not_collinear_set]
  exact affineIndependent_of_ne_of_mem_of_mem_of_notMem
    hp₁ne.symm (left_mem_affineSpan_pair ℝ p₀ p₁)
    (right_mem_affineSpan_pair ℝ p₀ p₁) hp₂L
noncomputable def aux1222_planeOfNoncollinearTriple (a b c : E 3)
    (habc : ¬ Collinear ℝ ({a, b, c} : Set (E 3))) : Plane 3 := by
  let src : Fin 3 → E 3 := ![a, b, c]
  have hsrc : AffineIndependent ℝ src := by
    apply affineIndependent_iff_not_collinear_set.mpr
    simpa [src] using habc
  let tri : Affine.Simplex ℝ (E 3) 2 := ⟨src, hsrc⟩
  let A : AffineSubspace ℝ (E 3) := affineSpan ℝ (Set.range tri.points)
  have hAne : (A : Set (E 3)).Nonempty := by
    refine ⟨a, mem_affineSpan ℝ ⟨0, by simp [tri, src]⟩⟩
  have hAdim : Module.finrank ℝ A.direction = 2 := by
    exact (Affine.Simplex.fact_finrank_direction_affineSpan_eq (s := tri)).out
  exact ⟨A, hAne, hAdim⟩
theorem aux1222_planeOfNoncollinearTriple_eq (a b c : E 3)
    (habc : ¬ Collinear ℝ ({a, b, c} : Set (E 3))) (H : Plane 3)
    (ha : a ∈ H.1) (hb : b ∈ H.1) (hc : c ∈ H.1) :
    aux1222_planeOfNoncollinearTriple a b c habc = H := by
  classical
  let src : Fin 3 → E 3 := ![a, b, c]
  have hsrc : AffineIndependent ℝ src := by
    apply affineIndependent_iff_not_collinear_set.mpr
    simpa [src] using habc
  let tri : Affine.Simplex ℝ (E 3) 2 := ⟨src, hsrc⟩
  let A : AffineSubspace ℝ (E 3) := affineSpan ℝ (Set.range tri.points)
  have hsub : Set.range tri.points ⊆ (H.1 : Set (E 3)) := by
    rintro x ⟨i, rfl⟩
    fin_cases i
    · simpa [tri, src] using ha
    · simpa [tri, src] using hb
    · simpa [tri, src] using hc
  have hAle : A ≤ H.1 := affineSpan_le_of_subset_coe hsub
  have hAdim : Module.finrank ℝ A.direction = 2 :=
    (Affine.Simplex.fact_finrank_direction_affineSpan_eq (s := tri)).out
  have hdir : A.direction = H.1.direction :=
    Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hAle)
      (by rw [hAdim, H.2.2])
  have haA : a ∈ A := by
    exact mem_affineSpan ℝ ⟨0, by simp [tri, src]⟩
  have hAeq : A = H.1 := AffineSubspace.ext_of_direction_eq hdir ⟨a, haA, ha⟩
  apply Subtype.ext
  exact hAeq
theorem aux1222_plane_line_off_fiber_bound (X : Finset (E 3))
    (P : Finset (Plane 3)) (l : Line 3) (m q : ℝ) (hq : 0 < q)
    (hXm : (X.card : ℝ) ≤ m)
    (hoff : ∀ H ∈ P, l.1 ≤ H.1 → q ≤
      ((pointsOn X H).filter (fun x => x ∉ (l.1 : Set (E 3)))).card) :
    ((P.filter (fun H => l.1 ≤ H.1)).card : ℝ) ≤ m / q := by
  classical
  let F : Finset (Plane 3) := P.filter (fun H => l.1 ≤ H.1)
  let off (H : Plane 3) : Finset (E 3) :=
    (pointsOn X H).filter (fun x => x ∉ (l.1 : Set (E 3)))
  have hoffsub (H : Plane 3) : off H ⊆ X := by
    intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
  have hdisjoint : (F : Set (Plane 3)).PairwiseDisjoint off := by
    intro H hH H' hH' hne
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    have hxH : x ∈ H.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    have hxH' : x ∈ H'.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx').1).2
    have hmeet := aux1222_plane_meet_eq_common_line H H' hne l
      (Finset.mem_filter.mp hH).2 (Finset.mem_filter.mp hH').2
    have hxmeet : x ∈ H.1 ⊓ H'.1 :=
      (AffineSubspace.mem_inf_iff x H.1 H'.1).2 ⟨hxH, hxH'⟩
    have hxl : x ∈ l.1 := by rw [← hmeet]; exact hxmeet
    exact (Finset.mem_filter.mp hx).2 hxl
  let U : Finset (E 3) := F.biUnion off
  have hUsub : U ⊆ X := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨H, hH, hxH⟩
    exact hoffsub H hxH
  have hsum : (∑ H ∈ F, ((off H).card : ℝ)) ≤ m := by
    calc
      ∑ H ∈ F, ((off H).card : ℝ) = (U.card : ℝ) := by
        rw [Finset.card_biUnion hdisjoint]
        norm_cast
      _ ≤ (X.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hUsub)
      _ ≤ m := hXm
  have hprod : (F.card : ℝ) * q ≤ m := by
    calc
      (F.card : ℝ) * q = ∑ H ∈ F, q := by simp [mul_comm]
      _ ≤ ∑ H ∈ F, ((off H).card : ℝ) := by
        apply Finset.sum_le_sum
        intro H hH
        exact hoff H (Finset.mem_filter.mp hH).1 (Finset.mem_filter.mp hH).2
      _ ≤ m := hsum
  rw [show F = P.filter (fun H => l.1 ≤ H.1) from rfl] at hprod
  exact (le_div_iff₀ hq).2 (by simpa [mul_comm] using hprod)
theorem aux1222_plane_pair_energy_lower_variable (X : Finset (E 3))
    (P : Finset (Plane 3)) (m : ℝ) (hm : 0 < m)
    (hXm : (X.card : ℝ) ≤ m) (hXne : X.Nonempty) :
    (∑ H ∈ P, ((pointsOn X H).card : ℝ)) ^ 2 / m -
      ∑ H ∈ P, ((pointsOn X H).card : ℝ) ≤ (planePairEnergy X P : ℝ) := by
  classical
  let r : E 3 → ℕ := fun x => (P.filter (fun H => x ∈ H.1)).card
  have hinc : (∑ H ∈ P, (pointsOn X H).card) = ∑ x ∈ X, r x := by
    simp only [pointsOn, r, Finset.card_filter]
    rw [Finset.sum_comm]
  have hpair (x : E 3) :
      ((P.offDiag).filter (fun ab => x ∈ ab.1.1 ∧ x ∈ ab.2.1)).card =
        r x * (r x - 1) := by
    have hfilter :
        (P.offDiag).filter (fun ab => x ∈ ab.1.1 ∧ x ∈ ab.2.1) =
          (P.filter (fun H => x ∈ H.1)).offDiag := by
      ext ab
      simp only [Finset.mem_filter, Finset.mem_offDiag]
      aesop
    rw [hfilter, Finset.offDiag_card]
    have hn (n : ℕ) : n * n - n = n * (n - 1) := by
      cases n with
      | zero => simp
      | succ n => simp [Nat.succ_mul, Nat.mul_succ]
    simpa [r] using hn (P.filter (fun H => x ∈ H.1)).card
  have henergy : planePairEnergy X P = ∑ x ∈ X, r x * (r x - 1) := by
    simp only [planePairEnergy, Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    simpa only [Finset.card_filter] using hpair x
  have hincR : (∑ H ∈ P, ((pointsOn X H).card : ℝ)) =
      ∑ x ∈ X, (r x : ℝ) := by exact_mod_cast hinc
  have hcs : (∑ x ∈ X, (r x : ℝ)) ^ 2 ≤
      (X.card : ℝ) * ∑ x ∈ X, (r x : ℝ) ^ 2 := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := X) (f := fun x => (r x : ℝ)))
  have hsqlo : (∑ x ∈ X, (r x : ℝ)) ^ 2 / m ≤
      ∑ x ∈ X, (r x : ℝ) ^ 2 := by
    have hmul := hcs
    have hsumSq : 0 ≤ ∑ x ∈ X, (r x : ℝ) ^ 2 :=
      Finset.sum_nonneg fun x hx => sq_nonneg _
    have hcard : (X.card : ℝ) ≤ m := hXm
    have hle : (X.card : ℝ) * ∑ x ∈ X, (r x : ℝ) ^ 2 ≤
        m * ∑ x ∈ X, (r x : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hcard hsumSq
    rw [div_le_iff₀ hm]
    nlinarith
  have henergy' : (planePairEnergy X P : ℝ) =
      (∑ x ∈ X, (r x : ℝ) ^ 2) - ∑ x ∈ X, (r x : ℝ) := by
    rw [henergy]
    push_cast
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x hx
    cases hrx : r x with
    | zero => simp [hrx]
    | succ n => simp [hrx]; ring
  rw [hincR, henergy']
  nlinarith [hsqlo]
set_option maxHeartbeats 12000000 in
theorem aux1222_plane_pair_fixed_upper_effective
    (Cr Cs : ℝ) (hCr : 0 < Cr) (hCs : 0 < Cs)
    (X : Finset (E 3)) (P : Finset (Plane 3)) (H₀ : Plane 3)
    (m Hmin : ℝ) (hHmin : 1 ≤ Hmin) (hXm : (X.card : ℝ) ≤ m)
    (hHmem : H₀ ∈ P)
    (hplanes : ∀ H ∈ P, Hmin ≤ (pointsOn X H).card ∧
      ∀ l : Line 3, l.1 ≤ H.1 →
        ((pointsOn X l).card : ℝ) < ((pointsOn X H).card : ℝ) / 2)
    (hRich : ∀ L : Finset (Line 3), ∀ k : ℕ, 2 ≤ k →
      FiniteCardBound (richLines (pointsOn X H₀) k)
        (Cr * (((pointsOn X H₀).card : ℝ) ^ 2 / (k : ℝ) ^ 3 +
          ((pointsOn X H₀).card : ℝ) / k)))
    (hST : ∀ L : Finset (Line 3), (incidences (pointsOn X H₀) L : ℝ) ≤ Cs *
      (((pointsOn X H₀).card : ℝ) ^ ((2 : ℝ) / 3) * (L.card : ℝ) ^ ((2 : ℝ) / 3) +
        (pointsOn X H₀).card + L.card)) :
    (∑ H' ∈ P, if H₀ ≠ H' then ((aux1222_planePairPoints X H₀ H').card : ℝ) else 0) ≤
      2 * Real.sqrt ((pointsOn X H₀).card : ℝ) * P.card +
        2 * (Cs * (3 * (6 * Cr + 1) + 2)) * m *
          ((pointsOn X H₀).card : ℝ) / Hmin := by
  classical
  let I₀ : Finset (Plane 3) := P.filter
    (fun H' => H₀ ≠ H' ∧ (aux1222_planePairPoints X H₀ H').Nonempty)
  let Q := {H' : Plane 3 // H' ∈ I₀}
  let I : Finset Q := I₀.attach
  have hlineEx (q : Q) :
      ∃ l : Line 3, (l.1 : Set (E 3)) =
        (H₀.1 : Set (E 3)) ∩ (q.1.1 : Set (E 3)) := by
    rcases Finset.mem_filter.mp q.2 with ⟨_, hneq, hnonempty⟩
    rcases hnonempty with ⟨x, hx⟩
    have hx' : x ∈ X ∧ x ∈ H₀.1 ∧ x ∈ q.1.1 := by
      simpa [aux1222_planePairPoints, pointsOn, Finset.filter_filter, and_assoc,
        and_left_comm, and_comm] using hx
    exact aux1222_plane_intersection_is_line H₀ q.1 hneq ⟨x, hx'.2.1, hx'.2.2⟩
  let lineOf : Q → Line 3 := fun q => Classical.choose (hlineEx q)
  have hlineSpec (q : Q) :
      (lineOf q : Set (E 3)) = (H₀.1 : Set (E 3)) ∩ (q.1.1 : Set (E 3)) := by
    simpa using Classical.choose_spec (hlineEx q)
  have hlineMem (q : Q) (x : E 3) :
      x ∈ (lineOf q : Set (E 3)) ↔ x ∈ H₀.1 ∧ x ∈ q.1.1 := by
    have heq := congrArg (fun s : Set (E 3) => x ∈ s) (hlineSpec q)
    rw [heq]
    exact Set.mem_inter_iff x _ _
  have hlineInside (q : Q) : (lineOf q).1 ≤ H₀.1 := by
    intro x hx
    exact (hlineMem q x).mp hx |>.1
  have hlineInsidePlane (q : Q) : (lineOf q).1 ≤ q.1.1 := by
    intro x hx
    exact (hlineMem q x).mp hx |>.2
  have hpairLineEq (q : Q) :
      aux1222_planePairPoints X H₀ q.1 = pointsOn X (lineOf q) := by
    ext x
    simp only [aux1222_planePairPoints, pointsOn, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hxX, hxH⟩, hxH'⟩
      refine ⟨hxX, ?_⟩
      exact (hlineMem q x).mpr ⟨hxH, hxH'⟩
    · rintro ⟨hxX, hxl⟩
      have hxmeet := (hlineMem q x).mp hxl
      exact ⟨⟨hxX, hxmeet.1⟩, hxmeet.2⟩
  have hlinePointsEq (q : Q) :
      pointsOn X (lineOf q) = pointsOn (pointsOn X H₀) (lineOf q) := by
    ext x
    simp only [pointsOn, Finset.mem_filter]
    constructor
    · rintro ⟨hxX, hxl⟩
      exact ⟨⟨hxX, hlineInside q hxl⟩, hxl⟩
    · rintro ⟨⟨hxX, hxH⟩, hxl⟩
      exact ⟨hxX, hxl⟩
  let n : ℝ := (pointsOn X H₀).card
  let LheavyQ : Finset Q := I.filter
    (fun q => 2 * Real.sqrt n ≤ ((pointsOn X (lineOf q)).card : ℝ))
  let Lheavy : Finset (Line 3) := LheavyQ.image lineOf
  let LlowQ : Finset Q := I.filter
    (fun q => ((pointsOn X (lineOf q)).card : ℝ) < 2 * Real.sqrt n)
  have hLheavyMap : ∀ q ∈ LheavyQ, lineOf q ∈ Lheavy :=
    fun q hq => Finset.mem_image.mpr ⟨q, hq, rfl⟩
  have hLheavySubset : ∀ l ∈ Lheavy,
      l ∈ richLines (pointsOn X H₀) (Nat.floor (2 * Real.sqrt n)) := by
    intro l hl
    rcases Finset.mem_image.mp hl with ⟨q, hq, rfl⟩
    change (Nat.floor (2 * Real.sqrt n) : ℝ) ≤
      ((pointsOn (pointsOn X H₀) (lineOf q)).card : ℝ)
    rw [← hlinePointsEq q]
    exact le_trans (Nat.floor_le (by positivity)) (Finset.mem_filter.mp hq).2
  have hnmin : Hmin ≤ n := by
    simpa [n] using (hplanes H₀ hHmem).1
  have hn1 : 1 ≤ n := le_trans hHmin hnmin
  have hroot1 : 1 ≤ Real.sqrt n := by
    have hs2 := Real.sq_sqrt (show 0 ≤ n by linarith)
    nlinarith [Real.sqrt_nonneg n, hs2]
  have hk2 : 2 ≤ Nat.floor (2 * Real.sqrt n) := by
    have hf := Nat.floor_mono (show (2 : ℝ) ≤ 2 * Real.sqrt n by nlinarith)
    simpa using hf
  have hLheavyBound : (Lheavy.card : ℝ) ≤ (6 * Cr + 1) * Real.sqrt n := by
    obtain ⟨hRichFin, hRichCount⟩ := hRich Lheavy (Nat.floor (2 * Real.sqrt n)) hk2
    have hcardSubset : Lheavy.card ≤ hRichFin.toFinset.card :=
      Finset.card_le_card (by
        intro l hl
        exact (hRichFin.mem_toFinset).mpr (hLheavySubset l hl))
    have hRichCount' :
        (hRichFin.toFinset.card : ℝ) ≤ Cr *
          (n ^ 2 / (Nat.floor (2 * Real.sqrt n) : ℝ) ^ 3 +
            n / Nat.floor (2 * Real.sqrt n)) := by
      have hcard : (richLines (pointsOn X H₀) (Nat.floor (2 * Real.sqrt n))).ncard =
          hRichFin.toFinset.card :=
        Set.ncard_eq_toFinset_card _ hRichFin
      rw [← hcard]
      simpa [n] using hRichCount
    have hHminNonneg : 0 ≤ Hmin := le_trans (by norm_num : (0 : ℝ) ≤ 1) hHmin
    have hnnonneg : 0 ≤ n := le_trans hHminNonneg hnmin
    have hkLower : Real.sqrt n ≤ (Nat.floor (2 * Real.sqrt n) : ℝ) := by
      have hf := Nat.lt_floor_add_one (2 * Real.sqrt n)
      nlinarith [hroot1]
    have hsmall := aux1222_rich_line_sqrt_bound Cr n n hCr hn1 hnnonneg
      (by nlinarith) (Nat.floor (2 * Real.sqrt n)) hkLower
    calc
      (Lheavy.card : ℝ) ≤ (hRichFin.toFinset.card : ℝ) := Nat.cast_le.mpr hcardSubset
      _ ≤ 6 * Cr * Real.sqrt n := le_trans hRichCount' hsmall
      _ ≤ (6 * Cr + 1) * Real.sqrt n := by nlinarith [Real.sqrt_pos.2 (by linarith : 0 < n)]
  let A : ℝ := 6 * Cr + 1
  have hA : 1 ≤ A := by dsimp [A]; linarith
  have hHminNonneg : 0 ≤ Hmin := le_trans (by norm_num : (0 : ℝ) ≤ 1) hHmin
  have hNnonneg : 0 ≤ n := le_trans hHminNonneg hnmin
  have hLnonneg : 0 ≤ (Lheavy.card : ℝ) := Nat.cast_nonneg _
  have hSTbound : (incidences (pointsOn X H₀) Lheavy : ℝ) ≤
      (Cs * (3 * A + 2)) * n := by
    have hST' := hST Lheavy
    have hscale := aux1222_st_rpow_scale n A n (Lheavy.card : ℝ) hn1 hA hNnonneg
      (by nlinarith) hLnonneg hLheavyBound
    have hscale' : n ^ ((2 : ℝ) / 3) * (Lheavy.card : ℝ) ^ ((2 : ℝ) / 3) +
        (pointsOn X H₀).card + Lheavy.card ≤ (3 * A + 2) * n := by
      have hscale'' := hscale
      rw [show 2 * A + 2 + A = 3 * A + 2 by ring] at hscale''
      simpa [n] using hscale''
    calc
      (incidences (pointsOn X H₀) Lheavy : ℝ) ≤ Cs *
          (n ^ ((2 : ℝ) / 3) * (Lheavy.card : ℝ) ^ ((2 : ℝ) / 3) +
            (pointsOn X H₀).card + Lheavy.card) := by simpa [n] using hST'
      _ ≤ Cs * ((3 * A + 2) * n) := by
        exact mul_le_mul_of_nonneg_left hscale' hCs.le
      _ = (Cs * (3 * A + 2)) * n := by ring
  have hincSum : (incidences (pointsOn X H₀) Lheavy : ℝ) =
      ∑ l ∈ Lheavy, ((pointsOn (pointsOn X H₀) l).card : ℝ) := by
    have hn' : incidences (pointsOn X H₀) Lheavy =
        ∑ l ∈ Lheavy, (pointsOn (pointsOn X H₀) l).card := by
      simp only [incidences, lineMultiplicity, pointsOn, Finset.card_filter]
      rw [Finset.sum_comm]
    exact_mod_cast hn'
  have hfiber (l : Line 3) (hl : l ∈ Lheavy) :
      ((LheavyQ.filter (fun q => lineOf q = l)).card : ℝ) ≤ 2 * m / Hmin := by
    let Fq := LheavyQ.filter (fun q => lineOf q = l)
    let Fplane := P.filter (fun H' => l.1 ≤ H'.1)
    let imagePlanes := Fq.image (fun q : Q => q.1)
    have hvalinj : Function.Injective (fun q : Q => q.1) := Subtype.val_injective
    have hcardImage : imagePlanes.card = Fq.card := by
      dsimp [imagePlanes]
      exact Finset.card_image_of_injective _ hvalinj
    have himageSub : imagePlanes ⊆ Fplane := by
      intro H' hH'
      rcases Finset.mem_image.mp hH' with ⟨q, hq, rfl⟩
      have hmem := Finset.mem_filter.mp q.2
      refine Finset.mem_filter.mpr ⟨hmem.1, ?_⟩
      have hlineEq := (Finset.mem_filter.mp hq).2
      rw [← hlineEq]
      exact hlineInsidePlane q
    have hoffplane (H' : Plane 3) (hH' : H' ∈ P) (hlH : l.1 ≤ H'.1) :
        Hmin / 2 ≤ ((pointsOn X H').filter
          (fun x => x ∉ (l.1 : Set (E 3)))).card := by
      have hph := hplanes H' hH'
      have hlineSub : pointsOn X l ⊆ pointsOn X H' := by
        intro x hx
        simp only [pointsOn, Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, hlH hx.2⟩
      have hlineFilter : (pointsOn X H').filter
          (fun x => x ∈ (l.1 : Set (E 3))) = pointsOn X l := by
        ext x
        simp only [pointsOn, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hxX, hxH⟩, hxl⟩
          exact ⟨hxX, hxl⟩
        · intro hx
          exact ⟨⟨hx.1, hlH hx.2⟩, hx.2⟩
      have hpartition := Finset.card_filter_add_card_filter_not
        (s := pointsOn X H') (fun x => x ∈ (l.1 : Set (E 3)))
      have hpartition' : (pointsOn X l).card +
          ((pointsOn X H').filter (fun x => x ∉ (l.1 : Set (E 3)))).card =
            (pointsOn X H').card := by
        rw [← hlineFilter]
        exact hpartition
      have hcap := hph.2 l hlH
      have hpartR : ((pointsOn X l).card : ℝ) +
          ((pointsOn X H').filter
            (fun x => x ∉ (l.1 : Set (E 3)))).card = (pointsOn X H').card := by
        exact_mod_cast hpartition'
      have hN := hph.1
      nlinarith
    have hfiberPlanes := aux1222_plane_line_off_fiber_bound X P l m (Hmin / 2)
      (by linarith) hXm hoffplane
    calc
      (Fq.card : ℝ) = (imagePlanes.card : ℝ) := by rw [hcardImage]
      _ ≤ (Fplane.card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card himageSub)
      _ ≤ m / (Hmin / 2) := hfiberPlanes
      _ = 2 * m / Hmin := by field_simp [ne_of_gt (by linarith : 0 < Hmin)] <;> ring
  have hI₀subP : I₀ ⊆ P := by
    intro H' hH'
    simpa [I₀] using (Finset.mem_filter.mp hH').1
  have hIcard : I.card = I₀.card := by
    change I₀.attach.card = I₀.card
    rw [Finset.card_attach]
  have hIcardP : I.card ≤ P.card := by
    calc I.card = I₀.card := hIcard
      _ ≤ P.card := Finset.card_le_card hI₀subP
  have hsumI₀ :
      (∑ H' ∈ P, if H₀ ≠ H' then ((aux1222_planePairPoints X H₀ H').card : ℝ) else 0) =
        ∑ H' ∈ I₀, ((aux1222_planePairPoints X H₀ H').card : ℝ) := by
    have hcond :
        (∑ H' ∈ I₀, ((aux1222_planePairPoints X H₀ H').card : ℝ)) =
          ∑ H' ∈ I₀, (if H₀ ≠ H' then ((aux1222_planePairPoints X H₀ H').card : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro H' hH'
      simp [(Finset.mem_filter.mp hH').2.1]
    have hsubsetSum :
        (∑ H' ∈ I₀, (if H₀ ≠ H' then ((aux1222_planePairPoints X H₀ H').card : ℝ) else 0)) =
          ∑ H' ∈ P, (if H₀ ≠ H' then ((aux1222_planePairPoints X H₀ H').card : ℝ) else 0) := by
      apply Finset.sum_subset hI₀subP
      intro H' hH' hnot
      by_cases hneq : H₀ ≠ H'
      · have hEmpty : aux1222_planePairPoints X H₀ H' = ∅ := by
          by_contra hne
          apply hnot
          exact Finset.mem_filter.mpr ⟨hH', hneq,
            Finset.nonempty_iff_ne_empty.mpr hne⟩
        simp [hneq, hEmpty]
      · simp [hneq]
    exact hsubsetSum.symm.trans hcond.symm
  have hsumI :
      (∑ H' ∈ P, if H₀ ≠ H' then ((aux1222_planePairPoints X H₀ H').card : ℝ) else 0) =
        ∑ q ∈ I, ((aux1222_planePairPoints X H₀ q.1).card : ℝ) := by
    calc
      _ = ∑ H' ∈ I₀, ((aux1222_planePairPoints X H₀ H').card : ℝ) := hsumI₀
      _ = ∑ q ∈ I, ((aux1222_planePairPoints X H₀ q.1).card : ℝ) := by
        change (∑ H' ∈ I₀, ((aux1222_planePairPoints X H₀ H').card : ℝ)) =
          (∑ q ∈ I₀.attach, ((aux1222_planePairPoints X H₀ q.1).card : ℝ))
        rw [← Finset.sum_attach]
  have hsumLine :
      (∑ q ∈ I, ((aux1222_planePairPoints X H₀ q.1).card : ℝ)) =
        ∑ q ∈ I, ((pointsOn X (lineOf q)).card : ℝ) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [hpairLineEq q]
  have hsplit :
      (∑ q ∈ I, ((pointsOn X (lineOf q)).card : ℝ)) =
        (∑ q ∈ LlowQ, ((pointsOn X (lineOf q)).card : ℝ)) +
          (∑ q ∈ LheavyQ, ((pointsOn X (lineOf q)).card : ℝ)) := by
    have hunion : LlowQ ∪ LheavyQ = I := by
      ext q
      simp only [Finset.mem_union, Finset.mem_filter, LlowQ, LheavyQ,
        Finset.mem_attach, true_and]
      constructor
      · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
      · intro hq
        rcases lt_or_ge ((pointsOn X (lineOf q)).card : ℝ) (2 * Real.sqrt n) with h | h
        · exact Or.inl ⟨hq, h⟩
        · exact Or.inr ⟨hq, h⟩
    have hdisj : Disjoint LlowQ LheavyQ := by
      rw [Finset.disjoint_left]
      intro q hq hq'
      exact (not_le_of_gt (Finset.mem_filter.mp hq).2) (Finset.mem_filter.mp hq').2
    rw [← hunion, Finset.sum_union hdisj]
  have hlowBound :
      (∑ q ∈ LlowQ, ((pointsOn X (lineOf q)).card : ℝ)) ≤
        2 * Real.sqrt n * P.card := by
    calc
      (∑ q ∈ LlowQ, ((pointsOn X (lineOf q)).card : ℝ)) ≤
          ∑ q ∈ LlowQ, (2 * Real.sqrt n) := by
        apply Finset.sum_le_sum
        intro q hq
        exact le_of_lt (Finset.mem_filter.mp hq).2
      _ = 2 * Real.sqrt n * LlowQ.card := by simp [mul_comm]
      _ ≤ 2 * Real.sqrt n * P.card := by
        have hLlowSub : LlowQ ⊆ I := by
          intro q hq
          exact (Finset.mem_filter.mp hq).1
        have hcard : LlowQ.card ≤ P.card :=
          calc
            LlowQ.card ≤ I.card := Finset.card_le_card hLlowSub
            _ ≤ P.card := hIcardP
        have hcardReal : (LlowQ.card : ℝ) ≤ P.card := by exact_mod_cast hcard
        have hcoeff : 0 ≤ 2 * Real.sqrt n := mul_nonneg (by norm_num) (Real.sqrt_nonneg n)
        exact mul_le_mul_of_nonneg_left hcardReal hcoeff
  have hhighBound :
      (∑ q ∈ LheavyQ, ((pointsOn X (lineOf q)).card : ℝ)) ≤
        2 * (Cs * (3 * A + 2)) * m * n / Hmin := by
    have hmap : ∀ q ∈ LheavyQ, lineOf q ∈ Lheavy := hLheavyMap
    have hfiberSum :
        (∑ q ∈ LheavyQ, ((pointsOn X (lineOf q)).card : ℝ)) =
          ∑ l ∈ Lheavy,
            ∑ q ∈ LheavyQ with lineOf q = l, ((pointsOn X (lineOf q)).card : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to hmap _).symm
    have hLheavyLineEq (l : Line 3) (hl : l ∈ Lheavy) :
        pointsOn X l = pointsOn (pointsOn X H₀) l := by
      rcases Finset.mem_image.mp hl with ⟨q, hq, rfl⟩
      exact hlinePointsEq q
    have hconstantFiber (l : Line 3) (hl : l ∈ Lheavy) :
        (∑ q ∈ LheavyQ with lineOf q = l,
          ((pointsOn X (lineOf q)).card : ℝ)) =
          ((LheavyQ.filter (fun q => lineOf q = l)).card : ℝ) *
            ((pointsOn X l).card : ℝ) := by
      change (∑ q ∈ LheavyQ.filter (fun q => lineOf q = l),
        ((pointsOn X (lineOf q)).card : ℝ)) = _
      calc
        _ = ∑ q ∈ LheavyQ.filter (fun q => lineOf q = l),
            ((pointsOn X l).card : ℝ) := by
              apply Finset.sum_congr rfl
              intro q hq
              exact congrArg (fun l' => ((pointsOn X l').card : ℝ))
                (Finset.mem_filter.mp hq).2
        _ = _ := aux1222_finset_sum_const_real _ _
    have hlineOcc :
        (∑ l ∈ Lheavy, ((pointsOn X l).card : ℝ)) =
          (incidences (pointsOn X H₀) Lheavy : ℝ) := by
      calc
        _ = ∑ l ∈ Lheavy, ((pointsOn (pointsOn X H₀) l).card : ℝ) := by
          apply Finset.sum_congr rfl
          intro l hl
          rw [hLheavyLineEq l hl]
        _ = _ := hincSum.symm
    have hheavyLe :
        (∑ l ∈ Lheavy,
          ((LheavyQ.filter (fun q => lineOf q = l)).card : ℝ) *
            ((pointsOn X l).card : ℝ)) ≤
          (2 * m / Hmin) * (incidences (pointsOn X H₀) Lheavy : ℝ) := by
      have hterm (l : Line 3) (hl : l ∈ Lheavy) :
          ((LheavyQ.filter (fun q => lineOf q = l)).card : ℝ) *
              ((pointsOn X l).card : ℝ) ≤
            (2 * m / Hmin) * ((pointsOn X l).card : ℝ) :=
        mul_le_mul_of_nonneg_right (hfiber l hl) (Nat.cast_nonneg _)
      calc
        _ ≤ ∑ l ∈ Lheavy, (2 * m / Hmin) * ((pointsOn X l).card : ℝ) :=
          Finset.sum_le_sum hterm
        _ = (2 * m / Hmin) *
            (∑ l ∈ Lheavy, ((pointsOn X l).card : ℝ)) := by rw [Finset.mul_sum]
        _ = (2 * m / Hmin) * (incidences (pointsOn X H₀) Lheavy : ℝ) :=
          congrArg (fun t : ℝ => (2 * m / Hmin) * t) hlineOcc
    rw [hfiberSum]
    calc
      (∑ l ∈ Lheavy,
        ∑ q ∈ LheavyQ with lineOf q = l, ((pointsOn X (lineOf q)).card : ℝ)) ≤
          ∑ l ∈ Lheavy,
            ((LheavyQ.filter (fun q => lineOf q = l)).card : ℝ) *
              ((pointsOn X l).card : ℝ) := by
                apply Finset.sum_le_sum
                intro l hl
                rw [hconstantFiber l hl]
      _ ≤ (2 * m / Hmin) * (incidences (pointsOn X H₀) Lheavy : ℝ) := hheavyLe
      _ ≤ (2 * m / Hmin) * ((Cs * (3 * A + 2)) * n) := by
        exact mul_le_mul_of_nonneg_left hSTbound
          (div_nonneg (mul_nonneg (by norm_num) (le_trans (Nat.cast_nonneg _) hXm))
            (by linarith))
      _ = 2 * (Cs * (3 * A + 2)) * m * n / Hmin := by
        field_simp [ne_of_gt (by linarith : 0 < Hmin)] <;> ring
  rw [hsumI, hsumLine, hsplit]
  calc
    (∑ q ∈ LlowQ, ((pointsOn X (lineOf q)).card : ℝ)) +
        (∑ q ∈ LheavyQ, ((pointsOn X (lineOf q)).card : ℝ)) ≤
      2 * Real.sqrt n * P.card +
        2 * (Cs * (3 * A + 2)) * m * n / Hmin := add_le_add hlowBound hhighBound
    _ = 2 * Real.sqrt ((pointsOn X H₀).card : ℝ) * P.card +
        2 * (Cs * (3 * (6 * Cr + 1) + 2)) * m *
          ((pointsOn X H₀).card : ℝ) / Hmin := by simp [n, A]
theorem aux1222_richestLineOccupancy_le (X : Finset (E 3)) (H : Plane 3) :
    richestLineOccupancy X H ≤ (pointsOn X H).card := by
  classical
  unfold richestLineOccupancy
  apply csSup_le'
  intro n hn
  rcases hn with ⟨l, hl, hcard⟩
  rw [← hcard]
  apply Finset.card_le_card
  intro x hx
  simp only [pointsOn, Finset.mem_filter] at hx ⊢
  exact ⟨hx.1, hl hx.2⟩
theorem aux1222_line_occupancy_le_richest (X : Finset (E 3)) (H : Plane 3)
    (l : Line 3) (hl : l.1 ≤ H.1) :
    (pointsOn X l).card ≤ richestLineOccupancy X H := by
  classical
  unfold richestLineOccupancy
  have hmem : (pointsOn X l).card ∈
      {n : ℕ | ∃ l' : Line 3, l'.1 ≤ H.1 ∧ (pointsOn X l').card = n} :=
    ⟨l, hl, rfl⟩
  have hbdd : BddAbove {n : ℕ | ∃ l' : Line 3, l'.1 ≤ H.1 ∧
      (pointsOn X l').card = n} := by
    refine ⟨(pointsOn X H).card, ?_⟩
    intro n hn
    rcases hn with ⟨l', hl', hcard⟩
    rw [← hcard]
    apply Finset.card_le_card
    intro x hx
    simp only [pointsOn, Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, hl' hx.2⟩
  exact le_csSup hbdd hmem
noncomputable def aux1222_lineFlatOfDistinct_effective (p q : E 3) (hpq : p ≠ q) : Line 3 := by
  let L : AffineSubspace ℝ (E 3) := line[ℝ, p, q]
  refine ⟨L, ?_, ?_⟩
  · exact ⟨p, by simpa [L] using left_mem_affineSpan_pair ℝ p q⟩
  · have hdir : L.direction = Submodule.span ℝ {(q - p : E 3)} := by
      change (line[ℝ, p, q]).direction = _
      rw [direction_affineSpan]
      rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_insert p ({q} : Set (E 3)))]
      simp [vsub_eq_sub]
    rw [hdir]
    exact finrank_span_singleton (sub_ne_zero.mpr hpq.symm)
theorem aux1222_exists_line_containing_of_collinear_effective {S : Finset (E 3)}
    (hcard : 2 ≤ S.card) (hcol : Collinear ℝ (S : Set (E 3))) :
    ∃ l : Line 3, ∀ x ∈ S, x ∈ l.1 := by
  obtain ⟨p, q, hp, hq, hpq⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < S.card)
  refine ⟨aux1222_lineFlatOfDistinct_effective p q hpq, ?_⟩
  intro z hz
  change z ∈ line[ℝ, p, q]
  rw [hcol.affineSpan_eq_of_ne (by simpa using hp) (by simpa using hq) hpq]
  exact mem_affineSpan ℝ (Finset.mem_coe.mpr hz)
theorem aux1222_exists_line_in_plane_containing_of_collinear_effective
    {S : Finset (E 3)} (H : Plane 3)
    (hsubset : ∀ x ∈ S, x ∈ H.1) (hcard : 2 ≤ S.card)
    (hcol : Collinear ℝ (S : Set (E 3))) :
    ∃ l : Line 3, l.1 ≤ H.1 ∧ ∀ x ∈ S, x ∈ l.1 := by
  obtain ⟨p, q, hp, hq, hpq⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < S.card)
  let l := aux1222_lineFlatOfDistinct_effective p q hpq
  refine ⟨l, ?_, ?_⟩
  · change line[ℝ, p, q] ≤ H.1
    apply affineSpan_le_of_subset_coe
    intro x hx
    have hx' : x = p ∨ x = q := by simpa using hx
    rcases hx' with hxp | hxq
    · rw [hxp]
      exact hsubset p hp
    · rw [hxq]
      exact hsubset q hq
  · intro z hz
    change z ∈ line[ℝ, p, q]
    rw [hcol.affineSpan_eq_of_ne (by simpa using hp) (by simpa using hq) hpq]
    exact mem_affineSpan ℝ (Finset.mem_coe.mpr hz)
theorem aux1222_effectiveSize_le_offLine_card (X : Finset (E 3))
    (H : Plane 3) (l : Line 3) (hl : l.1 ≤ H.1) :
    effectiveSize X H ≤
      ((pointsOn X H).filter (fun x => x ∉ (l.1 : Set (E 3)))).card := by
  classical
  have hline : (pointsOn X l).card ≤ richestLineOccupancy X H :=
    aux1222_line_occupancy_le_richest X H l hl
  have hlineFilter : (pointsOn X H).filter
      (fun x => x ∈ (l.1 : Set (E 3))) = pointsOn X l := by
    ext x
    simp only [pointsOn, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hxX, hxH⟩, hxl⟩
      exact ⟨hxX, hxl⟩
    · intro hx
      exact ⟨⟨hx.1, hl hx.2⟩, hx.2⟩
  have hpartition := Finset.card_filter_add_card_filter_not
    (s := pointsOn X H) (fun x => x ∈ (l.1 : Set (E 3)))
  have hpartition' : (pointsOn X l).card +
      ((pointsOn X H).filter (fun x => x ∉ (l.1 : Set (E 3)))).card =
        (pointsOn X H).card := by
    rw [← hlineFilter]
    exact hpartition
  have hmax := aux1222_richestLineOccupancy_le X H
  dsimp [effectiveSize]
  omega
set_option maxHeartbeats 12000000 in
theorem mot_effective_planes : ∃ C K : ℝ, 0 < C ∧ 0 < K ∧
    ∀ (X : Finset (E 3)) (m H : ℝ), 1 ≤ m → (X.card : ℝ) ≤ m →
      C * m ^ ((2 : ℝ) / 3) ≤ H →
      FiniteCardBound {Hplane : Plane 3 | H ≤ (effectiveSize X Hplane : ℝ)} (K * m ^ 2 / H ^ 2) := by
  classical
  obtain ⟨Cr, hCr, hRich⟩ := ci_st_rich
  obtain ⟨Cs, hCs, hST⟩ := ci_st
  let D : ℝ := 2 * (Cs * (3 * (6 * Cr + 1) + 2))
  let K₂ : ℝ := 68 * Cr + 2 * (1 + D)
  have hK₂ : 0 < K₂ := by dsimp [K₂, D]; positivity
  refine ⟨8, K₂, by norm_num, hK₂, ?_⟩
  intro X m H hm hXm hthreshold
  let S : Set (Plane 3) := {Hplane | H ≤ (effectiveSize X Hplane : ℝ)}
  have hmpos : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hmPow : 1 ≤ m ^ ((2 : ℝ) / 3) := Real.one_le_rpow hm (by norm_num)
  have hH8 : 8 ≤ H := by linarith only [hthreshold, hmPow]
  have hHpos : 0 < H := lt_of_lt_of_le (by norm_num) hH8
  have htargetOcc (Q : Plane 3) (hQ : Q ∈ S) :
      H ≤ (pointsOn X Q).card := by
    change H ≤ (effectiveSize X Q : ℝ) at hQ
    have hEff : effectiveSize X Q ≤ (pointsOn X Q).card := by
      simp [effectiveSize]
    exact hQ.trans (by exact_mod_cast hEff)
  by_cases hHm : H ≤ m
  · have hnotcol (Q : Plane 3) (hQ : Q ∈ S) :
        ¬ Collinear ℝ (pointsOn X Q : Set (E 3)) := by
      have hcard3 : 3 ≤ (pointsOn X Q).card := by
        exact_mod_cast (show (3 : ℝ) ≤ (pointsOn X Q).card by
          linarith [hH8, htargetOcc Q hQ])
      intro hcol
      obtain ⟨l, hlQ, hall⟩ := aux1222_exists_line_in_plane_containing_of_collinear_effective Q
        (by intro x hx; exact (Finset.mem_filter.mp hx).2) (by omega) hcol
      have hpoints : pointsOn X l = pointsOn X Q := by
        ext x
        simp only [pointsOn, Finset.mem_filter]
        constructor
        · rintro ⟨hxX, hxl⟩
          exact ⟨hxX, hlQ hxl⟩
        · rintro ⟨hxX, hxQ⟩
          have hxpoints : x ∈ pointsOn X Q := by
            simp [pointsOn, hxX, hxQ]
          exact ⟨hxX, hall x hxpoints⟩
      have hrich : richestLineOccupancy X Q = (pointsOn X Q).card := by
        apply le_antisymm
        · exact aux1222_richestLineOccupancy_le X Q
        · rw [← hpoints]
          exact aux1222_line_occupancy_le_richest X Q l hlQ
      have heff : effectiveSize X Q = 0 := by simp [effectiveSize, hrich]
      change H ≤ (effectiveSize X Q : ℝ) at hQ
      rw [heff] at hQ
      norm_num at hQ
      linarith [hHpos]
    let T : Finset (E 3 × E 3 × E 3) := X.product (X.product X)
    let U : Finset (E 3 × E 3 × E 3) := T.filter
      (fun t => ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set (E 3)))
    let f : {t : E 3 × E 3 × E 3 // t ∈ U} → Plane 3 := fun t =>
      aux1222_planeOfNoncollinearTriple t.1.1 t.1.2.1 t.1.2.2
        (Finset.mem_filter.mp t.2 |>.2)
    let F : Finset (Plane 3) := U.attach.image f
    have hSsub : S ⊆ (F : Set (Plane 3)) := by
      intro Q hQ
      obtain ⟨a, ha, b, hb, c, hc, habc⟩ :=
        aux1222_exists_noncollinear_triple_for_plane_aux (pointsOn X Q) (hnotcol Q hQ)
      let t : E 3 × E 3 × E 3 := (a, (b, c))
      have haX : a ∈ X := (Finset.mem_filter.mp ha).1
      have hbX : b ∈ X := (Finset.mem_filter.mp hb).1
      have hcX : c ∈ X := (Finset.mem_filter.mp hc).1
      have htU : t ∈ U := by
        apply Finset.mem_filter.mpr
        constructor
        · simp [T, t, Finset.mem_product, haX, hbX, hcX]
        · simpa [t] using habc
      let u : {t : E 3 × E 3 × E 3 // t ∈ U} := ⟨t, htU⟩
      have hfu : f u = Q := by
        apply aux1222_planeOfNoncollinearTriple_eq a b c habc Q
        · exact (Finset.mem_filter.mp ha).2
        · exact (Finset.mem_filter.mp hb).2
        · exact (Finset.mem_filter.mp hc).2
      have huF : f u ∈ F := Finset.mem_image.mpr ⟨u, Finset.mem_attach _ _, rfl⟩
      change Q ∈ (F : Set (Plane 3))
      rwa [← hfu]
    have hSfinite : S.Finite := F.finite_toSet.subset hSsub
    let Pall : Finset (Plane 3) := hSfinite.toFinset
    have hPall (Q : Plane 3) : Q ∈ Pall ↔ Q ∈ S := hSfinite.mem_toFinset
    let isDom (Q : Plane 3) : Prop := ∃ l : Line 3,
      l.1 ≤ Q.1 ∧ ((pointsOn X Q).card : ℝ) / 2 ≤ (pointsOn X l).card
    let Pdom : Finset (Plane 3) := Pall.filter isDom
    let Pnon : Finset (Plane 3) := Pall.filter (fun Q => ¬ isDom Q)
    have hpartition := Finset.card_filter_add_card_filter_not (s := Pall) isDom
    have hPnonOcc (Q : Plane 3) (hQ : Q ∈ Pnon) :
        H ≤ (pointsOn X Q).card ∧
          ∀ l : Line 3, l.1 ≤ Q.1 →
            ((pointsOn X l).card : ℝ) < ((pointsOn X Q).card : ℝ) / 2 := by
      have hQall : Q ∈ Pall := (Finset.mem_filter.mp hQ).1
      have hQS : Q ∈ S := (hPall Q).1 hQall
      refine ⟨htargetOcc Q hQS, ?_⟩
      intro l hl
      have hnotdom := (Finset.mem_filter.mp hQ).2
      by_contra hn
      have hdom : isDom Q := ⟨l, hl, le_of_not_gt hn⟩
      exact hnotdom hdom
    have hXocc (Q : Plane 3) : (pointsOn X Q).card ≤ X.card := by
      apply Finset.card_le_card
      intro x hx
      exact (Finset.mem_filter.mp hx).1
    have hXoccReal (Q : Plane 3) : ((pointsOn X Q).card : ℝ) ≤ m := by
      exact (Nat.cast_le.mpr (hXocc Q)).trans hXm
    let k : ℕ := Nat.floor (H / 2)
    have hk2 : 2 ≤ k := by
      have hf := Nat.floor_mono (show (4 : ℝ) ≤ H / 2 by linarith [hH8])
      have hf' : 4 ≤ k := by simpa [k] using hf
      omega
    let Rbound := (hRich 3 X (∅ : Finset (Line 3)) k hk2).2
    let R : Finset (Line 3) := Rbound.1.toFinset
    have hRcard : (R.card : ℝ) ≤ Cr *
        (((X.card : ℝ) ^ 2 / (k : ℝ) ^ 3) + (X.card : ℝ) / k) := by
      have h := Rbound.2
      simpa [R, Set.ncard_eq_toFinset_card (richLines X k) Rbound.1] using h
    have hRmem (l : Line 3) (hl : l ∈ R) :
        (k : ℝ) ≤ (pointsOn X l).card := by
      exact (Rbound.1.mem_toFinset).mp hl
    have hkH : H / 4 ≤ (k : ℝ) := by
      have hf := Nat.lt_floor_add_one (H / 2)
      change H / 2 < (k : ℝ) + 1 at hf
      linarith only [hf,hH8]
    have hmPow43 : m ≤ m ^ ((4 : ℝ) / 3) := by
      have h := Real.rpow_le_rpow_of_exponent_le (x := m) hm
        (y := (1 : ℝ)) (z := (4 : ℝ) / 3) (by norm_num)
      simpa using h
    have hpow23 : (m ^ ((2 : ℝ) / 3)) ^ 2 = m ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_natCast]
      rw [← Real.rpow_mul (le_of_lt hmpos)]
      norm_num
    have hHsq : m ≤ H ^ 2 := by
      have hbase : (8 * m ^ ((2 : ℝ) / 3)) ^ 2 ≤ H ^ 2 := by gcongr
      rw [show (8 * m ^ ((2 : ℝ) / 3)) ^ 2 =
        64 * m ^ ((4 : ℝ) / 3) by rw [mul_pow, hpow23]; ring] at hbase
      linarith only [hbase, hmPow43, hm]
    have hRupper : (R.card : ℝ) ≤ 68 * Cr * m / H := by
      have hkpos : 0 < (k : ℝ) :=
        lt_of_lt_of_le (by positivity : (0 : ℝ) < H / 4) hkH
      have hnum : (X.card : ℝ) ^ 2 ≤ m ^ 2 := by gcongr
      have hterms :
          (X.card : ℝ) ^ 2 / (k : ℝ) ^ 3 + (X.card : ℝ) / k ≤
            64 * m ^ 2 / H ^ 3 + 4 * m / H := by
        have hfirst : (X.card : ℝ) ^ 2 / (k : ℝ) ^ 3 ≤ 64 * m ^ 2 / H ^ 3 := by
          have hk3 : (H / 4) ^ 3 ≤ (k : ℝ) ^ 3 := by gcongr
          have hk3' : H ^ 3 ≤ 64 * (k : ℝ) ^ 3 := by nlinarith only [hk3]
          apply (div_le_div_iff₀ (by positivity : 0 < (k : ℝ) ^ 3)
            (by positivity : 0 < H ^ 3)).2
          calc
            (X.card : ℝ) ^ 2 * H ^ 3 ≤ m ^ 2 * H ^ 3 :=
              mul_le_mul_of_nonneg_right hnum (by positivity)
            _ ≤ 64 * m ^ 2 * (k : ℝ) ^ 3 := by
              have h := mul_le_mul_of_nonneg_left hk3' (sq_nonneg m)
              nlinarith only [h]
        have hsecond : (X.card : ℝ) / k ≤ 4 * m / H := by
          apply (div_le_div_iff₀ hkpos hHpos).2
          calc
            (X.card : ℝ) * H ≤ m * H := mul_le_mul_of_nonneg_right hXm hHpos.le
            _ ≤ m * (4 * (k : ℝ)) := by
              exact mul_le_mul_of_nonneg_left (by linarith only [hkH]) (le_trans (Nat.cast_nonneg _) hXm)
            _ = 4 * m * k := by ring
        exact add_le_add hfirst hsecond
      have hterms' : 64 * m ^ 2 / H ^ 3 + 4 * m / H ≤ 68 * m / H := by
        have hmain : m ^ 2 / H ^ 3 ≤ m / H := by
          apply (div_le_div_iff₀ (by positivity : 0 < H ^ 3) hHpos).2
          have hmul := mul_le_mul_of_nonneg_left hHsq hmpos.le
          have hmul' := mul_le_mul_of_nonneg_right hmul hHpos.le
          nlinarith only [hmul']
        have hmain' := mul_le_mul_of_nonneg_left hmain (by norm_num : 0 ≤ (64 : ℝ))
        calc
          64 * m ^ 2 / H ^ 3 + 4 * m / H =
              64 * (m ^ 2 / H ^ 3) + 4 * m / H := by ring
          _ ≤ 64 * (m / H) + 4 * m / H := add_le_add hmain' le_rfl
          _ = 68 * m / H := by ring
      calc
        (R.card : ℝ) ≤ Cr *
            ((X.card : ℝ) ^ 2 / (k : ℝ) ^ 3 + (X.card : ℝ) / k) := hRcard
        _ ≤ Cr * (68 * m / H) := by
          apply mul_le_mul_of_nonneg_left (hterms.trans hterms') hCr.le
        _ = 68 * Cr * m / H := by ring
    let Ddom : Finset {Q : Plane 3 // Q ∈ Pdom} := Pdom.attach
    have hdomWitness (p : {Q : Plane 3 // Q ∈ Pdom}) :
        ∃ l : Line 3, l.1 ≤ p.1.1 ∧ H / 2 ≤ (pointsOn X l).card := by
      rcases (Finset.mem_filter.mp p.2) with ⟨hQall, hdom⟩
      rcases hdom with ⟨l, hl, hOcc⟩
      have hQS := (hPall p.1).1 hQall
      refine ⟨l, hl, ?_⟩
      exact (div_le_div_of_nonneg_right (htargetOcc p.1 hQS) (by norm_num)).trans hOcc
    let lineOfDom : {Q : Plane 3 // Q ∈ Pdom} → Line 3 :=
      fun p => Classical.choose (hdomWitness p)
    have hlineOfDomSpec (p : {Q : Plane 3 // Q ∈ Pdom}) :
        (lineOfDom p).1 ≤ p.1.1 ∧ H / 2 ≤ (pointsOn X (lineOfDom p)).card :=
      Classical.choose_spec (hdomWitness p)
    have hlineOfDomRich (p : {Q : Plane 3 // Q ∈ Pdom}) : lineOfDom p ∈ R := by
      apply (Rbound.1.mem_toFinset).2
      change (k : ℝ) ≤ (pointsOn X (lineOfDom p)).card
      exact (le_trans (Nat.floor_le (by positivity)) (hlineOfDomSpec p).2)
    let Rused : Finset (Line 3) := Ddom.image lineOfDom
    have hRusedSub : Rused ⊆ R := by
      intro l hl
      rcases Finset.mem_image.mp hl with ⟨p, hp, rfl⟩
      exact hlineOfDomRich p
    have hdomFiber (l : Line 3) (hl : l ∈ Rused) :
        ((Ddom.filter (fun p => lineOfDom p = l)).card : ℝ) ≤ m / H := by
      let Fp := Ddom.filter (fun p => lineOfDom p = l)
      let Qplanes := Fp.image (fun p : {Q : Plane 3 // Q ∈ Pdom} => p.1)
      have hvalinj : Function.Injective
          (fun p : {Q : Plane 3 // Q ∈ Pdom} => p.1) := Subtype.val_injective
      have hcardImage : Qplanes.card = Fp.card := by
        dsimp [Qplanes]
        exact Finset.card_image_of_injective _ hvalinj
      have hlineSub (Q : Plane 3) (hQ : Q ∈ Qplanes) : l.1 ≤ Q.1 := by
        rcases Finset.mem_image.mp hQ with ⟨p, hp, rfl⟩
        rw [← (Finset.mem_filter.mp hp).2]
        exact (hlineOfDomSpec p).1
      have hlineFilter : Qplanes.filter (fun Q => l.1 ≤ Q.1) = Qplanes := by
        ext Q
        simp only [Finset.mem_filter]
        constructor
        · exact And.left
        · intro hQ
          exact ⟨hQ, hlineSub Q hQ⟩
      have hoff (Q : Plane 3) (hQ : Q ∈ Qplanes) (hlQ : l.1 ≤ Q.1) :
          H ≤ ((pointsOn X Q).filter
            (fun x => x ∉ (l.1 : Set (E 3)))).card := by
        rcases Finset.mem_image.mp hQ with ⟨p, hp, rfl⟩
        have hQS := (hPall p.1).1 (Finset.mem_filter.mp p.2).1
        have hEff := aux1222_effectiveSize_le_offLine_card X p.1 l (by
          rw [← (Finset.mem_filter.mp hp).2]
          exact (hlineOfDomSpec p).1)
        have hTarget : H ≤ (effectiveSize X p.1 : ℝ) := hQS
        exact hTarget.trans (by exact_mod_cast hEff)
      have hbound := aux1222_plane_line_off_fiber_bound X Qplanes l m H hHpos hXm hoff
      have hbound' : (Qplanes.card : ℝ) ≤ m / H := by
        rw [← hlineFilter]
        exact hbound
      calc
        (Fp.card : ℝ) = (Qplanes.card : ℝ) := by rw [hcardImage]
        _ ≤ m / H := hbound'
    have hmapDom : ∀ p ∈ Ddom, lineOfDom p ∈ Rused := by
      intro p hp
      exact Finset.mem_image.mpr ⟨p, hp, rfl⟩
    have hsumDom :
        (∑ p ∈ Ddom, (1 : ℝ)) =
          ∑ l ∈ Rused, ∑ p ∈ Ddom with lineOfDom p = l, (1 : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to hmapDom _).symm
    have hDcard : (Pdom.card : ℝ) ≤ (R.card : ℝ) * (m / H) := by
      have hDcardEq : (Ddom.card : ℝ) = (Pdom.card : ℝ) := by
        simp [Ddom]
      have hsumCard : (Ddom.card : ℝ) =
          ∑ l ∈ Rused, ((Ddom.filter (fun p => lineOfDom p = l)).card : ℝ) := by
        have h := hsumDom
        simpa [aux1222_finset_sum_const_real] using h
      rw [← hDcardEq, hsumCard]
      calc
        (∑ l ∈ Rused, ((Ddom.filter (fun p => lineOfDom p = l)).card : ℝ)) ≤
            ∑ l ∈ Rused, (m / H) := by
          apply Finset.sum_le_sum
          intro l hl
          exact hdomFiber l hl
        _ = (Rused.card : ℝ) * (m / H) := by simp [mul_comm]
        _ ≤ (R.card : ℝ) * (m / H) := by
          apply mul_le_mul_of_nonneg_right _ (div_nonneg (le_trans (Nat.cast_nonneg _) hXm) hHpos.le)
          exact_mod_cast Finset.card_le_card hRusedSub
    have hDdom : (Pdom.card : ℝ) ≤ 68 * Cr * m ^ 2 / H ^ 2 := by
      calc
        (Pdom.card : ℝ) ≤ (R.card : ℝ) * (m / H) := hDcard
        _ ≤ (68 * Cr * m / H) * (m / H) := by
          exact mul_le_mul_of_nonneg_right hRupper
            (div_nonneg (le_trans (Nat.cast_nonneg _) hXm) hHpos.le)
        _ = 68 * Cr * m ^ 2 / H ^ 2 := by field_simp [ne_of_gt hHpos] <;> ring
    by_cases hPnonEmpty : Pnon.Nonempty
    · let fNon : ℝ := Pnon.card
      let I : ℝ := ∑ Q ∈ Pnon, ((pointsOn X Q).card : ℝ)
      have hIlo : H * fNon ≤ I := by
        calc
          H * fNon = ∑ Q ∈ Pnon, H := by simp [fNon, mul_comm]
          _ ≤ ∑ Q ∈ Pnon, ((pointsOn X Q).card : ℝ) := by
            apply Finset.sum_le_sum
            intro Q hQ
            exact (hPnonOcc Q hQ).1
          _ = I := rfl
      have hIhi : I ≤ m * fNon := by
        calc
          I = ∑ Q ∈ Pnon, ((pointsOn X Q).card : ℝ) := rfl
          _ ≤ ∑ Q ∈ Pnon, m := by
            apply Finset.sum_le_sum
            intro Q hQ
            exact hXoccReal Q
          _ = m * fNon := by simp [fNon, mul_comm]
      have hRichFor (Q : Plane 3) (L : Finset (Line 3)) (k' : ℕ)
          (hk' : 2 ≤ k') :
          FiniteCardBound (richLines (pointsOn X Q) k')
            (Cr * (((pointsOn X Q).card : ℝ) ^ 2 / (k' : ℝ) ^ 3 +
              ((pointsOn X Q).card : ℝ) / k')) :=
        (hRich 3 (pointsOn X Q) L k' hk').2
      have hSTFor (Q : Plane 3) (L : Finset (Line 3)) :
          (incidences (pointsOn X Q) L : ℝ) ≤ Cs *
            (((pointsOn X Q).card : ℝ) ^ ((2 : ℝ) / 3) *
                (L.card : ℝ) ^ ((2 : ℝ) / 3) +
              (pointsOn X Q).card + L.card) := hST 3 (pointsOn X Q) L
      have hfixed (Q : Plane 3) (hQ : Q ∈ Pnon) :
          (∑ Q' ∈ Pnon,
            if Q ≠ Q' then ((aux1222_planePairPoints X Q Q').card : ℝ) else 0) ≤
            2 * Real.sqrt ((pointsOn X Q).card : ℝ) * Pnon.card +
              D * m * ((pointsOn X Q).card : ℝ) / H := by
        have h := aux1222_plane_pair_fixed_upper_effective Cr Cs hCr hCs X Pnon Q m H
          (by linarith [hH8]) hXm hQ
          (fun Q' hQ' => hPnonOcc Q' hQ')
          (hRichFor Q) (hSTFor Q)
        simpa [D] using h
      have hpairUpper : (planePairEnergy X Pnon : ℝ) ≤
          2 * fNon * I / Real.sqrt H + D * m * I / H := by
        have hterm (Q : Plane 3) (hQ : Q ∈ Pnon) :
            (∑ Q' ∈ Pnon,
              if Q ≠ Q' then ((aux1222_planePairPoints X Q Q').card : ℝ) else 0) ≤
              2 * (Pnon.card : ℝ) / Real.sqrt H *
                  ((pointsOn X Q).card : ℝ) +
                D * m / H * ((pointsOn X Q).card : ℝ) := by
          have hN := hPnonOcc Q hQ |>.1
          have hsqrt : Real.sqrt H ≤
              Real.sqrt ((pointsOn X Q).card : ℝ) :=
            Real.sqrt_le_sqrt (by exact_mod_cast hN)
          have hsqrtHpos : 0 < Real.sqrt H := Real.sqrt_pos.2 hHpos
          have hrootBound : Real.sqrt ((pointsOn X Q).card : ℝ) ≤
              ((pointsOn X Q).card : ℝ) / Real.sqrt H := by
            apply (le_div_iff₀ hsqrtHpos).2
            calc
              Real.sqrt ((pointsOn X Q).card : ℝ) * Real.sqrt H ≤
                  Real.sqrt ((pointsOn X Q).card : ℝ) *
                    Real.sqrt ((pointsOn X Q).card : ℝ) :=
                mul_le_mul_of_nonneg_left hsqrt
                  (Real.sqrt_nonneg ((pointsOn X Q).card : ℝ))
              _ = Real.sqrt ((pointsOn X Q).card : ℝ) ^ 2 := by ring
              _ = (pointsOn X Q).card := Real.sq_sqrt (Nat.cast_nonneg _)
          have hscaled := mul_le_mul_of_nonneg_left hrootBound
            (by norm_num : (0 : ℝ) ≤ 2)
          have hlowTerm := mul_le_mul_of_nonneg_right hscaled
            (Nat.cast_nonneg (Pnon.card))
          calc
            _ ≤ 2 * Real.sqrt ((pointsOn X Q).card : ℝ) * Pnon.card +
                D * m * ((pointsOn X Q).card : ℝ) / H := hfixed Q hQ
            _ ≤ 2 * (((pointsOn X Q).card : ℝ) / Real.sqrt H) * Pnon.card +
                D * m * ((pointsOn X Q).card : ℝ) / H :=
                  (add_le_add) hlowTerm le_rfl
            _ = 2 * (Pnon.card : ℝ) / Real.sqrt H *
                ((pointsOn X Q).card : ℝ) +
                  D * m / H * ((pointsOn X Q).card : ℝ) := by ring
        have hsumFixed : (planePairEnergy X Pnon : ℝ) ≤
            ∑ Q ∈ Pnon,
              (2 * (Pnon.card : ℝ) / Real.sqrt H *
                  ((pointsOn X Q).card : ℝ) +
                D * m / H * ((pointsOn X Q).card : ℝ)) := by
          calc
            (planePairEnergy X Pnon : ℝ) =
                ∑ Q ∈ Pnon, ∑ Q' ∈ Pnon,
                  if Q ≠ Q' then ((aux1222_planePairPoints X Q Q').card : ℝ) else 0 :=
                    aux1222_planePairEnergy_sum_filter X Pnon
            _ ≤ _ := Finset.sum_le_sum hterm
        calc
          (planePairEnergy X Pnon : ℝ) ≤ _ := hsumFixed
          _ = (2 * (Pnon.card : ℝ) / Real.sqrt H) * I + (D * m / H) * I := by
            rw [Finset.sum_add_distrib]
            change
              (∑ Q ∈ Pnon,
                2 * (Pnon.card : ℝ) / Real.sqrt H * ((pointsOn X Q).card : ℝ)) +
              (∑ Q ∈ Pnon, D * m / H * ((pointsOn X Q).card : ℝ)) =
              (2 * (Pnon.card : ℝ) / Real.sqrt H) *
                (∑ Q ∈ Pnon, ((pointsOn X Q).card : ℝ)) +
              (D * m / H) * (∑ Q ∈ Pnon, ((pointsOn X Q).card : ℝ))
            rw [Finset.mul_sum, Finset.mul_sum]
          _ = 2 * fNon * I / Real.sqrt H + D * m * I / H := by
            simp [fNon]
            ring
      obtain ⟨Q₀, hQ₀⟩ := hPnonEmpty
      have hXnon : X.Nonempty := by
        have hOccPos : 0 < (pointsOn X Q₀).card := by
          by_contra hnot
          have hz : (pointsOn X Q₀).card = 0 := by omega
          have hreal : (0 : ℝ) < (pointsOn X Q₀).card :=
            lt_of_lt_of_le hHpos (hPnonOcc Q₀ hQ₀).1
          rw [hz] at hreal
          norm_num at hreal
        have hplaneNon : (pointsOn X Q₀).Nonempty := Finset.card_pos.mp hOccPos
        have hsub : pointsOn X Q₀ ⊆ X := by
          intro x hx
          exact (Finset.mem_filter.mp hx).1
        exact hplaneNon.mono hsub
      have hpairLower := aux1222_plane_pair_energy_lower_variable X Pnon m hmpos hXm hXnon
      have hIpos : 0 < I := by
        have hfpos : 0 < fNon := by
          dsimp [fNon]
          have hcardPos : 0 < Pnon.card := Finset.card_pos.mpr ⟨Q₀, hQ₀⟩
          exact Nat.cast_pos.mpr hcardPos
        have : 0 < H * fNon := mul_pos hHpos hfpos
        exact this.trans_le hIlo
      have hdiv : I / m - 1 ≤
          2 * fNon / Real.sqrt H + D * m / H := by
        apply (mul_le_mul_iff_of_pos_right hIpos).1
        calc
          (I / m - 1) * I = I ^ 2 / m - I := by ring
          _ ≤ 2 * fNon * I / Real.sqrt H + D * m * I / H :=
            hpairLower.trans hpairUpper
          _ = (2 * fNon / Real.sqrt H + D * m / H) * I := by ring
      have hincDiv : H * fNon / m - 1 ≤ I / m - 1 := by
        have h := div_le_div_of_nonneg_right hIlo hmpos.le
        have h' : H * fNon / m ≤ I / m := by simpa using h
        exact sub_le_sub_right h' 1
      have hmain : (H / m - 2 / Real.sqrt H) * fNon ≤ 1 + D * m / H := by
        have hfactor : (H / m - 2 / Real.sqrt H) * fNon =
            H * fNon / m - 2 * fNon / Real.sqrt H := by ring
        rw [hfactor]
        linarith only [hdiv, hincDiv]
      have hu3 : (m ^ ((2 : ℝ) / 3)) ^ 3 = m ^ 2 := by
        rw [← Real.rpow_natCast]
        rw [← Real.rpow_mul (le_of_lt hmpos)]
        norm_num
      have hHcube : 16 * m ^ 2 ≤ H ^ 3 := by
        have hbase : (8 * m ^ ((2 : ℝ) / 3)) ^ 3 ≤ H ^ 3 := by gcongr
        rw [show (8 * m ^ ((2 : ℝ) / 3)) ^ 3 =
          512 * m ^ 2 by rw [mul_pow, hu3]; ring] at hbase
        linarith only [hbase, sq_nonneg m]
      have hHsqrt : 4 * m ≤ H * Real.sqrt H := by
        have hsquare : (H * Real.sqrt H) ^ 2 = H ^ 3 := by
          rw [mul_pow, Real.sq_sqrt hHpos.le]
          ring
        have hnonneg : 0 ≤ H * Real.sqrt H := mul_nonneg hHpos.le (Real.sqrt_nonneg _)
        apply le_of_sq_le_sq _ hnonneg
        rw [mul_pow, hsquare]
        norm_num
        exact hHcube
      have hcoef : H / (2 * m) ≤ H / m - 2 / Real.sqrt H := by
        have hspos : 0 < Real.sqrt H := Real.sqrt_pos.2 hHpos
        have hm2pos : 0 < 2 * m := by positivity
        have hfrac : 2 / Real.sqrt H ≤ H / (2 * m) := by
          apply (div_le_iff₀ hspos).2
          calc
            2 ≤ H * Real.sqrt H / (2 * m) :=
              (le_div_iff₀ hm2pos).2 (by linarith only [hHsqrt])
            _ = H / (2 * m) * Real.sqrt H := by ring
        have hratio : H / m = 2 * (H / (2 * m)) := by field_simp [ne_of_gt hmpos] <;> ring
        rw [hratio]
        linarith only [hfrac]
      have hcoefUpper : H / (2 * m) * fNon ≤ 1 + D * m / H := by
        calc
          H / (2 * m) * fNon ≤ (H / m - 2 / Real.sqrt H) * fNon :=
            mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
          _ ≤ 1 + D * m / H := hmain
      have hDnonneg : 0 ≤ D := by dsimp [D]; positivity
      have hmOverH : 1 ≤ m / H := by
        rw [le_div_iff₀ hHpos]
        simpa only [one_mul] using hHm
      have hcoefUpper' : H / (2 * m) * fNon ≤ (1 + D) * (m / H) := by
        calc
          H / (2 * m) * fNon ≤ 1 + D * m / H := hcoefUpper
          _ ≤ m / H + D * m / H := add_le_add hmOverH le_rfl
          _ = (1 + D) * (m / H) := by ring
      have hNnon : fNon ≤ 2 * (1 + D) * m ^ 2 / H ^ 2 := by
        apply (le_div_iff₀ (sq_pos_of_pos hHpos)).2
        have hcross := mul_le_mul_of_nonneg_right hcoefUpper'
          (by positivity : 0 ≤ 2 * m * H)
        have hcross' : fNon * H ^ 2 ≤ 2 * (1 + D) * m ^ 2 := by
          convert hcross using 1 <;> field_simp [ne_of_gt hmpos, ne_of_gt hHpos] <;> ring
        exact hcross'
      have htotal : (Pdom.card : ℝ) + (Pnon.card : ℝ) ≤ K₂ * m ^ 2 / H ^ 2 := by
        calc
          (Pdom.card : ℝ) + (Pnon.card : ℝ) ≤
              68 * Cr * m ^ 2 / H ^ 2 + 2 * (1 + D) * m ^ 2 / H ^ 2 :=
                (add_le_add) hDdom (by simpa [fNon] using hNnon)
          _ = K₂ * m ^ 2 / H ^ 2 := by dsimp [K₂]; ring
      refine ⟨hSfinite, ?_⟩
      calc
        (S.ncard : ℝ) = (Pall.card : ℝ) := by
          simp [Pall, Set.ncard_eq_toFinset_card S hSfinite]
        _ = (Pdom.card : ℝ) + (Pnon.card : ℝ) := by exact_mod_cast hpartition.symm
        _ ≤ K₂ * m ^ 2 / H ^ 2 := htotal
    · have hPnonEq : Pnon = ∅ := Finset.not_nonempty_iff_eq_empty.mp hPnonEmpty
      have htotal : (Pdom.card : ℝ) + (Pnon.card : ℝ) ≤ K₂ * m ^ 2 / H ^ 2 := by
        rw [hPnonEq]
        simp only [Finset.card_empty, Nat.cast_zero, add_zero]
        calc
          (Pdom.card : ℝ) ≤ 68 * Cr * m ^ 2 / H ^ 2 := hDdom
          _ ≤ (68 * Cr + 2 * (1 + D)) * m ^ 2 / H ^ 2 := by
            have hDnonneg : 0 ≤ D := by dsimp [D]; positivity
            have hfactor : 68 * Cr ≤ 68 * Cr + 2 * (1 + D) := le_add_of_nonneg_right (by positivity)
            have h := mul_le_mul_of_nonneg_right hfactor
              (div_nonneg (sq_nonneg m) (sq_nonneg H))
            convert h using 1 <;> ring
          _ = K₂ * m ^ 2 / H ^ 2 := by dsimp [K₂]
      refine ⟨hSfinite, ?_⟩
      calc
        (S.ncard : ℝ) = (Pall.card : ℝ) := by
          simp [Pall, Set.ncard_eq_toFinset_card S hSfinite]
        _ = (Pdom.card : ℝ) + (Pnon.card : ℝ) := by exact_mod_cast hpartition.symm
        _ ≤ K₂ * m ^ 2 / H ^ 2 := htotal
  · have hMlt : m < H := lt_of_not_ge hHm
    have hSempty : S = ∅ := by
      ext Q
      simp only [S, Set.mem_setOf_eq, Set.mem_empty_iff_false]
      constructor
      · intro hQ
        have hEff : (effectiveSize X Q : ℝ) ≤ (pointsOn X Q).card := by
          exact_mod_cast (show effectiveSize X Q ≤ (pointsOn X Q).card by simp [effectiveSize])
        have hplaneSub : pointsOn X Q ⊆ X := by
          intro x hx
          exact (Finset.mem_filter.mp hx).1
        have hocc : (effectiveSize X Q : ℝ) ≤ m :=
          hEff.trans ((Nat.cast_le.mpr (Finset.card_le_card hplaneSub)).trans hXm)
        exact (not_le_of_gt hMlt) (hQ.trans hocc)
      · intro hfalse
        cases hfalse
    change FiniteCardBound S (K₂ * m ^ 2 / H ^ 2)
    constructor
    · rw [hSempty]
      exact Set.finite_empty
    · rw [hSempty]
      simp
      positivity
theorem aux1222_exists_noncollinear_triple_of_not_collinear (S : Finset (E 3))
    (hS : ¬ Collinear ℝ (S : Set (E 3))) :
    ∃ p₀ ∈ S, ∃ p₁ ∈ S, ∃ p₂ ∈ S, ¬ Collinear ℝ ({p₀, p₁, p₂} : Set (E 3)) := by
  classical
  have hne : S.Nonempty := by
    by_contra h
    have hzero : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    have hempty : Collinear ℝ (S : Set (E 3)) := by
      simpa [hzero] using (collinear_empty ℝ (E 3))
    exact hS hempty
  obtain ⟨p₀, hp₀⟩ := hne
  have hp₁ : ∃ p₁ ∈ S, p₁ ≠ p₀ := by
    by_contra h
    have hall : ∀ p ∈ S, p = p₀ := by
      intro p hp
      by_contra hpne
      exact h ⟨p, hp, hpne⟩
    apply hS
    rw [collinear_iff_of_mem hp₀]
    refine ⟨0, ?_⟩
    intro p hp
    rw [hall p hp]
    exact ⟨0, by simp⟩
  obtain ⟨p₁, hp₁S, hp₁ne⟩ := hp₁
  let L : AffineSubspace ℝ (E 3) := line[ℝ, p₀, p₁]
  have hp₂ : ∃ p₂ ∈ S, p₂ ∉ L := by
    by_contra h
    have hall : ∀ p ∈ S, p ∈ L := by
      intro p hp
      by_contra hpL
      exact h ⟨p, hp, hpL⟩
    apply hS
    rw [collinear_iff_of_mem hp₀]
    refine ⟨p₁ -ᵥ p₀, ?_⟩
    intro p hp
    obtain ⟨t, ht⟩ :=
      (mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hall p hp))
    refine ⟨t, ?_⟩
    rw [AffineMap.lineMap_apply] at ht
    exact ht.symm
  obtain ⟨p₂, hp₂S, hp₂L⟩ := hp₂
  refine ⟨p₀, hp₀, p₁, hp₁S, p₂, hp₂S, ?_⟩
  rw [← affineIndependent_iff_not_collinear_set]
  exact affineIndependent_of_ne_of_mem_of_mem_of_notMem
    hp₁ne.symm (left_mem_affineSpan_pair ℝ p₀ p₁)
    (right_mem_affineSpan_pair ℝ p₀ p₁) hp₂L
theorem aux1222_finite_motions_with_triangle_images (a b c u v w : E 3)
    (habc : ¬ Collinear ℝ ({a, b, c} : Set (E 3))) :
    FiniteCardBound {g : Motion 3 | g a = u ∧ g b = v ∧ g c = w} 2 := by
  classical
  let src : Fin 3 → E 3 := ![a, b, c]
  have hsrc : AffineIndependent ℝ src := by
    apply affineIndependent_iff_not_collinear_set.mpr
    simpa [src] using habc
  let tri : Affine.Simplex ℝ (E 3) 2 := ⟨src, hsrc⟩
  let A : AffineSubspace ℝ (E 3) := affineSpan ℝ (Set.range tri.points)
  have hAdim : Module.finrank ℝ A.direction = 2 := by
    exact (Affine.Simplex.fact_finrank_direction_affineSpan_eq (s := tri)).out
  have hAorthdim : Module.finrank ℝ A.directionᗮ = 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal A.direction
    rw [hAdim, finrank_euclideanSpace_fin] at hsum
    omega
  have hAorthpos : 0 < Module.finrank ℝ A.directionᗮ := by
    rw [hAorthdim]
    norm_num
  obtain ⟨z, hz⟩ :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := A.directionᗮ)).mp hAorthpos
  have hzE : (z : E 3) ≠ 0 := by
    intro hz0
    apply hz
    exact Subtype.ext hz0
  have hzorth : (z : E 3) ∈ A.directionᗮ := z.property
  let q : E 3 := (z : E 3) +ᵥ tri.circumcenter
  have hcenter : tri.circumcenter ∈ A := by
    simpa [A, tri] using tri.circumcenter_mem_affineSpan
  have hznotdir : (z : E 3) ∉ A.direction := by
    intro hzdirection
    have hmem : (z : E 3) ∈ A.direction ⊓ A.directionᗮ := ⟨hzdirection, hzorth⟩
    have hbot : (z : E 3) ∈ (⊥ : Submodule ℝ (E 3)) := by
      rw [← (Submodule.orthogonal_disjoint A.direction).eq_bot]
      exact hmem
    exact hzE (by simpa only [Submodule.mem_bot] using hbot)
  have hqv : q -ᵥ tri.circumcenter = (z : E 3) := by
    simp [q]
  have hqnotdir : q -ᵥ tri.circumcenter ∉ A.direction := by
    rw [hqv]
    exact hznotdir
  let A4 : AffineSubspace ℝ (E 3) := affineSpan ℝ (insert q (A : Set (E 3)))
  let D : Submodule ℝ (E 3) :=
    A.direction ⊔ (Submodule.span ℝ ({q -ᵥ tri.circumcenter} : Set (E 3)))
  have hA4direction : A4.direction = D := by
    change (affineSpan ℝ (insert q (A : Set (E 3)))).direction =
      A.direction ⊔ Submodule.span ℝ ({q -ᵥ tri.circumcenter} : Set (E 3))
    rw [AffineSubspace.direction_affineSpan_insert hcenter, sup_comm]
  have hA4dim : Module.finrank ℝ A4.direction = 3 := by
    calc
      Module.finrank ℝ A4.direction = Module.finrank ℝ D := by rw [hA4direction]
      _ = Module.finrank ℝ A.direction + 1 :=
        Submodule.finrank_sup_span_singleton hqnotdir
      _ = 3 := by norm_num [hAdim]
  have hA4dir : A4.direction = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    simpa [E] using hA4dim
  have hA4ne : (A4 : Set (E 3)).Nonempty := by
    exact ⟨q, mem_affineSpan ℝ (Set.mem_insert _ _)⟩
  have hA4top : A4 = ⊤ := (AffineSubspace.direction_eq_top_iff_of_nonempty hA4ne).mp hA4dir
  have hspan4 : affineSpan ℝ (insert q (Set.range tri.points)) = ⊤ := by
    rw [← affineSpan_insert_affineSpan ℝ q (Set.range tri.points)]
    simpa [A4, A] using hA4top
  have hqdist : ∃ r : ℝ, ∀ i : Fin 3, dist q (tri.points i) = r := by
    refine ⟨dist q (tri.points 0), fun i => ?_⟩
    have hsquare (j : Fin 3) :
        dist q (tri.points j) * dist q (tri.points j) =
          tri.circumradius * tri.circumradius + ‖(z : E 3)‖ * ‖(z : E 3)‖ := by
      have h := EuclideanGeometry.dist_sq_smul_orthogonal_vadd_smul_orthogonal_vadd
        (tri.circumcenter_mem_affineSpan) (mem_affineSpan ℝ (Set.mem_range_self j))
        (1 : ℝ) 0 hzorth
      simpa [q, tri.dist_circumcenter_eq_circumradius, dist_comm] using h
    exact (mul_self_inj_of_nonneg dist_nonneg dist_nonneg).1
      ((hsquare i).trans (hsquare 0).symm)
  let F : Set (Motion 3) := {g | g a = u ∧ g b = v ∧ g c = w}
  change F.Finite ∧ (F.ncard : ℝ) ≤ 2
  by_cases hF : F.Nonempty
  · obtain ⟨g₀, hg₀⟩ := hF
    let tri' : Affine.Simplex ℝ (E 3) 2 :=
      tri.map g₀.toAffineEquiv.toAffineMap g₀.toAffineEquiv.injective
    have himage : (g₀.toAffineEquiv : E 3 → E 3) '' insert q (Set.range tri.points) =
        insert (g₀ q) (Set.range tri'.points) := by
      ext y
      simp [tri', Affine.Simplex.map]
    have hspan' : affineSpan ℝ (insert (g₀ q) (Set.range tri'.points)) = ⊤ := by
      have hmap := AffineSubspace.map_span g₀.toAffineEquiv.toAffineMap
        (insert q (Set.range tri.points))
      rw [hspan4,
        AffineMap.map_top_of_surjective g₀.toAffineEquiv.toAffineMap
          g₀.toAffineEquiv.surjective] at hmap
      change ⊤ = affineSpan ℝ
        ((g₀.toAffineEquiv : E 3 → E 3) '' insert q (Set.range tri.points)) at hmap
      rw [himage] at hmap
      exact hmap.symm
    have hEvalInj : Set.InjOn (fun g : Motion 3 => g q) F := by
      intro g hg h hh heval
      apply AffineIsometryEquiv.toAffineEquiv_injective
      apply AffineEquiv.ext_on hspan4 g.toAffineEquiv h.toAffineEquiv
      intro y hy
      rcases Set.mem_insert_iff.mp hy with rfl | hy
      · exact heval
      · obtain ⟨i, rfl⟩ := Set.mem_range.mp hy
        fin_cases i
        · exact hg.1.trans hh.1.symm
        · exact hg.2.1.trans hh.2.1.symm
        · exact hg.2.2.trans hh.2.2.symm
    have hImageSubset : (fun g : Motion 3 => g q) '' F ⊆
        {g₀ q, EuclideanGeometry.reflection (affineSpan ℝ (Set.range tri'.points)) (g₀ q)} := by
      rintro y ⟨g, hg, rfl⟩
      obtain ⟨r, hr⟩ := hqdist
      have hmatch (i : Fin 3) : g (tri.points i) = g₀ (tri.points i) := by
        fin_cases i
        · simpa [tri, src] using hg.1.trans hg₀.1.symm
        · simpa [tri, src] using hg.2.1.trans hg₀.2.1.symm
        · simpa [tri, src] using hg.2.2.trans hg₀.2.2.symm
      have h₀dist : ∀ i : Fin 3, dist (tri'.points i) (g₀ q) = r := by
        intro i
        change dist (g₀ (tri.points i)) (g₀ q) = r
        rw [AffineIsometryEquiv.dist_map, dist_comm]
        exact hr i
      have hdist : ∀ i : Fin 3, dist (tri'.points i) (g q) = r := by
        intro i
        change dist (g₀ (tri.points i)) (g q) = r
        rw [← hmatch i, AffineIsometryEquiv.dist_map, dist_comm]
        exact hr i
      have hp₀ : g₀ q ∈ affineSpan ℝ (insert (g₀ q) (Set.range tri'.points)) :=
        mem_affineSpan ℝ (Set.mem_insert _ _)
      have hp : g q ∈ affineSpan ℝ (insert (g₀ q) (Set.range tri'.points)) := by
        rw [hspan']
        exact Set.mem_univ _
      rcases EuclideanGeometry.eq_or_eq_reflection_of_dist_eq
          (s := tri') (p := g₀ q) hp₀ hp h₀dist hdist with heq | heq
      · exact Or.inl heq.symm
      · right
        have := congrArg (EuclideanGeometry.reflection (affineSpan ℝ (Set.range tri'.points))) heq
        simpa using this.symm
    have hPairFinite :
        ({g₀ q, EuclideanGeometry.reflection (affineSpan ℝ (Set.range tri'.points)) (g₀ q)} :
          Set (E 3)).Finite := by simp
    have hImageFinite : ((fun g : Motion 3 => g q) '' F).Finite := hPairFinite.subset hImageSubset
    have hFfinite : F.Finite := hImageFinite.of_finite_image hEvalInj
    have hFbound : (F.ncard : ℝ) ≤ 2 := by
      calc
        (F.ncard : ℝ) = (((fun g : Motion 3 => g q) '' F).ncard : ℝ) := by
          rw [hEvalInj.ncard_image]
        _ ≤ ((({g₀ q,
          EuclideanGeometry.reflection (affineSpan ℝ (Set.range tri'.points)) (g₀ q)} :
            Set (E 3)).ncard : ℝ)) := by
          exact_mod_cast Set.ncard_le_ncard hImageSubset hPairFinite
        _ ≤ 2 := by
          simpa using (Set.ncard_insert_le (g₀ q)
            ({EuclideanGeometry.reflection (affineSpan ℝ (Set.range tri'.points)) (g₀ q)} :
              Set (E 3)))
    exact ⟨hFfinite, hFbound⟩
  · have hFempty : F = ∅ := Set.not_nonempty_iff_eq_empty.mp hF
    constructor
    · rw [hFempty]
      exact Set.finite_empty
    · rw [hFempty]
      simp
theorem spatial_motions_finite (X Y : Finset (E 3)) :
    {g : Motion 3 | ¬ Collinear ℝ (matchPoints X Y g : Set (E 3))}.Finite := by
  classical
  let XT := {x : E 3 // x ∈ X}
  let YT := {y : E 3 // y ∈ Y}
  letI : Fintype XT := X.finite_toSet.fintype
  letI : Fintype YT := Y.finite_toSet.fintype
  let T := (Fin 3 → XT) × (Fin 3 → YT)
  let source : T → Fin 3 → E 3 := fun t i => (t.1 i).1
  let target : T → Fin 3 → E 3 := fun t i => (t.2 i).1
  let I : Set T := {t | ¬ Collinear ℝ ({source t 0, source t 1, source t 2} : Set (E 3))}
  have hI : I.Finite := Set.toFinite I
  letI : Fintype I := hI.fintype
  let fiber : T → Set (Motion 3) := fun t =>
    {g | ∀ i : Fin 3, g (source t i) = target t i}
  have hFiber (i : I) : (fiber i.1).Finite := by
    let a := source i.1 0
    let b := source i.1 1
    let c := source i.1 2
    let u := target i.1 0
    let v := target i.1 1
    let w := target i.1 2
    have heq : fiber i.1 = {g | g a = u ∧ g b = v ∧ g c = w} := by
      ext g
      simp only [fiber, Set.mem_setOf_eq]
      constructor
      · intro hg
        exact ⟨hg 0, hg 1, hg 2⟩
      · rintro ⟨h₀, h₁, h₂⟩ j
        fin_cases j
        · exact h₀
        · exact h₁
        · exact h₂
    rw [heq]
    exact (aux1222_finite_motions_with_triangle_images a b c u v w i.2).1
  have hUnion : (⋃ i : I, fiber i.1).Finite :=
    Set.finite_iUnion (fun i => hFiber i)
  refine hUnion.subset ?_
  intro g hg
  obtain ⟨x₀, hx₀, x₁, hx₁, x₂, hx₂, htri⟩ :=
    aux1222_exists_noncollinear_triple_of_not_collinear (matchPoints X Y g) hg
  have hparts₀ : x₀ ∈ X ∧ g x₀ ∈ Y := by simpa [matchPoints] using hx₀
  have hparts₁ : x₁ ∈ X ∧ g x₁ ∈ Y := by simpa [matchPoints] using hx₁
  have hparts₂ : x₂ ∈ X ∧ g x₂ ∈ Y := by simpa [matchPoints] using hx₂
  let sx : Fin 3 → XT := ![⟨x₀, hparts₀.1⟩, ⟨x₁, hparts₁.1⟩, ⟨x₂, hparts₂.1⟩]
  let ty : Fin 3 → YT := ![⟨g x₀, hparts₀.2⟩, ⟨g x₁, hparts₁.2⟩, ⟨g x₂, hparts₂.2⟩]
  let i : T := (sx, ty)
  have hi : i ∈ I := by
    change ¬ Collinear ℝ ({source i 0, source i 1, source i 2} : Set (E 3))
    simpa [source, i, sx] using htri
  have hgi : g ∈ fiber i := by
    simp only [fiber, Set.mem_setOf_eq]
    intro j
    fin_cases j <;> simp [source, target, i, sx, ty]
  exact Set.mem_iUnion.2 ⟨⟨i, hi⟩, hgi⟩
theorem physical_line_cap (X : Finset (E 3)) :
    cloudLineCap X (1 + 2 * (positiveDistances X).card) := by
  classical
  intro l
  let T := pointsOn X l
  by_cases hT : T.Nonempty
  · obtain ⟨p, hpT⟩ := hT
    let V : Submodule ℝ (E 3) := l.1.direction
    have hV : Module.finrank ℝ V = 1 := l.2.2
    have hVpos : 0 < Module.finrank ℝ V := by rw [hV]; norm_num
    obtain ⟨v, hv⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := V)).mp hVpos
    have hvE : (v : E 3) ≠ 0 := by
      intro h
      apply hv
      exact Subtype.ext h
    have hpLine : p ∈ l.1 := by
      have h := hpT
      simp only [T, pointsOn, Finset.mem_filter] at h
      exact h.2
    have hpX : p ∈ X := by
      have h := hpT
      simp only [T, pointsOn, Finset.mem_filter] at h
      exact h.1
    have hcoord (q : E 3) (hq : q ∈ l.1) :
        ∃ t : ℝ, q = p + t • (v : E 3) := by
      have hsub : q - p ∈ V := by
        exact AffineSubspace.vsub_mem_direction hq hpLine
      obtain ⟨t, ht⟩ := exists_smul_eq_of_finrank_eq_one hV hv ⟨q - p, hsub⟩
      refine ⟨t, ?_⟩
      have ht' : t • (v : E 3) = q - p := congrArg Subtype.val ht
      calc
        q = p + (q - p) := by abel
        _ = p + t • (v : E 3) := by rw [← ht']
    let S := T.filter (fun q => q ≠ p)
    have hpnotS : p ∉ S := by simp [S]
    have hTinsert : T = insert p S := by
      ext q
      simp only [S, Finset.mem_filter, Finset.mem_insert]
      constructor
      · intro hq
        by_cases hqp : q = p
        · exact Or.inl hqp
        · exact Or.inr ⟨hq, hqp⟩
      · rintro (rfl | ⟨hq, _⟩)
        · exact hpT
        · exact hq
    have hline (q : ↥S) : q.1 ∈ l.1 := by
      have hq := q.2
      simp only [S, Finset.mem_filter, T, pointsOn, Finset.mem_filter] at hq
      exact hq.1.2
    have hxinX (q : ↥S) : q.1 ∈ X := by
      have hq := q.2
      simp only [S, Finset.mem_filter, T, pointsOn, Finset.mem_filter] at hq
      exact hq.1.1
    let t (q : ↥S) : ℝ := Classical.choose (hcoord q.1 (hline q))
    have ht (q : ↥S) : q.1 = p + t q • (v : E 3) :=
      Classical.choose_spec (hcoord q.1 (hline q))
    have hdistmem (q : ↥S) : dist p q.1 ∈ positiveDistances X := by
      rw [positiveDistances]
      apply Finset.mem_image.mpr
      refine ⟨(p, q.1), Finset.mem_offDiag.mpr ⟨hpX, hxinX q, ?_⟩, rfl⟩
      intro h
      have hq := q.2
      simp only [S, Finset.mem_filter] at hq
      exact hq.2 h.symm
    have hvnorm : 0 < ‖(v : E 3)‖ := norm_pos_iff.mpr hvE
    have hdistcoord (q : ↥S) :
        dist p q.1 = |t q| * ‖(v : E 3)‖ := by
      rw [ht q, dist_eq_norm]
      simp [norm_smul, Real.norm_eq_abs]
    let f (q : ↥S) : ℝ × Bool :=
      (dist p q.1, decide (t q < 0))
    have hinj : Function.Injective f := by
      intro q r hqr
      apply Subtype.ext
      have hdist : dist p q.1 = dist p r.1 := congrArg Prod.fst hqr
      have hside : decide (t q < 0) = decide (t r < 0) := congrArg Prod.snd hqr
      have hnegiff : (t q < 0) ↔ (t r < 0) := by
        constructor
        · intro hq
          have hq' : decide (t q < 0) = true := decide_eq_true_eq.mpr hq
          rw [hside] at hq'
          exact decide_eq_true_eq.mp hq'
        · intro hr
          have hr' : decide (t r < 0) = true := decide_eq_true_eq.mpr hr
          rw [← hside] at hr'
          exact decide_eq_true_eq.mp hr'
      have habs : |t q| = |t r| := by
        rw [hdistcoord q, hdistcoord r] at hdist
        exact (mul_right_cancel₀ hvnorm.ne') hdist
      rcases abs_eq_abs.mp habs with hteq | hteq
      · calc
          q.1 = p + t q • (v : E 3) := ht q
          _ = p + t r • (v : E 3) := by rw [hteq]
          _ = r.1 := (ht r).symm
      · by_cases hqneg : t q < 0
        · have hrneg := hnegiff.mp hqneg
          rw [hteq] at hqneg
          linarith
        · have hqnonneg : 0 ≤ t q := le_of_not_gt hqneg
          have hrnonneg : 0 ≤ t r := le_of_not_gt (fun hr => hqneg (hnegiff.mpr hr))
          rw [hteq] at hqnonneg
          have htrzero : t r = 0 := by linarith
          have hcoordEq : t q = t r := by rw [htrzero] at hteq; linarith
          calc
            q.1 = p + t q • (v : E 3) := ht q
            _ = p + t r • (v : E 3) := by rw [hcoordEq]
            _ = r.1 := (ht r).symm
    let target := positiveDistances X ×ˢ (Finset.univ : Finset Bool)
    have himage : S.attach.image f ⊆ target := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨q, hq, rfl⟩
      exact Finset.mem_product.mpr ⟨hdistmem q, Finset.mem_univ _⟩
    have hScard : S.card ≤ 2 * (positiveDistances X).card := by
      have hcard := Finset.card_image_of_injective S.attach hinj
      rw [Finset.card_attach] at hcard
      calc
        S.card = (S.attach.image f).card := hcard.symm
        _ ≤ target.card := Finset.card_le_card himage
        _ = 2 * (positiveDistances X).card := by simp [target, Nat.mul_comm]
    have hTcard : T.card ≤ 1 + 2 * (positiveDistances X).card := by
      rw [hTinsert, Finset.card_insert_of_notMem hpnotS]
      omega
    exact_mod_cast hTcard
  · have hzero : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hT
    simp [T, hzero]
    positivity
theorem spatial_generic_rotation (X Y : Finset (E 3)) (G : Finset (Motion 3))
    (hG : ∀ g ∈ G, reverseMotion g) :
    ∃ R : E 3 ≃ₗᵢ[ℝ] E 3,
      LinearMap.det R.toLinearEquiv.toLinearMap = 1 ∧
      ∀ g ∈ G, let g' := g.trans R.toAffineIsometryEquiv
        Module.finrank ℝ (axis g') = 1 ∧ axisAvoidsTriples g' (matchPoints X (Y.image R) g') := by
  let triples := X ×ˢ (X ×ˢ X)
  let normal : E 3 × (E 3 × E 3) → E 3 := fun xyz =>
    (triple_direction_normal xyz.1 xyz.2.1 xyz.2.2).choose
  let e : E 3 := EuclideanSpace.single (0:Fin 3) 1
  have he : e ≠ 0 := by
    intro hz
    have h := congrArg (fun v : E 3 => v 0) hz
    simpa [e] using h
  let N := insert e (triples.image normal)
  have hN : ∀ g ∈ G,∀ n ∈ N,n ≠ 0 := by
    intro g hg n hn
    rcases Finset.mem_insert.mp hn with rfl | hn
    · exact he
    · obtain ⟨xyz,hxyz,rfl⟩ := Finset.mem_image.mp hn
      exact (triple_direction_normal xyz.1 xyz.2.1 xyz.2.2).choose_spec.1
  have hS : ∀ g ∈ G,LinearMap.det g.linearIsometryEquiv.toLinearMap = -1 := by
    intro g hg
    simpa only [reverseMotion,g.linear_eq_linear_isometry] using hG g hg
  obtain ⟨R,hR,havoid⟩ := finite_spatial_rotation_normals G (fun g => g.linearIsometryEquiv) (fun _ => N)
    hS hN (fun g hg => ⟨e,Finset.mem_insert_self _ _⟩)
  refine ⟨R,hR,?_⟩
  intro g hg
  dsimp only
  refine ⟨?_,?_⟩
  · change Module.finrank ℝ (LinearMap.ker ((g.linearIsometryEquiv.trans R).toLinearMap+LinearMap.id)) = 1
    exact (havoid g hg).1
  · intro x hx y hy z hz hnoncol
    have hxX := (Finset.mem_filter.mp hx).1
    have hyX := (Finset.mem_filter.mp hy).1
    have hzX := (Finset.mem_filter.mp hz).1
    let n := normal (x,(y,z))
    have hn : n ∈ N := Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨(x,(y,z)),Finset.mem_product.mpr ⟨hxX,Finset.mem_product.mpr ⟨hyX,hzX⟩⟩,rfl⟩)
    have hV : vectorSpan ℝ ({x,y,z}:Set (E 3)) ≤ LinearMap.ker (spatialNormalFunctional n) :=
      (triple_direction_normal x y z).choose_spec.2
    change LinearMap.ker ((g.linearIsometryEquiv.trans R).toLinearMap+LinearMap.id) ⊓
      vectorSpan ℝ ({x,y,z}:Set (E 3)) = ⊥
    apply le_antisymm _ bot_le
    calc
      _ ≤ LinearMap.ker ((g.linearIsometryEquiv.trans R).toLinearMap+LinearMap.id) ⊓
          LinearMap.ker (spatialNormalFunctional n) := inf_le_inf le_rfl hV
      _ = ⊥ := (havoid g hg).2 n hn
theorem normalized_motion_flats (X Y : Finset (E 3)) (G : Finset (Motion 3))
    (hG : ∀ g ∈ G, reverseMotion g ∧ Module.finrank ℝ (axis g) = 1 ∧
      axisAvoidsTriples g (matchPoints X Y g)) :
    ∃ F : Motion 3 → Flat 6 3,
      Set.InjOn F (G : Set (Motion 3)) ∧
      (∀ g ∈ G, MotionFlatModel g (matchPoints X Y g) (F g)) ∧
      (∀ x ∈ X, ∀ y ∈ Y, ∀ g ∈ G, ∀ g' ∈ G,
        g x = y → g' x = y → g ≠ g' →
          pairFlatSet x y ∩ ((F g).1 : Set (E 6)) ≠
            pairFlatSet x y ∩ ((F g').1 : Set (E 6))) := by
  exact normalized_motion_flats_construct X Y G hG
theorem bipartite_pruning {α β : Type*} (A : Finset α) (B : Finset β)
    (edges : Finset (α × β)) (hne : edges.Nonempty)
    (hsub : ∀ ab ∈ edges, ab.1 ∈ A ∧ ab.2 ∈ B) :
    ∃ E' : Finset (α × β), E' ⊆ edges ∧ E'.Nonempty ∧
      ∀ ab ∈ E',
        (edges.card : ℝ) / (4 * A.card) ≤ (E'.filter (fun e => e.1 = ab.1)).card ∧
        (edges.card : ℝ) / (4 * B.card) ≤ (E'.filter (fun e => e.2 = ab.2)).card := by
  classical
  letI : DecidableEq α := Classical.decEq α
  letI : DecidableEq β := Classical.decEq β
  obtain ⟨ab₀, hab₀⟩ := hne
  have hApos : 0 < (A.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨ab₀.1, (hsub ab₀ hab₀).1⟩)
  have hBpos : 0 < (B.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨ab₀.2, (hsub ab₀ hab₀).2⟩)
  let q : ℝ := edges.card
  let qA : ℝ := q / (4 * A.card)
  let qB : ℝ := q / (4 * B.card)
  have hqpos : 0 < q := by
    dsimp [q]
    exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨ab₀, hab₀⟩)
  have hqApos : 0 < qA := by
    dsimp [qA]
    positivity
  have hqBpos : 0 < qB := by
    dsimp [qB]
    positivity
  let VL : Finset (Sum α β) := A.image Sum.inl
  let VR : Finset (Sum α β) := B.image Sum.inr
  let V : Finset (Sum α β) := VL ∪ VR
  let w : Sum α β → ℝ := Sum.elim (fun _ => qA) (fun _ => qB)
  let induced (U : Finset (Sum α β)) : Finset (α × β) :=
    edges.filter (fun e => Sum.inl e.1 ∈ U ∧ Sum.inr e.2 ∈ U)
  let potential (U : Finset (Sum α β)) : ℝ :=
    (induced U).card - ∑ v ∈ U, w v
  have hdisj : Disjoint VL VR := by
    rw [Finset.disjoint_left]
    intro v hvL hvR
    rcases Finset.mem_image.mp hvL with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hvR with ⟨b, hb, heq⟩
    simp at heq
  have hsumL : (∑ v ∈ VL, w v) = q / 4 := by
    calc
      (∑ v ∈ VL, w v) = ∑ a ∈ A, w (Sum.inl a) := by
        dsimp [VL]
        rw [Finset.sum_image (fun a ha b hb hab => Sum.inl.inj hab)]
      _ = q / 4 := by
        simp only [w, Sum.elim_inl]
        simp only [Finset.sum_const, nsmul_eq_mul]
        dsimp [qA]
        field_simp [hApos.ne'] <;> ring
  have hsumR : (∑ v ∈ VR, w v) = q / 4 := by
    calc
      (∑ v ∈ VR, w v) = ∑ b ∈ B, w (Sum.inr b) := by
        dsimp [VR]
        rw [Finset.sum_image (fun a ha b hb hab => Sum.inr.inj hab)]
      _ = q / 4 := by
        simp only [w, Sum.elim_inr]
        simp only [Finset.sum_const, nsmul_eq_mul]
        dsimp [qB]
        field_simp [hBpos.ne'] <;> ring
  have hsumV : (∑ v ∈ V, w v) = q / 2 := by
    calc
      (∑ v ∈ V, w v) = (∑ v ∈ VL, w v) + ∑ v ∈ VR, w v := by
        dsimp [V]
        rw [Finset.sum_union hdisj]
      _ = q / 2 := by rw [hsumL, hsumR]; ring
  have hinducedV : induced V = edges := by
    ext e
    constructor
    · intro he
      exact (Finset.mem_filter.mp he).1
    · intro he
      have he' := hsub e he
      apply Finset.mem_filter.mpr
      refine ⟨he, ?_⟩
      constructor
      · apply Finset.mem_union_left
        exact Finset.mem_image.mpr ⟨e.1, he'.1, rfl⟩
      · apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨e.2, he'.2, rfl⟩
  have hw_nonneg (v : Sum α β) : 0 ≤ w v := by
    cases v <;> simp [w] <;> positivity
  have hpotentialV : potential V = q / 2 := by
    dsimp [potential]
    rw [hinducedV, hsumV]
    dsimp [q]
    ring
  obtain ⟨U, hUmem, hUmax⟩ :=
    Finset.exists_max_image V.powerset potential (Finset.powerset_nonempty V)
  have hUsub : U ⊆ V := Finset.mem_powerset.mp hUmem
  let E' : Finset (α × β) := induced U
  have hmaxV : potential V ≤ potential U := hUmax V (Finset.mem_powerset_self V)
  have hpotUpos : 0 < potential U := lt_of_lt_of_le (by linarith [hqpos]) hmaxV
  have hpotle : potential U ≤ (E'.card : ℝ) := by
    dsimp [potential, E']
    have hs : 0 ≤ ∑ v ∈ U, w v := Finset.sum_nonneg fun v hv => hw_nonneg v
    linarith
  have hE'ne : E'.Nonempty := by
    by_contra h
    have hEzero : E' = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [hEzero] at hpotle
    linarith
  have hpartition (v : Sum α β) :
      (induced U).card = (induced (U.erase v)).card +
        ((induced U).filter (fun e => Sum.inl e.1 = v ∨ Sum.inr e.2 = v)).card := by
    have hunion : induced U = induced (U.erase v) ∪
        (induced U).filter (fun e => Sum.inl e.1 = v ∨ Sum.inr e.2 = v) := by
      ext e
      constructor
      · intro he
        rcases Finset.mem_filter.mp he with ⟨he, ⟨hleft, hright⟩⟩
        have heU : e ∈ induced U := Finset.mem_filter.mpr ⟨he, ⟨hleft, hright⟩⟩
        by_cases ht : Sum.inl e.1 = v ∨ Sum.inr e.2 = v
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨heU, ht⟩)
        · apply Finset.mem_union_left
          apply Finset.mem_filter.mpr
          refine ⟨he, ?_⟩
          exact ⟨Finset.mem_erase.mpr ⟨(fun h => ht (Or.inl h)), hleft⟩,
            Finset.mem_erase.mpr ⟨(fun h => ht (Or.inr h)), hright⟩⟩
      · intro he
        rcases Finset.mem_union.mp he with hE | hE
        · rcases Finset.mem_filter.mp hE with ⟨he, ⟨hleft, hright⟩⟩
          exact Finset.mem_filter.mpr ⟨he, ⟨(Finset.mem_erase.mp hleft).2,
            (Finset.mem_erase.mp hright).2⟩⟩
        · exact (Finset.mem_filter.mp hE).1
    have hdisjoint : Disjoint (induced (U.erase v))
        ((induced U).filter (fun e => Sum.inl e.1 = v ∨ Sum.inr e.2 = v)) := by
      apply Finset.disjoint_left.mpr
      intro e heE heR
      rcases Finset.mem_filter.mp heE with ⟨he, ⟨hleft, hright⟩⟩
      rcases (Finset.mem_filter.mp heR).2 with h | h
      · exact (Finset.mem_erase.mp hleft).1 h
      · exact (Finset.mem_erase.mp hright).1 h
    have hcardEq := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisjoint] at hcardEq
    exact hcardEq
  have hpotentialErase (v : Sum α β) (hv : v ∈ U) :
      potential (U.erase v) = potential U + w v -
        ((induced U).filter (fun e => Sum.inl e.1 = v ∨ Sum.inr e.2 = v)).card := by
    have hcard := hpartition v
    have hsum := Finset.add_sum_erase U w hv
    have hcardR : ((induced U).card : ℝ) =
        ((induced (U.erase v)).card : ℝ) +
          (((induced U).filter (fun e => Sum.inl e.1 = v ∨ Sum.inr e.2 = v)).card : ℝ) := by
      exact_mod_cast hcard
    dsimp [potential]
    rw [← hsum, hcardR]
    ring
  have hleft (a : α) (ha : Sum.inl a ∈ U) :
      qA ≤ ((E'.filter (fun e => e.1 = a)).card : ℝ) := by
    by_contra hbad
    have hdeg : ((E'.filter (fun e => e.1 = a)).card : ℝ) < qA := lt_of_not_ge hbad
    have hincident : (induced U).filter
        (fun (e : α × β) => (Sum.inl e.1 : Sum α β) = Sum.inl a ∨
          (Sum.inr e.2 : Sum α β) = Sum.inl a) =
          E'.filter (fun e => e.1 = a) := by
      classical
      ext e
      simp [E', Sum.inl.injEq]
    have hchange : potential (U.erase (Sum.inl a)) =
        potential U + qA - (E'.filter (fun e => e.1 = a)).card := by
      rw [hpotentialErase (Sum.inl a) ha, hincident]
      simp [w]
    have hstrict : potential U < potential (U.erase (Sum.inl a)) := by
      rw [hchange]
      linarith
    have hmaxErase := hUmax (U.erase (Sum.inl a))
      (Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset _ _) hUsub))
    linarith
  have hright (b : β) (hb : Sum.inr b ∈ U) :
      qB ≤ ((E'.filter (fun e => e.2 = b)).card : ℝ) := by
    by_contra hbad
    have hdeg : ((E'.filter (fun e => e.2 = b)).card : ℝ) < qB := lt_of_not_ge hbad
    have hincident : (induced U).filter
        (fun (e : α × β) => (Sum.inl e.1 : Sum α β) = Sum.inr b ∨
          (Sum.inr e.2 : Sum α β) = Sum.inr b) =
          E'.filter (fun e => e.2 = b) := by
      classical
      ext e
      simp [E', Sum.inr.injEq]
    have hchange : potential (U.erase (Sum.inr b)) =
        potential U + qB - (E'.filter (fun e => e.2 = b)).card := by
      rw [hpotentialErase (Sum.inr b) hb, hincident]
      simp [w]
    have hstrict : potential U < potential (U.erase (Sum.inr b)) := by
      rw [hchange]
      linarith
    have hmaxErase := hUmax (U.erase (Sum.inr b))
      (Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset _ _) hUsub))
    linarith
  refine ⟨E', ?_, hE'ne, ?_⟩
  · intro e he
    exact (Finset.mem_filter.mp he).1
  · intro e he
    have he' := (Finset.mem_filter.mp he).2
    rcases hsub e (Finset.mem_filter.mp he).1 with ⟨heA, heB⟩
    exact ⟨hleft e.1 he'.1, hright e.2 he'.2⟩
theorem dual_arrangement_derivatives : ∃ η₁ η₂ ε : ℝ,
    0 < η₁ ∧ 0 < η₂ ∧ 0 < ε ∧ η₁ ≤ η₂ / 100 ∧ η₂ < 1 ∧
    ∀ (g : Motion 3) (S : Finset (E 3)) (G : Flat 6 3) (f : Poly 6) (ℓ : ℝ),
      0 < ℓ → ℓ / 4 ≤ (S.card : ℝ) → (S.card : ℝ) < 2 * ℓ →
      (∀ l : Line 3, ((pointsOn S l).card : ℝ) < η₁ * ℓ) →
      (∀ H : Plane 3, ((pointsOn S H).card : ℝ) < η₂ * ℓ) →
      MotionFlatModel g S G → (f.totalDegree : ℝ) < ε * ℓ →
      onPolynomial f G → (∀ x ∈ S, ∀ z ∈ pairFlatSet x (g x), evalR f z = 0) →
      ∀ i : Fin 6, onPolynomial (MvPolynomial.pderiv i f) G := by
  obtain ⟨δ,γ,hδ,_,hγ,hBeck⟩ := mot_beck
  obtain ⟨δp,γp,hδp,_,hγp,hProj⟩ := mot_beck_projective
  refine dual_arrangement_construct δ γ δp γp hδ hγ hδp hγp ?_ ?_
  · intro S hS hcap
    exact (hBeck 3 S hS hcap).2.2
  · intro D hD hcap
    have h := hProj D hD hcap
    exact ⟨h.1,h.2.1⟩
theorem derivative_descent (n k D : ℕ) (H : Finset (Flat n k)) (hH : H.Nonempty)
    (hstable : ∀ f : Poly n, f.totalDegree ≤ D → (∀ h ∈ H, onPolynomial f h) →
      ∀ i : Fin n, ∀ h ∈ H, onPolynomial (MvPolynomial.pderiv i f) h) :
    ∀ f : Poly n, f.totalDegree ≤ D → (∀ h ∈ H, onPolynomial f h) → f = 0 := by
  classical
  have pderivDegreeLt (f : Poly n) (i : Fin n)
      (hder : MvPolynomial.pderiv i f ≠ 0) :
      (MvPolynomial.pderiv i f).totalDegree < f.totalDegree := by
    let g := MvPolynomial.pderiv i f
    have hterm (s : Fin n →₀ ℕ) (hs : s ∈ g.support) :
        (s.sum fun _ e => e) < f.totalDegree := by
      have hcoeff := MvPolynomial.mem_support_iff.mp hs
      rw [MvPolynomial.coeff_pderiv] at hcoeff
      have hcoeffF : f.coeff (s + Finsupp.single i 1) ≠ 0 := by
        by_contra hzero
        simp [hzero] at hcoeff
      have hsF : s + Finsupp.single i 1 ∈ f.support :=
        MvPolynomial.mem_support_iff.mpr hcoeffF
      have hsum : (s + Finsupp.single i 1).sum (fun _ e => e) =
          (s.sum fun _ e => e) + 1 := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
        simp
      have htotal := MvPolynomial.le_totalDegree hsF
      rw [hsum] at htotal
      omega
    have hbound : ∀ s ∈ g.support, (s.sum fun _ e => e) ≤ f.totalDegree - 1 := by
      intro s hs
      exact Nat.le_sub_one_of_lt (hterm s hs)
    have hdeg : g.totalDegree ≤ f.totalDegree - 1 := by
      change g.support.sup (fun s => s.sum fun _ e => e) ≤ _
      exact Finset.sup_le hbound
    have hpos : 0 < f.totalDegree := by
      obtain ⟨s, hs⟩ := MvPolynomial.support_nonempty.mpr hder
      have := hterm s hs
      omega
    have hdeg' : (MvPolynomial.pderiv i f).totalDegree ≤ f.totalDegree - 1 := by
      simpa [g] using hdeg
    omega
  have zeroPartialsDegreeZero (f : Poly n)
      (hzero : ∀ i : Fin n, MvPolynomial.pderiv i f = 0) : f.totalDegree = 0 := by
    by_contra hne
    have hpos : 0 < f.totalDegree := Nat.pos_of_ne_zero hne
    rw [MvPolynomial.totalDegree] at hpos
    have hfsupp : f.support.Nonempty := by
      by_contra h
      have hempty : f.support = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
      have hf : f = 0 := MvPolynomial.support_eq_empty.mp hempty
      simp [hf] at hpos
    obtain ⟨s, hs, hsup⟩ := Finset.exists_mem_eq_sup f.support hfsupp
      (fun s => s.sum fun _ e => e)
    have hspos : 0 < s.sum (fun _ e => e) := by
      rw [← hsup]
      exact hpos
    have hsne : s ≠ 0 := by
      intro hs0
      simp [hs0] at hspos
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hsne
    have his : s i ≠ 0 := Finsupp.mem_support_iff.mp hi
    let m : Fin n →₀ ℕ := s - Finsupp.single i 1
    have hplus : m + Finsupp.single i 1 = s := Finsupp.sub_add_single_one_cancel his
    have hcoeffzero : (MvPolynomial.pderiv i f).coeff m = 0 := by
      rw [hzero i]
      simp
    rw [MvPolynomial.coeff_pderiv, hplus] at hcoeffzero
    have hcoeff : f.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
    have hfactor : ((m i : ℝ) + 1) ≠ 0 := by positivity
    exact (mul_ne_zero hcoeff hfactor) hcoeffzero
  have main : ∀ d : ℕ, ∀ f : Poly n, f.totalDegree = d → d ≤ D →
      (∀ h ∈ H, onPolynomial f h) → f = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro f hdegree hd hvan
      have hfd : f.totalDegree ≤ D := by simpa [hdegree] using hd
      have hstablef := hstable f hfd hvan
      have hpartials : ∀ i : Fin n, MvPolynomial.pderiv i f = 0 := by
        intro i
        by_contra hzero
        have hne : MvPolynomial.pderiv i f ≠ 0 := hzero
        have hlt := pderivDegreeLt f i hne
        have hltD : (MvPolynomial.pderiv i f).totalDegree < d := by
          simpa [hdegree] using hlt
        have hD' : (MvPolynomial.pderiv i f).totalDegree ≤ D := by omega
        have hresult := ih (MvPolynomial.pderiv i f).totalDegree hltD
          (MvPolynomial.pderiv i f) rfl hD' (hstablef i)
        exact hzero hresult
      have hdegree0 := zeroPartialsDegreeZero f hpartials
      have hfC : f = MvPolynomial.C (f.coeff 0) :=
        MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdegree0
      obtain ⟨h, hh⟩ := hH
      obtain ⟨x, hx⟩ := h.2.1
      have hfx : evalR f x = 0 := hvan h hh x hx
      rw [hfC] at hfx
      simp [evalR] at hfx
      rw [hfC, hfx]
      simp
  intro f hf hvan
  exact main f.totalDegree f rfl hf hvan
def aux1222_graphDualPlaneLinear (x : E 3) : E 2 →ₗ[ℝ] E 3 where
  toFun q := WithLp.toLp 2 ![q 0, q 1, -(q 0 * x 0 + q 1 * x 1)]
  map_add' u v := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' r u := by
    ext i
    fin_cases i <;> simp <;> ring
theorem aux1222_graphDualPlaneLinear_injective (x : E 3) :
    Function.Injective (aux1222_graphDualPlaneLinear x) := by
  intro u v huv
  ext i
  fin_cases i
  · have h := congrArg (fun z : E 3 => z 0) huv
    simpa [aux1222_graphDualPlaneLinear] using h
  · have h := congrArg (fun z : E 3 => z 1) huv
    simpa [aux1222_graphDualPlaneLinear] using h
def aux1222_graphDualPlaneSubspace (x : E 3) : AffineSubspace ℝ (E 3) :=
  AffineSubspace.mk' (WithLp.toLp 2 ![0, 0, x 2])
    (LinearMap.range (aux1222_graphDualPlaneLinear x))
theorem aux1222_graphDualPlaneSubspace_coe (x : E 3) :
    (aux1222_graphDualPlaneSubspace x : Set (E 3)) = graphDualPlane x := by
  classical
  let p : E 3 := WithLp.toLp 2 ![0, 0, x 2]
  ext u
  constructor
  · intro hu
    have hu' : u -ᵥ p ∈ LinearMap.range (aux1222_graphDualPlaneLinear x) := by
      simpa [aux1222_graphDualPlaneSubspace, p, AffineSubspace.mem_mk'] using hu
    obtain ⟨q, hq⟩ := LinearMap.mem_range.mp hu'
    have h0 : q 0 = u 0 := by
      have h := congrArg (fun z : E 3 => z 0) hq
      simpa [aux1222_graphDualPlaneLinear, p, vsub_eq_sub] using h
    have h1 : q 1 = u 1 := by
      have h := congrArg (fun z : E 3 => z 1) hq
      simpa [aux1222_graphDualPlaneLinear, p, vsub_eq_sub] using h
    have h2 : -(q 0 * x 0 + q 1 * x 1) = u 2 - x 2 := by
      have h := congrArg (fun z : E 3 => z 2) hq
      simpa [aux1222_graphDualPlaneLinear, p, vsub_eq_sub] using h
    change u 2 + u 0 * x 0 + u 1 * x 1 = x 2
    rw [← h0, ← h1]
    linarith
  · intro hu
    change u 2 + u 0 * x 0 + u 1 * x 1 = x 2 at hu
    let q : E 2 := WithLp.toLp 2 ![u 0, u 1]
    have hq : aux1222_graphDualPlaneLinear x q = u - p := by
      apply (WithLp.ext_iff 2).2
      funext i
      fin_cases i
      · simp [aux1222_graphDualPlaneLinear, q, p, vsub_eq_sub]
      · simp [aux1222_graphDualPlaneLinear, q, p, vsub_eq_sub]
      · simp [aux1222_graphDualPlaneLinear, q, p, vsub_eq_sub]
        linarith
    have hu' : u -ᵥ p ∈ LinearMap.range (aux1222_graphDualPlaneLinear x) := by
      rw [vsub_eq_sub, ← hq]
      exact LinearMap.mem_range.mpr ⟨q, rfl⟩
    simpa [aux1222_graphDualPlaneSubspace, p, AffineSubspace.mem_mk'] using hu'
noncomputable def aux1222_graphDualPlaneFlat (x : E 3) : Flat 3 2 := by
  let p : E 3 := WithLp.toLp 2 ![0, 0, x 2]
  refine ⟨aux1222_graphDualPlaneSubspace x, ?_, ?_⟩
  · refine ⟨p, ?_⟩
    simp [aux1222_graphDualPlaneSubspace, p, AffineSubspace.mem_mk']
  · rw [aux1222_graphDualPlaneSubspace, AffineSubspace.direction_mk']
    change Module.finrank ℝ (LinearMap.range (aux1222_graphDualPlaneLinear x)) = 2
    rw [LinearMap.finrank_range_of_inj (aux1222_graphDualPlaneLinear_injective x)]
    simp [E]
theorem aux1222_graphDualPlaneFlat_coe (x : E 3) :
    (aux1222_graphDualPlaneFlat x).1 = graphDualPlane x := aux1222_graphDualPlaneSubspace_coe x
theorem aux1222_affineMap_linear_injective (φ : E 3 →ᵃ[ℝ] E 6)
    (hφ : Function.Injective φ) : Function.Injective φ.linear := by
  intro u v huv
  have hpoints : φ (u +ᵥ (0 : E 3)) = φ (v +ᵥ (0 : E 3)) := by
    calc
      φ (u +ᵥ (0 : E 3)) = φ.linear u +ᵥ φ 0 := φ.map_vadd 0 u
      _ = φ.linear v +ᵥ φ 0 := by rw [huv]
      _ = φ (v +ᵥ (0 : E 3)) := (φ.map_vadd 0 v).symm
  have h := hφ hpoints
  simpa using h
theorem aux1222_finrank_affineMap_map_direction (φ : E 3 →ᵃ[ℝ] E 6)
    (hφ : Function.Injective φ) (s : AffineSubspace ℝ (E 3)) :
    Module.finrank ℝ (s.map φ).direction = Module.finrank ℝ s.direction := by
  rw [AffineSubspace.map_direction]
  let g : s.direction →ₗ[ℝ] E 6 := φ.linear.comp s.direction.subtype
  have hginj : Function.Injective g := by
    intro u v huv
    apply Subtype.ext
    exact aux1222_affineMap_linear_injective φ hφ (by simpa [g] using huv)
  have hrange : LinearMap.range g = s.direction.map φ.linear := by
    ext z
    constructor
    · intro hz
      obtain ⟨u, rfl⟩ := LinearMap.mem_range.mp hz
      exact Submodule.mem_map.mpr ⟨u.1, u.2, rfl⟩
    · intro hz
      obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hz
      exact LinearMap.mem_range.mpr ⟨⟨u, hu⟩, rfl⟩
  rw [← hrange, LinearMap.finrank_range_of_inj hginj]
noncomputable def aux1222_mapGraphDualPlaneFlat {φ : E 3 →ᵃ[ℝ] E 6}
    (hφ : Function.Injective φ) (x : E 3) : Flat 6 2 := by
  let P := aux1222_graphDualPlaneFlat x
  let Q := P.1.map φ
  refine ⟨Q, ?_, ?_⟩
  · obtain ⟨p, hp⟩ := P.2.1
    exact ⟨φ p, AffineSubspace.mem_map.mpr ⟨p, hp, rfl⟩⟩
  · rw [aux1222_finrank_affineMap_map_direction φ hφ P.1, P.2.2]
theorem aux1222_mapGraphDualPlaneFlat_coe {φ : E 3 →ᵃ[ℝ] E 6}
    (hφ : Function.Injective φ) (x : E 3) :
    (aux1222_mapGraphDualPlaneFlat (φ := φ) hφ x).1 = φ '' graphDualPlane x := by
  change ((aux1222_graphDualPlaneFlat x).1.map φ : Set (E 6)) = _
  rw [AffineSubspace.coe_map, aux1222_graphDualPlaneFlat_coe]
theorem aux1222_motion_pair_intersection_is_flat (g : Motion 3) (S : Finset (E 3))
    (G : Flat 6 3) (hmodel : MotionFlatModel g S G) (x : E 3) (hx : x ∈ S) :
    ∃ H : Flat 6 2,
      (H.1 : Set (E 6)) = pairFlatSet x (g x) ∩ (G.1 : Set (E 6)) := by
  rcases hmodel with ⟨_, T, φ, hφ, _, hinter, _⟩
  refine ⟨aux1222_mapGraphDualPlaneFlat (φ := φ) hφ (T x), ?_⟩
  rw [aux1222_mapGraphDualPlaneFlat_coe (φ := φ) hφ]
  exact (hinter x hx).symm
theorem aux1222_motionFlatModel_subset {g : Motion 3} {S S' : Finset (E 3)}
    {G : Flat 6 3} (hS' : S' ⊆ S) (hmodel : MotionFlatModel g S G) :
    MotionFlatModel g S' G := by
  rcases hmodel with ⟨hnull, T, φ, hφ, hrange, hinter, hnoncol⟩
  refine ⟨hnull, T, φ, hφ, hrange, ?_, ?_⟩
  · intro x hx
    exact hinter x (hS' hx)
  · intro x hx y hy z hz hxyz
    exact hnoncol x (hS' hx) y (hS' hy) z (hS' hz) hxyz
end TrackC
end DistinctDistances
end
end
