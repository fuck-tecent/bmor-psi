import Mathlib

namespace P506Refute

private lemma fin6_triples (i j k : Fin 6) (hij : i < j) (hjk : j < k) :
    (i = 0 ∧ j = 1 ∧ k = 2) ∨ (i = 0 ∧ j = 1 ∧ k = 3) ∨
    (i = 0 ∧ j = 1 ∧ k = 4) ∨ (i = 0 ∧ j = 1 ∧ k = 5) ∨
    (i = 0 ∧ j = 2 ∧ k = 3) ∨ (i = 0 ∧ j = 2 ∧ k = 4) ∨
    (i = 0 ∧ j = 2 ∧ k = 5) ∨ (i = 0 ∧ j = 3 ∧ k = 4) ∨
    (i = 0 ∧ j = 3 ∧ k = 5) ∨ (i = 0 ∧ j = 4 ∧ k = 5) ∨
    (i = 1 ∧ j = 2 ∧ k = 3) ∨ (i = 1 ∧ j = 2 ∧ k = 4) ∨
    (i = 1 ∧ j = 2 ∧ k = 5) ∨ (i = 1 ∧ j = 3 ∧ k = 4) ∨
    (i = 1 ∧ j = 3 ∧ k = 5) ∨ (i = 1 ∧ j = 4 ∧ k = 5) ∨
    (i = 2 ∧ j = 3 ∧ k = 4) ∨ (i = 2 ∧ j = 3 ∧ k = 5) ∨
    (i = 2 ∧ j = 4 ∧ k = 5) ∨ (i = 3 ∧ j = 4 ∧ k = 5) := by
  fin_cases i <;> fin_cases j
  all_goals try (exfalso; simp only [Fin.lt_def] at hij; omega)
  all_goals fin_cases k
  all_goals try (exfalso; simp only [Fin.lt_def] at hjk; omega)
  all_goals simp

open scoped Classical

private noncomputable def s3 : ℝ := Real.sqrt 3

private lemma s3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma s3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)

private noncomputable def pt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

private lemma pt_apply_zero (x y : ℝ) : pt x y 0 = x := rfl

private lemma pt_apply_one (x y : ℝ) : pt x y 1 = y := rfl

private lemma sq_dist_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]

private lemma mem_sphere_sq (S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ S) :
    (p 0 - S.center 0) ^ 2 + (p 1 - S.center 1) ^ 2 = S.radius ^ 2 ∧ 0 ≤ S.radius := by
  rw [EuclideanGeometry.mem_sphere] at hp
  refine ⟨?_, hp ▸ dist_nonneg⟩
  rw [← sq_dist_eq, hp]

private lemma sphere_eq_mk (S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    (cx cy r : ℝ) (h0 : S.center 0 = cx) (h1 : S.center 1 = cy) (hr : S.radius = r) :
    S = ⟨pt cx cy, r⟩ := by
  cases S with
  | mk c rad =>
    simp only [EuclideanGeometry.Sphere.mk.injEq] at *
    refine ⟨?_, hr⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1

private lemma circle_unique {x0 y0 x1 y1 x2 y2 cx cy rc x y r : ℝ}
    (hr : 0 ≤ r) (hrc : 0 ≤ rc)
    (hdet : (x1 - x0) * (y2 - y0) ≠ (x2 - x0) * (y1 - y0))
    (hc0 : (x0 - cx) ^ 2 + (y0 - cy) ^ 2 = rc ^ 2)
    (hc1 : (x1 - cx) ^ 2 + (y1 - cy) ^ 2 = rc ^ 2)
    (hc2 : (x2 - cx) ^ 2 + (y2 - cy) ^ 2 = rc ^ 2)
    (h0 : (x0 - x) ^ 2 + (y0 - y) ^ 2 = r ^ 2)
    (h1 : (x1 - x) ^ 2 + (y1 - y) ^ 2 = r ^ 2)
    (h2 : (x2 - x) ^ 2 + (y2 - y) ^ 2 = r ^ 2) :
    x = cx ∧ y = cy ∧ r = rc := by
  have d1 : (x1 - x0) * (x - cx) + (y1 - y0) * (y - cy) = 0 := by linarith
  have d2 : (x2 - x0) * (x - cx) + (y2 - y0) * (y - cy) = 0 := by linarith
  have hx : ((x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0)) * (x - cx) = 0 := by
    linear_combination (y2 - y0) * d1 - (y1 - y0) * d2
  have hy : ((x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0)) * (y - cy) = 0 := by
    linear_combination -(x2 - x0) * d1 + (x1 - x0) * d2
  have hdn : (x1 - x0) * (y2 - y0) - (x2 - x0) * (y1 - y0) ≠ 0 := sub_ne_zero.mpr hdet
  have ex : x = cx := sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hdn)
  have ey : y = cy := sub_eq_zero.mp ((mul_eq_zero.mp hy).resolve_left hdn)
  subst ex; subst ey
  have er2 : (r - rc) * (r + rc) = 0 := by linarith
  rcases mul_eq_zero.mp er2 with hsub | hadd
  · exact ⟨rfl, rfl, sub_eq_zero.mp hsub⟩
  · exact ⟨rfl, rfl, by linarith⟩

private lemma no_circle_midpoint {x0 y0 xm ym x2 y2 x y r : ℝ}
    (hmx : 2 * xm = x0 + x2) (hmy : 2 * ym = y0 + y2) (hne : x0 ≠ x2)
    (h0 : (x0 - x) ^ 2 + (y0 - y) ^ 2 = r ^ 2)
    (hm : (xm - x) ^ 2 + (ym - y) ^ 2 = r ^ 2)
    (h2 : (x2 - x) ^ 2 + (y2 - y) ^ 2 = r ^ 2) : False := by
  have hsq : (x0 - x2) ^ 2 + (y0 - y2) ^ 2 = 0 := by
    linear_combination 2 * h0 + 2 * h2 - 4 * hm
      + (2 * xm + x0 + x2 - 4 * x) * hmx + (2 * ym + y0 + y2 - 4 * y) * hmy
  have hpos : 0 < (x0 - x2) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
  have hy0 : 0 ≤ (y0 - y2) ^ 2 := sq_nonneg _
  linarith

private noncomputable def f : Fin 6 → EuclideanSpace ℝ (Fin 2)
  | 0 => pt 0 0
  | 1 => pt 12 0
  | 2 => pt 6 (6 * s3)
  | 3 => pt 6 0
  | 4 => pt 3 (3 * s3)
  | 5 => pt 9 (3 * s3)

private lemma f_injective : Function.Injective f := by
  intro i j h
  have h0 : f i 0 = f j 0 := congrArg (fun p => p 0) h
  have h1 : f i 1 = f j 1 := congrArg (fun p => p 1) h
  have hs := s3_pos
  fin_cases i <;> fin_cases j <;>
    simp only [f, pt_apply_zero, pt_apply_one] at h0 h1 <;>
    first | rfl | nlinarith

private noncomputable def P : Finset (EuclideanSpace ℝ (Fin 2)) :=
  Finset.univ.image f

private lemma P_card : P.card = 6 := by
  rw [P, Finset.card_image_of_injective _ f_injective, Finset.card_univ, Fintype.card_fin]

private lemma P_not_collinear : ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro hcol
  rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
  rcases hcol with ⟨p₀, v, hv⟩
  have hmem : ∀ i : Fin 6, f i ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro i
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  rcases hv (f 0) (hmem 0) with ⟨t0, ht0⟩
  rcases hv (f 1) (hmem 1) with ⟨t1, ht1⟩
  rcases hv (f 2) (hmem 2) with ⟨t2, ht2⟩
  have e00 : (0 : ℝ) = t0 * v 0 + p₀ 0 := by
    simpa [f, pt_apply_zero] using congrArg (fun p => p 0) ht0
  have e01 : (0 : ℝ) = t0 * v 1 + p₀ 1 := by
    simpa [f, pt_apply_one] using congrArg (fun p => p 1) ht0
  have e10 : (12 : ℝ) = t1 * v 0 + p₀ 0 := by
    simpa [f, pt_apply_zero] using congrArg (fun p => p 0) ht1
  have e11 : (0 : ℝ) = t1 * v 1 + p₀ 1 := by
    simpa [f, pt_apply_one] using congrArg (fun p => p 1) ht1
  have e20 : (6 : ℝ) = t2 * v 0 + p₀ 0 := by
    simpa [f, pt_apply_zero] using congrArg (fun p => p 0) ht2
  have e21 : 6 * s3 = t2 * v 1 + p₀ 1 := by
    simpa [f, pt_apply_one] using congrArg (fun p => p 1) ht2
  have hs := s3_pos
  nlinarith

private lemma P_not_cospherical :
    ¬ EuclideanGeometry.Cospherical (P : Set (EuclideanSpace ℝ (Fin 2))) := by
  rintro ⟨c, r, hcr⟩
  have hmem : ∀ i : Fin 6, f i ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro i
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  have h0 : (0 - c 0) ^ 2 + (0 - c 1) ^ 2 = r ^ 2 := by
    have h := hcr (f 0) (hmem 0)
    have hs := sq_dist_eq (f 0) c
    rw [h] at hs
    simpa [f, pt_apply_zero, pt_apply_one] using hs.symm
  have h3 : (6 - c 0) ^ 2 + (0 - c 1) ^ 2 = r ^ 2 := by
    have h := hcr (f 3) (hmem 3)
    have hs := sq_dist_eq (f 3) c
    rw [h] at hs
    simpa [f, pt_apply_zero, pt_apply_one] using hs.symm
  have h1 : (12 - c 0) ^ 2 + (0 - c 1) ^ 2 = r ^ 2 := by
    have h := hcr (f 1) (hmem 1)
    have hs := sq_dist_eq (f 1) c
    rw [h] at hs
    simpa [f, pt_apply_zero, pt_apply_one] using hs.symm
  linarith

private noncomputable def S0 : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) :=
  ⟨pt 6 (2 * s3), 4 * s3⟩
private noncomputable def S1 : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) :=
  ⟨pt 6 0, 6⟩
private noncomputable def S2 : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) :=
  ⟨pt 3 (3 * s3), 6⟩
private noncomputable def S3 : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) :=
  ⟨pt 9 (3 * s3), 6⟩
private noncomputable def S4 : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) :=
  ⟨pt 3 s3, 2 * s3⟩
private noncomputable def S5 : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) :=
  ⟨pt 9 s3, 2 * s3⟩
private noncomputable def S6 : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) :=
  ⟨pt 6 (4 * s3), 2 * s3⟩
private noncomputable def S7 : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) :=
  ⟨pt 6 (2 * s3), 2 * s3⟩

private noncomputable def C8 :
    Finset (EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) :=
  {S0, S1, S2, S3, S4, S5, S6, S7}

private lemma C8_card_le : C8.card ≤ 8 := by
  dsimp only [C8]
  have h1 := Finset.card_insert_le S0 {S1, S2, S3, S4, S5, S6, S7}
  have h2 := Finset.card_insert_le S1 {S2, S3, S4, S5, S6, S7}
  have h3 := Finset.card_insert_le S2 {S3, S4, S5, S6, S7}
  have h4 := Finset.card_insert_le S3 {S4, S5, S6, S7}
  have h5 := Finset.card_insert_le S4 {S5, S6, S7}
  have h6 := Finset.card_insert_le S5 {S6, S7}
  have h7 := Finset.card_insert_le S6 {S7}
  have h8 : ({S7} : Finset _).card = 1 := Finset.card_singleton S7
  omega

private lemma exists_three_ordered {α : Type*} [LinearOrder α] {T : Finset α} (hT : 3 ≤ T.card) :
    ∃ i ∈ T, ∃ j ∈ T, ∃ k ∈ T, i < j ∧ j < k := by
  have h1 : 0 < T.card := by omega
  rcases Finset.card_pos.mp h1 with ⟨a, ha⟩
  have h2 : 0 < (T.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  rcases Finset.card_pos.mp h2 with ⟨b, hb⟩
  have hbT : b ∈ T := Finset.mem_of_mem_erase hb
  have hba : b ≠ a := Finset.ne_of_mem_erase hb
  have h3 : 0 < ((T.erase a).erase b).card := by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega
  rcases Finset.card_pos.mp h3 with ⟨c, hc⟩
  have hc1 : c ∈ T.erase a := Finset.mem_of_mem_erase hc
  have hcT : c ∈ T := Finset.mem_of_mem_erase hc1
  have hcb : c ≠ b := Finset.ne_of_mem_erase hc
  have hca : c ≠ a := Finset.ne_of_mem_erase hc1
  rcases lt_or_gt_of_ne hba.symm with hab | hba'
  · rcases lt_or_gt_of_ne hca with hca' | hac
    · exact ⟨c, hcT, a, ha, b, hbT, hca', hab⟩
    · rcases lt_or_gt_of_ne hcb with hcb' | hbc
      · exact ⟨a, ha, c, hcT, b, hbT, hac, hcb'⟩
      · exact ⟨a, ha, b, hbT, c, hcT, hab, hbc⟩
  · rcases lt_or_gt_of_ne hcb with hcb' | hbc
    · exact ⟨c, hcT, b, hbT, a, ha, hcb', hba'⟩
    · rcases lt_or_gt_of_ne hca with hca' | hac
      · exact ⟨b, hbT, c, hcT, a, ha, hbc, hca'⟩
      · exact ⟨b, hbT, a, ha, c, hcT, hba', hac⟩

private lemma sphere_mem_of_unique
    (S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    {x0 y0 x1 y1 x2 y2 cx cy rc : ℝ}
    (hr : 0 ≤ S.radius) (hrc : 0 ≤ rc)
    (hdet : (x1 - x0) * (y2 - y0) ≠ (x2 - x0) * (y1 - y0))
    (hc0 : (x0 - cx) ^ 2 + (y0 - cy) ^ 2 = rc ^ 2)
    (hc1 : (x1 - cx) ^ 2 + (y1 - cy) ^ 2 = rc ^ 2)
    (hc2 : (x2 - cx) ^ 2 + (y2 - cy) ^ 2 = rc ^ 2)
    (h0 : (x0 - S.center 0) ^ 2 + (y0 - S.center 1) ^ 2 = S.radius ^ 2)
    (h1 : (x1 - S.center 0) ^ 2 + (y1 - S.center 1) ^ 2 = S.radius ^ 2)
    (h2 : (x2 - S.center 0) ^ 2 + (y2 - S.center 1) ^ 2 = S.radius ^ 2)
    (hmem : (⟨pt cx cy, rc⟩ : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2))) ∈ C8) :
    S ∈ C8 := by
  obtain ⟨ex, ey, er⟩ := circle_unique hr hrc hdet hc0 hc1 hc2 h0 h1 h2
  rwa [sphere_eq_mk S cx cy rc ex ey er]

private lemma sphere_mem_C8_of_triple
    (S : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))
    (i j k : Fin 6) (hij : i < j) (hjk : j < k)
    (hi : f i ∈ S) (hj : f j ∈ S) (hk : f k ∈ S) :
    S ∈ C8 := by
  have hs2 := s3_sq
  have hsp := s3_pos
  have hS0 : S0 ∈ C8 := by simp [C8]
  have hS1 : S1 ∈ C8 := by simp [C8]
  have hS2 : S2 ∈ C8 := by simp [C8]
  have hS3 : S3 ∈ C8 := by simp [C8]
  have hS4 : S4 ∈ C8 := by simp [C8]
  have hS5 : S5 ∈ C8 := by simp [C8]
  have hS6 : S6 ∈ C8 := by simp [C8]
  have hS7 : S7 ∈ C8 := by simp [C8]
  obtain ⟨ei, hr⟩ := mem_sphere_sq S (f i) hi
  obtain ⟨ej, _⟩ := mem_sphere_sq S (f j) hj
  obtain ⟨ek, _⟩ := mem_sphere_sq S (f k) hk
  rcases fin6_triples i j k hij hjk with
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    simp only [f, pt_apply_zero, pt_apply_one] at ei ej ek
  · exact sphere_mem_of_unique S hr (by positivity) (by intro h; nlinarith)
      (by ring_nf <;> simp [hs2] <;> norm_num) (by ring_nf <;> simp [hs2] <;> norm_num)
      (by ring_nf <;> simp [hs2] <;> norm_num) ei ej ek hS0
  · exact False.elim (no_circle_midpoint (by norm_num) (by norm_num) (by norm_num) ei ek ej)
  · exact sphere_mem_of_unique S hr (by norm_num) (by intro h; nlinarith)
      (by norm_num) (by norm_num) (by ring_nf <;> simp [hs2] <;> norm_num) ei ej ek hS1
  · exact sphere_mem_of_unique S hr (by norm_num) (by intro h; nlinarith)
      (by norm_num) (by norm_num) (by ring_nf <;> simp [hs2] <;> norm_num) ei ej ek hS1
  · exact sphere_mem_of_unique S hr (by norm_num) (by intro h; nlinarith)
      (by ring_nf <;> simp [hs2] <;> norm_num) (by ring_nf <;> simp [hs2] <;> norm_num)
      (by ring_nf <;> simp [hs2] <;> norm_num) ei ej ek hS2
  · exact False.elim (no_circle_midpoint (by norm_num) (by ring) (by norm_num) ei ek ej)
  · exact sphere_mem_of_unique S hr (by norm_num) (by intro h; nlinarith)
      (by ring_nf <;> simp [hs2] <;> norm_num) (by ring_nf <;> simp [hs2] <;> norm_num)
      (by ring_nf <;> simp [hs2] <;> norm_num) ei ej ek hS2
  · exact sphere_mem_of_unique S hr (by positivity) (by intro h; nlinarith)
      (by ring_nf <;> simp [hs2] <;> norm_num) (by ring_nf <;> simp [hs2] <;> norm_num)
      (by ring_nf <;> simp [hs2] <;> norm_num) ei ej ek hS4
  · exact sphere_mem_of_unique S hr (by norm_num) (by intro h; nlinarith)
      (by ring_nf <;> simp [hs2] <;> norm_num) (by ring_nf <;> simp [hs2] <;> norm_num)
      (by ring_nf <;> simp [hs2] <;> norm_num) ei ej ek hS2
  · exact sphere_mem_of_unique S hr (by norm_num) (by intro h; nlinarith)
      (by norm_num) (by ring_nf <;> simp [hs2] <;> norm_num)
      (by ring_nf <;> simp [hs2] <;> norm_num) ei ej ek hS1
  · exact sphere_mem_of_unique S hr (by norm_num) (by intro h; nlinarith)
      (by ring_nf <;> simp [hs2] <;> norm_num) (by ring_nf <;> simp [hs2] <;> norm_num)
      (by ring_nf <;> simp [hs2] <;> norm_num) ei ej ek hS3
  · exact sphere_mem_of_unique S hr (by norm_num) (by intro h; nlinarith)
      (by ring_nf <;> simp [hs2] <;> norm_num) (by ring_nf <;> simp [hs2] <;> norm_num)
      (by ring_nf <;> simp [hs2] <;> norm_num) ei ej ek hS3
  · exact False.elim (no_circle_midpoint (by norm_num) (by ring) (by norm_num) ei ek ej)
  · exact sphere_mem_of_unique S hr (by norm_num) (by intro h; nlinarith)
      (by ring_nf <;> simp [hs2] <;> norm_num) (by ring_nf <;> simp [hs2] <;> norm_num)
      (by ring_nf <;> simp [hs2] <;> norm_num) ei ej ek hS3
  · exact sphere_mem_of_unique S hr (by positivity) (by intro h; nlinarith)
      (by ring_nf <;> simp [hs2] <;> norm_num) (by ring_nf <;> simp [hs2] <;> norm_num)
      (by ring_nf <;> simp [hs2] <;> norm_num) ei ej ek hS5
  · exact sphere_mem_of_unique S hr (by norm_num) (by intro h; nlinarith)
      (by norm_num) (by ring_nf <;> simp [hs2] <;> norm_num)
      (by ring_nf <;> simp [hs2] <;> norm_num) ei ej ek hS1
  · exact sphere_mem_of_unique S hr (by norm_num) (by intro h; nlinarith)
      (by ring_nf <;> simp [hs2] <;> norm_num) (by ring_nf <;> simp [hs2] <;> norm_num)
      (by ring_nf <;> simp [hs2] <;> norm_num) ei ej ek hS3
  · exact sphere_mem_of_unique S hr (by norm_num) (by intro h; nlinarith)
      (by ring_nf <;> simp [hs2] <;> norm_num) (by ring_nf <;> simp [hs2] <;> norm_num)
      (by ring_nf <;> simp [hs2] <;> norm_num) ei ej ek hS2
  · exact sphere_mem_of_unique S hr (by positivity) (by intro h; nlinarith)
      (by ring_nf <;> simp [hs2] <;> norm_num) (by ring_nf <;> simp [hs2] <;> norm_num)
      (by ring_nf <;> simp [hs2] <;> norm_num) ei ej ek hS6
  · exact sphere_mem_of_unique S hr (by positivity) (by intro h; nlinarith)
      (by ring_nf <;> simp [hs2] <;> norm_num) (by ring_nf <;> simp [hs2] <;> norm_num)
      (by ring_nf <;> simp [hs2] <;> norm_num) ei ej ek hS7

private lemma numCircles_le_eight :
    Set.ncard { s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) |
      3 ≤ Set.ncard { p ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) | p ∈ s } } ≤ 8 := by
  have hsub :
      { s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) |
        3 ≤ Set.ncard { p ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) | p ∈ s } } ⊆
      (C8 : Set (EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))) := by
    intro S hS
    simp only [Set.mem_ofPred_eq] at hS
    let T : Finset (Fin 6) := Finset.univ.filter (fun i => f i ∈ S)
    have hset : { p ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) | p ∈ S } =
        ((T.image f : Finset (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext p
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, P, T, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨i, rfl⟩, hpS⟩
        exact ⟨i, hpS, rfl⟩
      · rintro ⟨i, hiS, rfl⟩
        exact ⟨⟨i, rfl⟩, hiS⟩
    rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ f_injective] at hS
    obtain ⟨i, hi, j, hj, k, hk, hij, hjk⟩ := exists_three_ordered hS
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hk
    exact Finset.mem_coe.mpr (sphere_mem_C8_of_triple S i j k hij hjk hi hj hk)
  calc
    Set.ncard { s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) |
      3 ≤ Set.ncard { p ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) | p ∈ s } }
        ≤ Set.ncard (C8 : Set (EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)))) :=
          Set.ncard_le_ncard hsub C8.finite_toSet
    _ = C8.card := Set.ncard_coe_finset C8
    _ ≤ 8 := C8_card_le

end P506Refute

theorem Conjectures.Cuts.Refute2e3258ee2902d3583b5dc2b0 : ¬ ((
letI := Classical.propDecidable;
let numCircles (P : Set (EuclideanSpace ℝ (Fin 2))) : ℕ :=
  Set.ncard { s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) |
    3 ≤ Set.ncard { p ∈ P | p ∈ s } };
∀ n : ℕ, 4 ≤ n →
  ∀ P : Finset (EuclideanSpace ℝ (Fin 2)),
    P.card = n →
    ¬ Collinear ℝ (P : Set (EuclideanSpace ℝ (Fin 2))) →
    ¬ EuclideanGeometry.Cospherical (P : Set (EuclideanSpace ℝ (Fin 2))) →
    (n - 1).choose 2 + 1 - (n - 1) / 2 ≤ numCircles (P : Set (EuclideanSpace ℝ (Fin 2)))
)) := by
  intro h
  have h6 := h 6 (by norm_num) P506Refute.P P506Refute.P_card
    P506Refute.P_not_collinear P506Refute.P_not_cospherical
  dsimp only at h6
  have hle : Set.ncard { s : EuclideanGeometry.Sphere (EuclideanSpace ℝ (Fin 2)) |
      3 ≤ Set.ncard { p ∈ (P506Refute.P : Set (EuclideanSpace ℝ (Fin 2))) | p ∈ s } } ≤ 8 :=
    P506Refute.numCircles_le_eight
  have h9 : (6 - 1).choose 2 + 1 - (6 - 1) / 2 = 9 := by decide
  omega
