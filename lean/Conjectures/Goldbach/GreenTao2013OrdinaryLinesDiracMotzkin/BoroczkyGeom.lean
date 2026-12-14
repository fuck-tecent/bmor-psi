import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.DiracMotzkinConicStruct

namespace Conjectures.Goldbach.GreenTao2013

open scoped Classical

/-- The origin `(0, 0, 1)` in `RP2`. -/
noncomputable def originRP2 : RP2 := mkRP2 (0, 0, 1) unit_z_ne_zero

lemma unitCircleMap_not_lineZ0 (t : AddCircle (1 : ℝ)) : ¬ incident (unitCircleMap t) lineZ0 := by
  induction t using Quotient.ind with
  | _ r =>
    change ¬ incident (mkRP2 (Real.cos (2 * Real.pi * r), Real.sin (2 * Real.pi * r), 1) _) lineZ0
    rw [lineZ0, incident_mkRP2]; simp [dot3]

lemma lineZ0CircleMap_incident (s : AddCircle (1 : ℝ)) : incident (lineZ0CircleMap s) lineZ0 := by
  induction s using Quotient.ind with
  | _ r =>
    change incident (mkRP2 (Real.sin (Real.pi * r), Real.cos (Real.pi * r), 0) _) lineZ0
    rw [lineZ0, incident_mkRP2]; simp [dot3]

lemma originRP2_not_lineZ0 : ¬ incident originRP2 lineZ0 := by
  rw [originRP2, lineZ0, incident_mkRP2]; simp [dot3]

lemma unitCircleMap_ne_lineZ0CircleMap (t s : AddCircle (1 : ℝ)) :
    unitCircleMap t ≠ lineZ0CircleMap s := fun h =>
  unitCircleMap_not_lineZ0 t (h ▸ lineZ0CircleMap_incident s)

lemma originRP2_ne_lineZ0CircleMap (s : AddCircle (1 : ℝ)) :
    originRP2 ≠ lineZ0CircleMap s := fun h =>
  originRP2_not_lineZ0 (h ▸ lineZ0CircleMap_incident s)

lemma unitCircleMap_injective : Function.Injective unitCircleMap := fun _ _ h =>
  unitCircleMap_bijective.1 (Subtype.ext h)

lemma lineZ0CircleMap_injective : Function.Injective lineZ0CircleMap := fun _ _ h =>
  lineZ0CircleMap_bijective.1 (Subtype.ext h)

lemma unitCircleMap_on_circle (t : AddCircle (1 : ℝ)) :
    (repVec (unitCircleMap t)).1 ^ 2 + (repVec (unitCircleMap t)).2.1 ^ 2 =
      (repVec (unitCircleMap t)).2.2 ^ 2 :=
  (Equiv.ofBijective _ unitCircleMap_bijective t).2

lemma unitCircleMap_collinear_iff (t1 t2 s : AddCircle (1 : ℝ)) (hne : t1 ≠ t2) :
    collinear3 (unitCircleMap t1) (unitCircleMap t2) (lineZ0CircleMap s) ↔ t1 + t2 + s = 0 := by
  have hne_pt : unitCircleMap t1 ≠ unitCircleMap t2 := fun h => hne (unitCircleMap_injective h)
  induction t1 using Quotient.ind with
  | _ ra =>
    induction t2 using Quotient.ind with
    | _ rb =>
      induction s using Quotient.ind with
      | _ rc =>
        change mkRP2 (Real.cos (2 * Real.pi * ra), Real.sin (2 * Real.pi * ra), 1) _ ≠
          mkRP2 (Real.cos (2 * Real.pi * rb), Real.sin (2 * Real.pi * rb), 1) _ at hne_pt
        change collinear3 (mkRP2 (Real.cos (2 * Real.pi * ra), Real.sin (2 * Real.pi * ra), 1) _)
          (mkRP2 (Real.cos (2 * Real.pi * rb), Real.sin (2 * Real.pi * rb), 1) _)
          (mkRP2 (Real.sin (Real.pi * rc), Real.cos (Real.pi * rc), 0) _) ↔ _
        rw [collinear3_mkRP2_iff _ _ _ hne_pt]
        have hdet : det3 (Real.cos (2 * Real.pi * ra), Real.sin (2 * Real.pi * ra), 1)
            (Real.cos (2 * Real.pi * rb), Real.sin (2 * Real.pi * rb), 1)
            (Real.sin (Real.pi * rc), Real.cos (Real.pi * rc), 0) =
            -2 * Real.sin (Real.pi * (rb - ra)) * Real.sin (Real.pi * (ra + rb + rc)) := by
          simp only [det3, dot3, cross3]
          have hcs := Real.cos_sub_cos (2 * Real.pi * rb) (2 * Real.pi * ra)
          have hsn := Real.sin_sub_sin (2 * Real.pi * ra) (2 * Real.pi * rb)
          have hadd := Real.sin_add (Real.pi * (ra + rb)) (Real.pi * rc)
          have h1 : (2 * Real.pi * rb + 2 * Real.pi * ra) / 2 = Real.pi * (ra + rb) := by ring
          have h2 : (2 * Real.pi * rb - 2 * Real.pi * ra) / 2 = Real.pi * (rb - ra) := by ring
          have h3 : (2 * Real.pi * ra - 2 * Real.pi * rb) / 2 = -(Real.pi * (rb - ra)) := by ring
          have h4 : (2 * Real.pi * ra + 2 * Real.pi * rb) / 2 = Real.pi * (ra + rb) := by ring
          have h5 : Real.pi * (ra + rb) + Real.pi * rc = Real.pi * (ra + rb + rc) := by ring
          rw [h1, h2] at hcs; rw [h3, h4, Real.sin_neg] at hsn; rw [h5] at hadd
          linear_combination Real.sin (Real.pi * rc) * hsn + Real.cos (Real.pi * rc) * hcs +
            2 * Real.sin (Real.pi * (rb - ra)) * hadd
        rw [hdet]
        have hsin_ne : Real.sin (Real.pi * (rb - ra)) ≠ 0 := by
          intro h0
          obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h0
          exact hne ((addCircle_coe_eq_iff ra rb).mpr ⟨k, by nlinarith [Real.pi_pos]⟩)
        rw [mul_eq_zero, or_iff_right (mul_ne_zero (by norm_num) hsin_ne), Real.sin_eq_zero_iff]
        change (∃ k : ℤ, k * Real.pi = Real.pi * (ra + rb + rc)) ↔
          ((ra + rb + rc : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ))
        rw [addCircle_coe_eq_iff]
        constructor
        · rintro ⟨k, hk⟩; exact ⟨-k, by push_cast; nlinarith [Real.pi_pos]⟩
        · rintro ⟨k, hk⟩; exact ⟨-k, by push_cast; nlinarith [Real.pi_pos]⟩

/-- Every `t : AddCircle 1` has a representative in `[0, 1)`. -/
lemma addCircle_exists_rep_Ico (t : AddCircle (1 : ℝ)) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ (r : AddCircle (1 : ℝ)) = t := by
  induction t using Quotient.ind with
  | _ x =>
    refine ⟨Int.fract x, Int.fract_nonneg x, Int.fract_lt_one x, ?_⟩
    exact (addCircle_coe_eq_iff (Int.fract x) x).mpr ⟨⌊x⌋, by rw [Int.fract]; ring⟩

/-- A trig equation `a cos(2π t) + b sin(2π t) + c = 0` with `(a, b) ≠ (0, 0)` has ≤ 2 roots in `AddCircle 1`. -/
lemma addCircle_trig_zeros_le_two (a b c : ℝ) (hab : a ≠ 0 ∨ b ≠ 0) (S : Finset (AddCircle (1 : ℝ)))
    (hS : ∀ t ∈ S, ∀ r : ℝ, (r : AddCircle (1 : ℝ)) = t →
      a * Real.cos (2 * Real.pi * r) + b * Real.sin (2 * Real.pi * r) + c = 0) :
    S.card ≤ 2 := by
  let φ_of : AddCircle (1 : ℝ) → ℝ := fun t => 2 * Real.pi * (addCircle_exists_rep_Ico t).choose
  have hinj : Set.InjOn φ_of (S : Set (AddCircle (1 : ℝ))) := by
    intro t1 _ t2 _ h
    dsimp only [φ_of] at h
    have hr : (addCircle_exists_rep_Ico t1).choose = (addCircle_exists_rep_Ico t2).choose :=
      mul_left_cancel₀ (by linarith only [Real.pi_pos]) h
    rw [← (addCircle_exists_rep_Ico t1).choose_spec.2.2, ← (addCircle_exists_rep_Ico t2).choose_spec.2.2, hr]
  rw [← Finset.card_image_of_injOn hinj]
  apply trig_linear_zeros_le_two a b c hab (S.image φ_of)
  · intro φ hφ
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hφ
    have hsp := (addCircle_exists_rep_Ico t).choose_spec
    exact ⟨by dsimp only [φ_of]; nlinarith only [hsp.1, Real.pi_pos],
           by dsimp only [φ_of]; nlinarith only [hsp.2.1, Real.pi_pos]⟩
  · intro φ hφ
    obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp hφ
    exact hS t htS _ (addCircle_exists_rep_Ico t).choose_spec.2.2

/-- Any projective line `L` meets `unitCircleMap` in at most 2 points. -/
lemma unitCircle_line_inter_card_le_two (L : RP2) (S : Finset (AddCircle (1 : ℝ)))
    (hS : ∀ t ∈ S, incident (unitCircleMap t) L) : S.card ≤ 2 := by
  set v := repVec L
  have hv_ne : v ≠ (0, 0, 0) := repVec_ne_zero L
  by_cases hab : v.1 = 0 ∧ v.2.1 = 0
  · have hc : v.2.2 ≠ 0 := by intro h0; apply hv_ne; ext <;> simp [hab.1, hab.2, h0]
    have hS0 : S = ∅ := by
      ext t; simp only [Finset.notMem_empty, iff_false]
      intro ht
      have hi := hS t ht
      obtain ⟨r, _, _, rfl⟩ := addCircle_exists_rep_Ico t
      rw [← mkRP2_repVec L] at hi
      change incident (mkRP2 (Real.cos (2 * Real.pi * r), Real.sin (2 * Real.pi * r), 1) _) (mkRP2 v _) at hi
      rw [incident_mkRP2] at hi
      simp only [dot3, hab.1, hab.2, mul_zero, zero_add, one_mul] at hi
      exact hc hi
    rw [hS0, Finset.card_empty]; omega
  · have hab' : v.1 ≠ 0 ∨ v.2.1 ≠ 0 := by tauto
    apply addCircle_trig_zeros_le_two v.1 v.2.1 v.2.2 hab' S
    intro t ht r hr
    have hi := hS t ht
    rw [← hr, ← mkRP2_repVec L] at hi
    change incident (mkRP2 (Real.cos (2 * Real.pi * r), Real.sin (2 * Real.pi * r), 1) _) (mkRP2 v _) at hi
    rw [incident_mkRP2] at hi
    simp only [dot3] at hi; linarith only [hi]

/-- The tangent line to the unit circle at `unitCircleMap t`, joining it to `lineZ0CircleMap (-(t+t))`. -/
noncomputable def tangentLine (t : AddCircle (1 : ℝ)) : RP2 :=
  join (unitCircleMap t) (lineZ0CircleMap (-(t + t)))

lemma tangentLine_eq_mkRP2 (r : ℝ) :
    tangentLine (r : AddCircle (1 : ℝ)) =
      mkRP2 (Real.cos (2 * Real.pi * r), Real.sin (2 * Real.pi * r), -1)
        (fun h => by have := congrArg (fun v : Vec3 => v.2.2) h; norm_num at this) := by
  have hneg : -((r : AddCircle (1 : ℝ)) + (r : AddCircle (1 : ℝ))) = ((-2 * r : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_neg]; congr 1; ring
  dsimp only [tangentLine]
  rw [hneg]
  refine (join_unique (unitCircleMap_ne_lineZ0CircleMap _ _) ?_ ?_).symm
  · change incident (mkRP2 (Real.cos (2 * Real.pi * r), Real.sin (2 * Real.pi * r), 1) _)
      (mkRP2 (Real.cos (2 * Real.pi * r), Real.sin (2 * Real.pi * r), -1) _)
    rw [incident_mkRP2]; simp only [dot3]
    have hsc := Real.sin_sq_add_cos_sq (2 * Real.pi * r)
    nlinarith only [hsc]
  · change incident (mkRP2 (Real.sin (Real.pi * (-2 * r)), Real.cos (Real.pi * (-2 * r)), 0) _)
      (mkRP2 (Real.cos (2 * Real.pi * r), Real.sin (2 * Real.pi * r), -1) _)
    rw [incident_mkRP2]; simp only [dot3]
    rw [show Real.pi * (-2 * r) = -(2 * Real.pi * r) by ring, Real.sin_neg, Real.cos_neg]; ring

lemma incident_tangentLine_unitCircle_iff (t t' : AddCircle (1 : ℝ)) :
    incident (unitCircleMap t') (tangentLine t) ↔ t' = t := by
  constructor
  · intro hi
    by_contra hne
    have hcol : collinear3 (unitCircleMap t) (unitCircleMap t') (lineZ0CircleMap (-(t + t))) :=
      ⟨tangentLine t, incident_join_left (unitCircleMap_ne_lineZ0CircleMap _ _), hi,
        incident_join_right (unitCircleMap_ne_lineZ0CircleMap _ _)⟩
    have hsum := (unitCircleMap_collinear_iff t t' (-(t + t)) (Ne.symm hne)).mp hcol
    apply hne
    calc t' = t + t' + -(t + t) + t := by abel
      _ = 0 + t := by rw [hsum]
      _ = t := zero_add t
  · rintro rfl; exact incident_join_left (unitCircleMap_ne_lineZ0CircleMap _ _)

lemma incident_tangentLine_lineZ0_iff (t s : AddCircle (1 : ℝ)) :
    incident (lineZ0CircleMap s) (tangentLine t) ↔ s = -(t + t) := by
  constructor
  · intro hi
    by_contra hne
    have hne_pt : lineZ0CircleMap s ≠ lineZ0CircleMap (-(t + t)) := fun h => hne (lineZ0CircleMap_injective h)
    have hL : tangentLine t = lineZ0 :=
      join_unique hne_pt hi (incident_join_right (unitCircleMap_ne_lineZ0CircleMap _ _)) |>.trans
        (join_unique hne_pt (lineZ0CircleMap_incident s) (lineZ0CircleMap_incident _)).symm
    exact unitCircleMap_not_lineZ0 t (hL ▸ incident_join_left (unitCircleMap_ne_lineZ0CircleMap _ _))
  · rintro rfl; exact incident_join_right (unitCircleMap_ne_lineZ0CircleMap _ _)

lemma tangentLine_injective : Function.Injective tangentLine := by
  intro t1 t2 h
  have hi : incident (unitCircleMap t1) (tangentLine t2) :=
    h ▸ incident_join_left (unitCircleMap_ne_lineZ0CircleMap _ _)
  exact (incident_tangentLine_unitCircle_iff t2 t1).mp hi

lemma not_incident_origin_tangentLine (t : AddCircle (1 : ℝ)) :
    ¬ incident originRP2 (tangentLine t) := by
  induction t using Quotient.ind with
  | _ r =>
    rw [tangentLine_eq_mkRP2, originRP2, incident_mkRP2]; simp [dot3]

/-- Every point `d : RP2` lies on at most 2 tangent lines of the unit circle. -/
lemma tangentLine_through_pt_card_le_two (d : RP2) (S : Finset (AddCircle (1 : ℝ)))
    (hS : ∀ t ∈ S, incident d (tangentLine t)) : S.card ≤ 2 := by
  set v := repVec d
  have hv_ne : v ≠ (0, 0, 0) := repVec_ne_zero d
  by_cases hab : v.1 = 0 ∧ v.2.1 = 0
  · have hc : v.2.2 ≠ 0 := by intro h0; apply hv_ne; ext <;> simp [hab.1, hab.2, h0]
    have hS0 : S = ∅ := by
      ext t; simp only [Finset.notMem_empty, iff_false]
      intro ht
      have hi := hS t ht
      obtain ⟨r, _, _, rfl⟩ := addCircle_exists_rep_Ico t
      rw [← mkRP2_repVec d, tangentLine_eq_mkRP2, incident_mkRP2] at hi
      dsimp only [v] at hab hc
      simp only [dot3, hab.1, hab.2, zero_mul, zero_add, mul_neg, mul_one] at hi
      exact hc (by linarith only [hi])
    rw [hS0, Finset.card_empty]; omega
  · have hab' : v.1 ≠ 0 ∨ v.2.1 ≠ 0 := by tauto
    apply addCircle_trig_zeros_le_two v.1 v.2.1 (-v.2.2) hab' S
    intro t ht r hr
    have hi := hS t ht
    rw [← hr, ← mkRP2_repVec d, tangentLine_eq_mkRP2, incident_mkRP2] at hi
    simp only [dot3] at hi; linarith only [hi]

lemma rootsSubgroup_mem_iff {m : ℕ} (hm : 0 < m) (t : AddCircle (1 : ℝ)) :
    t ∈ rootsSubgroup m ↔ m • t = 0 := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  constructor
  · intro ht
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
    rw [← QuotientAddGroup.mk_nsmul]
    refine (addCircle_coe_eq_iff _ 0).mpr ⟨-(j : ℤ), ?_⟩
    simp only [nsmul_eq_mul, Int.cast_neg, Int.cast_natCast]
    field_simp [ne_of_gt hmR]; ring
  · intro hmt
    induction t using Quotient.ind with
    | _ r =>
      have hcoe : (((m : ℝ) * r : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
        simpa [nsmul_eq_mul, QuotientAddGroup.mk_nsmul] using hmt
      obtain ⟨k, hk⟩ := (addCircle_coe_eq_iff ((m : ℝ) * r) 0).mp hcoe
      set K : ℤ := -k
      set q : ℤ := K / (m : ℤ)
      set rem : ℤ := K - (m : ℤ) * q
      have hmZ : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr hm
      have hrem_eq : rem = K.emod (m : ℤ) :=
        sub_eq_of_eq_add' (Int.mul_ediv_add_emod K (m : ℤ)).symm
      have hrem_nn : 0 ≤ rem := by rw [hrem_eq]; exact Int.emod_nonneg K (ne_of_gt hmZ)
      have hrem_lt : rem < (m : ℤ) := by rw [hrem_eq]; exact Int.emod_lt_of_pos K hmZ
      let j : ℕ := rem.toNat
      have hj_lt : j < m := by omega
      have hj_eq : (j : ℤ) = rem := Int.toNat_of_nonneg hrem_nn
      refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
      refine (addCircle_coe_eq_iff ((j : ℝ) / (m : ℝ)) r).mpr ⟨q, ?_⟩
      have hjR : (j : ℝ) = (K : ℝ) - (m : ℝ) * (q : ℝ) := by
        have : (j : ℤ) = K - (m : ℤ) * q := hj_eq
        exact_mod_cast this
      have hmr : (m : ℝ) * r = (K : ℝ) := by dsimp only [K]; push_cast; linarith only [hk]
      field_simp [ne_of_gt hmR]; linarith only [hjR, hmr]

lemma rootsSubgroup_add {m : ℕ} (hm : 0 < m) {u v : AddCircle (1 : ℝ)}
    (hu : u ∈ rootsSubgroup m) (hv : v ∈ rootsSubgroup m) : u + v ∈ rootsSubgroup m := by
  rw [rootsSubgroup_mem_iff hm] at hu hv ⊢; rw [nsmul_add, hu, hv, add_zero]

lemma rootsSubgroup_neg {m : ℕ} (hm : 0 < m) {u : AddCircle (1 : ℝ)}
    (hu : u ∈ rootsSubgroup m) : -u ∈ rootsSubgroup m := by
  rw [rootsSubgroup_mem_iff hm] at hu ⊢; rw [smul_neg, hu, neg_zero]

lemma boroczkySet_card {m : ℕ} (hm : 0 < m) : (boroczkySet m).card = 2 * m := by
  dsimp only [boroczkySet]
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ unitCircleMap_injective,
        Finset.card_image_of_injective _ lineZ0CircleMap_injective, rootsSubgroup_card hm]
    omega
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hp1
    obtain ⟨s, _, heq⟩ := Finset.mem_image.mp hp2
    exact unitCircleMap_ne_lineZ0CircleMap t s heq.symm

lemma linePoints_boroczky_tangent {m : ℕ} (hm : 0 < m) {t : AddCircle (1 : ℝ)}
    (ht : t ∈ rootsSubgroup m) :
    linePoints (boroczkySet m) (tangentLine t) = {unitCircleMap t, lineZ0CircleMap (-(t + t))} := by
  ext p
  simp only [linePoints, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hpX, hi⟩
    rcases Finset.mem_union.mp hpX with hp1 | hp2
    · obtain ⟨t', _, rfl⟩ := Finset.mem_image.mp hp1
      left; rw [(incident_tangentLine_unitCircle_iff t t').mp hi]
    · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hp2
      right; rw [(incident_tangentLine_lineZ0_iff t s).mp hi]
  · rintro (rfl | rfl)
    · exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht),
        incident_join_left (unitCircleMap_ne_lineZ0CircleMap _ _)⟩
    · exact ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (rootsSubgroup_neg hm (rootsSubgroup_add hm ht ht))),
        incident_join_right (unitCircleMap_ne_lineZ0CircleMap _ _)⟩

/-- If `|symmDiff P (boroczkySet m)| ≤ K1`, at least `m - 2 * K1` tangents `tangentLine t`
    (`t ∈ rootsSubgroup m`) remain ordinary lines of `P`. -/
lemma surviving_tangents_card {m K1 : ℕ} (hm : 0 < m) {P : Finset RP2}
    (hsd : (symmDiff P (boroczkySet m)).card ≤ K1) :
    m ≤ ((rootsSubgroup m).filter (fun t => tangentLine t ∈ ordinaryLines P)).card + 2 * K1 := by
  let D := symmDiff P (boroczkySet m)
  let Good := (rootsSubgroup m).filter (fun t => ∀ d ∈ D, ¬ incident d (tangentLine t))
  have hGood_sub : Good ⊆ (rootsSubgroup m).filter (fun t => tangentLine t ∈ ordinaryLines P) := by
    intro t ht
    obtain ⟨htH, hnoD⟩ := Finset.mem_filter.mp ht
    refine Finset.mem_filter.mpr ⟨htH, ?_⟩
    have hlp : linePoints P (tangentLine t) = {unitCircleMap t, lineZ0CircleMap (-(t + t))} := by
      rw [← linePoints_boroczky_tangent hm htH]
      ext q; simp only [linePoints, Finset.mem_filter]
      constructor
      · rintro ⟨hqP, hqi⟩
        refine ⟨?_, hqi⟩
        by_contra hqnX
        exact hnoD q (Finset.mem_symmDiff.mpr (Or.inl ⟨hqP, hqnX⟩)) hqi
      · rintro ⟨hqX, hqi⟩
        refine ⟨?_, hqi⟩
        by_contra hqnP
        exact hnoD q (Finset.mem_symmDiff.mpr (Or.inr ⟨hqX, hqnP⟩)) hqi
    have h1P : unitCircleMap t ∈ P := by
      have : unitCircleMap t ∈ linePoints P (tangentLine t) := by rw [hlp]; simp
      exact (Finset.mem_filter.mp this).1
    have h2P : lineZ0CircleMap (-(t + t)) ∈ P := by
      have : lineZ0CircleMap (-(t + t)) ∈ linePoints P (tangentLine t) := by rw [hlp]; simp
      exact (Finset.mem_filter.mp this).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(unitCircleMap t, lineZ0CircleMap (-(t + t))),
      Finset.mem_offDiag.mpr ⟨h1P, h2P, unitCircleMap_ne_lineZ0CircleMap _ _⟩, rfl⟩, ?_⟩
    rw [hlp, Finset.card_pair (unitCircleMap_ne_lineZ0CircleMap _ _)]
  have hBad_le : ((rootsSubgroup m).filter (fun t => ∃ d ∈ D, incident d (tangentLine t))).card ≤ 2 * D.card := by
    have hsub : (rootsSubgroup m).filter (fun t => ∃ d ∈ D, incident d (tangentLine t)) ⊆
        D.biUnion (fun d => (rootsSubgroup m).filter (fun t => incident d (tangentLine t))) := by
      intro t ht
      obtain ⟨htH, d, hdD, hi⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_biUnion.mpr ⟨d, hdD, Finset.mem_filter.mpr ⟨htH, hi⟩⟩
    calc ((rootsSubgroup m).filter (fun t => ∃ d ∈ D, incident d (tangentLine t))).card
      _ ≤ ∑ d ∈ D, ((rootsSubgroup m).filter (fun t => incident d (tangentLine t))).card :=
          (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ D, 2 := Finset.sum_le_sum fun d _ =>
          tangentLine_through_pt_card_le_two d _ (fun t ht => (Finset.mem_filter.mp ht).2)
      _ = 2 * D.card := by simp [mul_comm]
  have hsplit := Finset.card_filter_add_card_filter_not (s := rootsSubgroup m)
    (p := fun t => ∀ d ∈ D, ¬ incident d (tangentLine t))
  have hnot_eq : (rootsSubgroup m).filter (fun t => ¬ ∀ d ∈ D, ¬ incident d (tangentLine t)) =
      (rootsSubgroup m).filter (fun t => ∃ d ∈ D, incident d (tangentLine t)) := by
    ext t; simp only [Finset.mem_filter, not_forall, Classical.not_not, exists_prop]
  rw [hnot_eq, rootsSubgroup_card hm] at hsplit
  have hle := Finset.card_le_card hGood_sub
  change Good.card + _ = m at hsplit
  dsimp only [D] at hsplit hBad_le; omega

/-- Diameter condition: `unitCircleMap t` lies on `join originRP2 (lineZ0CircleMap s)` iff `t + t + s = 1/2`. -/
lemma incident_origin_lineZ0_unitCircle (s t : AddCircle (1 : ℝ)) :
    incident (unitCircleMap t) (join originRP2 (lineZ0CircleMap s)) ↔
      t + t + s = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) := by
  have hcol : incident (unitCircleMap t) (join originRP2 (lineZ0CircleMap s)) ↔
      collinear3 originRP2 (lineZ0CircleMap s) (unitCircleMap t) := by
    constructor
    · intro hi; exact ⟨join originRP2 (lineZ0CircleMap s),
        incident_join_left (originRP2_ne_lineZ0CircleMap s),
        incident_join_right (originRP2_ne_lineZ0CircleMap s), hi⟩
    · rintro ⟨L, h1, h2, h3⟩
      rwa [join_unique (originRP2_ne_lineZ0CircleMap s) h1 h2] at h3
  rw [hcol]
  induction s using Quotient.ind with
  | _ rs =>
    induction t using Quotient.ind with
    | _ rt =>
      change collinear3 (mkRP2 (0, 0, 1) _) (mkRP2 (Real.sin (Real.pi * rs), Real.cos (Real.pi * rs), 0) _)
        (mkRP2 (Real.cos (2 * Real.pi * rt), Real.sin (2 * Real.pi * rt), 1) _) ↔ _
      have hne_pt : mkRP2 (0, 0, 1) unit_z_ne_zero ≠
          mkRP2 (Real.sin (Real.pi * rs), Real.cos (Real.pi * rs), 0) (sin_cos_ne_zero (Real.pi * rs)) :=
        originRP2_ne_lineZ0CircleMap (rs : AddCircle (1 : ℝ))
      rw [collinear3_mkRP2_iff _ _ _ hne_pt]
      have hdet : det3 (0, 0, 1) (Real.sin (Real.pi * rs), Real.cos (Real.pi * rs), 0)
          (Real.cos (2 * Real.pi * rt), Real.sin (2 * Real.pi * rt), 1) =
          -Real.cos (Real.pi * (2 * rt + rs)) := by
        simp only [det3, dot3, cross3]
        have hcos := Real.cos_add (2 * Real.pi * rt) (Real.pi * rs)
        rw [show 2 * Real.pi * rt + Real.pi * rs = Real.pi * (2 * rt + rs) by ring] at hcos
        linarith only [hcos]
      rw [hdet, neg_eq_zero, Real.cos_eq_zero_iff]
      change (∃ k : ℤ, Real.pi * (2 * rt + rs) = (2 * (k : ℝ) + 1) * Real.pi / 2) ↔
        ((rt + rt + rs : ℝ) : AddCircle (1 : ℝ)) = ((1 / 2 : ℝ) : AddCircle (1 : ℝ))
      rw [addCircle_coe_eq_iff]
      constructor
      · rintro ⟨k, hk⟩; exact ⟨-k, by push_cast; nlinarith only [hk, Real.pi_pos]⟩
      · rintro ⟨k, hk⟩; exact ⟨-k, by push_cast; nlinarith only [hk, Real.pi_pos]⟩

end Conjectures.Goldbach.GreenTao2013
