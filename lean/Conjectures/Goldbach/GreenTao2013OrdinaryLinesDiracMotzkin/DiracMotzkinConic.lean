import Mathlib
import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.BoroczkyGeom

namespace Conjectures.Goldbach.GreenTao2013

open scoped Classical

/-- Helper: if `NewOrd ⊆ ordinaryLines P` is disjoint from the surviving tangents `T_ord`
    and `m ≤ T_ord.card + 2 * K1`, `P.card ≤ 2 * m + K1`, `5 * K1 ≤ 2 * NewOrd.card`,
    then `P.card ≤ 2 * (ordinaryLines P).card`. -/
private lemma close_from_disjoint_new_ord {P T_ord NewOrd : Finset RP2} {m K1 : ℕ}
    (hT_sub : T_ord ⊆ ordinaryLines P) (hN_sub : NewOrd ⊆ ordinaryLines P)
    (hdisj : Disjoint T_ord NewOrd)
    (hP_le : P.card ≤ 2 * m + K1)
    (hT_ge : m ≤ T_ord.card + 2 * K1)
    (hN_ge : 5 * K1 ≤ 2 * NewOrd.card) :
    P.card ≤ 2 * (ordinaryLines P).card := by
  have hunion : T_ord.card + NewOrd.card ≤ (ordinaryLines P).card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card (Finset.union_subset hT_sub hN_sub)
  omega

/-- Subcase C2 helper: at most `m / 2` elements `s ∈ rootsSubgroup m` satisfy
    `∃ t ∈ rootsSubgroup m, t + t + s = 1/2`. -/
private lemma diameter_hits_card_le {m : ℕ} (hm : 0 < m) :
    ((rootsSubgroup m).filter (fun s =>
      ∃ t ∈ rootsSubgroup m, t + t + s = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)))).card ≤ m / 2 := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_cases hodd : Nat.mod m 2 = 1
  · have hemp : (rootsSubgroup m).filter (fun s =>
        ∃ t ∈ rootsSubgroup m, t + t + s = ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) = ∅ := by
      ext s; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_exists]
      intro hsH t htH heq
      have h0 : m • (t + t + s) = 0 := by
        rw [nsmul_add, nsmul_add, (rootsSubgroup_mem_iff hm t).mp htH,
          (rootsSubgroup_mem_iff hm s).mp hsH, add_zero, add_zero]
      rw [heq] at h0
      have hcoe : (((m : ℝ) * (1 / 2) : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
        simpa [nsmul_eq_mul, QuotientAddGroup.mk_nsmul] using h0
      obtain ⟨k, hk⟩ := (addCircle_coe_eq_iff _ 0).mp hcoe
      have h2k : (m : ℝ) = (-2 * (k : ℝ)) := by linarith only [hk]
      have h2kZ : (m : ℤ) = -2 * k := by exact_mod_cast h2k
      have hmod : 2 * (m / 2) + Nat.mod m 2 = m := Nat.div_add_mod m 2
      omega
    rw [hemp, Finset.card_empty]; omega
  · have heven : m = 2 * (m / 2) := by
      have hmod : 2 * (m / 2) + Nat.mod m 2 = m := Nat.div_add_mod m 2
      have hlt : Nat.mod m 2 < 2 := Nat.mod_lt m (by omega)
      omega
    set k := m / 2
    let f : ℕ → AddCircle (1 : ℝ) := fun j =>
      ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) -
        ((((j : ℝ) / m : ℝ) : AddCircle (1 : ℝ)) + (((j : ℝ) / m : ℝ) : AddCircle (1 : ℝ)))
    have hsub : (rootsSubgroup m).filter (fun s =>
        ∃ t ∈ rootsSubgroup m, t + t + s = ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) ⊆
        (Finset.range k).image f := by
      intro s hs
      obtain ⟨_, t, htH, heq⟩ := Finset.mem_filter.mp hs
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp htH
      have hj_lt : j < m := Finset.mem_range.mp hj
      have hs_eq : s = f j := by
        dsimp only [f]; rw [← heq]; abel
      rw [hs_eq]
      by_cases hjk : j < k
      · exact Finset.mem_image_of_mem f (Finset.mem_range.mpr hjk)
      · refine Finset.mem_image.mpr ⟨j - k, Finset.mem_range.mpr (by omega), ?_⟩
        dsimp only [f]
        congr 1
        have h1 : (((j - k : ℕ) : ℝ) / m : ℝ) + (((j - k : ℕ) : ℝ) / m : ℝ) =
            ((j : ℝ) / m : ℝ) + ((j : ℝ) / m : ℝ) - 1 := by
          have hkR : (m : ℝ) = 2 * (k : ℝ) := by exact_mod_cast heven
          have hjkR : ((j - k : ℕ) : ℝ) = (j : ℝ) - (k : ℝ) := Nat.cast_sub (by omega)
          rw [hjkR]; field_simp [ne_of_gt hmR]; linarith only [hkR]
        rw [← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add]
        exact (addCircle_coe_eq_iff _ _).mpr ⟨1, by linarith only [h1]⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))

/-- Main proximity theorem: any point set `P` within `K1` points of `boroczkySet m`
    for `m ≥ max (2^56) (100 * K1 + 1000)` satisfies `P.card ≤ 2 * (ordinaryLines P).card`. -/
theorem dirac_motzkin_near_X2m {m K1 : ℕ} {P : Finset RP2}
    (hm56 : 2 ^ 56 ≤ m) (hmK : 100 * K1 + 1000 ≤ m)
    (hsd : (symmDiff P (boroczkySet m)).card ≤ K1) :
    P.card ≤ 2 * (ordinaryLines P).card := by
  have hm_pos : 0 < m := by omega
  let H := rootsSubgroup m
  let X := boroczkySet m
  let D := symmDiff P X
  have hX_card : X.card = 2 * m := boroczkySet_card hm_pos
  have hP_le : P.card ≤ 2 * m + K1 := by
    have hsub : P ⊆ X ∪ D := fun p hp => by
      by_cases hpX : p ∈ X
      · exact Finset.mem_union_left _ hpX
      · exact Finset.mem_union_right _ (Finset.mem_symmDiff.mpr (Or.inl ⟨hp, hpX⟩))
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [hX_card] at h1; dsimp only [D, X] at h1; omega
  let T_good := H.filter (fun t => tangentLine t ∈ ordinaryLines P)
  let T_ord := T_good.image tangentLine
  have hT_sub : T_ord ⊆ ordinaryLines P := fun L hL => by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hL; exact (Finset.mem_filter.mp ht).2
  have hT_ge : m ≤ T_ord.card + 2 * K1 := by
    rw [Finset.card_image_of_injective _ tangentLine_injective]
    exact surviving_tangents_card hm_pos hsd
  -- Split on whether P has an extra point outside X ∪ {originRP2}
  by_cases hex_extra : ∃ p ∈ P, p ∉ X ∧ p ≠ originRP2
  · obtain ⟨p, hpP, hpnX, hp_ne_o⟩ := hex_extra
    let P_ext := (P \ X).erase p
    have hPext_le : P_ext.card ≤ K1 := by
      have hsub : P_ext ⊆ D := fun q hq => by
        obtain ⟨hqP, hqnX⟩ := Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hq)
        exact Finset.mem_symmDiff.mpr (Or.inl ⟨hqP, hqnX⟩)
      exact (Finset.card_le_card hsub).trans hsd
    have hP_miss_le : (H.filter (fun h => unitCircleMap h ∉ P)).card ≤ K1 := by
      have hsub : (H.filter (fun h => unitCircleMap h ∉ P)).image unitCircleMap ⊆ D := by
        intro q hq
        obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hq
        obtain ⟨hhH, hhnP⟩ := Finset.mem_filter.mp hh
        exact Finset.mem_symmDiff.mpr (Or.inr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hhH), hhnP⟩)
      rw [← Finset.card_image_of_injective _ unitCircleMap_injective]
      exact (Finset.card_le_card hsub).trans hsd
    -- Helper: for any p ∉ X, at most 2 * K1 elements h ∈ H have join p (unitCircleMap h) hit P_ext
    have hExt_hit_le : (H.filter (fun h => ∃ d ∈ P_ext, incident d (join p (unitCircleMap h)))).card ≤ 2 * K1 := by
      have hsub : H.filter (fun h => ∃ d ∈ P_ext, incident d (join p (unitCircleMap h))) ⊆
          P_ext.biUnion (fun d => H.filter (fun h => incident (unitCircleMap h) (join p d))) := by
        intro h hh
        obtain ⟨hhH, d, hd, hi⟩ := Finset.mem_filter.mp hh
        have hpd : p ≠ d := (Finset.ne_of_mem_erase hd).symm
        have hph : p ≠ unitCircleMap h := fun heq => hpnX (heq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hhH))
        have hL : join p (unitCircleMap h) = join p d :=
          join_unique hpd (incident_join_left hph) hi
        exact Finset.mem_biUnion.mpr ⟨d, hd, Finset.mem_filter.mpr ⟨hhH, hL ▸ incident_join_right hph⟩⟩
      calc (H.filter (fun h => ∃ d ∈ P_ext, incident d (join p (unitCircleMap h)))).card
        _ ≤ ∑ d ∈ P_ext, (H.filter (fun h => incident (unitCircleMap h) (join p d))).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
        _ ≤ ∑ _d ∈ P_ext, 2 := Finset.sum_le_sum fun d _ =>
            unitCircle_line_inter_card_le_two (join p d) _ (fun h hh => (Finset.mem_filter.mp hh).2)
        _ = 2 * P_ext.card := by simp [mul_comm]
        _ ≤ 2 * K1 := Nat.mul_le_mul_left 2 hPext_le
    -- Now split on: (B) p ∈ lineZ0, (A1) p on unit circle, (A2) p off both!
    by_cases hpz0 : incident p lineZ0
    · -- Subcase B: p = lineZ0CircleMap s_p with s_p ∉ H
      let e2 := Equiv.ofBijective _ lineZ0CircleMap_bijective
      set s_p := e2.symm ⟨p, hpz0⟩
      have hsp_eq : lineZ0CircleMap s_p = p := congrArg Subtype.val (e2.apply_symm_apply ⟨p, hpz0⟩)
      have hsp_notH : s_p ∉ H := fun h => hpnX (hsp_eq ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
      let GoodB := H.filter (fun h => unitCircleMap h ∈ P ∧ ∀ d ∈ P_ext, ¬ incident d (join p (unitCircleMap h)))
      have hGoodB_ge : m ≤ GoodB.card + 3 * K1 := by
        have hsub : H ⊆ GoodB ∪ H.filter (fun h => unitCircleMap h ∉ P) ∪
            H.filter (fun h => ∃ d ∈ P_ext, incident d (join p (unitCircleMap h))) := by
          intro h hhH
          by_cases h1 : unitCircleMap h ∈ P
          · by_cases h2 : ∀ d ∈ P_ext, ¬ incident d (join p (unitCircleMap h))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hhH, h1, h2⟩))
            · push Not at h2
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hhH, h2⟩)
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hhH, h1⟩))
        have hc1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have hc2 := Finset.card_union_le GoodB (H.filter (fun h => unitCircleMap h ∉ P))
        rw [rootsSubgroup_card hm_pos] at hc1; omega
      let NewOrd := GoodB.image (fun h => join p (unitCircleMap h))
      have hN_sub : NewOrd ⊆ ordinaryLines P := by
        intro L hL
        obtain ⟨h, hhG, rfl⟩ := Finset.mem_image.mp hL
        obtain ⟨hhH, hhP, hnoExt⟩ := Finset.mem_filter.mp hhG
        have hph : p ≠ unitCircleMap h := fun heq => hpnX (heq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hhH))
        have hlp : linePoints P (join p (unitCircleMap h)) = {p, unitCircleMap h} := by
          ext q; simp only [linePoints, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hqP, hqi⟩
            by_cases hqp : q = p
            · exact Or.inl hqp
            · by_cases hqX : q ∈ X
              · rcases Finset.mem_union.mp hqX with hqc | hql
                · obtain ⟨h', hh'H, rfl⟩ := Finset.mem_image.mp hqc
                  right
                  by_contra hne
                  have hhne : h ≠ h' := fun heq => hne (by rw [heq])
                  have hcol : collinear3 (unitCircleMap h) (unitCircleMap h') (lineZ0CircleMap s_p) :=
                    ⟨join p (unitCircleMap h), incident_join_right hph, hqi, hsp_eq.symm ▸ incident_join_left hph⟩
                  have hsum := (unitCircleMap_collinear_iff h h' s_p hhne).mp hcol
                  apply hsp_notH
                  have : s_p = -(h + h') := by
                    calc s_p = h + h' + s_p - (h + h') := by abel
                      _ = 0 - (h + h') := by rw [hsum]
                      _ = -(h + h') := zero_sub _
                  rw [this]; exact rootsSubgroup_neg hm_pos (rootsSubgroup_add hm_pos hhH hh'H)
                · obtain ⟨s, hsH, rfl⟩ := Finset.mem_image.mp hql
                  exfalso
                  have hL_eq : join p (unitCircleMap h) = lineZ0 :=
                    join_unique hqp hqi (incident_join_left hph) |>.trans
                      (join_unique hqp (lineZ0CircleMap_incident s) hpz0).symm
                  exact unitCircleMap_not_lineZ0 h (hL_eq ▸ incident_join_right hph)
              · exfalso
                exact hnoExt q (Finset.mem_erase.mpr ⟨hqp, Finset.mem_sdiff.mpr ⟨hqP, hqX⟩⟩) hqi
          · rintro (rfl | rfl)
            · exact ⟨hpP, incident_join_left hph⟩
            · exact ⟨hhP, incident_join_right hph⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(p, unitCircleMap h),
          Finset.mem_offDiag.mpr ⟨hpP, hhP, hph⟩, rfl⟩, ?_⟩
        rw [hlp, Finset.card_pair hph]
      have hdisj : Disjoint T_ord NewOrd := by
        rw [Finset.disjoint_left]
        intro L hLT hLN
        obtain ⟨t, htG, rfl⟩ := Finset.mem_image.mp hLT
        obtain ⟨h, hhG, heq⟩ := Finset.mem_image.mp hLN
        have htH : t ∈ H := (Finset.mem_filter.mp htG).1
        have hhH : h ∈ H := (Finset.mem_filter.mp hhG).1
        have hph : p ≠ unitCircleMap h := fun he => hpnX (he ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hhH))
        have hi : incident (lineZ0CircleMap s_p) (tangentLine t) := by
          rw [hsp_eq, ← heq]; exact incident_join_left hph
        have hseq := (incident_tangentLine_lineZ0_iff t s_p).mp hi
        exact hsp_notH (hseq ▸ rootsSubgroup_neg hm_pos (rootsSubgroup_add hm_pos htH htH))
      have hinj : Set.InjOn (fun h => join p (unitCircleMap h)) (GoodB : Set (AddCircle (1 : ℝ))) := by
        intro h1 hh1 h2 hh2 heq
        dsimp only at heq
        by_contra hne
        have h1H : h1 ∈ H := (Finset.mem_filter.mp hh1).1
        have h2H : h2 ∈ H := (Finset.mem_filter.mp hh2).1
        have hph1 : p ≠ unitCircleMap h1 := fun he => hpnX (he ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ h1H))
        have hph2 : p ≠ unitCircleMap h2 := fun he => hpnX (he ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ h2H))
        have hcol : collinear3 (unitCircleMap h1) (unitCircleMap h2) (lineZ0CircleMap s_p) :=
          ⟨join p (unitCircleMap h1), incident_join_right hph1, heq ▸ incident_join_right hph2,
            hsp_eq.symm ▸ incident_join_left hph1⟩
        have hsum := (unitCircleMap_collinear_iff h1 h2 s_p hne).mp hcol
        apply hsp_notH
        have : s_p = -(h1 + h2) := by
          calc s_p = h1 + h2 + s_p - (h1 + h2) := by abel
            _ = 0 - (h1 + h2) := by rw [hsum]
            _ = -(h1 + h2) := zero_sub _
        rw [this]; exact rootsSubgroup_neg hm_pos (rootsSubgroup_add hm_pos h1H h2H)
      have hN_card : NewOrd.card = GoodB.card := Finset.card_image_of_injOn hinj
      exact close_from_disjoint_new_ord hT_sub hN_sub hdisj hP_le hT_ge (by omega)
    · -- p ∉ lineZ0 and p ≠ originRP2: split on whether p lies on the unit circle!
      by_cases hp_circ : (repVec p).1 ^ 2 + (repVec p).2.1 ^ 2 = (repVec p).2.2 ^ 2
      · -- Subcase A1: p = unitCircleMap t_p with t_p ∉ H
        let e1 := Equiv.ofBijective _ unitCircleMap_bijective
        set t_p := e1.symm ⟨p, hp_circ⟩
        have htp_eq : unitCircleMap t_p = p := congrArg Subtype.val (e1.apply_symm_apply ⟨p, hp_circ⟩)
        have htp_notH : t_p ∉ H := fun h => hpnX (htp_eq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ h))
        let GoodA1 := H.filter (fun h => unitCircleMap h ∈ P ∧ ∀ d ∈ P_ext, ¬ incident d (join p (unitCircleMap h)))
        have hGoodA1_ge : m ≤ GoodA1.card + 3 * K1 := by
          have hsub : H ⊆ GoodA1 ∪ H.filter (fun h => unitCircleMap h ∉ P) ∪
              H.filter (fun h => ∃ d ∈ P_ext, incident d (join p (unitCircleMap h))) := by
            intro h hhH
            by_cases h1 : unitCircleMap h ∈ P
            · by_cases h2 : ∀ d ∈ P_ext, ¬ incident d (join p (unitCircleMap h))
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hhH, h1, h2⟩))
              · push Not at h2
                exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hhH, h2⟩)
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hhH, h1⟩))
          have hc1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hc2 := Finset.card_union_le GoodA1 (H.filter (fun h => unitCircleMap h ∉ P))
          rw [rootsSubgroup_card hm_pos] at hc1; omega
        let NewOrd := GoodA1.image (fun h => join p (unitCircleMap h))
        have hN_sub : NewOrd ⊆ ordinaryLines P := by
          intro L hL
          obtain ⟨h, hhG, rfl⟩ := Finset.mem_image.mp hL
          obtain ⟨hhH, hhP, hnoExt⟩ := Finset.mem_filter.mp hhG
          have hph : p ≠ unitCircleMap h := fun heq => hpnX (heq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hhH))
          have hlp : linePoints P (join p (unitCircleMap h)) = {p, unitCircleMap h} := by
            ext q; simp only [linePoints, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hqP, hqi⟩
              by_cases hqp : q = p
              · exact Or.inl hqp
              · by_cases hqX : q ∈ X
                · rcases Finset.mem_union.mp hqX with hqc | hql
                  · obtain ⟨h', hh'H, rfl⟩ := Finset.mem_image.mp hqc
                    right
                    by_contra hne
                    have h3 := unitCircle_line_inter_card_le_two (join p (unitCircleMap h)) {t_p, h, h'} (fun x hx => by
                      rcases Finset.mem_insert.mp hx with rfl | hx1
                      · rw [htp_eq]; exact incident_join_left hph
                      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
                        · exact incident_join_right hph
                        · rw [Finset.mem_singleton.mp hx2]; exact hqi)
                    have hne1 : t_p ≠ h := fun he => htp_notH (he ▸ hhH)
                    have hne2 : t_p ≠ h' := fun he => htp_notH (he ▸ hh'H)
                    have hne3 : h ≠ h' := fun he => hne (by rw [he])
                    have hc3 : ({t_p, h, h'} : Finset (AddCircle (1 : ℝ))).card = 3 := by
                      rw [Finset.card_insert_of_notMem, Finset.card_pair hne3]; simp [hne1, hne2]
                    omega
                  · obtain ⟨s, hsH, rfl⟩ := Finset.mem_image.mp hql
                    exfalso
                    have hne1 : t_p ≠ h := fun he => htp_notH (he ▸ hhH)
                    have hcol : collinear3 (unitCircleMap t_p) (unitCircleMap h) (lineZ0CircleMap s) :=
                      ⟨join p (unitCircleMap h), htp_eq.symm ▸ incident_join_left hph, incident_join_right hph, hqi⟩
                    have hsum := (unitCircleMap_collinear_iff t_p h s hne1).mp hcol
                    apply htp_notH
                    have : t_p = -(h + s) := by
                      calc t_p = t_p + h + s - (h + s) := by abel
                        _ = 0 - (h + s) := by rw [hsum]
                        _ = -(h + s) := zero_sub _
                    rw [this]; exact rootsSubgroup_neg hm_pos (rootsSubgroup_add hm_pos hhH hsH)
                · exfalso
                  exact hnoExt q (Finset.mem_erase.mpr ⟨hqp, Finset.mem_sdiff.mpr ⟨hqP, hqX⟩⟩) hqi
            · rintro (rfl | rfl)
              · exact ⟨hpP, incident_join_left hph⟩
              · exact ⟨hhP, incident_join_right hph⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(p, unitCircleMap h),
            Finset.mem_offDiag.mpr ⟨hpP, hhP, hph⟩, rfl⟩, ?_⟩
          rw [hlp, Finset.card_pair hph]
        have hdisj : Disjoint T_ord NewOrd := by
          rw [Finset.disjoint_left]
          intro L hLT hLN
          obtain ⟨t, htG, rfl⟩ := Finset.mem_image.mp hLT
          obtain ⟨h, hhG, heq⟩ := Finset.mem_image.mp hLN
          have htH : t ∈ H := (Finset.mem_filter.mp htG).1
          have hhH : h ∈ H := (Finset.mem_filter.mp hhG).1
          have hph : p ≠ unitCircleMap h := fun he => hpnX (he ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hhH))
          have hi : incident (unitCircleMap t_p) (tangentLine t) := by
            rw [htp_eq, ← heq]; exact incident_join_left hph
          exact htp_notH ((incident_tangentLine_unitCircle_iff t t_p).mp hi ▸ htH)
        have hinj : Set.InjOn (fun h => join p (unitCircleMap h)) (GoodA1 : Set (AddCircle (1 : ℝ))) := by
          intro h1 hh1 h2 hh2 heq
          dsimp only at heq
          by_contra hne
          have h1H : h1 ∈ H := (Finset.mem_filter.mp hh1).1
          have h2H : h2 ∈ H := (Finset.mem_filter.mp hh2).1
          have hph1 : p ≠ unitCircleMap h1 := fun he => hpnX (he ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ h1H))
          have hph2 : p ≠ unitCircleMap h2 := fun he => hpnX (he ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ h2H))
          have h3 := unitCircle_line_inter_card_le_two (join p (unitCircleMap h1)) {t_p, h1, h2} (fun x hx => by
            rcases Finset.mem_insert.mp hx with rfl | hx1
            · rw [htp_eq]; exact incident_join_left hph1
            · rcases Finset.mem_insert.mp hx1 with rfl | hx2
              · exact incident_join_right hph1
              · rw [Finset.mem_singleton.mp hx2, heq]; exact incident_join_right hph2)
          have hne1 : t_p ≠ h1 := fun he => htp_notH (he ▸ h1H)
          have hne2 : t_p ≠ h2 := fun he => htp_notH (he ▸ h2H)
          have hc3 : ({t_p, h1, h2} : Finset (AddCircle (1 : ℝ))).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hne]; simp [hne1, hne2]
          omega
        have hN_card : NewOrd.card = GoodA1.card := Finset.card_image_of_injOn hinj
        exact close_from_disjoint_new_ord hT_sub hN_sub hdisj hP_le hT_ge (by omega)
      · -- Subcase A2: p ≠ origin, p ∉ lineZ0, p ∉ unit circle -> use prop_B2_chords_bound!
        have hB2 := prop_B2_chords_bound hm56 p hp_ne_o hpz0 hp_circ
        let BadB2_idx := (Finset.range m).filter (fun j =>
          (∃ k ∈ Finset.range m, k ≠ j ∧
            collinear3 p (unitCircleMap (((j : ℝ) / (m : ℝ)) : AddCircle (1 : ℝ)))
                         (unitCircleMap (((k : ℝ) / (m : ℝ)) : AddCircle (1 : ℝ)))) ∨
          (∃ k ∈ Finset.range m,
            collinear3 p (unitCircleMap (((j : ℝ) / (m : ℝ)) : AddCircle (1 : ℝ)))
                         (lineZ0CircleMap (((k : ℝ) / (m : ℝ)) : AddCircle (1 : ℝ)))))
        let BadB2 := BadB2_idx.image (fun j : ℕ => (((j : ℝ) / (m : ℝ)) : AddCircle (1 : ℝ)))
        have hBadB2_le : BadB2.card * 10 ≤ m :=
          (Nat.mul_le_mul_right 10 Finset.card_image_le).trans hB2
        let BadTan := H.filter (fun h => incident p (tangentLine h))
        have hBadTan_le : BadTan.card ≤ 2 :=
          tangentLine_through_pt_card_le_two p BadTan (fun h hh => (Finset.mem_filter.mp hh).2)
        let GoodA2 := H.filter (fun h => h ∉ BadB2 ∧ h ∉ BadTan ∧
          unitCircleMap h ∈ P ∧ ∀ d ∈ P_ext, ¬ incident d (join p (unitCircleMap h)))
        have hGoodA2_ge : m ≤ GoodA2.card + BadB2.card + 2 + 3 * K1 := by
          have hsub : H ⊆ GoodA2 ∪ BadB2 ∪ BadTan ∪
              H.filter (fun h => unitCircleMap h ∉ P) ∪
              H.filter (fun h => ∃ d ∈ P_ext, incident d (join p (unitCircleMap h))) := by
            intro h hhH
            by_cases h1 : h ∈ BadB2
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h1)))
            · by_cases h2 : h ∈ BadTan
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ h2))
              · by_cases h3 : unitCircleMap h ∈ P
                · by_cases h4 : ∀ d ∈ P_ext, ¬ incident d (join p (unitCircleMap h))
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                      (Finset.mem_filter.mpr ⟨hhH, h1, h2, h3, h4⟩))))
                  · push Not at h4
                    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hhH, h4⟩)
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hhH, h3⟩))
          have hc : H.card ≤ GoodA2.card + BadB2.card + BadTan.card +
              (H.filter (fun h => unitCircleMap h ∉ P)).card +
              (H.filter (fun h => ∃ d ∈ P_ext, incident d (join p (unitCircleMap h)))).card := by
            calc H.card
              _ ≤ (GoodA2 ∪ BadB2 ∪ BadTan ∪ H.filter (fun h => unitCircleMap h ∉ P)).card +
                  (H.filter (fun h => ∃ d ∈ P_ext, incident d (join p (unitCircleMap h)))).card :=
                  (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
              _ ≤ (GoodA2 ∪ BadB2 ∪ BadTan).card + (H.filter (fun h => unitCircleMap h ∉ P)).card +
                  (H.filter (fun h => ∃ d ∈ P_ext, incident d (join p (unitCircleMap h)))).card :=
                  Nat.add_le_add_right (Finset.card_union_le _ _) _
              _ ≤ (GoodA2 ∪ BadB2).card + BadTan.card + (H.filter (fun h => unitCircleMap h ∉ P)).card +
                  (H.filter (fun h => ∃ d ∈ P_ext, incident d (join p (unitCircleMap h)))).card :=
                  Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
              _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _
          rw [rootsSubgroup_card hm_pos] at hc; omega
        let NewOrd := GoodA2.image (fun h => join p (unitCircleMap h))
        have hN_sub : NewOrd ⊆ ordinaryLines P := by
          intro L hL
          obtain ⟨h, hhG, rfl⟩ := Finset.mem_image.mp hL
          obtain ⟨hhH, hhB2, _, hhP, hnoExt⟩ := Finset.mem_filter.mp hhG
          obtain ⟨j, hj_rng, rfl⟩ := Finset.mem_image.mp hhH
          have hph : p ≠ unitCircleMap (((j : ℝ) / m : ℝ) : AddCircle (1 : ℝ)) :=
            fun heq => hpnX (heq ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hhH))
          have hlp : linePoints P (join p (unitCircleMap (((j : ℝ) / m : ℝ) : AddCircle (1 : ℝ)))) =
              {p, unitCircleMap (((j : ℝ) / m : ℝ) : AddCircle (1 : ℝ))} := by
            ext q; simp only [linePoints, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hqP, hqi⟩
              by_cases hqp : q = p
              · exact Or.inl hqp
              · by_cases hqX : q ∈ X
                · rcases Finset.mem_union.mp hqX with hqc | hql
                  · obtain ⟨h', hh'H, rfl⟩ := Finset.mem_image.mp hqc
                    right
                    by_contra hne
                    obtain ⟨k, hk_rng, rfl⟩ := Finset.mem_image.mp hh'H
                    have hkj : k ≠ j := fun heq => hne (by rw [heq])
                    apply hhB2
                    refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj_rng, Or.inl ⟨k, hk_rng, hkj, ?_⟩⟩, rfl⟩
                    exact ⟨join p (unitCircleMap (((j : ℝ) / m : ℝ) : AddCircle (1 : ℝ))),
                      incident_join_left hph, incident_join_right hph, hqi⟩
                  · obtain ⟨s, hsH, rfl⟩ := Finset.mem_image.mp hql
                    exfalso
                    obtain ⟨k, hk_rng, rfl⟩ := Finset.mem_image.mp hsH
                    apply hhB2
                    refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj_rng, Or.inr ⟨k, hk_rng, ?_⟩⟩, rfl⟩
                    exact ⟨join p (unitCircleMap (((j : ℝ) / m : ℝ) : AddCircle (1 : ℝ))),
                      incident_join_left hph, incident_join_right hph, hqi⟩
                · exfalso
                  exact hnoExt q (Finset.mem_erase.mpr ⟨hqp, Finset.mem_sdiff.mpr ⟨hqP, hqX⟩⟩) hqi
            · rintro (rfl | rfl)
              · exact ⟨hpP, incident_join_left hph⟩
              · exact ⟨hhP, incident_join_right hph⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(p, unitCircleMap (((j : ℝ) / m : ℝ) : AddCircle (1 : ℝ))),
            Finset.mem_offDiag.mpr ⟨hpP, hhP, hph⟩, rfl⟩, ?_⟩
          rw [hlp, Finset.card_pair hph]
        have hdisj : Disjoint T_ord NewOrd := by
          rw [Finset.disjoint_left]
          intro L hLT hLN
          obtain ⟨t, htG, rfl⟩ := Finset.mem_image.mp hLT
          obtain ⟨h, hhG, heq⟩ := Finset.mem_image.mp hLN
          obtain ⟨hhH, _, hhTan, _, _⟩ := Finset.mem_filter.mp hhG
          have hph : p ≠ unitCircleMap h := fun he => hpnX (he ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hhH))
          have ht_eq : h = t := (incident_tangentLine_unitCircle_iff t h).mp (heq ▸ incident_join_right hph)
          exact hhTan (Finset.mem_filter.mpr ⟨hhH, ht_eq ▸ heq ▸ incident_join_left hph⟩)
        have hinj : Set.InjOn (fun h => join p (unitCircleMap h)) (GoodA2 : Set (AddCircle (1 : ℝ))) := by
          intro h1 hh1 h2 hh2 heq
          dsimp only at heq
          by_contra hne
          obtain ⟨h1H, h1B2, _, _, _⟩ := Finset.mem_filter.mp hh1
          have h2H : h2 ∈ H := (Finset.mem_filter.mp hh2).1
          obtain ⟨j, hj_rng, rfl⟩ := Finset.mem_image.mp h1H
          obtain ⟨k, hk_rng, rfl⟩ := Finset.mem_image.mp h2H
          have hkj : k ≠ j := fun he => hne (by rw [he])
          have hph1 : p ≠ unitCircleMap (((j : ℝ) / m : ℝ) : AddCircle (1 : ℝ)) :=
            fun he => hpnX (he ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ h1H))
          have hph2 : p ≠ unitCircleMap (((k : ℝ) / m : ℝ) : AddCircle (1 : ℝ)) :=
            fun he => hpnX (he ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ h2H))
          apply h1B2
          refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨hj_rng, Or.inl ⟨k, hk_rng, hkj, ?_⟩⟩, rfl⟩
          exact ⟨join p (unitCircleMap (((j : ℝ) / m : ℝ) : AddCircle (1 : ℝ))),
            incident_join_left hph1, incident_join_right hph1, by rw [heq]; exact incident_join_right hph2⟩
        have hN_card : NewOrd.card = GoodA2.card := Finset.card_image_of_injOn hinj
        exact close_from_disjoint_new_ord hT_sub hN_sub hdisj hP_le hT_ge (by omega)
  · -- Subcase C: P ⊆ X ∪ {originRP2}
    push Not at hex_extra
    have hP_sub : P ⊆ insert originRP2 X := fun q hq => by
      by_cases hqX : q ∈ X
      · exact Finset.mem_insert_of_mem hqX
      · exact Finset.mem_insert.mpr (Or.inl (hex_extra q hq hqX))
    have ho_notX : originRP2 ∉ X := by
      intro hoX
      rcases Finset.mem_union.mp hoX with hoc | hol
      · obtain ⟨t, _, heq⟩ := Finset.mem_image.mp hoc
        have hcirc := unitCircleMap_on_circle t
        rw [heq] at hcirc
        have h2 := (mkRP2_eq_iff (repVec_ne_zero originRP2) unit_z_ne_zero).mp (mkRP2_repVec originRP2)
        obtain ⟨c, hc0, hc⟩ := h2
        have hx0 : c * (repVec originRP2).1 = 0 := (congrArg Prod.fst hc).symm
        have hy0 : c * (repVec originRP2).2.1 = 0 := (congrArg (fun v : Vec3 => v.2.1) hc).symm
        have hz1 : c * (repVec originRP2).2.2 = 1 := (congrArg (fun v : Vec3 => v.2.2) hc).symm
        have hr1 : (repVec originRP2).1 = 0 := (mul_eq_zero.mp hx0).resolve_left hc0
        have hr2 : (repVec originRP2).2.1 = 0 := (mul_eq_zero.mp hy0).resolve_left hc0
        rw [hr1, hr2] at hcirc
        have hr3 : (repVec originRP2).2.2 = 0 := sq_eq_zero_iff.mp (by linarith only [hcirc])
        rw [hr3, mul_zero] at hz1; norm_num at hz1
      · obtain ⟨s, _, heq⟩ := Finset.mem_image.mp hol
        exact originRP2_not_lineZ0 (heq ▸ lineZ0CircleMap_incident s)
    by_cases hmiss : ∃ q ∈ X, q ∉ P
    · -- Subcase C3: some q ∈ X \ P!
      obtain ⟨q, hqX, hqnP⟩ := hmiss
      rcases Finset.mem_union.mp hqX with hqc | hql
      · -- Subcase C3a: q = unitCircleMap h0
        obtain ⟨h0, hh0H, rfl⟩ := Finset.mem_image.mp hqc
        let GoodC3a := (H.erase h0).filter (fun h =>
          unitCircleMap h ∈ P ∧ lineZ0CircleMap (-(h0 + h)) ∈ P ∧
          ¬ incident originRP2 (join (unitCircleMap h) (lineZ0CircleMap (-(h0 + h)))))
        have hGoodC3a_ge : m ≤ GoodC3a.card + 2 * K1 + 3 := by
          have hmiss1 : (H.filter (fun h => unitCircleMap h ∉ P)).card ≤ K1 := by
            have hsub : (H.filter (fun h => unitCircleMap h ∉ P)).image unitCircleMap ⊆ D := by
              intro p hp; obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hp
              exact Finset.mem_symmDiff.mpr (Or.inr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hh).1),
                (Finset.mem_filter.mp hh).2⟩)
            rw [← Finset.card_image_of_injective _ unitCircleMap_injective]
            exact (Finset.card_le_card hsub).trans hsd
          have hmiss2 : (H.filter (fun h => lineZ0CircleMap (-(h0 + h)) ∉ P)).card ≤ K1 := by
            have hinj2 : Function.Injective (fun h : AddCircle (1 : ℝ) => lineZ0CircleMap (-(h0 + h))) := by
              intro a b hab
              have h1 := neg_injective (lineZ0CircleMap_injective hab)
              exact add_left_cancel h1
            have hsub : (H.filter (fun h => lineZ0CircleMap (-(h0 + h)) ∉ P)).image (fun h => lineZ0CircleMap (-(h0 + h))) ⊆ D := by
              intro p hp; obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hp
              exact Finset.mem_symmDiff.mpr (Or.inr ⟨Finset.mem_union_right _
                (Finset.mem_image_of_mem _ (rootsSubgroup_neg hm_pos (rootsSubgroup_add hm_pos hh0H (Finset.mem_filter.mp hh).1))),
                (Finset.mem_filter.mp hh).2⟩)
            rw [← Finset.card_image_of_injective _ hinj2]
            exact (Finset.card_le_card hsub).trans hsd
          have horig_le : ((H.erase h0).filter (fun h =>
              incident originRP2 (join (unitCircleMap h) (lineZ0CircleMap (-(h0 + h)))))).card ≤ 2 := by
            have hoh0 : originRP2 ≠ unitCircleMap h0 := fun he => ho_notX (he ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ hh0H))
            apply unitCircle_line_inter_card_le_two (join originRP2 (unitCircleMap h0))
            intro h hh
            obtain ⟨hhE, hio⟩ := Finset.mem_filter.mp hh
            have hne : h ≠ h0 := Finset.ne_of_mem_erase hhE
            have hcol : collinear3 (unitCircleMap h0) (unitCircleMap h) (lineZ0CircleMap (-(h0 + h))) :=
              (unitCircleMap_collinear_iff h0 h (-(h0 + h)) hne.symm).mpr (by abel)
            obtain ⟨L0, h1, h2, h3⟩ := hcol
            have hL0 : L0 = join (unitCircleMap h) (lineZ0CircleMap (-(h0 + h))) :=
              join_unique (unitCircleMap_ne_lineZ0CircleMap _ _) h2 h3
            rw [hL0] at h1
            have hL1 : join (unitCircleMap h) (lineZ0CircleMap (-(h0 + h))) = join originRP2 (unitCircleMap h0) :=
              join_unique hoh0 hio h1
            exact hL1 ▸ incident_join_left (unitCircleMap_ne_lineZ0CircleMap _ _)
          have hsub : H.erase h0 ⊆ GoodC3a ∪ H.filter (fun h => unitCircleMap h ∉ P) ∪
              H.filter (fun h => lineZ0CircleMap (-(h0 + h)) ∉ P) ∪
              (H.erase h0).filter (fun h => incident originRP2 (join (unitCircleMap h) (lineZ0CircleMap (-(h0 + h))))) := by
            intro h hhE
            have hhH : h ∈ H := Finset.mem_of_mem_erase hhE
            by_cases h1 : unitCircleMap h ∈ P
            · by_cases h2 : lineZ0CircleMap (-(h0 + h)) ∈ P
              · by_cases h3 : ¬ incident originRP2 (join (unitCircleMap h) (lineZ0CircleMap (-(h0 + h))))
                · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_filter.mpr ⟨hhE, h1, h2, h3⟩)))
                · push Not at h3
                  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hhE, h3⟩)
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hhH, h2⟩))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hhH, h1⟩)))
          have hc1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hc2 := Finset.card_union_le (GoodC3a ∪ H.filter (fun h => unitCircleMap h ∉ P))
            (H.filter (fun h => lineZ0CircleMap (-(h0 + h)) ∉ P))
          have hc3 := Finset.card_union_le GoodC3a (H.filter (fun h => unitCircleMap h ∉ P))
          have herase : (H.erase h0).card = m - 1 := by
            rw [Finset.card_erase_of_mem hh0H, rootsSubgroup_card hm_pos]
          omega
        let NewOrd := GoodC3a.image (fun h => join (unitCircleMap h) (lineZ0CircleMap (-(h0 + h))))
        have hN_sub : NewOrd ⊆ ordinaryLines P := by
          intro L hL
          obtain ⟨h, hhG, rfl⟩ := Finset.mem_image.mp hL
          obtain ⟨hhE, hhP, hsP, hnoO⟩ := Finset.mem_filter.mp hhG
          have hne : h ≠ h0 := Finset.ne_of_mem_erase hhE
          have hcol0 : incident (unitCircleMap h0) (join (unitCircleMap h) (lineZ0CircleMap (-(h0 + h)))) := by
            obtain ⟨L0, h1, h2, h3⟩ := (unitCircleMap_collinear_iff h0 h (-(h0 + h)) hne.symm).mpr (by abel)
            rwa [join_unique (unitCircleMap_ne_lineZ0CircleMap _ _) h2 h3] at h1
          have hlp : linePoints P (join (unitCircleMap h) (lineZ0CircleMap (-(h0 + h)))) =
              {unitCircleMap h, lineZ0CircleMap (-(h0 + h))} := by
            ext p; simp only [linePoints, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hpP, hpi⟩
              rcases Finset.mem_insert.mp (hP_sub hpP) with rfl | hpX
              · exact absurd hpi hnoO
              · rcases Finset.mem_union.mp hpX with hpc | hpl
                · obtain ⟨h', _, rfl⟩ := Finset.mem_image.mp hpc
                  left
                  by_contra hne'
                  have hne1 : h' ≠ h0 := fun he => hqnP (he ▸ hpP)
                  have h3 := unitCircle_line_inter_card_le_two (join (unitCircleMap h) (lineZ0CircleMap (-(h0 + h)))) {h0, h, h'}
                    (fun x hx => by
                      rcases Finset.mem_insert.mp hx with rfl | hx1
                      · exact hcol0
                      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
                        · exact incident_join_left (unitCircleMap_ne_lineZ0CircleMap _ _)
                        · rw [Finset.mem_singleton.mp hx2]; exact hpi)
                  have hc3 : ({h0, h, h'} : Finset (AddCircle (1 : ℝ))).card = 3 := by
                    rw [Finset.card_insert_of_notMem, Finset.card_pair (fun he => hne' (by rw [he]))]
                    simp [hne.symm, hne1.symm]
                  omega
                · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hpl
                  right
                  by_contra hne'
                  have hne_pt : lineZ0CircleMap s ≠ lineZ0CircleMap (-(h0 + h)) := hne'
                  have hL_eq : join (unitCircleMap h) (lineZ0CircleMap (-(h0 + h))) = lineZ0 :=
                    join_unique hne_pt hpi (incident_join_right (unitCircleMap_ne_lineZ0CircleMap _ _)) |>.trans
                      (join_unique hne_pt (lineZ0CircleMap_incident s) (lineZ0CircleMap_incident _)).symm
                  exact unitCircleMap_not_lineZ0 h (hL_eq ▸ incident_join_left (unitCircleMap_ne_lineZ0CircleMap _ _))
            · rintro (rfl | rfl)
              · exact ⟨hhP, incident_join_left (unitCircleMap_ne_lineZ0CircleMap _ _)⟩
              · exact ⟨hsP, incident_join_right (unitCircleMap_ne_lineZ0CircleMap _ _)⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(unitCircleMap h, lineZ0CircleMap (-(h0 + h))),
            Finset.mem_offDiag.mpr ⟨hhP, hsP, unitCircleMap_ne_lineZ0CircleMap _ _⟩, rfl⟩, ?_⟩
          rw [hlp, Finset.card_pair (unitCircleMap_ne_lineZ0CircleMap _ _)]
        have hdisj : Disjoint T_ord NewOrd := by
          rw [Finset.disjoint_left]
          intro L hLT hLN
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hLT
          obtain ⟨h, hhG, heq⟩ := Finset.mem_image.mp hLN
          have hne : h ≠ h0 := Finset.ne_of_mem_erase (Finset.mem_filter.mp hhG).1
          have hcol0 : incident (unitCircleMap h0) (tangentLine t) := by
            obtain ⟨L0, h1, h2, h3⟩ := (unitCircleMap_collinear_iff h0 h (-(h0 + h)) hne.symm).mpr (by abel)
            rw [join_unique (unitCircleMap_ne_lineZ0CircleMap _ _) h2 h3, heq] at h1; exact h1
          have hcol1 : incident (unitCircleMap h) (tangentLine t) :=
            heq ▸ incident_join_left (unitCircleMap_ne_lineZ0CircleMap _ _)
          have e1 := (incident_tangentLine_unitCircle_iff t h0).mp hcol0
          have e2 := (incident_tangentLine_unitCircle_iff t h).mp hcol1
          exact hne (e2.trans e1.symm)
        have hinj : Set.InjOn (fun h => join (unitCircleMap h) (lineZ0CircleMap (-(h0 + h))))
            (GoodC3a : Set (AddCircle (1 : ℝ))) := by
          intro h1 hh1 h2 hh2 heq
          dsimp only at heq
          by_contra hne
          have hne1 : h1 ≠ h0 := Finset.ne_of_mem_erase (Finset.mem_filter.mp hh1).1
          have hne2 : h2 ≠ h0 := Finset.ne_of_mem_erase (Finset.mem_filter.mp hh2).1
          have hcol0 : incident (unitCircleMap h0) (join (unitCircleMap h1) (lineZ0CircleMap (-(h0 + h1)))) := by
            obtain ⟨L0, h1', h2', h3'⟩ := (unitCircleMap_collinear_iff h0 h1 (-(h0 + h1)) hne1.symm).mpr (by abel)
            rwa [join_unique (unitCircleMap_ne_lineZ0CircleMap _ _) h2' h3'] at h1'
          have h3 := unitCircle_line_inter_card_le_two (join (unitCircleMap h1) (lineZ0CircleMap (-(h0 + h1)))) {h0, h1, h2}
            (fun x hx => by
              rcases Finset.mem_insert.mp hx with rfl | hx1
              · exact hcol0
              · rcases Finset.mem_insert.mp hx1 with rfl | hx2
                · exact incident_join_left (unitCircleMap_ne_lineZ0CircleMap _ _)
                · rw [Finset.mem_singleton.mp hx2, heq]; exact incident_join_left (unitCircleMap_ne_lineZ0CircleMap _ _))
          have hc3 : ({h0, h1, h2} : Finset (AddCircle (1 : ℝ))).card = 3 := by
            rw [Finset.card_insert_of_notMem, Finset.card_pair hne]; simp [hne1.symm, hne2.symm]
          omega
        have hN_card : NewOrd.card = GoodC3a.card := Finset.card_image_of_injOn hinj
        exact close_from_disjoint_new_ord hT_sub hN_sub hdisj hP_le hT_ge (by omega)
      · -- Subcase C3b: q = lineZ0CircleMap s0
        obtain ⟨s0, hs0H, rfl⟩ := Finset.mem_image.mp hql
        let GoodC3b := H.filter (fun h => h + h + s0 ≠ 0 ∧
          unitCircleMap h ∈ P ∧ unitCircleMap (-(h + s0)) ∈ P ∧
          ¬ incident originRP2 (join (unitCircleMap h) (unitCircleMap (-(h + s0)))))
        have hGoodC3b_ge : m ≤ GoodC3b.card + 2 * K1 + 4 := by
          have htan_s0 : (H.filter (fun h => h + h + s0 = 0)).card ≤ 2 := by
            apply tangentLine_through_pt_card_le_two (lineZ0CircleMap s0)
            intro h hh
            have heq := (Finset.mem_filter.mp hh).2
            rw [incident_tangentLine_lineZ0_iff]
            calc s0 = h + h + s0 - (h + h) := by abel
              _ = 0 - (h + h) := by rw [heq]
              _ = -(h + h) := zero_sub _
          have hmiss1 : (H.filter (fun h => unitCircleMap h ∉ P)).card ≤ K1 := by
            have hsub : (H.filter (fun h => unitCircleMap h ∉ P)).image unitCircleMap ⊆ D := by
              intro p hp; obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hp
              exact Finset.mem_symmDiff.mpr (Or.inr ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hh).1),
                (Finset.mem_filter.mp hh).2⟩)
            rw [← Finset.card_image_of_injective _ unitCircleMap_injective]
            exact (Finset.card_le_card hsub).trans hsd
          have hmiss2 : (H.filter (fun h => unitCircleMap (-(h + s0)) ∉ P)).card ≤ K1 := by
            have hinj2 : Function.Injective (fun h : AddCircle (1 : ℝ) => unitCircleMap (-(h + s0))) := by
              intro a b hab
              exact add_right_cancel (neg_injective (unitCircleMap_injective hab))
            have hsub : (H.filter (fun h => unitCircleMap (-(h + s0)) ∉ P)).image (fun h => unitCircleMap (-(h + s0))) ⊆ D := by
              intro p hp; obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hp
              exact Finset.mem_symmDiff.mpr (Or.inr ⟨Finset.mem_union_left _
                (Finset.mem_image_of_mem _ (rootsSubgroup_neg hm_pos (rootsSubgroup_add hm_pos (Finset.mem_filter.mp hh).1 hs0H))),
                (Finset.mem_filter.mp hh).2⟩)
            rw [← Finset.card_image_of_injective _ hinj2]
            exact (Finset.card_le_card hsub).trans hsd
          have horig_le : (H.filter (fun h => h + h + s0 ≠ 0 ∧
              incident originRP2 (join (unitCircleMap h) (unitCircleMap (-(h + s0)))))).card ≤ 2 := by
            apply unitCircle_line_inter_card_le_two (join originRP2 (lineZ0CircleMap s0))
            intro h hh
            obtain ⟨_, hne0, hio⟩ := Finset.mem_filter.mp hh
            have hne_h : h ≠ -(h + s0) := fun he => hne0 (by
              have h1 := congrArg (· + (h + s0)) he; simpa [add_assoc] using h1)
            have hne_pt : unitCircleMap h ≠ unitCircleMap (-(h + s0)) := fun he => hne_h (unitCircleMap_injective he)
            have hs0_inc : incident (lineZ0CircleMap s0) (join (unitCircleMap h) (unitCircleMap (-(h + s0)))) := by
              obtain ⟨L0, h1, h2, h3⟩ := (unitCircleMap_collinear_iff h (-(h + s0)) s0 hne_h).mpr (by abel)
              rwa [join_unique hne_pt h1 h2] at h3
            have hL : join (unitCircleMap h) (unitCircleMap (-(h + s0))) = join originRP2 (lineZ0CircleMap s0) :=
              join_unique (originRP2_ne_lineZ0CircleMap s0) hio hs0_inc
            exact hL ▸ incident_join_left hne_pt
          have hsub : H ⊆ GoodC3b ∪ H.filter (fun h => h + h + s0 = 0) ∪
              H.filter (fun h => unitCircleMap h ∉ P) ∪
              H.filter (fun h => unitCircleMap (-(h + s0)) ∉ P) ∪
              H.filter (fun h => h + h + s0 ≠ 0 ∧ incident originRP2 (join (unitCircleMap h) (unitCircleMap (-(h + s0))))) := by
            intro h hhH
            by_cases h0 : h + h + s0 = 0
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hhH, h0⟩))))
            · by_cases h1 : unitCircleMap h ∈ P
              · by_cases h2 : unitCircleMap (-(h + s0)) ∈ P
                · by_cases h3 : ¬ incident originRP2 (join (unitCircleMap h) (unitCircleMap (-(h + s0))))
                  · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                      (Finset.mem_filter.mpr ⟨hhH, h0, h1, h2, h3⟩))))
                  · push Not at h3
                    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hhH, h0, h3⟩)
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hhH, h2⟩))
              · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hhH, h1⟩)))
          have hc1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
          have hc2 := Finset.card_union_le (GoodC3b ∪ H.filter (fun h => h + h + s0 = 0) ∪ H.filter (fun h => unitCircleMap h ∉ P))
            (H.filter (fun h => unitCircleMap (-(h + s0)) ∉ P))
          have hc3 := Finset.card_union_le (GoodC3b ∪ H.filter (fun h => h + h + s0 = 0))
            (H.filter (fun h => unitCircleMap h ∉ P))
          have hc4 := Finset.card_union_le GoodC3b (H.filter (fun h => h + h + s0 = 0))
          rw [rootsSubgroup_card hm_pos] at hc1; omega
        let NewOrd := GoodC3b.image (fun h => join (unitCircleMap h) (unitCircleMap (-(h + s0))))
        have hN_sub : NewOrd ⊆ ordinaryLines P := by
          intro L hL
          obtain ⟨h, hhG, rfl⟩ := Finset.mem_image.mp hL
          obtain ⟨_, hne0, hhP, hh2P, hnoO⟩ := Finset.mem_filter.mp hhG
          have hne_h : h ≠ -(h + s0) := fun he => hne0 (by
            have h1 := congrArg (· + (h + s0)) he; simpa [add_assoc] using h1)
          have hne_pt : unitCircleMap h ≠ unitCircleMap (-(h + s0)) := fun he => hne_h (unitCircleMap_injective he)
          have hs0_inc : incident (lineZ0CircleMap s0) (join (unitCircleMap h) (unitCircleMap (-(h + s0)))) := by
            obtain ⟨L0, h1, h2, h3⟩ := (unitCircleMap_collinear_iff h (-(h + s0)) s0 hne_h).mpr (by abel)
            rwa [join_unique hne_pt h1 h2] at h3
          have hlp : linePoints P (join (unitCircleMap h) (unitCircleMap (-(h + s0)))) =
              {unitCircleMap h, unitCircleMap (-(h + s0))} := by
            ext p; simp only [linePoints, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hpP, hpi⟩
              rcases Finset.mem_insert.mp (hP_sub hpP) with rfl | hpX
              · exact absurd hpi hnoO
              · rcases Finset.mem_union.mp hpX with hpc | hpl
                · obtain ⟨h', _, rfl⟩ := Finset.mem_image.mp hpc
                  by_contra hneither; push Not at hneither
                  have h3 := unitCircle_line_inter_card_le_two (join (unitCircleMap h) (unitCircleMap (-(h + s0)))) {h, -(h + s0), h'}
                    (fun x hx => by
                      rcases Finset.mem_insert.mp hx with rfl | hx1
                      · exact incident_join_left hne_pt
                      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
                        · exact incident_join_right hne_pt
                        · rw [Finset.mem_singleton.mp hx2]; exact hpi)
                  have hc3 : ({h, -(h + s0), h'} : Finset (AddCircle (1 : ℝ))).card = 3 := by
                    rw [Finset.card_insert_of_notMem, Finset.card_pair (fun he => hneither.2 (by rw [he]))]
                    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                    exact ⟨hne_h, fun he => hneither.1 (by rw [he])⟩
                  omega
                · obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hpl
                  exfalso
                  have hne_s : lineZ0CircleMap s ≠ lineZ0CircleMap s0 := fun he => hqnP (he ▸ hpP)
                  have hL_eq : join (unitCircleMap h) (unitCircleMap (-(h + s0))) = lineZ0 :=
                    join_unique hne_s hpi hs0_inc |>.trans
                      (join_unique hne_s (lineZ0CircleMap_incident s) (lineZ0CircleMap_incident s0)).symm
                  exact unitCircleMap_not_lineZ0 h (hL_eq ▸ incident_join_left hne_pt)
            · rintro (rfl | rfl)
              · exact ⟨hhP, incident_join_left hne_pt⟩
              · exact ⟨hh2P, incident_join_right hne_pt⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(unitCircleMap h, unitCircleMap (-(h + s0))),
            Finset.mem_offDiag.mpr ⟨hhP, hh2P, hne_pt⟩, rfl⟩, ?_⟩
          rw [hlp, Finset.card_pair hne_pt]
        have hdisj : Disjoint T_ord NewOrd := by
          rw [Finset.disjoint_left]
          intro L hLT hLN
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hLT
          obtain ⟨h, hhG, heq⟩ := Finset.mem_image.mp hLN
          have hne0 := (Finset.mem_filter.mp hhG).2.1
          have hne_h : h ≠ -(h + s0) := fun he => hne0 (by
            have h1 := congrArg (· + (h + s0)) he; simpa [add_assoc] using h1)
          have hne_pt : unitCircleMap h ≠ unitCircleMap (-(h + s0)) := fun he => hne_h (unitCircleMap_injective he)
          have e1 := (incident_tangentLine_unitCircle_iff t h).mp (heq ▸ incident_join_left hne_pt)
          have e2 := (incident_tangentLine_unitCircle_iff t (-(h + s0))).mp (heq ▸ incident_join_right hne_pt)
          exact hne_h (e1.trans e2.symm)
        have hN_card : GoodC3b.card ≤ 2 * NewOrd.card := by
          rw [← Finset.filter_true_of_mem (fun h hh => Finset.mem_image_of_mem _ hh : ∀ h ∈ GoodC3b, _ ∈ NewOrd),
            ← Finset.sum_card_fiberwise_eq_card_filter GoodC3b NewOrd (fun h => join (unitCircleMap h) (unitCircleMap (-(h + s0))))]
          calc ∑ L ∈ NewOrd, (GoodC3b.filter (fun h => join (unitCircleMap h) (unitCircleMap (-(h + s0))) = L)).card
            _ ≤ ∑ _L ∈ NewOrd, 2 := Finset.sum_le_sum fun L _ =>
                unitCircle_line_inter_card_le_two L _ (fun h hh => by
                  obtain ⟨hhG, hL⟩ := Finset.mem_filter.mp hh
                  have hne0 := (Finset.mem_filter.mp hhG).2.1
                  have hne_h : h ≠ -(h + s0) := fun he => hne0 (by
                    have h1 := congrArg (· + (h + s0)) he; simpa [add_assoc] using h1)
                  exact hL ▸ incident_join_left (fun he => hne_h (unitCircleMap_injective he)))
            _ = 2 * NewOrd.card := by simp [mul_comm]
        exact close_from_disjoint_new_ord hT_sub hN_sub hdisj hP_le hT_ge (by omega)
    · -- X ⊆ P ⊆ insert originRP2 X -> Subcase C1 (P = X) or Subcase C2 (P = insert originRP2 X)!
      push Not at hmiss
      by_cases hoP : originRP2 ∈ P
      · -- Subcase C2: P = insert originRP2 X
        have hP_eq : P = insert originRP2 X := Finset.Subset.antisymm hP_sub
          (Finset.insert_subset hoP hmiss)
        have hP_card : P.card = 2 * m + 1 := by rw [hP_eq, Finset.card_insert_of_notMem ho_notX, hX_card]
        -- All m tangents survive because originRP2 lies on no tangent!
        have hAll_tan : T_ord.card = m := by
          have hT_eq : T_good = H := by
            ext t; simp only [T_good, Finset.mem_filter, and_iff_left_iff_imp]
            intro htH
            have hlp : linePoints P (tangentLine t) = {unitCircleMap t, lineZ0CircleMap (-(t + t))} := by
              rw [hP_eq, ← linePoints_boroczky_tangent hm_pos htH]
              ext q; simp only [linePoints, Finset.mem_filter, Finset.mem_insert]
              constructor
              · rintro ⟨rfl | hqX, hi⟩
                · exact absurd hi (not_incident_origin_tangentLine t)
                · exact ⟨hqX, hi⟩
              · rintro ⟨hqX, hi⟩; exact ⟨Or.inr hqX, hi⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(unitCircleMap t, lineZ0CircleMap (-(t + t))),
              Finset.mem_offDiag.mpr ⟨hmiss _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ htH)),
                hmiss _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (rootsSubgroup_neg hm_pos (rootsSubgroup_add hm_pos htH htH)))),
                unitCircleMap_ne_lineZ0CircleMap _ _⟩, rfl⟩, ?_⟩
            rw [hlp, Finset.card_pair (unitCircleMap_ne_lineZ0CircleMap _ _)]
          rw [Finset.card_image_of_injective _ tangentLine_injective, hT_eq, rootsSubgroup_card hm_pos]
        -- At least m - m / 2 diameters join originRP2 (lineZ0CircleMap s) are ordinary!
        let GoodC2 := H.filter (fun s => ∀ t ∈ H, t + t + s ≠ ((1 / 2 : ℝ) : AddCircle (1 : ℝ)))
        have hGoodC2_ge : m - m / 2 ≤ GoodC2.card := by
          have hsplit := Finset.card_filter_add_card_filter_not (s := H)
            (p := fun s => ∃ t ∈ H, t + t + s = ((1 / 2 : ℝ) : AddCircle (1 : ℝ)))
          have hnot : H.filter (fun s => ¬ ∃ t ∈ H, t + t + s = ((1 / 2 : ℝ) : AddCircle (1 : ℝ))) = GoodC2 := by
            ext s; simp only [GoodC2, Finset.mem_filter, not_exists, not_and]
          rw [hnot, rootsSubgroup_card hm_pos] at hsplit
          have hle := diameter_hits_card_le hm_pos
          dsimp only [H] at hsplit; omega
        let NewOrd := GoodC2.image (fun s => join originRP2 (lineZ0CircleMap s))
        have hN_sub : NewOrd ⊆ ordinaryLines P := by
          intro L hL
          obtain ⟨s, hsG, rfl⟩ := Finset.mem_image.mp hL
          obtain ⟨hsH, hnoC⟩ := Finset.mem_filter.mp hsG
          have hsP : lineZ0CircleMap s ∈ P := hmiss _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hsH))
          have hlp : linePoints P (join originRP2 (lineZ0CircleMap s)) = {originRP2, lineZ0CircleMap s} := by
            ext p; simp only [linePoints, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hpP, hpi⟩
              rcases Finset.mem_insert.mp (hP_sub hpP) with rfl | hpX
              · exact Or.inl rfl
              · rcases Finset.mem_union.mp hpX with hpc | hpl
                · obtain ⟨t, htH, rfl⟩ := Finset.mem_image.mp hpc
                  exact absurd ((incident_origin_lineZ0_unitCircle s t).mp hpi) (hnoC t htH)
                · obtain ⟨s', _, rfl⟩ := Finset.mem_image.mp hpl
                  right
                  by_contra hne
                  have hL_eq : join originRP2 (lineZ0CircleMap s) = lineZ0 :=
                    join_unique hne hpi (incident_join_right (originRP2_ne_lineZ0CircleMap s)) |>.trans
                      (join_unique hne (lineZ0CircleMap_incident s') (lineZ0CircleMap_incident s)).symm
                  exact originRP2_not_lineZ0 (hL_eq ▸ incident_join_left (originRP2_ne_lineZ0CircleMap s))
            · rintro (rfl | rfl)
              · exact ⟨hoP, incident_join_left (originRP2_ne_lineZ0CircleMap s)⟩
              · exact ⟨hsP, incident_join_right (originRP2_ne_lineZ0CircleMap s)⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(originRP2, lineZ0CircleMap s),
            Finset.mem_offDiag.mpr ⟨hoP, hsP, originRP2_ne_lineZ0CircleMap s⟩, rfl⟩, ?_⟩
          rw [hlp, Finset.card_pair (originRP2_ne_lineZ0CircleMap s)]
        have hdisj : Disjoint T_ord NewOrd := by
          rw [Finset.disjoint_left]
          intro L hLT hLN
          obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hLT
          obtain ⟨s, _, heq⟩ := Finset.mem_image.mp hLN
          exact not_incident_origin_tangentLine t (heq ▸ incident_join_left (originRP2_ne_lineZ0CircleMap s))
        have hinj : Set.InjOn (fun s => join originRP2 (lineZ0CircleMap s)) (GoodC2 : Set (AddCircle (1 : ℝ))) := by
          intro s1 _ s2 _ heq
          dsimp only at heq
          by_contra hne
          have hne_pt : lineZ0CircleMap s1 ≠ lineZ0CircleMap s2 := fun h => hne (lineZ0CircleMap_injective h)
          have hL_eq : join originRP2 (lineZ0CircleMap s1) = lineZ0 :=
            join_unique hne_pt (incident_join_right (originRP2_ne_lineZ0CircleMap s1))
              (heq ▸ incident_join_right (originRP2_ne_lineZ0CircleMap s2)) |>.trans
              (join_unique hne_pt (lineZ0CircleMap_incident s1) (lineZ0CircleMap_incident s2)).symm
          exact originRP2_not_lineZ0 (hL_eq ▸ incident_join_left (originRP2_ne_lineZ0CircleMap s1))
        have hN_card : NewOrd.card = GoodC2.card := Finset.card_image_of_injOn hinj
        have hunion : T_ord.card + NewOrd.card ≤ (ordinaryLines P).card := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact Finset.card_le_card (Finset.union_subset hT_sub hN_sub)
        omega
      · -- Subcase C1: P = X
        have hP_eq : P = X := Finset.Subset.antisymm
          (fun p hp => (Finset.mem_insert.mp (hP_sub hp)).resolve_left (fun h => hoP (h ▸ hp))) hmiss
        have hsd0 : (symmDiff P (boroczkySet m)).card ≤ 0 := by simp [hP_eq, X, symmDiff_self]
        have hT0 := surviving_tangents_card hm_pos hsd0
        have hle : T_ord.card ≤ (ordinaryLines P).card := Finset.card_le_card hT_sub
        rw [Finset.card_image_of_injective _ tangentLine_injective] at hle
        have hP_card : P.card = 2 * m := by rw [hP_eq, hX_card]
        dsimp only [T_good, H] at hle; omega

/-- Complete Case (ii) (irreducible conic plus a line) of the Dirac-Motzkin theorem. -/
theorem dirac_motzkin_conic_case (C : ℕ) :
    ∃ N_ii : ℕ, ∀ (P : Finset RP2) (Q : QuadForm) (l : RP2),
      N_ii ≤ P.card → IsIrredQuad Q →
      (P.filter (fun p => ¬ (vanishesQuad Q p ∨ incident p l))).card ≤ C →
      (P.filter (fun p => vanishesQuad Q p)).card ≤
        (P.filter (fun p => ¬ vanishesQuad Q p)).card + C →
      (P.filter (fun p => ¬ vanishesQuad Q p)).card ≤
        (P.filter (fun p => vanishesQuad Q p)).card + C →
      P.card ≤ 2 * (ordinaryLines P).card := by
  obtain ⟨K1, N1, hstruct⟩ := conic_line_near_X2m C
  refine ⟨N1, fun P Q l hcard hQ hoff hbal1 hbal2 => ?_⟩
  by_cases hord : (ordinaryLines P).card ≤ P.card
  · obtain ⟨g, m, hm56, hmK, hsd⟩ := hstruct P Q l hcard hQ hord hoff hbal1 hbal2
    have hmain := dirac_motzkin_near_X2m hm56 hmK hsd
    rw [Finset.card_image_of_injective _ (actRP2_injective g), ordinaryLines_actRP2 g P] at hmain
    exact hmain
  · omega

end Conjectures.Goldbach.GreenTao2013
