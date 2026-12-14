import Mathlib
import Conjectures.Erdos.TuzaFourDegenerateHighEdges.Basic

namespace TuzaFourDegenerateAux

open Finset

section ShortForestCases

variable {V : Type} [DecidableEq V]

/-- Helper: Case A of `short_forest_matching_cover`, when `(high E).card = 3`. -/
lemma short_forest_case3 {E : Finset (Finset V)} (h : ShortForestHyp E) (hH3 : (high E).card = 3) :
    ∃ (M : Finset (Finset V)) (C : Finset V),
      M.Nonempty ∧ M ⊆ E ∧ C ⊆ supp E ∧ C.card ≤ M.card ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
      (∀ e ∈ E \ M, (e ∩ C).Nonempty) := by
  have hEHH_G : IsGraph (EHH E) := fun e he => h.isGraph e (mem_filter.mp he).1
  have hEHH_supp : supp (EHH E) ⊆ high E := fun x hx => by
    obtain ⟨e, he, hxe⟩ := mem_supp_iff.mp hx
    exact (mem_filter.mp he).2 hxe
  have hF_G : IsGraph (Fgraph E) := Fgraph_isGraph h
  have hF_supp : supp (Fgraph E) ⊆ high E := Fgraph_supp_subset h
  obtain ⟨a, b, c, hab, hac, hbc, hHeq⟩ := Finset.card_eq_three.mp hH3
  have haH : a ∈ high E := by rw [hHeq]; simp
  have hbH : b ∈ high E := by rw [hHeq]; simp
  have hcH : c ∈ high E := by rw [hHeq]; simp
  have hdegF_pos : ∀ x ∈ high E, 1 ≤ deg (Fgraph E) x := by
    intro x hx
    have h3 : 3 ≤ deg E x := (mem_filter.mp hx).2
    have hsp := deg_split_high h hx
    have hle : deg (EHH E) x + 1 ≤ (high E).card := deg_le_pred_card_of_subset hEHH_G hEHH_supp hx
    omega
  have hFcard : (Fgraph E).card = 2 := by
    have hle : (Fgraph E).card + 1 ≤ (high E).card :=
      card_le_pred_of_forest hF_G hF_supp ⟨a, haH⟩ (Fgraph_forest h)
    have hsum := sum_deg_superset hF_G hF_supp
    have hge : 3 ≤ ∑ x ∈ high E, deg (Fgraph E) x := by
      have := Finset.sum_le_sum (fun x hx => hdegF_pos x hx)
      simpa [hH3] using this
    omega
  -- Pick a leaf u of Fgraph E (deg F u = 1), its neighbor v, and the third vertex w
  obtain ⟨u, huS, hdegu1⟩ := Fgraph_forest h (Fgraph E) Subset.rfl (Finset.card_pos.mp (by omega))
  have huH : u ∈ high E := hF_supp huS
  have hnu_card : (nbrs (Fgraph E) u).card = 1 := by rw [← deg_eq_card_nbrs hF_G, hdegu1]
  obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hnu_card
  have hv_nu : v ∈ nbrs (Fgraph E) u := by rw [hv_eq]; simp
  obtain ⟨hvu, huvF⟩ := (mem_nbrs_iff hF_G).mp hv_nu
  have hvH : v ∈ high E := hF_supp (mem_supp_iff.mpr ⟨{u, v}, huvF, by simp⟩)
  have hrem_card : (((high E).erase u).erase v).card = 1 := by
    rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hvu, hvH⟩), Finset.card_erase_of_mem huH, hH3]
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hrem_card
  have hw_mem : w ∈ ((high E).erase u).erase v := by rw [hw_eq]; simp
  have hwv : w ≠ v := (mem_erase.mp hw_mem).1
  have hwu : w ≠ u := (mem_erase.mp (mem_erase.mp hw_mem).2).1
  have hwH : w ∈ high E := (mem_erase.mp (mem_erase.mp hw_mem).2).2
  have hH_uvw : high E = {u, v, w} := by
    ext x; simp only [mem_insert, mem_singleton]
    constructor
    · intro hx
      by_cases hxu : x = u
      · exact Or.inl hxu
      · by_cases hxv : x = v
        · exact Or.inr (Or.inl hxv)
        · have : x ∈ ((high E).erase u).erase v := mem_erase.mpr ⟨hxv, mem_erase.mpr ⟨hxu, hx⟩⟩
          rw [hw_eq, mem_singleton] at this
          exact Or.inr (Or.inr this)
    · rintro (rfl | rfl | rfl) <;> assumption
  have hFeq : Fgraph E = {{u, v}, {v, w}} := by
    -- The other edge of Fgraph E must contain w (since deg F w ≥ 1) and cannot contain u (deg F u = 1)
    have hdw := hdegF_pos w hwH
    obtain ⟨f, hfF, hwf⟩ := mem_supp_iff.mp (deg_pos_iff_mem_supp.mp (by omega : 0 < deg (Fgraph E) w))
    obtain ⟨z, hzw, rfl⟩ := other_of_mem_edge (hF_G f hfF) hwf
    have hzH : z ∈ high E := hF_supp (mem_supp_iff.mpr ⟨{w, z}, hfF, by simp⟩)
    have hzu : z ≠ u := by
      intro h'; subst h'
      have hw_nu : w ∈ nbrs (Fgraph E) z := (mem_nbrs_iff hF_G).mpr ⟨hzw.symm, by rwa [pair_comm]⟩
      rw [hv_eq, mem_singleton] at hw_nu
      exact hwv hw_nu
    have hzv : z = v := by
      rw [hH_uvw] at hzH; simp only [mem_insert, mem_singleton] at hzH
      rcases hzH with rfl | rfl | rfl
      · exact False.elim (hzu rfl)
      · rfl
      · exact False.elim (hzw rfl)
    rw [hzv] at hfF
    have hvwF : {v, w} ∈ Fgraph E := by rwa [pair_comm]
    have hne : ({u, v} : Finset V) ≠ {v, w} := fun h' => by
      have : u ∈ ({v, w} : Finset V) := by rw [← h']; simp
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> [exact hvu rfl; exact hwu rfl]
    refine (Finset.eq_of_subset_of_card_le ?_ (by rw [hFcard, Finset.card_pair hne])).symm
    intro e he; simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl <;> assumption
  have hne_uv_vw : ({u, v} : Finset V) ≠ {v, w} := fun h' => by
    have : u ∈ ({v, w} : Finset V) := by rw [← h']; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl <;> [exact hvu rfl; exact hwu rfl]
  let pick : Finset V → V := fun p => if p = {u, v} then u else w
  have hpick_mem : ∀ p ∈ Fshort E, pick p ∈ p := by
    intro p hp
    have hpF : p ∈ Fgraph E := mem_union_left _ hp
    rw [hFeq] at hpF; simp only [mem_insert, mem_singleton] at hpF
    rcases hpF with rfl | rfl
    · simp [pick]
    · simp [pick, hne_uv_vw.symm]
  have hpick_inj : ∀ p₁ ∈ Fshort E, ∀ p₂ ∈ Fshort E, pick p₁ = pick p₂ → p₁ = p₂ := by
    intro p₁ h1 p₂ h2 heq
    have h1F : p₁ ∈ Fgraph E := mem_union_left _ h1
    have h2F : p₂ ∈ Fgraph E := mem_union_left _ h2
    rw [hFeq] at h1F h2F; simp only [mem_insert, mem_singleton] at h1F h2F
    rcases h1F with rfl | rfl <;> rcases h2F with rfl | rfl
    · rfl
    · simp [pick, hne_uv_vw.symm] at heq; exact False.elim (hwu heq.symm)
    · simp [pick, hne_uv_vw.symm] at heq; exact False.elim (hwu heq)
    · rfl
  by_cases huvS : {u, v} ∈ Fshort E
  · refine build_cover_erase h pick hpick_mem hpick_inj ∅ (empty_subset _) (by simp) (by simp [supp])
      u huH ?_ (by omega) (by omega)
    intro p hpF hup
    rw [hFeq] at hpF; simp only [mem_insert, mem_singleton] at hpF
    rcases hpF with rfl | rfl
    · exact ⟨huvS, by simp [pick]⟩
    · simp only [mem_insert, mem_singleton] at hup
      rcases hup with rfl | rfl <;> [exact False.elim (hvu rfl); exact False.elim (hwu rfl)]
  · by_cases hvwS : {v, w} ∈ Fshort E
    · refine build_cover_erase h pick hpick_mem hpick_inj ∅ (empty_subset _) (by simp) (by simp [supp])
        w hwH ?_ (by omega) (by omega)
      intro p hpF hwp
      rw [hFeq] at hpF; simp only [mem_insert, mem_singleton] at hpF
      rcases hpF with rfl | rfl
      · simp only [mem_insert, mem_singleton] at hwp
        rcases hwp with rfl | rfl <;> [exact False.elim (hwu rfl); exact False.elim (hwv rfl)]
      · exact ⟨hvwS, by simp [pick, hne_uv_vw.symm]⟩
    · -- Both edges are in Flong, so Fshort = ∅ and EHH is nonempty (deg EHH u ≥ 2)!
      have hFs_empty : Fshort E = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        have hpF : p ∈ Fgraph E := mem_union_left _ hp
        rw [hFeq] at hpF; simp only [mem_insert, mem_singleton] at hpF
        rcases hpF with rfl | rfl <;> contradiction
      have hdegEHH_u : 2 ≤ deg (EHH E) u := by
        have h3 : 3 ≤ deg E u := (mem_filter.mp huH).2
        have hsp := deg_split_high h huH
        omega
      obtain ⟨e, heEHH, _⟩ := mem_supp_iff.mp (deg_pos_iff_mem_supp.mp (by omega : 0 < deg (EHH E) u))
      refine build_cover_full h pick hpick_mem hpick_inj {e} (singleton_subset_iff.mpr heEHH)
        (by intro x hx y hy hxy; simp at hx hy; subst hx; subst hy; exact False.elim (hxy rfl))
        (by intro p hp; rw [hFs_empty] at hp; exact False.elim (notMem_empty _ hp))
        (by simp [hFcard, hH3]) (by simp [hFcard])

/-- Helper: Subcase 4.3 of `short_forest_matching_cover`: `(high E).card = 4` and `(Fgraph E).card = 3`. -/
lemma short_forest_case4_F3 {E : Finset (Finset V)} (h : ShortForestHyp E)
    (hH4 : (high E).card = 4) (hF3 : (Fgraph E).card = 3) :
    ∃ (M : Finset (Finset V)) (C : Finset V),
      M.Nonempty ∧ M ⊆ E ∧ C ⊆ supp E ∧ C.card ≤ M.card ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
      (∀ e ∈ E \ M, (e ∩ C).Nonempty) := by
  have hEHH_G : IsGraph (EHH E) := fun e he => h.isGraph e (mem_filter.mp he).1
  have hF_G : IsGraph (Fgraph E) := Fgraph_isGraph h
  have hF_supp : supp (Fgraph E) ⊆ high E := Fgraph_supp_subset h
  -- Every vertex of H has deg F ≥ 1 (else 3 edges on ≤ 3 vertices contradicts forest)
  have hdegF_pos : ∀ x ∈ high E, 1 ≤ deg (Fgraph E) x := by
    intro x hx
    by_contra h0
    have hdeg0 : deg (Fgraph E) x = 0 := by omega
    have hsupp' : supp (Fgraph E) ⊆ (high E).erase x := by
      intro y hy
      refine mem_erase.mpr ⟨?_, hF_supp hy⟩
      intro hyx; subst hyx
      have := deg_pos_iff_mem_supp.mpr hy; omega
    have hne' : ((high E).erase x).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx, hH4]; omega)
    have hle := card_le_pred_of_forest hF_G hsupp' hne' (Fgraph_forest h)
    rw [Finset.card_erase_of_mem hx, hH4, hF3] at hle; omega
  by_cases hstar : ∃ r ∈ high E, deg (Fgraph E) r = 3
  · -- Star centered at r with leaves a, b, c
    obtain ⟨r, hrH, hdegr⟩ := hstar
    have hsub_r : nbrs (Fgraph E) r ⊆ (high E).erase r := by
      intro w hw
      obtain ⟨hwr, he⟩ := (mem_nbrs_iff hF_G).mp hw
      exact mem_erase.mpr ⟨hwr, hF_supp (mem_supp_iff.mpr ⟨{r, w}, he, by simp⟩)⟩
    have hnr_eq : nbrs (Fgraph E) r = (high E).erase r :=
      Finset.eq_of_subset_of_card_le hsub_r (by
        rw [Finset.card_erase_of_mem hrH, hH4, ← deg_eq_card_nbrs hF_G, hdegr])
    have hF_all_r : ∀ p ∈ Fgraph E, r ∈ p := by
      have hfl_eq : (Fgraph E).filter (fun p => r ∈ p) = Fgraph E :=
        Finset.eq_of_subset_of_card_le (filter_subset _ _) (by rw [← deg, hdegr, hF3])
      intro p hp; rw [← hfl_eq] at hp; exact (mem_filter.mp hp).2
    have hleaf_card : ((high E).erase r).card = 3 := by rw [Finset.card_erase_of_mem hrH, hH4]
    obtain ⟨a, b, c, hab, hac, hbc, hleaves⟩ := Finset.card_eq_three.mp hleaf_card
    have ha_l : a ∈ (high E).erase r := by rw [hleaves]; simp
    have hb_l : b ∈ (high E).erase r := by rw [hleaves]; simp
    have hc_l : c ∈ (high E).erase r := by rw [hleaves]; simp
    obtain ⟨har, haH⟩ := mem_erase.mp ha_l
    obtain ⟨hbr, hbH⟩ := mem_erase.mp hb_l
    obtain ⟨hcr, hcH⟩ := mem_erase.mp hc_l
    have hF_star : Fgraph E = {{r, a}, {r, b}, {r, c}} := by
      ext p; simp only [mem_insert, mem_singleton]
      constructor
      · intro hp
        obtain ⟨w, hwr, rfl⟩ := other_of_mem_edge (hF_G p hp) (hF_all_r p hp)
        have hw_l : w ∈ (high E).erase r := mem_erase.mpr ⟨hwr, hF_supp (mem_supp_iff.mpr ⟨{r, w}, hp, by simp⟩)⟩
        rw [hleaves] at hw_l; simp only [mem_insert, mem_singleton] at hw_l
        rcases hw_l with rfl | rfl | rfl <;> tauto
      · rintro (rfl | rfl | rfl)
        · exact ((mem_nbrs_iff hF_G).mp (by rw [hnr_eq]; exact ha_l)).2
        · exact ((mem_nbrs_iff hF_G).mp (by rw [hnr_eq]; exact hb_l)).2
        · exact ((mem_nbrs_iff hF_G).mp (by rw [hnr_eq]; exact hc_l)).2
    let pk : Finset V → V := fun p =>
      if p = {r, a} then a else if p = {r, b} then b else c
    have hne_ab : ({r, a} : Finset V) ≠ {r, b} := fun h' => by
      have : a ∈ ({r, b} : Finset V) := by rw [← h']; simp
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> [exact har rfl; exact hab rfl]
    have hne_ac : ({r, a} : Finset V) ≠ {r, c} := fun h' => by
      have : a ∈ ({r, c} : Finset V) := by rw [← h']; simp
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> [exact har rfl; exact hac rfl]
    have hne_bc : ({r, b} : Finset V) ≠ {r, c} := fun h' => by
      have : b ∈ ({r, c} : Finset V) := by rw [← h']; simp
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> [exact hbr rfl; exact hbc rfl]
    have hpk_mem : ∀ p ∈ Fshort E, pk p ∈ p := by
      intro p hp; have hpF : p ∈ Fgraph E := mem_union_left _ hp
      rw [hF_star] at hpF; simp only [mem_insert, mem_singleton] at hpF
      rcases hpF with rfl | rfl | rfl <;> simp [pk, hne_ab.symm, hne_ac.symm, hne_bc.symm]
    have hpk_inj : ∀ p₁ ∈ Fshort E, ∀ p₂ ∈ Fshort E, pk p₁ = pk p₂ → p₁ = p₂ := by
      intro p₁ h1 p₂ h2 heq
      have h1F : p₁ ∈ Fgraph E := mem_union_left _ h1
      have h2F : p₂ ∈ Fgraph E := mem_union_left _ h2
      rw [hF_star] at h1F h2F; simp only [mem_insert, mem_singleton] at h1F h2F
      rcases h1F with rfl | rfl | rfl <;> rcases h2F with rfl | rfl | rfl
      all_goals simp [pk, hne_ab.symm, hne_ac.symm, hne_bc.symm] at heq
      all_goals first | rfl | exact False.elim (hab heq) | exact False.elim (hab heq.symm) | exact False.elim (hac heq) | exact False.elim (hac heq.symm) | exact False.elim (hbc heq) | exact False.elim (hbc heq.symm)
    by_cases hFs_ne : (Fshort E).Nonempty
    · obtain ⟨p0, hp0⟩ := hFs_ne
      have hp0F : p0 ∈ Fgraph E := mem_union_left _ hp0
      rw [hF_star] at hp0F; simp only [mem_insert, mem_singleton] at hp0F
      rcases hp0F with rfl | rfl | rfl
      · refine build_cover_erase h pk hpk_mem hpk_inj ∅ (empty_subset _) (by simp) (by simp [supp])
          a haH ?_ (by rw [hH4, hF3]; simp) (by rw [hF3]; omega)
        intro p hpF hap; rw [hF_star] at hpF; simp only [mem_insert, mem_singleton] at hpF
        rcases hpF with rfl | rfl | rfl
        · exact ⟨hp0, by simp [pk]⟩
        · simp only [mem_insert, mem_singleton] at hap
          rcases hap with rfl | rfl <;> [exact False.elim (har rfl); exact False.elim (hab rfl)]
        · simp only [mem_insert, mem_singleton] at hap
          rcases hap with rfl | rfl <;> [exact False.elim (har rfl); exact False.elim (hac rfl)]
      · refine build_cover_erase h pk hpk_mem hpk_inj ∅ (empty_subset _) (by simp) (by simp [supp])
          b hbH ?_ (by rw [hH4, hF3]; simp) (by rw [hF3]; omega)
        intro p hpF hbp; rw [hF_star] at hpF; simp only [mem_insert, mem_singleton] at hpF
        rcases hpF with rfl | rfl | rfl
        · simp only [mem_insert, mem_singleton] at hbp
          rcases hbp with rfl | rfl <;> [exact False.elim (hbr rfl); exact False.elim (hab rfl)]
        · exact ⟨hp0, by simp [pk, hne_ab.symm]⟩
        · simp only [mem_insert, mem_singleton] at hbp
          rcases hbp with rfl | rfl <;> [exact False.elim (hbr rfl); exact False.elim (hbc rfl)]
      · refine build_cover_erase h pk hpk_mem hpk_inj ∅ (empty_subset _) (by simp) (by simp [supp])
          c hcH ?_ (by rw [hH4, hF3]; simp) (by rw [hF3]; omega)
        intro p hpF hcp; rw [hF_star] at hpF; simp only [mem_insert, mem_singleton] at hpF
        rcases hpF with rfl | rfl | rfl
        · simp only [mem_insert, mem_singleton] at hcp
          rcases hcp with rfl | rfl <;> [exact False.elim (hcr rfl); exact False.elim (hac rfl)]
        · simp only [mem_insert, mem_singleton] at hcp
          rcases hcp with rfl | rfl <;> [exact False.elim (hcr rfl); exact False.elim (hbc rfl)]
        · exact ⟨hp0, by simp [pk, hne_ac.symm, hne_bc.symm]⟩
    · -- All 3 edges in Flong (Fshort = ∅), deg F a = 1 ⇒ deg EHH a ≥ 2 ⇒ EHH nonempty!
      rw [Finset.not_nonempty_iff_eq_empty] at hFs_ne
      have hdegFa : deg (Fgraph E) a = 1 := by
        have hfl : (Fgraph E).filter (fun p => a ∈ p) = {{r, a}} := by
          ext p; rw [hF_star]; simp only [mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hap⟩
            · rfl
            · simp only [mem_insert, mem_singleton] at hap
              rcases hap with rfl | rfl <;> [exact False.elim (har rfl); exact False.elim (hab rfl)]
            · simp only [mem_insert, mem_singleton] at hap
              rcases hap with rfl | rfl <;> [exact False.elim (har rfl); exact False.elim (hac rfl)]
          · rintro rfl; exact ⟨Or.inl rfl, by simp⟩
        unfold deg; rw [hfl, card_singleton]
      have hdegEHH_a : 2 ≤ deg (EHH E) a := by
        have := (mem_filter.mp haH).2; have := deg_split_high h haH; omega
      obtain ⟨e, heEHH, _⟩ := mem_supp_iff.mp (deg_pos_iff_mem_supp.mp (by omega : 0 < deg (EHH E) a))
      refine build_cover_full h pk hpk_mem hpk_inj {e} (singleton_subset_iff.mpr heEHH)
        (by intro x hx y hy hxy; simp at hx hy; subst hx; subst hy; exact False.elim (hxy rfl))
        (by intro p hp; rw [hFs_ne] at hp; exact False.elim (notMem_empty _ hp))
        (by rw [hH4, hF3]; simp) (by rw [hF3]; omega)
  · -- Path on 4 vertices: no vertex has deg F = 3, so every vertex has deg F ∈ {1, 2}!
    push Not at hstar
    have hdegF_le2 : ∀ x ∈ high E, deg (Fgraph E) x ≤ 2 := by
      intro x hx
      have hle := deg_le_pred_card_of_subset hF_G hF_supp hx
      have hne3 := hstar x hx
      omega
    -- Start from a leaf a of F (deg F a = 1)
    obtain ⟨a, haS, hdegFa⟩ := Fgraph_forest h (Fgraph E) Subset.rfl (Finset.card_pos.mp (by omega))
    have haH : a ∈ high E := hF_supp haS
    have hna_card : (nbrs (Fgraph E) a).card = 1 := by rw [← deg_eq_card_nbrs hF_G, hdegFa]
    obtain ⟨b, hna_eq⟩ := Finset.card_eq_one.mp hna_card
    obtain ⟨hba, habF⟩ := (mem_nbrs_iff hF_G).mp (by rw [hna_eq]; simp : b ∈ nbrs (Fgraph E) a)
    have hbH : b ∈ high E := hF_supp (mem_supp_iff.mpr ⟨{a, b}, habF, by simp⟩)
    -- Now F' := (Fgraph E).erase {a, b} is a forest of size 2 on H \ {a} = {b, c, d}, so b has a neighbor c ≠ a in F'
    -- Wait: even simpler! Every vertex in {b, c, d} has deg F ≥ 1 and deg F ≤ 2, sum of deg F = 6,
    -- deg F a = 1, so sum over {b, c, d} is 5 ⇒ two have deg 2 and one has deg 1!
    -- Could deg F b = 1? If deg F b = 1, then {a, b} is a connected component, so F' has 2 edges on {c, d} (2 vertices), impossible!
    have hdegFb : deg (Fgraph E) b = 2 := by
      have hle := hdegF_le2 b hbH
      have hge := hdegF_pos b hbH
      by_contra hne2
      have hdegFb1 : deg (Fgraph E) b = 1 := by omega
      let F' := (Fgraph E).erase {a, b}
      have hF'card : F'.card = 2 := by rw [Finset.card_erase_of_mem habF, hF3]
      have hF'supp : supp F' ⊆ ((high E).erase a).erase b := by
        intro w hw
        obtain ⟨g, hg', hwg⟩ := mem_supp_iff.mp hw
        have hgF : g ∈ Fgraph E := mem_of_mem_erase hg'
        have hgab : g ≠ {a, b} := ne_of_mem_erase hg'
        have hwH : w ∈ high E := hF_supp (mem_supp_iff.mpr ⟨g, hgF, hwg⟩)
        have hwa : w ≠ a := by
          intro h'; subst h'
          have hfl : (Fgraph E).filter (fun e => w ∈ e) = {{w, b}} :=
            (Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨habF, by simp⟩))
              (by rw [card_singleton, ← deg, hdegFa])).symm
          have : g ∈ (Fgraph E).filter (fun e => w ∈ e) := mem_filter.mpr ⟨hgF, hwg⟩
          rw [hfl, mem_singleton] at this; exact hgab this
        have hwb : w ≠ b := by
          intro h'; subst h'
          have hfl : (Fgraph E).filter (fun e => w ∈ e) = {{a, w}} :=
            (Finset.eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨habF, by simp⟩))
              (by rw [card_singleton, ← deg, hdegFb1])).symm
          have : g ∈ (Fgraph E).filter (fun e => w ∈ e) := mem_filter.mpr ⟨hgF, hwg⟩
          rw [hfl, mem_singleton] at this; exact hgab this
        exact mem_erase.mpr ⟨hwb, mem_erase.mpr ⟨hwa, hwH⟩⟩
      have hne' : (((high E).erase a).erase b).Nonempty :=
        Finset.card_pos.mp (by rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hba, hbH⟩), Finset.card_erase_of_mem haH, hH4]; omega)
      have hle' := card_le_pred_of_forest (fun g hg => hF_G g (mem_of_mem_erase hg)) hF'supp hne'
        (fun D hD hDne => Fgraph_forest h D (hD.trans (erase_subset _ _)) hDne)
      rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hba, hbH⟩), Finset.card_erase_of_mem haH, hH4, hF'card] at hle'
      omega
    have hnb_card : (nbrs (Fgraph E) b).card = 2 := by rw [← deg_eq_card_nbrs hF_G, hdegFb]
    have ha_nb : a ∈ nbrs (Fgraph E) b := (mem_nbrs_iff hF_G).mpr ⟨hba.symm, by rwa [pair_comm]⟩
    obtain ⟨c, hca, hnb_eq⟩ := other_of_mem_edge hnb_card ha_nb
    have hc_nb : c ∈ nbrs (Fgraph E) b := by rw [hnb_eq]; simp
    obtain ⟨hcb, hbcF⟩ := (mem_nbrs_iff hF_G).mp hc_nb
    have hcH : c ∈ high E := hF_supp (mem_supp_iff.mpr ⟨{b, c}, hbcF, by simp⟩)
    -- Fourth vertex d
    have hd_card : ((((high E).erase a).erase b).erase c).card = 1 := by
      rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hcb, mem_erase.mpr ⟨hca, hcH⟩⟩),
          Finset.card_erase_of_mem (mem_erase.mpr ⟨hba, hbH⟩),
          Finset.card_erase_of_mem haH, hH4]
    obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hd_card
    have hd_m : d ∈ (((high E).erase a).erase b).erase c := by rw [hd_eq]; simp
    have hdc : d ≠ c := (mem_erase.mp hd_m).1
    have hdb : d ≠ b := (mem_erase.mp (mem_erase.mp hd_m).2).1
    have hda : d ≠ a := (mem_erase.mp (mem_erase.mp (mem_erase.mp hd_m).2).2).1
    have hdH : d ∈ high E := (mem_erase.mp (mem_erase.mp (mem_erase.mp hd_m).2).2).2
    have hHeq : high E = {a, b, c, d} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> assumption
      · rw [hH4, Finset.card_insert_of_notMem (by simp [hba.symm, hca.symm, hda.symm]),
            Finset.card_insert_of_notMem (by simp [hcb.symm, hdb.symm]), Finset.card_pair hdc.symm]
    -- The third edge of F must contain d (since deg F d ≥ 1), and its other vertex cannot be a or b!
    have hcdF : {c, d} ∈ Fgraph E := by
      have hdd := hdegF_pos d hdH
      obtain ⟨g, hgF, hdg⟩ := mem_supp_iff.mp (deg_pos_iff_mem_supp.mp (by omega : 0 < deg (Fgraph E) d))
      obtain ⟨z, hzd, rfl⟩ := other_of_mem_edge (hF_G g hgF) hdg
      have hzH : z ∈ high E := hF_supp (mem_supp_iff.mpr ⟨{d, z}, hgF, by simp⟩)
      have hza : z ≠ a := by
        intro h'; subst h'
        have hd_na : d ∈ nbrs (Fgraph E) z := (mem_nbrs_iff hF_G).mpr ⟨hzd.symm, by rwa [pair_comm]⟩
        rw [hna_eq, mem_singleton] at hd_na; exact hdb hd_na
      have hzb : z ≠ b := by
        intro h'; subst h'
        have hd_nb : d ∈ nbrs (Fgraph E) z := (mem_nbrs_iff hF_G).mpr ⟨hzd.symm, by rwa [pair_comm]⟩
        rw [hnb_eq] at hd_nb; simp only [mem_insert, mem_singleton] at hd_nb
        rcases hd_nb with rfl | rfl <;> [exact hda rfl; exact hdc rfl]
      have hzc : z = c := by
        rw [hHeq] at hzH; simp only [mem_insert, mem_singleton] at hzH
        rcases hzH with rfl | rfl | rfl | rfl
        · exact False.elim (hza rfl)
        · exact False.elim (hzb rfl)
        · rfl
        · exact False.elim (hzd rfl)
      subst hzc; rwa [pair_comm]
    have hne_ab_bc : ({a, b} : Finset V) ≠ {b, c} := fun h' => by
      have : a ∈ ({b, c} : Finset V) := by rw [← h']; simp
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> [exact hba rfl; exact hca rfl]
    have hne_ab_cd : ({a, b} : Finset V) ≠ {c, d} := fun h' => by
      have : a ∈ ({c, d} : Finset V) := by rw [← h']; simp
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> [exact hca rfl; exact hda rfl]
    have hne_bc_cd : ({b, c} : Finset V) ≠ {c, d} := fun h' => by
      have : b ∈ ({c, d} : Finset V) := by rw [← h']; simp
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> [exact hcb rfl; exact hdb rfl]
    have hF_path : Fgraph E = {{a, b}, {b, c}, {c, d}} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro p hp; simp only [mem_insert, mem_singleton] at hp
        rcases hp with rfl | rfl | rfl <;> assumption
      · rw [hF3, Finset.card_insert_of_notMem (by simp [hne_ab_bc, hne_ab_cd]), Finset.card_pair hne_bc_cd]
    by_cases habS : {a, b} ∈ Fshort E
    · -- Pick {a, b} ↦ a, {b, c} ↦ c, {c, d} ↦ d; C = H.erase a!
      let pk : Finset V → V := fun p => if p = {a, b} then a else if p = {b, c} then c else d
      refine build_cover_erase h pk ?_ ?_ ∅ (empty_subset _) (by simp) (by simp [supp])
        a haH ?_ (by rw [hH4, hF3]; simp) (by rw [hF3]; omega)
      · intro p hp; have hpF : p ∈ Fgraph E := mem_union_left _ hp
        rw [hF_path] at hpF; simp only [mem_insert, mem_singleton] at hpF
        rcases hpF with rfl | rfl | rfl <;> simp [pk, hne_ab_bc.symm, hne_ab_cd.symm, hne_bc_cd.symm]
      · intro p₁ h1 p₂ h2 heq
        have h1F : p₁ ∈ Fgraph E := mem_union_left _ h1
        have h2F : p₂ ∈ Fgraph E := mem_union_left _ h2
        rw [hF_path] at h1F h2F; simp only [mem_insert, mem_singleton] at h1F h2F
        rcases h1F with rfl | rfl | rfl <;> rcases h2F with rfl | rfl | rfl
        all_goals simp [pk, hne_ab_bc.symm, hne_ab_cd.symm, hne_bc_cd.symm] at heq
        all_goals first | rfl | exact False.elim (hca heq.symm) | exact False.elim (hca heq) | exact False.elim (hda heq.symm) | exact False.elim (hda heq) | exact False.elim (hdc heq.symm) | exact False.elim (hdc heq)
      · intro p hpF hap; rw [hF_path] at hpF; simp only [mem_insert, mem_singleton] at hpF
        rcases hpF with rfl | rfl | rfl
        · exact ⟨habS, by simp [pk]⟩
        · simp only [mem_insert, mem_singleton] at hap
          rcases hap with rfl | rfl <;> [exact False.elim (hba rfl); exact False.elim (hca rfl)]
        · simp only [mem_insert, mem_singleton] at hap
          rcases hap with rfl | rfl <;> [exact False.elim (hca rfl); exact False.elim (hda rfl)]
    · by_cases hcdS : {c, d} ∈ Fshort E
      · -- Pick {a, b} ↦ a, {b, c} ↦ b, {c, d} ↦ d; C = H.erase d!
        let pk : Finset V → V := fun p => if p = {a, b} then a else if p = {b, c} then b else d
        refine build_cover_erase h pk ?_ ?_ ∅ (empty_subset _) (by simp) (by simp [supp])
          d hdH ?_ (by rw [hH4, hF3]; simp) (by rw [hF3]; omega)
        · intro p hp; have hpF : p ∈ Fgraph E := mem_union_left _ hp
          rw [hF_path] at hpF; simp only [mem_insert, mem_singleton] at hpF
          rcases hpF with rfl | rfl | rfl <;> simp [pk, hne_ab_bc.symm, hne_ab_cd.symm, hne_bc_cd.symm]
        · intro p₁ h1 p₂ h2 heq
          have h1F : p₁ ∈ Fgraph E := mem_union_left _ h1
          have h2F : p₂ ∈ Fgraph E := mem_union_left _ h2
          rw [hF_path] at h1F h2F; simp only [mem_insert, mem_singleton] at h1F h2F
          rcases h1F with rfl | rfl | rfl <;> rcases h2F with rfl | rfl | rfl
          all_goals simp [pk, hne_ab_bc.symm, hne_ab_cd.symm, hne_bc_cd.symm] at heq
          all_goals first | rfl | exact False.elim (hba heq.symm) | exact False.elim (hba heq) | exact False.elim (hda heq.symm) | exact False.elim (hda heq) | exact False.elim (hdb heq.symm) | exact False.elim (hdb heq)
        · intro p hpF hdp; rw [hF_path] at hpF; simp only [mem_insert, mem_singleton] at hpF
          rcases hpF with rfl | rfl | rfl
          · simp only [mem_insert, mem_singleton] at hdp
            rcases hdp with rfl | rfl <;> [exact False.elim (hda rfl); exact False.elim (hdb rfl)]
          · simp only [mem_insert, mem_singleton] at hdp
            rcases hdp with rfl | rfl <;> [exact False.elim (hdb rfl); exact False.elim (hdc rfl)]
          · exact ⟨hcdS, by simp [pk, hne_ab_cd.symm, hne_bc_cd.symm]⟩
      · -- Both {a, b} and {c, d} are in Flong, so Fshort ⊆ {{b, c}}!
        -- Pick {b, c} ↦ c, leaving {a, b, d} all free. Since deg EHH a ≥ 2, a has a neighbor w ∈ {b, d}!
        have hFs_sub : Fshort E ⊆ {{b, c}} := by
          intro p hp
          have hpF : p ∈ Fgraph E := mem_union_left _ hp
          rw [hF_path] at hpF; simp only [mem_insert, mem_singleton] at hpF
          rcases hpF with rfl | rfl | rfl
          · exact False.elim (habS hp)
          · simp
          · exact False.elim (hcdS hp)
        have hdegEHH_a : 2 ≤ deg (EHH E) a := by
          have := (mem_filter.mp haH).2; have := deg_split_high h haH; omega
        have hex_w : {a, b} ∈ EHH E ∨ {a, d} ∈ EHH E := by
          rw [deg_eq_card_nbrs hEHH_G] at hdegEHH_a
          have hsub : nbrs (EHH E) a ⊆ {b, c, d} := by
            intro w hw
            obtain ⟨hwa, he⟩ := (mem_nbrs_iff hEHH_G).mp hw
            have hwH : w ∈ high E := (mem_filter.mp he).2 (by simp)
            rw [hHeq] at hwH; simp only [mem_insert, mem_singleton] at hwH ⊢
            rcases hwH with rfl | rfl | rfl | rfl
            · exact False.elim (hwa rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          by_contra hno; push Not at hno
          have hsub1 : nbrs (EHH E) a ⊆ {c} := by
            intro w hw
            have := hsub hw; simp only [mem_insert, mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl
            · exact False.elim (hno.1 ((mem_nbrs_iff hEHH_G).mp hw).2)
            · rfl
            · exact False.elim (hno.2 ((mem_nbrs_iff hEHH_G).mp hw).2)
          have := Finset.card_le_card hsub1; simp at this; omega
        rcases hex_w with he_ab | he_ad
        · refine build_cover_full h (fun _ => c)
            (by intro p hp; have := hFs_sub hp; rw [mem_singleton] at this; rw [this]; simp)
            (by intro p₁ h1 p₂ h2 _; have := hFs_sub h1; have := hFs_sub h2
                rw [mem_singleton] at *; rw [‹p₁ = {b, c}›, ‹p₂ = {b, c}›])
            {{a, b}} (singleton_subset_iff.mpr he_ab)
            (by intro e he f hf hef; simp at he hf; subst he; subst hf; exact False.elim (hef rfl))
            (by intro p _; simp [supp, hca, hcb])
            (by rw [hH4, hF3]; simp) (by rw [hF3]; omega)
        · refine build_cover_full h (fun _ => c)
            (by intro p hp; have := hFs_sub hp; rw [mem_singleton] at this; rw [this]; simp)
            (by intro p₁ h1 p₂ h2 _; have := hFs_sub h1; have := hFs_sub h2
                rw [mem_singleton] at *; rw [‹p₁ = {b, c}›, ‹p₂ = {b, c}›])
            {{a, d}} (singleton_subset_iff.mpr he_ad)
            (by intro e he f hf hef; simp at he hf; subst he; subst hf; exact False.elim (hef rfl))
            (by intro p _; simp [supp, hca, hdc.symm])
            (by rw [hH4, hF3]; simp) (by rw [hF3]; omega)

/-- Helper: Case B of `short_forest_matching_cover`, when `(high E).card = 4`. -/
lemma short_forest_case4 {E : Finset (Finset V)} (h : ShortForestHyp E) (hH4 : (high E).card = 4) :
    ∃ (M : Finset (Finset V)) (C : Finset V),
      M.Nonempty ∧ M ⊆ E ∧ C ⊆ supp E ∧ C.card ≤ M.card ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
      (∀ e ∈ E \ M, (e ∩ C).Nonempty) := by
  have hEHH_G : IsGraph (EHH E) := fun e he => h.isGraph e (mem_filter.mp he).1
  have hEHH_supp : supp (EHH E) ⊆ high E := fun x hx => by
    obtain ⟨e, he, hxe⟩ := mem_supp_iff.mp hx
    exact (mem_filter.mp he).2 hxe
  have hF_G : IsGraph (Fgraph E) := Fgraph_isGraph h
  have hF_supp : supp (Fgraph E) ⊆ high E := Fgraph_supp_subset h
  have hHne : (high E).Nonempty := Finset.card_pos.mp (by omega)
  have hF_le3 : (Fgraph E).card ≤ 3 := by
    have := card_le_pred_of_forest hF_G hF_supp hHne (Fgraph_forest h)
    omega
  -- Helper: if x ∈ H has deg F x = 0, then x is adjacent in EHH to EVERY other vertex of H!
  have hdegF0_all_EHH : ∀ x ∈ high E, deg (Fgraph E) x = 0 →
      ∀ y ∈ high E, y ≠ x → {x, y} ∈ EHH E := by
    intro x hx h0 y hy hyx
    have hdeg3 : 3 ≤ deg (EHH E) x := by
      have := (mem_filter.mp hx).2
      have := deg_split_high h hx
      omega
    have hsub : nbrs (EHH E) x ⊆ (high E).erase x := by
      intro z hz
      obtain ⟨hzx, hxz⟩ := (mem_nbrs_iff hEHH_G).mp hz
      exact mem_erase.mpr ⟨hzx, (mem_filter.mp hxz).2 (by simp)⟩
    have heq : nbrs (EHH E) x = (high E).erase x :=
      Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_erase_of_mem hx, hH4, ← deg_eq_card_nbrs hEHH_G]; omega)
    have hy_in : y ∈ nbrs (EHH E) x := by rw [heq]; exact mem_erase.mpr ⟨hyx, hy⟩
    exact ((mem_nbrs_iff hEHH_G).mp hy_in).2
  -- Helper: extract 4 distinct elements of H
  have hfour_of_pair : ∀ a b : V, a ∈ high E → b ∈ high E → a ≠ b →
      ∃ c d : V, c ∈ high E ∧ d ∈ high E ∧
        c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d ∧ high E = {a, b, c, d} := by
    intro a b ha hb hab
    have hc2 : (((high E).erase a).erase b).card = 2 := by
      rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hb⟩),
          Finset.card_erase_of_mem ha, hH4]
    obtain ⟨c, d, hcd, hcd_eq⟩ := Finset.card_eq_two.mp hc2
    have hc_m : c ∈ ((high E).erase a).erase b := by rw [hcd_eq]; simp
    have hd_m : d ∈ ((high E).erase a).erase b := by rw [hcd_eq]; simp
    have hcb : c ≠ b := (mem_erase.mp hc_m).1
    have hca : c ≠ a := (mem_erase.mp (mem_erase.mp hc_m).2).1
    have hcH : c ∈ high E := (mem_erase.mp (mem_erase.mp hc_m).2).2
    have hdb : d ≠ b := (mem_erase.mp hd_m).1
    have hda : d ≠ a := (mem_erase.mp (mem_erase.mp hd_m).2).1
    have hdH : d ∈ high E := (mem_erase.mp (mem_erase.mp hd_m).2).2
    refine ⟨c, d, hcH, hdH, hca, hcb, hda, hdb, hcd, ?_⟩
    ext x; simp only [mem_insert, mem_singleton]
    constructor
    · intro hx
      by_cases hxa : x = a; · exact Or.inl hxa
      by_cases hxb : x = b; · exact Or.inr (Or.inl hxb)
      have : x ∈ ((high E).erase a).erase b := mem_erase.mpr ⟨hxb, mem_erase.mpr ⟨hxa, hx⟩⟩
      rw [hcd_eq] at this; simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> tauto
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
  -- Case split on (Fgraph E).card ∈ {0, 1, 2, 3}
  have hcases : (Fgraph E).card = 0 ∨ (Fgraph E).card = 1 ∨ (Fgraph E).card = 2 ∨ (Fgraph E).card = 3 := by
    omega
  rcases hcases with hF0 | hF1 | hF2 | hF3
  · -- Subcase 4.0: F.card = 0, so E = EHH = K_4 on {a, b, c, d}
    have hF_empty : Fgraph E = ∅ := Finset.card_eq_zero.mp hF0
    have hELL_empty : ELL E = ∅ := by
      have : (Flong E).card = 0 := by
        have := Finset.card_le_card (subset_union_right (s₁ := Fshort E) (s₂ := Flong E))
        change (Flong E).card ≤ (Fgraph E).card at this; omega
      have hcard_eq : (Flong E).card = (ELL E).card :=
        Finset.card_image_of_injOn (fun l₁ h1 l₂ h2 heq => ELL_longEnds_inj h h1 h2 heq)
      exact Finset.card_eq_zero.mp (by omega)
    have hEHL_empty : EHL E = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro e he
      obtain ⟨p, hpF, _⟩ := EHL_mem_unique_fPath h he
      rw [hF_empty] at hpF; exact notMem_empty _ hpF
    obtain ⟨a, haH⟩ := hHne
    have hdeg0a : deg (Fgraph E) a = 0 := by rw [hF_empty]; simp [deg]
    obtain ⟨b, hbH, hba⟩ : ∃ b ∈ high E, b ≠ a := by
      have hc : ((high E).erase a).card = 3 := by rw [Finset.card_erase_of_mem haH, hH4]
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < ((high E).erase a).card)
      exact ⟨b, (mem_erase.mp hb).2, (mem_erase.mp hb).1⟩
    obtain ⟨c, d, hcH, hdH, hca, hcb, hda, hdb, hcd, hHeq⟩ := hfour_of_pair a b haH hbH hba.symm
    have habE : {a, b} ∈ E := (mem_filter.mp (hdegF0_all_EHH a haH hdeg0a b hbH hba)).1
    have hcdE : {c, d} ∈ E := (mem_filter.mp (hdegF0_all_EHH c hcH (by rw [hF_empty]; simp [deg]) d hdH hcd.symm)).1
    have hdj : Disjoint ({a, b} : Finset V) {c, d} := by
      rw [Finset.disjoint_left]; intro w hw
      simp only [mem_insert, mem_singleton] at hw ⊢
      rcases hw with rfl | rfl <;> [simp [hca.symm, hda.symm]; simp [hcb.symm, hdb.symm]]
    have hne_ab_cd : ({a, b} : Finset V) ≠ {c, d} := fun h' =>
      Finset.disjoint_left.mp hdj (by simp : a ∈ ({a, b} : Finset V)) (by rw [← h']; simp)
    refine ⟨{{a, b}, {c, d}}, {a, b}, ⟨{a, b}, by simp⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro e he; simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl <;> assumption
    · intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> exact (mem_filter.mp (by assumption : _ ∈ high E)).1
    · rw [Finset.card_pair hba.symm, Finset.card_pair hne_ab_cd]
    · intro e he f hf hef; simp only [mem_insert, mem_singleton] at he hf
      rcases he with rfl | rfl <;> rcases hf with rfl | rfl
      · exact False.elim (hef rfl)
      · exact hdj
      · exact hdj.symm
      · exact False.elim (hef rfl)
    · intro e he
      obtain ⟨heE, heM⟩ := mem_sdiff.mp he
      rcases edge_partition h heE with hHH | hHL | hLL
      · obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp (h.isGraph e heE)
        have hxH : x ∈ high E := (mem_filter.mp hHH).2 (by simp)
        have hyH : y ∈ high E := (mem_filter.mp hHH).2 (by simp)
        rw [hHeq] at hxH hyH; simp only [mem_insert, mem_singleton] at hxH hyH
        rcases hxH with rfl | rfl | rfl | rfl
        · exact ⟨x, mem_inter.mpr ⟨by simp, by simp⟩⟩
        · exact ⟨x, mem_inter.mpr ⟨by simp, by simp⟩⟩
        · rcases hyH with rfl | rfl | rfl | rfl
          · exact ⟨y, mem_inter.mpr ⟨by simp, by simp⟩⟩
          · exact ⟨y, mem_inter.mpr ⟨by simp, by simp⟩⟩
          · exact False.elim (hxy rfl)
          · exact False.elim (heM (by simp))
        · rcases hyH with rfl | rfl | rfl | rfl
          · exact ⟨y, mem_inter.mpr ⟨by simp, by simp⟩⟩
          · exact ⟨y, mem_inter.mpr ⟨by simp, by simp⟩⟩
          · exact False.elim (heM (by simp [pair_comm]))
          · exact False.elim (hxy rfl)
      · rw [hEHL_empty] at hHL; exact False.elim (notMem_empty _ hHL)
      · rw [hELL_empty] at hLL; exact False.elim (notMem_empty _ hLL)
  · -- Subcase 4.1: F.card = 1, F = {{a, b}}, remaining {c, d}
    obtain ⟨f, hFeq⟩ := Finset.card_eq_one.mp hF1
    have hfF : f ∈ Fgraph E := by rw [hFeq]; simp
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hF_G f hfF)
    have haH : a ∈ high E := hF_supp (mem_supp_iff.mpr ⟨{a, b}, hfF, by simp⟩)
    have hbH : b ∈ high E := hF_supp (mem_supp_iff.mpr ⟨{a, b}, hfF, by simp⟩)
    obtain ⟨c, d, hcH, hdH, hca, hcb, hda, hdb, hcd, hHeq⟩ := hfour_of_pair a b haH hbH hab
    have hdegFc : deg (Fgraph E) c = 0 := by
      apply deg_eq_zero_of_not_mem_supp; intro hm
      obtain ⟨g, hg, hcg⟩ := mem_supp_iff.mp hm
      rw [hFeq, mem_singleton] at hg; subst hg
      simp only [mem_insert, mem_singleton] at hcg
      rcases hcg with rfl | rfl <;> [exact hca rfl; exact hcb rfl]
    have hdegFd : deg (Fgraph E) d = 0 := by
      apply deg_eq_zero_of_not_mem_supp; intro hm
      obtain ⟨g, hg, hdg⟩ := mem_supp_iff.mp hm
      rw [hFeq, mem_singleton] at hg; subst hg
      simp only [mem_insert, mem_singleton] at hdg
      rcases hdg with rfl | rfl <;> [exact hda rfl; exact hdb rfl]
    have hacEHH : {c, a} ∈ EHH E := hdegF0_all_EHH c hcH hdegFc a haH hca.symm
    have hbdEHH : {d, b} ∈ EHH E := hdegF0_all_EHH d hdH hdegFd b hbH hdb.symm
    have hcdEHH : {c, d} ∈ EHH E := hdegF0_all_EHH c hcH hdegFc d hdH hcd.symm
    by_cases habS : {a, b} ∈ Fshort E
    · -- Short: M = {{a, x}, {c, d}}, C = {a, b}!
      obtain ⟨x, hxV, hnx⟩ := mem_image.mp habS
      have haxE : {a, x} ∈ E := by
        have : a ∈ nbrs E x := by rw [hnx]; simp
        rw [pair_comm]; exact ((mem_nbrs_iff h.isGraph).mp this).2
      have hcdE : {c, d} ∈ E := (mem_filter.mp hcdEHH).1
      have hxH : x ∉ high E := (mem_sdiff.mp (mem_filter.mp hxV).1).2
      have hELL_empty : ELL E = ∅ := by
        have hFl_empty : Flong E = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
          have hpF : p ∈ Fgraph E := mem_union_right _ hp
          rw [hFeq, mem_singleton] at hpF; subst hpF
          exact Finset.disjoint_left.mp (Fshort_disj_Flong h) habS hp
        have hce : (Flong E).card = (ELL E).card :=
          Finset.card_image_of_injOn (fun l₁ h1 l₂ h2 heq => ELL_longEnds_inj h h1 h2 heq)
        rw [hFl_empty, card_empty] at hce
        exact Finset.card_eq_zero.mp hce.symm
      have hdj : Disjoint ({a, x} : Finset V) {c, d} := by
        rw [Finset.disjoint_left]; intro w hw
        simp only [mem_insert, mem_singleton] at hw ⊢
        rcases hw with rfl | rfl
        · simp [hca.symm, hda.symm]
        · intro h'; rcases h' with rfl | rfl <;> [exact hxH hcH; exact hxH hdH]
      have hne : ({a, x} : Finset V) ≠ {c, d} := fun h' =>
        Finset.disjoint_left.mp hdj (by simp : a ∈ ({a, x} : Finset V)) (by rw [← h']; simp)
      refine ⟨{{a, x}, {c, d}}, {a, b}, ⟨{a, x}, by simp⟩, ?_, ?_, ?_, ?_, ?_⟩
      · intro e he; simp only [mem_insert, mem_singleton] at he
        rcases he with rfl | rfl <;> assumption
      · intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl <;> exact (mem_filter.mp (by assumption : _ ∈ high E)).1
      · rw [Finset.card_pair hab, Finset.card_pair hne]
      · intro e he f hf hef; simp only [mem_insert, mem_singleton] at he hf
        rcases he with rfl | rfl <;> rcases hf with rfl | rfl
        · exact False.elim (hef rfl)
        · exact hdj
        · exact hdj.symm
        · exact False.elim (hef rfl)
      · intro e he
        obtain ⟨heE, heM⟩ := mem_sdiff.mp he
        rcases edge_partition h heE with hHH | hHL | hLL
        · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (h.isGraph e heE)
          have huH : u ∈ high E := (mem_filter.mp hHH).2 (by simp)
          have hvH : v ∈ high E := (mem_filter.mp hHH).2 (by simp)
          rw [hHeq] at huH hvH; simp only [mem_insert, mem_singleton] at huH hvH
          rcases huH with rfl | rfl | rfl | rfl
          · exact ⟨u, mem_inter.mpr ⟨by simp, by simp⟩⟩
          · exact ⟨u, mem_inter.mpr ⟨by simp, by simp⟩⟩
          · rcases hvH with rfl | rfl | rfl | rfl
            · exact ⟨v, mem_inter.mpr ⟨by simp, by simp⟩⟩
            · exact ⟨v, mem_inter.mpr ⟨by simp, by simp⟩⟩
            · exact False.elim (huv rfl)
            · exact False.elim (heM (by simp))
          · rcases hvH with rfl | rfl | rfl | rfl
            · exact ⟨v, mem_inter.mpr ⟨by simp, by simp⟩⟩
            · exact ⟨v, mem_inter.mpr ⟨by simp, by simp⟩⟩
            · exact False.elim (heM (by simp [pair_comm]))
            · exact False.elim (huv rfl)
        · obtain ⟨u, y, huH, _, rfl⟩ := mem_EHL_other h hHL
          obtain ⟨p, hpF, hep⟩ := EHL_mem_unique_fPath h hHL
          rw [hFeq, mem_singleton] at hpF; subst hpF
          have hu_in : u ∈ ({a, b} : Finset V) := by
            have hpos : 0 < deg (fPath E {a, b}) u := deg_pos_iff_mem_supp.mpr (mem_supp_iff.mpr ⟨{u, y}, hep, by simp⟩)
            have hv := (fPath_props h hfF).2.2.2.2 u huH
            split_ifs at hv with hm
            · exact hm
            · omega
          exact ⟨u, mem_inter.mpr ⟨by simp, hu_in⟩⟩
        · rw [hELL_empty] at hLL; exact False.elim (notMem_empty _ hLL)
    · -- Long: Fshort = ∅, M_H = {{c, a}, {d, b}}, C = H.erase d!
      have hFs_empty : Fshort E = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        have hpF : p ∈ Fgraph E := mem_union_left _ hp
        rw [hFeq, mem_singleton] at hpF; subst hpF; exact habS hp
      have hdj_ca_db : Disjoint ({c, a} : Finset V) {d, b} := by
        rw [Finset.disjoint_left]; intro w hw
        simp only [mem_insert, mem_singleton] at hw ⊢
        rcases hw with rfl | rfl <;> [simp [hcd, hcb]; simp [hda.symm, hab]]
      have hne_ca_db : ({c, a} : Finset V) ≠ {d, b} := fun h' =>
        Finset.disjoint_left.mp hdj_ca_db (by simp : c ∈ ({c, a} : Finset V)) (by rw [← h']; simp)
      refine build_cover_erase h (fun _ => a)
        (by intro p hp; rw [hFs_empty] at hp; exact False.elim (notMem_empty _ hp))
        (by intro p₁ h1; rw [hFs_empty] at h1; exact False.elim (notMem_empty _ h1))
        {{c, a}, {d, b}}
        (by intro e he; simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl <;> assumption)
        (by intro e he f hf hef; simp only [mem_insert, mem_singleton] at he hf
            rcases he with rfl | rfl <;> rcases hf with rfl | rfl
            · exact False.elim (hef rfl)
            · exact hdj_ca_db
            · exact hdj_ca_db.symm
            · exact False.elim (hef rfl))
        (by intro p hp; rw [hFs_empty] at hp; exact False.elim (notMem_empty _ hp))
        d hdH
        (by intro p hpF hdp; rw [hFeq, mem_singleton] at hpF; subst hpF
            simp only [mem_insert, mem_singleton] at hdp
            rcases hdp with rfl | rfl <;> [exact False.elim (hda rfl); exact False.elim (hdb rfl)])
        (by rw [hH4, hF1, Finset.card_pair hne_ca_db]) (by rw [hF1]; omega)
  · -- Subcase 4.2: F.card = 2, F = {f₁, f₂}
    obtain ⟨f₁, f₂, hf12, hFeq⟩ := Finset.card_eq_two.mp hF2
    have hf1F : f₁ ∈ Fgraph E := by rw [hFeq]; simp
    have hf2F : f₂ ∈ Fgraph E := by rw [hFeq]; simp
    by_cases hdisj12 : Disjoint f₁ f₂
    · -- Subcase 4.2a: f₁ = {a, b} and f₂ = {c, d} are disjoint!
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hF_G f₁ hf1F)
      obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp (hF_G f₂ hf2F)
      have haH : a ∈ high E := hF_supp (mem_supp_iff.mpr ⟨{a, b}, hf1F, by simp⟩)
      have hbH : b ∈ high E := hF_supp (mem_supp_iff.mpr ⟨{a, b}, hf1F, by simp⟩)
      have hcH : c ∈ high E := hF_supp (mem_supp_iff.mpr ⟨{c, d}, hf2F, by simp⟩)
      have hdH : d ∈ high E := hF_supp (mem_supp_iff.mpr ⟨{c, d}, hf2F, by simp⟩)
      have hac : a ≠ c := fun h' => Finset.disjoint_left.mp hdisj12 (by simp : a ∈ ({a, b} : Finset V)) (by rw [h']; simp)
      have had : a ≠ d := fun h' => Finset.disjoint_left.mp hdisj12 (by simp : a ∈ ({a, b} : Finset V)) (by rw [h']; simp)
      have hbc : b ≠ c := fun h' => Finset.disjoint_left.mp hdisj12 (by simp : b ∈ ({a, b} : Finset V)) (by rw [h']; simp)
      have hbd : b ≠ d := fun h' => Finset.disjoint_left.mp hdisj12 (by simp : b ∈ ({a, b} : Finset V)) (by rw [h']; simp)
      have hHeq : high E = {a, b, c, d} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro w hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> assumption
        · rw [hH4, Finset.card_insert_of_notMem (by simp [hab, hac, had]),
              Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
      have hdegEHH_ge2 : ∀ x ∈ high E, 2 ≤ deg (EHH E) x := by
        intro x hx
        have h3 : 3 ≤ deg E x := (mem_filter.mp hx).2
        have hsp := deg_split_high h hx
        have hdegF_le1 : deg (Fgraph E) x ≤ 1 := by
          unfold deg; rw [hFeq]
          by_cases hx1 : x ∈ ({a, b} : Finset V)
          · have hnx2 : x ∉ ({c, d} : Finset V) := Finset.disjoint_left.mp hdisj12 hx1
            have : ({({a, b} : Finset V), {c, d}} : Finset (Finset V)).filter (fun e => x ∈ e) = {{a, b}} := by
              ext e; simp only [mem_filter, mem_insert, mem_singleton]
              constructor
              · rintro ⟨rfl | rfl, hxe⟩; rfl; exact False.elim (hnx2 hxe)
              · rintro rfl; exact ⟨Or.inl rfl, hx1⟩
            rw [this, card_singleton]
          · have : ({({a, b} : Finset V), {c, d}} : Finset (Finset V)).filter (fun e => x ∈ e) ⊆ {{c, d}} := by
              intro e he; simp only [mem_filter, mem_insert, mem_singleton] at he ⊢
              rcases he.1 with rfl | rfl; exact False.elim (hx1 he.2); rfl
            exact (Finset.card_le_card this).trans (by simp)
        omega
      -- Helper for when one of the two disjoint edges is in Fshort:
      have hshort_disj_win : ∀ (u₁ u₂ v₁ v₂ : V),
          u₁ ∈ high E → u₂ ∈ high E → v₁ ∈ high E → v₂ ∈ high E →
          u₁ ≠ u₂ → v₁ ≠ v₂ → Disjoint ({u₁, u₂} : Finset V) {v₁, v₂} →
          high E = {u₁, u₂, v₁, v₂} →
          Fgraph E = {{u₁, u₂}, {v₁, v₂}} →
          {u₁, u₂} ∈ Fshort E →
          ∃ (M : Finset (Finset V)) (C : Finset V),
            M.Nonempty ∧ M ⊆ E ∧ C ⊆ supp E ∧ C.card ≤ M.card ∧
            (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
            (∀ e ∈ E \ M, (e ∩ C).Nonempty) := by
        intro u₁ u₂ v₁ v₂ hu1 hu2 hv1 hv2 hu12 hv12 hdj hH4' hF2' huS
        have hne_f : ({u₁, u₂} : Finset V) ≠ {v₁, v₂} := fun h' =>
          Finset.disjoint_left.mp hdj (by simp : u₁ ∈ ({u₁, u₂} : Finset V)) (by rw [← h']; simp)
        have hu1v1 : u₁ ≠ v₁ := fun h' => Finset.disjoint_left.mp hdj (by simp : u₁ ∈ ({u₁, u₂} : Finset V)) (by rw [h']; simp)
        have hu1v2 : u₁ ≠ v₂ := fun h' => Finset.disjoint_left.mp hdj (by simp : u₁ ∈ ({u₁, u₂} : Finset V)) (by rw [h']; simp)
        have hu2v1 : u₂ ≠ v₁ := fun h' => Finset.disjoint_left.mp hdj (by simp : u₂ ∈ ({u₁, u₂} : Finset V)) (by rw [h']; simp)
        have hu2v2 : u₂ ≠ v₂ := fun h' => Finset.disjoint_left.mp hdj (by simp : u₂ ∈ ({u₁, u₂} : Finset V)) (by rw [h']; simp)
        -- u₂ has deg EHH ≥ 2, so u₂ has a neighbor in {v₁, v₂} in EHH!
        have hex_nbr : {u₂, v₁} ∈ EHH E ∨ {u₂, v₂} ∈ EHH E := by
          have hd2 := hdegEHH_ge2 u₂ hu2
          rw [deg_eq_card_nbrs hEHH_G] at hd2
          have hsub : nbrs (EHH E) u₂ ⊆ {u₁, v₁, v₂} := by
            intro w hw
            obtain ⟨hwu2, he⟩ := (mem_nbrs_iff hEHH_G).mp hw
            have hwH : w ∈ high E := (mem_filter.mp he).2 (by simp)
            rw [hH4'] at hwH; simp only [mem_insert, mem_singleton] at hwH ⊢
            rcases hwH with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact False.elim (hwu2 rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
          by_contra hno; push Not at hno
          have hsub1 : nbrs (EHH E) u₂ ⊆ {u₁} := by
            intro w hw
            have := hsub hw; simp only [mem_insert, mem_singleton] at this ⊢
            rcases this with rfl | rfl | rfl
            · rfl
            · exact False.elim (hno.1 ((mem_nbrs_iff hEHH_G).mp hw).2)
            · exact False.elim (hno.2 ((mem_nbrs_iff hEHH_G).mp hw).2)
          have := Finset.card_le_card hsub1; simp at this; omega
        rcases hex_nbr with he1 | he2
        · -- {u₂, v₁} ∈ EHH; pick u₁ on {u₁, u₂}, v₂ on {v₁, v₂}, MH = {{u₂, v₁}}, C = H.erase u₁!
          let pk : Finset V → V := fun p => if p = {u₁, u₂} then u₁ else v₂
          refine build_cover_erase h pk ?_ ?_ {{u₂, v₁}} (singleton_subset_iff.mpr he1)
            (by intro e he f hf hef; simp at he hf; subst he; subst hf; exact False.elim (hef rfl))
            ?_ u₁ hu1 ?_ (by rw [hH4, hF2]; simp) (by rw [hF2]; omega)
          · intro p hp; have hpF : p ∈ Fgraph E := mem_union_left _ hp
            rw [hF2'] at hpF; simp only [mem_insert, mem_singleton] at hpF
            rcases hpF with rfl | rfl <;> simp [pk, hne_f.symm]
          · intro p₁ h1 p₂ h2 heq
            have h1F : p₁ ∈ Fgraph E := mem_union_left _ h1
            have h2F : p₂ ∈ Fgraph E := mem_union_left _ h2
            rw [hF2'] at h1F h2F; simp only [mem_insert, mem_singleton] at h1F h2F
            rcases h1F with rfl | rfl <;> rcases h2F with rfl | rfl
            · rfl
            · simp [pk, hne_f.symm] at heq; exact False.elim (hu1v2 heq)
            · simp [pk, hne_f.symm] at heq; exact False.elim (hu1v2 heq.symm)
            · rfl
          · intro p hp; have hpF : p ∈ Fgraph E := mem_union_left _ hp
            rw [hF2'] at hpF; simp only [mem_insert, mem_singleton] at hpF
            rcases hpF with rfl | rfl <;> simp [pk, hne_f.symm, supp, hu12, hu1v1, hu2v2.symm, hv12.symm]
          · intro p hpF hu1p; rw [hF2'] at hpF; simp only [mem_insert, mem_singleton] at hpF
            rcases hpF with rfl | rfl
            · exact ⟨huS, by simp [pk]⟩
            · exact False.elim (Finset.disjoint_left.mp hdj (by simp : u₁ ∈ ({u₁, u₂} : Finset V)) hu1p)
        · -- {u₂, v₂} ∈ EHH; pick u₁ on {u₁, u₂}, v₁ on {v₁, v₂}, MH = {{u₂, v₂}}, C = H.erase u₁!
          let pk : Finset V → V := fun p => if p = {u₁, u₂} then u₁ else v₁
          refine build_cover_erase h pk ?_ ?_ {{u₂, v₂}} (singleton_subset_iff.mpr he2)
            (by intro e he f hf hef; simp at he hf; subst he; subst hf; exact False.elim (hef rfl))
            ?_ u₁ hu1 ?_ (by rw [hH4, hF2]; simp) (by rw [hF2]; omega)
          · intro p hp; have hpF : p ∈ Fgraph E := mem_union_left _ hp
            rw [hF2'] at hpF; simp only [mem_insert, mem_singleton] at hpF
            rcases hpF with rfl | rfl <;> simp [pk, hne_f.symm]
          · intro p₁ h1 p₂ h2 heq
            have h1F : p₁ ∈ Fgraph E := mem_union_left _ h1
            have h2F : p₂ ∈ Fgraph E := mem_union_left _ h2
            rw [hF2'] at h1F h2F; simp only [mem_insert, mem_singleton] at h1F h2F
            rcases h1F with rfl | rfl <;> rcases h2F with rfl | rfl
            · rfl
            · simp [pk, hne_f.symm] at heq; exact False.elim (hu1v1 heq)
            · simp [pk, hne_f.symm] at heq; exact False.elim (hu1v1 heq.symm)
            · rfl
          · intro p hp; have hpF : p ∈ Fgraph E := mem_union_left _ hp
            rw [hF2'] at hpF; simp only [mem_insert, mem_singleton] at hpF
            rcases hpF with rfl | rfl <;> simp [pk, hne_f.symm, supp, hu12, hu1v2, hu2v1.symm, hv12]
          · intro p hpF hu1p; rw [hF2'] at hpF; simp only [mem_insert, mem_singleton] at hpF
            rcases hpF with rfl | rfl
            · exact ⟨huS, by simp [pk]⟩
            · exact False.elim (Finset.disjoint_left.mp hdj (by simp : u₁ ∈ ({u₁, u₂} : Finset V)) hu1p)
      by_cases habS : {a, b} ∈ Fshort E
      · exact hshort_disj_win a b c d haH hbH hcH hdH hab hcd hdisj12 hHeq hFeq habS
      · by_cases hcdS : {c, d} ∈ Fshort E
        · refine hshort_disj_win c d a b hcH hdH haH hbH hcd hab hdisj12.symm ?_ ?_ hcdS
          · rw [hHeq]; ext w; simp only [mem_insert, mem_singleton]; tauto
          · rw [hFeq, pair_comm]
        · -- Both in Flong, so Fshort = ∅! Find a size-2 matching in EHH (min deg ≥ 2 on 4 vertices).
          have hFs_empty : Fshort E = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
            have hpF : p ∈ Fgraph E := mem_union_left _ hp
            rw [hFeq] at hpF; simp only [mem_insert, mem_singleton] at hpF
            rcases hpF with rfl | rfl <;> contradiction
          have hwin_match2 : ∀ m₁ m₂ : Finset V, m₁ ∈ EHH E → m₂ ∈ EHH E → Disjoint m₁ m₂ →
              ∃ (M : Finset (Finset V)) (C : Finset V),
                M.Nonempty ∧ M ⊆ E ∧ C ⊆ supp E ∧ C.card ≤ M.card ∧
                (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
                (∀ e ∈ E \ M, (e ∩ C).Nonempty) := by
            intro m₁ m₂ hm1 hm2 hdm
            have hnem : m₁ ≠ m₂ := fun h' => by
              subst h'; rw [disjoint_self] at hdm
              have := hEHH_G m₁ hm1; rw [hdm] at this; simp at this
            refine build_cover_full h (fun _ => a)
              (by intro p hp; rw [hFs_empty] at hp; exact False.elim (notMem_empty _ hp))
              (by intro p₁ h1; rw [hFs_empty] at h1; exact False.elim (notMem_empty _ h1))
              {m₁, m₂}
              (by intro e he; simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl <;> assumption)
              (by intro e he f hf hef; simp only [mem_insert, mem_singleton] at he hf
                  rcases he with rfl | rfl <;> rcases hf with rfl | rfl
                  · exact False.elim (hef rfl)
                  · exact hdm
                  · exact hdm.symm
                  · exact False.elim (hef rfl))
              (by intro p hp; rw [hFs_empty] at hp; exact False.elim (notMem_empty _ hp))
              (by rw [hH4, hF2, Finset.card_pair hnem]) (by rw [hF2]; omega)
          have h_if_not_edge : ∀ x y z w : V,
              high E = {x, y, z, w} → x ≠ y → x ≠ z → x ≠ w → y ≠ z → y ≠ w → z ≠ w →
              {x, y} ∉ EHH E → {x, z} ∈ EHH E ∧ {x, w} ∈ EHH E ∧ {y, z} ∈ EHH E ∧ {y, w} ∈ EHH E := by
            intro x y z w hH' hxy hxz hxw hyz hyw hzw hno
            have hxH : x ∈ high E := by rw [hH']; simp
            have hyH : y ∈ high E := by rw [hH']; simp
            have hsubx : nbrs (EHH E) x ⊆ {z, w} := by
              intro u hu
              obtain ⟨hux, he⟩ := (mem_nbrs_iff hEHH_G).mp hu
              have huH : u ∈ high E := (mem_filter.mp he).2 (by simp)
              rw [hH'] at huH; simp only [mem_insert, mem_singleton] at huH ⊢
              rcases huH with rfl | rfl | rfl | rfl
              · exact False.elim (hux rfl)
              · exact False.elim (hno he)
              · exact Or.inl rfl
              · exact Or.inr rfl
            have heqx : nbrs (EHH E) x = {z, w} :=
              Finset.eq_of_subset_of_card_le hsubx (by
                rw [Finset.card_pair hzw, ← deg_eq_card_nbrs hEHH_G]; exact hdegEHH_ge2 x hxH)
            have hsuby : nbrs (EHH E) y ⊆ {z, w} := by
              intro u hu
              obtain ⟨huy, he⟩ := (mem_nbrs_iff hEHH_G).mp hu
              have huH : u ∈ high E := (mem_filter.mp he).2 (by simp)
              rw [hH'] at huH; simp only [mem_insert, mem_singleton] at huH ⊢
              rcases huH with rfl | rfl | rfl | rfl
              · exact False.elim (hno (by rwa [pair_comm]))
              · exact False.elim (huy rfl)
              · exact Or.inl rfl
              · exact Or.inr rfl
            have heqy : nbrs (EHH E) y = {z, w} :=
              Finset.eq_of_subset_of_card_le hsuby (by
                rw [Finset.card_pair hzw, ← deg_eq_card_nbrs hEHH_G]; exact hdegEHH_ge2 y hyH)
            exact ⟨((mem_nbrs_iff hEHH_G).mp (by rw [heqx]; simp)).2,
                   ((mem_nbrs_iff hEHH_G).mp (by rw [heqx]; simp)).2,
                   ((mem_nbrs_iff hEHH_G).mp (by rw [heqy]; simp)).2,
                   ((mem_nbrs_iff hEHH_G).mp (by rw [heqy]; simp)).2⟩
          by_cases habE : {a, b} ∈ EHH E
          · by_cases hcdE : {c, d} ∈ EHH E
            · exact hwin_match2 {a, b} {c, d} habE hcdE hdisj12
            · have hall := h_if_not_edge c d a b (by rw [hHeq]; ext w; simp; tauto)
                hcd hac.symm hbc.symm had.symm hbd.symm hab hcdE
              exact hwin_match2 {c, a} {d, b} hall.1 hall.2.2.2 (by
                rw [Finset.disjoint_left]; intro w hw; simp only [mem_insert, mem_singleton] at hw ⊢
                rcases hw with rfl | rfl <;> [simp [hcd, hbc.symm]; simp [had, hab]])
          · have hall := h_if_not_edge a b c d hHeq hab hac had hbc hbd hcd habE
            exact hwin_match2 {a, c} {b, d} hall.1 hall.2.2.2 (by
              rw [Finset.disjoint_left]; intro w hw; simp only [mem_insert, mem_singleton] at hw ⊢
              rcases hw with rfl | rfl <;> [simp [hab, had]; simp [hbc.symm, hcd]])
    · -- Subcase 4.2b: f₁ and f₂ share a vertex b! F = {{a, b}, {b, c}}, isolated d!
      rw [Finset.not_disjoint_iff] at hdisj12
      obtain ⟨b, hb1, hb2⟩ := hdisj12
      obtain ⟨a, hab', hf1_eq⟩ := other_of_mem_edge (hF_G f₁ hf1F) hb1
      obtain ⟨c, hcb', hf2_eq⟩ := other_of_mem_edge (hF_G f₂ hf2F) hb2
      have hac : a ≠ c := fun h' => hf12 (by rw [hf1_eq, hf2_eq, h'])
      have haH : a ∈ high E := hF_supp (mem_supp_iff.mpr ⟨f₁, hf1F, by rw [hf1_eq]; simp⟩)
      have hbH : b ∈ high E := hF_supp (mem_supp_iff.mpr ⟨f₁, hf1F, hb1⟩)
      have hcH : c ∈ high E := hF_supp (mem_supp_iff.mpr ⟨f₂, hf2F, by rw [hf2_eq]; simp⟩)
      have hd_card : ((((high E).erase a).erase b).erase c).card = 1 := by
        rw [Finset.card_erase_of_mem (mem_erase.mpr ⟨hcb', mem_erase.mpr ⟨hac.symm, hcH⟩⟩),
            Finset.card_erase_of_mem (mem_erase.mpr ⟨hab'.symm, hbH⟩),
            Finset.card_erase_of_mem haH, hH4]
      obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hd_card
      have hd_m : d ∈ (((high E).erase a).erase b).erase c := by rw [hd_eq]; simp
      have hdc : d ≠ c := (mem_erase.mp hd_m).1
      have hdb : d ≠ b := (mem_erase.mp (mem_erase.mp hd_m).2).1
      have hda : d ≠ a := (mem_erase.mp (mem_erase.mp (mem_erase.mp hd_m).2).2).1
      have hdH : d ∈ high E := (mem_erase.mp (mem_erase.mp (mem_erase.mp hd_m).2).2).2
      have hFeq' : Fgraph E = {{a, b}, {b, c}} := by
        rw [hFeq, hf1_eq, hf2_eq, pair_comm b a]
      have hne_ab_bc : ({a, b} : Finset V) ≠ {b, c} := fun h' => hf12 (by rw [hf1_eq, hf2_eq, pair_comm b a, h'])
      have hdegFd : deg (Fgraph E) d = 0 := by
        apply deg_eq_zero_of_not_mem_supp; intro hm
        obtain ⟨g, hg, hdg⟩ := mem_supp_iff.mp hm
        rw [hFeq'] at hg; simp only [mem_insert, mem_singleton] at hg
        rcases hg with rfl | rfl <;> simp only [mem_insert, mem_singleton] at hdg
        · rcases hdg with rfl | rfl <;> [exact hda rfl; exact hdb rfl]
        · rcases hdg with rfl | rfl <;> [exact hdb rfl; exact hdc rfl]
      have hbdEHH : {d, b} ∈ EHH E := hdegF0_all_EHH d hdH hdegFd b hbH hdb.symm
      have hadEHH : {d, a} ∈ EHH E := hdegF0_all_EHH d hdH hdegFd a haH hda.symm
      let pk : Finset V → V := fun p => if p = {a, b} then a else c
      have hpk_mem : ∀ p ∈ Fshort E, pk p ∈ p := by
        intro p hp; have hpF : p ∈ Fgraph E := mem_union_left _ hp
        rw [hFeq'] at hpF; simp only [mem_insert, mem_singleton] at hpF
        rcases hpF with rfl | rfl <;> simp [pk, hne_ab_bc.symm]
      have hpk_inj : ∀ p₁ ∈ Fshort E, ∀ p₂ ∈ Fshort E, pk p₁ = pk p₂ → p₁ = p₂ := by
        intro p₁ h1 p₂ h2 heq
        have h1F : p₁ ∈ Fgraph E := mem_union_left _ h1
        have h2F : p₂ ∈ Fgraph E := mem_union_left _ h2
        rw [hFeq'] at h1F h2F; simp only [mem_insert, mem_singleton] at h1F h2F
        rcases h1F with rfl | rfl <;> rcases h2F with rfl | rfl
        · rfl
        · simp [pk, hne_ab_bc.symm] at heq; exact False.elim (hac heq)
        · simp [pk, hne_ab_bc.symm] at heq; exact False.elim (hac heq.symm)
        · rfl
      have hbd_free : ∀ p ∈ Fshort E, pk p ∉ supp ({{d, b}} : Finset (Finset V)) := by
        intro p hp; have hpF : p ∈ Fgraph E := mem_union_left _ hp
        rw [hFeq'] at hpF; simp only [mem_insert, mem_singleton] at hpF
        rcases hpF with rfl | rfl <;> simp [pk, hne_ab_bc.symm, supp, hda.symm, hab', hdc.symm, hcb']
      by_cases habS : {a, b} ∈ Fshort E
      · refine build_cover_erase h pk hpk_mem hpk_inj {{d, b}} (singleton_subset_iff.mpr hbdEHH)
          (by intro e he f hf hef; simp at he hf; subst he; subst hf; exact False.elim (hef rfl))
          hbd_free a haH ?_ (by rw [hH4, hF2]; simp) (by rw [hF2]; omega)
        intro p hpF hap; rw [hFeq'] at hpF; simp only [mem_insert, mem_singleton] at hpF
        rcases hpF with rfl | rfl
        · exact ⟨habS, by simp [pk]⟩
        · simp only [mem_insert, mem_singleton] at hap
          rcases hap with rfl | rfl <;> [exact False.elim (hab' rfl); exact False.elim (hac rfl)]
      · by_cases hbcS : {b, c} ∈ Fshort E
        · refine build_cover_erase h pk hpk_mem hpk_inj {{d, b}} (singleton_subset_iff.mpr hbdEHH)
            (by intro e he f hf hef; simp at he hf; subst he; subst hf; exact False.elim (hef rfl))
            hbd_free c hcH ?_ (by rw [hH4, hF2]; simp) (by rw [hF2]; omega)
          intro p hpF hcp; rw [hFeq'] at hpF; simp only [mem_insert, mem_singleton] at hpF
          rcases hpF with rfl | rfl
          · simp only [mem_insert, mem_singleton] at hcp
            rcases hcp with rfl | rfl <;> [exact False.elim (hac rfl); exact False.elim (hcb' rfl)]
          · exact ⟨hbcS, by simp [pk, hne_ab_bc.symm]⟩
        · -- Both in Flong, Fshort = ∅, deg F d = 0, MH = {{d, a}}, C = H.erase d!
          have hFs_empty : Fshort E = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
            have hpF : p ∈ Fgraph E := mem_union_left _ hp
            rw [hFeq'] at hpF; simp only [mem_insert, mem_singleton] at hpF
            rcases hpF with rfl | rfl <;> contradiction
          refine build_cover_erase h pk hpk_mem hpk_inj {{d, a}} (singleton_subset_iff.mpr hadEHH)
            (by intro e he f hf hef; simp at he hf; subst he; subst hf; exact False.elim (hef rfl))
            (by intro p hp; rw [hFs_empty] at hp; exact False.elim (notMem_empty _ hp))
            d hdH
            (by intro p hpF hdp; rw [hFeq'] at hpF; simp only [mem_insert, mem_singleton] at hpF
                rcases hpF with rfl | rfl <;> simp only [mem_insert, mem_singleton] at hdp
                · rcases hdp with rfl | rfl <;> [exact False.elim (hda rfl); exact False.elim (hdb rfl)]
                · rcases hdp with rfl | rfl <;> [exact False.elim (hdb rfl); exact False.elim (hdc rfl)])
            (by rw [hH4, hF2]; simp) (by rw [hF2]; omega)
  · exact short_forest_case4_F3 h hH4 hF3

/-- Main short-forest matching-cover theorem: combines `H.card = 3` and `H.card = 4`. -/
theorem short_forest_matching_cover
    (E : Finset (Finset V))
    (hEne : E.Nonempty)
    (hG : IsGraph E)
    (hdeg2 : ∀ x ∈ supp E, 2 ≤ deg E x)
    (hfor : ∀ D : Finset (Finset V), D ⊆ E → D.Nonempty →
      (∀ e ∈ D, ¬ e ⊆ high E) → ∃ x ∈ supp D, deg D x = 1)
    (hH4 : (high E).card ≤ 4)
    (hLLdisj : ∀ e ∈ E, ∀ f ∈ E, e ≠ f →
      Disjoint e (high E) → Disjoint f (high E) → Disjoint e f) :
    ∃ (M : Finset (Finset V)) (C : Finset V),
      M.Nonempty ∧ M ⊆ E ∧ C ⊆ supp E ∧ C.card ≤ M.card ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
      (∀ e ∈ E \ M, (e ∩ C).Nonempty) := by
  have h : ShortForestHyp E := ⟨hG, hdeg2, hfor, hLLdisj⟩
  have h3 := high_card_ge_three h hEne
  rcases Nat.lt_or_eq_of_le hH4 with hlt | heq4
  · exact short_forest_case3 h (by omega)
  · exact short_forest_case4 h heq4

end ShortForestCases

end TuzaFourDegenerateAux
