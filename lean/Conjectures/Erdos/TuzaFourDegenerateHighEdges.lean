import Mathlib
import Conjectures.Erdos.TuzaFourDegenerateHighEdges.LinkAnchors

namespace TuzaFourDegenerateAux

open Finset

/-! ### Part 4: Main Tuza Four-Degenerate Induction -/

section MainInduction

variable {V : Type} [Fintype V] [DecidableEq V]

def triOf (D : Finset (Finset V)) : Finset (Finset V) :=
  ((Finset.univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ D)

def highTriEdges (D : Finset (Finset V)) : Finset (Finset V) :=
  D.filter (fun e => 3 ≤ ((triOf D).filter (fun t => e ⊆ t)).card)

lemma mem_triOf_iff {D : Finset (Finset V)} {t : Finset V} :
    t ∈ triOf D ↔ t.card = 3 ∧ t.powersetCard 2 ⊆ D := by
  simp [triOf, Finset.mem_powersetCard]

lemma triOf_mono {D₁ D₂ : Finset (Finset V)} (h : D₁ ⊆ D₂) : triOf D₁ ⊆ triOf D₂ := by
  intro t ht
  rw [mem_triOf_iff] at ht ⊢
  exact ⟨ht.1, ht.2.trans h⟩

lemma highTriEdges_mono {D₁ D₂ : Finset (Finset V)} (h : D₁ ⊆ D₂) :
    highTriEdges D₁ ⊆ highTriEdges D₂ := by
  intro e he
  obtain ⟨he1, h3⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨h he1, ?_⟩
  exact h3.trans (Finset.card_le_card (Finset.filter_subset_filter _ (triOf_mono h)))

lemma four_deg_mono {D₁ D₂ : Finset (Finset V)} (hsub : D₁ ⊆ D₂)
    (h4 : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S,
      ((highTriEdges D₂).filter (fun e => v ∈ e ∧ e ⊆ S)).card ≤ 4) :
    ∀ S : Finset V, S.Nonempty → ∃ v ∈ S,
      ((highTriEdges D₁).filter (fun e => v ∈ e ∧ e ⊆ S)).card ≤ 4 := by
  intro S hSne
  obtain ⟨v, hvS, hv4⟩ := h4 S hSne
  refine ⟨v, hvS, ?_⟩
  exact (Finset.card_le_card (Finset.filter_subset_filter _ (highTriEdges_mono hsub))).trans hv4

lemma insert_mem_triOf {D : Finset (Finset V)} {v : V} {f : Finset V}
    (hv : v ∉ f) (hf2 : f.card = 2) :
    insert v f ∈ triOf D ↔ f ∈ D ∧ ∀ x ∈ f, {v, x} ∈ D := by
  rw [mem_triOf_iff]
  constructor
  · rintro ⟨_, hsub⟩
    refine ⟨hsub (mem_powersetCard.mpr ⟨subset_insert v f, hf2⟩), ?_⟩
    intro x hxf
    have hxv : v ≠ x := fun h' => hv (h' ▸ hxf)
    refine hsub (mem_powersetCard.mpr ⟨?_, Finset.card_pair hxv⟩)
    intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with hwv | hwx
    · rw [hwv]; exact mem_insert_self v f
    · rw [hwx]; exact mem_insert_of_mem hxf
  · rintro ⟨hfD, hlinks⟩
    refine ⟨by rw [Finset.card_insert_of_notMem hv, hf2], ?_⟩
    intro e he
    obtain ⟨hesub, he2⟩ := mem_powersetCard.mp he
    by_cases hve : v ∈ e
    · obtain ⟨x, hxv, rfl⟩ := other_of_mem_edge he2 hve
      have hxf : x ∈ f := by
        have hx_in : x ∈ insert v f := hesub (by simp)
        exact (mem_insert.mp hx_in).resolve_left hxv
      exact hlinks x hxf
    · have hef : e ⊆ f := fun w hw => (mem_insert.mp (hesub hw)).resolve_left (fun h' => hve (h' ▸ hw))
      have heq : e = f := Finset.eq_of_subset_of_card_le hef (by omega)
      exact heq ▸ hfD

omit [Fintype V] in
lemma inter_card_le_one_of_disj_edges {t u : Finset V}
    (hdisj : Disjoint (t.powersetCard 2) (u.powersetCard 2)) :
    (t ∩ u).card ≤ 1 := by
  by_contra hgt
  have h2 : 2 ≤ (t ∩ u).card := by omega
  obtain ⟨f, hf⟩ := Finset.exists_subset_card_eq h2
  have hf1 : f ∈ t.powersetCard 2 := mem_powersetCard.mpr ⟨hf.1.trans inter_subset_left, hf.2⟩
  have hf2 : f ∈ u.powersetCard 2 := mem_powersetCard.mpr ⟨hf.1.trans inter_subset_right, hf.2⟩
  exact Finset.disjoint_left.mp hdisj hf1 hf2

lemma tri_on_edge_eq_link_deg {E : Finset (Finset V)} (hG : IsGraph E) {v x : V}
    (hxv : x ≠ v) (_hvxE : {v, x} ∈ E) :
    let L := E.filter (fun f => v ∉ f ∧ ∀ y ∈ f, {v, y} ∈ E)
    deg L x = ((triOf E).filter (fun t => {v, x} ⊆ t)).card := by
  intro L
  unfold deg
  refine Finset.card_bij (fun f _ => insert v f) ?_ ?_ ?_
  · intro f hf
    obtain ⟨hfL, hxf⟩ := mem_filter.mp hf
    obtain ⟨hfE, hvf, hlinks⟩ := mem_filter.mp hfL
    refine mem_filter.mpr ⟨(insert_mem_triOf hvf (hG f hfE)).mpr ⟨hfE, hlinks⟩, ?_⟩
    intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with hwv | hwx
    · rw [hwv]; exact mem_insert_self v f
    · rw [hwx]; exact mem_insert_of_mem hxf
  · intro f₁ hf1 f₂ hf2 heq
    have hv1 : v ∉ f₁ := (mem_filter.mp (mem_filter.mp hf1).1).2.1
    have hv2 : v ∉ f₂ := (mem_filter.mp (mem_filter.mp hf2).1).2.1
    have h1 : (insert v f₁).erase v = f₁ := Finset.erase_insert hv1
    have h2 : (insert v f₂).erase v = f₂ := Finset.erase_insert hv2
    rw [← h1, ← h2, heq]
  · intro t ht
    obtain ⟨htTri, hvxt⟩ := mem_filter.mp ht
    obtain ⟨ht3, ht_sub⟩ := mem_triOf_iff.mp htTri
    have hvt : v ∈ t := hvxt (by simp)
    have hxt : x ∈ t := hvxt (by simp)
    let f := t.erase v
    have hvf : v ∉ f := notMem_erase v t
    have hf2 : f.card = 2 := by rw [Finset.card_erase_of_mem hvt, ht3]
    have hft : insert v f = t := Finset.insert_erase hvt
    have hf_props := (insert_mem_triOf hvf hf2).mp (hft.symm ▸ htTri)
    refine ⟨f, mem_filter.mpr ⟨mem_filter.mpr ⟨hf_props.1, hvf, hf_props.2⟩, mem_erase.mpr ⟨hxv, hxt⟩⟩, hft⟩

lemma tuza_four_degenerate_main (E : Finset (Finset V))
    (hG : IsGraph E)
    (h4 : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S,
      ((highTriEdges E).filter (fun e => v ∈ e ∧ e ⊆ S)).card ≤ 4) :
    ∃ (P : Finset (Finset V)) (B : Finset (Finset V)),
      P ⊆ triOf E ∧
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) ∧
      B ⊆ E ∧ (∀ t ∈ triOf E, ∃ e ∈ B, e ⊆ t) ∧
      B.card ≤ 2 * P.card := by
  classical
  induction hcard : E.card using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    by_cases hEne : E.Nonempty
    · by_cases hdeg0 : ∃ e ∈ E, ((triOf E).filter (fun t => e ⊆ t)).card = 0
      · -- Case 1: edge e lies in 0 triangles; delete e and apply IH
        obtain ⟨e, heE, he0⟩ := hdeg0
        let E' := E.erase e
        have hE'sub : E' ⊆ E := erase_subset e E
        have hE'card : E'.card < n := by rw [← hcard, Finset.card_erase_of_mem heE]; exact Nat.sub_lt (Finset.card_pos.mpr hEne) (by omega)
        obtain ⟨P', B', hP'sub, hP'disj, hB'sub, hB'cov, hcard'⟩ :=
          ih E'.card hE'card E' (fun f hf => hG f (hE'sub hf)) (four_deg_mono hE'sub h4) rfl
        have htri_eq : triOf E' = triOf E := by
          refine Finset.Subset.antisymm (triOf_mono hE'sub) ?_
          intro t ht
          rw [mem_triOf_iff] at ht ⊢
          refine ⟨ht.1, fun f hf => mem_erase.mpr ⟨?_, ht.2 hf⟩⟩
          intro hfe; subst hfe
          have : t ∈ (triOf E).filter (fun u => f ⊆ u) :=
            mem_filter.mpr ⟨mem_triOf_iff.mpr ht, (mem_powersetCard.mp hf).1⟩
          have hpos : 0 < ((triOf E).filter (fun u => f ⊆ u)).card := Finset.card_pos.mpr ⟨t, this⟩
          omega
        exact ⟨P', B', hP'sub.trans (triOf_mono hE'sub), hP'disj, hB'sub.trans hE'sub,
          fun t ht => hB'cov t (htri_eq.symm ▸ ht), hcard'⟩
      · by_cases hdeg1 : ∃ e ∈ E, ((triOf E).filter (fun t => e ⊆ t)).card = 1
        · -- Case 2: edge e lies in a unique triangle t; delete all 3 edges of t
          obtain ⟨e, heE, he1⟩ := hdeg1
          obtain ⟨t, ht_eq⟩ := Finset.card_eq_one.mp he1
          have ht_mem : t ∈ (triOf E).filter (fun u => e ⊆ u) := by rw [ht_eq]; simp
          obtain ⟨htTri, het⟩ := mem_filter.mp ht_mem
          obtain ⟨ht3, ht_sub⟩ := mem_triOf_iff.mp htTri
          have he_in_t2 : e ∈ t.powersetCard 2 := mem_powersetCard.mpr ⟨het, hG e heE⟩
          let E' := E \ t.powersetCard 2
          have hE'sub : E' ⊆ E := sdiff_subset
          have hE'lt : E'.card < n := by
            rw [← hcard]
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hE'sub, ?_⟩)
            intro hEq
            have : e ∈ E' := hEq ▸ heE
            exact (mem_sdiff.mp this).2 he_in_t2
          obtain ⟨P', B', hP'sub, hP'disj, hB'sub, hB'cov, hcard'⟩ :=
            ih E'.card hE'lt E' (fun f hf => hG f (hE'sub hf)) (four_deg_mono hE'sub h4) rfl
          let B0 := (t.powersetCard 2).erase e
          have hB0_card : B0.card = 2 := by
            rw [Finset.card_erase_of_mem he_in_t2, Finset.card_powersetCard, ht3]; decide
          have ht_not_P' : t ∉ P' := fun hm => by
            have hsub' := (mem_triOf_iff.mp (hP'sub hm)).2
            exact (mem_sdiff.mp (hsub' he_in_t2)).2 he_in_t2
          let P := insert t P'
          let B := B' ∪ B0
          refine ⟨P, B, ?_, ?_, ?_, ?_, ?_⟩
          · intro u hu; simp only [P, mem_insert] at hu
            rcases hu with rfl | hu'
            · exact htTri
            · exact triOf_mono hE'sub (hP'sub hu')
          · intro u hu w hw huw; simp only [P, mem_insert] at hu hw
            rcases hu with rfl | hu' <;> rcases hw with rfl | hw'
            · exact False.elim (huw rfl)
            · refine inter_card_le_one_of_disj_edges ?_
              rw [Finset.disjoint_left]; intro f hf1 hf2
              exact (mem_sdiff.mp ((mem_triOf_iff.mp (hP'sub hw')).2 hf2)).2 hf1
            · refine inter_card_le_one_of_disj_edges ?_
              rw [Finset.disjoint_right]; intro f hf1 hf2
              exact (mem_sdiff.mp ((mem_triOf_iff.mp (hP'sub hu')).2 hf2)).2 hf1
            · exact hP'disj u hu' w hw' huw
          · exact union_subset (hB'sub.trans hE'sub) ((erase_subset _ _).trans ht_sub)
          · intro u hu
            by_cases hu' : u ∈ triOf E'
            · obtain ⟨f, hfB', hfu⟩ := hB'cov u hu'
              exact ⟨f, mem_union_left _ hfB', hfu⟩
            · have hnot_sub : ¬ u.powersetCard 2 ⊆ E' := fun hs =>
                hu' (mem_triOf_iff.mpr ⟨(mem_triOf_iff.mp hu).1, hs⟩)
              obtain ⟨f, hfu2, hfnotE'⟩ : ∃ f ∈ u.powersetCard 2, f ∉ E' := by
                by_contra hall; push Not at hall; exact hnot_sub hall
              have hfE : f ∈ E := (mem_triOf_iff.mp hu).2 hfu2
              have hft2 : f ∈ t.powersetCard 2 := by
                by_contra hno; exact hfnotE' (mem_sdiff.mpr ⟨hfE, hno⟩)
              by_cases hfe : f = e
              · have hu_in : u ∈ (triOf E).filter (fun w => e ⊆ w) :=
                  mem_filter.mpr ⟨hu, hfe ▸ (mem_powersetCard.mp hfu2).1⟩
                rw [ht_eq, mem_singleton] at hu_in
                subst hu_in
                obtain ⟨g, hgB0⟩ := Finset.card_pos.mp (by omega : 0 < B0.card)
                exact ⟨g, mem_union_right _ hgB0, (mem_powersetCard.mp (mem_of_mem_erase hgB0)).1⟩
              · exact ⟨f, mem_union_right _ (mem_erase.mpr ⟨hfe, hft2⟩), (mem_powersetCard.mp hfu2).1⟩
          · have hPcard : P.card = P'.card + 1 := Finset.card_insert_of_notMem ht_not_P'
            have hBcard : B.card ≤ B'.card + B0.card := Finset.card_union_le B' B0
            omega
        · -- Case 3: every edge in E lies in at least 2 triangles!
          push Not at hdeg0 hdeg1
          have htri_ge2 : ∀ e ∈ E, 2 ≤ ((triOf E).filter (fun t => e ⊆ t)).card := by
            intro e he; have h0 := hdeg0 e he; have h1 := hdeg1 e he; omega
          have hsupp_ne : (supp E).Nonempty := by
            obtain ⟨e, heE⟩ := hEne
            obtain ⟨x, _, _, rfl⟩ := Finset.card_eq_two.mp (hG e heE)
            exact ⟨x, mem_supp_iff.mpr ⟨_, heE, by simp⟩⟩
          obtain ⟨v, hvS, hv4⟩ := h4 (supp E) hsupp_ne
          let L := E.filter (fun f => v ∉ f ∧ ∀ x ∈ f, {v, x} ∈ E)
          have hLG : IsGraph L := fun f hf => hG f (mem_filter.mp hf).1
          have hLne : L.Nonempty := by
            obtain ⟨e, heE, hve⟩ := mem_supp_iff.mp hvS
            have h2 := htri_ge2 e heE
            obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < ((triOf E).filter (fun t => e ⊆ t)).card)
            obtain ⟨htTri, het⟩ := mem_filter.mp ht
            have hvt : v ∈ t := het hve
            let f := t.erase v
            have hvf : v ∉ f := notMem_erase v t
            have hf2 : f.card = 2 := by rw [Finset.card_erase_of_mem hvt, (mem_triOf_iff.mp htTri).1]
            have hpr := (insert_mem_triOf hvf hf2).mp (by rwa [Finset.insert_erase hvt])
            exact ⟨f, mem_filter.mpr ⟨hpr.1, hvf, hpr.2⟩⟩
          have hLdeg2 : ∀ x ∈ supp L, 2 ≤ deg L x := by
            intro x hx
            obtain ⟨f, hfL, hxf⟩ := mem_supp_iff.mp hx
            obtain ⟨_, hvf, hlinks⟩ := mem_filter.mp hfL
            have hxv : x ≠ v := fun h' => hvf (h' ▸ hxf)
            have hvxE : {v, x} ∈ E := hlinks x hxf
            rw [tri_on_edge_eq_link_deg hG hxv hvxE]
            exact htri_ge2 {v, x} hvxE
          have hLH4 : (high L).card ≤ 4 := by
            have hcard_le : (high L).card ≤ ((highTriEdges E).filter (fun e => v ∈ e ∧ e ⊆ supp E)).card := by
              refine Finset.card_le_card_of_injOn (fun x => ({v, x} : Finset V)) ?_ ?_
              · intro x hx
                obtain ⟨hxL, h3⟩ := mem_filter.mp hx
                obtain ⟨f, hfL, hxf⟩ := mem_supp_iff.mp hxL
                obtain ⟨_, hvf, hlinks⟩ := mem_filter.mp hfL
                have hxv : x ≠ v := fun h' => hvf (h' ▸ hxf)
                have hvxE : {v, x} ∈ E := hlinks x hxf
                rw [tri_on_edge_eq_link_deg hG hxv hvxE] at h3
                refine mem_filter.mpr ⟨mem_filter.mpr ⟨hvxE, h3⟩, by simp, ?_⟩
                intro w hw; exact mem_supp_iff.mpr ⟨{v, x}, hvxE, hw⟩
              · intro x₁ hx1 x₂ hx2 heq
                dsimp only at heq
                have hx1v : x₁ ≠ v := by
                  obtain ⟨f, hfL, hxf⟩ := mem_supp_iff.mp (mem_filter.mp hx1).1
                  exact fun h' => (mem_filter.mp hfL).2.1 (h' ▸ hxf)
                have hx1_in : x₁ ∈ ({v, x₂} : Finset V) := by rw [← heq]; simp
                simp only [mem_insert, mem_singleton] at hx1_in
                exact hx1_in.resolve_left hx1v
            exact hcard_le.trans hv4
          -- Apply four_high_link_anchors to link L
          obtain ⟨M, C, hMne, hMsub, hCsub, hCcard, hMmatch, hMcov⟩ :=
            four_high_link_anchors L hLne hLG hLdeg2 hLH4
          let P0 := M.image (insert v)
          let E0 := M ∪ (supp M).image (fun x => ({v, x} : Finset V))
          let B0 := M ∪ C.image (fun c => ({v, c} : Finset V))
          let E' := E \ E0
          have hE'sub : E' ⊆ E := sdiff_subset
          have hM_sub_E : M ⊆ E := hMsub.trans (filter_subset _ _)
          have hE'lt : E'.card < n := by
            rw [← hcard]
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hE'sub, ?_⟩)
            intro hEq
            obtain ⟨f, hfM⟩ := hMne
            have : f ∈ E' := hEq ▸ hM_sub_E hfM
            exact (mem_sdiff.mp this).2 (mem_union_left _ hfM)
          obtain ⟨P', B', hP'sub, hP'disj, hB'sub, hB'cov, hcard'⟩ :=
            ih E'.card hE'lt E' (fun f hf => hG f (hE'sub hf)) (four_deg_mono hE'sub h4) rfl
          have hP0_card : P0.card = M.card := by
            refine Finset.card_image_of_injOn ?_
            intro f₁ hf1 f₂ hf2 heq
            have hv1 : v ∉ f₁ := (mem_filter.mp (hMsub hf1)).2.1
            have hv2 : v ∉ f₂ := (mem_filter.mp (hMsub hf2)).2.1
            have h1 : (insert v f₁).erase v = f₁ := Finset.erase_insert hv1
            have h2 : (insert v f₂).erase v = f₂ := Finset.erase_insert hv2
            rw [← h1, ← h2, heq]
          have hP0_edges_E0 : ∀ f ∈ M, (insert v f).powersetCard 2 ⊆ E0 := by
            intro f hfM e he
            obtain ⟨hesub, he2⟩ := mem_powersetCard.mp he
            have hvf : v ∉ f := (mem_filter.mp (hMsub hfM)).2.1
            by_cases hve : v ∈ e
            · obtain ⟨x, hxv, rfl⟩ := other_of_mem_edge he2 hve
              have hxf : x ∈ f := (mem_insert.mp (hesub (by simp))).resolve_left hxv
              exact mem_union_right _ (mem_image.mpr ⟨x, mem_supp_iff.mpr ⟨f, hfM, hxf⟩, rfl⟩)
            · have hef : e ⊆ f := fun w hw => (mem_insert.mp (hesub hw)).resolve_left (fun h' => hve (h' ▸ hw))
              have heq : e = f := Finset.eq_of_subset_of_card_le hef (by rw [he2, hLG f (hMsub hfM)])
              exact mem_union_left _ (heq ▸ hfM)
          have hP'_disj_P0 : Disjoint P' P0 := by
            rw [Finset.disjoint_right]
            intro t htP0 htP'
            obtain ⟨f, hfM, rfl⟩ := mem_image.mp htP0
            have hf_in : f ∈ (insert v f).powersetCard 2 :=
              mem_powersetCard.mpr ⟨subset_insert v f, hLG f (hMsub hfM)⟩
            have hfE' : f ∈ E' := (mem_triOf_iff.mp (hP'sub htP')).2 hf_in
            exact (mem_sdiff.mp hfE').2 (mem_union_left _ hfM)
          let P := P' ∪ P0
          let B := B' ∪ B0
          refine ⟨P, B, ?_, ?_, ?_, ?_, ?_⟩
          · refine union_subset (hP'sub.trans (triOf_mono hE'sub)) ?_
            intro t ht; obtain ⟨f, hfM, rfl⟩ := mem_image.mp ht
            obtain ⟨hfE, hvf, hlinks⟩ := mem_filter.mp (hMsub hfM)
            exact (insert_mem_triOf hvf (hG f hfE)).mpr ⟨hfE, hlinks⟩
          · intro t ht u hu htu
            rcases mem_union.mp ht with ht' | ht0 <;> rcases mem_union.mp hu with hu' | hu0
            · exact hP'disj t ht' u hu' htu
            · obtain ⟨f, hfM, rfl⟩ := mem_image.mp hu0
              refine inter_card_le_one_of_disj_edges ?_
              rw [Finset.disjoint_left]; intro e he1 he2
              exact (mem_sdiff.mp ((mem_triOf_iff.mp (hP'sub ht')).2 he1)).2 (hP0_edges_E0 f hfM he2)
            · obtain ⟨f, hfM, rfl⟩ := mem_image.mp ht0
              refine inter_card_le_one_of_disj_edges ?_
              rw [Finset.disjoint_right]; intro e he1 he2
              exact (mem_sdiff.mp ((mem_triOf_iff.mp (hP'sub hu')).2 he1)).2 (hP0_edges_E0 f hfM he2)
            · obtain ⟨f₁, hf1, rfl⟩ := mem_image.mp ht0
              obtain ⟨f₂, hf2, rfl⟩ := mem_image.mp hu0
              have hf12 : f₁ ≠ f₂ := fun h' => htu (by rw [h'])
              have hdj : Disjoint f₁ f₂ := hMmatch f₁ hf1 f₂ hf2 hf12
              have hinter : insert v f₁ ∩ insert v f₂ = {v} := by
                ext w; simp only [mem_inter, mem_insert, mem_singleton]
                constructor
                · rintro ⟨hwv | hw1, hwv2 | hw2⟩
                  · exact hwv
                  · exact hwv
                  · exact hwv2
                  · exact False.elim (Finset.disjoint_left.mp hdj hw1 hw2)
                · rintro rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩
              rw [hinter, card_singleton]
          · refine union_subset (hB'sub.trans hE'sub) (union_subset hM_sub_E ?_)
            intro e he; obtain ⟨c, hcC, rfl⟩ := mem_image.mp he
            obtain ⟨f, hfL, hcf⟩ := mem_supp_iff.mp (hCsub hcC)
            exact (mem_filter.mp hfL).2.2 c hcf
          · intro t htTri
            by_cases ht' : t ∈ triOf E'
            · obtain ⟨e, heB', het⟩ := hB'cov t ht'
              exact ⟨e, mem_union_left _ heB', het⟩
            · have hnot_sub : ¬ t.powersetCard 2 ⊆ E' := fun hs =>
                ht' (mem_triOf_iff.mpr ⟨(mem_triOf_iff.mp htTri).1, hs⟩)
              obtain ⟨e, het2, henotE'⟩ : ∃ e ∈ t.powersetCard 2, e ∉ E' := by
                by_contra hall; push Not at hall; exact hnot_sub hall
              have heE : e ∈ E := (mem_triOf_iff.mp htTri).2 het2
              have heE0 : e ∈ E0 := by
                by_contra hno; exact henotE' (mem_sdiff.mpr ⟨heE, hno⟩)
              rcases mem_union.mp heE0 with heM | heSp
              · exact ⟨e, mem_union_right _ (mem_union_left _ heM), (mem_powersetCard.mp het2).1⟩
              · obtain ⟨x, hxM, rfl⟩ := mem_image.mp heSp
                have hvt : v ∈ t := (mem_powersetCard.mp het2).1 (by simp)
                have hxt : x ∈ t := (mem_powersetCard.mp het2).1 (by simp)
                have hxv : x ≠ v := by
                  obtain ⟨g, hgM, hxg⟩ := mem_supp_iff.mp hxM
                  exact fun h' => (mem_filter.mp (hMsub hgM)).2.1 (h' ▸ hxg)
                let f := t.erase v
                have hvf : v ∉ f := notMem_erase v t
                have hf2 : f.card = 2 := by rw [Finset.card_erase_of_mem hvt, (mem_triOf_iff.mp htTri).1]
                have hpr := (insert_mem_triOf hvf hf2).mp (by rwa [Finset.insert_erase hvt])
                have hfL : f ∈ L := mem_filter.mpr ⟨hpr.1, hvf, hpr.2⟩
                by_cases hfM : f ∈ M
                · exact ⟨f, mem_union_right _ (mem_union_left _ hfM), erase_subset v t⟩
                · have hmeet : (f ∩ supp M).Nonempty := ⟨x, mem_inter.mpr ⟨mem_erase.mpr ⟨hxv, hxt⟩, hxM⟩⟩
                  obtain ⟨c, hc⟩ := hMcov f (mem_sdiff.mpr ⟨hfL, hfM⟩) hmeet
                  obtain ⟨hcf, hcC⟩ := mem_inter.mp hc
                  refine ⟨{v, c}, mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨c, hcC, rfl⟩)), ?_⟩
                  intro w hw; simp only [mem_insert, mem_singleton] at hw
                  rcases hw with rfl | rfl
                  · exact hvt
                  · exact mem_of_mem_erase hcf
          · have hPcard : P.card = P'.card + M.card := by
              rw [Finset.card_union_of_disjoint hP'_disj_P0, hP0_card]
            have hB0_card : B0.card ≤ M.card + C.card :=
              (Finset.card_union_le M _).trans (Nat.add_le_add_left Finset.card_image_le _)
            have hBcard : B.card ≤ B'.card + B0.card := Finset.card_union_le B' B0
            omega
    · -- Base case: E = ∅, take P = ∅, B = ∅
      rw [Finset.not_nonempty_iff_eq_empty] at hEne
      subst hEne
      refine ⟨∅, ∅, empty_subset _, by simp, empty_subset _, ?_, by simp⟩
      intro t ht
      obtain ⟨ht3, hsub⟩ := mem_triOf_iff.mp ht
      obtain ⟨e, he⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ t.card)
      have := hsub (mem_powersetCard.mpr he)
      exact False.elim (notMem_empty _ this)

end MainInduction

end TuzaFourDegenerateAux

theorem Conjectures.Erdos.TuzaFourDegenerateHighEdges : (by
  classical
  exact ∀ {V : Type} [Fintype V] [DecidableEq V]
    (E : Finset (Finset V)),
    let tri := fun D : Finset (Finset V) =>
      ((Finset.univ : Finset V).powersetCard 3).filter (fun t => t.powersetCard 2 ⊆ D)
    let H := E.filter (fun e => 3 ≤ ((tri E).filter (fun t => e ⊆ t)).card)
    (∀ e ∈ E, e.card = 2) →
    (∀ S : Finset V, S.Nonempty → ∃ v ∈ S,
      (H.filter (fun e => v ∈ e ∧ e ⊆ S)).card ≤ 4) →
    ∃ (P : Finset (Finset V)) (B : Finset (Finset V)),
      P ⊆ tri E ∧
      (∀ t ∈ P, ∀ u ∈ P, t ≠ u → (t ∩ u).card ≤ 1) ∧
      B ⊆ E ∧ (∀ t ∈ tri E, ∃ e ∈ B, e ⊆ t) ∧
      B.card ≤ 2 * P.card) := by
  intro V _ _ E tri H hG h4
  exact TuzaFourDegenerateAux.tuza_four_degenerate_main E hG h4
