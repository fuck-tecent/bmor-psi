import Conjectures.BrownianBuriedPoints.ThinSeam.Baire

namespace BrownianBuriedPointsThinSeam

noncomputable section

open Set Filter Topology
open scoped Classical

/-! ### General closed-map quotient lemmas -/

lemma t2Space_of_closedMap_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] {q : X → Y}
    (hsurj : Function.Surjective q) (hcont : Continuous q) (hcl : IsClosedMap q) :
    T2Space Y := by
  refine ⟨fun y₁ y₂ hne => ?_⟩
  obtain ⟨x₁, rfl⟩ := hsurj y₁
  obtain ⟨x₂, rfl⟩ := hsurj y₂
  have hcl1 : IsClosed (q ⁻¹' {q x₁}) := by
    have hs : IsClosed ({q x₁} : Set Y) := by
      rw [← Set.image_singleton]
      exact hcl _ isClosed_singleton
    exact hs.preimage hcont
  have hcl2 : IsClosed (q ⁻¹' {q x₂}) := by
    have hs : IsClosed ({q x₂} : Set Y) := by
      rw [← Set.image_singleton]
      exact hcl _ isClosed_singleton
    exact hs.preimage hcont
  have hdisj : Disjoint (q ⁻¹' {q x₁}) (q ⁻¹' {q x₂}) :=
    Set.disjoint_left.mpr fun x hx1 hx2 => hne ((Set.mem_singleton_iff.mp hx1).symm.trans hx2)
  obtain ⟨U₁, U₂, hU₁, hU₂, hsub1, hsub2, hdisjU⟩ := normal_separation hcl1 hcl2 hdisj
  refine ⟨(q '' U₁ᶜ)ᶜ, (q '' U₂ᶜ)ᶜ, (hcl _ hU₁.isClosed_compl).isOpen_compl,
    (hcl _ hU₂.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · intro hmem
    obtain ⟨x, hx, hqx⟩ := hmem
    exact hx (hsub1 hqx)
  · intro hmem
    obtain ⟨x, hx, hqx⟩ := hmem
    exact hx (hsub2 hqx)
  · refine Set.disjoint_left.mpr fun y hy1 hy2 => ?_
    obtain ⟨x, rfl⟩ := hsurj y
    have hx1 : x ∈ U₁ := by by_contra h; exact hy1 ⟨x, h, rfl⟩
    have hx2 : x ∈ U₂ := by by_contra h; exact hy2 ⟨x, h, rfl⟩
    exact Set.disjoint_left.mp hdisjU hx1 hx2

lemma secondCountable_of_closedMap_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] [SecondCountableTopology X] {q : X → Y}
    (hsurj : Function.Surjective q) (hcont : Continuous q) (hcl : IsClosedMap q) :
    SecondCountableTopology Y := by
  have : T2Space Y := t2Space_of_closedMap_compact hsurj hcont hcl
  by_cases hX : Nonempty X
  · obtain ⟨x0⟩ := hX
    obtain ⟨B, hB_cnt, _, hB_basis⟩ := TopologicalSpace.exists_countable_basis X
    obtain ⟨W0, hW0B, _, _⟩ := hB_basis.mem_nhds_iff.mp (isOpen_univ.mem_nhds (Set.mem_univ x0))
    have : Nonempty B := ⟨⟨W0, hW0B⟩⟩
    have : Countable B := hB_cnt.to_subtype
    obtain ⟨f, hf⟩ := exists_surjective_nat B
    let g : ℕ → Set X := fun n => (f n).1
    have hg_mem : ∀ n, g n ∈ B := fun n => (f n).2
    have hg_op : ∀ n, IsOpen (g n) := fun n => hB_basis.isOpen (hg_mem n)
    let C : Set (Set Y) := Set.range fun S : Finset ℕ => (q '' (⋃ n ∈ S, g n)ᶜ)ᶜ
    have hC_cnt : C.Countable := Set.countable_range _
    have hC_basis : TopologicalSpace.IsTopologicalBasis C := by
      refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
      · rintro _ ⟨S, rfl⟩
        exact (hcl _ (isOpen_biUnion fun n _ => hg_op n).isClosed_compl).isOpen_compl
      · intro y U hyU hU
        have hfib_cl : IsClosed (q ⁻¹' {y}) := isClosed_singleton.preimage hcont
        have hfib_comp : IsCompact (q ⁻¹' {y}) := hfib_cl.isCompact
        have hcov : q ⁻¹' {y} ⊆ ⋃ n ∈ { n : ℕ | g n ⊆ q ⁻¹' U }, g n := by
          intro x hx
          have hxU : x ∈ q ⁻¹' U := by
            change q x ∈ U
            rw [Set.mem_singleton_iff.mp hx]
            exact hyU
          obtain ⟨W, hWB, hxW, hWU⟩ := hB_basis.mem_nhds_iff.mp ((hU.preimage hcont).mem_nhds hxU)
          obtain ⟨n, hn⟩ := hf ⟨W, hWB⟩
          have hgn : g n = W := congrArg Subtype.val hn
          exact Set.mem_biUnion (hgn ▸ hWU) (hgn ▸ hxW)
        obtain ⟨F, hF_sub, hF_fin, hF_cov⟩ :=
          hfib_comp.elim_finite_subcover_image (c := g) (fun n _ => hg_op n) hcov
        let S : Finset ℕ := hF_fin.toFinset
        refine ⟨(q '' (⋃ n ∈ S, g n)ᶜ)ᶜ, ⟨S, rfl⟩, ?_, ?_⟩
        · intro hmem
          obtain ⟨x, hx, hqx⟩ := hmem
          have hxin : x ∈ ⋃ n ∈ F, g n := hF_cov hqx
          obtain ⟨n, hnF, hxn⟩ := Set.mem_iUnion₂.mp hxin
          exact hx (Set.mem_biUnion (hF_fin.mem_toFinset.mpr hnF) hxn)
        · intro y' hy'
          obtain ⟨x', rfl⟩ := hsurj y'
          have hx'_mem : x' ∈ ⋃ n ∈ S, g n := by
            by_contra hnot
            exact hy' ⟨x', hnot, rfl⟩
          obtain ⟨n, hnS, hx'n⟩ := Set.mem_iUnion₂.mp hx'_mem
          have hnF : n ∈ F := hF_fin.mem_toFinset.mp hnS
          exact hF_sub hnF hx'n
    exact hC_basis.secondCountableTopology hC_cnt
  · have : IsEmpty X := not_nonempty_iff.mp hX
    have : IsEmpty Y := ⟨fun y => let ⟨x, _⟩ := hsurj y; IsEmpty.false x⟩
    infer_instance

lemma isGδ_image_of_closedMap_saturated {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {q : X → Y} (hsurj : Function.Surjective q) (hcl : IsClosedMap q)
    {E : Set X} (hE : IsGδ E) (hsat : q ⁻¹' (q '' E) = E) :
    IsGδ (q '' E) := by
  rcases hE with ⟨S, hS_op, hS_cnt, hSeq⟩
  have heq : q '' E = ⋂ U ∈ S, (q '' Uᶜ)ᶜ := by
    ext y
    simp only [Set.mem_iInter, Set.mem_compl_iff]
    constructor
    · rintro ⟨x, hxE, rfl⟩ U hU ⟨x', hx'U, hqx⟩
      have hx'E : x' ∈ E := by
        rw [← hsat]
        exact ⟨x, hxE, hqx.symm⟩
      rw [hSeq] at hx'E
      exact hx'U (hx'E U hU)
    · intro h
      obtain ⟨x, rfl⟩ := hsurj y
      refine ⟨x, ?_, rfl⟩
      rw [hSeq]
      intro U hU
      by_contra hxU
      exact h U hU ⟨x, hxU, rfl⟩
  rw [heq]
  exact IsGδ.biInter_of_isOpen hS_cnt fun U hU => (hcl _ (hS_op U hU).isClosed_compl).isOpen_compl

/-! ### The strip, collapsed solenoid `H0`, and its quotient topology -/

abbrev Strip := Cant × Set.Icc (0 : ℝ) 1

def stripVal (p : Strip) : Cant × ℝ := (p.1, p.2.1)

lemma continuous_stripVal : Continuous stripVal :=
  continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

lemma stripVal_injective : Function.Injective stripVal := by
  rintro ⟨x₁, ⟨y₁, hy₁⟩⟩ ⟨x₂, ⟨y₂, hy₂⟩⟩ h
  have h1 : x₁ = x₂ := congrArg Prod.fst h
  have h2 : y₁ = y₂ := congrArg Prod.snd h
  subst h1; subst h2; rfl

abbrev AddedIdx := Σ t : ℕ, Fin (addedAt t).length

def R0 (p q : Strip) : Prop :=
  p = q ∨
  (p.2.1 = 1 ∧ q.2.1 = 0 ∧ q.1 = odo p.1) ∨
  (p.2.1 = 0 ∧ q.2.1 = 1 ∧ p.1 = odo q.1) ∨
  ∃ idx : AddedIdx,
    stripVal p ∈ patchD (getPatch (Sum.inr idx)) ∧
    stripVal q ∈ patchD (getPatch (Sum.inr idx))

private lemma patchD_y_pos_lt_one {i : PIdx} {p : Strip}
    (hp : stripVal p ∈ patchD (getPatch i)) : 0 < p.2.1 ∧ p.2.1 < 1 := by
  have hbox := (patchDplus_sub_box (getPatch i) (patchD_sub_Dplus _ hp)).2
  exact ⟨lt_trans (getPatch i).hlo hbox.1, lt_trans hbox.2 (getPatch i).hhi⟩

lemma equivalence_R0 : Equivalence R0 := by
  refine ⟨fun p => Or.inl rfl, ?_, ?_⟩
  · rintro p q (rfl | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨idx, hp, hq⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1, h3⟩))
    · exact Or.inr (Or.inl ⟨h2, h1, h3⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨idx, hq, hp⟩))
  · rintro p q r hpq hqr
    rcases hpq with rfl | ⟨hp1, hq0, hq1⟩ | ⟨hp0, hq1, hp1⟩ | ⟨idx1, hp1, hq1⟩
    · exact hqr
    · rcases hqr with rfl | ⟨hq1', _, _⟩ | ⟨_, hr1, hqr1⟩ | ⟨idx2, hq2, _⟩
      · exact Or.inr (Or.inl ⟨hp1, hq0, hq1⟩)
      · linarith
      · left
        have hx : p.1 = r.1 := by
          have : odo p.1 = odo r.1 := hq1.symm.trans hqr1
          rw [← odoInv_odo p.1, ← odoInv_odo r.1, this]
        exact stripVal_injective (Prod.ext hx (hp1.trans hr1.symm))
      · linarith [(patchD_y_pos_lt_one hq2).1]
    · rcases hqr with rfl | ⟨_, hr0, hr1⟩ | ⟨hq0', _, _⟩ | ⟨idx2, hq2, _⟩
      · exact Or.inr (Or.inr (Or.inl ⟨hp0, hq1, hp1⟩))
      · left
        exact stripVal_injective (Prod.ext (hp1.trans hr1.symm) (hp0.trans hr0.symm))
      · linarith
      · linarith [(patchD_y_pos_lt_one hq2).2]
    · rcases hqr with rfl | ⟨hq1', _, _⟩ | ⟨hq0', _, _⟩ | ⟨idx2, hq2, hr2⟩
      · exact Or.inr (Or.inr (Or.inr ⟨idx1, hp1, hq1⟩))
      · linarith [(patchD_y_pos_lt_one hq1).2]
      · linarith [(patchD_y_pos_lt_one hq1).1]
      · have heq : idx1 = idx2 := by
          by_contra hne
          have hdisj := getPatch_disjoint (i := Sum.inr idx1) (j := Sum.inr idx2)
            (fun h => hne (Sum.inr.inj h))
          exact Set.disjoint_left.mp hdisj (patchD_sub_Dplus _ hq1) (patchD_sub_Dplus _ hq2)
        subst heq
        exact Or.inr (Or.inr (Or.inr ⟨idx1, hp1, hr2⟩))

private def setoidH0 : Setoid Strip := ⟨R0, equivalence_R0⟩

def H0 : Type := Quot R0

def q0 : Strip → H0 := Quot.mk R0

instance : TopologicalSpace H0 := TopologicalSpace.coinduced q0 inferInstance

lemma continuous_q0 : Continuous q0 := continuous_coinduced_rng

lemma surjective_q0 : Function.Surjective q0 := Quot.exists_rep

lemma q0_eq_iff (p q : Strip) : q0 p = q0 q ↔ R0 p q :=
  ⟨fun h => @Quotient.exact Strip setoidH0 p q h, Quot.sound⟩

lemma isClosedMap_q0 : IsClosedMap q0 := by
  intro F hF
  rw [← isOpen_compl_iff]
  change IsOpen (q0 ⁻¹' (q0 '' F)ᶜ)
  rw [Set.preimage_compl, isOpen_compl_iff]
  -- Show saturation q0 ⁻¹' (q0 '' F) is closed in Strip
  let F_top : Set Strip := { p : Strip | p.2.1 = 1 ∧ (odo p.1, ⟨0, by norm_num, by norm_num⟩) ∈ F }
  let F_bot : Set Strip := { p : Strip | p.2.1 = 0 ∧ (odoInv p.1, ⟨1, by norm_num, by norm_num⟩) ∈ F }
  let F_patch : Set Strip :=
    ⋃ idx : AddedIdx,
      if (F ∩ stripVal ⁻¹' patchD (getPatch (Sum.inr idx))).Nonempty then
        stripVal ⁻¹' patchD (getPatch (Sum.inr idx))
      else ∅
  have hsat_eq : q0 ⁻¹' (q0 '' F) = (F ∪ F_patch) ∪ F_top ∪ F_bot := by
    ext p
    simp only [Set.mem_preimage, Set.mem_image, q0_eq_iff, Set.mem_union]
    constructor
    · rintro ⟨q, hqF, hqp⟩
      rcases equivalence_R0.symm hqp with rfl | ⟨hp1, hq0, hq_odo⟩ | ⟨hp0, hq1, hp_odo⟩ | ⟨idx, hpD, hqD⟩
      · exact Or.inl (Or.inl (Or.inl hqF))
      · left; right
        refine ⟨hp1, ?_⟩
        have hq_eq : (odo p.1, (⟨0, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) = q :=
          stripVal_injective (Prod.ext hq_odo.symm hq0.symm)
        rwa [hq_eq]
      · right
        refine ⟨hp0, ?_⟩
        have hq_eq : (odoInv p.1, (⟨1, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) = q := by
          refine stripVal_injective (Prod.ext ?_ hq1.symm)
          change odoInv p.1 = q.1
          rw [hp_odo, odoInv_odo]
        rwa [hq_eq]
      · left; left; right
        refine Set.mem_iUnion.mpr ⟨idx, ?_⟩
        have hne : (F ∩ stripVal ⁻¹' patchD (getPatch (Sum.inr idx))).Nonempty := ⟨q, hqF, hqD⟩
        simp only [hne, ↓reduceIte]
        exact hpD
    · rintro (((hpF | hpP) | ⟨hp1, hodoF⟩) | ⟨hp0, hodoF⟩)
      · exact ⟨p, hpF, Or.inl rfl⟩
      · obtain ⟨idx, hidx⟩ := Set.mem_iUnion.mp hpP
        by_cases hne : (F ∩ stripVal ⁻¹' patchD (getPatch (Sum.inr idx))).Nonempty
        · simp only [hne, ↓reduceIte] at hidx
          obtain ⟨q, hqF, hqD⟩ := hne
          exact ⟨q, hqF, Or.inr (Or.inr (Or.inr ⟨idx, hqD, hidx⟩))⟩
        · simp only [hne, ↓reduceIte, Set.mem_empty_iff_false] at hidx
      · exact ⟨(odo p.1, ⟨0, by norm_num, by norm_num⟩), hodoF, Or.inr (Or.inr (Or.inl ⟨rfl, hp1, rfl⟩))⟩
      · exact ⟨(odoInv p.1, ⟨1, by norm_num, by norm_num⟩), hodoF,
          Or.inr (Or.inl ⟨rfl, hp0, (odo_odoInv p.1).symm⟩)⟩
  rw [hsat_eq]
  have hF_top_cl : IsClosed F_top := by
    have h1 : IsClosed { p : Strip | p.2.1 = 1 } :=
      isClosed_singleton.preimage (continuous_subtype_val.comp continuous_snd)
    have h2 : IsClosed { p : Strip | (odo p.1, (⟨0, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) ∈ F } :=
      hF.preimage ((continuous_odo.comp continuous_fst).prodMk continuous_const)
    exact h1.inter h2
  have hF_bot_cl : IsClosed F_bot := by
    have h1 : IsClosed { p : Strip | p.2.1 = 0 } :=
      isClosed_singleton.preimage (continuous_subtype_val.comp continuous_snd)
    have h2 : IsClosed { p : Strip | (odoInv p.1, (⟨1, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) ∈ F } :=
      hF.preimage ((continuous_odoInv.comp continuous_fst).prodMk continuous_const)
    exact h1.inter h2
  have hFp_cl : IsClosed (F ∪ F_patch) := by
    rw [← closure_subset_iff_isClosed]
    intro p hp_cl
    by_cases hpF : p ∈ F
    · exact Or.inl hpF
    · right
      have hF_op : IsOpen Fᶜ := hF.isOpen_compl
      rw [isOpen_prod_iff] at hF_op
      obtain ⟨U1, U2, hU1, hU2, hp1, hp2, hsubF⟩ := hF_op p.1 p.2 hpF
      obtain ⟨N, hN⟩ := mem_nhds_cant_cyl (hU1.mem_nhds hp1)
      have hU2_nhd : U2 ∈ 𝓝 p.2 := hU2.mem_nhds hp2
      rw [nhds_induced] at hU2_nhd
      obtain ⟨V2, hV2_nhd, hV2_sub⟩ := hU2_nhd
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hV2_nhd
      let W_half : Set Strip :=
        { z : Strip | (∀ i < N, z.1 i = p.1 i) ∧ |z.2.1 - p.2.1| < δ / 2 }
      have hW_half_op : IsOpen W_half := by
        have h1 : IsOpen { z : Strip | ∀ i < N, z.1 i = p.1 i } :=
          (isOpen_cyl p.1 N).preimage continuous_fst
        have h2 : IsOpen { z : Strip | |z.2.1 - p.2.1| < δ / 2 } := by
          have heq : { z : Strip | |z.2.1 - p.2.1| < δ / 2 } =
              (fun z : Strip => z.2.1) ⁻¹' Metric.ball p.2.1 (δ / 2) := by
            ext z; simp [Metric.mem_ball, Real.dist_eq]
          rw [heq]
          exact Metric.isOpen_ball.preimage (continuous_subtype_val.comp continuous_snd)
        exact h1.inter h2
      have hpW_half : p ∈ W_half := ⟨fun _ _ => rfl, by simp [half_pos hδ]⟩
      let I_bad : Set AddedIdx :=
        { idx : AddedIdx | (getPatch (Sum.inr idx)).seg.length < N ∨
            δ / 2 ≤ (getPatch (Sum.inr idx)).hi - (getPatch (Sum.inr idx)).lo }
      have hI_fin : I_bad.Finite := getPatch_inr_finite_large N (δ / 2) (half_pos hδ)
      let K_bad : Set Strip := ⋃ idx ∈ I_bad,
        if (F ∩ stripVal ⁻¹' patchD (getPatch (Sum.inr idx))).Nonempty then
          stripVal ⁻¹' patchD (getPatch (Sum.inr idx))
        else ∅
      have hK_bad_cl : IsClosed K_bad := by
        refine hI_fin.isClosed_biUnion fun idx _ => ?_
        split_ifs
        · exact (isClosed_patchD _).preimage continuous_stripVal
        · exact isClosed_empty
      have hsub_K : W_half ∩ (F ∪ F_patch) ⊆ K_bad := by
        rintro z ⟨hzW, hzF | hzP⟩
        · exfalso
          have hz_in : z ∈ U1 ×ˢ U2 := by
            refine ⟨hN hzW.1, hV2_sub (hball ?_)⟩
            rw [Metric.mem_ball, Real.dist_eq]; linarith [hzW.2]
          exact hsubF hz_in hzF
        · obtain ⟨idx, hidx⟩ := Set.mem_iUnion.mp hzP
          by_cases hne : (F ∩ stripVal ⁻¹' patchD (getPatch (Sum.inr idx))).Nonempty
          · simp only [hne, ↓reduceIte] at hidx
            obtain ⟨q, hqF, hqD⟩ := hne
            have hidx_bad : idx ∈ I_bad := by
              by_contra hnot
              change ¬ ((getPatch (Sum.inr idx)).seg.length < N ∨
                  δ / 2 ≤ (getPatch (Sum.inr idx)).hi - (getPatch (Sum.inr idx)).lo) at hnot
              push Not at hnot
              have hlen : N ≤ (getPatch (Sum.inr idx)).seg.length := hnot.1
              have hwidth : (getPatch (Sum.inr idx)).hi - (getPatch (Sum.inr idx)).lo < δ / 2 := hnot.2
              have hq1 : ∀ i < N, q.1 i = p.1 i := fun i hi => by
                have hiL : i < (getPatch (Sum.inr idx)).seg.length := lt_of_lt_of_le hi hlen
                have hq_seg := hqD.1 ⟨i, hiL⟩
                have hz_seg := hidx.1 ⟨i, hiL⟩
                exact hq_seg.trans (hz_seg.symm.trans (hzW.1 i hi))
              have hq_box := (patchDplus_sub_box _ (patchD_sub_Dplus _ hqD)).2
              have hz_box := (patchDplus_sub_box _ (patchD_sub_Dplus _ hidx)).2
              dsimp only [stripVal] at hq_box hz_box
              have hqz : |q.2.1 - z.2.1| < δ / 2 := by
                rw [abs_lt]; constructor <;> linarith [hq_box.1, hq_box.2, hz_box.1, hz_box.2]
              have hqp : |q.2.1 - p.2.1| < δ := by
                have htri : |q.2.1 - p.2.1| ≤ |q.2.1 - z.2.1| + |z.2.1 - p.2.1| := by
                  simpa [sub_add_sub_cancel] using abs_add_le (q.2.1 - z.2.1) (z.2.1 - p.2.1)
                linarith [hzW.2]
              have hq_in : q ∈ U1 ×ˢ U2 := ⟨hN hq1, hV2_sub (hball (by rwa [Metric.mem_ball, Real.dist_eq]))⟩
              exact hsubF hq_in hqF
            refine Set.mem_biUnion hidx_bad ?_
            have hne' : (F ∩ stripVal ⁻¹' patchD (getPatch (Sum.inr idx))).Nonempty := ⟨q, hqF, hqD⟩
            simp only [hne', ↓reduceIte]
            exact hidx
          · simp only [hne, ↓reduceIte, Set.mem_empty_iff_false] at hidx
      have hpK : p ∈ K_bad := by
        rw [← hK_bad_cl.closure_eq, mem_closure_iff]
        intro O hO hpO
        obtain ⟨z, hzOW, hzFP⟩ := mem_closure_iff.mp hp_cl (O ∩ W_half) (hO.inter hW_half_op) ⟨hpO, hpW_half⟩
        exact ⟨z, hzOW.1, hsub_K ⟨hzOW.2, hzFP⟩⟩
      obtain ⟨idx, _, hidx⟩ := Set.mem_iUnion₂.mp hpK
      exact Set.mem_iUnion.mpr ⟨idx, hidx⟩
  exact (hFp_cl.union hF_top_cl).union hF_bot_cl

instance : CompactSpace H0 := by
  rw [← isCompact_univ_iff]
  have heq : (Set.univ : Set H0) = q0 '' Set.univ := by
    ext y; simp [surjective_q0 y]
  rw [heq]
  exact isCompact_univ.image continuous_q0

instance : T2Space H0 :=
  t2Space_of_closedMap_compact surjective_q0 continuous_q0 isClosedMap_q0

instance : SecondCountableTopology H0 :=
  secondCountable_of_closedMap_compact surjective_q0 continuous_q0 isClosedMap_q0

/-! ### Sets in `Strip` and `H0`: saturation, density, and `A0, B0, J0` -/

def X_strip : Set Strip := stripVal ⁻¹' X_core
def U_strip : Set Strip := stripVal ⁻¹' U_open
def V_strip : Set Strip := stripVal ⁻¹' V_open
def P01_strip : Set Strip := stripVal ⁻¹' (patchDplus P₀ ∪ patchDplus P₁)
def J01_strip : Set Strip := stripVal ⁻¹' (patchJ P₀ ∪ patchJ P₁)
def S01_strip : Set Strip := stripVal ⁻¹' (patchS P₀ ∪ patchS P₁)

lemma U_strip_disj_V_strip : Disjoint U_strip V_strip :=
  disjoint_U_open_V_open.preimage stripVal

lemma U_union_V_strip : U_strip ∪ V_strip = P01_stripᶜ := by
  ext p
  change stripVal p ∈ U_open ∪ V_open ↔ stripVal p ∈ (patchDplus P₀ ∪ patchDplus P₁)ᶜ
  rw [union_U_V_eq_compl_P01]

private lemma y01_mem_V_open (x : Cant) (y : ℝ) (hy : y = 0 ∨ y = 1) : (x, y) ∈ V_open := by
  rcases hy with rfl | rfl
  · left
    have hmem : (x, y0Lo x) ∈ patchDplus P₀ := by
      refine ⟨fun i => (Nat.not_lt_zero _ i.2).elim, ?_⟩
      change (x, patchUnscale P₀ (y0Lo x)) ∈ Dplus_base
      have hsc : patchUnscale P₀ (y0Lo x) = hVal x - nextWeight x := by
        unfold y0Lo; exact patchUnscale_scale P₀ _
      rw [hsc]
      by_cases hf : isFin x
      · exact Or.inr ⟨hf, le_rfl, by linarith [nextWeight_pos_of_isFin hf]⟩
      · have h0 : nextWeight x = 0 := by simp [nextWeight, hf]
        rw [h0, sub_zero]; exact Or.inl ⟨hf, rfl⟩
    exact lt_trans P₀.hlo (patchDplus_sub_box P₀ hmem).2.1
  · right
    have hmem : (x, y1Hi x) ∈ patchDplus P₁ := by
      refine ⟨fun i => (Nat.not_lt_zero _ i.2).elim, ?_⟩
      change (x, patchUnscale P₁ (y1Hi x)) ∈ Dplus_base
      have hsc : patchUnscale P₁ (y1Hi x) = hVal x - nextWeight x := by
        unfold y1Hi; exact patchUnscale_scale P₁ _
      rw [hsc]
      by_cases hf : isFin x
      · exact Or.inr ⟨hf, le_rfl, by linarith [nextWeight_pos_of_isFin hf]⟩
      · have h0 : nextWeight x = 0 := by simp [nextWeight, hf]
        rw [h0, sub_zero]; exact Or.inl ⟨hf, rfl⟩
    exact lt_trans (patchDplus_sub_box P₁ hmem).2.2 P₁.hhi

lemma sat_U_strip : q0 ⁻¹' (q0 '' U_strip) = U_strip := by
  ext p
  constructor
  · rintro ⟨q, hqU, hqp⟩
    rw [q0_eq_iff] at hqp
    rcases hqp with rfl | ⟨hq1, _, _⟩ | ⟨hq0, _, _⟩ | ⟨idx, hqD, hpD⟩
    · exact hqU
    · exact (Set.disjoint_left.mp disjoint_U_open_V_open hqU (y01_mem_V_open q.1 q.2.1 (Or.inr hq1))).elim
    · exact (Set.disjoint_left.mp disjoint_U_open_V_open hqU (y01_mem_V_open q.1 q.2.1 (Or.inl hq0))).elim
    · rcases getPatch_inr_side idx.1 idx.2 with hU | hV
      · exact hU (Set.prod_mono_right Set.Ioo_subset_Icc_self (patchDplus_sub_box _ (patchD_sub_Dplus _ hpD)))
      · exact (Set.disjoint_left.mp disjoint_U_open_V_open hqU
          (hV (Set.prod_mono_right Set.Ioo_subset_Icc_self (patchDplus_sub_box _ (patchD_sub_Dplus _ hqD))))).elim
  · exact fun hp => ⟨p, hp, rfl⟩

lemma sat_V_strip : q0 ⁻¹' (q0 '' V_strip) = V_strip := by
  ext p
  constructor
  · rintro ⟨q, hqV, hqp⟩
    rw [q0_eq_iff] at hqp
    rcases hqp with rfl | ⟨_, hp0, _⟩ | ⟨_, hp1, _⟩ | ⟨idx, hqD, hpD⟩
    · exact hqV
    · exact y01_mem_V_open p.1 p.2.1 (Or.inl hp0)
    · exact y01_mem_V_open p.1 p.2.1 (Or.inr hp1)
    · rcases getPatch_inr_side idx.1 idx.2 with hU | hV
      · exact (Set.disjoint_left.mp disjoint_U_open_V_open
          (hU (Set.prod_mono_right Set.Ioo_subset_Icc_self (patchDplus_sub_box _ (patchD_sub_Dplus _ hqD)))) hqV).elim
      · exact hV (Set.prod_mono_right Set.Ioo_subset_Icc_self (patchDplus_sub_box _ (patchD_sub_Dplus _ hpD)))
  · exact fun hp => ⟨p, hp, rfl⟩

lemma sat_X_strip : q0 ⁻¹' (q0 '' X_strip) = X_strip := by
  ext p
  constructor
  · rintro ⟨q, hqX, hqp⟩
    rw [q0_eq_iff] at hqp
    rcases hqp with rfl | ⟨_, hp0, _⟩ | ⟨_, hp1, _⟩ | ⟨idx, hqD, _⟩
    · exact hqX
    · exact boundary_sub_X_core ⟨Set.mem_univ _, Or.inl hp0⟩
    · exact boundary_sub_X_core ⟨Set.mem_univ _, Or.inr hp1⟩
    · exact (Set.disjoint_left.mp (patchD_disjoint_X_core (Sum.inr idx)) hqD hqX).elim
  · exact fun hp => ⟨p, hp, rfl⟩

lemma q0_inj_on_P01_strip {p q : Strip} (hp : p ∈ P01_strip) (heq : q0 p = q0 q) : p = q := by
  rw [q0_eq_iff] at heq
  rcases heq with rfl | ⟨hp1, _, _⟩ | ⟨hp0, _, _⟩ | ⟨idx, hpD, _⟩
  · rfl
  · exfalso
    rcases hp with h0 | h1
    · have hb := (patchDplus_sub_box P₀ h0).2; change p.2.1 ∈ _ at hb; linarith [hb.2, P₀.hhi]
    · have hb := (patchDplus_sub_box P₁ h1).2; change p.2.1 ∈ _ at hb; linarith [hb.2, P₁.hhi]
  · exfalso
    rcases hp with h0 | h1
    · have hb := (patchDplus_sub_box P₀ h0).2; change p.2.1 ∈ _ at hb; linarith [hb.1, P₀.hlo]
    · have hb := (patchDplus_sub_box P₁ h1).2; change p.2.1 ∈ _ at hb; linarith [hb.1, P₁.hlo]
  · exfalso
    rcases hp with h0 | h1
    · exact Set.disjoint_left.mp (getPatch_disjoint (i := Sum.inl 0) (j := Sum.inr idx) Sum.inl_ne_inr) h0
        (patchD_sub_Dplus _ hpD)
    · exact Set.disjoint_left.mp (getPatch_disjoint (i := Sum.inl 1) (j := Sum.inr idx) Sum.inl_ne_inr) h1
        (patchD_sub_Dplus _ hpD)

private lemma mem_closure_U_open_of_P01 {p : Cant × ℝ} (hp : p ∈ patchDplus P₀ ∪ patchDplus P₁) :
    p ∈ closure U_open := by
  rw [mem_closure_iff]
  intro O hO hpO
  rw [isOpen_prod_iff] at hO
  obtain ⟨W, I, hW, hI, hpW, hpI, hsub⟩ := hO p.1 p.2 hpO
  obtain ⟨N, hN⟩ := mem_nhds_cant_cyl (hW.mem_nhds hpW)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI p.2 hpI
  have h15 : (1 / 5 : ℝ) < 2 / 5 ∧ (2 / 5 : ℝ) < 3 / 5 := by norm_num
  have hU_band : ∀ x : Cant, y0Hi x < 2 / 5 ∧ 3 / 5 < y1Lo x := by
    intro x
    have h0 : (x, y0Hi x) ∈ patchDplus P₀ := by
      refine ⟨fun i => (Nat.not_lt_zero _ i.2).elim, ?_⟩
      change (x, patchUnscale P₀ (y0Hi x)) ∈ Dplus_base
      have hsc : patchUnscale P₀ (y0Hi x) = hVal x + nextWeight x := patchUnscale_scale P₀ _
      rw [hsc]
      by_cases hf : isFin x
      · exact Or.inr ⟨hf, by linarith [nextWeight_pos_of_isFin hf], le_rfl⟩
      · have hnw : nextWeight x = 0 := by simp [nextWeight, hf]
        rw [hnw, add_zero]; exact Or.inl ⟨hf, rfl⟩
    have h1 : (x, y1Lo x) ∈ patchDplus P₁ := by
      refine ⟨fun i => (Nat.not_lt_zero _ i.2).elim, ?_⟩
      change (x, patchUnscale P₁ (y1Lo x)) ∈ Dplus_base
      have hsc : patchUnscale P₁ (y1Lo x) = hVal x + nextWeight x := patchUnscale_scale P₁ _
      rw [hsc]
      by_cases hf : isFin x
      · exact Or.inr ⟨hf, by linarith [nextWeight_pos_of_isFin hf], le_rfl⟩
      · have hnw : nextWeight x = 0 := by simp [nextWeight, hf]
        rw [hnw, add_zero]; exact Or.inl ⟨hf, rfl⟩
    exact ⟨(patchDplus_sub_box P₀ h0).2.2, (patchDplus_sub_box P₁ h1).2.1⟩
  let eps := min (δ / 2) (1 / 10)
  have heps_pos : 0 < eps := lt_min (half_pos hδ) (by norm_num)
  have heps_d : eps ≤ δ / 2 := min_le_left _ _
  have heps_10 : eps ≤ 1 / 10 := min_le_right _ _
  have hdrop0 : ∀ x : Cant, patchDrop P₀ x = x := fun x => by ext n; simp [patchDrop, P₀]
  have hdrop1 : ∀ x : Cant, patchDrop P₁ x = x := fun x => by ext n; simp [patchDrop, P₁]
  rcases hp with h0 | h1
  · by_cases hxf : isFin p.1
    · have hy_ge : y0Lo p.1 ≤ p.2 := by
        have habs := abs_le.mp (Dplus_base_y_near_hVal h0.2)
        dsimp only [patchMap] at habs; rw [hdrop0] at habs
        have hlo : y0Lo p.1 = 1 / 5 + (2 / 5 - 1 / 5) * (hVal p.1 - nextWeight p.1) := by
          unfold y0Lo patchScale P₀; simp
        have hp2 : p.2 = 1 / 5 + (2 / 5 - 1 / 5) * patchUnscale P₀ p.2 := by
          conv_lhs => rw [← patchScale_unscale P₀ p.2]
          unfold patchScale P₀; simp
        linarith
      obtain ⟨N1, hN1_alt, hnear⟩ := Dplus_near_of_isFin hxf heps_pos
      let K := max N N1
      obtain ⟨x', hx'_inf, hx'_eq, n₀, hn₀K, hpar, hn₀_alt, hmid⟩ :=
        exists_inf_in_cyl_parity p.1 K false
      have hfirst : ∀ i < n₀, x' i = p.1 i := fun i hi => by
        by_cases hiK : i < K
        · exact hx'_eq i hiK
        · rw [hmid i (le_of_not_gt hiK) hi, hN1_alt i (le_trans (le_max_right _ _) (le_of_not_gt hiK))]
      have hodd : n₀ % 2 = 1 := by
        have : ¬ n₀ % 2 = 0 := by rw [hpar]; decide
        omega
      have hpn₀ : p.1 n₀ = true := by rw [hN1_alt n₀ (le_trans (le_max_right _ _) hn₀K)]; simp [alt, hodd]
      have hxn₀ : x' n₀ = false := by
        have : x' n₀ ≠ true := by rwa [← hpn₀, hN1_alt n₀ (le_trans (le_max_right _ _) hn₀K)]
        cases h : x' n₀ <;> simp_all
      have hcEmb_lt : cEmb x' < cEmb p.1 := cEmb_lt_of_first_diff hfirst hxn₀ hpn₀
      have hx'_ne : x' ≠ p.1 := fun h => hx'_inf (h ▸ hxf)
      have hx'_N1 : ∀ i < N1, x' i = p.1 i := fun i hi => hx'_eq i (lt_of_lt_of_le hi (le_max_right _ _))
      have hx'_near : |hVal x' - (hVal p.1 - nextWeight p.1)| < eps := by
        rcases hnear (x', hVal x') (Or.inl ⟨hx'_inf, rfl⟩) hx'_N1 hx'_ne with ⟨hgt, _⟩ | ⟨_, hd⟩
        · linarith
        · exact hd
      have hnf' : ¬ isFin x' := hx'_inf
      have hnw' : nextWeight x' = 0 := by simp [nextWeight, hnf']
      have hy0Hi_x' : |y0Hi x' - y0Lo p.1| < eps / 5 := by
        unfold y0Hi y0Lo patchScale P₀; simp only [Bool.false_eq_true, ↓reduceIte, hnw', add_zero]
        have heq : (1 / 5 + (2 / 5 - 1 / 5) * hVal x') - (1 / 5 + (2 / 5 - 1 / 5) * (hVal p.1 - nextWeight p.1)) =
            (1 / 5 : ℝ) * (hVal x' - (hVal p.1 - nextWeight p.1)) := by ring
        rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)]
        linarith
      refine ⟨(x', p.2 + eps), hsub ⟨hN fun i hi => hx'_eq i (lt_of_lt_of_le hi (le_max_left _ _)), hball ?_⟩, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
      · have hbox := (patchDplus_sub_box P₀ h0).2; dsimp only [P₀] at hbox
        have hb := hU_band x'
        have habs := (abs_lt.mp hy0Hi_x').2
        exact ⟨by linarith, by linarith [hb.2, hbox.2]⟩
    · have hnw : nextWeight p.1 = 0 := by simp [nextWeight, hxf]
      have hy_eq : p.2 = y0Hi p.1 := by
        rcases h0.2 with ⟨_, heq⟩ | ⟨hf, _⟩
        · dsimp only [patchMap] at heq; rw [hdrop0] at heq
          unfold y0Hi; rw [hnw, add_zero, ← heq, patchScale_unscale]
        · exact (hxf hf).elim
      refine ⟨(p.1, p.2 + eps), hsub ⟨hN fun _ _ => rfl, hball ?_⟩, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
      · have hb := hU_band p.1
        have hbox := (patchDplus_sub_box P₀ h0).2; dsimp only [P₀] at hbox
        exact ⟨by linarith, by linarith [hb.2, hbox.2]⟩
  · by_cases hxf : isFin p.1
    · have hy_le : p.2 ≤ y1Hi p.1 := by
        have habs := abs_le.mp (Dplus_base_y_near_hVal h1.2)
        dsimp only [patchMap] at habs; rw [hdrop1] at habs
        have hhi : y1Hi p.1 = 4 / 5 - (4 / 5 - 3 / 5) * (hVal p.1 - nextWeight p.1) := by
          unfold y1Hi patchScale P₁; simp
        have hp2 : p.2 = 4 / 5 - (4 / 5 - 3 / 5) * patchUnscale P₁ p.2 := by
          conv_lhs => rw [← patchScale_unscale P₁ p.2]
          unfold patchScale P₁; simp
        linarith
      obtain ⟨N1, hN1_alt, hnear⟩ := Dplus_near_of_isFin hxf heps_pos
      let K := max N N1
      obtain ⟨x', hx'_inf, hx'_eq, n₀, hn₀K, hpar, hn₀_alt, hmid⟩ :=
        exists_inf_in_cyl_parity p.1 K false
      have hfirst : ∀ i < n₀, x' i = p.1 i := fun i hi => by
        by_cases hiK : i < K
        · exact hx'_eq i hiK
        · rw [hmid i (le_of_not_gt hiK) hi, hN1_alt i (le_trans (le_max_right _ _) (le_of_not_gt hiK))]
      have hodd : n₀ % 2 = 1 := by
        have : ¬ n₀ % 2 = 0 := by rw [hpar]; decide
        omega
      have hpn₀ : p.1 n₀ = true := by rw [hN1_alt n₀ (le_trans (le_max_right _ _) hn₀K)]; simp [alt, hodd]
      have hxn₀ : x' n₀ = false := by
        have : x' n₀ ≠ true := by rwa [← hpn₀, hN1_alt n₀ (le_trans (le_max_right _ _) hn₀K)]
        cases h : x' n₀ <;> simp_all
      have hcEmb_lt : cEmb x' < cEmb p.1 := cEmb_lt_of_first_diff hfirst hxn₀ hpn₀
      have hx'_ne : x' ≠ p.1 := fun h => hx'_inf (h ▸ hxf)
      have hx'_N1 : ∀ i < N1, x' i = p.1 i := fun i hi => hx'_eq i (lt_of_lt_of_le hi (le_max_right _ _))
      have hx'_near : |hVal x' - (hVal p.1 - nextWeight p.1)| < eps := by
        rcases hnear (x', hVal x') (Or.inl ⟨hx'_inf, rfl⟩) hx'_N1 hx'_ne with ⟨hgt, _⟩ | ⟨_, hd⟩
        · linarith
        · exact hd
      have hnf' : ¬ isFin x' := hx'_inf
      have hnw' : nextWeight x' = 0 := by simp [nextWeight, hnf']
      have hy1Lo_x' : |y1Lo x' - y1Hi p.1| < eps / 5 := by
        unfold y1Lo y1Hi patchScale P₁; simp only [↓reduceIte, hnw', add_zero]
        have heq : (4 / 5 - (4 / 5 - 3 / 5) * hVal x') - (4 / 5 - (4 / 5 - 3 / 5) * (hVal p.1 - nextWeight p.1)) =
            -(1 / 5 : ℝ) * (hVal x' - (hVal p.1 - nextWeight p.1)) := by ring
        rw [heq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)]
        linarith
      refine ⟨(x', p.2 - eps), hsub ⟨hN fun i hi => hx'_eq i (lt_of_lt_of_le hi (le_max_left _ _)), hball ?_⟩, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
      · have hbox := (patchDplus_sub_box P₁ h1).2; dsimp only [P₁] at hbox
        have hb := hU_band x'
        have habs := (abs_lt.mp hy1Lo_x').1
        exact ⟨by linarith [hb.1, hbox.1], by linarith⟩
    · have hnw : nextWeight p.1 = 0 := by simp [nextWeight, hxf]
      have hy_eq : p.2 = y1Lo p.1 := by
        rcases h1.2 with ⟨_, heq⟩ | ⟨hf, _⟩
        · dsimp only [patchMap] at heq; rw [hdrop1] at heq
          unfold y1Lo; rw [hnw, add_zero, ← heq, patchScale_unscale]
        · exact (hxf hf).elim
      refine ⟨(p.1, p.2 - eps), hsub ⟨hN fun _ _ => rfl, hball ?_⟩, ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
      · have hb := hU_band p.1
        have hbox := (patchDplus_sub_box P₁ h1).2; dsimp only [P₁] at hbox
        exact ⟨by linarith [hb.1, hbox.1], by linarith⟩

private lemma mem_closure_V_open_of_P01 {p : Cant × ℝ} (hp : p ∈ patchDplus P₀ ∪ patchDplus P₁) :
    p ∈ closure V_open := by
  rw [mem_closure_iff]
  intro O hO hpO
  rw [isOpen_prod_iff] at hO
  obtain ⟨W, I, hW, hI, hpW, hpI, hsub⟩ := hO p.1 p.2 hpO
  obtain ⟨N, hN⟩ := mem_nhds_cant_cyl (hW.mem_nhds hpW)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI p.2 hpI
  let eps := min (δ / 2) (1 / 10)
  have heps_pos : 0 < eps := lt_min (half_pos hδ) (by norm_num)
  have heps_d : eps ≤ δ / 2 := min_le_left _ _
  have hdrop0 : ∀ x : Cant, patchDrop P₀ x = x := fun x => by ext n; simp [patchDrop, P₀]
  have hdrop1 : ∀ x : Cant, patchDrop P₁ x = x := fun x => by ext n; simp [patchDrop, P₁]
  rcases hp with h0 | h1
  · by_cases hxf : isFin p.1
    · have hy_le : p.2 ≤ y0Hi p.1 := by
        have habs := abs_le.mp (Dplus_base_y_near_hVal h0.2)
        dsimp only [patchMap] at habs; rw [hdrop0] at habs
        have hhi : y0Hi p.1 = 1 / 5 + (2 / 5 - 1 / 5) * (hVal p.1 + nextWeight p.1) := by
          unfold y0Hi patchScale P₀; simp
        have hp2 : p.2 = 1 / 5 + (2 / 5 - 1 / 5) * patchUnscale P₀ p.2 := by
          conv_lhs => rw [← patchScale_unscale P₀ p.2]
          unfold patchScale P₀; simp
        linarith
      obtain ⟨N1, hN1_alt, hnear⟩ := Dplus_near_of_isFin hxf heps_pos
      let K := max N N1
      obtain ⟨x', hx'_inf, hx'_eq, n₀, hn₀K, hpar, hn₀_alt, hmid⟩ :=
        exists_inf_in_cyl_parity p.1 K true
      have hfirst : ∀ i < n₀, x' i = p.1 i := fun i hi => by
        by_cases hiK : i < K
        · exact hx'_eq i hiK
        · rw [hmid i (le_of_not_gt hiK) hi, hN1_alt i (le_trans (le_max_right _ _) (le_of_not_gt hiK))]
      have heven : n₀ % 2 = 0 := hpar.mpr rfl
      have hpn₀ : p.1 n₀ = false := by rw [hN1_alt n₀ (le_trans (le_max_right _ _) hn₀K)]; simp [alt, heven]
      have hxn₀ : x' n₀ = true := by
        have : x' n₀ ≠ false := by rwa [← hpn₀, hN1_alt n₀ (le_trans (le_max_right _ _) hn₀K)]
        cases h : x' n₀ <;> simp_all
      have hcEmb_gt : cEmb p.1 < cEmb x' := cEmb_lt_of_first_diff (fun i hi => (hfirst i hi).symm) hpn₀ hxn₀
      have hx'_ne : x' ≠ p.1 := fun h => hx'_inf (h ▸ hxf)
      have hx'_N1 : ∀ i < N1, x' i = p.1 i := fun i hi => hx'_eq i (lt_of_lt_of_le hi (le_max_right _ _))
      have hx'_near : |hVal x' - (hVal p.1 + nextWeight p.1)| < eps := by
        rcases hnear (x', hVal x') (Or.inl ⟨hx'_inf, rfl⟩) hx'_N1 hx'_ne with ⟨_, hd⟩ | ⟨hlt, _⟩
        · exact hd
        · linarith
      have hnf' : ¬ isFin x' := hx'_inf
      have hnw' : nextWeight x' = 0 := by simp [nextWeight, hnf']
      have hy0Lo_x' : |y0Lo x' - y0Hi p.1| < eps / 5 := by
        unfold y0Lo y0Hi patchScale P₀; simp only [Bool.false_eq_true, ↓reduceIte, hnw', sub_zero]
        have heq : (1 / 5 + (2 / 5 - 1 / 5) * hVal x') - (1 / 5 + (2 / 5 - 1 / 5) * (hVal p.1 + nextWeight p.1)) =
            (1 / 5 : ℝ) * (hVal x' - (hVal p.1 + nextWeight p.1)) := by ring
        rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)]
        linarith
      refine ⟨(x', p.2 - eps), hsub ⟨hN fun i hi => hx'_eq i (lt_of_lt_of_le hi (le_max_left _ _)), hball ?_⟩, Or.inl ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
      · have habs := (abs_lt.mp hy0Lo_x').1; linarith
    · have hnw : nextWeight p.1 = 0 := by simp [nextWeight, hxf]
      have hy_eq : p.2 = y0Lo p.1 := by
        rcases h0.2 with ⟨_, heq⟩ | ⟨hf, _⟩
        · dsimp only [patchMap] at heq; rw [hdrop0] at heq
          unfold y0Lo; rw [hnw, sub_zero, ← heq, patchScale_unscale]
        · exact (hxf hf).elim
      refine ⟨(p.1, p.2 - eps), hsub ⟨hN fun _ _ => rfl, hball ?_⟩, Or.inl ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
      · linarith
  · by_cases hxf : isFin p.1
    · have hy_ge : y1Lo p.1 ≤ p.2 := by
        have habs := abs_le.mp (Dplus_base_y_near_hVal h1.2)
        dsimp only [patchMap] at habs; rw [hdrop1] at habs
        have hlo : y1Lo p.1 = 4 / 5 - (4 / 5 - 3 / 5) * (hVal p.1 + nextWeight p.1) := by
          unfold y1Lo patchScale P₁; simp
        have hp2 : p.2 = 4 / 5 - (4 / 5 - 3 / 5) * patchUnscale P₁ p.2 := by
          conv_lhs => rw [← patchScale_unscale P₁ p.2]
          unfold patchScale P₁; simp
        linarith
      obtain ⟨N1, hN1_alt, hnear⟩ := Dplus_near_of_isFin hxf heps_pos
      let K := max N N1
      obtain ⟨x', hx'_inf, hx'_eq, n₀, hn₀K, hpar, hn₀_alt, hmid⟩ :=
        exists_inf_in_cyl_parity p.1 K true
      have hfirst : ∀ i < n₀, x' i = p.1 i := fun i hi => by
        by_cases hiK : i < K
        · exact hx'_eq i hiK
        · rw [hmid i (le_of_not_gt hiK) hi, hN1_alt i (le_trans (le_max_right _ _) (le_of_not_gt hiK))]
      have heven : n₀ % 2 = 0 := hpar.mpr rfl
      have hpn₀ : p.1 n₀ = false := by rw [hN1_alt n₀ (le_trans (le_max_right _ _) hn₀K)]; simp [alt, heven]
      have hxn₀ : x' n₀ = true := by
        have : x' n₀ ≠ false := by rwa [← hpn₀, hN1_alt n₀ (le_trans (le_max_right _ _) hn₀K)]
        cases h : x' n₀ <;> simp_all
      have hcEmb_gt : cEmb p.1 < cEmb x' := cEmb_lt_of_first_diff (fun i hi => (hfirst i hi).symm) hpn₀ hxn₀
      have hx'_ne : x' ≠ p.1 := fun h => hx'_inf (h ▸ hxf)
      have hx'_N1 : ∀ i < N1, x' i = p.1 i := fun i hi => hx'_eq i (lt_of_lt_of_le hi (le_max_right _ _))
      have hx'_near : |hVal x' - (hVal p.1 + nextWeight p.1)| < eps := by
        rcases hnear (x', hVal x') (Or.inl ⟨hx'_inf, rfl⟩) hx'_N1 hx'_ne with ⟨_, hd⟩ | ⟨hlt, _⟩
        · exact hd
        · linarith
      have hnf' : ¬ isFin x' := hx'_inf
      have hnw' : nextWeight x' = 0 := by simp [nextWeight, hnf']
      have hy1Hi_x' : |y1Hi x' - y1Lo p.1| < eps / 5 := by
        unfold y1Hi y1Lo patchScale P₁; simp only [↓reduceIte, hnw', sub_zero]
        have heq : (4 / 5 - (4 / 5 - 3 / 5) * hVal x') - (4 / 5 - (4 / 5 - 3 / 5) * (hVal p.1 + nextWeight p.1)) =
            -(1 / 5 : ℝ) * (hVal x' - (hVal p.1 + nextWeight p.1)) := by ring
        rw [heq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 5)]
        linarith
      refine ⟨(x', p.2 + eps), hsub ⟨hN fun i hi => hx'_eq i (lt_of_lt_of_le hi (le_max_left _ _)), hball ?_⟩, Or.inr ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
      · have habs := (abs_lt.mp hy1Hi_x').2; linarith
    · have hnw : nextWeight p.1 = 0 := by simp [nextWeight, hxf]
      have hy_eq : p.2 = y1Hi p.1 := by
        rcases h1.2 with ⟨_, heq⟩ | ⟨hf, _⟩
        · dsimp only [patchMap] at heq; rw [hdrop1] at heq
          unfold y1Hi; rw [hnw, sub_zero, ← heq, patchScale_unscale]
        · exact (hxf hf).elim
      refine ⟨(p.1, p.2 + eps), hsub ⟨hN fun _ _ => rfl, hball ?_⟩, Or.inr ?_⟩
      · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
      · linarith

lemma closure_X_inter_U_strip : closure (X_strip ∩ U_strip) = U_strip ∪ P01_strip := by
  have hcl_UV : IsClosed (U_strip ∪ P01_strip) := by
    have heq : U_strip ∪ P01_strip = V_stripᶜ := by
      ext p; simp only [Set.mem_union, Set.mem_compl_iff]
      have h1 := Set.ext_iff.mp U_union_V_strip p
      have h2 : p ∈ U_strip → p ∉ V_strip := fun hU hV => Set.disjoint_left.mp U_strip_disj_V_strip hU hV
      simp only [Set.mem_union, Set.mem_compl_iff] at h1
      tauto
    rw [heq]
    exact (isOpen_V_open.preimage continuous_stripVal).isClosed_compl
  apply Set.Subset.antisymm
  · exact closure_minimal (Set.inter_subset_right.trans Set.subset_union_left) hcl_UV
  · intro p hp
    rw [mem_closure_iff]
    intro O hO hpO
    rw [isOpen_prod_iff] at hO
    obtain ⟨W, I, hW, hI, hpW, hpI, hsubO⟩ := hO p.1 p.2 hpO
    have hI_nhd : I ∈ 𝓝 p.2 := hI.mem_nhds hpI
    rw [nhds_induced] at hI_nhd
    obtain ⟨I', hI'_nhd, hI'_sub⟩ := hI_nhd
    obtain ⟨I₀, hI₀_sub, hI₀_op, hpI₀⟩ := mem_nhds_iff.mp hI'_nhd
    have hhit_U : ((W ×ˢ I₀) ∩ U_open).Nonempty := by
      rcases hp with hpU | hpP
      · exact ⟨stripVal p, ⟨hpW, hpI₀⟩, hpU⟩
      · exact mem_closure_iff.mp (mem_closure_U_open_of_P01 hpP) (W ×ˢ I₀) (hW.prod hI₀_op) ⟨hpW, hpI₀⟩
    obtain ⟨q, ⟨hqW, hqI₀⟩, hqU⟩ := hhit_U
    have hop_q : IsOpen ((W ×ˢ I₀) ∩ U_open) := (hW.prod hI₀_op).inter isOpen_U_open
    rw [isOpen_prod_iff] at hop_q
    obtain ⟨Wq, Iq, hWq, hIq, hqWq, hqIq, hsubq⟩ := hop_q q.1 q.2 ⟨⟨hqW, hqI₀⟩, hqU⟩
    obtain ⟨N, hN⟩ := mem_nhds_cant_cyl (hWq.mem_nhds hqWq)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hIq q.2 hqIq
    have hq_box : 0 < q.2 ∧ q.2 < 1 := by
      have h0 : 0 < y0Hi q.1 := by
        have hm : (q.1, y0Hi q.1) ∈ patchDplus P₀ := by
          refine ⟨fun i => (Nat.not_lt_zero _ i.2).elim, ?_⟩
          change (q.1, patchUnscale P₀ (y0Hi q.1)) ∈ Dplus_base
          rw [show patchUnscale P₀ (y0Hi q.1) = hVal q.1 + nextWeight q.1 from patchUnscale_scale P₀ _]
          by_cases hf : isFin q.1
          · exact Or.inr ⟨hf, by linarith [nextWeight_pos_of_isFin hf], le_rfl⟩
          · have hnw : nextWeight q.1 = 0 := by simp [nextWeight, hf]
            rw [hnw, add_zero]; exact Or.inl ⟨hf, rfl⟩
        exact lt_trans P₀.hlo (patchDplus_sub_box P₀ hm).2.1
      have h1 : y1Lo q.1 < 1 := by
        have hm : (q.1, y1Lo q.1) ∈ patchDplus P₁ := by
          refine ⟨fun i => (Nat.not_lt_zero _ i.2).elim, ?_⟩
          change (q.1, patchUnscale P₁ (y1Lo q.1)) ∈ Dplus_base
          rw [show patchUnscale P₁ (y1Lo q.1) = hVal q.1 + nextWeight q.1 from patchUnscale_scale P₁ _]
          by_cases hf : isFin q.1
          · exact Or.inr ⟨hf, by linarith [nextWeight_pos_of_isFin hf], le_rfl⟩
          · have hnw : nextWeight q.1 = 0 := by simp [nextWeight, hf]
            rw [hnw, add_zero]; exact Or.inl ⟨hf, rfl⟩
        exact lt_trans (patchDplus_sub_box P₁ hm).2.2 P₁.hhi
      exact ⟨lt_trans h0 hqU.1, lt_trans hqU.2 h1⟩
    let u := max 0 (q.2 - δ / 2)
    let v := min 1 (q.2 + δ / 2)
    have huv : u < v := by
      dsimp only [u, v]
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨by norm_num, by linarith [hq_box.1]⟩, ⟨by linarith [hq_box.2], by linarith⟩⟩
    obtain ⟨r, hrX, _, hrN, hrIoo⟩ := dense_X_core_inf_in_strip q.1 N u v (le_max_left _ _) huv (min_le_left _ _)
    have hr_in : r ∈ (W ×ˢ I₀) ∩ U_open := by
      refine hsubq ⟨hN hrN, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : q.2 - δ / 2 ≤ u := le_max_right _ _
      have h2 : v ≤ q.2 + δ / 2 := min_le_right _ _
      constructor <;> linarith [hrIoo.1, hrIoo.2]
    let r_st : Strip := (r.1, ⟨r.2, (X_core_sub_strip hrX).2⟩)
    exact ⟨r_st, hsubO ⟨hr_in.1.1, hI'_sub (hI₀_sub hr_in.1.2)⟩, hrX, hr_in.2⟩

lemma closure_X_inter_V_strip : closure (X_strip ∩ V_strip) = V_strip ∪ P01_strip := by
  have hcl_VU : IsClosed (V_strip ∪ P01_strip) := by
    have heq : V_strip ∪ P01_strip = U_stripᶜ := by
      ext p; simp only [Set.mem_union, Set.mem_compl_iff]
      have h1 := Set.ext_iff.mp U_union_V_strip p
      have h2 : p ∈ U_strip → p ∉ V_strip := fun hU hV => Set.disjoint_left.mp U_strip_disj_V_strip hU hV
      simp only [Set.mem_union, Set.mem_compl_iff] at h1
      tauto
    rw [heq]
    exact (isOpen_U_open.preimage continuous_stripVal).isClosed_compl
  apply Set.Subset.antisymm
  · exact closure_minimal (Set.inter_subset_right.trans Set.subset_union_left) hcl_VU
  · intro p hp
    rw [mem_closure_iff]
    intro O hO hpO
    rw [isOpen_prod_iff] at hO
    obtain ⟨W, I, hW, hI, hpW, hpI, hsubO⟩ := hO p.1 p.2 hpO
    have hI_nhd : I ∈ 𝓝 p.2 := hI.mem_nhds hpI
    rw [nhds_induced] at hI_nhd
    obtain ⟨I', hI'_nhd, hI'_sub⟩ := hI_nhd
    obtain ⟨I₀, hI₀_sub, hI₀_op, hpI₀⟩ := mem_nhds_iff.mp hI'_nhd
    have hhit_V : ((W ×ˢ (I₀ ∩ Set.Ioo (0 : ℝ) 1)) ∩ V_open).Nonempty := by
      rcases hp with hpV | hpP
      · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hI₀_op p.2.1 hpI₀
        have hopV := isOpen_V_open.preimage (continuous_const (y := p.1) |>.prodMk continuous_id)
        obtain ⟨δ2, hδ2, hball2⟩ := Metric.isOpen_iff.mp hopV p.2.1 hpV
        let ε := min (min δ δ2) (1 / 2) / 2
        have hε : 0 < ε := by
          dsimp only [ε]
          have : 0 < min (min δ δ2) (1 / 2) := lt_min (lt_min hδ hδ2) (by norm_num)
          linarith
        have hε1 : ε < δ := by dsimp only [ε]; linarith [min_le_left (min δ δ2) (1 / 2), min_le_left δ δ2]
        have hε2 : ε < δ2 := by dsimp only [ε]; linarith [min_le_left (min δ δ2) (1 / 2), min_le_right δ δ2]
        have hε3 : ε < 1 / 2 := by dsimp only [ε]; linarith [min_le_right (min δ δ2) (1 / 2)]
        by_cases hle : p.2.1 ≤ 1 / 2
        · refine ⟨(p.1, p.2.1 + ε), ⟨hpW, hball ?_, by linarith [p.2.2.1], by linarith⟩, hball2 ?_⟩
          · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
          · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
        · refine ⟨(p.1, p.2.1 - ε), ⟨hpW, hball ?_, by linarith, by linarith [p.2.2.2]⟩, hball2 ?_⟩
          · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
          · rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
      · have hp01 : p.2.1 ∈ Set.Ioo (0 : ℝ) 1 := by
          rcases hpP with h0 | h1
          · have hb := (patchDplus_sub_box P₀ h0).2
            exact ⟨lt_trans P₀.hlo hb.1, lt_trans hb.2 P₀.hhi⟩
          · have hb := (patchDplus_sub_box P₁ h1).2
            exact ⟨lt_trans P₁.hlo hb.1, lt_trans hb.2 P₁.hhi⟩
        exact mem_closure_iff.mp (mem_closure_V_open_of_P01 hpP)
          (W ×ˢ (I₀ ∩ Set.Ioo (0 : ℝ) 1)) (hW.prod (hI₀_op.inter isOpen_Ioo)) ⟨hpW, hpI₀, hp01⟩
    obtain ⟨q, ⟨hqW, hqI₀, hq01⟩, hqV⟩ := hhit_V
    have hop_q : IsOpen ((W ×ˢ (I₀ ∩ Set.Ioo (0 : ℝ) 1)) ∩ V_open) :=
      (hW.prod (hI₀_op.inter isOpen_Ioo)).inter isOpen_V_open
    rw [isOpen_prod_iff] at hop_q
    obtain ⟨Wq, Iq, hWq, hIq, hqWq, hqIq, hsubq⟩ := hop_q q.1 q.2 ⟨⟨hqW, hqI₀, hq01⟩, hqV⟩
    obtain ⟨N, hN⟩ := mem_nhds_cant_cyl (hWq.mem_nhds hqWq)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hIq q.2 hqIq
    let u := max 0 (q.2 - δ / 2)
    let v := min 1 (q.2 + δ / 2)
    have huv : u < v := by
      dsimp only [u, v]
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨by norm_num, by linarith [hq01.1]⟩, ⟨by linarith [hq01.2], by linarith⟩⟩
    obtain ⟨r, hrX, _, hrN, hrIoo⟩ := dense_X_core_inf_in_strip q.1 N u v (le_max_left _ _) huv (min_le_left _ _)
    have hr_in : r ∈ (W ×ˢ (I₀ ∩ Set.Ioo (0 : ℝ) 1)) ∩ V_open := by
      refine hsubq ⟨hN hrN, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have h1 : q.2 - δ / 2 ≤ u := le_max_right _ _
      have h2 : v ≤ q.2 + δ / 2 := min_le_right _ _
      constructor <;> linarith [hrIoo.1, hrIoo.2]
    let r_st : Strip := (r.1, ⟨r.2, (X_core_sub_strip hrX).2⟩)
    exact ⟨r_st, hsubO ⟨hr_in.1.1, hI'_sub (hI₀_sub hr_in.1.2.1)⟩, hrX, hr_in.2⟩

def A0 : Set H0 := (q0 '' V_strip)ᶜ
def B0 : Set H0 := (q0 '' U_strip)ᶜ
def J0 : Set H0 := q0 '' J01_strip

lemma isOpen_q0_U_strip : IsOpen (q0 '' U_strip) := by
  change IsOpen (q0 ⁻¹' (q0 '' U_strip))
  rw [sat_U_strip]
  exact isOpen_U_open.preimage continuous_stripVal

lemma isOpen_q0_V_strip : IsOpen (q0 '' V_strip) := by
  change IsOpen (q0 ⁻¹' (q0 '' V_strip))
  rw [sat_V_strip]
  exact isOpen_V_open.preimage continuous_stripVal

lemma isClosed_A0 : IsClosed A0 := isOpen_q0_V_strip.isClosed_compl
lemma isClosed_B0 : IsClosed B0 := isOpen_q0_U_strip.isClosed_compl

lemma isClosed_J0 : IsClosed J0 := by
  have hcl : IsClosed J01_strip :=
    ((isClosed_patchJ P₀).union (isClosed_patchJ P₁)).preimage continuous_stripVal
  exact isClosedMap_q0 _ hcl

lemma A0_eq_image : A0 = q0 '' (U_strip ∪ P01_strip) := by
  ext y
  obtain ⟨p, rfl⟩ := surjective_q0 y
  simp only [A0, Set.mem_compl_iff]
  constructor
  · intro hnotV
    have hp_notV : p ∉ V_strip := fun hpV => hnotV ⟨p, hpV, rfl⟩
    have hpUP : p ∈ U_strip ∪ P01_strip := by
      by_contra hnot
      have h1 := Set.ext_iff.mp U_union_V_strip p
      simp only [Set.mem_union, Set.mem_compl_iff] at h1 hnot
      tauto
    exact ⟨p, hpUP, rfl⟩
  · rintro ⟨q, hqUP, hqp⟩ ⟨r, hrV, hrp⟩
    have hqr : q ∈ q0 ⁻¹' (q0 '' V_strip) := ⟨r, hrV, hrp.trans hqp.symm⟩
    rw [sat_V_strip] at hqr
    rcases hqUP with hqU | hqP
    · exact Set.disjoint_left.mp U_strip_disj_V_strip hqU hqr
    · have h1 := (Set.ext_iff.mp U_union_V_strip q).mp (Or.inr hqr)
      exact h1 hqP

lemma B0_eq_image : B0 = q0 '' (V_strip ∪ P01_strip) := by
  ext y
  obtain ⟨p, rfl⟩ := surjective_q0 y
  simp only [B0, Set.mem_compl_iff]
  constructor
  · intro hnotU
    have hp_notU : p ∉ U_strip := fun hpU => hnotU ⟨p, hpU, rfl⟩
    have hpVP : p ∈ V_strip ∪ P01_strip := by
      by_contra hnot
      have h1 := Set.ext_iff.mp U_union_V_strip p
      simp only [Set.mem_union, Set.mem_compl_iff] at h1 hnot
      tauto
    exact ⟨p, hpVP, rfl⟩
  · rintro ⟨q, hqVP, hqp⟩ ⟨r, hrU, hrp⟩
    have hqr : q ∈ q0 ⁻¹' (q0 '' U_strip) := ⟨r, hrU, hrp.trans hqp.symm⟩
    rw [sat_U_strip] at hqr
    rcases hqVP with hqV | hqP
    · exact Set.disjoint_left.mp U_strip_disj_V_strip hqr hqV
    · have h1 := (Set.ext_iff.mp U_union_V_strip q).mp (Or.inl hqr)
      exact h1 hqP

lemma J0_sub_A0 : J0 ⊆ A0 := by
  rw [A0_eq_image]
  refine Set.image_mono fun p hp => Or.inr ?_
  rcases hp with h0 | h1
  · left; rcases h0 with h | h; exact patchD_sub_Dplus _ h; exact patchS_sub_Dplus _ h
  · right; rcases h1 with h | h; exact patchD_sub_Dplus _ h; exact patchS_sub_Dplus _ h

lemma J0_sub_B0 : J0 ⊆ B0 := by
  rw [B0_eq_image]
  refine Set.image_mono fun p hp => Or.inr ?_
  rcases hp with h0 | h1
  · left; rcases h0 with h | h; exact patchD_sub_Dplus _ h; exact patchS_sub_Dplus _ h
  · right; rcases h1 with h | h; exact patchD_sub_Dplus _ h; exact patchS_sub_Dplus _ h

/-! ### Separating `A0` and `B0` along `J0` to form the Suslinian space `H_sus` -/

abbrev GlueDom := { y : H0 // y ∈ A0 } ⊕ { y : H0 // y ∈ B0 }

def glueProj : GlueDom → H0
  | Sum.inl a => a.1
  | Sum.inr b => b.1

lemma continuous_glueProj : Continuous glueProj :=
  continuous_sum_dom.mpr ⟨continuous_subtype_val, continuous_subtype_val⟩

def RH (u v : GlueDom) : Prop :=
  u = v ∨
  (∃ (a : { y : H0 // y ∈ A0 }) (b : { y : H0 // y ∈ B0 }),
    ((u = Sum.inl a ∧ v = Sum.inr b) ∨ (u = Sum.inr b ∧ v = Sum.inl a)) ∧
    a.1 = b.1 ∧ a.1 ∈ J0)

lemma equivalence_RH : Equivalence RH := by
  refine ⟨fun u => Or.inl rfl, ?_, ?_⟩
  · rintro u v (rfl | ⟨a, b, h | h, heq, hJ⟩)
    · exact Or.inl rfl
    · exact Or.inr ⟨a, b, Or.inr ⟨h.2, h.1⟩, heq, hJ⟩
    · exact Or.inr ⟨a, b, Or.inl ⟨h.2, h.1⟩, heq, hJ⟩
  · rintro u v w huv hvw
    rcases huv with rfl | ⟨a1, b1, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, heq1, hJ1⟩
    · exact hvw
    · rcases hvw with rfl | ⟨a2, b2, ⟨h1, _⟩ | ⟨h1, rfl⟩, heq2, _⟩
      · exact Or.inr ⟨a1, b1, Or.inl ⟨rfl, rfl⟩, heq1, hJ1⟩
      · cases h1
      · left
        have hb : b1 = b2 := Sum.inr.inj h1
        exact congrArg Sum.inl (Subtype.ext (heq1.trans (hb ▸ heq2.symm)))
    · rcases hvw with rfl | ⟨a2, b2, ⟨h1, rfl⟩ | ⟨h1, _⟩, heq2, _⟩
      · exact Or.inr ⟨a1, b1, Or.inr ⟨rfl, rfl⟩, heq1, hJ1⟩
      · left
        have ha : a1 = a2 := Sum.inl.inj h1
        exact congrArg Sum.inr (Subtype.ext (heq1.symm.trans (ha ▸ heq2)))
      · cases h1

private def setoidH : Setoid GlueDom := ⟨RH, equivalence_RH⟩

def H_sus : Type := Quot RH

def qH : GlueDom → H_sus := Quot.mk RH

instance : TopologicalSpace H_sus := TopologicalSpace.coinduced qH inferInstance

lemma continuous_qH : Continuous qH := continuous_coinduced_rng
lemma surjective_qH : Function.Surjective qH := Quot.exists_rep
lemma qH_eq_iff (u v : GlueDom) : qH u = qH v ↔ RH u v :=
  ⟨fun h => @Quotient.exact GlueDom setoidH u v h, Quot.sound⟩

instance : CompactSpace { y : H0 // y ∈ A0 } := isCompact_iff_compactSpace.mp isClosed_A0.isCompact
instance : CompactSpace { y : H0 // y ∈ B0 } := isCompact_iff_compactSpace.mp isClosed_B0.isCompact

lemma isClosedMap_qH : IsClosedMap qH := by
  intro F hF
  rw [← isOpen_compl_iff]
  change IsOpen (qH ⁻¹' (qH '' F)ᶜ)
  rw [Set.preimage_compl, isOpen_compl_iff]
  let F_A : Set H0 := Subtype.val '' (Sum.inl ⁻¹' F)
  let F_B : Set H0 := Subtype.val '' (Sum.inr ⁻¹' F)
  have hFA_cl : IsClosed F_A := by
    have hcomp : IsCompact (Sum.inl ⁻¹' F : Set { y : H0 // y ∈ A0 }) :=
      (hF.preimage continuous_inl).isCompact
    exact (hcomp.image continuous_subtype_val).isClosed
  have hFB_cl : IsClosed F_B := by
    have hcomp : IsCompact (Sum.inr ⁻¹' F : Set { y : H0 // y ∈ B0 }) :=
      (hF.preimage continuous_inr).isCompact
    exact (hcomp.image continuous_subtype_val).isClosed
  have hsat : qH ⁻¹' (qH '' F) = F ∪ (glueProj ⁻¹' (J0 ∩ (F_A ∪ F_B))) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_image, qH_eq_iff, Set.mem_union, Set.mem_inter_iff]
    constructor
    · rintro ⟨v, hvF, hvu⟩
      rcases hvu with rfl | ⟨a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, heq, hJ⟩
      · exact Or.inl hvF
      · right
        refine ⟨by change b.1 ∈ J0; rwa [← heq], Or.inl ⟨a, hvF, heq⟩⟩
      · right
        refine ⟨hJ, Or.inr ⟨b, hvF, heq.symm⟩⟩
    · rintro (huF | ⟨huJ, huA | huB⟩)
      · exact ⟨u, huF, Or.inl rfl⟩
      · obtain ⟨a, haF, ha_eq⟩ := huA
        cases u with
        | inl a' =>
          have : a = a' := Subtype.ext ha_eq
          subst this; exact ⟨Sum.inl a, haF, Or.inl rfl⟩
        | inr b =>
          exact ⟨Sum.inl a, haF, Or.inr ⟨a, b, Or.inl ⟨rfl, rfl⟩, ha_eq, by change b.1 ∈ J0 at huJ; rwa [ha_eq]⟩⟩
      · obtain ⟨b, hbF, hb_eq⟩ := huB
        cases u with
        | inl a =>
          exact ⟨Sum.inr b, hbF, Or.inr ⟨a, b, Or.inr ⟨rfl, rfl⟩, hb_eq.symm, huJ⟩⟩
        | inr b' =>
          have : b = b' := Subtype.ext hb_eq
          subst this; exact ⟨Sum.inr b, hbF, Or.inl rfl⟩
  rw [hsat]
  exact hF.union ((isClosed_J0.inter (hFA_cl.union hFB_cl)).preimage continuous_glueProj)

instance : CompactSpace H_sus := by
  rw [← isCompact_univ_iff]
  have heq : (Set.univ : Set H_sus) = qH '' Set.univ := by
    ext w; simp [surjective_qH w]
  rw [heq]
  exact isCompact_univ.image continuous_qH

instance : T2Space H_sus :=
  t2Space_of_closedMap_compact surjective_qH continuous_qH isClosedMap_qH

instance : SecondCountableTopology H_sus :=
  secondCountable_of_closedMap_compact surjective_qH continuous_qH isClosedMap_qH

def pH : H_sus → H0 :=
  Quot.lift glueProj (fun u v huv => by
    rcases huv with rfl | ⟨a, b, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, heq, _⟩
    · rfl
    · exact heq
    · exact heq.symm)

lemma continuous_pH : Continuous pH :=
  continuous_coinduced_dom.mpr continuous_glueProj

lemma pH_qH (u : GlueDom) : pH (qH u) = glueProj u := rfl

def A_sus : Set H_sus := qH '' Set.range Sum.inl
def B_sus : Set H_sus := qH '' Set.range Sum.inr
def C_sus : Set H_sus := pH ⁻¹' (q0 '' X_strip)

lemma pH_inj_on_A : Set.InjOn pH A_sus := by
  rintro _ ⟨_, ⟨a₁, rfl⟩, rfl⟩ _ ⟨_, ⟨a₂, rfl⟩, rfl⟩ heq
  have : a₁ = a₂ := Subtype.ext heq
  subst this; rfl

lemma pH_inj_on_B : Set.InjOn pH B_sus := by
  rintro _ ⟨_, ⟨b₁, rfl⟩, rfl⟩ _ ⟨_, ⟨b₂, rfl⟩, rfl⟩ heq
  have : b₁ = b₂ := Subtype.ext heq
  subst this; rfl

lemma A_union_B_sus : A_sus ∪ B_sus = Set.univ := by
  ext w
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  obtain ⟨u, rfl⟩ := surjective_qH w
  cases u with
  | inl a => exact Or.inl ⟨Sum.inl a, ⟨a, rfl⟩, rfl⟩
  | inr b => exact Or.inr ⟨Sum.inr b, ⟨b, rfl⟩, rfl⟩

lemma isCompact_A_sus : IsCompact A_sus := by
  rw [A_sus, ← Set.image_univ]
  exact (isCompact_univ.image continuous_inl).image continuous_qH

lemma isCompact_B_sus : IsCompact B_sus := by
  rw [B_sus, ← Set.image_univ]
  exact (isCompact_univ.image continuous_inr).image continuous_qH

lemma A_inter_B_sus_eq : A_sus ∩ B_sus = (fun y : { z : H0 // z ∈ J0 } =>
    qH (Sum.inl ⟨y.1, J0_sub_A0 y.2⟩)) '' Set.univ := by
  ext w
  constructor
  · rintro ⟨⟨_, ⟨a, rfl⟩, rfl⟩, ⟨_, ⟨b, rfl⟩, hba⟩⟩
    rw [qH_eq_iff] at hba
    rcases hba with h | ⟨a', b', ⟨h1, h2⟩ | ⟨h1, h2⟩, heq, hJ⟩
    · cases h
    · cases h1
    · have ha : a = a' := Sum.inl.inj h2
      subst ha
      exact ⟨⟨a.1, hJ⟩, Set.mem_univ _, rfl⟩
  · rintro ⟨⟨y, hyJ⟩, _, rfl⟩
    refine ⟨⟨Sum.inl ⟨y, J0_sub_A0 hyJ⟩, ⟨_, rfl⟩, rfl⟩,
      ⟨Sum.inr ⟨y, J0_sub_B0 hyJ⟩, ⟨_, rfl⟩, ?_⟩⟩
    rw [qH_eq_iff]
    exact Or.inr ⟨⟨y, J0_sub_A0 hyJ⟩, ⟨y, J0_sub_B0 hyJ⟩, Or.inr ⟨rfl, rfl⟩, rfl, hyJ⟩

lemma pH_image_J_sus : pH '' (A_sus ∩ B_sus) = J0 := by
  rw [A_inter_B_sus_eq]
  ext y
  simp only [Set.mem_image, Set.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨⟨z, hzJ⟩, rfl⟩, rfl⟩; exact hzJ
  · intro hyJ; exact ⟨_, ⟨⟨y, hyJ⟩, rfl⟩, rfl⟩

lemma isGδ_C_sus : IsGδ C_sus := by
  have hX_Gδ : IsGδ X_strip := isGδ_X_core.preimage continuous_stripVal
  have hqX_Gδ : IsGδ (q0 '' X_strip) :=
    isGδ_image_of_closedMap_saturated surjective_q0 isClosedMap_q0 hX_Gδ sat_X_strip
  exact hqX_Gδ.preimage continuous_pH

lemma dense_C_sus : Dense C_sus := by
  intro w
  have hAB : w ∈ A_sus ∪ B_sus := by rw [A_union_B_sus]; exact Set.mem_univ _
  rcases hAB with ⟨_, ⟨a, rfl⟩, rfl⟩ | ⟨_, ⟨b, rfl⟩, rfl⟩
  · have ha_cl : a.1 ∈ closure (q0 '' (X_strip ∩ U_strip)) := by
      have ha_im : a.1 ∈ q0 '' (U_strip ∪ P01_strip) := A0_eq_image ▸ a.2
      obtain ⟨p, hpUP, hpq⟩ := ha_im
      rw [← closure_X_inter_U_strip] at hpUP
      rw [← hpq]
      exact image_closure_subset_closure_image continuous_q0 ⟨p, hpUP, rfl⟩
    rw [mem_closure_iff]
    intro O hO hwO
    let O_A : Set H0 := Subtype.val '' (Sum.inl ⁻¹' (qH ⁻¹' O))
    -- Use continuity of Sum.inl and qH directly
    have hop : IsOpen ((qH ∘ Sum.inl) ⁻¹' O) := hO.preimage (continuous_qH.comp continuous_inl)
    have hnhd : (qH ∘ Sum.inl) ⁻¹' O ∈ 𝓝 a := hop.mem_nhds hwO
    rw [nhds_induced] at hnhd
    obtain ⟨W, hW_nhd, hW_sub⟩ := hnhd
    obtain ⟨W0, hW0_sub, hW0_op, haW0⟩ := mem_nhds_iff.mp hW_nhd
    obtain ⟨y, hyW0, ⟨p, ⟨hpX, hpU⟩, rfl⟩⟩ := mem_closure_iff.mp ha_cl W0 hW0_op haW0
    have hq0_A : q0 p ∈ A0 := A0_eq_image ▸ ⟨p, Or.inl hpU, rfl⟩
    refine ⟨qH (Sum.inl ⟨q0 p, hq0_A⟩), hW_sub (hW0_sub hyW0), ⟨p, hpX, rfl⟩⟩
  · have hb_cl : b.1 ∈ closure (q0 '' (X_strip ∩ V_strip)) := by
      have hb_im : b.1 ∈ q0 '' (V_strip ∪ P01_strip) := B0_eq_image ▸ b.2
      obtain ⟨p, hpVP, hpq⟩ := hb_im
      rw [← closure_X_inter_V_strip] at hpVP
      rw [← hpq]
      exact image_closure_subset_closure_image continuous_q0 ⟨p, hpVP, rfl⟩
    rw [mem_closure_iff]
    intro O hO hwO
    have hop : IsOpen ((qH ∘ Sum.inr) ⁻¹' O) := hO.preimage (continuous_qH.comp continuous_inr)
    have hnhd : (qH ∘ Sum.inr) ⁻¹' O ∈ 𝓝 b := hop.mem_nhds hwO
    rw [nhds_induced] at hnhd
    obtain ⟨W, hW_nhd, hW_sub⟩ := hnhd
    obtain ⟨W0, hW0_sub, hW0_op, hbW0⟩ := mem_nhds_iff.mp hW_nhd
    obtain ⟨y, hyW0, ⟨p, ⟨hpX, hpV⟩, rfl⟩⟩ := mem_closure_iff.mp hb_cl W0 hW0_op hbW0
    have hq0_B : q0 p ∈ B0 := B0_eq_image ▸ ⟨p, Or.inl hpV, rfl⟩
    refine ⟨qH (Sum.inr ⟨q0 p, hq0_B⟩), hW_sub (hW0_sub hyW0), ⟨p, hpX, rfl⟩⟩

/-! ### Continuous parametrization `ι_X : X_strip → H_sus` and connectedness of `C_sus` -/

private lemma X_strip_mem_A0_or_B0 (p : X_strip) : q0 p.1 ∈ A0 ∨ q0 p.1 ∈ B0 := by
  by_cases hV : p.1 ∈ V_strip
  · exact Or.inr (B0_eq_image ▸ ⟨p.1, Or.inl hV, rfl⟩)
  · left
    rw [A0_eq_image]
    have h1 := Set.ext_iff.mp U_union_V_strip p.1
    simp only [Set.mem_union, Set.mem_compl_iff] at h1
    by_cases hU : p.1 ∈ U_strip
    · exact ⟨p.1, Or.inl hU, rfl⟩
    · exact ⟨p.1, Or.inr (by by_contra hnot; exact (h1.mpr hnot).elim hU hV), rfl⟩

private def ι_X (p : X_strip) : H_sus :=
  if h : q0 p.1 ∈ A0 then qH (Sum.inl ⟨q0 p.1, h⟩)
  else qH (Sum.inr ⟨q0 p.1, (X_strip_mem_A0_or_B0 p).resolve_left h⟩)

private lemma ι_X_eq_inr_of_B0 (p : X_strip) (hB : q0 p.1 ∈ B0) :
    ι_X p = qH (Sum.inr ⟨q0 p.1, hB⟩) := by
  unfold ι_X
  split_ifs with hA
  · rw [qH_eq_iff]
    have hpP : p.1 ∈ P01_strip := by
      have hnotV : p.1 ∉ V_strip := fun hv => hA ⟨p.1, hv, rfl⟩
      have hnotU : p.1 ∉ U_strip := fun hu => hB ⟨p.1, hu, rfl⟩
      have h1 := Set.ext_iff.mp U_union_V_strip p.1
      simp only [Set.mem_union, Set.mem_compl_iff] at h1
      by_contra hnot; exact (h1.mpr hnot).elim hnotU hnotV
    have hpS : p.1 ∈ S01_strip := by
      rcases hpP with h0 | h1
      · left
        by_contra hnotS
        exact p.2.2 (Set.mem_iUnion.mpr ⟨Sum.inl 0, h0, hnotS⟩)
      · right
        by_contra hnotS
        exact p.2.2 (Set.mem_iUnion.mpr ⟨Sum.inl 1, h1, hnotS⟩)
    have hJ : q0 p.1 ∈ J0 := ⟨p.1, by rcases hpS with h | h; exact Or.inl (Or.inr h); exact Or.inr (Or.inr h), rfl⟩
    exact Or.inr ⟨⟨q0 p.1, hA⟩, ⟨q0 p.1, hB⟩, Or.inl ⟨rfl, rfl⟩, rfl, hJ⟩
  · rfl

private lemma continuous_ι_X : Continuous ι_X := by
  rw [continuous_iff_isClosed]
  intro F hF
  let FA : Set X_strip := { p : X_strip | q0 p.1 ∈ A0 }
  let FB : Set X_strip := { p : X_strip | q0 p.1 ∈ B0 }
  have hFA_cl : IsClosed FA := isClosed_A0.preimage (continuous_q0.comp continuous_subtype_val)
  have hFB_cl : IsClosed FB := isClosed_B0.preimage (continuous_q0.comp continuous_subtype_val)
  have heq : ι_X ⁻¹' F = (FA ∩ ι_X ⁻¹' F) ∪ (FB ∩ ι_X ⁻¹' F) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff]
    rcases X_strip_mem_A0_or_B0 p with hA | hB
    · exact ⟨fun h => Or.inl ⟨hA, h⟩, fun h => h.elim And.right And.right⟩
    · exact ⟨fun h => Or.inr ⟨hB, h⟩, fun h => h.elim And.right And.right⟩
  rw [heq]
  have h1 : IsClosed (FA ∩ ι_X ⁻¹' F) := by
    let F1 : Set H0 := Subtype.val '' (Sum.inl ⁻¹' (qH ⁻¹' F))
    have hF1_cl : IsClosed F1 :=
      ((hF.preimage (continuous_qH.comp continuous_inl)).isCompact.image continuous_subtype_val).isClosed
    have hset : FA ∩ ι_X ⁻¹' F = { p : X_strip | q0 p.1 ∈ F1 } := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_preimage, FA, F1, Set.mem_image]
      constructor
      · rintro ⟨hA, hpF⟩
        change q0 p.1 ∈ A0 at hA
        refine ⟨⟨q0 p.1, hA⟩, ?_, rfl⟩
        simpa [ι_X, hA] using hpF
      · rintro ⟨a, haF, ha_eq⟩
        have hA : q0 p.1 ∈ A0 := ha_eq ▸ a.2
        refine ⟨hA, ?_⟩
        have heq_a : (⟨q0 p.1, hA⟩ : { y : H0 // y ∈ A0 }) = a := Subtype.ext ha_eq.symm
        simpa [ι_X, hA, heq_a] using haF
    rw [hset]
    exact hF1_cl.preimage (continuous_q0.comp continuous_subtype_val)
  have h2 : IsClosed (FB ∩ ι_X ⁻¹' F) := by
    let F2 : Set H0 := Subtype.val '' (Sum.inr ⁻¹' (qH ⁻¹' F))
    have hF2_cl : IsClosed F2 :=
      ((hF.preimage (continuous_qH.comp continuous_inr)).isCompact.image continuous_subtype_val).isClosed
    have hset : FB ∩ ι_X ⁻¹' F = { p : X_strip | q0 p.1 ∈ F2 } := by
      ext p
      simp only [Set.mem_inter_iff, Set.mem_preimage, FB, F2, Set.mem_image]
      constructor
      · rintro ⟨hB, hpF⟩
        refine ⟨⟨q0 p.1, hB⟩, ?_, rfl⟩
        rwa [ι_X_eq_inr_of_B0 p hB] at hpF
      · rintro ⟨b, hbF, hb_eq⟩
        have hB : q0 p.1 ∈ B0 := hb_eq ▸ b.2
        refine ⟨hB, ?_⟩
        have heq_b : (⟨q0 p.1, hB⟩ : { y : H0 // y ∈ B0 }) = b := Subtype.ext hb_eq.symm
        rw [ι_X_eq_inr_of_B0 p hB, heq_b]
        exact hbF
    rw [hset]
    exact hF2_cl.preimage (continuous_q0.comp continuous_subtype_val)
  exact h1.union h2

private lemma range_ι_X : Set.range ι_X = C_sus := by
  ext w
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨p.1, p.2, ?_⟩
    unfold ι_X
    split_ifs <;> rfl
  · rintro ⟨p, hpX, hpq⟩
    refine ⟨⟨p, hpX⟩, ?_⟩
    obtain ⟨u, rfl⟩ := surjective_qH w
    change q0 p = glueProj u at hpq
    cases u with
    | inl a =>
      have hA : q0 p ∈ A0 := hpq.symm ▸ a.2
      unfold ι_X
      simp only [hA, ↓reduceDIte]
      exact congrArg (fun x => qH (Sum.inl x)) (Subtype.ext hpq)
    | inr b =>
      have hB : q0 p ∈ B0 := hpq.symm ▸ b.2
      rw [ι_X_eq_inr_of_B0 ⟨p, hpX⟩ hB]
      exact congrArg (fun x => qH (Sum.inr x)) (Subtype.ext hpq)

lemma isConnected_C_sus : IsConnected C_sus := by
  refine ⟨?_, ?_⟩
  · have h0 : (alt, (⟨0, by norm_num, by norm_num⟩ : Set.Icc (0 : ℝ) 1)) ∈ X_strip :=
      boundary_sub_X_core ⟨Set.mem_univ _, Or.inl rfl⟩
    rw [← range_ι_X]
    exact ⟨ι_X ⟨_, h0⟩, ⟨_, h0⟩, rfl⟩
  · intro U₁ U₂ hU₁ hU₂ hcov hne₁ hne₂
    by_contra hdisj
    rw [Set.not_nonempty_iff_eq_empty] at hdisj
    have hop1 : IsOpen (ι_X ⁻¹' U₁) := hU₁.preimage continuous_ι_X
    have hop2 : IsOpen (ι_X ⁻¹' U₂) := hU₂.preimage continuous_ι_X
    -- Lift open sets in X_strip (subtype of Strip, subtype of Cant × ℝ) to open sets G₁, G₂ in Cant × ℝ
    have hlift : ∀ S : Set X_strip, IsOpen S → ∃ G : Set (Cant × ℝ), IsOpen G ∧
        stripVal '' (Subtype.val '' S) = X_core ∩ G := by
      intro S hS
      rw [isOpen_induced_iff] at hS
      obtain ⟨T, hT_op, hT_eq⟩ := hS
      have hsub_em : Topology.IsEmbedding stripVal :=
        Topology.IsEmbedding.id.prodMap Topology.IsEmbedding.subtypeVal
      rw [hsub_em.isInducing.isOpen_iff] at hT_op
      obtain ⟨G, hG_op, hG_eq⟩ := hT_op
      refine ⟨G, hG_op, ?_⟩
      ext z
      constructor
      · rintro ⟨p, ⟨⟨p', hp'X⟩, hp'S, rfl⟩, rfl⟩
        refine ⟨hp'X, ?_⟩
        have hp'T : p' ∈ T := by rw [← hT_eq] at hp'S; exact hp'S
        rw [← hG_eq] at hp'T; exact hp'T
      · rintro ⟨hzX, hzG⟩
        let p : Strip := (z.1, ⟨z.2, (X_core_sub_strip hzX).2⟩)
        have hpT : p ∈ T := by rw [← hG_eq]; exact hzG
        have hpS : (⟨p, hzX⟩ : X_strip) ∈ S := by rw [← hT_eq]; exact hpT
        exact ⟨p, ⟨⟨p, hzX⟩, hpS, rfl⟩, rfl⟩
    obtain ⟨G₁, hG₁, hG₁_eq⟩ := hlift _ hop1
    obtain ⟨G₂, hG₂, hG₂_eq⟩ := hlift _ hop2
    let O : Set (Cant × ℝ) := X_core ∩ G₁
    have hO₂ : X_core \ O = X_core ∩ G₂ := by
      ext z
      constructor
      · rintro ⟨hzX, hznotO⟩
        let p : X_strip := ⟨(z.1, ⟨z.2, (X_core_sub_strip hzX).2⟩), hzX⟩
        have hmemC : ι_X p ∈ C_sus := range_ι_X ▸ ⟨p, rfl⟩
        rcases hcov hmemC with h1 | h2
        · exfalso
          have : z ∈ X_core ∩ G₁ := hG₁_eq ▸ ⟨p.1, ⟨p, h1, rfl⟩, rfl⟩
          exact hznotO this
        · exact hG₂_eq ▸ ⟨p.1, ⟨p, h2, rfl⟩, rfl⟩
      · rintro ⟨hzX, hzG₂⟩
        refine ⟨hzX, fun hzO => ?_⟩
        dsimp only [O] at hzO
        rw [← hG₁_eq] at hzO
        obtain ⟨p1, ⟨q1, hq1, rfl⟩, hp1z⟩ := hzO
        have hz2 : z ∈ stripVal '' (Subtype.val '' (ι_X ⁻¹' U₂)) := by rw [hG₂_eq]; exact ⟨hzX, hzG₂⟩
        obtain ⟨p2, ⟨q2, hq2, rfl⟩, hp2z⟩ := hz2
        have hqeq : q1 = q2 := Subtype.ext (stripVal_injective (hp1z.trans hp2z.symm))
        subst hqeq
        have : ι_X q1 ∈ C_sus ∩ (U₁ ∩ U₂) := ⟨range_ι_X ▸ ⟨q1, rfl⟩, hq1, hq2⟩
        rw [hdisj] at this
        exact this
    let K0 : Set Cant := { x : Cant | (x, (0 : ℝ)) ∈ O }
    have hK0_op : IsOpen K0 := by
      have heq : K0 = (fun x : Cant => (x, (0 : ℝ))) ⁻¹' G₁ := by
        ext x; simp only [K0, O, Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨And.right, fun h => ⟨boundary_sub_X_core ⟨Set.mem_univ _, Or.inl rfl⟩, h⟩⟩
      rw [heq]; exact hG₁.preimage (continuous_id.prodMk continuous_const)
    have hK0_cl : IsClosed K0 := by
      have heq : K0ᶜ = (fun x : Cant => (x, (0 : ℝ))) ⁻¹' G₂ := by
        ext x; simp only [Set.mem_compl_iff, K0, Set.mem_preimage]
        have hx0 : (x, (0 : ℝ)) ∈ X_core := boundary_sub_X_core ⟨Set.mem_univ _, Or.inl rfl⟩
        constructor
        · intro hnot; exact (hO₂ ▸ (show (x, (0 : ℝ)) ∈ X_core \ O from ⟨hx0, hnot⟩)).2
        · intro hG2; exact (hO₂.symm ▸ (show (x, (0 : ℝ)) ∈ X_core ∩ G₂ from ⟨hx0, hG2⟩)).2
      rw [← isOpen_compl_iff, heq]
      exact hG₂.preimage (continuous_id.prodMk continuous_const)
    have htop_bot := clopen_X_core_eq_top_bot hG₁ hG₂ rfl hO₂
    have hinv : ∀ x : Cant, odo x ∈ K0 ↔ x ∈ K0 := by
      intro x
      have hx1_X : (x, (1 : ℝ)) ∈ X_core := boundary_sub_X_core ⟨Set.mem_univ _, Or.inr rfl⟩
      have hox0_X : (odo x, (0 : ℝ)) ∈ X_core := boundary_sub_X_core ⟨Set.mem_univ _, Or.inl rfl⟩
      let p1 : X_strip := ⟨(x, ⟨1, by norm_num, by norm_num⟩), hx1_X⟩
      let p0 : X_strip := ⟨(odo x, ⟨0, by norm_num, by norm_num⟩), hox0_X⟩
      have hqeq : q0 p1.1 = q0 p0.1 := (q0_eq_iff _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      have hι_eq : ι_X p1 = ι_X p0 := by
        have hB1 : q0 p1.1 ∈ B0 := B0_eq_image ▸ ⟨p1.1, Or.inl (y01_mem_V_open x 1 (Or.inr rfl)), rfl⟩
        have hB0 : q0 p0.1 ∈ B0 := hqeq ▸ hB1
        rw [ι_X_eq_inr_of_B0 p1 hB1, ι_X_eq_inr_of_B0 p0 hB0]
        exact congrArg (fun z => qH (Sum.inr z)) (Subtype.ext hqeq)
      have h1_iff : (x, (1 : ℝ)) ∈ O ↔ (odo x, (0 : ℝ)) ∈ O := by
        change (x, (1 : ℝ)) ∈ X_core ∩ G₁ ↔ (odo x, (0 : ℝ)) ∈ X_core ∩ G₁
        rw [← hG₁_eq]
        constructor
        · rintro ⟨r, ⟨r', hr'U, rfl⟩, hr_eq⟩
          have hr'p1 : r' = p1 := Subtype.ext (stripVal_injective hr_eq)
          subst hr'p1
          have hp0U : p0 ∈ ι_X ⁻¹' U₁ := by change ι_X p0 ∈ U₁; rw [← hι_eq]; exact hr'U
          exact ⟨p0.1, ⟨p0, hp0U, rfl⟩, rfl⟩
        · rintro ⟨r, ⟨r', hr'U, rfl⟩, hr_eq⟩
          have hr'p0 : r' = p0 := Subtype.ext (stripVal_injective hr_eq)
          subst hr'p0
          have hp1U : p1 ∈ ι_X ⁻¹' U₁ := by change ι_X p1 ∈ U₁; rw [hι_eq]; exact hr'U
          exact ⟨p1.1, ⟨p1, hp1U, rfl⟩, rfl⟩
      have h0_eq_1 : x ∈ K0 ↔ (x, (1 : ℝ)) ∈ O := by
        change x ∈ { z : Cant | (z, (0 : ℝ)) ∈ O } ↔ x ∈ { z : Cant | (z, (1 : ℝ)) ∈ O }
        rw [htop_bot]
      exact h1_iff.symm.trans h0_eq_1.symm
    rcases clopen_odo_invariant hK0_cl hK0_op hinv with hK_emp | hK_univ
    · have hO_emp : O = ∅ := clopen_X_core_empty_of_bot_empty hG₁ hG₂ rfl hO₂ fun x hx => by
        have : x ∈ K0 := hx; rw [hK_emp] at this; exact this
      obtain ⟨w, hwC, hwU₁⟩ := hne₁
      obtain ⟨p, rfl⟩ := range_ι_X.symm ▸ hwC
      have hpO : stripVal p.1 ∈ O := by change stripVal p.1 ∈ X_core ∩ G₁; rw [← hG₁_eq]; exact ⟨p.1, ⟨p, hwU₁, rfl⟩, rfl⟩
      rw [hO_emp] at hpO; exact hpO
    · have hO_swap : X_core \ (X_core \ O) = O := by
        ext z; constructor
        · rintro ⟨hzX, hnot⟩; by_contra h; exact hnot ⟨hzX, h⟩
        · intro hzO; exact ⟨hzO.1, fun h => h.2 hzO⟩
      have hXO_emp : X_core \ O = ∅ :=
        clopen_X_core_empty_of_bot_empty hG₂ hG₁ hO₂ (hO_swap.symm ▸ rfl) fun x hx => by
          have : x ∈ K0 := by rw [hK_univ]; exact Set.mem_univ _
          exact hx.2 this
      obtain ⟨w, hwC, hwU₂⟩ := hne₂
      obtain ⟨p, rfl⟩ := range_ι_X.symm ▸ hwC
      have hpXO : stripVal p.1 ∈ X_core \ O := by rw [hO₂, ← hG₂_eq]; exact ⟨p.1, ⟨p, hwU₂, rfl⟩, rfl⟩
      rw [hXO_emp] at hpXO; exact hpXO

/-! ### Nonempty complements, seam cardinalities, and total disconnectedness in `H_sus` -/

lemma C_diff_A_sus_nonempty : (C_sus \ A_sus).Nonempty := by
  let p0 : Strip := (alt, ⟨0, by norm_num, by norm_num⟩)
  have hp0X : p0 ∈ X_strip := boundary_sub_X_core ⟨Set.mem_univ _, Or.inl rfl⟩
  have hp0V : p0 ∈ V_strip := y01_mem_V_open alt 0 (Or.inl rfl)
  have hB : q0 p0 ∈ B0 := B0_eq_image ▸ ⟨p0, Or.inl hp0V, rfl⟩
  refine ⟨qH (Sum.inr ⟨q0 p0, hB⟩), ⟨p0, hp0X, rfl⟩, ?_⟩
  rintro ⟨_, ⟨a, rfl⟩, ha_eq⟩
  have hpeq : a.1 = q0 p0 := congrArg pH ha_eq
  exact a.2 (hpeq ▸ ⟨p0, hp0V, rfl⟩)

lemma C_diff_B_sus_nonempty : (C_sus \ B_sus).Nonempty := by
  obtain ⟨r, hrX, _, _, hrIoo⟩ := dense_X_core_inf_in_strip alt 0 (2 / 5) (3 / 5) (by norm_num) (by norm_num) (by norm_num)
  let p : Strip := (r.1, ⟨r.2, (X_core_sub_strip hrX).2⟩)
  have hpU : p ∈ U_strip := by
    have h0 : (r.1, y0Hi r.1) ∈ patchDplus P₀ := by
      refine ⟨fun i => (Nat.not_lt_zero _ i.2).elim, ?_⟩
      change (r.1, patchUnscale P₀ (y0Hi r.1)) ∈ Dplus_base
      rw [show patchUnscale P₀ (y0Hi r.1) = hVal r.1 + nextWeight r.1 from patchUnscale_scale P₀ _]
      by_cases hf : isFin r.1
      · exact Or.inr ⟨hf, by linarith [nextWeight_pos_of_isFin hf], le_rfl⟩
      · have hnw : nextWeight r.1 = 0 := by simp [nextWeight, hf]
        rw [hnw, add_zero]; exact Or.inl ⟨hf, rfl⟩
    have h1 : (r.1, y1Lo r.1) ∈ patchDplus P₁ := by
      refine ⟨fun i => (Nat.not_lt_zero _ i.2).elim, ?_⟩
      change (r.1, patchUnscale P₁ (y1Lo r.1)) ∈ Dplus_base
      rw [show patchUnscale P₁ (y1Lo r.1) = hVal r.1 + nextWeight r.1 from patchUnscale_scale P₁ _]
      by_cases hf : isFin r.1
      · exact Or.inr ⟨hf, by linarith [nextWeight_pos_of_isFin hf], le_rfl⟩
      · have hnw : nextWeight r.1 = 0 := by simp [nextWeight, hf]
        rw [hnw, add_zero]; exact Or.inl ⟨hf, rfl⟩
    have hb0 := (patchDplus_sub_box P₀ h0).2
    have hb1 := (patchDplus_sub_box P₁ h1).2
    dsimp only [P₀, P₁] at hb0 hb1
    exact ⟨lt_trans hb0.2 hrIoo.1, lt_trans hrIoo.2 hb1.1⟩
  have hA : q0 p ∈ A0 := A0_eq_image ▸ ⟨p, Or.inl hpU, rfl⟩
  refine ⟨qH (Sum.inl ⟨q0 p, hA⟩), ⟨p, hrX, rfl⟩, ?_⟩
  rintro ⟨_, ⟨b, rfl⟩, hb_eq⟩
  have hpeq : b.1 = q0 p := congrArg pH hb_eq
  exact b.2 (hpeq ▸ ⟨p, hpU, rfl⟩)

lemma C_inter_J_sus_countable : (C_sus ∩ (A_sus ∩ B_sus)).Countable := by
  have hp_sub : pH '' (C_sus ∩ (A_sus ∩ B_sus)) ⊆ q0 '' S01_strip := by
    rintro y ⟨w, ⟨⟨p, hpX, hpw⟩, hwAB⟩, rfl⟩
    rw [← hpw]
    have hqJ : q0 p ∈ J0 := pH_image_J_sus ▸ ⟨w, hwAB, hpw.symm⟩
    obtain ⟨q, hqJ01, hqp⟩ := hqJ
    have hqP01 : q ∈ P01_strip := by
      rcases hqJ01 with h0 | h1
      · left; rcases h0 with h | h; exact patchD_sub_Dplus _ h; exact patchS_sub_Dplus _ h
      · right; rcases h1 with h | h; exact patchD_sub_Dplus _ h; exact patchS_sub_Dplus _ h
    have hpeq : q = p := q0_inj_on_P01_strip hqP01 hqp
    subst hpeq
    refine ⟨q, ?_, rfl⟩
    rcases hqJ01 with (hD | hS) | (hD | hS)
    · exact (Set.disjoint_left.mp (patchD_disjoint_X_core (Sum.inl 0)) hD hpX).elim
    · exact Or.inl hS
    · exact (Set.disjoint_left.mp (patchD_disjoint_X_core (Sum.inl 1)) hD hpX).elim
    · exact Or.inr hS
  have hS01_cnt : S01_strip.Countable := by
    have h0 : (patchS P₀).Countable := by
      have hdrop0 : ∀ x : Cant, patchDrop P₀ x = x := fun x => by ext n; simp [patchDrop, P₀]
      have heq : patchS P₀ = (fun p : Cant × ℝ => (p.1, patchScale P₀ p.2)) '' S_base := by
        ext ⟨x, y⟩
        constructor
        · rintro ⟨_, hS⟩
          exact ⟨(x, patchUnscale P₀ y), by simpa [patchMap, hdrop0] using hS, Prod.ext rfl (patchScale_unscale P₀ y)⟩
        · rintro ⟨⟨x', y'⟩, hS, hxy⟩
          have hx : x' = x := congrArg Prod.fst hxy
          have hy : patchScale P₀ y' = y := congrArg Prod.snd hxy
          subst hx; subst hy
          exact ⟨fun i => (Nat.not_lt_zero _ i.2).elim, by simpa [patchMap, patchUnscale_scale, hdrop0] using hS⟩
      rw [heq]; exact countable_S_base.image _
    have h1 : (patchS P₁).Countable := by
      have hdrop1 : ∀ x : Cant, patchDrop P₁ x = x := fun x => by ext n; simp [patchDrop, P₁]
      have heq : patchS P₁ = (fun p : Cant × ℝ => (p.1, patchScale P₁ p.2)) '' S_base := by
        ext ⟨x, y⟩
        constructor
        · rintro ⟨_, hS⟩
          exact ⟨(x, patchUnscale P₁ y), by simpa [patchMap, hdrop1] using hS, Prod.ext rfl (patchScale_unscale P₁ y)⟩
        · rintro ⟨⟨x', y'⟩, hS, hxy⟩
          have hx : x' = x := congrArg Prod.fst hxy
          have hy : patchScale P₁ y' = y := congrArg Prod.snd hxy
          subst hx; subst hy
          exact ⟨fun i => (Nat.not_lt_zero _ i.2).elim, by simpa [patchMap, patchUnscale_scale, hdrop1] using hS⟩
      rw [heq]; exact countable_S_base.image _
    exact (h0.union h1).preimage stripVal_injective
  have him_cnt : (pH '' (C_sus ∩ (A_sus ∩ B_sus))).Countable :=
    (hS01_cnt.image q0).mono hp_sub
  have : Countable (pH '' (C_sus ∩ (A_sus ∩ B_sus))) := him_cnt.to_subtype
  have hinj : Function.Injective (fun w : (C_sus ∩ (A_sus ∩ B_sus) : Set H_sus) =>
      (⟨pH w.1, ⟨w.1, w.2, rfl⟩⟩ : pH '' (C_sus ∩ (A_sus ∩ B_sus)))) :=
    fun a b h => Subtype.ext (pH_inj_on_A a.2.2.1 b.2.2.1 (congrArg Subtype.val h))
  exact Set.countable_coe_iff.mp hinj.countable

lemma C_inter_J_sus_infinite : (C_sus ∩ (A_sus ∩ B_sus)).Infinite := by
  let mkPt : { x : Cant // isFin x } → Strip := fun ⟨x, hx⟩ =>
    let y := patchScale P₀ (hVal x)
    have hS : (x, y) ∈ patchS P₀ := ⟨fun i => (Nat.not_lt_zero _ i.2).elim, hx, by
      change patchUnscale P₀ y = hVal x; exact patchUnscale_scale P₀ _⟩
    (x, ⟨y, (X_core_sub_strip (patchS_sub_X_core (Sum.inl 0) hS)).2⟩)
  have hmkS : ∀ u, stripVal (mkPt u) ∈ patchS P₀ := fun ⟨x, hx⟩ =>
    ⟨fun i => (Nat.not_lt_zero _ i.2).elim, hx, patchUnscale_scale P₀ _⟩
  let f : { x : Cant // isFin x } → H_sus := fun u =>
    have hJ : q0 (mkPt u) ∈ J0 := ⟨mkPt u, Or.inl (Or.inr (hmkS u)), rfl⟩
    qH (Sum.inl ⟨q0 (mkPt u), J0_sub_A0 hJ⟩)
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ heq
    have hp : q0 (mkPt u₁) = q0 (mkPt u₂) := congrArg pH heq
    have hst := q0_inj_on_P01_strip (p := mkPt u₁) (Or.inl (patchS_sub_Dplus P₀ (hmkS u₁))) hp
    exact Subtype.ext (congrArg Prod.fst hst)
  have hf_mem : ∀ u, f u ∈ C_sus ∩ (A_sus ∩ B_sus) := by
    intro u
    have hX : mkPt u ∈ X_strip := patchS_sub_X_core (Sum.inl 0) (hmkS u)
    have hJ : q0 (mkPt u) ∈ J0 := ⟨mkPt u, Or.inl (Or.inr (hmkS u)), rfl⟩
    refine ⟨⟨mkPt u, hX, rfl⟩, ?_⟩
    rw [A_inter_B_sus_eq]
    exact ⟨⟨q0 (mkPt u), hJ⟩, Set.mem_univ _, rfl⟩
  have : Infinite { x : Cant // isFin x } := infinite_isFin.to_subtype
  exact (Set.infinite_range_of_injective hf_inj).mono (Set.range_subset_iff.mpr hf_mem)

lemma not_countable_J_sus : ¬ (A_sus ∩ B_sus).Countable := by
  intro hc
  let mkPt : { x : Cant // isInf x } → Strip := fun ⟨x, hx⟩ =>
    let y := patchScale P₀ (hVal x)
    have hD : (x, y) ∈ patchD P₀ := ⟨fun i => (Nat.not_lt_zero _ i.2).elim, Or.inl ⟨hx, by
      change patchUnscale P₀ y = hVal x; exact patchUnscale_scale P₀ _⟩⟩
    have hbox := (patchDplus_sub_box P₀ (patchD_sub_Dplus P₀ hD)).2
    (x, ⟨y, le_of_lt (lt_trans P₀.hlo hbox.1), le_of_lt (lt_trans hbox.2 P₀.hhi)⟩)
  have hmkD : ∀ u, stripVal (mkPt u) ∈ patchD P₀ := fun ⟨x, hx⟩ =>
    ⟨fun i => (Nat.not_lt_zero _ i.2).elim, Or.inl ⟨hx, patchUnscale_scale P₀ _⟩⟩
  let f : { x : Cant // isInf x } → H_sus := fun u =>
    have hJ : q0 (mkPt u) ∈ J0 := ⟨mkPt u, Or.inl (Or.inl (hmkD u)), rfl⟩
    qH (Sum.inl ⟨q0 (mkPt u), J0_sub_A0 hJ⟩)
  have hf_inj : Function.Injective f := by
    intro u₁ u₂ heq
    have hp : q0 (mkPt u₁) = q0 (mkPt u₂) := congrArg pH heq
    have hst := q0_inj_on_P01_strip (p := mkPt u₁) (Or.inl (patchD_sub_Dplus P₀ (hmkD u₁))) hp
    exact Subtype.ext (congrArg Prod.fst hst)
  have hf_mem : Set.range f ⊆ A_sus ∩ B_sus := by
    rintro _ ⟨u, rfl⟩
    have hJ : q0 (mkPt u) ∈ J0 := ⟨mkPt u, Or.inl (Or.inl (hmkD u)), rfl⟩
    rw [A_inter_B_sus_eq]
    exact ⟨⟨q0 (mkPt u), hJ⟩, Set.mem_univ _, rfl⟩
  have hcnt_sub : ({ x : Cant | isInf x }).Countable := by
    have h1 : (Set.univ : Set { x : Cant // isInf x }).Countable := by
      have h := (hc.mono hf_mem).preimage hf_inj
      rwa [Set.preimage_range] at h
    have heq : { x : Cant | isInf x } = Subtype.val '' (Set.univ : Set { x : Cant // isInf x }) := by
      ext x; simp
    rw [heq]; exact h1.image _
  exact not_countable_isInf hcnt_sub

/-! ### Total disconnectedness of `(C ∩ A) ∪ J` and `(C ∩ B) ∪ J` in `H_sus` -/

private lemma isTotallyDisconnected_of_continuous_injOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} {T : Set Y} {f : S → Y} (hf_cont : Continuous f) (hf_inj : Function.Injective f)
    (hf_range : Set.range f ⊆ T) (hT : IsTotallyDisconnected T) :
    IsTotallyDisconnected S := by
  intro s hs hpre x hx y hy
  let s' : Set S := Subtype.val ⁻¹' s
  have hs'_pre : IsPreconnected s' := by
    have hval : IsPreconnected (Subtype.val '' s') := by
      rwa [Subtype.image_preimage_coe, Set.inter_eq_right.mpr hs]
    exact (Topology.IsInducing.subtypeVal.isPreconnected_image).mp hval
  have hsub : (f '' s').Subsingleton :=
    hT _ ((Set.image_subset_range f s').trans hf_range) (hs'_pre.image f hf_cont.continuousOn)
  have heq : f ⟨x, hs hx⟩ = f ⟨y, hs hy⟩ := hsub ⟨⟨x, hs hx⟩, hx, rfl⟩ ⟨⟨y, hs hy⟩, hy, rfl⟩
  exact congrArg Subtype.val (hf_inj heq)

lemma isTotallyDisconnected_CA_J_sus :
    IsTotallyDisconnected ((C_sus ∩ A_sus) ∪ (A_sus ∩ B_sus)) := by
  let T_A : Set Strip := (X_strip ∩ U_strip) ∪ J01_strip
  have hTA_sat : q0 ⁻¹' (q0 '' T_A) = T_A := by
    ext p
    constructor
    · rintro ⟨q, hqTA, hqp⟩
      rcases hqTA with ⟨hqX, hqU⟩ | hqJ
      · left
        have hpX : p ∈ X_strip := sat_X_strip ▸ ⟨q, hqX, hqp⟩
        have hpU : p ∈ U_strip := sat_U_strip ▸ ⟨q, hqU, hqp⟩
        exact ⟨hpX, hpU⟩
      · right
        have hqP : q ∈ P01_strip := by
          rcases hqJ with (h | h) | (h | h)
          · exact Or.inl (patchD_sub_Dplus _ h)
          · exact Or.inl (patchS_sub_Dplus _ h)
          · exact Or.inr (patchD_sub_Dplus _ h)
          · exact Or.inr (patchS_sub_Dplus _ h)
        have : q = p := q0_inj_on_P01_strip hqP hqp
        rwa [← this]
    · exact fun hp => ⟨p, hp, rfl⟩
  have hq0_inj_TA : Set.InjOn q0 T_A := by
    intro p hp q hq hqp
    rw [q0_eq_iff] at hqp
    rcases hqp with rfl | ⟨hp1, _, _⟩ | ⟨hp0, _, _⟩ | ⟨idx, hpD, _⟩
    · rfl
    · exfalso
      rcases hp with ⟨_, hpU⟩ | hpJ
      · exact Set.disjoint_left.mp disjoint_U_open_V_open hpU (y01_mem_V_open p.1 p.2.1 (Or.inr hp1))
      · rcases hpJ with (h | h) | (h | h)
        · have hb := (patchDplus_sub_box P₀ (patchD_sub_Dplus _ h)).2; change p.2.1 ∈ _ at hb; linarith [hb.2, P₀.hhi]
        · have hb := (patchDplus_sub_box P₀ (patchS_sub_Dplus _ h)).2; change p.2.1 ∈ _ at hb; linarith [hb.2, P₀.hhi]
        · have hb := (patchDplus_sub_box P₁ (patchD_sub_Dplus _ h)).2; change p.2.1 ∈ _ at hb; linarith [hb.2, P₁.hhi]
        · have hb := (patchDplus_sub_box P₁ (patchS_sub_Dplus _ h)).2; change p.2.1 ∈ _ at hb; linarith [hb.2, P₁.hhi]
    · exfalso
      rcases hp with ⟨_, hpU⟩ | hpJ
      · exact Set.disjoint_left.mp disjoint_U_open_V_open hpU (y01_mem_V_open p.1 p.2.1 (Or.inl hp0))
      · rcases hpJ with (h | h) | (h | h)
        · have hb := (patchDplus_sub_box P₀ (patchD_sub_Dplus _ h)).2; change p.2.1 ∈ _ at hb; linarith [hb.1, P₀.hlo]
        · have hb := (patchDplus_sub_box P₀ (patchS_sub_Dplus _ h)).2; change p.2.1 ∈ _ at hb; linarith [hb.1, P₀.hlo]
        · have hb := (patchDplus_sub_box P₁ (patchD_sub_Dplus _ h)).2; change p.2.1 ∈ _ at hb; linarith [hb.1, P₁.hlo]
        · have hb := (patchDplus_sub_box P₁ (patchS_sub_Dplus _ h)).2; change p.2.1 ∈ _ at hb; linarith [hb.1, P₁.hlo]
    · exfalso
      rcases hp with ⟨hpX, _⟩ | hpJ
      · exact Set.disjoint_left.mp (patchD_disjoint_X_core (Sum.inr idx)) hpD hpX
      · rcases hpJ with (h | h) | (h | h)
        · exact Set.disjoint_left.mp (getPatch_disjoint (i := Sum.inl 0) (j := Sum.inr idx) Sum.inl_ne_inr)
            (patchD_sub_Dplus _ h) (patchD_sub_Dplus _ hpD)
        · exact Set.disjoint_left.mp (getPatch_disjoint (i := Sum.inl 0) (j := Sum.inr idx) Sum.inl_ne_inr)
            (patchS_sub_Dplus _ h) (patchD_sub_Dplus _ hpD)
        · exact Set.disjoint_left.mp (getPatch_disjoint (i := Sum.inl 1) (j := Sum.inr idx) Sum.inl_ne_inr)
            (patchD_sub_Dplus _ h) (patchD_sub_Dplus _ hpD)
        · exact Set.disjoint_left.mp (getPatch_disjoint (i := Sum.inl 1) (j := Sum.inr idx) Sum.inl_ne_inr)
            (patchS_sub_Dplus _ h) (patchD_sub_Dplus _ hpD)
  have hp_sub : pH '' ((C_sus ∩ A_sus) ∪ (A_sus ∩ B_sus)) ⊆ q0 '' T_A := by
    rintro y ⟨w, ⟨⟨p, hpX, hpw⟩, hwA⟩ | hwAB, rfl⟩
    · rw [← hpw]
      have hA : q0 p ∈ A0 := by
        obtain ⟨_, ⟨a, rfl⟩, rfl⟩ := hwA; exact hpw ▸ a.2
      by_cases hpU : p ∈ U_strip
      · exact ⟨p, Or.inl ⟨hpX, hpU⟩, rfl⟩
      · have hpP : p ∈ P01_strip := by
          have hpV : p ∉ V_strip := fun hv => hA ⟨p, hv, rfl⟩
          have h1 := Set.ext_iff.mp U_union_V_strip p
          simp only [Set.mem_union, Set.mem_compl_iff] at h1
          by_contra hnot; exact (h1.mpr hnot).elim hpU hpV
        refine ⟨p, Or.inr ?_, rfl⟩
        rcases hpP with h0 | h1
        · left; right; by_contra hnotS; exact hpX.2 (Set.mem_iUnion.mpr ⟨Sum.inl 0, h0, hnotS⟩)
        · right; right; by_contra hnotS; exact hpX.2 (Set.mem_iUnion.mpr ⟨Sum.inl 1, h1, hnotS⟩)
    · have hJ : pH w ∈ J0 := pH_image_J_sus ▸ ⟨w, hwAB, rfl⟩
      obtain ⟨p, hpJ, hpw⟩ := hJ
      exact ⟨p, Or.inr hpJ, hpw⟩
  let f : ((C_sus ∩ A_sus) ∪ (A_sus ∩ B_sus) : Set H_sus) → Cant × ℝ :=
    fun w => stripVal (hp_sub ⟨w.1, w.2, rfl⟩).choose
  have hf_spec : ∀ w : ((C_sus ∩ A_sus) ∪ (A_sus ∩ B_sus) : Set H_sus),
      (hp_sub ⟨w.1, w.2, rfl⟩).choose ∈ T_A ∧ q0 (hp_sub ⟨w.1, w.2, rfl⟩).choose = pH w.1 :=
    fun w => (hp_sub ⟨w.1, w.2, rfl⟩).choose_spec
  have hf_inj : Function.Injective f := by
    intro w1 w2 hfeq
    have hp_eq : (hp_sub ⟨w1.1, w1.2, rfl⟩).choose = (hp_sub ⟨w2.1, w2.2, rfl⟩).choose :=
      stripVal_injective hfeq
    have hpH_eq : pH w1.1 = pH w2.1 :=
      (hf_spec w1).2.symm.trans ((congrArg q0 hp_eq).trans (hf_spec w2).2)
    have hw1A : w1.1 ∈ A_sus := w1.2.elim And.right And.left
    have hw2A : w2.1 ∈ A_sus := w2.2.elim And.right And.left
    exact Subtype.ext (pH_inj_on_A hw1A hw2A hpH_eq)
  have hf_cont : Continuous f := by
    rw [continuous_def]
    intro O hO
    let O_st : Set Strip := stripVal ⁻¹' O
    have hO_st : IsOpen O_st := hO.preimage continuous_stripVal
    let V0 : Set H0 := (q0 '' O_stᶜ)ᶜ
    have hV0_op : IsOpen V0 := (isClosedMap_q0 _ hO_st.isClosed_compl).isOpen_compl
    have heq : f ⁻¹' O = (pH ∘ Subtype.val) ⁻¹' V0 := by
      ext w
      simp only [Set.mem_preimage, Function.comp_apply, V0, Set.mem_compl_iff]
      constructor
      · rintro hwO ⟨p, hpnotO, hpq⟩
        have hp_mem : p ∈ T_A := hTA_sat ▸ ⟨(hp_sub ⟨w.1, w.2, rfl⟩).choose, (hf_spec w).1,
          (hf_spec w).2.trans hpq.symm⟩
        have hpeq : p = (hp_sub ⟨w.1, w.2, rfl⟩).choose :=
          hq0_inj_TA hp_mem (hf_spec w).1 (hpq.trans (hf_spec w).2.symm)
        exact hpnotO (hpeq.symm ▸ hwO)
      · intro hnot
        by_contra hnotO
        exact hnot ⟨(hp_sub ⟨w.1, w.2, rfl⟩).choose, hnotO, (hf_spec w).2⟩
    rw [heq]
    exact hV0_op.preimage (continuous_pH.comp continuous_subtype_val)
  have hf_range : Set.range f ⊆ X_core ∪ (Set.univ ×ˢ ({0, 1} : Set ℝ)) ∪ patchJ P₀ ∪ patchJ P₁ := by
    rintro _ ⟨w, rfl⟩
    rcases (hf_spec w).1 with ⟨hpX, _⟩ | (hJ0 | hJ1)
    · exact Or.inl (Or.inl (Or.inl hpX))
    · exact Or.inl (Or.inr hJ0)
    · exact Or.inr hJ1
  exact isTotallyDisconnected_of_continuous_injOn hf_cont hf_inj hf_range isTotallyDisconnected_X_core_union_J01

lemma isTotallyDisconnected_CB_J_sus :
    IsTotallyDisconnected ((C_sus ∩ B_sus) ∪ (A_sus ∩ B_sus)) := by
  let T_B : Set Strip := (X_strip ∩ V_strip) ∪ J01_strip
  have hTB_sat : q0 ⁻¹' (q0 '' T_B) = T_B := by
    ext p
    constructor
    · rintro ⟨q, hqTB, hqp⟩
      rcases hqTB with ⟨hqX, hqV⟩ | hqJ
      · exact Or.inl ⟨sat_X_strip ▸ ⟨q, hqX, hqp⟩, sat_V_strip ▸ ⟨q, hqV, hqp⟩⟩
      · right
        have hqP : q ∈ P01_strip := by
          rcases hqJ with (h | h) | (h | h)
          · exact Or.inl (patchD_sub_Dplus _ h)
          · exact Or.inl (patchS_sub_Dplus _ h)
          · exact Or.inr (patchD_sub_Dplus _ h)
          · exact Or.inr (patchS_sub_Dplus _ h)
        have : q = p := q0_inj_on_P01_strip hqP hqp
        rwa [← this]
    · exact fun hp => ⟨p, hp, rfl⟩
  have hTB_no_half : ∀ p ∈ T_B, p.2.1 < 1 / 2 ∨ 1 / 2 < p.2.1 := by
    intro p hp
    have h0 : (p.1, y0Lo p.1) ∈ patchDplus P₀ := by
      refine ⟨fun i => (Nat.not_lt_zero _ i.2).elim, ?_⟩
      change (p.1, patchUnscale P₀ (y0Lo p.1)) ∈ Dplus_base
      rw [show patchUnscale P₀ (y0Lo p.1) = hVal p.1 - nextWeight p.1 from patchUnscale_scale P₀ _]
      by_cases hf : isFin p.1
      · exact Or.inr ⟨hf, le_rfl, by linarith [nextWeight_pos_of_isFin hf]⟩
      · have hnw : nextWeight p.1 = 0 := by simp [nextWeight, hf]
        rw [hnw, sub_zero]; exact Or.inl ⟨hf, rfl⟩
    have h1 : (p.1, y1Hi p.1) ∈ patchDplus P₁ := by
      refine ⟨fun i => (Nat.not_lt_zero _ i.2).elim, ?_⟩
      change (p.1, patchUnscale P₁ (y1Hi p.1)) ∈ Dplus_base
      rw [show patchUnscale P₁ (y1Hi p.1) = hVal p.1 - nextWeight p.1 from patchUnscale_scale P₁ _]
      by_cases hf : isFin p.1
      · exact Or.inr ⟨hf, le_rfl, by linarith [nextWeight_pos_of_isFin hf]⟩
      · have hnw : nextWeight p.1 = 0 := by simp [nextWeight, hf]
        rw [hnw, sub_zero]; exact Or.inl ⟨hf, rfl⟩
    have hb0 := (patchDplus_sub_box P₀ h0).2
    have hb1 := (patchDplus_sub_box P₁ h1).2
    dsimp only [P₀, P₁] at hb0 hb1
    rcases hp with ⟨_, hpV⟩ | (hpJ0 | hpJ1)
    · rcases hpV with hlt | hgt
      · left; dsimp only [stripVal] at hlt; linarith [hb0.2]
      · right; dsimp only [stripVal] at hgt; linarith [hb1.1]
    · left
      have hb := (patchDplus_sub_box P₀ (by rcases hpJ0 with h | h; exact patchD_sub_Dplus _ h; exact patchS_sub_Dplus _ h)).2
      change p.2.1 ∈ _ at hb; dsimp only [P₀] at hb; linarith [hb.2]
    · right
      have hb := (patchDplus_sub_box P₁ (by rcases hpJ1 with h | h; exact patchD_sub_Dplus _ h; exact patchS_sub_Dplus _ h)).2
      change p.2.1 ∈ _ at hb; dsimp only [P₁] at hb; linarith [hb.1]
  let fB : Strip → Cant × ℝ := fun p => if p.2.1 ≤ 1 / 2 then (p.1, p.2.1) else (odo p.1, p.2.1 - 1)
  have hfB_eq_iff : ∀ p ∈ T_B, ∀ q ∈ T_B, fB p = fB q ↔ q0 p = q0 q := by
    intro p hp q hq
    constructor
    · intro hfeq
      rw [q0_eq_iff]
      unfold fB at hfeq
      split_ifs at hfeq with h1 h2 h2
      · exact Or.inl (stripVal_injective hfeq)
      · have hy : p.2.1 = q.2.1 - 1 := congrArg Prod.snd hfeq
        have hp0 : p.2.1 = 0 := by linarith [p.2.2.1, q.2.2.2]
        have hq1 : q.2.1 = 1 := by linarith [p.2.2.1, q.2.2.2]
        have hx : p.1 = odo q.1 := congrArg Prod.fst hfeq
        exact Or.inr (Or.inr (Or.inl ⟨hp0, hq1, hx⟩))
      · have hy : p.2.1 - 1 = q.2.1 := congrArg Prod.snd hfeq
        have hp1 : p.2.1 = 1 := by linarith [p.2.2.2, q.2.2.1]
        have hq0 : q.2.1 = 0 := by linarith [p.2.2.2, q.2.2.1]
        have hx : odo p.1 = q.1 := congrArg Prod.fst hfeq
        exact Or.inr (Or.inl ⟨hp1, hq0, hx.symm⟩)
      · have hx : odo p.1 = odo q.1 := congrArg Prod.fst hfeq
        have hy : p.2.1 - 1 = q.2.1 - 1 := congrArg Prod.snd hfeq
        have hx' : p.1 = q.1 := by rw [← odoInv_odo p.1, ← odoInv_odo q.1, hx]
        have hy' : p.2.1 = q.2.1 := by linarith
        exact Or.inl (stripVal_injective (Prod.ext hx' hy'))
    · intro hqp
      rw [q0_eq_iff] at hqp
      rcases hqp with rfl | ⟨hp1, hq0, hq_odo⟩ | ⟨hp0, hq1, hp_odo⟩ | ⟨idx, hpD, _⟩
      · rfl
      · unfold fB
        have h1 : ¬ p.2.1 ≤ 1 / 2 := by linarith
        have h2 : q.2.1 ≤ 1 / 2 := by linarith
        simp only [h1, h2, ↓reduceIte]
        exact Prod.ext hq_odo.symm (by linarith)
      · unfold fB
        have h1 : p.2.1 ≤ 1 / 2 := by linarith
        have h2 : ¬ q.2.1 ≤ 1 / 2 := by linarith
        simp only [h1, h2, ↓reduceIte]
        exact Prod.ext hp_odo (by linarith)
      · exfalso
        rcases hp with ⟨hpX, _⟩ | hpJ
        · exact Set.disjoint_left.mp (patchD_disjoint_X_core (Sum.inr idx)) hpD hpX
        · rcases hpJ with (h | h) | (h | h)
          · exact Set.disjoint_left.mp (getPatch_disjoint (i := Sum.inl 0) (j := Sum.inr idx) Sum.inl_ne_inr)
              (patchD_sub_Dplus _ h) (patchD_sub_Dplus _ hpD)
          · exact Set.disjoint_left.mp (getPatch_disjoint (i := Sum.inl 0) (j := Sum.inr idx) Sum.inl_ne_inr)
              (patchS_sub_Dplus _ h) (patchD_sub_Dplus _ hpD)
          · exact Set.disjoint_left.mp (getPatch_disjoint (i := Sum.inl 1) (j := Sum.inr idx) Sum.inl_ne_inr)
              (patchD_sub_Dplus _ h) (patchD_sub_Dplus _ hpD)
          · exact Set.disjoint_left.mp (getPatch_disjoint (i := Sum.inl 1) (j := Sum.inr idx) Sum.inl_ne_inr)
              (patchS_sub_Dplus _ h) (patchD_sub_Dplus _ hpD)
  have hp_sub : pH '' ((C_sus ∩ B_sus) ∪ (A_sus ∩ B_sus)) ⊆ q0 '' T_B := by
    rintro y ⟨w, ⟨⟨p, hpX, hpw⟩, hwB⟩ | hwAB, rfl⟩
    · rw [← hpw]
      have hB : q0 p ∈ B0 := by
        obtain ⟨_, ⟨b, rfl⟩, rfl⟩ := hwB; exact hpw ▸ b.2
      by_cases hpV : p ∈ V_strip
      · exact ⟨p, Or.inl ⟨hpX, hpV⟩, rfl⟩
      · have hpP : p ∈ P01_strip := by
          have hpU : p ∉ U_strip := fun hu => hB ⟨p, hu, rfl⟩
          have h1 := Set.ext_iff.mp U_union_V_strip p
          simp only [Set.mem_union, Set.mem_compl_iff] at h1
          by_contra hnot; exact (h1.mpr hnot).elim hpU hpV
        refine ⟨p, Or.inr ?_, rfl⟩
        rcases hpP with h0 | h1
        · left; right; by_contra hnotS; exact hpX.2 (Set.mem_iUnion.mpr ⟨Sum.inl 0, h0, hnotS⟩)
        · right; right; by_contra hnotS; exact hpX.2 (Set.mem_iUnion.mpr ⟨Sum.inl 1, h1, hnotS⟩)
    · have hJ : pH w ∈ J0 := pH_image_J_sus ▸ ⟨w, hwAB, rfl⟩
      obtain ⟨p, hpJ, hpw⟩ := hJ
      exact ⟨p, Or.inr hpJ, hpw⟩
  let g : ((C_sus ∩ B_sus) ∪ (A_sus ∩ B_sus) : Set H_sus) → Cant × ℝ :=
    fun w => fB (hp_sub ⟨w.1, w.2, rfl⟩).choose
  have hg_spec : ∀ w : ((C_sus ∩ B_sus) ∪ (A_sus ∩ B_sus) : Set H_sus),
      (hp_sub ⟨w.1, w.2, rfl⟩).choose ∈ T_B ∧ q0 (hp_sub ⟨w.1, w.2, rfl⟩).choose = pH w.1 :=
    fun w => (hp_sub ⟨w.1, w.2, rfl⟩).choose_spec
  have hg_inj : Function.Injective g := by
    intro w1 w2 hgeq
    have hq_eq : q0 (hp_sub ⟨w1.1, w1.2, rfl⟩).choose = q0 (hp_sub ⟨w2.1, w2.2, rfl⟩).choose :=
      (hfB_eq_iff _ (hg_spec w1).1 _ (hg_spec w2).1).mp hgeq
    have hpH_eq : pH w1.1 = pH w2.1 := (hg_spec w1).2.symm.trans (hq_eq.trans (hg_spec w2).2)
    have hw1B : w1.1 ∈ B_sus := w1.2.elim And.right And.right
    have hw2B : w2.1 ∈ B_sus := w2.2.elim And.right And.right
    exact Subtype.ext (pH_inj_on_B hw1B hw2B hpH_eq)
  have hg_cont : Continuous g := by
    rw [continuous_def]
    intro O hO
    let O_lo : Set Strip := { p : Strip | p.2.1 < 1 / 2 ∧ (p.1, p.2.1) ∈ O }
    let O_hi : Set Strip := { p : Strip | 1 / 2 < p.2.1 ∧ (odo p.1, p.2.1 - 1) ∈ O }
    have hO_st : IsOpen (O_lo ∪ O_hi) := by
      have h1 : IsOpen O_lo :=
        (isOpen_Iio.preimage (continuous_subtype_val.comp continuous_snd)).inter
          (hO.preimage continuous_stripVal)
      have h2 : IsOpen O_hi := by
        change IsOpen ({ p : Strip | (1 / 2 : ℝ) < p.2.1 } ∩ (fun p : Strip => (odo p.1, p.2.1 - 1)) ⁻¹' O)
        exact (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd)).inter
          (hO.preimage ((continuous_odo.comp continuous_fst).prodMk
            ((continuous_subtype_val.comp continuous_snd).sub continuous_const)))
      exact h1.union h2
    have hmem_O_st : ∀ p ∈ T_B, p ∈ O_lo ∪ O_hi ↔ fB p ∈ O := by
      intro p hp
      rcases hTB_no_half p hp with hlt | hgt
      · have hle : p.2.1 ≤ 1 / 2 := le_of_lt hlt
        simp only [O_lo, O_hi, Set.mem_union, fB, hle, ↓reduceIte]
        constructor
        · rintro (⟨_, h⟩ | ⟨hgt', _⟩)
          · exact h
          · linarith
        · intro h; exact Or.inl ⟨hlt, h⟩
      · have hnle : ¬ p.2.1 ≤ 1 / 2 := not_le.mpr hgt
        simp only [O_lo, O_hi, Set.mem_union, fB, hnle, ↓reduceIte]
        constructor
        · rintro (⟨hlt', _⟩ | ⟨_, h⟩)
          · linarith
          · exact h
        · intro h; exact Or.inr ⟨hgt, h⟩
    let V0 : Set H0 := (q0 '' (O_lo ∪ O_hi)ᶜ)ᶜ
    have hV0_op : IsOpen V0 := (isClosedMap_q0 _ hO_st.isClosed_compl).isOpen_compl
    have heq : g ⁻¹' O = (pH ∘ Subtype.val) ⁻¹' V0 := by
      ext w
      simp only [Set.mem_preimage, Function.comp_apply, V0, Set.mem_compl_iff]
      constructor
      · rintro hwO ⟨p, hpnotO, hpq⟩
        have hp_mem : p ∈ T_B := hTB_sat ▸ ⟨(hp_sub ⟨w.1, w.2, rfl⟩).choose, (hg_spec w).1,
          (hg_spec w).2.trans hpq.symm⟩
        have hfeq : fB p = fB (hp_sub ⟨w.1, w.2, rfl⟩).choose :=
          (hfB_eq_iff p hp_mem _ (hg_spec w).1).mpr (hpq.trans (hg_spec w).2.symm)
        exact hpnotO ((hmem_O_st p hp_mem).mpr (hfeq ▸ hwO))
      · intro hnot
        by_contra hnotO
        exact hnot ⟨(hp_sub ⟨w.1, w.2, rfl⟩).choose,
          fun hm => hnotO ((hmem_O_st _ (hg_spec w).1).mp hm), (hg_spec w).2⟩
    rw [heq]
    exact hV0_op.preimage (continuous_pH.comp continuous_subtype_val)
  -- Show fB '' T_B is totally disconnected
  have htd_img : IsTotallyDisconnected (fB '' T_B) := by
    intro s hs hpre p1 hp1 p2 hp2
    have hfst : (Prod.fst '' s).Subsingleton :=
      isTotallyDisconnected_cant _ (Set.subset_univ _) (hpre.image Prod.fst continuous_fst.continuousOn)
    have hx_eq : p1.1 = p2.1 := hfst ⟨p1, hp1, rfl⟩ ⟨p2, hp2, rfl⟩
    let x := p1.1
    have hall_x : ∀ p ∈ s, p.1 = x := fun p hp => hfst ⟨p, hp, rfl⟩ ⟨p1, hp1, rfl⟩
    by_contra hne
    have hy_ne : p1.2 ≠ p2.2 := fun hy => hne (Prod.ext hx_eq hy)
    let a := min p1.2 p2.2
    let b := max p1.2 p2.2
    have hab : a < b := by rcases lt_or_gt_of_ne hy_ne with h | h <;> simp [a, b, le_of_lt h, h]
    have ha_mem : a ∈ Prod.snd '' s := by
      dsimp only [a]
      rcases le_total p1.2 p2.2 with h | h
      · rw [min_eq_left h]; exact ⟨p1, hp1, rfl⟩
      · rw [min_eq_right h]; exact ⟨p2, hp2, rfl⟩
    have hb_mem : b ∈ Prod.snd '' s := by
      dsimp only [b]
      rcases le_total p1.2 p2.2 with h | h
      · rw [max_eq_right h]; exact ⟨p2, hp2, rfl⟩
      · rw [max_eq_left h]; exact ⟨p1, hp1, rfl⟩
    have hIcc_sub : Set.Icc a b ⊆ Prod.snd '' s :=
      (hpre.image Prod.snd continuous_snd.continuousOn).Icc_subset ha_mem hb_mem
    let BaseT : Set (Cant × ℝ) := X_core ∪ (Set.univ ×ˢ ({0, 1} : Set ℝ)) ∪ patchJ P₀ ∪ patchJ P₁
    by_cases hbpos : 0 < b
    · let u := max a 0
      have huv : u < b := max_lt hab hbpos
      have hseg_sub : {x} ×ˢ Set.Ioo u b ⊆ BaseT := by
        rintro ⟨x', y⟩ ⟨hx', hy⟩
        rw [Set.mem_singleton_iff] at hx'; subst hx'
        have hy_pos : 0 < y := lt_of_le_of_lt (le_max_right a 0) hy.1
        obtain ⟨z, hzs, hzy⟩ := hIcc_sub ⟨le_trans (le_max_left a 0) (le_of_lt hy.1), le_of_lt hy.2⟩
        have hz_eq : z = (x, y) := Prod.ext (hall_x z hzs) hzy
        obtain ⟨q, hqTB, hfq⟩ := hs hzs
        rw [hz_eq] at hfq
        unfold fB at hfq
        split_ifs at hfq with hle
        · have hqv : stripVal q = (x, y) := hfq
          rw [← hqv]
          rcases hqTB with ⟨hqX, _⟩ | (hqJ0 | hqJ1)
          · exact Or.inl (Or.inl (Or.inl hqX))
          · exact Or.inl (Or.inr hqJ0)
          · exact Or.inr hqJ1
        · have : q.2.1 - 1 = y := congrArg Prod.snd hfq
          linarith [q.2.2.2]
      have hsub := isTotallyDisconnected_X_core_union_J01 _ hseg_sub
        (isPreconnected_singleton.prod isPreconnected_Ioo)
      have hm1 : (x, (u + b) / 2) ∈ {x} ×ˢ Set.Ioo u b := ⟨rfl, by linarith, by linarith⟩
      have hm2 : (x, (u + 3 * b) / 4) ∈ {x} ×ˢ Set.Ioo u b := ⟨rfl, by linarith, by linarith⟩
      have := congrArg Prod.snd (hsub hm1 hm2)
      linarith
    · have haneg : a < 0 := lt_of_lt_of_le hab (not_lt.mp hbpos)
      have hseg_sub : {odoInv x} ×ˢ Set.Ioo (a + 1) (b + 1) ⊆ BaseT := by
        rintro ⟨x', y⟩ ⟨hx', hy⟩
        rw [Set.mem_singleton_iff] at hx'; subst hx'
        dsimp only at hy
        have hy_lt1 : y - 1 < 0 := by linarith [hy.2, not_lt.mp hbpos]
        obtain ⟨z, hzs, hzy⟩ := hIcc_sub (show y - 1 ∈ Set.Icc a b from ⟨by linarith [hy.1], by linarith [hy.2]⟩)
        have hz_eq : z = (x, y - 1) := Prod.ext (hall_x z hzs) hzy
        obtain ⟨q, hqTB, hfq⟩ := hs hzs
        rw [hz_eq] at hfq
        unfold fB at hfq
        split_ifs at hfq with hle
        · have : q.2.1 = y - 1 := congrArg Prod.snd hfq
          linarith [q.2.2.1]
        · have hqx : odo q.1 = x := congrArg Prod.fst hfq
          have hqy : q.2.1 - 1 = y - 1 := congrArg Prod.snd hfq
          have hqx' : q.1 = odoInv x := by rw [← hqx, odoInv_odo]
          have hqy' : q.2.1 = y := by linarith
          have hqv : stripVal q = (odoInv x, y) := Prod.ext hqx' hqy'
          rw [← hqv]
          rcases hqTB with ⟨hqX, _⟩ | (hqJ0 | hqJ1)
          · exact Or.inl (Or.inl (Or.inl hqX))
          · exact Or.inl (Or.inr hqJ0)
          · exact Or.inr hqJ1
      have hsub := isTotallyDisconnected_X_core_union_J01 _ hseg_sub
        (isPreconnected_singleton.prod isPreconnected_Ioo)
      have hm1 : (odoInv x, (a + b) / 2 + 1) ∈ {odoInv x} ×ˢ Set.Ioo (a + 1) (b + 1) :=
        ⟨rfl, by linarith, by linarith⟩
      have hm2 : (odoInv x, (a + 3 * b) / 4 + 1) ∈ {odoInv x} ×ˢ Set.Ioo (a + 1) (b + 1) :=
        ⟨rfl, by linarith, by linarith⟩
      have := congrArg Prod.snd (hsub hm1 hm2)
      linarith
  have hg_range : Set.range g ⊆ fB '' T_B := by
    rintro _ ⟨w, rfl⟩
    exact ⟨(hp_sub ⟨w.1, w.2, rfl⟩).choose, (hg_spec w).1, rfl⟩
  exact isTotallyDisconnected_of_continuous_injOn hg_cont hg_inj hg_range htd_img

/-! ### Suslinian property of `H_sus` -/

private lemma continuum_H0_hits_Z_or_Prat
    {K0 : Set H0} (hK0_comp : IsCompact K0) (hK0_conn : IsConnected K0) (hK0_nsub : ¬ K0.Subsingleton) :
    (K0 ∩ (⋃ idx : AddedIdx, q0 '' (stripVal ⁻¹' patchD (getPatch (Sum.inr idx))))).Nonempty ∨
    (K0 ∩ q0 '' { p : Strip | isFin p.1 ∧ ∃ r : ℚ, p.2.1 = (r : ℝ) }).Nonempty := by
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨hnoZ, hnoP⟩
  let K' : Set Strip := q0 ⁻¹' K0
  have hK'_cl : IsClosed K' := hK0_comp.isClosed.preimage continuous_q0
  have hK'_noD : ∀ idx : AddedIdx, ∀ p ∈ K', stripVal p ∉ patchD (getPatch (Sum.inr idx)) := by
    intro idx p hpK hpD
    have hmem : q0 p ∈ K0 ∩ ⋃ j : AddedIdx, q0 '' (stripVal ⁻¹' patchD (getPatch (Sum.inr j))) :=
      ⟨hpK, Set.mem_iUnion.mpr ⟨idx, p, hpD, rfl⟩⟩
    rw [hnoZ] at hmem; exact hmem
  have hK'_noP : ∀ p ∈ K', isFin p.1 → ∀ r : ℚ, p.2.1 ≠ (r : ℝ) := by
    intro p hpK hfin r hr
    have hmem : q0 p ∈ K0 ∩ q0 '' { q : Strip | isFin q.1 ∧ ∃ r' : ℚ, q.2.1 = (r' : ℝ) } :=
      ⟨hpK, p, ⟨hfin, r, hr⟩, rfl⟩
    rw [hnoP] at hmem; exact hmem
  -- K' cannot be contained in Cant × {0, 1}
  have hex_int : ∃ p0 ∈ K', 0 < p0.2.1 ∧ p0.2.1 < 1 := by
    by_contra hall01
    push Not at hall01
    let g0 : Cant → H0 := fun x => q0 (x, ⟨0, by norm_num, by norm_num⟩)
    have hg0_cont : Continuous g0 := continuous_q0.comp (continuous_id.prodMk continuous_const)
    have hg0_inj : Function.Injective g0 := by
      intro x1 x2 h
      rw [q0_eq_iff] at h
      rcases h with heq | ⟨h1, _, _⟩ | ⟨_, h1, _⟩ | ⟨idx, hD, _⟩
      · exact congrArg Prod.fst heq
      · norm_num at h1
      · norm_num at h1
      · linarith [(patchD_y_pos_lt_one hD).1]
    have hK0_sub_g0 : K0 ⊆ Set.range g0 := by
      intro y hy
      obtain ⟨p, rfl⟩ := surjective_q0 y
      have hp01 : p.2.1 = 0 ∨ p.2.1 = 1 := by
        by_cases h0 : p.2.1 = 0
        · exact Or.inl h0
        · right
          have hpos : 0 < p.2.1 := lt_of_le_of_ne p.2.2.1 (Ne.symm h0)
          exact le_antisymm p.2.2.2 (hall01 p hy hpos)
      rcases hp01 with h0 | h1
      · refine ⟨p.1, congrArg q0 (stripVal_injective (Prod.ext rfl h0.symm))⟩
      · refine ⟨odo p.1, (q0_eq_iff _ _).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, h1, rfl⟩)))⟩
    have htd_g0 : IsTotallyDisconnected (Set.range g0) := by
      have hemb := hg0_cont.isClosedEmbedding hg0_inj
      rw [hemb.isEmbedding.isTotallyDisconnected_range]
      exact ⟨isTotallyDisconnected_cant⟩
    exact hK0_nsub (htd_g0 K0 hK0_sub_g0 hK0_conn.isPreconnected)
  obtain ⟨p0, hp0K, hp0_pos, hp0_lt1⟩ := hex_int
  let ε := min p0.2.1 (1 - p0.2.1) / 2
  have hε_pos : 0 < ε := by
    dsimp only [ε]; have := lt_min hp0_pos (sub_pos.mpr hp0_lt1); linarith
  have hp0_lo : ε < p0.2.1 := by dsimp only [ε]; linarith [min_le_left p0.2.1 (1 - p0.2.1)]
  have hp0_hi : p0.2.1 < 1 - ε := by dsimp only [ε]; linarith [min_le_right p0.2.1 (1 - p0.2.1)]
  let M : Set Strip := K' ∩ { p : Strip | ε ≤ p.2.1 ∧ p.2.1 ≤ 1 - ε }
  have hM_cl : IsClosed M :=
    hK'_cl.inter ((isClosed_Icc (a := ε) (b := 1 - ε)).preimage (continuous_subtype_val.comp continuous_snd))
  have hM_comp : IsCompact M := hM_cl.isCompact
  -- Show M is totally disconnected (since no vertical segment can fit in K' without hitting Z or P_rat)
  have hM_td : IsTotallyDisconnected M := by
    intro s hs hpre q1 hq1 q2 hq2
    have hfst : (Prod.fst '' s).Subsingleton :=
      isTotallyDisconnected_cant _ (Set.subset_univ _) (hpre.image Prod.fst continuous_fst.continuousOn)
    have hx_eq : q1.1 = q2.1 := hfst ⟨q1, hq1, rfl⟩ ⟨q2, hq2, rfl⟩
    let x := q1.1
    have hall_x : ∀ q ∈ s, q.1 = x := fun q hq => hfst ⟨q, hq, rfl⟩ ⟨q1, hq1, rfl⟩
    by_contra hne
    have hy_ne : q1.2.1 ≠ q2.2.1 := fun hy => hne (stripVal_injective (Prod.ext hx_eq hy))
    let u := min q1.2.1 q2.2.1
    let v := max q1.2.1 q2.2.1
    have huv : u < v := by rcases lt_or_gt_of_ne hy_ne with h | h <;> simp [u, v, le_of_lt h, h]
    let projY : Strip → ℝ := fun p => p.2.1
    have hu_mem : u ∈ projY '' s := by
      dsimp only [u]
      rcases le_total q1.2.1 q2.2.1 with h | h
      · rw [min_eq_left h]; exact ⟨q1, hq1, rfl⟩
      · rw [min_eq_right h]; exact ⟨q2, hq2, rfl⟩
    have hv_mem : v ∈ projY '' s := by
      dsimp only [v]
      rcases le_total q1.2.1 q2.2.1 with h | h
      · rw [max_eq_right h]; exact ⟨q2, hq2, rfl⟩
      · rw [max_eq_left h]; exact ⟨q1, hq1, rfl⟩
    have hIcc : Set.Icc u v ⊆ projY '' s :=
      (hpre.image projY (continuous_subtype_val.comp continuous_snd).continuousOn).Icc_subset hu_mem hv_mem
    have hu0 : 0 < u := by
      obtain ⟨q, hqs, hqu⟩ := hu_mem
      rw [← hqu]
      exact lt_of_lt_of_le hε_pos (hs hqs).2.1
    have hv1 : v < 1 := by
      obtain ⟨q, hqs, hqv⟩ := hv_mem
      rw [← hqv]
      linarith [(hs hqs).2.2]
    by_cases hxf : isFin x
    · obtain ⟨r, hur, hrv⟩ := exists_rat_btwn huv
      obtain ⟨q, hqs, hqr⟩ := hIcc ⟨le_of_lt hur, le_of_lt hrv⟩
      have hqx : q.1 = x := hall_x q hqs
      exact hK'_noP q (hs hqs).1 (hqx ▸ hxf) r hqr
    · obtain ⟨t, k, p_hit, hpD, hpBox⟩ := fiber_inf_hits_added_patchD hxf hu0 huv hv1
      obtain ⟨q, hqs, hqy⟩ := hIcc ⟨le_of_lt hpBox.2.1, le_of_lt hpBox.2.2⟩
      have hq_val : stripVal q = p_hit :=
        Prod.ext ((hall_x q hqs).trans (Set.mem_singleton_iff.mp hpBox.1).symm) hqy
      exact hK'_noD ⟨t, k⟩ q (hs hqs).1 (hq_val ▸ hpD)
  -- Since M is compact Hausdorff totally disconnected, pick a clopen W of M with p0 ∈ W ⊆ Cant × (ε, 1 - ε)
  have : CompactSpace M := isCompact_iff_compactSpace.mp hM_comp
  have : TotallyDisconnectedSpace M := totallyDisconnectedSpace_subtype_iff.mpr hM_td
  let U_mid : Set M := { p : M | ε < p.1.2.1 ∧ p.1.2.1 < 1 - ε }
  have hU_mid_op : IsOpen U_mid :=
    (isOpen_Ioo (a := ε) (b := 1 - ε)).preimage
      ((continuous_subtype_val.comp continuous_snd).comp continuous_subtype_val)
  have hp0M : p0 ∈ M := ⟨hp0K, le_of_lt hp0_lo, le_of_lt hp0_hi⟩
  obtain ⟨W_sub, hW_clop, hp0W, hW_sub_mid⟩ := exists_isClopen_mem_of_isOpen hU_mid_op (x := ⟨p0, hp0M⟩) ⟨hp0_lo, hp0_hi⟩
  let W : Set Strip := Subtype.val '' W_sub
  have hW_cl : IsClosed W := (hW_clop.1.isCompact.image continuous_subtype_val).isClosed
  have hW_sub_K' : W ⊆ K' := fun p ⟨q, _, hq⟩ => hq ▸ q.2.1
  have hW_mid : ∀ p ∈ W, ε < p.2.1 ∧ p.2.1 < 1 - ε := by
    rintro p ⟨q, hqW, rfl⟩; exact hW_sub_mid hqW
  have hW_sat : q0 ⁻¹' (q0 '' W) = W := by
    ext p
    constructor
    · rintro ⟨q, hqW, hqp⟩
      rw [q0_eq_iff] at hqp
      rcases hqp with rfl | ⟨hq1, _, _⟩ | ⟨hq0, _, _⟩ | ⟨idx, hqD, _⟩
      · exact hqW
      · linarith [(hW_mid q hqW).2]
      · linarith [(hW_mid q hqW).1]
      · exact (hK'_noD idx q (hW_sub_K' hqW) hqD).elim
    · exact fun hp => ⟨p, hp, rfl⟩
  -- K' \ W is ALSO closed in Strip!
  have hKW_cl : IsClosed (K' \ W) := by
    have heq : K' \ W = (K' ∩ { p : Strip | p.2.1 ≤ ε ∨ 1 - ε ≤ p.2.1 }) ∪
        (Subtype.val '' (W_subᶜ : Set M)) := by
      ext p
      constructor
      · rintro ⟨hpK, hpnotW⟩
        by_cases hmid : ε ≤ p.2.1 ∧ p.2.1 ≤ 1 - ε
        · right
          refine ⟨⟨p, hpK, hmid⟩, ?_, rfl⟩
          intro hm; exact hpnotW ⟨⟨p, hpK, hmid⟩, hm, rfl⟩
        · left
          refine ⟨hpK, ?_⟩
          by_cases h1 : p.2.1 ≤ ε
          · exact Or.inl h1
          · exact Or.inr (by linarith [not_and_or.mp hmid |>.resolve_left (fun h => h (le_of_not_ge h1))])
      · rintro (⟨hpK, hside⟩ | ⟨q, hqnotW, rfl⟩)
        · refine ⟨hpK, fun hpW => ?_⟩
          have hm := hW_mid p hpW
          rcases hside with h1 | h2 <;> linarith
        · refine ⟨q.2.1, fun hpW => ?_⟩
          obtain ⟨q', hq'W, hqq'⟩ := hpW
          have : q = q' := Subtype.ext hqq'.symm
          exact hqnotW (this ▸ hq'W)
    rw [heq]
    have h1 : IsClosed (K' ∩ { p : Strip | p.2.1 ≤ ε ∨ 1 - ε ≤ p.2.1 }) :=
      hK'_cl.inter ((isClosed_Iic.union isClosed_Ici).preimage (continuous_subtype_val.comp continuous_snd))
    have h2 : IsClosed (Subtype.val '' (W_subᶜ : Set M)) :=
      ((hW_clop.2.isClosed_compl.isCompact).image continuous_subtype_val).isClosed
    exact h1.union h2
  -- So q0 '' W and q0 '' (K' \ W) are disjoint closed sets covering K0!
  have hdisj_q : Disjoint (q0 '' W) (q0 '' (K' \ W)) := by
    refine Set.disjoint_left.mpr fun y ⟨p1, hp1W, h1⟩ ⟨p2, ⟨_, hp2notW⟩, h2⟩ => ?_
    have : p2 ∈ q0 ⁻¹' (q0 '' W) := ⟨p1, hp1W, h1.trans h2.symm⟩
    rw [hW_sat] at this
    exact hp2notW this
  have hcov_q : K0 ⊆ (q0 '' W) ∪ (q0 '' (K' \ W)) := by
    intro y hy
    obtain ⟨p, rfl⟩ := surjective_q0 y
    by_cases hpW : p ∈ W
    · exact Or.inl ⟨p, hpW, rfl⟩
    · exact Or.inr ⟨p, ⟨hy, hpW⟩, rfl⟩
  have hqW_ne : (K0 ∩ (q0 '' W)).Nonempty :=
    ⟨q0 p0, hp0K, p0, ⟨⟨p0, hp0M⟩, hp0W, rfl⟩, rfl⟩
  -- Hence K0 ∩ q0 '' (K' \ W) must be empty, meaning K' ⊆ W ⊆ M!
  have hK'_sub_W : K' ⊆ W := by
    intro p hpK
    by_contra hpnotW
    have hne2 : (K0 ∩ (q0 '' (K' \ W))).Nonempty := ⟨q0 p, hpK, p, ⟨hpK, hpnotW⟩, rfl⟩
    have hU1 : IsOpen (q0 '' (K' \ W))ᶜ := (isClosedMap_q0 _ hKW_cl).isOpen_compl
    have hU2 : IsOpen (q0 '' W)ᶜ := (isClosedMap_q0 _ hW_cl).isOpen_compl
    have hcov' : K0 ⊆ (q0 '' (K' \ W))ᶜ ∪ (q0 '' W)ᶜ := fun y _ => by
      by_cases h : y ∈ q0 '' W
      · exact Or.inl (Set.disjoint_left.mp hdisj_q h)
      · exact Or.inr h
    have hne1' : (K0 ∩ (q0 '' (K' \ W))ᶜ).Nonempty := by
      obtain ⟨y, hyK, hyW⟩ := hqW_ne
      exact ⟨y, hyK, Set.disjoint_left.mp hdisj_q hyW⟩
    have hne2' : (K0 ∩ (q0 '' W)ᶜ).Nonempty := by
      obtain ⟨y, hyK, hyKW⟩ := hne2
      exact ⟨y, hyK, Set.disjoint_right.mp hdisj_q hyKW⟩
    obtain ⟨y, hyK, hy1, hy2⟩ := hK0_conn.isPreconnected _ _ hU1 hU2 hcov' hne1' hne2'
    rcases hcov_q hyK with h | h
    · exact hy2 h
    · exact hy1 h
  -- But W ⊆ M is compact totally disconnected, and q0 is injective on W, contradicting ¬K0.Subsingleton!
  have hK0_eq : K0 = q0 '' W := by
    apply Set.Subset.antisymm
    · intro y hy; obtain ⟨p, rfl⟩ := surjective_q0 y; exact ⟨p, hK'_sub_W hy, rfl⟩
    · rintro _ ⟨p, hpW, rfl⟩; exact hW_sub_K' hpW
  have hq0_inj_W : Set.InjOn q0 W := by
    intro p1 hp1 p2 hp2 heq
    rw [q0_eq_iff] at heq
    rcases heq with rfl | ⟨h1, _, _⟩ | ⟨h0, _, _⟩ | ⟨idx, hD, _⟩
    · rfl
    · linarith [(hW_mid p1 hp1).2]
    · linarith [(hW_mid p1 hp1).1]
    · exact (hK'_noD idx p1 (hW_sub_K' hp1) hD).elim
  have hW_td : IsTotallyDisconnected W :=
    fun t ht hpre => hM_td t (ht.trans (fun p ⟨q, _, hq⟩ => hq ▸ q.2)) hpre
  have hK0_td : IsTotallyDisconnected K0 := by
    rw [hK0_eq]
    have hW_comp : IsCompact W := hW_cl.isCompact
    have : CompactSpace W := isCompact_iff_compactSpace.mp hW_comp
    have hg_cont : Continuous (fun p : W => q0 p.1) := continuous_q0.comp continuous_subtype_val
    have hg_inj : Function.Injective (fun p : W => q0 p.1) := fun a b h => Subtype.ext (hq0_inj_W a.2 b.2 h)
    have hemb := hg_cont.isClosedEmbedding hg_inj
    have hr : Set.range (fun p : W => q0 p.1) = q0 '' W := by ext y; simp
    rw [← hr, hemb.isEmbedding.isTotallyDisconnected_range]
    exact totallyDisconnectedSpace_subtype_iff.mpr hW_td
  exact hK0_nsub (hK0_td K0 subset_rfl hK0_conn.isPreconnected)

lemma suslinian_H_sus :
    ∀ S : Set (Set H_sus),
      (∀ U ∈ S, IsCompact U ∧ IsConnected U ∧ ¬ U.Subsingleton) →
      (∀ U ∈ S, ∀ V ∈ S, U ≠ V → Disjoint U V) →
      S.Countable := by
  intro S hS_prop hS_disj
  let Z0 : Set H0 := Set.range fun idx : AddedIdx =>
    let P := getPatch (Sum.inr idx)
    let x := patchPrepend P alt
    let y := (patchD_hits_fiber (patchPrepend_mem_cyl P alt)).choose
    have hy := (patchD_hits_fiber (patchPrepend_mem_cyl P alt)).choose_spec.1
    q0 (x, ⟨y, le_of_lt (lt_trans P.hlo hy.1), le_of_lt (lt_trans hy.2 P.hhi)⟩)
  let P_rat : Set H0 := q0 '' { p : Strip | isFin p.1 ∧ ∃ r : ℚ, p.2.1 = (r : ℝ) }
  have hZ0_cnt : Z0.Countable := Set.countable_range _
  have hP_rat_cnt : P_rat.Countable := by
    let Q_sub : Set Strip := { p : Strip | isFin p.1 ∧ ∃ r : ℚ, p.2.1 = (r : ℝ) }
    have hQ_cnt : Q_sub.Countable := by
      have hsub : stripVal '' Q_sub ⊆ { x : Cant | isFin x } ×ˢ ((↑) '' (Set.univ : Set ℚ)) := by
        rintro _ ⟨p, ⟨hfin, r, hr⟩, rfl⟩
        exact ⟨hfin, r, Set.mem_univ _, hr.symm⟩
      have hcnt : (stripVal '' Q_sub).Countable :=
        (countable_isFin.prod (Set.countable_univ.image _)).mono hsub
      exact (hcnt.preimage stripVal_injective).mono (Set.subset_preimage_image _ _)
    exact hQ_cnt.image q0
  let CountPts : Set H_sus := pH ⁻¹' (Z0 ∪ P_rat)
  have hCount_cnt : CountPts.Countable := by
    have hfib : ∀ y : H0, (pH ⁻¹' {y}).Countable := by
      intro y
      have hsub : pH ⁻¹' {y} ⊆
          (if h : y ∈ A0 then {qH (Sum.inl ⟨y, h⟩)} else ∅) ∪
          (if h : y ∈ B0 then {qH (Sum.inr ⟨y, h⟩)} else ∅) := by
        intro w hw
        obtain ⟨u, rfl⟩ := surjective_qH w
        change glueProj u = y at hw
        cases u with
        | inl a =>
          left
          have hA : y ∈ A0 := hw ▸ a.2
          simp only [hA, ↓reduceDIte, Set.mem_singleton_iff]
          exact congrArg (fun z => qH (Sum.inl z)) (Subtype.ext hw)
        | inr b =>
          right
          have hB : y ∈ B0 := hw ▸ b.2
          simp only [hB, ↓reduceDIte, Set.mem_singleton_iff]
          exact congrArg (fun z => qH (Sum.inr z)) (Subtype.ext hw)
      have h1 : (if h : y ∈ A0 then ({qH (Sum.inl ⟨y, h⟩)} : Set H_sus) else ∅).Countable := by
        split_ifs <;> simp
      have h2 : (if h : y ∈ B0 then ({qH (Sum.inr ⟨y, h⟩)} : Set H_sus) else ∅).Countable := by
        split_ifs <;> simp
      exact (h1.union h2).mono hsub
    have heq : CountPts = ⋃ y ∈ Z0 ∪ P_rat, pH ⁻¹' {y} := by
      ext w; simp [CountPts]
    rw [heq]
    exact (hZ0_cnt.union hP_rat_cnt).biUnion fun y _ => hfib y
  -- Every U ∈ S intersects CountPts
  have hhit : ∀ U ∈ S, (U ∩ CountPts).Nonempty := by
    intro U hU
    obtain ⟨hU_comp, hU_conn, hU_nsub⟩ := hS_prop U hU
    have hK0_comp : IsCompact (pH '' U) := hU_comp.image continuous_pH
    have hK0_conn : IsConnected (pH '' U) := hU_conn.image pH continuous_pH.continuousOn
    have hK0_nsub : ¬ (pH '' U).Subsingleton := by
      intro hsub
      obtain ⟨w1, hw1⟩ := hU_conn.nonempty
      let y0 := pH w1
      have hU_sub : U ⊆ pH ⁻¹' {y0} := fun w hw => hsub ⟨w, hw, rfl⟩ ⟨w1, hw1, rfl⟩
      have hfib_fin : (pH ⁻¹' {y0}).Finite := by
        have hsub' : pH ⁻¹' {y0} ⊆
            (if h : y0 ∈ A0 then {qH (Sum.inl ⟨y0, h⟩)} else ∅) ∪
            (if h : y0 ∈ B0 then {qH (Sum.inr ⟨y0, h⟩)} else ∅) := by
          intro w hw
          obtain ⟨u, rfl⟩ := surjective_qH w
          change glueProj u = y0 at hw
          cases u with
          | inl a =>
            left
            have hA : y0 ∈ A0 := hw ▸ a.2
            simp only [hA, ↓reduceDIte, Set.mem_singleton_iff]
            exact congrArg (fun z => qH (Sum.inl z)) (Subtype.ext hw)
          | inr b =>
            right
            have hB : y0 ∈ B0 := hw ▸ b.2
            simp only [hB, ↓reduceDIte, Set.mem_singleton_iff]
            exact congrArg (fun z => qH (Sum.inr z)) (Subtype.ext hw)
        have h1 : (if h : y0 ∈ A0 then ({qH (Sum.inl ⟨y0, h⟩)} : Set H_sus) else ∅).Finite := by
          split_ifs <;> simp
        have h2 : (if h : y0 ∈ B0 then ({qH (Sum.inr ⟨y0, h⟩)} : Set H_sus) else ∅).Finite := by
          split_ifs <;> simp
        exact (h1.union h2).subset hsub'
      have hU_fin : U.Finite := hfib_fin.subset hU_sub
      have hU_td : IsTotallyDisconnected U := by
        intro s hs hpre a ha b hb
        by_contra hne
        have ha_cl : IsClosed ({a} : Set H_sus) := isClosed_singleton
        have hrest_cl : IsClosed (U \ {a}) := (hU_fin.subset Set.sdiff_subset).isClosed
        have hU1 : IsOpen (U \ {a})ᶜ := hrest_cl.isOpen_compl
        have hU2 : IsOpen ({a} : Set H_sus)ᶜ := ha_cl.isOpen_compl
        have hcov : s ⊆ (U \ {a})ᶜ ∪ ({a} : Set H_sus)ᶜ := fun z _ => by
          by_cases hz : z = a
          · exact Or.inl fun h => h.2 hz
          · exact Or.inr hz
        obtain ⟨z, _, hz1, hz2⟩ := hpre _ _ hU1 hU2 hcov ⟨a, ha, fun h => h.2 rfl⟩ ⟨b, hb, Ne.symm hne⟩
        exact hz1 ⟨hs (by assumption), hz2⟩
      exact hU_nsub (hU_td U subset_rfl hU_conn.isPreconnected)
    rcases continuum_H0_hits_Z_or_Prat hK0_comp hK0_conn hK0_nsub with hZ | hP
    · obtain ⟨y, ⟨w, hwU, rfl⟩, hyZ⟩ := hZ
      obtain ⟨idx, p, hpD, hpq⟩ := Set.mem_iUnion.mp hyZ
      refine ⟨w, hwU, Or.inl ⟨idx, ?_⟩⟩
      rw [← hpq, q0_eq_iff]
      exact Or.inr (Or.inr (Or.inr ⟨idx, (patchD_hits_fiber (patchPrepend_mem_cyl _ alt)).choose_spec.2, hpD⟩))
    · obtain ⟨y, ⟨w, hwU, rfl⟩, hyP⟩ := hP
      exact ⟨w, hwU, Or.inr hyP⟩
  let pick : S → CountPts := fun ⟨U, hU⟩ => ⟨(hhit U hU).choose, (hhit U hU).choose_spec.2⟩
  have hpick_inj : Function.Injective pick := by
    rintro ⟨U, hU⟩ ⟨V, hV⟩ heq
    by_contra hne
    have hUV : U ≠ V := fun h => hne (Subtype.ext h)
    have h1 := (hhit U hU).choose_spec.1
    have h2 := (hhit V hV).choose_spec.1
    have hpt : (hhit U hU).choose = (hhit V hV).choose := congrArg Subtype.val heq
    exact Set.disjoint_left.mp (hS_disj U hU V hV hUV) h1 (hpt ▸ h2)
  have : Countable CountPts := hCount_cnt.to_subtype
  have : Countable S := hpick_inj.countable
  exact Set.countable_coe_iff.mp inferInstance

/-! ### Part 2 master theorem -/

theorem thin_seam_part2 :
    ∃ H : Type, ∃ met : MetricSpace H, letI := met
      IsCompact (Set.univ : Set H) ∧
      (∀ S : Set (Set H), (∀ U ∈ S, IsCompact U ∧ IsConnected U ∧ ¬U.Subsingleton) →
        (∀ U ∈ S, ∀ V ∈ S, U ≠ V → Disjoint U V) → S.Countable) ∧
      ∃ A B C : Set H, IsCompact A ∧ IsCompact B ∧ A ∪ B = Set.univ ∧ Dense C ∧
        IsConnected C ∧ IsGδ C ∧ (C \ A).Nonempty ∧ (C \ B).Nonempty ∧
        let J := A ∩ B
        (C ∩ J).Countable ∧ (C ∩ J).Infinite ∧ ¬J.Countable ∧
        IsTotallyDisconnected ((C ∩ A) ∪ J) ∧ IsTotallyDisconnected ((C ∩ B) ∪ J) := by
  let met : MetricSpace H_sus := TopologicalSpace.metrizableSpaceMetric H_sus
  refine ⟨H_sus, met, ?_, ?_, A_sus, B_sus, C_sus, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isCompact_univ
  · exact suslinian_H_sus
  · exact isCompact_A_sus
  · exact isCompact_B_sus
  · exact A_union_B_sus
  · exact dense_C_sus
  · exact isConnected_C_sus
  · exact isGδ_C_sus
  · exact C_diff_A_sus_nonempty
  · exact C_diff_B_sus_nonempty
  · exact C_inter_J_sus_countable
  · exact C_inter_J_sus_infinite
  · exact not_countable_J_sus
  · exact isTotallyDisconnected_CA_J_sus
  · exact isTotallyDisconnected_CB_J_sus

end

end BrownianBuriedPointsThinSeam
