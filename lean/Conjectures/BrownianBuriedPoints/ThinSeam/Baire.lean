import Conjectures.BrownianBuriedPoints.ThinSeam.Core

namespace BrownianBuriedPointsThinSeam

noncomputable section

open Set Filter Topology
open scoped Classical

/-! ### Corollaries of `fiber_hits_added_patchD` and total disconnectedness -/

lemma isTotallyDisconnected_cant : IsTotallyDisconnected (Set.univ : Set Cant) := by
  intro s _ hs x hx y hy
  by_contra hne
  have hex : ∃ n : ℕ, x n ≠ y n := by
    by_contra h
    push Not at h
    exact hne (funext h)
  obtain ⟨n, hn⟩ := hex
  let U : Set Cant := (fun z : Cant => z n) ⁻¹' {x n}
  let V : Set Cant := (fun z : Cant => z n) ⁻¹' {x n}ᶜ
  have hU : IsOpen U := (isOpen_discrete {x n}).preimage (continuous_apply n)
  have hV : IsOpen V := (isOpen_discrete {x n}ᶜ).preimage (continuous_apply n)
  have hcov : s ⊆ U ∪ V := fun z _ => by
    by_cases hz : z n = x n
    · exact Or.inl hz
    · exact Or.inr hz
  have hneU : (s ∩ U).Nonempty := ⟨x, hx, rfl⟩
  have hneV : (s ∩ V).Nonempty := ⟨y, hy, Ne.symm hn⟩
  obtain ⟨z, _, hzU, hzV⟩ := hs U V hU hV hcov hneU hneV
  exact hzV hzU

lemma fiber_inf_hits_added_patchD {x : Cant} (hx : isInf x) {u v : ℝ}
    (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    ∃ (t : ℕ) (k : Fin (addedAt t).length),
      (patchD (getPatch (Sum.inr ⟨t, k⟩)) ∩ ({x} ×ˢ Set.Ioo u v)).Nonempty := by
  refine fiber_hits_added_patchD hu huv hv fun i => ?_
  have hinf' : isInf (patchDrop (getPatch i) x) := (isInf_patchDrop_iff _ x).mpr hx
  have hsub : { z : ℝ | z ∈ Set.Ioo u v ∧ (x, z) ∈ patchDplus (getPatch i) } ⊆
      { patchScale (getPatch i) (hVal (patchDrop (getPatch i) x)) } := by
    intro z ⟨_, _, hDp⟩
    rcases hDp with ⟨_, hz⟩ | ⟨hfin, _⟩
    · dsimp only [patchMap] at hz
      rw [Set.mem_singleton_iff, ← patchScale_unscale (getPatch i) z, hz]
    · exact (hinf' hfin).elim
  exact (Set.finite_singleton _).subset hsub

lemma fiber_not_sub_X_core {x : Cant} {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1) :
    ¬ ({x} ×ˢ Set.Ioo u v ⊆ X_core) := by
  intro hsub
  have hfin_all : ∀ i : PIdx,
      ({ z : ℝ | z ∈ Set.Ioo u v ∧ (x, z) ∈ patchDplus (getPatch i) }).Finite := by
    intro i
    have hsub1 : { z : ℝ | z ∈ Set.Ioo u v ∧ (x, z) ∈ patchDplus (getPatch i) } ⊆
        { patchScale (getPatch i) (hVal (patchDrop (getPatch i) x)) } := by
      intro z ⟨hzIoo, hzDp⟩
      have hzX : (x, z) ∈ X_core := hsub ⟨rfl, hzIoo⟩
      have hzS : (x, z) ∈ patchS (getPatch i) := by
        by_contra hnotS
        exact hzX.2 (Set.mem_iUnion.mpr ⟨i, hzDp, hnotS⟩)
      have hzval : patchUnscale (getPatch i) z = hVal (patchDrop (getPatch i) x) := hzS.2.2
      rw [Set.mem_singleton_iff, ← patchScale_unscale (getPatch i) z, hzval]
    exact (Set.finite_singleton _).subset hsub1
  obtain ⟨t, k, p, hpD, hpBox⟩ := fiber_hits_added_patchD hu huv hv hfin_all
  exact Set.disjoint_left.mp (patchD_disjoint_X_core (Sum.inr ⟨t, k⟩)) hpD (hsub hpBox)

lemma finite_fiber_patchJ (P : Patch) (x : Cant) :
    ({ y : ℝ | (x, y) ∈ patchJ P }).Finite := by
  let y0 := patchScale P (hVal (patchDrop P x))
  let y1 := patchScale P (hVal (patchDrop P x) - nextWeight (patchDrop P x))
  let y2 := patchScale P (hVal (patchDrop P x) + nextWeight (patchDrop P x))
  have hsub : { y : ℝ | (x, y) ∈ patchJ P } ⊆ ({y0, y1, y2} : Set ℝ) := by
    intro y hy
    rcases hy with ⟨_, hD⟩ | ⟨_, hS⟩
    · rcases hD with ⟨_, heq⟩ | ⟨_, heq | heq⟩
      · left; dsimp only [patchMap] at heq; rw [← patchScale_unscale P y, heq]
      · right; left; dsimp only [patchMap] at heq; rw [← patchScale_unscale P y, heq]
      · right; right; dsimp only [patchMap] at heq; rw [Set.mem_singleton_iff, ← patchScale_unscale P y, heq]
    · left
      have heq : patchUnscale P y = hVal (patchDrop P x) := hS.2
      rw [← patchScale_unscale P y, heq]
  exact (((Set.finite_singleton _).insert _).insert _).subset hsub

lemma isTotallyDisconnected_X_core_union_J01 :
    IsTotallyDisconnected (X_core ∪ (Set.univ ×ˢ ({0, 1} : Set ℝ)) ∪ patchJ P₀ ∪ patchJ P₁) := by
  intro s hs hpre p₁ hp₁ p₂ hp₂
  have hfst_sub : (Prod.fst '' s).Subsingleton :=
    isTotallyDisconnected_cant _ (Set.subset_univ _) (hpre.image Prod.fst continuous_fst.continuousOn)
  have hx_eq : p₁.1 = p₂.1 := hfst_sub ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, rfl⟩
  let x := p₁.1
  have hall_x : ∀ p ∈ s, p.1 = x := fun p hp => hfst_sub ⟨p, hp, rfl⟩ ⟨p₁, hp₁, rfl⟩
  by_contra hne
  have hy_ne : p₁.2 ≠ p₂.2 := fun hy => hne (Prod.ext hx_eq hy)
  let a := min p₁.2 p₂.2
  let b := max p₁.2 p₂.2
  have hab : a < b := by
    rcases lt_or_gt_of_ne hy_ne with h | h
    · simp [a, b, le_of_lt h, h]
    · simp [a, b, le_of_lt h, h]
  have ha_mem : a ∈ Prod.snd '' s := by
    dsimp only [a]
    rcases le_total p₁.2 p₂.2 with h | h
    · rw [min_eq_left h]; exact ⟨p₁, hp₁, rfl⟩
    · rw [min_eq_right h]; exact ⟨p₂, hp₂, rfl⟩
  have hb_mem : b ∈ Prod.snd '' s := by
    dsimp only [b]
    rcases le_total p₁.2 p₂.2 with h | h
    · rw [max_eq_right h]; exact ⟨p₂, hp₂, rfl⟩
    · rw [max_eq_left h]; exact ⟨p₁, hp₁, rfl⟩
  have hIcc_sub : Set.Icc a b ⊆ Prod.snd '' s :=
    (hpre.image Prod.snd continuous_snd.continuousOn).Icc_subset ha_mem hb_mem
  have hT_sub_strip : X_core ∪ (Set.univ ×ˢ ({0, 1} : Set ℝ)) ∪ patchJ P₀ ∪ patchJ P₁ ⊆
      Set.univ ×ˢ Set.Icc (0 : ℝ) 1 := by
    rintro p (((hp | hp) | hp) | hp)
    · exact X_core_sub_strip hp
    · refine ⟨Set.mem_univ _, ?_⟩
      rcases hp.2 with h0 | h1
      · rw [h0]; constructor <;> norm_num
      · rw [h1]; constructor <;> norm_num
    · have hbox := (patchDplus_sub_box P₀ (by rcases hp with h | h; exact patchD_sub_Dplus _ h; exact patchS_sub_Dplus _ h)).2
      exact ⟨Set.mem_univ _, le_of_lt (lt_trans P₀.hlo hbox.1), le_of_lt (lt_trans hbox.2 P₀.hhi)⟩
    · have hbox := (patchDplus_sub_box P₁ (by rcases hp with h | h; exact patchD_sub_Dplus _ h; exact patchS_sub_Dplus _ h)).2
      exact ⟨Set.mem_univ _, le_of_lt (lt_trans P₁.hlo hbox.1), le_of_lt (lt_trans hbox.2 P₁.hhi)⟩
  have ha0 : 0 ≤ a := by
    obtain ⟨p, hp, hpeq⟩ := ha_mem
    rw [← hpeq]; exact (hT_sub_strip (hs hp)).2.1
  have hb1 : b ≤ 1 := by
    obtain ⟨p, hp, hpeq⟩ := hb_mem
    rw [← hpeq]; exact (hT_sub_strip (hs hp)).2.2
  let E : Set ℝ := ({0, 1} : Set ℝ) ∪ { y | (x, y) ∈ patchJ P₀ } ∪ { y | (x, y) ∈ patchJ P₁ }
  have hE_fin : E.Finite :=
    (((Set.finite_singleton (1 : ℝ)).insert 0).union (finite_fiber_patchJ P₀ x)).union
      (finite_fiber_patchJ P₁ x)
  have hdiff_ne : (Set.Ioo a b \ E).Nonempty := ((Set.Ioo_infinite hab).sdiff hE_fin).nonempty
  obtain ⟨z₀, hz₀_Ioo, hz₀_notE⟩ := hdiff_ne
  have hop : IsOpen (Set.Ioo a b ∩ Eᶜ) := isOpen_Ioo.inter hE_fin.isClosed.isOpen_compl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hop z₀ ⟨hz₀_Ioo, hz₀_notE⟩
  let u := z₀ - δ / 2
  let v := z₀ + δ / 2
  have hu_mem : u ∈ Set.Ioo a b ∩ Eᶜ :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; dsimp only [u]; constructor <;> linarith)
  have hv_mem : v ∈ Set.Ioo a b ∩ Eᶜ :=
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; dsimp only [v]; constructor <;> linarith)
  have hu0 : 0 < u := lt_of_le_of_lt ha0 hu_mem.1.1
  have huv : u < v := by dsimp only [u, v]; linarith
  have hv1 : v < 1 := lt_of_lt_of_le hv_mem.1.2 hb1
  refine fiber_not_sub_X_core (x := x) hu0 huv hv1 ?_
  rintro ⟨x', y⟩ ⟨hx', hy⟩
  rw [Set.mem_singleton_iff] at hx'
  subst hx'
  have hy_ball : y ∈ Metric.ball z₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [u, v] at hy
    constructor <;> linarith [hy.1, hy.2]
  have hy_good := hball hy_ball
  obtain ⟨p, hps, hpy⟩ := hIcc_sub ⟨le_of_lt hy_good.1.1, le_of_lt hy_good.1.2⟩
  have hp_eq : p = (x, y) := Prod.ext (hall_x p hps) hpy
  rw [← hp_eq]
  have hpT := hs hps
  rw [hp_eq] at hpT
  rcases hpT with ((hpX | hp01) | hpJ0) | hpJ1
  · exact hp_eq ▸ hpX
  · exact (hy_good.2 (Or.inl (Or.inl hp01.2))).elim
  · exact (hy_good.2 (Or.inl (Or.inr hpJ0))).elim
  · exact (hy_good.2 (Or.inr hpJ1)).elim

/-! ### Baire Category No-Separation Theorem for `X_core` -/

lemma closure_X_core : closure X_core = Set.univ ×ˢ Set.Icc (0 : ℝ) 1 := by
  apply Set.Subset.antisymm
  · exact closure_minimal X_core_sub_strip (isClosed_univ.prod isClosed_Icc)
  · rintro ⟨x, y⟩ ⟨_, hy0, hy1⟩
    rw [mem_closure_iff]
    intro U hU hpU
    rw [isOpen_prod_iff] at hU
    obtain ⟨W, O, hW, hO, hxW, hyO, hsub⟩ := hU x y hpU
    obtain ⟨N, hN⟩ := mem_nhds_cant_cyl (hW.mem_nhds hxW)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hO y hyO
    let u := max 0 (y - δ / 2)
    let v := min 1 (y + δ / 2)
    have hu0 : 0 ≤ u := le_max_left _ _
    have hv1 : v ≤ 1 := min_le_left _ _
    have huv : u < v := by
      dsimp only [u, v]
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      refine ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    obtain ⟨p, hpX, _, hpN, hpIoo⟩ := dense_X_core_inf_in_strip x N u v hu0 huv hv1
    refine ⟨p, hsub ⟨hN hpN, hball ?_⟩, hpX⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : y - δ / 2 ≤ u := le_max_right _ _
    have h2 : v ≤ y + δ / 2 := min_le_right _ _
    constructor <;> linarith [hpIoo.1, hpIoo.2]

private lemma fiber_hits_inter_of_closed_cover {A₀ B₀ : Set (Cant × ℝ)}
    (hA : IsClosed A₀) (hB : IsClosed B₀) {x : Cant} {u v : ℝ} (huv : u ≤ v)
    (hcov : {x} ×ˢ Set.Icc u v ⊆ A₀ ∪ B₀)
    (hu : (x, u) ∈ A₀) (hv : (x, v) ∈ B₀) :
    ∃ y ∈ Set.Icc u v, (x, y) ∈ A₀ ∩ B₀ := by
  by_contra hnone
  push Not at hnone
  let f : ℝ → Cant × ℝ := fun t => (x, t)
  have hf : Continuous f := continuous_const.prodMk continuous_id
  let U := f ⁻¹' B₀ᶜ
  let V := f ⁻¹' A₀ᶜ
  have hU : IsOpen U := hB.isOpen_compl.preimage hf
  have hV : IsOpen V := hA.isOpen_compl.preimage hf
  have hcov' : Set.Icc u v ⊆ U ∪ V := by
    intro t ht
    by_cases htB : (x, t) ∈ B₀
    · right
      intro htA
      exact hnone t ht ⟨htA, htB⟩
    · exact Or.inl htB
  have hneU : (Set.Icc u v ∩ U).Nonempty :=
    ⟨u, ⟨le_rfl, huv⟩, fun huB => hnone u ⟨le_rfl, huv⟩ ⟨hu, huB⟩⟩
  have hneV : (Set.Icc u v ∩ V).Nonempty :=
    ⟨v, ⟨huv, le_rfl⟩, fun hvA => hnone v ⟨huv, le_rfl⟩ ⟨hvA, hv⟩⟩
  obtain ⟨t, ht, htU, htV⟩ := (isPreconnected_Icc (a := u) (b := v)) U V hU hV hcov' hneU hneV
  rcases hcov (show (x, t) ∈ {x} ×ˢ Set.Icc u v from ⟨rfl, ht⟩) with htA | htB
  · exact htV htA
  · exact htU htB

private lemma sep_patch_not_both_in_A
    {O G₁ G₂ : Set (Cant × ℝ)} (_hG₁ : IsOpen G₁) (hG₂ : IsOpen G₂)
    (hO₁ : O = X_core ∩ G₁) (hO₂ : X_core \ O = X_core ∩ G₂)
    {i : PIdx} {V₁ W : Set Cant} (hW_op : IsOpen W) (hW_sub : W ⊆ V₁)
    {c d c' d' : ℝ} (hc : 0 ≤ c) (hcc' : c < c') (hc'd' : c' < d') (hd'd : d' < d) (hd : d ≤ 1)
    (hAB_eq : closure O ∪ closure (X_core \ O) = Set.univ ×ˢ Set.Icc (0 : ℝ) 1)
    (hS_sub : (closure O ∩ closure (X_core \ O)) ∩ ((V₁ ∩ {x : Cant | isInf x}) ×ˢ Set.Ioo c d) ⊆
      patchD (getPatch i))
    {x₀ : Cant} {y₀ : ℝ} (hx₀W : x₀ ∈ W) (hy₀ : y₀ ∈ Set.Ioo c' d')
    (hp₀_B : (x₀, y₀) ∈ closure (X_core \ O))
    (hbot : W ×ˢ {c'} ⊆ (closure (X_core \ O))ᶜ)
    (htop : W ×ˢ {d'} ⊆ (closure (X_core \ O))ᶜ) : False := by
  let P := getPatch i
  let A₀ := closure O
  let B₀ := closure (X_core \ O)
  have hXO_sub_G₂ : X_core \ O ⊆ G₂ := by rw [hO₂]; exact Set.inter_subset_right
  have hG₂_disj_A : Disjoint G₂ A₀ := by
    refine Set.disjoint_left.mpr fun p hpG₂ hpA => ?_
    obtain ⟨q, hqG₂, hqO⟩ := mem_closure_iff.mp hpA G₂ hG₂ hpG₂
    have hqXO : q ∈ X_core \ O := by
      rw [hO₂]; exact ⟨(hO₁ ▸ hqO).1, hqG₂⟩
    exact hqXO.2 hqO
  have hopen_box : IsOpen (W ×ˢ Set.Ioo c' d') := hW_op.prod isOpen_Ioo
  obtain ⟨p₁, hp₁_box, hp₁_XO⟩ := mem_closure_iff.mp hp₀_B _ hopen_box ⟨hx₀W, hy₀⟩
  have hp₁_G₂ : p₁ ∈ G₂ := hXO_sub_G₂ hp₁_XO
  have hop_int : IsOpen ((W ×ˢ Set.Ioo c' d') ∩ G₂) := hopen_box.inter hG₂
  rw [isOpen_prod_iff] at hop_int
  obtain ⟨W', O', hW', hO', hp₁W', hp₁O', hsub_int⟩ := hop_int p₁.1 p₁.2 ⟨hp₁_box, hp₁_G₂⟩
  obtain ⟨N, hN⟩ := mem_nhds_cant_cyl (hW'.mem_nhds hp₁W')
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hO' p₁.2 hp₁O'
  let u' := max c' (p₁.2 - δ / 2)
  let v' := min d' (p₁.2 + δ / 2)
  have hu'v' : u' < v' := by
    dsimp only [u', v']
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨hc'd', by linarith [hp₁_box.2.1]⟩, ⟨by linarith [hp₁_box.2.2], by linarith⟩⟩
  have hu'0 : 0 ≤ u' := le_trans (le_trans hc (le_of_lt hcc')) (le_max_left _ _)
  have hv'1 : v' ≤ 1 := le_trans (min_le_left _ _) (le_trans (le_of_lt hd'd) hd)
  obtain ⟨p₂, hp₂X, hp₂_inf, hp₂N, hp₂Ioo⟩ := dense_X_core_inf_in_strip p₁.1 N u' v' hu'0 hu'v' hv'1
  have hp₂_mem : p₂ ∈ (W ×ˢ Set.Ioo c' d') ∩ G₂ := by
    refine hsub_int ⟨hN hp₂N, hball ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : p₁.2 - δ / 2 ≤ u' := le_max_right _ _
    have h2 : v' ≤ p₁.2 + δ / 2 := min_le_right _ _
    constructor <;> linarith [hp₂Ioo.1, hp₂Ioo.2]
  have hp₂_B : p₂ ∈ B₀ := subset_closure (by rw [hO₂]; exact ⟨hp₂X, hp₂_mem.2⟩)
  have hp₂_notA : p₂ ∉ A₀ := Set.disjoint_left.mp hG₂_disj_A hp₂_mem.2
  have hp₂_notD : p₂ ∉ patchD P := Set.disjoint_right.mp (patchD_disjoint_X_core i) hp₂X
  let hP := patchScale P (hVal (patchDrop P p₂.1))
  have hp₂_ne_hP : p₂.2 ≠ hP := by
    intro heq
    by_cases hcyl : p₂.1 ∈ patchCyl P
    · refine hp₂_notD ⟨hcyl, ?_⟩
      left
      refine ⟨(isInf_patchDrop_iff P p₂.1).mpr hp₂_inf, ?_⟩
      change patchUnscale P p₂.2 = hVal (patchDrop P p₂.1)
      rw [heq, patchUnscale_scale]
    · -- Even if p₂.1 ∉ patchCyl P, we still get a contradiction on [c', p₂.2] directly!
      -- Wait: actually handle below without needing hcyl!
      exact absurd heq (fun _ => by
        have hc'_A : (p₂.1, c') ∈ A₀ := by
          have hst : (p₂.1, c') ∈ A₀ ∪ B₀ := by
            rw [hAB_eq]; exact ⟨Set.mem_univ _, le_trans hc (le_of_lt hcc'),
              le_trans (le_of_lt (lt_trans hc'd' hd'd)) hd⟩
          exact hst.resolve_right (hbot ⟨hp₂_mem.1.1, rfl⟩)
        obtain ⟨z, hzIcc, hzA, hzB⟩ := fiber_hits_inter_of_closed_cover isClosed_closure isClosed_closure
          (le_of_lt hp₂_mem.1.2.1) (fun q hq => by
            rw [hAB_eq]; exact ⟨Set.mem_univ _, le_trans (le_trans hc (le_of_lt hcc')) hq.2.1,
              le_trans hq.2.2 (le_trans (le_of_lt (lt_trans hp₂_mem.1.2.2 hd'd)) hd)⟩)
          hc'_A hp₂_B
        have hz_in : (p₂.1, z) ∈ patchD P := hS_sub ⟨⟨hzA, hzB⟩, ⟨hW_sub hp₂_mem.1.1, hp₂_inf⟩,
          lt_of_lt_of_le hcc' hzIcc.1, lt_of_le_of_lt hzIcc.2 (lt_trans hp₂_mem.1.2.2 hd'd)⟩
        exact hcyl hz_in.1)
  rcases lt_or_gt_of_ne hp₂_ne_hP with hlt | hgt
  · have hc'_A : (p₂.1, c') ∈ A₀ := by
      have hst : (p₂.1, c') ∈ A₀ ∪ B₀ := by
        rw [hAB_eq]; exact ⟨Set.mem_univ _, le_trans hc (le_of_lt hcc'),
          le_trans (le_of_lt (lt_trans hc'd' hd'd)) hd⟩
      exact hst.resolve_right (hbot ⟨hp₂_mem.1.1, rfl⟩)
    obtain ⟨z, hzIcc, hzA, hzB⟩ := fiber_hits_inter_of_closed_cover isClosed_closure isClosed_closure
      (le_of_lt hp₂_mem.1.2.1) (fun q hq => by
        rw [hAB_eq]; exact ⟨Set.mem_univ _, le_trans (le_trans hc (le_of_lt hcc')) hq.2.1,
          le_trans hq.2.2 (le_trans (le_of_lt (lt_trans hp₂_mem.1.2.2 hd'd)) hd)⟩)
      hc'_A hp₂_B
    have hz_in : (p₂.1, z) ∈ patchD P := hS_sub ⟨⟨hzA, hzB⟩, ⟨hW_sub hp₂_mem.1.1, hp₂_inf⟩,
      lt_of_lt_of_le hcc' hzIcc.1, lt_of_le_of_lt hzIcc.2 (lt_trans hp₂_mem.1.2.2 hd'd)⟩
    have hz_eq : z = hP := by
      rcases hz_in.2 with ⟨_, heq⟩ | ⟨hfin, _⟩
      · dsimp only [patchMap] at heq
        rw [← patchScale_unscale P z, heq]
      · exact (((isInf_patchDrop_iff P p₂.1).mpr hp₂_inf) hfin).elim
    linarith [hzIcc.2]
  · have hd'_A : (p₂.1, d') ∈ A₀ := by
      have hst : (p₂.1, d') ∈ A₀ ∪ B₀ := by
        rw [hAB_eq]; exact ⟨Set.mem_univ _, le_trans hc (le_of_lt (lt_trans hcc' hc'd')),
          le_trans (le_of_lt hd'd) hd⟩
      exact hst.resolve_right (htop ⟨hp₂_mem.1.1, rfl⟩)
    obtain ⟨z, hzIcc, hzB, hzA⟩ := fiber_hits_inter_of_closed_cover isClosed_closure isClosed_closure
      (le_of_lt hp₂_mem.1.2.2) (fun q hq => by
        rw [Set.union_comm, hAB_eq]
        exact ⟨Set.mem_univ _, le_trans (le_trans hc (le_of_lt (lt_trans hcc' hp₂_mem.1.2.1))) hq.2.1,
          le_trans hq.2.2 (le_trans (le_of_lt hd'd) hd)⟩)
      hp₂_B hd'_A
    have hz_in : (p₂.1, z) ∈ patchD P := hS_sub ⟨⟨hzA, hzB⟩, ⟨hW_sub hp₂_mem.1.1, hp₂_inf⟩,
      lt_of_lt_of_le (lt_trans hcc' hp₂_mem.1.2.1) hzIcc.1, lt_of_le_of_lt hzIcc.2 hd'd⟩
    have hz_eq : z = hP := by
      rcases hz_in.2 with ⟨_, heq⟩ | ⟨hfin, _⟩
      · dsimp only [patchMap] at heq
        rw [← patchScale_unscale P z, heq]
      · exact (((isInf_patchDrop_iff P p₂.1).mpr hp₂_inf) hfin).elim
    linarith [hzIcc.1]

private lemma sep_patch_opposite_sides_contradiction
    {A₀ B₀ : Set (Cant × ℝ)} (hA : IsClosed A₀) (hB : IsClosed B₀)
    (hAB_eq : A₀ ∪ B₀ = Set.univ ×ˢ Set.Icc (0 : ℝ) 1)
    (hS_disj_X : Disjoint (A₀ ∩ B₀) X_core)
    {i : PIdx} {V₁ : Set Cant} {c d c' d' : ℝ}
    (hc : 0 ≤ c) (hcc' : c < c') (_hc'd' : c' < d') (hd'd : d' < d) (hd : d ≤ 1)
    (hS_sub : (A₀ ∩ B₀) ∩ ((V₁ ∩ {x : Cant | isInf x}) ×ˢ Set.Ioo c d) ⊆ patchD (getPatch i))
    {x₀ : Cant} {M : ℕ}
    (hW_sub : { x : Cant | ∀ j < M, x j = x₀ j } ⊆ V₁)
    (hW_cyl : { x : Cant | ∀ j < M, x j = x₀ j } ⊆ patchCyl (getPatch i))
    (hD_in : ∀ p ∈ patchDplus (getPatch i), (∀ j < M, p.1 j = x₀ j) → p.2 ∈ Set.Ioo c' d')
    (hbot_A : { x : Cant | ∀ j < M, x j = x₀ j } ×ˢ {c'} ⊆ A₀ \ B₀)
    (htop_B : { x : Cant | ∀ j < M, x j = x₀ j } ×ˢ {d'} ⊆ B₀ \ A₀) : False := by
  let P := getPatch i
  obtain ⟨q, hq_fin, hq_eq, _⟩ := exists_fin_in_cyl x₀ M
  have hqW : q ∈ { x : Cant | ∀ j < M, x j = x₀ j } := hq_eq
  have hqCyl : q ∈ patchCyl P := hW_cyl hqW
  let q' := patchDrop P q
  have hq'_fin : isFin q' := (isFin_patchDrop_iff P q).mpr hq_fin
  let m := patchScale P (hVal q')
  let w := (P.hi - P.lo) * nextWeight q'
  have hPpos : 0 < P.hi - P.lo := sub_pos.mpr P.hlt
  have hw_pos : 0 < w := mul_pos hPpos (nextWeight_pos_of_isFin hq'_fin)
  have hqm_S : (q, m) ∈ patchS P := ⟨hqCyl, hq'_fin, by dsimp only [patchMap, m]; rw [patchUnscale_scale]⟩
  have hqm_X : (q, m) ∈ X_core := patchS_sub_X_core i hqm_S
  have hqm_in : m ∈ Set.Ioo c' d' := hD_in (q, m) (patchS_sub_Dplus P hqm_S) hq_eq
  -- Helper: given N ≥ M, produce x ∈ W ∩ isInf agreeing with q on < N and with h_P(x) on desired side of m
  have hside : ∀ (wantAbove : Bool) (N : ℕ),
      ∃ x : Cant, isInf x ∧ (∀ j < max M N, x j = q j) ∧
        (if wantAbove then m < patchScale P (hVal (patchDrop P x))
         else patchScale P (hVal (patchDrop P x)) < m) := by
    intro wantAbove N
    have hε : 0 < nextWeight q' / 2 := half_pos (nextWeight_pos_of_isFin hq'_fin)
    obtain ⟨N₁, hN₁_alt, hnear⟩ := Dplus_near_of_isFin hq'_fin hε
    let K := max N₁ (max M N)
    let even_first : Bool := if P.flip then !wantAbove else wantAbove
    obtain ⟨y', hy'_inf, hy'_eq, n₀, hn₀K, hpar, hn₀_alt, hmid⟩ :=
      exists_inf_in_cyl_parity q' K even_first
    let x := patchPrepend P y'
    have hx_cyl : x ∈ patchCyl P := patchPrepend_mem_cyl P y'
    have hx_drop : patchDrop P x = y' := patchDrop_prepend P y'
    have hx_inf : isInf x := (isInf_patchDrop_iff P x).mp (hx_drop ▸ hy'_inf)
    have hx_eq : ∀ j < max M N, x j = q j := by
      intro j hj
      unfold x patchPrepend
      split_ifs with hlt
      · exact (hqCyl ⟨j, hlt⟩).symm
      · have h1 : j - P.seg.length < K := by omega
        have h2 := hy'_eq (j - P.seg.length) h1
        have h3 : j - P.seg.length + P.seg.length = j := by omega
        simpa [q', patchDrop, h3] using h2
    have hy'_ne : y' ≠ q' := fun h => hy'_inf (h ▸ hq'_fin)
    have hy'_N₁ : ∀ j < N₁, y' j = q' j := fun j hj => hy'_eq j (lt_of_lt_of_le hj (le_max_left _ _))
    have hy'_Dplus : (y', hVal y') ∈ Dplus_base := Or.inl ⟨hy'_inf, rfl⟩
    have hfirst_lt : ∀ j < n₀, y' j = q' j := by
      intro j hj
      by_cases hjK : j < K
      · exact hy'_eq j hjK
      · rw [hmid j (le_of_not_gt hjK) hj, hN₁_alt j (le_trans (le_max_left _ _) (le_of_not_gt hjK))]
    have hy'_cEmb : if even_first then cEmb q' < cEmb y' else cEmb y' < cEmb q' := by
      have hq'_n₀ : q' n₀ = alt n₀ := hN₁_alt n₀ (le_trans (le_max_left _ _) hn₀K)
      cases hev : even_first
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hodd : n₀ % 2 = 1 := by
          have : ¬ n₀ % 2 = 0 := by rw [hpar, hev]; decide
          omega
        have hqn : q' n₀ = true := by rw [hq'_n₀]; simp [alt, hodd]
        have hyn : y' n₀ = false := by
          have : y' n₀ ≠ true := by rwa [← hqn, hq'_n₀]
          cases h : y' n₀ <;> simp_all
        exact cEmb_lt_of_first_diff hfirst_lt hyn hqn
      · simp only [↓reduceIte]
        have heven : n₀ % 2 = 0 := hpar.mpr hev
        have hqn : q' n₀ = false := by rw [hq'_n₀]; simp [alt, heven]
        have hyn : y' n₀ = true := by
          have : y' n₀ ≠ false := by rwa [← hqn, hq'_n₀]
          cases h : y' n₀ <;> simp_all
        exact cEmb_lt_of_first_diff (fun j hj => (hfirst_lt j hj).symm) hqn hyn
    have hval_side : if even_first then hVal q' < hVal y' else hVal y' < hVal q' := by
      rcases hnear (y', hVal y') hy'_Dplus hy'_N₁ hy'_ne with ⟨hgt, hdist⟩ | ⟨hlt, hdist⟩
      · cases hev : even_first
        · simp only [hev, Bool.false_eq_true, ↓reduceIte] at hy'_cEmb
          linarith
        · simp only [↓reduceIte]
          have := (abs_lt.mp hdist).1; dsimp only at this; linarith
      · cases hev : even_first
        · simp only [Bool.false_eq_true, ↓reduceIte]
          have := (abs_lt.mp hdist).2; dsimp only at this; linarith
        · simp only [hev, ↓reduceIte] at hy'_cEmb
          linarith
    refine ⟨x, hx_inf, hx_eq, ?_⟩
    rw [hx_drop]
    dsimp only [m, patchScale]
    dsimp only [even_first] at hval_side
    cases hfl : P.flip <;> cases hwb : wantAbove
    · simp only [hfl, hwb, Bool.false_eq_true, ↓reduceIte] at hval_side ⊢
      nlinarith
    · simp only [hfl, hwb, Bool.false_eq_true, ↓reduceIte] at hval_side ⊢
      nlinarith
    · simp only [hfl, hwb, Bool.false_eq_true, Bool.not_false, ↓reduceIte] at hval_side ⊢
      nlinarith
    · simp only [hfl, hwb, Bool.false_eq_true, Bool.not_true, ↓reduceIte] at hval_side ⊢
      nlinarith
  -- Prove (q, m) ∈ A₀
  have hqm_A : (q, m) ∈ A₀ := by
    rw [← hA.closure_eq, mem_closure_iff]
    intro U hU hqmU
    rw [isOpen_prod_iff] at hU
    obtain ⟨WU, OU, hWU, _, hqWU, hmOU, hsubU⟩ := hU q m hqmU
    obtain ⟨N, hN⟩ := mem_nhds_cant_cyl (hWU.mem_nhds hqWU)
    obtain ⟨x, hx_inf, hx_eq, habove⟩ := hside true N
    simp only [↓reduceIte] at habove
    have hxW : x ∈ { z : Cant | ∀ j < M, z j = x₀ j } := fun j hj =>
      (hx_eq j (lt_of_lt_of_le hj (le_max_left _ _))).trans (hq_eq j hj)
    have hxm_A : (x, m) ∈ A₀ := by
      by_contra hnotA
      have hxm_B : (x, m) ∈ B₀ := by
        have hst : (x, m) ∈ A₀ ∪ B₀ := by
          rw [hAB_eq]; exact ⟨Set.mem_univ _, le_trans (le_trans hc (le_of_lt hcc')) (le_of_lt hqm_in.1),
            le_trans (le_of_lt hqm_in.2) (le_trans (le_of_lt hd'd) hd)⟩
        exact hst.resolve_left hnotA
      obtain ⟨z, hzIcc, hzA, hzB⟩ := fiber_hits_inter_of_closed_cover hA hB (le_of_lt hqm_in.1)
        (fun p hp => by
          rw [hAB_eq]; exact ⟨Set.mem_univ _, le_trans (le_trans hc (le_of_lt hcc')) hp.2.1,
            le_trans hp.2.2 (le_trans (le_of_lt (lt_trans hqm_in.2 hd'd)) hd)⟩)
        (hbot_A (show (x, c') ∈ _ from ⟨hxW, rfl⟩)).1 hxm_B
      have hz_in : (x, z) ∈ patchD P := hS_sub ⟨⟨hzA, hzB⟩, ⟨hW_sub hxW, hx_inf⟩,
        lt_of_lt_of_le hcc' hzIcc.1, lt_of_le_of_lt hzIcc.2 (lt_trans hqm_in.2 hd'd)⟩
      rcases hz_in.2 with ⟨_, heq⟩ | ⟨hfin, _⟩
      · dsimp only [patchMap] at heq
        have hzeq : z = patchScale P (hVal (patchDrop P x)) := by
          rw [← patchScale_unscale P z, heq]
        linarith [hzIcc.2]
      · exact (((isInf_patchDrop_iff P x).mpr hx_inf) hfin).elim
    refine ⟨(x, m), hsubU ⟨hN fun j hj => hx_eq j (lt_of_lt_of_le hj (le_max_right _ _)), hmOU⟩, hxm_A⟩
  -- Prove (q, m) ∈ B₀
  have hqm_B : (q, m) ∈ B₀ := by
    rw [← hB.closure_eq, mem_closure_iff]
    intro U hU hqmU
    rw [isOpen_prod_iff] at hU
    obtain ⟨WU, OU, hWU, _, hqWU, hmOU, hsubU⟩ := hU q m hqmU
    obtain ⟨N, hN⟩ := mem_nhds_cant_cyl (hWU.mem_nhds hqWU)
    obtain ⟨x, hx_inf, hx_eq, hbelow⟩ := hside false N
    simp only [Bool.false_eq_true, ↓reduceIte] at hbelow
    have hxW : x ∈ { z : Cant | ∀ j < M, z j = x₀ j } := fun j hj =>
      (hx_eq j (lt_of_lt_of_le hj (le_max_left _ _))).trans (hq_eq j hj)
    have hxm_B : (x, m) ∈ B₀ := by
      by_contra hnotB
      have hxm_A : (x, m) ∈ A₀ := by
        have hst : (x, m) ∈ A₀ ∪ B₀ := by
          rw [hAB_eq]; exact ⟨Set.mem_univ _, le_trans (le_trans hc (le_of_lt hcc')) (le_of_lt hqm_in.1),
            le_trans (le_of_lt hqm_in.2) (le_trans (le_of_lt hd'd) hd)⟩
        exact hst.resolve_right hnotB
      obtain ⟨z, hzIcc, hzA, hzB⟩ := fiber_hits_inter_of_closed_cover hA hB (le_of_lt hqm_in.2)
        (fun p hp => by
          rw [hAB_eq]; exact ⟨Set.mem_univ _, le_trans (le_trans hc (le_of_lt (lt_trans hcc' hqm_in.1))) hp.2.1,
            le_trans hp.2.2 (le_trans (le_of_lt hd'd) hd)⟩)
        hxm_A (htop_B (show (x, d') ∈ _ from ⟨hxW, rfl⟩)).1
      have hz_in : (x, z) ∈ patchD P := hS_sub ⟨⟨hzA, hzB⟩, ⟨hW_sub hxW, hx_inf⟩,
        lt_of_lt_of_le (lt_trans hcc' hqm_in.1) hzIcc.1, lt_of_le_of_lt hzIcc.2 hd'd⟩
      rcases hz_in.2 with ⟨_, heq⟩ | ⟨hfin, _⟩
      · dsimp only [patchMap] at heq
        have hzeq : z = patchScale P (hVal (patchDrop P x)) := by
          rw [← patchScale_unscale P z, heq]
        linarith [hzIcc.1]
      · exact (((isInf_patchDrop_iff P x).mpr hx_inf) hfin).elim
    refine ⟨(x, m), hsubU ⟨hN fun j hj => hx_eq j (lt_of_lt_of_le hj (le_max_right _ _)), hmOU⟩, hxm_B⟩
  exact Set.disjoint_left.mp hS_disj_X ⟨hqm_A, hqm_B⟩ hqm_X

private lemma sep_patch_contradiction
    {O G₁ G₂ : Set (Cant × ℝ)} (hG₁ : IsOpen G₁) (hG₂ : IsOpen G₂)
    (hO₁ : O = X_core ∩ G₁) (hO₂ : X_core \ O = X_core ∩ G₂)
    (hAB_eq : closure O ∪ closure (X_core \ O) = Set.univ ×ˢ Set.Icc (0 : ℝ) 1)
    (hS_disj_X : Disjoint (closure O ∩ closure (X_core \ O)) X_core)
    {i : PIdx} {V₁ : Set Cant} (hV₁_op : IsOpen V₁) (hV₁_cyl : V₁ ⊆ patchCyl (getPatch i))
    {c d : ℝ} (hc : 0 ≤ c) (hd : d ≤ 1)
    {x₀ : Cant} {y₀ : ℝ} (hx₀V₁ : x₀ ∈ V₁) (hx₀_inf : isInf x₀) (hy₀ : y₀ ∈ Set.Ioo c d)
    (hp₀_S : (x₀, y₀) ∈ closure O ∩ closure (X_core \ O))
    (hS_sub : (closure O ∩ closure (X_core \ O)) ∩ ((V₁ ∩ {x : Cant | isInf x}) ×ˢ Set.Ioo c d) ⊆
      patchD (getPatch i)) : False := by
  let P := getPatch i
  let A₀ := closure O
  let B₀ := closure (X_core \ O)
  have hp₀_D : (x₀, y₀) ∈ patchD P := hS_sub ⟨hp₀_S, ⟨hx₀V₁, hx₀_inf⟩, hy₀⟩
  have hy₀_eq : y₀ = patchScale P (hVal (patchDrop P x₀)) := by
    rcases hp₀_D.2 with ⟨_, heq⟩ | ⟨hfin, _⟩
    · dsimp only [patchMap] at heq; rw [← patchScale_unscale P y₀, heq]
    · exact (((isInf_patchDrop_iff P x₀).mpr hx₀_inf) hfin).elim
  let ε := min (y₀ - c) (d - y₀) / 4
  have hε : 0 < ε := by
    dsimp only [ε]
    have h1 : 0 < y₀ - c := sub_pos.mpr hy₀.1
    have h2 : 0 < d - y₀ := sub_pos.mpr hy₀.2
    linarith [lt_min h1 h2]
  let c' := y₀ - 2 * ε
  let d' := y₀ + 2 * ε
  have hcc' : c < c' := by
    have h1 : min (y₀ - c) (d - y₀) ≤ y₀ - c := min_le_left _ _
    dsimp only [c', ε]; linarith [hy₀.1]
  have hc'y₀ : c' < y₀ := by dsimp only [c']; linarith
  have hy₀d' : y₀ < d' := by dsimp only [d']; linarith
  have hd'd : d' < d := by
    have h1 : min (y₀ - c) (d - y₀) ≤ d - y₀ := min_le_right _ _
    dsimp only [d', ε]; linarith [hy₀.2]
  have hPpos : 0 < P.hi - P.lo := sub_pos.mpr P.hlt
  obtain ⟨N₁, hnear⟩ := Dplus_near_of_isInf ((isInf_patchDrop_iff P x₀).mpr hx₀_inf)
    (div_pos hε hPpos)
  obtain ⟨N₂, hN₂⟩ := mem_nhds_cant_cyl (hV₁_op.mem_nhds hx₀V₁)
  -- (x₀, c') and (x₀, d') are NOT in S_*
  have hc'_notS : (x₀, c') ∉ A₀ ∩ B₀ := by
    intro hmem
    have hD := hS_sub ⟨hmem, ⟨hx₀V₁, hx₀_inf⟩, hcc', lt_trans hc'y₀ (lt_trans hy₀d' hd'd)⟩
    rcases hD.2 with ⟨_, heq⟩ | ⟨hfin, _⟩
    · dsimp only [patchMap] at heq
      have : c' = y₀ := by rw [hy₀_eq, ← patchScale_unscale P c', heq]
      linarith
    · exact (((isInf_patchDrop_iff P x₀).mpr hx₀_inf) hfin).elim
  have hd'_notS : (x₀, d') ∉ A₀ ∩ B₀ := by
    intro hmem
    have hD := hS_sub ⟨hmem, ⟨hx₀V₁, hx₀_inf⟩, lt_trans hcc' (lt_trans hc'y₀ hy₀d'), hd'd⟩
    rcases hD.2 with ⟨_, heq⟩ | ⟨hfin, _⟩
    · dsimp only [patchMap] at heq
      have : d' = y₀ := by rw [hy₀_eq, ← patchScale_unscale P d', heq]
      linarith
    · exact (((isInf_patchDrop_iff P x₀).mpr hx₀_inf) hfin).elim
  -- Separate (x₀, c') and (x₀, d') from whichever of A₀, B₀ they avoid
  have hopen_c : ∃ N_c : ℕ,
      ({ x : Cant | ∀ j < N_c, x j = x₀ j } ×ˢ {c'} ⊆ B₀ᶜ) ∨
      ({ x : Cant | ∀ j < N_c, x j = x₀ j } ×ˢ {c'} ⊆ A₀ᶜ) := by
    by_cases hB : (x₀, c') ∈ B₀
    · have hnotA : (x₀, c') ∉ A₀ := fun hA => hc'_notS ⟨hA, hB⟩
      have hop : IsOpen ((fun x : Cant => (x, c')) ⁻¹' A₀ᶜ) :=
        isClosed_closure.isOpen_compl.preimage (continuous_id.prodMk continuous_const)
      obtain ⟨Nc, hNc⟩ := mem_nhds_cant_cyl (hop.mem_nhds hnotA)
      exact ⟨Nc, Or.inr fun ⟨x, y⟩ ⟨hx, hy⟩ => by rw [Set.mem_singleton_iff] at hy; subst hy; exact hNc hx⟩
    · have hop : IsOpen ((fun x : Cant => (x, c')) ⁻¹' B₀ᶜ) :=
        isClosed_closure.isOpen_compl.preimage (continuous_id.prodMk continuous_const)
      obtain ⟨Nc, hNc⟩ := mem_nhds_cant_cyl (hop.mem_nhds hB)
      exact ⟨Nc, Or.inl fun ⟨x, y⟩ ⟨hx, hy⟩ => by rw [Set.mem_singleton_iff] at hy; subst hy; exact hNc hx⟩
  have hopen_d : ∃ N_d : ℕ,
      ({ x : Cant | ∀ j < N_d, x j = x₀ j } ×ˢ {d'} ⊆ B₀ᶜ) ∨
      ({ x : Cant | ∀ j < N_d, x j = x₀ j } ×ˢ {d'} ⊆ A₀ᶜ) := by
    by_cases hB : (x₀, d') ∈ B₀
    · have hnotA : (x₀, d') ∉ A₀ := fun hA => hd'_notS ⟨hA, hB⟩
      have hop : IsOpen ((fun x : Cant => (x, d')) ⁻¹' A₀ᶜ) :=
        isClosed_closure.isOpen_compl.preimage (continuous_id.prodMk continuous_const)
      obtain ⟨Nd, hNd⟩ := mem_nhds_cant_cyl (hop.mem_nhds hnotA)
      exact ⟨Nd, Or.inr fun ⟨x, y⟩ ⟨hx, hy⟩ => by rw [Set.mem_singleton_iff] at hy; subst hy; exact hNd hx⟩
    · have hop : IsOpen ((fun x : Cant => (x, d')) ⁻¹' B₀ᶜ) :=
        isClosed_closure.isOpen_compl.preimage (continuous_id.prodMk continuous_const)
      obtain ⟨Nd, hNd⟩ := mem_nhds_cant_cyl (hop.mem_nhds hB)
      exact ⟨Nd, Or.inl fun ⟨x, y⟩ ⟨hx, hy⟩ => by rw [Set.mem_singleton_iff] at hy; subst hy; exact hNd hx⟩
  obtain ⟨Nc, hNc⟩ := hopen_c
  obtain ⟨Nd, hNd⟩ := hopen_d
  let M := max (max (P.seg.length + N₁) N₂) (max Nc Nd)
  let W : Set Cant := { x : Cant | ∀ j < M, x j = x₀ j }
  have hW_op : IsOpen W := isOpen_cyl x₀ M
  have hW_sub : W ⊆ V₁ := fun x hx =>
    hN₂ fun j hj => hx j (lt_of_lt_of_le hj (le_trans (le_max_right _ _) (le_max_left _ _)))
  have hW_cyl : W ⊆ patchCyl P := hW_sub.trans hV₁_cyl
  have hD_in : ∀ p ∈ patchDplus P, (∀ j < M, p.1 j = x₀ j) → p.2 ∈ Set.Ioo c' d' := by
    intro p hp hxM
    have hdrop : ∀ j < N₁, (patchDrop P p.1) j = (patchDrop P x₀) j := fun j hj =>
      hxM (j + P.seg.length) (by omega)
    have hlt := hnear (patchMap P p) hp.2 hdrop
    dsimp only [patchMap] at hlt
    have hdiff : |p.2 - y₀| = (P.hi - P.lo) * |patchUnscale P p.2 - hVal (patchDrop P x₀)| := by
      have hsc : |patchScale P (patchUnscale P p.2) - patchScale P (hVal (patchDrop P x₀))| =
          (P.hi - P.lo) * |patchUnscale P p.2 - hVal (patchDrop P x₀)| := by
        unfold patchScale
        split_ifs
        · have h1 : (P.hi - (P.hi - P.lo) * patchUnscale P p.2) -
              (P.hi - (P.hi - P.lo) * hVal (patchDrop P x₀)) =
              -((P.hi - P.lo) * (patchUnscale P p.2 - hVal (patchDrop P x₀))) := by ring
          rw [h1, abs_neg, abs_mul, abs_of_pos hPpos]
        · have h1 : (P.lo + (P.hi - P.lo) * patchUnscale P p.2) -
              (P.lo + (P.hi - P.lo) * hVal (patchDrop P x₀)) =
              (P.hi - P.lo) * (patchUnscale P p.2 - hVal (patchDrop P x₀)) := by ring
          rw [h1, abs_mul, abs_of_pos hPpos]
      rwa [patchScale_unscale, ← hy₀_eq] at hsc
    have hlt_ε : |p.2 - y₀| < ε := by
      rw [hdiff]
      have h1 := (lt_div_iff₀' hPpos).mp hlt
      linarith
    have habs := abs_lt.mp hlt_ε
    exact ⟨by dsimp only [c']; linarith, by dsimp only [d']; linarith⟩
  have hW_c : (W ×ˢ {c'} ⊆ B₀ᶜ) ∨ (W ×ˢ {c'} ⊆ A₀ᶜ) := by
    rcases hNc with h | h
    · exact Or.inl (fun p hp => h ⟨fun j hj => hp.1 j (lt_of_lt_of_le hj (le_trans (le_max_left _ _) (le_max_right _ _))), hp.2⟩)
    · exact Or.inr (fun p hp => h ⟨fun j hj => hp.1 j (lt_of_lt_of_le hj (le_trans (le_max_left _ _) (le_max_right _ _))), hp.2⟩)
  have hW_d : (W ×ˢ {d'} ⊆ B₀ᶜ) ∨ (W ×ˢ {d'} ⊆ A₀ᶜ) := by
    rcases hNd with h | h
    · exact Or.inl (fun p hp => h ⟨fun j hj => hp.1 j (lt_of_lt_of_le hj (le_trans (le_max_right _ _) (le_max_right _ _))), hp.2⟩)
    · exact Or.inr (fun p hp => h ⟨fun j hj => hp.1 j (lt_of_lt_of_le hj (le_trans (le_max_right _ _) (le_max_right _ _))), hp.2⟩)
  have hO_swap : X_core \ (X_core \ O) = O := by
    ext p
    have hO_sub : O ⊆ X_core := by rw [hO₁]; exact Set.inter_subset_left
    constructor
    · intro ⟨hpX, hnot⟩; by_contra h; exact hnot ⟨hpX, h⟩
    · intro hpO; exact ⟨hO_sub hpO, fun h => h.2 hpO⟩
  rcases hW_c with hcB | hcA <;> rcases hW_d with hdB | hdA
  · exact sep_patch_not_both_in_A hG₁ hG₂ hO₁ hO₂ hW_op hW_sub hc hcc' (lt_trans hc'y₀ hy₀d') hd'd hd
      hAB_eq hS_sub (fun _ _ => rfl) ⟨hc'y₀, hy₀d'⟩ hp₀_S.2 hcB hdB
  · refine sep_patch_opposite_sides_contradiction isClosed_closure isClosed_closure hAB_eq hS_disj_X
      hc hcc' (lt_trans hc'y₀ hy₀d') hd'd hd hS_sub hW_sub hW_cyl hD_in ?_ ?_
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      rw [Set.mem_singleton_iff] at hy; subst hy
      have hnotB := hcB ⟨hx, rfl⟩
      have hst : (x, c') ∈ A₀ ∪ B₀ := by
        rw [hAB_eq]; exact ⟨Set.mem_univ _, le_trans hc (le_of_lt hcc'),
          le_trans (le_of_lt (lt_trans (lt_trans hc'y₀ hy₀d') hd'd)) hd⟩
      exact ⟨hst.resolve_right hnotB, hnotB⟩
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      rw [Set.mem_singleton_iff] at hy; subst hy
      have hnotA := hdA ⟨hx, rfl⟩
      have hst : (x, d') ∈ A₀ ∪ B₀ := by
        rw [hAB_eq]; exact ⟨Set.mem_univ _, le_trans hc (le_of_lt (lt_trans hcc' (lt_trans hc'y₀ hy₀d'))),
          le_trans (le_of_lt hd'd) hd⟩
      exact ⟨hst.resolve_left hnotA, hnotA⟩
  · refine sep_patch_opposite_sides_contradiction isClosed_closure isClosed_closure
      (Set.union_comm _ _ ▸ hAB_eq) (Set.inter_comm _ _ ▸ hS_disj_X)
      hc hcc' (lt_trans hc'y₀ hy₀d') hd'd hd
      (by rw [Set.inter_comm (closure (X_core \ O))]; exact hS_sub) hW_sub hW_cyl hD_in ?_ ?_
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      rw [Set.mem_singleton_iff] at hy; subst hy
      have hnotA := hcA ⟨hx, rfl⟩
      have hst : (x, c') ∈ A₀ ∪ B₀ := by
        rw [hAB_eq]; exact ⟨Set.mem_univ _, le_trans hc (le_of_lt hcc'),
          le_trans (le_of_lt (lt_trans (lt_trans hc'y₀ hy₀d') hd'd)) hd⟩
      exact ⟨hst.resolve_left hnotA, hnotA⟩
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      rw [Set.mem_singleton_iff] at hy; subst hy
      have hnotB := hdB ⟨hx, rfl⟩
      have hst : (x, d') ∈ A₀ ∪ B₀ := by
        rw [hAB_eq]; exact ⟨Set.mem_univ _, le_trans hc (le_of_lt (lt_trans hcc' (lt_trans hc'y₀ hy₀d'))),
          le_trans (le_of_lt hd'd) hd⟩
      exact ⟨hst.resolve_right hnotB, hnotB⟩
  · exact sep_patch_not_both_in_A hG₂ hG₁ hO₂ (hO_swap.symm ▸ hO₁) hW_op hW_sub hc hcc'
      (lt_trans hc'y₀ hy₀d') hd'd hd (by rw [hO_swap, Set.union_comm]; exact hAB_eq)
      (by rw [hO_swap, Set.inter_comm (closure (X_core \ O))]; exact hS_sub)
      (fun _ _ => rfl) ⟨hc'y₀, hy₀d'⟩ (by rw [hO_swap]; exact hp₀_S.1)
      (by rw [hO_swap]; exact hcA) (by rw [hO_swap]; exact hdA)

lemma no_clopen_sep_X_core {O G₁ G₂ : Set (Cant × ℝ)}
    (hG₁ : IsOpen G₁) (hG₂ : IsOpen G₂)
    (hO₁ : O = X_core ∩ G₁) (hO₂ : X_core \ O = X_core ∩ G₂)
    {V : Set Cant} (hV_op : IsOpen V) (hV_ne : V.Nonempty)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hA_bot : V ×ˢ {a} ⊆ closure O \ closure (X_core \ O))
    (hB_top : V ×ˢ {b} ⊆ closure (X_core \ O) \ closure O) : False := by
  let A₀ := closure O
  let B₀ := closure (X_core \ O)
  let Sstar := A₀ ∩ B₀
  have hO_sub : O ⊆ X_core := by rw [hO₁]; exact Set.inter_subset_left
  have hAB_eq : A₀ ∪ B₀ = Set.univ ×ˢ Set.Icc (0 : ℝ) 1 := by
    rw [← closure_union, Set.union_sdiff_cancel hO_sub, closure_X_core]
  have hS_disj_X : Disjoint Sstar X_core := by
    refine Set.disjoint_left.mpr fun p ⟨hpA, hpB⟩ hpX => ?_
    by_cases hpO : p ∈ O
    · have hpG₁ : p ∈ G₁ := (hO₁ ▸ hpO).2
      obtain ⟨q, hqG₁, hqXO⟩ := mem_closure_iff.mp hpB G₁ hG₁ hpG₁
      exact hqXO.2 (by rw [hO₁]; exact ⟨hqXO.1, hqG₁⟩)
    · have hpG₂ : p ∈ G₂ := (hO₂ ▸ (show p ∈ X_core \ O from ⟨hpX, hpO⟩)).2
      obtain ⟨q, hqG₂, hqO⟩ := mem_closure_iff.mp hpA G₂ hG₂ hpG₂
      exact (by rw [hO₂]; exact ⟨hO_sub hqO, hqG₂⟩ : q ∈ X_core \ O).2 hqO
  -- Define the Baire subspace S' = Sstar ∩ ((V ∩ isInf) × (a, b))
  let S' : Set (Cant × ℝ) := Sstar ∩ ((V ∩ { x : Cant | isInf x }) ×ˢ Set.Ioo a b)
  have hS'_Gδ : IsGδ S' := by
    have hS_cl : IsClosed Sstar := isClosed_closure.inter isClosed_closure
    have hinf_Gδ : IsGδ ({ x : Cant | isInf x } ×ˢ (Set.univ : Set ℝ)) := by
      have heq : ({ x : Cant | isInf x } ×ˢ (Set.univ : Set ℝ)) =
          ⋂ q ∈ { x : Cant | isFin x }, ({q}ᶜ ×ˢ (Set.univ : Set ℝ)) := by
        ext ⟨x, y⟩
        simp only [Set.mem_prod, Set.mem_ofPred_eq, Set.mem_univ, and_true, Set.mem_iInter,
          Set.mem_compl_iff, Set.mem_singleton_iff]
        rw [isInf_iff_not_isFin]
        constructor
        · intro h q hq hxq; subst hxq; exact h hq
        · intro h hx; exact h x hx rfl
      rw [heq]
      exact IsGδ.biInter_of_isOpen countable_isFin fun q _ =>
        (isClosed_singleton.isOpen_compl).prod isOpen_univ
    have heq' : S' = Sstar ∩ (V ×ˢ Set.Ioo a b) ∩ ({ x : Cant | isInf x } ×ˢ (Set.univ : Set ℝ)) := by
      ext ⟨x, y⟩; simp [S']; tauto
    rw [heq']
    exact (hS_cl.isGδ.inter (hV_op.prod isOpen_Ioo).isGδ).inter hinf_Gδ
  have hS'_ne : S'.Nonempty := by
    obtain ⟨x₁, hx₁V⟩ := hV_ne
    obtain ⟨N, hN⟩ := mem_nhds_cant_cyl (hV_op.mem_nhds hx₁V)
    obtain ⟨q, _, hq_eq, _⟩ := exists_fin_in_cyl x₁ N
    obtain ⟨x, hx_inf, hx_eq, _⟩ := exists_inf_in_cyl_parity q N true
    have hxV : x ∈ V := hN fun j hj => (hx_eq j hj).trans (hq_eq j hj)
    obtain ⟨y, hyIcc, hyA, hyB⟩ := fiber_hits_inter_of_closed_cover isClosed_closure isClosed_closure
      (le_of_lt hab) (fun p hp => by
        rw [hAB_eq]; exact ⟨Set.mem_univ _, le_trans ha hp.2.1, le_trans hp.2.2 hb⟩)
      (hA_bot (show (x, a) ∈ _ from ⟨hxV, rfl⟩)).1 (hB_top (show (x, b) ∈ _ from ⟨hxV, rfl⟩)).1
    have hya : y ≠ a := fun h => (hA_bot (show (x, a) ∈ _ from ⟨hxV, rfl⟩)).2 (h ▸ hyB)
    have hyb : y ≠ b := fun h => (hB_top (show (x, b) ∈ _ from ⟨hxV, rfl⟩)).2 (h ▸ hyA)
    exact ⟨(x, y), ⟨hyA, hyB⟩, ⟨hxV, hx_inf⟩, lt_of_le_of_ne hyIcc.1 (Ne.symm hya),
      lt_of_le_of_ne hyIcc.2 hyb⟩
  have : Nonempty S' := hS'_ne.to_subtype
  have : PolishSpace Cant := (continuous_cEmb.isClosedEmbedding cEmb_injective).polishSpace
  have : PolishSpace S' := hS'_Gδ.polishSpace
  -- Cover S' by closed sets F_i = Subtype.val ⁻¹' patchD (getPatch i)
  let F : PIdx → Set S' := fun i => Subtype.val ⁻¹' patchD (getPatch i)
  have hF_cl : ∀ i : PIdx, IsClosed (F i) := fun i =>
    (isClosed_patchD (getPatch i)).preimage continuous_subtype_val
  have hF_cov : (⋃ i : PIdx, F i) = Set.univ := by
    refine Set.eq_univ_of_univ_subset ?_
    rintro ⟨p, hpS, ⟨_, hp_inf⟩, _⟩ _
    have hp_strip : p ∈ Set.univ ×ˢ Set.Icc (0 : ℝ) 1 := by
      rw [← hAB_eq]; exact Or.inl hpS.1
    have hp_notX : p ∉ X_core := Set.disjoint_left.mp hS_disj_X hpS
    have hp_u : p ∈ ⋃ i : PIdx, (patchDplus (getPatch i) \ patchS (getPatch i)) := by
      by_contra hnot
      exact hp_notX ⟨hp_strip, hnot⟩
    obtain ⟨i, hiDp, _⟩ := Set.mem_iUnion.mp hp_u
    refine Set.mem_iUnion.mpr ⟨i, hiDp.1, ?_⟩
    rcases hiDp.2 with h1 | ⟨hfin, _⟩
    · exact Or.inl h1
    · exact (((isInf_patchDrop_iff (getPatch i) p.1).mpr hp_inf) hfin).elim
  have hdense := dense_iUnion_interior_of_closed hF_cl hF_cov
  obtain ⟨⟨⟨x₀, y₀⟩, hp₀_mem⟩, hp₀_int⟩ := hdense.nonempty
  obtain ⟨i, hi_int⟩ := Set.mem_iUnion.mp hp₀_int
  have hnhd : F i ∈ 𝓝 (⟨(x₀, y₀), hp₀_mem⟩ : S') := mem_interior_iff_mem_nhds.mp hi_int
  rw [nhds_induced] at hnhd
  obtain ⟨U, hU_nhd, hU_sub⟩ := hnhd
  obtain ⟨U₀, hU₀_sub, hU₀_op, hp₀_U₀⟩ := mem_nhds_iff.mp hU_nhd
  have hop_all : IsOpen (U₀ ∩ ((V ∩ patchCyl (getPatch i)) ×ˢ Set.Ioo a b)) :=
    hU₀_op.inter ((hV_op.inter (isOpen_patchCyl (getPatch i))).prod isOpen_Ioo)
  have hp₀_in_F : (x₀, y₀) ∈ patchD (getPatch i) := interior_subset (s := F i) hi_int
  have hp₀_all : (x₀, y₀) ∈ U₀ ∩ ((V ∩ patchCyl (getPatch i)) ×ˢ Set.Ioo a b) :=
    ⟨hp₀_U₀, ⟨hp₀_mem.2.1.1, hp₀_in_F.1⟩, hp₀_mem.2.2⟩
  rw [isOpen_prod_iff] at hop_all
  obtain ⟨V₁, O₁, hV₁_op, hO₁_op, hx₀V₁, hy₀O₁, hprod_sub⟩ := hop_all x₀ y₀ hp₀_all
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hO₁_op y₀ hy₀O₁
  let c := y₀ - δ / 2
  let d := y₀ + δ / 2
  have hIoo_sub : Set.Ioo c d ⊆ O₁ := fun y hy =>
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; dsimp only [c, d] at hy; constructor <;> linarith [hy.1, hy.2])
  have hc_ge : a ≤ c := by
    have hc_mem : c ∈ O₁ := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; dsimp only [c]; constructor <;> linarith)
    exact le_of_lt (hprod_sub (show (x₀, c) ∈ _ from ⟨hx₀V₁, hc_mem⟩)).2.2.1
  have hd_le : d ≤ b := by
    have hd_mem : d ∈ O₁ := hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; dsimp only [d]; constructor <;> linarith)
    exact le_of_lt (hprod_sub (show (x₀, d) ∈ _ from ⟨hx₀V₁, hd_mem⟩)).2.2.2
  have hV₁_sub_V : V₁ ⊆ V := fun x hx => (hprod_sub (show (x, y₀) ∈ _ from ⟨hx, hy₀O₁⟩)).2.1.1
  have hV₁_cyl : V₁ ⊆ patchCyl (getPatch i) := fun x hx => (hprod_sub (show (x, y₀) ∈ _ from ⟨hx, hy₀O₁⟩)).2.1.2
  have hS_sub_patch : Sstar ∩ ((V₁ ∩ {x : Cant | isInf x}) ×ˢ Set.Ioo c d) ⊆ patchD (getPatch i) := by
    rintro p ⟨hpS, ⟨hpV₁, hp_inf⟩, hpIoo⟩
    have hp_prod := hprod_sub ⟨hpV₁, hIoo_sub hpIoo⟩
    have hpS' : p ∈ S' := ⟨hpS, ⟨hV₁_sub_V hpV₁, hp_inf⟩, hp_prod.2.2⟩
    exact hU_sub (hU₀_sub hp_prod.1 : (⟨p, hpS'⟩ : S').1 ∈ U)
  exact sep_patch_contradiction hG₁ hG₂ hO₁ hO₂ hAB_eq hS_disj_X hV₁_op hV₁_cyl
    (le_trans ha hc_ge) (le_trans hd_le hb) hx₀V₁ hp₀_mem.2.1.2
    ⟨by dsimp only [c]; linarith, by dsimp only [d]; linarith⟩ hp₀_mem.1 hS_sub_patch

lemma clopen_X_core_eq_top_bot {O G₁ G₂ : Set (Cant × ℝ)}
    (hG₁ : IsOpen G₁) (hG₂ : IsOpen G₂)
    (hO₁ : O = X_core ∩ G₁) (hO₂ : X_core \ O = X_core ∩ G₂) :
    { x : Cant | (x, (0 : ℝ)) ∈ O } = { x : Cant | (x, (1 : ℝ)) ∈ O } := by
  have hG₁_disj : Disjoint G₁ (closure (X_core \ O)) := by
    refine Set.disjoint_left.mpr fun p hpG₁ hpB => ?_
    obtain ⟨q, hqG₁, hqXO⟩ := mem_closure_iff.mp hpB G₁ hG₁ hpG₁
    exact hqXO.2 (by rw [hO₁]; exact ⟨hqXO.1, hqG₁⟩)
  have hG₂_disj : Disjoint G₂ (closure O) := by
    refine Set.disjoint_left.mpr fun p hpG₂ hpA => ?_
    obtain ⟨q, hqG₂, hqO⟩ := mem_closure_iff.mp hpA G₂ hG₂ hpG₂
    exact (by rw [hO₂]; exact ⟨(hO₁ ▸ hqO).1, hqG₂⟩ : q ∈ X_core \ O).2 hqO
  ext x
  constructor
  · intro hx0
    by_contra hx1
    let V : Set Cant := ((fun z : Cant => (z, (0 : ℝ))) ⁻¹' G₁) ∩
      ((fun z : Cant => (z, (1 : ℝ))) ⁻¹' G₂)
    have hV_op : IsOpen V :=
      (hG₁.preimage (continuous_id.prodMk continuous_const)).inter
        (hG₂.preimage (continuous_id.prodMk continuous_const))
    have hx0_G₁ : (x, (0 : ℝ)) ∈ G₁ := (hO₁ ▸ hx0).2
    have hx1_G₂ : (x, (1 : ℝ)) ∈ G₂ :=
      (hO₂ ▸ (show (x, (1 : ℝ)) ∈ X_core \ O from
        ⟨boundary_sub_X_core ⟨Set.mem_univ _, Or.inr rfl⟩, hx1⟩)).2
    refine no_clopen_sep_X_core hG₁ hG₂ hO₁ hO₂ hV_op ⟨x, hx0_G₁, hx1_G₂⟩
      (le_refl 0) zero_lt_one (le_refl 1) ?_ ?_
    · rintro ⟨z, y⟩ ⟨hz, hy⟩
      rw [Set.mem_singleton_iff] at hy; subst hy
      exact ⟨subset_closure (by rw [hO₁]; exact ⟨boundary_sub_X_core ⟨Set.mem_univ _, Or.inl rfl⟩, hz.1⟩),
        Set.disjoint_left.mp hG₁_disj hz.1⟩
    · rintro ⟨z, y⟩ ⟨hz, hy⟩
      rw [Set.mem_singleton_iff] at hy; subst hy
      exact ⟨subset_closure (by rw [hO₂]; exact ⟨boundary_sub_X_core ⟨Set.mem_univ _, Or.inr rfl⟩, hz.2⟩),
        Set.disjoint_left.mp hG₂_disj hz.2⟩
  · intro hx1
    by_contra hx0
    let V : Set Cant := ((fun z : Cant => (z, (0 : ℝ))) ⁻¹' G₂) ∩
      ((fun z : Cant => (z, (1 : ℝ))) ⁻¹' G₁)
    have hV_op : IsOpen V :=
      (hG₂.preimage (continuous_id.prodMk continuous_const)).inter
        (hG₁.preimage (continuous_id.prodMk continuous_const))
    have hx0_G₂ : (x, (0 : ℝ)) ∈ G₂ :=
      (hO₂ ▸ (show (x, (0 : ℝ)) ∈ X_core \ O from
        ⟨boundary_sub_X_core ⟨Set.mem_univ _, Or.inl rfl⟩, hx0⟩)).2
    have hx1_G₁ : (x, (1 : ℝ)) ∈ G₁ := (hO₁ ▸ hx1).2
    have hO_swap : X_core \ (X_core \ O) = O := by
      ext p
      have hO_sub : O ⊆ X_core := by rw [hO₁]; exact Set.inter_subset_left
      constructor
      · intro ⟨hpX, hnot⟩; by_contra h; exact hnot ⟨hpX, h⟩
      · intro hpO; exact ⟨hO_sub hpO, fun h => h.2 hpO⟩
    refine no_clopen_sep_X_core hG₂ hG₁ hO₂ (hO_swap.symm ▸ hO₁) hV_op ⟨x, hx0_G₂, hx1_G₁⟩
      (le_refl 0) zero_lt_one (le_refl 1) ?_ ?_
    · rintro ⟨z, y⟩ ⟨hz, hy⟩
      rw [Set.mem_singleton_iff] at hy; subst hy
      rw [hO_swap]
      exact ⟨subset_closure (by rw [hO₂]; exact ⟨boundary_sub_X_core ⟨Set.mem_univ _, Or.inl rfl⟩, hz.1⟩),
        Set.disjoint_left.mp hG₂_disj hz.1⟩
    · rintro ⟨z, y⟩ ⟨hz, hy⟩
      rw [Set.mem_singleton_iff] at hy; subst hy
      rw [hO_swap]
      exact ⟨subset_closure (by rw [hO₁]; exact ⟨boundary_sub_X_core ⟨Set.mem_univ _, Or.inr rfl⟩, hz.2⟩),
        Set.disjoint_left.mp hG₁_disj hz.2⟩

lemma clopen_X_core_empty_of_bot_empty {O G₁ G₂ : Set (Cant × ℝ)}
    (hG₁ : IsOpen G₁) (hG₂ : IsOpen G₂)
    (hO₁ : O = X_core ∩ G₁) (hO₂ : X_core \ O = X_core ∩ G₂)
    (hbot : ∀ x : Cant, (x, (0 : ℝ)) ∉ O) : O = ∅ := by
  have htop : ∀ x : Cant, (x, (1 : ℝ)) ∉ O := by
    have heq := clopen_X_core_eq_top_bot hG₁ hG₂ hO₁ hO₂
    intro x hx1
    have : x ∈ { z : Cant | (z, (0 : ℝ)) ∈ O } := heq ▸ hx1
    exact hbot x this
  have hG₁_disj : Disjoint G₁ (closure (X_core \ O)) := by
    refine Set.disjoint_left.mpr fun p hpG₁ hpB => ?_
    obtain ⟨q, hqG₁, hqXO⟩ := mem_closure_iff.mp hpB G₁ hG₁ hpG₁
    exact hqXO.2 (by rw [hO₁]; exact ⟨hqXO.1, hqG₁⟩)
  have hG₂_disj : Disjoint G₂ (closure O) := by
    refine Set.disjoint_left.mpr fun p hpG₂ hpA => ?_
    obtain ⟨q, hqG₂, hqO⟩ := mem_closure_iff.mp hpA G₂ hG₂ hpG₂
    exact (by rw [hO₂]; exact ⟨(hO₁ ▸ hqO).1, hqG₂⟩ : q ∈ X_core \ O).2 hqO
  ext ⟨x, y⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hpO
  have hpX : (x, y) ∈ X_core := (hO₁ ▸ hpO).1
  have hpG₁ : (x, y) ∈ G₁ := (hO₁ ▸ hpO).2
  have hy_strip := (X_core_sub_strip hpX).2
  have hy_lt1 : y < 1 := lt_of_le_of_ne hy_strip.2 (fun h => htop x (h ▸ hpO))
  let V : Set Cant := (fun z : Cant => (z, y)) ⁻¹' G₁
  have hV_op : IsOpen V := hG₁.preimage (continuous_id.prodMk continuous_const)
  refine no_clopen_sep_X_core hG₁ hG₂ hO₁ hO₂ hV_op ⟨x, hpG₁⟩ hy_strip.1 hy_lt1 (le_refl 1) ?_ ?_
  · rintro ⟨z, t⟩ ⟨hz, ht⟩
    rw [Set.mem_singleton_iff] at ht
    dsimp only at ht
    rw [ht]
    have hnotB : (z, y) ∉ closure (X_core \ O) := Set.disjoint_left.mp hG₁_disj hz
    have hmem_cl : (z, y) ∈ closure O ∪ closure (X_core \ O) := by
      have hO_sub : O ⊆ X_core := by rw [hO₁]; exact Set.inter_subset_left
      rw [← closure_union, Set.union_sdiff_cancel hO_sub, closure_X_core]
      exact ⟨Set.mem_univ _, hy_strip⟩
    exact ⟨hmem_cl.resolve_right hnotB, hnotB⟩
  · rintro ⟨z, t⟩ ⟨_, ht⟩
    rw [Set.mem_singleton_iff] at ht; subst ht
    have hz1_XO : (z, (1 : ℝ)) ∈ X_core \ O :=
      ⟨boundary_sub_X_core ⟨Set.mem_univ _, Or.inr rfl⟩, htop z⟩
    have hz1_G₂ : (z, (1 : ℝ)) ∈ G₂ := (hO₂ ▸ hz1_XO).2
    exact ⟨subset_closure hz1_XO, Set.disjoint_left.mp hG₂_disj hz1_G₂⟩

/-! ### Binary odometer and bucket-handle involutions -/

def odo (x : Cant) : Cant :=
  fun n => if ∀ i < n, x i = true then !(x n) else x n

def odoInv (x : Cant) : Cant :=
  fun n => if ∀ i < n, x i = false then !(x n) else x n

lemma continuous_odo : Continuous odo := by
  refine continuous_pi fun n => ?_
  rw [continuous_discrete_rng]
  intro b
  rw [isOpen_iff_mem_nhds]
  intro x hx
  refine Filter.mem_of_superset ((isOpen_cyl x (n + 1)).mem_nhds (fun _ _ => rfl)) fun y hy => ?_
  have heq : odo y n = odo x n := by
    unfold odo
    have hiff : (∀ i < n, y i = true) ↔ (∀ i < n, x i = true) :=
      forall₂_congr fun i hi => by rw [hy i (Nat.lt_succ_of_lt hi)]
    rw [hy n (Nat.lt_succ_self n)]
    by_cases hx1 : ∀ i < n, x i = true
    · have _hy1 : ∀ i < n, y i = true := hiff.mpr hx1
      split_ifs; rfl
    · have _hy1 : ¬ ∀ i < n, y i = true := fun h => hx1 (hiff.mp h)
      split_ifs; rfl
  exact heq.trans hx

lemma continuous_odoInv : Continuous odoInv := by
  refine continuous_pi fun n => ?_
  rw [continuous_discrete_rng]
  intro b
  rw [isOpen_iff_mem_nhds]
  intro x hx
  refine Filter.mem_of_superset ((isOpen_cyl x (n + 1)).mem_nhds (fun _ _ => rfl)) fun y hy => ?_
  have heq : odoInv y n = odoInv x n := by
    unfold odoInv
    have hiff : (∀ i < n, y i = false) ↔ (∀ i < n, x i = false) :=
      forall₂_congr fun i hi => by rw [hy i (Nat.lt_succ_of_lt hi)]
    rw [hy n (Nat.lt_succ_self n)]
    by_cases hx1 : ∀ i < n, x i = false
    · have _hy1 : ∀ i < n, y i = false := hiff.mpr hx1
      split_ifs; rfl
    · have _hy1 : ¬ ∀ i < n, y i = false := fun h => hx1 (hiff.mp h)
      split_ifs; rfl
  exact heq.trans hx

private lemma odo_all_false_iff (x : Cant) (n : ℕ) :
    (∀ i < n, odo x i = false) ↔ (∀ i < n, x i = true) := by
  induction n with
  | zero => simp
  | succ k ih =>
    constructor
    · intro h i hi
      have hlt : ∀ j < k, odo x j = false := fun j hj => h j (Nat.lt_succ_of_lt hj)
      have hprev : ∀ j < k, x j = true := ih.mp hlt
      by_cases hik : i < k
      · exact hprev i hik
      · have heq : i = k := by omega
        subst heq
        have hk := h i (Nat.lt_succ_self i)
        unfold odo at hk
        split_ifs at hk
        cases hx : x i <;> simp_all
    · intro h i hi
      have _hprev : ∀ j < i, x j = true := fun j hj => h j (lt_trans hj hi)
      unfold odo
      split_ifs
      rw [h i hi]; rfl

private lemma odoInv_all_true_iff (x : Cant) (n : ℕ) :
    (∀ i < n, odoInv x i = true) ↔ (∀ i < n, x i = false) := by
  induction n with
  | zero => simp
  | succ k ih =>
    constructor
    · intro h i hi
      have hlt : ∀ j < k, odoInv x j = true := fun j hj => h j (Nat.lt_succ_of_lt hj)
      have hprev : ∀ j < k, x j = false := ih.mp hlt
      by_cases hik : i < k
      · exact hprev i hik
      · have heq : i = k := by omega
        subst heq
        have hk := h i (Nat.lt_succ_self i)
        unfold odoInv at hk
        split_ifs at hk
        cases hx : x i <;> simp_all
    · intro h i hi
      have _hprev : ∀ j < i, x j = false := fun j hj => h j (lt_trans hj hi)
      unfold odoInv
      split_ifs
      rw [h i hi]; rfl

lemma odoInv_odo (x : Cant) : odoInv (odo x) = x := by
  ext n
  unfold odoInv odo
  split_ifs with h1 h2 h2
  · exact Bool.not_not (x n)
  · exact (h2 ((odo_all_false_iff x n).mp h1)).elim
  · exact (h1 ((odo_all_false_iff x n).mpr h2)).elim
  · rfl

lemma odo_odoInv (x : Cant) : odo (odoInv x) = x := by
  ext n
  unfold odo odoInv
  split_ifs with h1 h2 h2
  · exact Bool.not_not (x n)
  · exact (h2 ((odoInv_all_true_iff x n).mp h1)).elim
  · exact (h1 ((odoInv_all_true_iff x n).mpr h2)).elim
  · rfl

private def natToCant (m : ℕ) : Cant := fun n => decide ((m / 2 ^ n) % 2 = 1)

private lemma mod_mul_two (m a : ℕ) : m % (a * 2) = m % a + a * ((m / a) % 2) := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hpos : 0 < a := Nat.pos_of_ne_zero ha
    have h1 := Nat.div_add_mod m a
    have h2 := Nat.div_add_mod (m / a) 2
    have h3 : m = (a * 2) * (m / a / 2) + (m % a + a * ((m / a) % 2)) := by
      calc
        m = a * (m / a) + m % a := h1.symm
        _ = a * (2 * (m / a / 2) + (m / a) % 2) + m % a := by rw [h2]
        _ = (a * 2) * (m / a / 2) + (m % a + a * ((m / a) % 2)) := by ring
    have hlt : m % a + a * ((m / a) % 2) < a * 2 := by
      have hma : m % a < a := Nat.mod_lt m hpos
      rcases Nat.mod_two_eq_zero_or_one (m / a) with h | h <;> rw [h] <;> omega
    conv_lhs => rw [h3]
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]

private lemma natToCant_all_true_iff (m n : ℕ) :
    (∀ i < n, natToCant m i = true) ↔ m % 2 ^ n = 2 ^ n - 1 := by
  induction n with
  | zero =>
    simp only [Nat.not_lt_zero, IsEmpty.forall_iff, implies_true, pow_zero, Nat.mod_one,
      Nat.sub_self]
  | succ k ih =>
    have hpow : 0 < 2 ^ k := by positivity
    constructor
    · intro h
      have hprev : m % 2 ^ k = 2 ^ k - 1 := ih.mp fun i hi => h i (Nat.lt_succ_of_lt hi)
      have hk := h k (Nat.lt_succ_self k)
      simp only [natToCant, decide_eq_true_eq] at hk
      rw [pow_succ, mod_mul_two, hprev, hk]
      omega
    · intro h i hi
      rw [pow_succ, mod_mul_two] at h
      have hmod_lt : m % 2 ^ k < 2 ^ k := Nat.mod_lt m hpow
      have hbit : (m / 2 ^ k) % 2 = 0 ∨ (m / 2 ^ k) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      have hprev : m % 2 ^ k = 2 ^ k - 1 := by
        rcases hbit with hb | hb <;> rw [hb] at h <;> omega
      have hk : (m / 2 ^ k) % 2 = 1 := by
        rcases hbit with h0 | h1
        · rw [h0] at h; omega
        · exact h1
      by_cases hik : i < k
      · exact ih.mpr hprev i hik
      · have heq : i = k := by omega
        subst heq
        simp [natToCant, hk]

private lemma odo_natToCant (m : ℕ) : odo (natToCant m) = natToCant (m + 1) := by
  ext n
  unfold odo
  have hpow : 0 < 2 ^ n := by positivity
  split_ifs with hall
  · have h : m % 2 ^ n = 2 ^ n - 1 := (natToCant_all_true_iff m n).mp hall
    have hdiv : (m + 1) / 2 ^ n = m / 2 ^ n + 1 := by
      have hm := Nat.div_add_mod m (2 ^ n)
      have hm1 : m + 1 = 2 ^ n * (m / 2 ^ n) + 2 ^ n := by omega
      have : m + 1 = 2 ^ n * (m / 2 ^ n + 1) + 0 := by rw [hm1]; ring
      rw [this, Nat.mul_add_div hpow]; simp
    dsimp only [natToCant]
    rw [hdiv]
    rcases Nat.mod_two_eq_zero_or_one (m / 2 ^ n) with h0 | h1
    · simp [h0, Nat.add_mod]
    · simp [h1, Nat.add_mod]
  · have h : m % 2 ^ n ≠ 2 ^ n - 1 := fun heq => hall ((natToCant_all_true_iff m n).mpr heq)
    have hdiv : (m + 1) / 2 ^ n = m / 2 ^ n := by
      have hlt : m % 2 ^ n < 2 ^ n := Nat.mod_lt m hpow
      have hm := Nat.div_add_mod m (2 ^ n)
      have hrem : m % 2 ^ n + 1 < 2 ^ n := by omega
      have : m + 1 = 2 ^ n * (m / 2 ^ n) + (m % 2 ^ n + 1) := by omega
      rw [this, Nat.mul_add_div hpow, Nat.div_eq_of_lt hrem]; simp
    dsimp only [natToCant]
    rw [hdiv]

private lemma exists_nat_agree_lt (x : Cant) (L : ℕ) :
    ∃ m : ℕ, ∀ i < L, natToCant m i = x i := by
  induction L with
  | zero => exact ⟨0, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ k ih =>
    obtain ⟨m, hm⟩ := ih
    let m' := (m % 2 ^ k) + (if x k then 2 ^ k else 0)
    have hpow : 0 < 2 ^ k := by positivity
    have hmod_lt : m % 2 ^ k < 2 ^ k := Nat.mod_lt m hpow
    refine ⟨m', fun i hi => ?_⟩
    by_cases hik : i < k
    · have hbit : (m' / 2 ^ i) % 2 = (m / 2 ^ i) % 2 := by
        have h1 : m' % 2 ^ (i + 1) = m % 2 ^ (i + 1) := by
          have hdvd1 : 2 ^ (i + 1) ∣ 2 ^ k := Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt hik)
          dsimp only [m']
          split_ifs
          · rw [Nat.add_mod, Nat.mod_mod_of_dvd _ hdvd1, Nat.mod_eq_zero_of_dvd hdvd1, add_zero, Nat.mod_mod]
          · rw [add_zero, Nat.mod_mod_of_dvd _ hdvd1]
        rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self, ← pow_succ, h1]
      have := hm i hik
      simpa [natToCant, hbit] using this
    · have heq : i = k := by omega
      subst heq
      dsimp only [natToCant, m']
      cases hxk : x i
      · simp [Nat.div_eq_of_lt hmod_lt]
      · simp only [↓reduceIte]
        rw [add_comm, Nat.add_div_left _ hpow, Nat.div_eq_of_lt hmod_lt]
        simp

lemma clopen_odo_invariant {K : Set Cant} (hK_cl : IsClosed K) (hK_op : IsOpen K)
    (hinv : ∀ x : Cant, odo x ∈ K ↔ x ∈ K) :
    K = ∅ ∨ K = Set.univ := by
  have hloc : ∀ x : Cant, ∃ N : ℕ, ∀ y : Cant, (∀ i < N, y i = x i) → (y ∈ K ↔ x ∈ K) := by
    intro x
    by_cases hx : x ∈ K
    · obtain ⟨N, hN⟩ := mem_nhds_cant_cyl (hK_op.mem_nhds hx)
      exact ⟨N, fun y hy => ⟨fun _ => hx, fun _ => hN hy⟩⟩
    · obtain ⟨N, hN⟩ := mem_nhds_cant_cyl (hK_cl.isOpen_compl.mem_nhds hx)
      exact ⟨N, fun y hy => ⟨fun hyK => (hN hy hyK).elim, fun hxK => (hx hxK).elim⟩⟩
  let U : Cant → Set Cant := fun x => { y : Cant | ∀ i < (hloc x).choose, y i = x i }
  obtain ⟨F, hF_cov⟩ := (isCompact_univ : IsCompact (Set.univ : Set Cant)).elim_finite_subcover U
    (fun x => isOpen_cyl x _) (fun x _ => Set.mem_iUnion.mpr ⟨x, fun _ _ => rfl⟩)
  let L := F.sup fun x => (hloc x).choose
  have hagree : ∀ x y : Cant, (∀ i < L, y i = x i) → (y ∈ K ↔ x ∈ K) := by
    intro x y hxy
    obtain ⟨z, hzF, hxz⟩ := Set.mem_iUnion₂.mp (hF_cov (Set.mem_univ x))
    have hNz : (hloc z).choose ≤ L := Finset.le_sup (f := fun w => (hloc w).choose) hzF
    have hyz : ∀ i < (hloc z).choose, y i = z i := fun i hi =>
      (hxy i (lt_of_lt_of_le hi hNz)).trans (hxz i hi)
    exact ((hloc z).choose_spec y hyz).trans ((hloc z).choose_spec x hxz).symm
  have hnat : ∀ m : ℕ, natToCant m ∈ K ↔ natToCant 0 ∈ K := by
    intro m
    induction m with
    | zero => exact Iff.rfl
    | succ k ih => rw [← odo_natToCant, hinv, ih]
  have hall : ∀ x : Cant, x ∈ K ↔ natToCant 0 ∈ K := by
    intro x
    obtain ⟨m, hm⟩ := exists_nat_agree_lt x L
    exact (hagree (natToCant m) x (fun i hi => (hm i hi).symm)).trans (hnat m)
  by_cases h0 : natToCant 0 ∈ K
  · right; ext x; simp [hall x, h0]
  · left; ext x; simp [hall x, h0]

def bhU (x : Cant) : Cant := fun n => !(x n)

def bhL (x : Cant) : Cant := fun n => if ∃ i < n, x i = true then !(x n) else x n

lemma bhL_bhU (x : Cant) : bhL (bhU x) = odo x := by
  ext n
  unfold bhL bhU odo
  split_ifs with h1 h2 h2
  · obtain ⟨i, hi, hti⟩ := h1
    rw [h2 i hi] at hti; simp at hti
  · exact Bool.not_not (x n)
  · rfl
  · exfalso
    apply h2
    intro i hi
    by_contra hne
    exact h1 ⟨i, hi, by cases hx : x i <;> simp_all⟩

lemma clopen_bhU_bhL_invariant {K : Set Cant} (hK_cl : IsClosed K) (hK_op : IsOpen K)
    (hU : ∀ x : Cant, bhU x ∈ K ↔ x ∈ K)
    (hL : ∀ x : Cant, bhL x ∈ K ↔ x ∈ K) :
    K = ∅ ∨ K = Set.univ :=
  clopen_odo_invariant hK_cl hK_op fun x => by rw [← bhL_bhU, hL, hU]

end

end BrownianBuriedPointsThinSeam
