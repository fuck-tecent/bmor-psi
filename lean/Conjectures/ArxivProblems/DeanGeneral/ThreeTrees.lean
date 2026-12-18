import Conjectures.ArxivProblems.DeanGeneral.ThreeTerminals

namespace DeanThreeProof
open SimpleGraph

/- Adapted from Open Math Agents #9511, MrSeizy and contributors, Apache 2.0. -/
/- ### Section 3: Tree distances, 4-point condition, Helly, and cycle-tree modulo 3 -/

noncomputable def uPath {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) (a b : U) : T.Walk a b :=
  (hT.existsUnique_path a b).choose

lemma uPath_isPath {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) (a b : U) :
    (uPath hT a b).IsPath :=
  (hT.existsUnique_path a b).choose_spec.1

lemma eq_uPath_of_isPath {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) {a b : U}
    {p : T.Walk a b} (hp : p.IsPath) : p = uPath hT a b :=
  (hT.existsUnique_path a b).choose_spec.2 p hp

noncomputable def tDist {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) (a b : U) : ℕ :=
  (uPath hT a b).length

@[simp]
lemma uPath_self {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) (a : U) :
    uPath hT a a = .nil :=
  (eq_uPath_of_isPath hT Walk.IsPath.nil).symm

@[simp]
lemma tDist_self {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) (a : U) :
    tDist hT a a = 0 := by
  simp [tDist]

lemma uPath_reverse {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) (a b : U) :
    (uPath hT a b).reverse = uPath hT b a :=
  eq_uPath_of_isPath hT (uPath_isPath hT a b).reverse

lemma tDist_comm {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) (a b : U) :
    tDist hT a b = tDist hT b a := by
  rw [tDist, tDist, ← uPath_reverse, Walk.length_reverse]

lemma tDist_eq_zero_iff {U : Type*} {T : SimpleGraph U} (hT : T.IsTree) {a b : U} :
    tDist hT a b = 0 ↔ a = b := by
  constructor
  · intro h0
    by_contra hab
    have := one_le_length_of_ne hab (uPath hT a b)
    rw [← tDist] at this
    omega
  · rintro rfl
    exact tDist_self hT a

lemma uPath_split {U : Type*} [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    {a b m : U} (hm : m ∈ (uPath hT a b).support) :
    uPath hT a b = (uPath hT a m).append (uPath hT m b) := by
  have hp := uPath_isPath hT a b
  have h1 : (uPath hT a b).takeUntil m hm = uPath hT a m :=
    eq_uPath_of_isPath hT (hp.takeUntil hm)
  have h2 : (uPath hT a b).dropUntil m hm = uPath hT m b :=
    eq_uPath_of_isPath hT (hp.dropUntil hm)
  have hspec := Walk.take_spec (uPath hT a b) hm
  rw [h1, h2] at hspec
  exact hspec.symm

lemma tDist_split {U : Type*} [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    {a b m : U} (hm : m ∈ (uPath hT a b).support) :
    tDist hT a b = tDist hT a m + tDist hT m b := by
  have h := congrArg Walk.length (uPath_split hT hm)
  simpa [tDist, Walk.length_append] using h

lemma uPath_support_triangle {U : Type*} [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    (a b c : U) {v : U} (hv : v ∈ (uPath hT a c).support) :
    v ∈ (uPath hT a b).support ∨ v ∈ (uPath hT b c).support := by
  set w := (uPath hT a b).append (uPath hT b c)
  have heq : w.toPath.1 = uPath hT a c := eq_uPath_of_isPath hT w.toPath.2
  rw [← heq] at hv
  have hv_w : v ∈ w.support := Walk.support_toPath_subset_support w hv
  rw [Walk.support_append] at hv_w
  rcases List.mem_append.mp hv_w with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (List.mem_of_mem_tail h2)

lemma uPath_subpath_support {U : Type*} [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    {a b x y : U} (hx : x ∈ (uPath hT a b).support) (hy : y ∈ (uPath hT a b).support) :
    ∀ v ∈ (uPath hT x y).support, v ∈ (uPath hT a b).support := by
  have hsplit := uPath_split hT hx
  have hy' : y ∈ (uPath hT a x).support ∨ y ∈ (uPath hT x b).support := by
    rw [hsplit, Walk.support_append] at hy
    rcases List.mem_append.mp hy with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (List.mem_of_mem_tail h2)
  rcases hy' with hy1 | hy2
  · have hy1_rev : y ∈ (uPath hT x a).support := by
      rw [← uPath_reverse, Walk.support_reverse, List.mem_reverse]
      exact hy1
    intro v hv
    have hv_xa : v ∈ (uPath hT x a).support := by
      rw [uPath_split hT hy1_rev, Walk.support_append]
      exact List.mem_append_left _ hv
    rw [← uPath_reverse, Walk.support_reverse, List.mem_reverse] at hv_xa
    rw [hsplit, Walk.support_append]
    exact List.mem_append_left _ hv_xa
  · intro v hv
    have hv_xb : v ∈ (uPath hT x b).support := by
      rw [uPath_split hT hy2, Walk.support_append]
      exact List.mem_append_left _ hv
    rw [hsplit, Walk.support_append]
    rw [support_eq_cons_tail (uPath hT x b), List.mem_cons] at hv_xb
    rcases hv_xb with rfl | htl
    · exact List.mem_append_left _ (Walk.end_mem_support _)
    · exact List.mem_append_right _ htl

lemma tree_median {U : Type*} [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    (x y z : U) :
    ∃ m : U, m ∈ (uPath hT x y).support ∧
      m ∈ (uPath hT x z).support ∧
      m ∈ (uPath hT y z).support := by
  set S := (uPath hT x z).support.toFinset
  have hxS : x ∈ S := List.mem_toFinset.mpr (Walk.start_mem_support _)
  obtain ⟨m, hmS, q, hq_path, hq_sub, hq_tail⟩ :=
    last_mem_suffix S hxS (uPath hT x y) (uPath_isPath hT x y)
  have hm_xz : m ∈ (uPath hT x z).support := List.mem_toFinset.mp hmS
  have hm_xy : m ∈ (uPath hT x y).support := hq_sub m (Walk.start_mem_support q)
  have hq_eq : q = uPath hT m y := eq_uPath_of_isPath hT hq_path
  set r : T.Walk y z := (uPath hT y m).append (uPath hT m z)
  have hr_path : r.IsPath := by
    apply append_isPath (uPath_isPath hT y m) (uPath_isPath hT m z)
    intro t ht_ym ht_mz
    have ht_q : t ∈ q.support := by
      rw [hq_eq, ← uPath_reverse, Walk.support_reverse, List.mem_reverse]
      exact ht_ym
    have ht_xz : t ∈ S := by
      rw [List.mem_toFinset]
      exact uPath_subpath_support hT hm_xz (Walk.end_mem_support _) t ht_mz
    rw [support_eq_cons_tail q, List.mem_cons] at ht_q
    rcases ht_q with rfl | htl
    · rfl
    · exact (hq_tail t htl ht_xz).elim
  have hr_eq : r = uPath hT y z := eq_uPath_of_isPath hT hr_path
  refine ⟨m, hm_xy, hm_xz, ?_⟩
  rw [← hr_eq, Walk.support_append]
  exact List.mem_append_left _ (Walk.end_mem_support _)

lemma median_legs_disjoint {U : Type*} [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    {a b m t : U} (hm : m ∈ (uPath hT a b).support)
    (hta : t ∈ (uPath hT m a).support) (htb : t ∈ (uPath hT m b).support) :
    t = m := by
  have hp : ((uPath hT a m).append (uPath hT m b)).IsPath := by
    rw [← uPath_split hT hm]
    exact uPath_isPath hT a b
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append'] at hp
  have hta' : t ∈ (uPath hT a m).support := by
    rw [← uPath_reverse, Walk.support_reverse, List.mem_reverse]
    exact hta
  rw [support_eq_cons_tail (uPath hT m b), List.mem_cons] at htb
  rcases htb with rfl | htl
  · rfl
  · exact (List.disjoint_left.mp hp.2.2 hta' htl).elim

lemma four_point_of_leg {U : Type*} [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    {a b c w m v : U}
    (hm_ab : m ∈ (uPath hT a b).support)
    (hm_ac : m ∈ (uPath hT a c).support)
    (hm_bc : m ∈ (uPath hT b c).support)
    (hv : v ∈ (uPath hT m a).support)
    (hq_disj : ∀ t ∈ (uPath hT v w).support.tail,
      t ∉ (uPath hT m a).support ∧ t ∉ (uPath hT m b).support ∧ t ∉ (uPath hT m c).support) :
    tDist hT a b + tDist hT c w = tDist hT a c + tDist hT b w := by
  have hd_ab : tDist hT a b = tDist hT m a + tDist hT m b := by
    rw [tDist_split hT hm_ab, tDist_comm hT a m]
  have hd_ac : tDist hT a c = tDist hT m a + tDist hT m c := by
    rw [tDist_split hT hm_ac, tDist_comm hT a m]
  have hd_ma : tDist hT m a = tDist hT m v + tDist hT v a := tDist_split hT hv
  have _ := hd_ma
  -- For any `x ∈ {b, c}` where `uPath m x` only shares `m` with `uPath m a`:
  have leg_dist : ∀ (x : U), m ∈ (uPath hT a x).support →
      (∀ t ∈ (uPath hT v w).support.tail, t ∉ (uPath hT m x).support) →
      tDist hT x w = tDist hT m x + tDist hT m v + tDist hT v w := by
    intro x hmx hqx
    have hxv_path : ((uPath hT x m).append (uPath hT m v)).IsPath := by
      apply append_isPath (uPath_isPath hT x m) (uPath_isPath hT m v)
      intro t ht_xm ht_mv
      have ht_mx : t ∈ (uPath hT m x).support := by
        rw [← uPath_reverse, Walk.support_reverse, List.mem_reverse]
        exact ht_xm
      have ht_ma : t ∈ (uPath hT m a).support :=
        uPath_subpath_support hT (Walk.start_mem_support _) hv t ht_mv
      have hm_xa : m ∈ (uPath hT x a).support := by
        rw [← uPath_reverse, Walk.support_reverse, List.mem_reverse]
        exact hmx
      exact median_legs_disjoint hT hm_xa ht_mx ht_ma
    have hxv_eq : (uPath hT x m).append (uPath hT m v) = uPath hT x v :=
      eq_uPath_of_isPath hT hxv_path
    have hxw_path : ((uPath hT x v).append (uPath hT v w)).IsPath := by
      apply append_isPath (uPath_isPath hT x v) (uPath_isPath hT v w)
      intro t ht_xv ht_vw
      rw [support_eq_cons_tail (uPath hT v w), List.mem_cons] at ht_vw
      rcases ht_vw with rfl | htl
      · rfl
      · exfalso
        rw [← hxv_eq, Walk.support_append] at ht_xv
        rcases List.mem_append.mp ht_xv with h1 | h2
        · have ht_mx : t ∈ (uPath hT m x).support := by
            rw [← uPath_reverse, Walk.support_reverse, List.mem_reverse]
            exact h1
          exact hqx t htl ht_mx
        · have ht_ma : t ∈ (uPath hT m a).support :=
            uPath_subpath_support hT (Walk.start_mem_support _) hv t (List.mem_of_mem_tail h2)
          exact (hq_disj t htl).1 ht_ma
    have hxw_eq := congrArg Walk.length (eq_uPath_of_isPath hT hxw_path)
    have hxv_len := congrArg Walk.length hxv_eq
    simp only [Walk.length_append] at hxw_eq hxv_len
    change tDist hT x v + tDist hT v w = tDist hT x w at hxw_eq
    change tDist hT x m + tDist hT m v = tDist hT x v at hxv_len
    rw [tDist_comm hT x m] at hxv_len
    have _ := hm_bc
    omega
  have hbw := leg_dist b hm_ab (fun t htl ↦ (hq_disj t htl).2.1)
  have hcw := leg_dist c hm_ac (fun t htl ↦ (hq_disj t htl).2.2)
  omega

lemma tree_four_point {U : Type*} [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    (x y z w : U) :
    tDist hT x y + tDist hT z w = tDist hT x z + tDist hT y w ∨
    tDist hT x y + tDist hT z w = tDist hT x w + tDist hT y z ∨
    tDist hT x z + tDist hT y w = tDist hT x w + tDist hT y z := by
  obtain ⟨m, hm_xy, hm_xz, hm_yz⟩ := tree_median hT x y z
  set S := (uPath hT m x).support.toFinset ∪ (uPath hT m y).support.toFinset ∪
    (uPath hT m z).support.toFinset
  have hmS : m ∈ S := by
    simp only [S, Finset.mem_union, List.mem_toFinset]
    exact Or.inl (Or.inl (Walk.start_mem_support _))
  obtain ⟨v, hvS, q, hq_path, _, hq_tail⟩ :=
    last_mem_suffix S hmS (uPath hT m w) (uPath_isPath hT m w)
  have hq_eq : q = uPath hT v w := eq_uPath_of_isPath hT hq_path
  have hdisj : ∀ t ∈ (uPath hT v w).support.tail,
      t ∉ (uPath hT m x).support ∧ t ∉ (uPath hT m y).support ∧ t ∉ (uPath hT m z).support := by
    intro t htl
    rw [← hq_eq] at htl
    have htS := hq_tail t htl
    simp only [S, Finset.mem_union, List.mem_toFinset, not_or] at htS
    exact ⟨htS.1.1, htS.1.2, htS.2⟩
  simp only [S, Finset.mem_union, List.mem_toFinset] at hvS
  have hm_yx : m ∈ (uPath hT y x).support := by
    rw [← uPath_reverse, Walk.support_reverse, List.mem_reverse]; exact hm_xy
  have hm_zx : m ∈ (uPath hT z x).support := by
    rw [← uPath_reverse, Walk.support_reverse, List.mem_reverse]; exact hm_xz
  have hm_zy : m ∈ (uPath hT z y).support := by
    rw [← uPath_reverse, Walk.support_reverse, List.mem_reverse]; exact hm_yz
  rcases hvS with (hvx | hvy) | hvz
  · exact Or.inl (four_point_of_leg hT hm_xy hm_xz hm_yz hvx hdisj)
  · right; left
    have h := four_point_of_leg hT hm_yx hm_yz hm_xz hvy
      (fun t htl ↦ ⟨(hdisj t htl).2.1, (hdisj t htl).1, (hdisj t htl).2.2⟩)
    rw [tDist_comm hT y x] at h
    omega
  · right; right
    have h := four_point_of_leg hT hm_zx hm_zy hm_xy hvz
      (fun t htl ↦ ⟨(hdisj t htl).2.2, (hdisj t htl).1, (hdisj t htl).2.1⟩)
    rw [tDist_comm hT z x, tDist_comm hT z y] at h
    omega

lemma tree_helly {U : Type*} [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    (r0 : U) {k : ℕ} (hk : 0 < k) (a b : Fin k → U)
    (hinter : ∀ i j : Fin k, ∃ w : U,
      w ∈ (uPath hT (a i) (b i)).support ∧ w ∈ (uPath hT (a j) (b j)).support) :
    ∃ v : U, ∀ i : Fin k, v ∈ (uPath hT (a i) (b i)).support := by
  have top_ex : ∀ i : Fin k, ∃ m : U,
      m ∈ (uPath hT (a i) (b i)).support ∧
      m ∈ (uPath hT r0 (a i)).support ∧
      m ∈ (uPath hT r0 (b i)).support :=
    fun i ↦ by
      obtain ⟨m, h1, h2, h3⟩ := tree_median hT r0 (a i) (b i)
      exact ⟨m, h3, h1, h2⟩
  let top : Fin k → U := fun i ↦ (top_ex i).choose
  have htop_ab : ∀ i, top i ∈ (uPath hT (a i) (b i)).support := fun i ↦ (top_ex i).choose_spec.1
  have htop_a : ∀ i, top i ∈ (uPath hT r0 (a i)).support := fun i ↦ (top_ex i).choose_spec.2.1
  have htop_b : ∀ i, top i ∈ (uPath hT r0 (b i)).support := fun i ↦ (top_ex i).choose_spec.2.2
  -- Key property: for any `w ∈ uPath (a i) (b i)`, `top i ∈ uPath r0 w`!
  have htop_on_r0 : ∀ (i : Fin k) (w : U),
      w ∈ (uPath hT (a i) (b i)).support → top i ∈ (uPath hT r0 w).support := by
    intro i w hw
    rw [uPath_split hT (htop_ab i), Walk.support_append] at hw
    rcases List.mem_append.mp hw with hw1 | hw2
    · have hw_ta : w ∈ (uPath hT (top i) (a i)).support := by
        rw [← uPath_reverse, Walk.support_reverse, List.mem_reverse]; exact hw1
      have hw_r0a : w ∈ (uPath hT r0 (a i)).support :=
        uPath_subpath_support hT (htop_a i) (Walk.end_mem_support _) w hw_ta
      -- Wait: uPath r0 (a i) = (uPath r0 (top i)).append (uPath (top i) (a i)), and w ∈ uPath (top i) (a i)!
      have hpath_r0w : ((uPath hT r0 (top i)).append (uPath hT (top i) w)).IsPath := by
        have hfull : ((uPath hT r0 (top i)).append (uPath hT (top i) (a i))).IsPath := by
          rw [← uPath_split hT (htop_a i)]
          exact uPath_isPath hT r0 (a i)
        apply append_isPath (uPath_isPath hT r0 (top i)) (uPath_isPath hT (top i) w)
        intro t ht1 ht2
        have ht2' : t ∈ (uPath hT (top i) (a i)).support :=
          uPath_subpath_support hT (Walk.start_mem_support _) hw_ta t ht2
        rw [Walk.isPath_def, Walk.support_append, List.nodup_append'] at hfull
        rw [support_eq_cons_tail (uPath hT (top i) (a i)), List.mem_cons] at ht2'
        rcases ht2' with rfl | htl
        · rfl
        · exact (List.disjoint_left.mp hfull.2.2 ht1 htl).elim
      rw [← eq_uPath_of_isPath hT hpath_r0w, Walk.support_append]
      exact List.mem_append_left _ (Walk.end_mem_support _)
    · have hw_tb : w ∈ (uPath hT (top i) (b i)).support := List.mem_of_mem_tail hw2
      have hpath_r0w : ((uPath hT r0 (top i)).append (uPath hT (top i) w)).IsPath := by
        have hfull : ((uPath hT r0 (top i)).append (uPath hT (top i) (b i))).IsPath := by
          rw [← uPath_split hT (htop_b i)]
          exact uPath_isPath hT r0 (b i)
        apply append_isPath (uPath_isPath hT r0 (top i)) (uPath_isPath hT (top i) w)
        intro t ht1 ht2
        have ht2' : t ∈ (uPath hT (top i) (b i)).support :=
          uPath_subpath_support hT (Walk.start_mem_support _) hw_tb t ht2
        rw [Walk.isPath_def, Walk.support_append, List.nodup_append'] at hfull
        rw [support_eq_cons_tail (uPath hT (top i) (b i)), List.mem_cons] at ht2'
        rcases ht2' with rfl | htl
        · rfl
        · exact (List.disjoint_left.mp hfull.2.2 ht1 htl).elim
      rw [← eq_uPath_of_isPath hT hpath_r0w, Walk.support_append]
      exact List.mem_append_left _ (Walk.end_mem_support _)
  -- Choose `i0 : Fin k` maximizing `tDist hT r0 (top i0)`.
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ (fun i ↦ tDist hT r0 (top i)) hne
  refine ⟨top i0, fun j ↦ ?_⟩
  obtain ⟨w, hwi0, hwj⟩ := hinter i0 j
  have h1 : top i0 ∈ (uPath hT r0 w).support := htop_on_r0 i0 w hwi0
  have h2 : top j ∈ (uPath hT r0 w).support := htop_on_r0 j w hwj
  have hle : tDist hT r0 (top j) ≤ tDist hT r0 (top i0) := hi0_max j (Finset.mem_univ j)
  rw [uPath_split hT h1, Walk.support_append] at h2
  rcases List.mem_append.mp h2 with h_before | h_after
  · -- `top j ∈ uPath r0 (top i0)`, so `top i0 ∈ uPath (top j) w ⊆ uPath (a j) (b j)`!
    have hsplit_r0w := uPath_split hT (htop_on_r0 j w hwj)
    have hsplit_i0 := uPath_split hT h_before
    have hi0_on_jw : top i0 ∈ (uPath hT (top j) w).support := by
      have hp_jw : ((uPath hT (top j) (top i0)).append (uPath hT (top i0) w)).IsPath := by
        have hfull : ((uPath hT r0 (top i0)).append (uPath hT (top i0) w)).IsPath := by
          rw [← uPath_split hT h1]
          exact uPath_isPath hT r0 w
        apply append_isPath (uPath_isPath hT (top j) (top i0)) (uPath_isPath hT (top i0) w)
        intro t ht1 ht2
        have ht1' : t ∈ (uPath hT r0 (top i0)).support :=
          uPath_subpath_support hT h_before (Walk.end_mem_support _) t ht1
        rw [Walk.isPath_def, Walk.support_append, List.nodup_append'] at hfull
        rw [support_eq_cons_tail (uPath hT (top i0) w), List.mem_cons] at ht2
        rcases ht2 with rfl | htl
        · rfl
        · exact (List.disjoint_left.mp hfull.2.2 ht1' htl).elim
      rw [← eq_uPath_of_isPath hT hp_jw, Walk.support_append]
      exact List.mem_append_left _ (Walk.end_mem_support _)
    exact uPath_subpath_support hT (htop_ab j) hwj (top i0) hi0_on_jw
  · -- `top j ∈ (uPath (top i0) w).support.tail`, impossible since `tDist r0 (top j) ≤ tDist r0 (top i0)`!
    have hj_mem : top j ∈ (uPath hT (top i0) w).support := List.mem_of_mem_tail h_after
    have hd_r0j : tDist hT r0 (top j) = tDist hT r0 (top i0) + tDist hT (top i0) (top j) := by
      have hp_r0j : ((uPath hT r0 (top i0)).append (uPath hT (top i0) (top j))).IsPath := by
        have hfull : ((uPath hT r0 (top i0)).append (uPath hT (top i0) w)).IsPath := by
          rw [← uPath_split hT h1]
          exact uPath_isPath hT r0 w
        apply append_isPath (uPath_isPath hT r0 (top i0)) (uPath_isPath hT (top i0) (top j))
        intro t ht1 ht2
        have ht2' : t ∈ (uPath hT (top i0) w).support :=
          uPath_subpath_support hT (Walk.start_mem_support _) hj_mem t ht2
        rw [Walk.isPath_def, Walk.support_append, List.nodup_append'] at hfull
        rw [support_eq_cons_tail (uPath hT (top i0) w), List.mem_cons] at ht2'
        rcases ht2' with rfl | htl
        · rfl
        · exact (List.disjoint_left.mp hfull.2.2 ht1 htl).elim
      have heq := congrArg Walk.length (eq_uPath_of_isPath hT hp_r0j)
      simpa [tDist, Walk.length_append] using heq.symm
    have h0 : tDist hT (top i0) (top j) = 0 := by omega
    rw [(tDist_eq_zero_iff hT).mp h0]
    exact htop_ab j

/- Cyclic vertex sequence from a simple cycle, and `cycle_tree_mod3`. -/

lemma eq_of_mod_eq_of_lt_add {m a b : ℕ} (hab : a ≤ b) (hlt : b < a + m) (hmod : a % m = b % m) :
    a = b := by
  have hm : 0 < m := by omega
  have h1 := Nat.div_add_mod a m
  have h2 := Nat.div_add_mod b m
  rw [hmod] at h1
  by_cases hdiv : b / m ≤ a / m
  · have hmul : m * (b / m) ≤ m * (a / m) := Nat.mul_le_mul_left m hdiv
    omega
  · have hdiv' : a / m + 1 ≤ b / m := by omega
    have hmul : m * (a / m + 1) ≤ m * (b / m) := Nat.mul_le_mul_left m hdiv'
    have hmul' : m * (a / m) + m ≤ m * (b / m) := by linarith
    omega

structure IsCyclicSeq {V : Type*} (G : SimpleGraph V) (m : ℕ) (c : ℕ → V) : Prop where
  three_le : 3 ≤ m
  per : ∀ i, c (i + m) = c i
  adj : ∀ i, G.Adj (c i) (c (i + 1))
  inj : ∀ {i j}, i < m → j < m → c i = c j → i = j

lemma IsCyclicSeq.add_mul {V : Type*} {G : SimpleGraph V} {m : ℕ} {c : ℕ → V}
    (hc : IsCyclicSeq G m c) (r : ℕ) : ∀ q : ℕ, c (r + m * q) = c r
  | 0 => by simp
  | q + 1 => by
    have heq : r + m * (q + 1) = (r + m * q) + m := by ring
    rw [heq, hc.per, hc.add_mul r q]

lemma IsCyclicSeq.mod_eq {V : Type*} {G : SimpleGraph V} {m : ℕ} {c : ℕ → V}
    (hc : IsCyclicSeq G m c) (i : ℕ) : c (i % m) = c i := by
  have h := hc.add_mul (i % m) (i / m)
  rw [Nat.mod_add_div] at h
  exact h.symm

lemma IsCyclicSeq.eq_iff {V : Type*} {G : SimpleGraph V} {m : ℕ} {c : ℕ → V}
    (hc : IsCyclicSeq G m c) {i j : ℕ} : c i = c j ↔ i % m = j % m := by
  have hm : 0 < m := by have := hc.three_le; omega
  rw [← hc.mod_eq i, ← hc.mod_eq j]
  exact ⟨hc.inj (Nat.mod_lt _ hm) (Nat.mod_lt _ hm), congrArg c⟩

def cArc {V : Type*} {G : SimpleGraph V} {m : ℕ} {c : ℕ → V} (hc : IsCyclicSeq G m c)
    (s : ℕ) : ∀ k : ℕ, G.Walk (c s) (c (s + k))
  | 0 => .nil
  | k + 1 => (cArc hc s k).append (.cons (hc.adj (s + k)) .nil)

@[simp]
lemma cArc_length {V : Type*} {G : SimpleGraph V} {m : ℕ} {c : ℕ → V}
    (hc : IsCyclicSeq G m c) (s k : ℕ) : (cArc hc s k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [cArc, Walk.length_append, ih]

lemma mem_cArc_support {V : Type*} {G : SimpleGraph V} {m : ℕ} {c : ℕ → V}
    (hc : IsCyclicSeq G m c) (s k : ℕ) (v : V) :
    v ∈ (cArc hc s k).support ↔ ∃ t ≤ k, v = c (s + t) := by
  induction k with
  | zero =>
    simp [cArc]
  | succ k ih =>
    dsimp only [cArc]
    rw [Walk.support_append]
    simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_append,
      List.mem_singleton, ih]
    constructor
    · rintro (⟨t, htk, rfl⟩ | rfl)
      · exact ⟨t, by omega, rfl⟩
      · exact ⟨k + 1, le_rfl, rfl⟩
    · rintro ⟨t, htk1, rfl⟩
      by_cases htk : t ≤ k
      · exact Or.inl ⟨t, htk, rfl⟩
      · have hteq : t = k + 1 := by omega
        subst hteq
        exact Or.inr rfl

lemma cArc_isPath {V : Type*} {G : SimpleGraph V} {m : ℕ} {c : ℕ → V}
    (hc : IsCyclicSeq G m c) (s : ℕ) {k : ℕ} (hk : k < m) :
    (cArc hc s k).IsPath := by
  induction k with
  | zero => exact Walk.IsPath.nil
  | succ k ih =>
    dsimp only [cArc]
    apply append_isPath (ih (by omega))
      (Walk.IsPath.cons Walk.IsPath.nil (by simp only [Walk.support_nil, List.mem_singleton]; exact G.ne_of_adj (hc.adj (s + k))))
    intro v hv1 hv2
    rw [mem_cArc_support] at hv1
    rcases hv1 with ⟨t, htk, rfl⟩
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hv2
    rcases hv2 with heq | heq
    · exact heq
    · exfalso
      have heq' : c (s + t) = c (s + (k + 1)) := heq
      have hmod := (hc.eq_iff).mp heq'
      have h_eq := eq_of_mod_eq_of_lt_add (a := s + t) (b := s + (k + 1))
        (by omega) (by omega) hmod
      omega

def mapSubWalk {V : Type*} {G : SimpleGraph V} {H : Finset V}
    {T : SimpleGraph {w : V // w ∈ (H : Set V)}}
    (hTG : ∀ x y, T.Adj x y → G.Adj x.1 y.1) :
    ∀ {a b : {w : V // w ∈ (H : Set V)}}, T.Walk a b → G.Walk a.1 b.1
  | _, _, .nil => .nil
  | _, _, .cons hadj rest => .cons (hTG _ _ hadj) (mapSubWalk hTG rest)

@[simp]
lemma mapSubWalk_length {V : Type*} {G : SimpleGraph V} {H : Finset V}
    {T : SimpleGraph {w : V // w ∈ (H : Set V)}}
    (hTG : ∀ x y, T.Adj x y → G.Adj x.1 y.1)
    {a b : {w : V // w ∈ (H : Set V)}} (p : T.Walk a b) :
    (mapSubWalk hTG p).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih =>
    dsimp only [mapSubWalk]
    rw [Walk.length_cons, Walk.length_cons, ih]

lemma mapSubWalk_support_mem {V : Type*} {G : SimpleGraph V} {H : Finset V}
    {T : SimpleGraph {w : V // w ∈ (H : Set V)}}
    (hTG : ∀ x y, T.Adj x y → G.Adj x.1 y.1)
    {a b : {w : V // w ∈ (H : Set V)}} (p : T.Walk a b) :
    ∀ v ∈ (mapSubWalk hTG p).support,
      ∃ hv : v ∈ (H : Set V), (⟨v, hv⟩ : {w : V // w ∈ (H : Set V)}) ∈ p.support := by
  induction p with
  | @nil u0 =>
    intro v hv
    dsimp only [mapSubWalk] at hv
    simp only [Walk.support_nil, List.mem_singleton] at hv
    subst hv
    exact ⟨u0.2, Walk.start_mem_support _⟩
  | @cons u0 _ _ _ rest ih =>
    intro v hv
    dsimp only [mapSubWalk] at hv
    simp only [Walk.support_cons, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact ⟨u0.2, Walk.start_mem_support _⟩
    · obtain ⟨hvH, hvm⟩ := ih v hv
      exact ⟨hvH, List.mem_cons_of_mem _ hvm⟩

lemma mapSubWalk_isPath {V : Type*} {G : SimpleGraph V} {H : Finset V}
    {T : SimpleGraph {w : V // w ∈ (H : Set V)}}
    (hTG : ∀ x y, T.Adj x y → G.Adj x.1 y.1)
    {a b : {w : V // w ∈ (H : Set V)}} {p : T.Walk a b} (hp : p.IsPath) :
    (mapSubWalk hTG p).IsPath := by
  induction p with
  | nil => exact Walk.IsPath.nil
  | @cons u0 _ _ _ rest ih =>
    have hnd := hp.support_nodup
    simp only [Walk.support_cons, List.nodup_cons] at hnd
    dsimp only [mapSubWalk]
    apply Walk.IsPath.cons (ih hp.of_cons)
    intro hm
    obtain ⟨huH, hum⟩ := mapSubWalk_support_mem hTG rest u0.1 hm
    have heq : (⟨u0.1, huH⟩ : {w : V // w ∈ (H : Set V)}) = u0 := Subtype.ext rfl
    exact hnd.1 (heq ▸ hum)

theorem cycle_tree_mod3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {m : ℕ} (hm5 : 5 ≤ m) (hm3 : m % 3 ≠ 0)
    {c : ℕ → V} (hc : IsCyclicSeq G m c)
    {H : Finset V} (hc_not_H : ∀ i, c i ∉ H)
    {T : SimpleGraph {w : V // w ∈ (H : Set V)}} (hT : T.IsTree)
    (hTG : ∀ x y, T.Adj x y → G.Adj x.1 y.1)
    (u : ℕ → {w : V // w ∈ (H : Set V)})
    (hu_adj : ∀ i, i < m → G.Adj (c i) (u i).1) :
    HasMod3Cycle G := by
  by_contra hno_mod3
  -- Helper: bridge walk `c i - u i -> T -> u j - c j` for `i < m, j < m, i ≠ j`.
  have mkBridge : ∀ (i j : ℕ), i < m → j < m → i ≠ j →
      ∃ b : G.Walk (c i) (c j), b.IsPath ∧ b.length = tDist hT (u i) (u j) + 2 ∧
        ∀ v ∈ b.support, v = c i ∨ v = c j ∨
          ∃ hv : v ∈ (H : Set V),
            (⟨v, hv⟩ : {w : V // w ∈ (H : Set V)}) ∈ (uPath hT (u i) (u j)).support := by
    intro i j hi hj hij
    have hci_ne_cj : c i ≠ c j := fun heq ↦ hij (hc.inj hi hj heq)
    set tWalk := mapSubWalk hTG (uPath hT (u i) (u j))
    have ht_path : tWalk.IsPath := mapSubWalk_isPath hTG (uPath_isPath hT (u i) (u j))
    have hcj_not_t : c j ∉ tWalk.support := by
      intro hm
      obtain ⟨hcH, _⟩ := mapSubWalk_support_mem hTG _ (c j) hm
      exact hc_not_H j hcH
    have hr_path : (tWalk.append (.cons (hu_adj j hj).symm .nil)).IsPath := by
      apply append_isPath ht_path
        (Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj (hu_adj j hj).symm]))
      intro v hv1 hv2
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hv2
      rcases hv2 with rfl | rfl
      · rfl
      · exact (hcj_not_t hv1).elim
    have hci_not_r : c i ∉ (tWalk.append (.cons (hu_adj j hj).symm .nil)).support := by
      intro hm
      rw [Walk.support_append] at hm
      simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_append,
        List.mem_singleton] at hm
      rcases hm with hm1 | heq
      · obtain ⟨hcH, _⟩ := mapSubWalk_support_mem hTG _ (c i) hm1
        exact hc_not_H i hcH
      · exact hci_ne_cj heq
    set b : G.Walk (c i) (c j) :=
      .cons (hu_adj i hi) (tWalk.append (.cons (hu_adj j hj).symm .nil))
    refine ⟨b, Walk.IsPath.cons hr_path hci_not_r, ?_, ?_⟩
    · simp [b, tWalk, tDist, Walk.length_append]
    · intro v hv
      simp only [b, Walk.support_cons, Walk.support_append, Walk.support_nil, List.tail_cons,
        List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | hvt | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (mapSubWalk_support_mem hTG _ v hvt))
      · exact Or.inr (Or.inl rfl)
  -- Single-bridge congruence exclusion for `i < j < m`.
  have single_excl : ∀ (i j : ℕ), i < j → j < m →
      (tDist hT (u i) (u j) + 2 + (j - i)) % 3 ≠ 0 ∧
      (tDist hT (u i) (u j) + 2 + (m + i - j)) % 3 ≠ 0 := by
    intro i j hij hj
    have hi : i < m := by omega
    have hci_ne_cj : c i ≠ c j := fun heq ↦ (Nat.ne_of_lt hij) (hc.inj hi hj heq)
    obtain ⟨b, hb_path, hb_len, hb_supp⟩ := mkBridge i j hi hj (Nat.ne_of_lt hij)
    constructor
    · intro hmod0
      apply hno_mod3
      have hij_eq : i + (j - i) = j := by omega
      set a0 : G.Walk (c i) (c (i + (j - i))) := cArc hc i (j - i)
      have ha0_path : a0.IsPath := cArc_isPath hc i (by omega)
      set a : G.Walk (c i) (c j) := a0.copy rfl (congrArg c hij_eq)
      have ha_path : a.IsPath := (Walk.isPath_copy _ _ _).mpr ha0_path
      apply cycle_of_two_paths_mod3 hci_ne_cj hb_path ha_path
      · intro v hvb hva
        rw [Walk.support_copy, mem_cArc_support] at hva
        rcases hva with ⟨t, _, rfl⟩
        rcases hb_supp (c (i + t)) hvb with h1 | h2 | ⟨hcH, _⟩
        · exact Or.inl h1
        · exact Or.inr h2
        · exact (hc_not_H (i + t) hcH).elim
      · rw [hb_len, Walk.length_copy, cArc_length]
        exact hmod0
    · intro hmod0
      apply hno_mod3
      have hji_eq : c (j + (m + i - j)) = c i := by
        have h1 : j + (m + i - j) = i + m := by omega
        rw [h1, hc.per]
      set a0 : G.Walk (c j) (c (j + (m + i - j))) := cArc hc j (m + i - j)
      have ha0_path : a0.IsPath := cArc_isPath hc j (by omega)
      set a : G.Walk (c i) (c j) := (a0.copy rfl hji_eq).reverse
      have ha_path : a.IsPath := ((Walk.isPath_copy _ _ _).mpr ha0_path).reverse
      apply cycle_of_two_paths_mod3 hci_ne_cj hb_path ha_path
      · intro v hvb hva
        rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy, mem_cArc_support] at hva
        rcases hva with ⟨t, _, rfl⟩
        rcases hb_supp (c (j + t)) hvb with h1 | h2 | ⟨hcH, _⟩
        · exact Or.inl h1
        · exact Or.inr h2
        · exact (hc_not_H (j + t) hcH).elim
      · rw [hb_len, Walk.length_reverse, Walk.length_copy, cArc_length]
        exact hmod0
  -- Split into `m % 3 = 1` (`m ≥ 7`) and `m % 3 = 2` (`m ≥ 5`).
  have hm_cases : m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hm_cases with hm1 | hm2
  · -- Case `m % 3 = 1`: `m ≥ 7`, 4-point tree contradiction on `{0, 1, 2, 4, 5}`!
    have hm7 : 7 ≤ m := by omega
    have hd01 : tDist hT (u 0) (u 1) % 3 = 2 := by
      have h := single_excl 0 1 (by omega) (by omega); omega
    have hd12 : tDist hT (u 1) (u 2) % 3 = 2 := by
      have h := single_excl 1 2 (by omega) (by omega); omega
    have hd45 : tDist hT (u 4) (u 5) % 3 = 2 := by
      have h := single_excl 4 5 (by omega) (by omega); omega
    have hd04 : tDist hT (u 0) (u 4) % 3 = 2 := by
      have h := single_excl 0 4 (by omega) (by omega); omega
    have hd15 : tDist hT (u 1) (u 5) % 3 = 2 := by
      have h := single_excl 1 5 (by omega) (by omega); omega
    have hd14 : tDist hT (u 1) (u 4) % 3 = 2 := by
      have h := single_excl 1 4 (by omega) (by omega); omega
    have hd25 : tDist hT (u 2) (u 5) % 3 = 2 := by
      have h := single_excl 2 5 (by omega) (by omega); omega
    have hd02 : tDist hT (u 0) (u 2) % 3 ≠ 2 := by
      have h := (single_excl 0 2 (by omega) (by omega)).1; omega
    have hd24 : tDist hT (u 2) (u 4) % 3 ≠ 2 := by
      have h := (single_excl 2 4 (by omega) (by omega)).1; omega
    have hd05 : tDist hT (u 0) (u 5) % 3 ≠ 2 := by
      have h := (single_excl 0 5 (by omega) (by omega)).2; omega
    have heq24 : tDist hT (u 2) (u 4) % 3 = tDist hT (u 0) (u 2) % 3 := by
      have fp1 := tree_four_point hT (u 0) (u 1) (u 2) (u 4); omega
    have heq05 : tDist hT (u 0) (u 5) % 3 = tDist hT (u 0) (u 2) % 3 := by
      have fp2 := tree_four_point hT (u 0) (u 1) (u 2) (u 5); omega
    have fp3 := tree_four_point hT (u 0) (u 2) (u 4) (u 5)
    omega
  · -- Case `m % 3 = 2`: `m ≥ 5`, 5 diagonals on `{0, 1, 2, 3, 4}` + `tree_helly`!
    have hd01 : tDist hT (u 0) (u 1) % 3 ≠ 0 := by
      have h := (single_excl 0 1 (by omega) (by omega)).1; omega
    have hd12 : tDist hT (u 1) (u 2) % 3 ≠ 0 := by
      have h := (single_excl 1 2 (by omega) (by omega)).1; omega
    have hd02 : tDist hT (u 0) (u 2) % 3 = 0 := by
      have h := single_excl 0 2 (by omega) (by omega); omega
    have hd13 : tDist hT (u 1) (u 3) % 3 = 0 := by
      have h := single_excl 1 3 (by omega) (by omega); omega
    have hd24 : tDist hT (u 2) (u 4) % 3 = 0 := by
      have h := single_excl 2 4 (by omega) (by omega); omega
    have hd03 : tDist hT (u 0) (u 3) % 3 = 0 := by
      have h := single_excl 0 3 (by omega) (by omega); omega
    have hd14 : tDist hT (u 1) (u 4) % 3 = 0 := by
      have h := single_excl 1 4 (by omega) (by omega); omega
    -- Shape A: two non-overlapping bridges with unit C-edges `(j1, j2)` and `(i1, i2)`.
    have inter_short : ∀ (i1 j1 i2 j2 : ℕ),
        i1 < m → j1 < m → i2 < m → j2 < m →
        i1 ≠ j1 → i1 ≠ i2 → i1 ≠ j2 → j1 ≠ i2 → j1 ≠ j2 → i2 ≠ j2 →
        G.Adj (c j1) (c j2) → G.Adj (c i1) (c i2) →
        tDist hT (u i1) (u j1) % 3 = 0 → tDist hT (u i2) (u j2) % 3 = 0 →
        ∃ w, w ∈ (uPath hT (u i1) (u j1)).support ∧ w ∈ (uPath hT (u i2) (u j2)).support := by
      intro i1 j1 i2 j2 hi1 hj1 hi2 hj2 h1 h2 h3 h4 h5 h6 hadj_j hadj_i hd1 hd2
      by_contra hno_w
      push Not at hno_w
      apply hno_mod3
      obtain ⟨b1, hb1_path, hb1_len, hb1_supp⟩ := mkBridge i1 j1 hi1 hj1 h1
      obtain ⟨b2, hb2_path, hb2_len, hb2_supp⟩ := mkBridge i2 j2 hi2 hj2 h6
      have hcj2_not_b1 : c j2 ∉ b1.support := by
        intro hm
        rcases hb1_supp (c j2) hm with heq | heq | ⟨hcH, _⟩
        · exact h3 (hc.inj hi1 hj2 heq.symm)
        · exact h5 (hc.inj hj1 hj2 heq.symm)
        · exact hc_not_H j2 hcH
      have hci1_not_b2 : c i1 ∉ b2.support := by
        intro hm
        rcases hb2_supp (c i1) hm with heq | heq | ⟨hcH, _⟩
        · exact h2 (hc.inj hi1 hi2 heq)
        · exact h3 (hc.inj hi1 hj2 heq)
        · exact hc_not_H i1 hcH
      set P : G.Walk (c i1) (c j2) := b1.append (.cons hadj_j .nil)
      set Q : G.Walk (c i1) (c j2) := .cons hadj_i b2
      have hP_path : P.IsPath := by
        apply append_isPath hb1_path
          (Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hadj_j]))
        intro v hv1 hv2
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hv2
        rcases hv2 with rfl | rfl
        · rfl
        · exact (hcj2_not_b1 hv1).elim
      have hQ_path : Q.IsPath := Walk.IsPath.cons hb2_path hci1_not_b2
      have hci1_ne_cj2 : c i1 ≠ c j2 := fun heq ↦ h3 (hc.inj hi1 hj2 heq)
      apply cycle_of_two_paths_mod3 hci1_ne_cj2 hP_path hQ_path
      · intro v hvP hvQ
        simp only [P, Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons,
          List.mem_append, List.mem_singleton] at hvP
        simp only [Q, Walk.support_cons, List.mem_cons] at hvQ
        rcases hvP with hvb1 | rfl
        · rcases hvQ with rfl | hvb2
          · exact Or.inl rfl
          · rcases hb1_supp v hvb1 with rfl | rfl | ⟨hvH1, hvm1⟩
            · exact Or.inl rfl
            · rcases hb2_supp (c j1) hvb2 with heq | heq | ⟨hcH, _⟩
              · exact (h4 (hc.inj hj1 hi2 heq)).elim
              · exact (h5 (hc.inj hj1 hj2 heq)).elim
              · exact (hc_not_H j1 hcH).elim
            · rcases hb2_supp v hvb2 with rfl | rfl | ⟨hvH2, hvm2⟩
              · exact (hc_not_H i2 hvH1).elim
              · exact Or.inr rfl
              · have heq_sub : (⟨v, hvH2⟩ : {w : V // w ∈ (H : Set V)}) = ⟨v, hvH1⟩ :=
                  Subtype.ext rfl
                exact (hno_w ⟨v, hvH1⟩ hvm1 (heq_sub ▸ hvm2)).elim
        · exact Or.inr rfl
      · simp only [P, Q, Walk.length_append, Walk.length_cons, Walk.length_nil, hb1_len, hb2_len]
        omega
    -- Shape B: bridges `(0, j1)` and `(i2, 4)` with `j1, i2 ∈ {1, 2, 3}`, `j1 ≠ i2`, `G.Adj (c j1) (c i2)`,
    -- closed by the long arc `c 4 -> ... -> c m = c 0` of length `m - 4`.
    have inter_long : ∀ (j1 i2 : ℕ),
        1 ≤ j1 → j1 ≤ 3 → 1 ≤ i2 → i2 ≤ 3 → j1 ≠ i2 →
        G.Adj (c j1) (c i2) →
        tDist hT (u 0) (u j1) % 3 = 0 → tDist hT (u i2) (u 4) % 3 = 0 →
        ∃ w, w ∈ (uPath hT (u 0) (u j1)).support ∧ w ∈ (uPath hT (u i2) (u 4)).support := by
      intro j1 i2 hj1_lo hj1_hi hi2_lo hi2_hi hj1_ne_i2 hadj_mid hd1 hd2
      by_contra hno_w
      push Not at hno_w
      apply hno_mod3
      obtain ⟨b1, hb1_path, hb1_len, hb1_supp⟩ := mkBridge 0 j1 (by omega) (by omega) (by omega)
      obtain ⟨b2, hb2_path, hb2_len, hb2_supp⟩ := mkBridge i2 4 (by omega) (by omega) (by omega)
      have hci2_not_b1 : c i2 ∉ b1.support := by
        intro hm
        rcases hb1_supp (c i2) hm with heq | heq | ⟨hcH, _⟩
        · have := hc.inj (by omega) (by omega) heq; omega
        · exact hj1_ne_i2.symm (hc.inj (by omega) (by omega) heq)
        · exact hc_not_H i2 hcH
      have hb1_mid_path : (b1.append (.cons hadj_mid .nil)).IsPath := by
        apply append_isPath hb1_path
          (Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hadj_mid]))
        intro v hv1 hv2
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hv2
        rcases hv2 with rfl | rfl
        · rfl
        · exact (hci2_not_b1 hv1).elim
      set P : G.Walk (c 0) (c 4) := (b1.append (.cons hadj_mid .nil)).append b2
      have hP_path : P.IsPath := by
        apply append_isPath hb1_mid_path hb2_path
        intro v hv1 hv2
        rw [Walk.support_append] at hv1
        simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_append,
          List.mem_singleton] at hv1
        rcases hv1 with hvb1 | rfl
        · exfalso
          rcases hb1_supp v hvb1 with rfl | rfl | ⟨hvH1, hvm1⟩
          · rcases hb2_supp (c 0) hv2 with heq | heq | ⟨hcH, _⟩
            · have := hc.inj (by omega) (by omega) heq; omega
            · have := hc.inj (by omega) (by omega) heq; omega
            · exact hc_not_H 0 hcH
          · rcases hb2_supp (c j1) hv2 with heq | heq | ⟨hcH, _⟩
            · exact hj1_ne_i2 (hc.inj (by omega) (by omega) heq)
            · have := hc.inj (by omega) (by omega) heq; omega
            · exact hc_not_H j1 hcH
          · rcases hb2_supp v hv2 with rfl | rfl | ⟨hvH2, hvm2⟩
            · exact hc_not_H i2 hvH1
            · exact hc_not_H 4 hvH1
            · have heq_sub : (⟨v, hvH2⟩ : {w : V // w ∈ (H : Set V)}) = ⟨v, hvH1⟩ :=
                Subtype.ext rfl
              exact hno_w ⟨v, hvH1⟩ hvm1 (heq_sub ▸ hvm2)
        · rfl
      have h4m_eq : c (4 + (m - 4)) = c 0 := by
        have h1 : 4 + (m - 4) = 0 + m := by omega
        rw [h1, hc.per]
      set a0 : G.Walk (c 4) (c (4 + (m - 4))) := cArc hc 4 (m - 4)
      have ha0_path : a0.IsPath := cArc_isPath hc 4 (by omega)
      set Q : G.Walk (c 0) (c 4) := (a0.copy rfl h4m_eq).reverse
      have hQ_path : Q.IsPath := ((Walk.isPath_copy _ _ _).mpr ha0_path).reverse
      have hc0_ne_c4 : c 0 ≠ c 4 := fun heq ↦ by
        have := hc.inj (by omega) (by omega) heq; omega
      apply cycle_of_two_paths_mod3 hc0_ne_c4 hP_path hQ_path
      · intro v hvP hvQ
        rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy, mem_cArc_support] at hvQ
        rcases hvQ with ⟨t, htm4, rfl⟩
        by_cases ht0 : t = 0
        · subst ht0; exact Or.inr rfl
        · by_cases htm : t = m - 4
          · subst htm; exact Or.inl h4m_eq
          · exfalso
            have h4t_lt : 4 + t < m := by omega
            simp only [P, Walk.support_append, Walk.support_cons, Walk.support_nil, List.tail_cons,
              List.mem_append, List.mem_singleton] at hvP
            rcases hvP with (hvb1 | heq_i2) | hvb2
            · rcases hb1_supp (c (4 + t)) hvb1 with heq | heq | ⟨hcH, _⟩
              · have := hc.inj h4t_lt (by omega) heq; omega
              · have := hc.inj h4t_lt (by omega) heq; omega
              · exact hc_not_H (4 + t) hcH
            · have := hc.inj h4t_lt (by omega) heq_i2; omega
            · rcases hb2_supp (c (4 + t)) (List.mem_of_mem_tail hvb2) with heq | heq | ⟨hcH, _⟩
              · have := hc.inj h4t_lt (by omega) heq; omega
              · have := hc.inj h4t_lt (by omega) heq; omega
              · exact hc_not_H (4 + t) hcH
      · simp only [P, Q, a0, Walk.length_append, Walk.length_cons, Walk.length_nil,
          Walk.length_reverse, Walk.length_copy, cArc_length, hb1_len, hb2_len]
        omega
    -- Apply `tree_helly` to the 5 diagonal paths `(0,2), (1,3), (2,4), (0,3), (1,4)`.
    let aF : Fin 5 → {w : V // w ∈ (H : Set V)} := ![u 0, u 1, u 2, u 0, u 1]
    let bF : Fin 5 → {w : V // w ∈ (H : Set V)} := ![u 2, u 3, u 4, u 3, u 4]
    have hcomm_supp : ∀ x y, ∀ w,
        w ∈ (uPath hT x y).support ↔ w ∈ (uPath hT y x).support := by
      intro x y w
      rw [← uPath_reverse hT x y, Walk.support_reverse, List.mem_reverse]
    have hinter5 : ∀ p q : Fin 5, ∃ w,
        w ∈ (uPath hT (aF p) (bF p)).support ∧ w ∈ (uPath hT (aF q) (bF q)).support := by
      have symm_pair : ∀ {x1 y1 x2 y2},
          (∃ w, w ∈ (uPath hT x1 y1).support ∧ w ∈ (uPath hT x2 y2).support) →
          ∃ w, w ∈ (uPath hT x2 y2).support ∧ w ∈ (uPath hT x1 y1).support :=
        fun ⟨w, h1, h2⟩ ↦ ⟨w, h2, h1⟩
      have p01 := inter_short 0 2 1 3 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (hc.adj 2) (hc.adj 0) hd02 hd13
      have p12 := inter_short 1 3 2 4 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (hc.adj 3) (hc.adj 1) hd13 hd24
      have p34 := inter_short 0 3 1 4 (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (hc.adj 3) (hc.adj 0) hd03 hd14
      have p04 := inter_long 2 1 (by omega) (by omega) (by omega) (by omega) (by omega)
        (hc.adj 1).symm hd02 hd14
      have p32 := inter_long 3 2 (by omega) (by omega) (by omega) (by omega) (by omega)
        (hc.adj 2).symm hd03 hd24
      intro p q
      fin_cases p <;> fin_cases q <;> dsimp only [aF, bF, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_fin_one]
      -- Diagonal `(p = q)` and endpoint-sharing pairs, plus the 5 non-incident pairs:
      · exact ⟨u 0, Walk.start_mem_support _, Walk.start_mem_support _⟩
      · exact p01
      · exact ⟨u 2, Walk.end_mem_support _, Walk.start_mem_support _⟩
      · exact ⟨u 0, Walk.start_mem_support _, Walk.start_mem_support _⟩
      · exact p04
      · exact symm_pair p01
      · exact ⟨u 1, Walk.start_mem_support _, Walk.start_mem_support _⟩
      · exact p12
      · exact ⟨u 3, Walk.end_mem_support _, Walk.end_mem_support _⟩
      · exact ⟨u 1, Walk.start_mem_support _, Walk.start_mem_support _⟩
      · exact ⟨u 2, Walk.start_mem_support _, Walk.end_mem_support _⟩
      · exact symm_pair p12
      · exact ⟨u 2, Walk.start_mem_support _, Walk.start_mem_support _⟩
      · exact symm_pair p32
      · exact ⟨u 4, Walk.end_mem_support _, Walk.end_mem_support _⟩
      · exact ⟨u 0, Walk.start_mem_support _, Walk.start_mem_support _⟩
      · exact ⟨u 3, Walk.end_mem_support _, Walk.end_mem_support _⟩
      · exact p32
      · exact ⟨u 0, Walk.start_mem_support _, Walk.start_mem_support _⟩
      · exact p34
      · exact symm_pair p04
      · exact ⟨u 1, Walk.start_mem_support _, Walk.start_mem_support _⟩
      · exact ⟨u 4, Walk.end_mem_support _, Walk.end_mem_support _⟩
      · exact symm_pair p34
      · exact ⟨u 1, Walk.start_mem_support _, Walk.start_mem_support _⟩
    obtain ⟨v0, hv0⟩ := tree_helly hT (u 0) (by omega) aF bF hinter5
    have hm02 : v0 ∈ (uPath hT (u 0) (u 2)).support := hv0 0
    have hm13 : v0 ∈ (uPath hT (u 1) (u 3)).support := hv0 1
    have hm24 : v0 ∈ (uPath hT (u 2) (u 4)).support := hv0 2
    have hm03 : v0 ∈ (uPath hT (u 0) (u 3)).support := hv0 3
    have hm14 : v0 ∈ (uPath hT (u 1) (u 4)).support := hv0 4
    have hs02 := tDist_split hT hm02
    have hs13 := tDist_split hT hm13
    have hs24 := tDist_split hT hm24
    have hs03 := tDist_split hT hm03
    have hs14 := tDist_split hT hm14
    rw [tDist_comm hT (u 0) v0] at hs02 hs03
    rw [tDist_comm hT (u 1) v0] at hs13 hs14
    rw [tDist_comm hT (u 2) v0] at hs24
    rcases uPath_support_triangle hT (u 0) (u 1) (u 2) hm02 with hm01 | hm12
    · have hs01 := tDist_split hT hm01
      rw [tDist_comm hT (u 0) v0] at hs01
      omega
    · have hs12 := tDist_split hT hm12
      rw [tDist_comm hT (u 1) v0] at hs12
      omega

end DeanThreeProof
