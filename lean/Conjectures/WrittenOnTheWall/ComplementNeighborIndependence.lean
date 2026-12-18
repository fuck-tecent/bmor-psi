import Mathlib
open SimpleGraph

namespace WallLocal

variable {V : Type} {G : SimpleGraph V}

private theorem lower [Fintype V] (v : V) (J : Finset V) (had : ∀ x ∈ J, G.Adj v x)
    (hi : ∀ x ∈ J, ∀ y ∈ J, ¬ G.Adj x y) :
    J.card ≤ (G.induce (G.neighborSet v)).indepNum := by
  classical
  let T : Finset (G.neighborSet v) := J.subtype (fun x => x ∈ G.neighborSet v)
  have ind : (G.induce (G.neighborSet v)).IsIndepSet (T : Set (G.neighborSet v)) := by
    intro x hx y hy _
    exact hi x.val (Finset.mem_subtype.mp hx) y.val (Finset.mem_subtype.mp hy)
  have he : T.card = J.card := by
    unfold T
    rw [Finset.card_subtype, Finset.filter_true_of_mem (fun x hx => show x ∈ G.neighborSet v from had x hx)]
  rw [← he]
  exact ind.card_le_indepNum

private theorem swap [Fintype V] (I : Finset V) (R : V → V → Prop) [DecidableRel R] :
    (∑ v : V, (I.filter (R v)).card) =
    ∑ w ∈ I, (Finset.univ.filter (fun v => R v w)).card := by
  calc
    _ = ∑ v : V, ∑ w ∈ I, if R v w then 1 else 0 := by
      simp only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]

private theorem predStep (hg : G.Connected) (r v : V) (ne : v ≠ r) :
    ∃ y, G.Adj v y ∧ G.dist r y + 1 = G.dist r v := by
  obtain ⟨p, hp⟩ := hg.exists_walk_length_eq_dist v r
  cases p with
  | nil => exact (ne rfl).elim
  | @cons _ y _ h p =>
    refine ⟨y, h, ?_⟩
    have h1 := SimpleGraph.dist_le p
    have h2 := hg.dist_triangle (u := v) (v := y) (w := r)
    rw [SimpleGraph.dist_eq_one_iff_adj.mpr h] at h2
    rw [SimpleGraph.Walk.length_cons] at hp
    rw [dist_comm (u := r) (v := y), dist_comm (u := r) (v := v)]
    omega

private theorem finishBound (a n u q H : ℝ)
    (hn : 0 < n) (hu : 1 ≤ u) (hq : 0 ≤ q) (hs : u + q = n)
    (h₁ : n + a ≤ H + 1) (h₂ : a * (q + 1) ≤ H + 1) :
    a - 1 < 1 + u * (H / n - 1) := by
  have goal : n * (a - 2) < u * (H - n) := by
    by_cases ht : q * (a - 1) < n
    · nlinarith [mul_le_mul_of_nonneg_left h₁ (show 0 ≤ u by linarith),
        congrArg (fun x => x * a) hs]
    · have hqp : 0 < q := by
        by_contra! hq'
        have h := le_antisymm hq' hq
        rw [h, zero_mul] at ht
        exact ht hn
      have hx : 0 ≤ (u - 1) * (q * (a - 1) - u) :=
        mul_nonneg (by linarith) (by linarith)
      rw [← hs]
      linarith [mul_le_mul_of_nonneg_left h₂ (show 0 ≤ u by linarith)]
  field_simp
  linarith

end WallLocal


theorem Conjectures.WrittenOnTheWall.ComplementNeighborIndependence : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 
      let h := fun v : V => (G.induce (G.neighborSet v)).indepNum
      let m := (∑ v : V, (h v : ℝ)) / (Fintype.card V : ℝ)
      let S := Finset.univ.filter (fun v => G.degree v = G.minDegree)
      let U := Finset.univ.filter (fun w => ∃ v ∈ S, v ≠ w ∧ ¬ G.Adj v w)
      (G.indepNum : ℤ) ≤ ⌈1 + (U.card : ℝ)*(m-1)⌉) := by
  intro V instV eqV G adj hG
  classical
  intro h m S U
  obtain ⟨I, HI⟩ := G.maximumIndepSet_exists
  have hcard := G.maximumIndepSet_card_eq_indepNum I HI
  have hi (x : V) (hx : x ∈ I) (y : V) (hy : y ∈ I) : ¬ G.Adj x y :=
    fun hxy => HI.isIndepSet hx hy hxy.ne hxy
  rw [← hcard, Int.le_ceil_iff, Int.cast_natCast]
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have hu : U = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨v, _, hne, _⟩ := (Finset.mem_filter.mp hw).2
      exact hne (Subsingleton.elim _ _)
    have ha : (I.card : ℝ) ≤ 1 := by
      exact_mod_cast (Finset.card_le_one_iff.mpr (fun _ _ => Subsingleton.elim _ _) :
        I.card ≤ 1)
    rw [hu, Finset.card_empty, Nat.cast_zero, zero_mul]
    linarith
  have pos (v : V) : 1 ≤ h v := by
    obtain ⟨x, hx⟩ := (G.degree_pos_iff_exists_adj v).mp
      (hG.preconnected.degree_pos_of_nontrivial v)
    have hx' := WallLocal.lower (G := G) v {x} (by simpa using hx) (by simp)
    simpa using hx'
  let H := ∑ v : V, h v
  let n := Fintype.card V
  have hn : 0 < (n : ℝ) := by exact_mod_cast Fintype.card_pos
  have hm : m = (H : ℝ) / n := by simp [m, H, n]
  rw [hm]
  by_cases ha : I.card ≤ 1
  · have hh : n ≤ H := by
      simpa [n, H] using (Finset.sum_le_sum (s := Finset.univ)
        (f := fun _ : V => 1) (g := h) (fun x _ => pos x))
    have hf : 0 ≤ (H : ℝ) / n - 1 :=
      sub_nonneg.mpr ((le_div_iff₀ hn).mpr (by rw [one_mul]; exact_mod_cast hh))
    have ha' : (I.card : ℝ) ≤ 1 := by exact_mod_cast ha
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) U.card) hf]
  obtain ⟨r, hr, hmin⟩ := I.exists_min_image (fun v => G.degree v) (Finset.card_pos.mp (by omega))
  let R := fun v w : V => G.Adj v w ∧ G.dist r v < G.dist r w
  have first : n + I.card ≤ H + 1 := by
    have localBound (v : V) : (I.filter (R v)).card + 1 ≤ h v := by
      by_cases hv : v = r
      · subst v
        have he : I.filter (R r) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro w hw
          have hw' := Finset.mem_filter.mp hw
          exact hi r hr w hw'.1 hw'.2.1
        rw [he, Finset.card_empty, zero_add]
        exact pos r
      obtain ⟨y, hy, hd⟩ := WallLocal.predStep hG r v hv
      let J := I.filter (R v)
      have hyJ : y ∉ J := by
        intro hmem
        have hlt : G.dist r v < G.dist r y := (Finset.mem_filter.mp hmem).2.2
        omega
      have sep (x : V) (hx : x ∈ J) : ¬ G.Adj y x := by
        intro hyx
        have he := hG.dist_triangle (u := r) (v := y) (w := x)
        rw [dist_eq_one_iff_adj.mpr hyx] at he
        have hlt : G.dist r v < G.dist r x := (Finset.mem_filter.mp hx).2.2
        omega
      change J.card + 1 ≤ h v
      rw [← Finset.card_insert_of_notMem hyJ]
      apply WallLocal.lower (G := G) v
      · intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hy
        · exact (Finset.mem_filter.mp hx).2.1
      · intro x hx z hz
        rcases Finset.mem_insert.mp hx with ex | hxJ
        · subst x
          rcases Finset.mem_insert.mp hz with ez | hzJ
          · subst z
            exact G.loopless.irrefl _
          · exact sep _ hzJ
        · rcases Finset.mem_insert.mp hz with ez | hzJ
          · subst z
            exact fun he => sep _ hxJ he.symm
          · exact hi _ (Finset.mem_filter.mp hxJ).1 _ (Finset.mem_filter.mp hzJ).1
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => localBound x)
    rw [Finset.sum_add_distrib, WallLocal.swap I R] at hs
    have hc : I.card ≤ (∑ w ∈ I, (Finset.univ.filter (fun v => R v w)).card) + 1 := by
      have hh (w : V) (hw : w ∈ I) :
          1 ≤ (Finset.univ.filter (fun v => R v w)).card + if w = r then 1 else 0 := by
        by_cases hwn : w = r
        · simp [hwn]
        rw [ite_eq_right hwn, add_zero]
        obtain ⟨y, hy, hd⟩ := WallLocal.predStep hG r w hwn
        exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr
          ⟨Finset.mem_univ y, hy.symm, by omega⟩⟩
      simpa [Finset.sum_add_distrib, hr] using Finset.sum_le_sum hh
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hs
    unfold H n
    omega
  let q := (Uᶜ).card
  have subset (v : V) (hv : G.degree v = G.minDegree) :
      Uᶜ ⊆ insert v (G.neighborFinset v) := by
    intro x hx
    rw [Finset.mem_insert, mem_neighborFinset]
    by_cases he : x = v
    · exact Or.inl he
    right
    by_contra hno
    exact (Finset.mem_compl.mp hx) (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, Ne.symm he, hno⟩)
  have small : q ≤ G.minDegree + 1 := by
    obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    have hle := (Finset.card_le_card (subset v hv.symm)).trans (Finset.card_insert_le _ _)
    rwa [card_neighborFinset_eq_degree, ← hv] at hle
  have other (v : V) (hv : v ∈ I) (hne : v ≠ r) : q ≤ G.degree v := by
    by_contra! hlow
    have hrmin := hmin v hv
    have hm1 := G.minDegree_le_degree r
    have hm2 := G.minDegree_le_degree v
    have hvU : v ∈ U := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩,
        Ne.symm hne, hi _ hr _ hv⟩
    have hsub : Uᶜ ⊆ G.neighborFinset v := by
      intro x hx
      rcases Finset.mem_insert.mp (subset v (by omega) hx) with rfl | hx'
      · exact ((Finset.mem_compl.mp hx) hvU).elim
      exact hx'
    have hle := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree] at hle
    exact hlow.not_ge hle
  have second : I.card * (q + 1) ≤ H + 1 := by
    have hl (v : V) : (I.filter (G.Adj v)).card + (if v ∈ I then 1 else 0) ≤ h v := by
      by_cases hv : v ∈ I
      · have he : I.filter (G.Adj v) = ∅ := by
          apply Finset.eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨qx, ex⟩ := Finset.mem_filter.mp hx
          exact hi _ hv _ qx ex
        rw [he, Finset.card_empty, ite_eq_left hv, zero_add]
        exact pos v
      rw [ite_eq_right hv, add_zero]
      exact WallLocal.lower (G := G) v _ (fun _ hx => (Finset.mem_filter.mp hx).2)
        (fun _ hx _ hy => hi _ (Finset.mem_filter.mp hx).1 _ (Finset.mem_filter.mp hy).1)
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hl v)
    rw [Finset.sum_add_distrib, WallLocal.swap I G.Adj] at hsum
    have hrow (w : V) : (Finset.univ.filter (fun v => G.Adj v w)).card = G.degree w := by
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
      congr 1
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact G.adj_comm x w
    simp only [hrow] at hsum
    have hone : (∑ v : V, if v ∈ I then 1 else 0) = I.card := by
      rw [← Finset.sum_filter]
      simp
    rw [hone] at hsum
    have hest (v : V) (hv : v ∈ I) : q ≤ G.degree v + (if v = r then 1 else 0) := by
      split
      · have := G.minDegree_le_degree v
        omega
      · exact other v hv (by assumption)
    have hs : I.card * q ≤ (∑ v ∈ I, G.degree v) + 1 := by
      simpa [Finset.sum_add_distrib, hr] using Finset.sum_le_sum hest
    rw [Nat.mul_add, Nat.mul_one]
    unfold H
    omega
  have he : U.card + q = n := by
    dsimp [q, n]
    rw [Finset.card_compl]
    have := Finset.card_le_univ U
    omega
  have hu : 1 ≤ U.card := by
    obtain ⟨x, hx, hx'⟩ := Finset.exists_mem_ne (not_le.mp ha) r
    have h1 := other _ hx hx'
    have h2 := G.degree_lt_card_verts x
    unfold n at he
    omega
  exact WallLocal.finishBound I.card n U.card q H hn (by exact_mod_cast hu)
    (Nat.cast_nonneg _) (by exact_mod_cast he) (by exact_mod_cast first) (by exact_mod_cast second)
