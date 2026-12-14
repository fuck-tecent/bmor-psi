import Mathlib

section
namespace ProofMesh.Node_p1011_rat_above_half_to_real
theorem goal : (∀ (P : ℝ → Prop), (∃ q : ℚ, (1 / 2 : ℚ) < q ∧ P (q : ℝ)) → (∃ c : ℝ, 1 / 2 < c ∧ P c)) :=
  by
    intro P h
    obtain ⟨q, hq, hP⟩ := h
    have h1 : ((1 : ℚ) / 2 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    simp only [Rat.cast_div, Rat.cast_one] at h1
    exact ⟨(q : ℝ), h1, hP⟩
end ProofMesh.Node_p1011_rat_above_half_to_real
end

section
namespace ProofMesh.Node_p1011_colorable_induce_add_two
theorem goal : (
  ∀ {V : Type} (G : SimpleGraph V) (S : Set V) (k : ℕ),
    (G.induce S).Colorable k →
    (∃ c : V → Fin 2, ∀ u v : V, u ∉ S → v ∉ S → G.Adj u v → c u ≠ c v) →
    G.Colorable (k + 2)
) :=
  by
    classical
    intro V G S k hS hCompl
    obtain ⟨cS⟩ := hS
    obtain ⟨c, hc⟩ := hCompl
    let f (v : V) : Fin k ⊕ Fin 2 :=
      if hv : v ∈ S then Sum.inl (cS ⟨v, hv⟩) else Sum.inr (c v)
    have hf : ∀ {u v : V}, G.Adj u v → f u ≠ f v := by
      intro u v huv
      by_cases hu : u ∈ S <;> by_cases hv : v ∈ S
      · have hadj : (G.induce S).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv
        simpa [f, hu, hv] using cS.valid hadj
      · simp [f, hu, hv]
      · simp [f, hu, hv]
      · simpa [f, hu, hv] using hc u v hu hv huv
    exact ⟨SimpleGraph.Coloring.mk (fun v => finSumFinEquiv (f v))
      (fun h e => hf h (finSumFinEquiv.injective e))⟩
end ProofMesh.Node_p1011_colorable_induce_add_two
end

section
namespace ProofMesh.Node_p1011_critical_min_degree_fin_reduction
private abbrev proofMeshFrozenType : Prop :=
  (
    ∀ (V : Type) [Fintype V] (H : SimpleGraph V) (k : ℕ),
      H.CliqueFree 3 → ¬ H.Colorable k →
      ∃ (m : ℕ) (G : SimpleGraph (Fin m)),
        m ≤ Fintype.card V ∧
        G.CliqueFree 3 ∧
        ¬ G.Colorable k ∧
        ∀ v : Fin m, k ≤ (G.neighborSet v).ncard
  )
section ProofMeshHelpers
private lemma cliqueFree_comap_of_injective {α β : Type} {G : SimpleGraph β} {f : α → β}
    (hf : Function.Injective f) (hcf : G.CliqueFree 3) :
    (G.comap f).CliqueFree 3 := by
  intro t ht
  have ht' : G.IsNClique 3 (t.map ⟨f, hf⟩) := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_map] at hx hy
      rcases hx with ⟨a, ha, rfl⟩
      rcases hy with ⟨b, hb, rfl⟩
      have hab : a ≠ b := fun h => hxy (congrArg f h)
      exact ht.1 ha hb hab
    · rw [Finset.card_map]
      exact ht.2
  exact hcf _ ht'

private lemma not_colorable_comap_equiv {α β : Type} {G : SimpleGraph β} (e : α ≃ β) {k : ℕ}
    (h : ¬ G.Colorable k) : ¬ (G.comap e).Colorable k := by
  intro hc
  rcases hc with ⟨c⟩
  apply h
  refine ⟨SimpleGraph.Coloring.mk (fun b => c (e.symm b)) ?_⟩
  intro x y hxy
  apply c.valid
  show G.Adj (e (e.symm x)) (e (e.symm y))
  simpa using hxy

private lemma critical_fin_aux (k : ℕ) :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      G.CliqueFree 3 → ¬ G.Colorable k →
      ∃ (m : ℕ) (G' : SimpleGraph (Fin m)),
        m ≤ n ∧ G'.CliqueFree 3 ∧ ¬ G'.Colorable k ∧
        ∀ v : Fin m, k ≤ (G'.neighborSet v).ncard := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro G htf hncol
    classical
    by_cases hdeg : ∀ v : Fin n, k ≤ (G.neighborSet v).ncard
    · exact ⟨n, G, le_rfl, htf, hncol, hdeg⟩
    · push Not at hdeg
      rcases hdeg with ⟨v₀, hv₀⟩
      let S := {x : Fin n // x ≠ v₀}
      have hcard_S : Fintype.card S = n - 1 := by
        rw [Fintype.card_subtype_compl, Fintype.card_fin]
        have h1 : Fintype.card {x : Fin n // x = v₀} = 1 := Fintype.card_unique
        omega
      have hn_pos : 0 < n := Fin.pos v₀
      have hS_lt : Fintype.card S < n := by omega
      let eS : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
      let emb : Fin (Fintype.card S) → Fin n := fun i => (eS i).val
      have hemb_inj : Function.Injective emb := Subtype.val_injective.comp eS.injective
      let G₁ : SimpleGraph (Fin (Fintype.card S)) := G.comap emb
      have htf₁ : G₁.CliqueFree 3 := cliqueFree_comap_of_injective hemb_inj htf
      have hncol₁ : ¬ G₁.Colorable k := by
        intro hcol₁
        rcases hcol₁ with ⟨c⟩
        let cS : S → Fin k := fun x => c (eS.symm x)
        let N : Finset S := Finset.univ.filter (fun x : S => G.Adj v₀ x.val)
        have hN_card : N.card ≤ (G.neighborSet v₀).ncard := by
          have hsub : ((N.image Subtype.val : Finset (Fin n)) : Set (Fin n)) ⊆ G.neighborSet v₀ := by
            intro y hy
            rw [Finset.mem_coe, Finset.mem_image] at hy
            rcases hy with ⟨x, hx, rfl⟩
            exact (Finset.mem_filter.mp hx).2
          have h1 : N.card = (N.image Subtype.val).card :=
            (Finset.card_image_of_injective N Subtype.val_injective).symm
          have h2 : (N.image Subtype.val).card = ((N.image Subtype.val : Finset (Fin n)) : Set (Fin n)).ncard :=
            (Set.ncard_coe_finset _).symm
          rw [h1, h2]
          exact Set.ncard_le_ncard hsub (Set.toFinite _)
        have himg_lt : (N.image cS).card < (Finset.univ : Finset (Fin k)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          exact lt_of_le_of_lt Finset.card_image_le (lt_of_le_of_lt hN_card hv₀)
        obtain ⟨col, _, hcol_not⟩ := Finset.exists_mem_notMem_of_card_lt_card himg_lt
        apply hncol
        refine ⟨SimpleGraph.Coloring.mk (fun x => if hx : x = v₀ then col else cS ⟨x, hx⟩) ?_⟩
        intro x y hxy
        by_cases hx : x = v₀
        · subst hx
          have hy : y ≠ x := hxy.ne.symm
          simp only [↓reduceDIte, hy]
          intro heq
          apply hcol_not
          rw [Finset.mem_image]
          refine ⟨⟨y, hy⟩, ?_, heq.symm⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
        · by_cases hy : y = v₀
          · subst hy
            simp only [↓reduceDIte, hx]
            intro heq
            apply hcol_not
            rw [Finset.mem_image]
            refine ⟨⟨x, hx⟩, ?_, heq⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy.symm⟩
          · simp only [↓reduceDIte, hx, hy]
            apply c.valid
            show G.Adj (emb (eS.symm ⟨x, hx⟩)) (emb (eS.symm ⟨y, hy⟩))
            simp only [emb, Equiv.apply_symm_apply]
            exact hxy
      obtain ⟨m, G', hm_le, htf', hncol', hdeg'⟩ := ih (Fintype.card S) hS_lt G₁ htf₁ hncol₁
      exact ⟨m, G', le_trans hm_le (le_of_lt hS_lt), htf', hncol', hdeg'⟩

theorem goal : (
  ∀ (V : Type) [Fintype V] (H : SimpleGraph V) (k : ℕ),
    H.CliqueFree 3 → ¬ H.Colorable k →
    ∃ (m : ℕ) (G : SimpleGraph (Fin m)),
      m ≤ Fintype.card V ∧
      G.CliqueFree 3 ∧
      ¬ G.Colorable k ∧
      ∀ v : Fin m, k ≤ (G.neighborSet v).ncard
) :=
  by
    intro V _ H k htf hncol
    let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
    let G₀ : SimpleGraph (Fin (Fintype.card V)) := H.comap e
    have htf₀ : G₀.CliqueFree 3 := cliqueFree_comap_of_injective e.injective htf
    have hncol₀ : ¬ G₀.Colorable k := not_colorable_comap_equiv e hncol
    exact critical_fin_aux k (Fintype.card V) G₀ htf₀ hncol₀

end ProofMeshHelpers
example : proofMeshFrozenType := @goal
end ProofMesh.Node_p1011_critical_min_degree_fin_reduction
end

section
namespace ProofMesh.Node_p1011_shift_asymptotics_and_order_bound
theorem goal : (
  (∀ c₁ c₂ : ℝ, 0 < c₁ → c₁ < c₂ →
    ∀ᶠ r : ℕ in Filter.atTop,
      c₁ * (r : ℝ) ^ 2 * Real.log (r : ℝ) ≤
        c₂ * ((r - 3 : ℕ) : ℝ) ^ 2 * Real.log ((r - 3 : ℕ) : ℝ)) ∧
  (∀ (m k : ℕ) (G : SimpleGraph (Fin m)),
    1 ≤ k → G.CliqueFree 3 → ¬ G.Colorable k →
    (∀ v : Fin m, k ≤ (G.neighborSet v).ncard) → 2 * k ≤ m)
) :=
  by
    constructor
    · intro c₁ c₂ hc₁ hc₁₂
      let N : ℕ := max 6 (Nat.ceil (21 * c₁ / (c₂ - c₁)) + 3)
      filter_upwards [Filter.eventually_ge_atTop N] with r hr
      have hr6 : 6 ≤ r := le_trans (le_max_left _ _) hr
      have hr3 : 3 ≤ r := by omega
      set y : ℝ := ((r - 3 : ℕ) : ℝ)
      have hy3 : (3 : ℝ) ≤ y := by
        dsimp only [y]
        have : 3 ≤ r - 3 := by omega
        exact_mod_cast this
      have hy_pos : (0 : ℝ) < y := by linarith
      have hr_eq : (r : ℝ) = y + 3 := by
        have hcast : ((r - 3 : ℕ) : ℝ) = (r : ℝ) - 3 := Nat.cast_sub hr3
        linarith
      have hlog_ge1 : (1 : ℝ) ≤ Real.log y := by
        rw [Real.le_log_iff_exp_le hy_pos]
        have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        linarith
      have hlog_diff : Real.log (y + 3) - Real.log y ≤ 3 / y := by
        have hdiv : Real.log ((y + 3) / y) = Real.log (y + 3) - Real.log y :=
          Real.log_div (by linarith) (by linarith)
        rw [← hdiv]
        have hle := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < y + 3) hy_pos)
        have hsimp : (y + 3) / y - 1 = 3 / y := by
          field_simp
          ring
        linarith
      have hlog_bound : Real.log (y + 3) ≤ ((y + 3) / y) * Real.log y := by
        have h1 : 3 / y ≤ (3 / y) * Real.log y := by
          have hpos : 0 ≤ 3 / y := by positivity
          nlinarith
        have h2 : Real.log (y + 3) ≤ Real.log y + (3 / y) * Real.log y := by linarith
        have h3 : Real.log y + (3 / y) * Real.log y = ((y + 3) / y) * Real.log y := by
          field_simp
        linarith
      have hceil_le : 21 * c₁ / (c₂ - c₁) ≤ y := by
        have hN2 : Nat.ceil (21 * c₁ / (c₂ - c₁)) + 3 ≤ r := le_trans (le_max_right _ _) hr
        have hN3 : Nat.ceil (21 * c₁ / (c₂ - c₁)) ≤ r - 3 := by omega
        have hN4 : (Nat.ceil (21 * c₁ / (c₂ - c₁)) : ℝ) ≤ y := by
          dsimp only [y]
          exact_mod_cast hN3
        exact le_trans (Nat.le_ceil _) hN4
      have hdiff_pos : 0 < c₂ - c₁ := by linarith
      have hlin : 21 * c₁ ≤ (c₂ - c₁) * y := by
        have h := (div_le_iff₀ hdiff_pos).mp hceil_le
        linarith
      have hcube : c₁ * (y + 3) ^ 3 ≤ c₂ * y ^ 3 := by
        have h1 : 9 * y ^ 2 + 27 * y + 27 ≤ 21 * y ^ 2 := by nlinarith
        have h2 : c₁ * (9 * y ^ 2 + 27 * y + 27) ≤ c₁ * (21 * y ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt hc₁)
        have h3 : c₁ * (21 * y ^ 2) ≤ (c₂ - c₁) * y ^ 3 := by nlinarith
        nlinarith
      have hdiv_cube : c₁ * (y + 3) ^ 2 * ((y + 3) / y) ≤ c₂ * y ^ 2 := by
        have hEq : c₁ * (y + 3) ^ 2 * ((y + 3) / y) = (c₁ * (y + 3) ^ 3) / y := by
          field_simp
        rw [hEq, div_le_iff₀ hy_pos]
        nlinarith
      rw [hr_eq]
      have hstep1 : c₁ * (y + 3) ^ 2 * Real.log (y + 3) ≤
          c₁ * (y + 3) ^ 2 * (((y + 3) / y) * Real.log y) := by
        apply mul_le_mul_of_nonneg_left hlog_bound
        positivity
      have hstep2 : c₁ * (y + 3) ^ 2 * (((y + 3) / y) * Real.log y) ≤ c₂ * y ^ 2 * Real.log y := by
        have hlog_nn : 0 ≤ Real.log y := by linarith
        have hEq2 : c₁ * (y + 3) ^ 2 * (((y + 3) / y) * Real.log y) =
            (c₁ * (y + 3) ^ 2 * ((y + 3) / y)) * Real.log y := by ring
        rw [hEq2]
        exact mul_le_mul_of_nonneg_right hdiv_cube hlog_nn
      exact le_trans hstep1 hstep2
    · intro m k G hk htf hncol hdeg
      classical
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm_eq : m = 0 := by omega
        subst hm_eq
        apply hncol
        refine ⟨SimpleGraph.Coloring.mk Fin.elim0 ?_⟩
        intro x
        exact Fin.elim0 x
      let u : Fin m := ⟨0, hm_pos⟩
      have hu_ne : (G.neighborSet u).ncard ≠ 0 := by
        have := hdeg u
        omega
      obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero hu_ne
      have huv : G.Adj u v := hv
      have hdisj : Disjoint (G.neighborSet u) (G.neighborSet v) := by
        rw [Set.disjoint_left]
        intro w hwu hwv
        have huw : G.Adj u w := hwu
        have hvw : G.Adj v w := hwv
        have hcl : G.IsNClique 3 ({u, v, w} : Finset (Fin m)) := by
          refine ⟨?_, ?_⟩
          · intro x hx y hy hxy
            simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
            · exact False.elim (hxy rfl)
            · exact huv
            · exact huw
            · exact huv.symm
            · exact False.elim (hxy rfl)
            · exact hvw
            · exact huw.symm
            · exact hvw.symm
            · exact False.elim (hxy rfl)
          · have huv_ne : u ≠ v := huv.ne
            have huw_ne : u ≠ w := huw.ne
            have hvw_ne : v ≠ w := hvw.ne
            rw [Finset.card_insert_of_notMem (by simp [huv_ne, huw_ne]),
                Finset.card_insert_of_notMem (by simp [hvw_ne]),
                Finset.card_singleton]
        exact htf _ hcl
      have hunion : (G.neighborSet u).ncard + (G.neighborSet v).ncard =
          (G.neighborSet u ∪ G.neighborSet v).ncard :=
        (Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)).symm
      have hle_univ : (G.neighborSet u ∪ G.neighborSet v).ncard ≤ (Set.univ : Set (Fin m)).ncard :=
        Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      have huniv_card : (Set.univ : Set (Fin m)).ncard = m := by
        rw [Set.ncard_univ, Nat.card_fin]
      have hdu := hdeg u
      have hdv := hdeg v
      omega

end ProofMesh.Node_p1011_shift_asymptotics_and_order_bound
end

section
namespace ProofMesh.Node_p1011_pm_high_degree09_20261209_v1
private abbrev proofMeshFrozenType : Prop :=
  (
    ∀ᶠ k : ℕ in Filter.atTop,
        ∀ (m : ℕ) (G : SimpleGraph (Fin m)), G.CliqueFree 3 → ¬ G.Colorable k →
          ∃ v : Fin m, (9 / 10 : ℝ) * (k : ℝ) * Real.log (k : ℝ) ≤ ((G.neighborSet v).ncard : ℝ)
  )
section ProofMeshHelpers
open scoped BigOperators

private theorem p1011_erase_growth {V : Type*} [DecidableEq V]
    (cnt : Finset V → ℝ) (ell : ℝ) (hell : 0 < ell) (h0 : cnt ∅ = 1)
    (hstep : ∀ (s : Finset V) (v : V), v ∈ s →
      0 < cnt (s.erase v) →
      (∀ u ∈ s.erase v, ell * cnt ((s.erase v).erase u) ≤ cnt (s.erase v)) →
      ell * cnt (s.erase v) ≤ cnt s)
    (s : Finset V) :
    0 < cnt s ∧ ∀ v ∈ s, ell * cnt (s.erase v) ≤ cnt s := by
  refine Finset.eraseInduction
    (p := fun t => 0 < cnt t ∧ ∀ v ∈ t, ell * cnt (t.erase v) ≤ cnt t) ?_ s
  intro t ih
  have hg (v : V) (hv : v ∈ t) : ell * cnt (t.erase v) ≤ cnt t :=
    hstep t v hv (ih v hv).1 (ih v hv).2
  refine ⟨?_, hg⟩
  by_cases he : t = ∅
  · rw [he, h0]
    norm_num
  · obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr he
    exact (mul_pos hell (ih v hv).1).trans_le (hg v hv)

private theorem p1011_growth_from_good_mass {C : Type*} [DecidableEq C]
    (all good : Finset C) (hsub : good ⊆ all)
    (free : C → ℝ) (hnonneg : ∀ c ∈ all, 0 ≤ free c)
    (ell : ℝ) (hell : 0 ≤ ell)
    (hmass : (all.card : ℝ) ≤ 2 * (good.card : ℝ))
    (hmean : (2 * ell) * (good.card : ℝ) ≤ ∑ c ∈ good, free c) :
    ell * (all.card : ℝ) ≤ ∑ c ∈ all, free c := by
  calc
    ell * (all.card : ℝ) ≤ ell * (2 * (good.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hmass hell
    _ = (2 * ell) * (good.card : ℝ) := by ring
    _ ≤ ∑ c ∈ good, free c := hmean
    _ ≤ ∑ c ∈ all, free c :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun c hc _ => hnonneg c hc)


private theorem p1011_good_fiber_means {C D : Type*} [DecidableEq D]
    (good : Finset C) (labels : Finset D) (label : C → D)
    (hmap : ∀ c ∈ good, label c ∈ labels)
    (free : C → ℝ) (T : ℝ)
    (hlower : ∀ d ∈ labels, T * ((good.filter fun c => label c = d).card : ℝ) ≤
      ∑ c ∈ good with label c = d, free c) :
    T * (good.card : ℝ) ≤ ∑ c ∈ good, free c := by
  have hcard :
      (∑ d ∈ labels, ((good.filter fun c => label c = d).card : ℝ)) =
        (good.card : ℝ) := by
    simpa [Finset.sum_const, nsmul_eq_mul] using
      (Finset.sum_fiberwise_of_maps_to hmap (fun _ => (1 : ℝ)))
  calc
    T * (good.card : ℝ) =
        T * (∑ d ∈ labels, ((good.filter fun c => label c = d).card : ℝ)) := by rw [hcard]
    _ = ∑ d ∈ labels, T * ((good.filter fun c => label c = d).card : ℝ) :=
      Finset.mul_sum _ _ _
    _ ≤ ∑ d ∈ labels, ∑ c ∈ good with label c = d, free c := Finset.sum_le_sum hlower
    _ = ∑ c ∈ good, free c := Finset.sum_fiberwise_of_maps_to hmap free


private abbrev p1011ColorOn {V : Type*} (G : SimpleGraph V) (k : ℕ) (s : Finset V) :=
  {f : (↑s : Set V) → Fin k //
    ∀ u v : (↑s : Set V), G.Adj u.val v.val → f u ≠ f v}

private noncomputable def p1011Count {V : Type*} (G : SimpleGraph V) (k : ℕ)
    (s : Finset V) : ℝ := Nat.card (p1011ColorOn G k s)

private theorem p1011_count_empty {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    p1011Count G k (∅ : Finset V) = 1 := by
  have hempty (v : (↑(∅ : Finset V) : Set V)) : False := by
    simpa using v.property
  letI : Nonempty (p1011ColorOn G k ∅) :=
    ⟨⟨fun v => (hempty v).elim, fun u _ _ => (hempty u).elim⟩⟩
  letI : Subsingleton (p1011ColorOn G k ∅) :=
    ⟨fun a b => Subtype.ext (funext fun v => (hempty v).elim)⟩
  unfold p1011Count
  rw [Nat.card_unique]
  norm_num

private theorem p1011_colorable_of_induced_growth {V : Type*} [Fintype V]
    (G : SimpleGraph V) (k : ℕ) (ell : ℝ) (hell : 0 < ell)
    (hstep : ∀ (s : Finset V) (v : V) (hv : v ∈ s), by
      classical
      exact 0 < p1011Count G k (s.erase v) →
        (∀ u ∈ s.erase v,
          ell * p1011Count G k ((s.erase v).erase u) ≤ p1011Count G k (s.erase v)) →
        ell * p1011Count G k (s.erase v) ≤ p1011Count G k s) :
    G.Colorable k := by
  classical
  have hh := (p1011_erase_growth (p1011Count G k) ell hell (p1011_count_empty G k)
    hstep Finset.univ).1
  have hnat : 0 < Nat.card (p1011ColorOn G k Finset.univ) := by
    change 0 < (Nat.card (p1011ColorOn G k Finset.univ) : ℝ) at hh
    exact_mod_cast hh
  obtain ⟨c⟩ := (Nat.card_pos_iff.mp hnat).1
  refine ⟨SimpleGraph.Coloring.mk (fun v => c.val ⟨v, Finset.mem_univ v⟩) ?_⟩
  intro u v hadj
  exact c.property ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩ hadj


private noncomputable def p1011_extensionEquiv {V C : Type*}
    (S : Finset V) (b : {v : V // v ∉ S} → C)
    (L : {v : V // v ∈ S} → Finset C) :
    {f : V → C // (∀ v : {v : V // v ∉ S}, f v.val = b v) ∧
                   (∀ v : {v : V // v ∈ S}, f v.val ∈ L v)} ≃
    ((v : {v : V // v ∈ S}) → {c : C // c ∈ L v}) := by
  classical
  refine { toFun := fun f v => ⟨f.val v.val, f.property.2 v⟩
           invFun := fun g => ⟨fun v => if h : v ∈ S then (g ⟨v,h⟩).val else b ⟨v,h⟩, ?_, ?_⟩
           left_inv := ?_, right_inv := ?_ }
  · intro v
    simp only [dite_eq_right v.property]
  · intro v
    simpa only [dite_eq_left v.property] using (g v).property
  · intro f
    apply Subtype.ext
    funext v
    by_cases h : v ∈ S
    · simp only [dite_eq_left h]
    · simpa only [dite_eq_right h] using (f.property.1 ⟨v,h⟩).symm
  · intro g
    funext v
    apply Subtype.ext
    simp only [dite_eq_left v.property]

private noncomputable def p1011Lists {V C : Type*} [Fintype C]
    (G : SimpleGraph V) (S : Finset V) (b : {v : V // v ∉ S} → C)
    (u : {v : V // v ∈ S}) : Finset C := by
  classical
  exact Finset.univ.filter (fun c => ∀ w : {v : V // v ∉ S},
    G.Adj u.val w.val → c ≠ b w)

private abbrev p1011Fiber {V C : Type*}
    (G : SimpleGraph V) (S : Finset V) (b : {v : V // v ∉ S} → C) :=
  {f : V → C // (∀ v : {v : V // v ∉ S}, f v.val = b v) ∧
                 (∀ u w : V, G.Adj u w → f u ≠ f w)}

private noncomputable def p1011_graphExtensionEquiv {V C : Type*} [Fintype C]
    (G : SimpleGraph V) (S : Finset V) (b : {v : V // v ∉ S} → C)
    (hS : ∀ u ∈ S, ∀ w ∈ S, ¬ G.Adj u w)
    (hb : ∀ u w : {v : V // v ∉ S}, G.Adj u.val w.val → b u ≠ b w) :
    p1011Fiber G S b ≃ ((u : {v : V // v ∈ S}) → {c : C // c ∈ p1011Lists G S b u}) := by
  classical
  have hmem (u : {v : V // v ∈ S}) (c : C) : c ∈ p1011Lists G S b u ↔
      ∀ w : {v : V // v ∉ S}, G.Adj u.val w.val → c ≠ b w := by
    simp [p1011Lists]
  have hproper (f : V → C)
      (hf : ∀ v : {v : V // v ∉ S}, f v.val = b v) :
      (∀ u w : V, G.Adj u w → f u ≠ f w) ↔
      (∀ u : {v : V // v ∈ S}, f u.val ∈ p1011Lists G S b u) := by
    constructor
    · intro hp u
      apply (hmem u _).2
      intro w h
      rw [← hf w]
      exact hp _ _ h
    · intro hl u w h
      by_cases hu : u ∈ S
      · by_cases hw : w ∈ S
        · exact (hS u hu w hw h).elim
        · have hh := (hmem ⟨u, hu⟩ _).1 (hl ⟨u, hu⟩) ⟨w, hw⟩ h
          simpa only [hf ⟨w,hw⟩] using hh
      · by_cases hw : w ∈ S
        · have hh := ((hmem ⟨w, hw⟩ _).1 (hl ⟨w, hw⟩) ⟨u, hu⟩ h.symm).symm
          simpa only [hf ⟨u,hu⟩] using hh
        · simpa only [hf ⟨u,hu⟩, hf ⟨w,hw⟩] using hb ⟨u,hu⟩ ⟨w,hw⟩ h
  let E : p1011Fiber G S b ≃
      {f : V → C // (∀ v : {v : V // v ∉ S}, f v.val = b v) ∧
                     (∀ v : {v : V // v ∈ S}, f v.val ∈ p1011Lists G S b v)} :=
    { toFun := fun f => ⟨f.val, f.property.1, (hproper f.val f.property.1).1 f.property.2⟩
      invFun := fun f => ⟨f.val, f.property.1, (hproper f.val f.property.1).2 f.property.2⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  exact E.trans (p1011_extensionEquiv S b (p1011Lists G S b))

private theorem p1011_graphFiberCard {V C : Type*} [Fintype C]
    (G : SimpleGraph V) (S : Finset V) (b : {v : V // v ∉ S} → C)
    (hS : ∀ u ∈ S, ∀ w ∈ S, ¬ G.Adj u w)
    (hb : ∀ u w : {v : V // v ∉ S}, G.Adj u.val w.val → b u ≠ b w) :
    Nat.card (p1011Fiber G S b) =
      ∏ u : {v : V // v ∈ S}, (p1011Lists G S b u).card := by
  rw [Nat.card_congr (p1011_graphExtensionEquiv G S b hS hb), Nat.card_pi]
  apply Finset.prod_congr rfl
  intro u _
  exact Nat.card_eq_finsetCard _


private def p1011_color_restrict_erase {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (s : Finset V) (v : V) (c : p1011ColorOn G k s) :
    p1011ColorOn G k (s.erase v) :=
  ⟨fun u => c.val ⟨u.val, Finset.mem_of_mem_erase u.property⟩,
    fun u w h => c.property ⟨u.val, Finset.mem_of_mem_erase u.property⟩
      ⟨w.val, Finset.mem_of_mem_erase w.property⟩ h⟩

private noncomputable def p1011_free_at_erase {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (s : Finset V) (v : V)
    (b : p1011ColorOn G k (s.erase v)) : Finset (Fin k) := by
  classical
  exact Finset.univ.filter fun c =>
    ∀ u : (↑(s.erase v) : Set V), G.Adj v u.val → c ≠ b.val u

private noncomputable def p1011_single_erase_fiber {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (s : Finset V) (v : V) (hv : v ∈ s)
    (b : p1011ColorOn G k (s.erase v)) :
    {c : p1011ColorOn G k s // p1011_color_restrict_erase s v c = b} ≃
      ↥(p1011_free_at_erase s v b) := by
  classical
  let ev : (↑s : Set V) := ⟨v,hv⟩
  have hmem (a : Fin k) : a ∈ p1011_free_at_erase s v b ↔
      ∀ u : (↑(s.erase v) : Set V), G.Adj v u.val → a ≠ b.val u := by
    simp [p1011_free_at_erase]
  have heval (c : p1011ColorOn G k s)
      (hc : p1011_color_restrict_erase s v c = b) (u : (↑(s.erase v) : Set V)) :
      c.val ⟨u.val, Finset.mem_of_mem_erase u.property⟩ = b.val u :=
    congrArg (fun d : p1011ColorOn G k (s.erase v) => d.val u) hc
  let restore (a : ↥(p1011_free_at_erase s v b)) (u : (↑s : Set V)) : Fin k :=
    if h : u.val = v then a.val else b.val ⟨u.val, Finset.mem_erase.mpr ⟨h,u.property⟩⟩
  have hrestore_same (a : ↥(p1011_free_at_erase s v b)) (u : (↑s : Set V))
      (h : u.val = v) : restore a u = a.val := by simp [restore,h]
  have hrestore_other (a : ↥(p1011_free_at_erase s v b)) (u : (↑s : Set V))
      (h : u.val ≠ v) :
      restore a u = b.val ⟨u.val, Finset.mem_erase.mpr ⟨h,u.property⟩⟩ := by
    simp [restore,h]
  have hproper (a : ↥(p1011_free_at_erase s v b)) (u w : (↑s : Set V))
      (h : G.Adj u.val w.val) : restore a u ≠ restore a w := by
    by_cases hu : u.val = v
    · by_cases hw : w.val = v
      · exact (G.irrefl (by simpa only [hu,hw] using h)).elim
      · rw [hrestore_same a u hu, hrestore_other a w hw]
        exact (hmem a.val).mp a.property ⟨w.val, Finset.mem_erase.mpr ⟨hw,w.property⟩⟩
          (by simpa only [hu] using h)
    · by_cases hw : w.val = v
      · rw [hrestore_other a u hu, hrestore_same a w hw]
        exact ((hmem a.val).mp a.property ⟨u.val, Finset.mem_erase.mpr ⟨hu,u.property⟩⟩
          (by simpa only [hw] using h.symm)).symm
      · rw [hrestore_other a u hu, hrestore_other a w hw]
        exact b.property ⟨u.val, Finset.mem_erase.mpr ⟨hu,u.property⟩⟩
          ⟨w.val, Finset.mem_erase.mpr ⟨hw,w.property⟩⟩ h
  refine { toFun := fun c => ⟨c.val.val ev, ?_⟩
           invFun := fun a => ⟨⟨restore a, hproper a⟩, ?_⟩
           left_inv := ?_, right_inv := ?_ }
  · apply (hmem _).2
    intro u h
    rw [← heval c.val c.property u]
    exact c.val.property ev ⟨u.val, Finset.mem_of_mem_erase u.property⟩ h
  · apply Subtype.ext
    funext u
    exact hrestore_other a ⟨u.val, Finset.mem_of_mem_erase u.property⟩
      (Finset.mem_erase.mp u.property).1
  · intro c
    apply Subtype.ext
    apply Subtype.ext
    funext u
    change restore _ u = c.val.val u
    by_cases hu : u.val = v
    · rw [hrestore_same _ u hu]
      exact congrArg c.val.val (Subtype.ext hu.symm)
    · rw [hrestore_other _ u hu]
      exact (heval c.val c.property ⟨u.val, Finset.mem_erase.mpr ⟨hu,u.property⟩⟩).symm
  · intro a
    apply Subtype.ext
    exact hrestore_same a ev rfl

private theorem p1011_count_erase_sum {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (s : Finset V) (v : V) (hv : v ∈ s) :
    (by
      classical
      exact p1011Count G k s =
        ∑ b : p1011ColorOn G k (s.erase v), ((p1011_free_at_erase s v b).card : ℝ)) := by
  classical
  have hf (b : p1011ColorOn G k (s.erase v)) :
      Nat.card {c : p1011ColorOn G k s // p1011_color_restrict_erase s v c = b} =
        (p1011_free_at_erase s v b).card :=
    (Nat.card_congr (p1011_single_erase_fiber s v hv b)).trans (Nat.card_eq_finsetCard _)
  have hn : Nat.card (p1011ColorOn G k s) =
      ∑ b : p1011ColorOn G k (s.erase v), (p1011_free_at_erase s v b).card := by
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv (p1011_color_restrict_erase (G := G) (k := k) s v))]
    rw [Nat.card_sigma]
    simp_rw [hf]
  unfold p1011Count
  exact_mod_cast hn


private theorem p1011_free_depends_only_on_exterior {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (t : Finset V) (N : Finset (↑t : Set V))
    (hind : ∀ x ∈ N, ∀ y ∈ N, ¬ G.Adj x.val y.val)
    (c d : p1011ColorOn G k t)
    (hagree : ∀ x : (↑t : Set V), x ∉ N → c.val x = d.val x)
    (u : (↑t : Set V)) (hu : u ∈ N) :
    p1011_free_at_erase t u.val (p1011_color_restrict_erase t u.val c) =
      p1011_free_at_erase t u.val (p1011_color_restrict_erase t u.val d) := by
  classical
  have hclr (w : (↑(t.erase u.val) : Set V)) (haw : G.Adj u.val w.val) :
      (p1011_color_restrict_erase t u.val c).val w =
        (p1011_color_restrict_erase t u.val d).val w := by
    let w' : (↑t : Set V) := ⟨w.val, Finset.mem_of_mem_erase w.property⟩
    have hwn : w' ∉ N := fun hw => hind u hu w' hw haw
    exact hagree w' hwn
  ext a
  simp only [p1011_free_at_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ha w hw
    rw [← hclr w hw]
    exact ha w hw
  · intro ha w hw
    rw [hclr w hw]
    exact ha w hw

private theorem p1011_free_eq_exterior_list {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (t : Finset V) (N : Finset (↑t : Set V))
    (hind : ∀ x ∈ N, ∀ y ∈ N, ¬ G.Adj x.val y.val)
    (c : p1011ColorOn G k t) (u : (↑t : Set V)) (hu : u ∈ N) :
    p1011_free_at_erase t u.val (p1011_color_restrict_erase t u.val c) =
      p1011Lists (G.induce (↑t : Set V)) N
        (fun w : {w : (↑t : Set V) // w ∉ N} => c.val w.val) ⟨u,hu⟩ := by
  classical
  ext a
  simp only [p1011_free_at_erase, p1011Lists, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro ha w hw
    have hne : w.val.val ≠ u.val := by
      intro he
      change G.Adj u.val w.val.val at hw
      rw [he] at hw
      exact G.irrefl hw
    exact ha ⟨w.val.val, Finset.mem_erase.mpr ⟨hne,w.val.property⟩⟩ hw
  · intro ha w hw
    let w' : (↑t : Set V) := ⟨w.val, Finset.mem_of_mem_erase w.property⟩
    have hwn : w' ∉ N := fun hh => hind u hu w' hh hw
    exact ha ⟨w',hwn⟩ hw


private noncomputable def p1011_live_neighbors {V : Type*}
    (G : SimpleGraph V) (t : Finset V) (v : V) : Finset (↑t : Set V) := by
  classical
  exact Finset.univ.filter (fun u => G.Adj v u.val)

private theorem p1011_live_neighbors_independent {V : Type*}
    (G : SimpleGraph V) (ht : G.CliqueFree 3) (t : Finset V) (v : V) :
    ∀ x ∈ p1011_live_neighbors G t v, ∀ y ∈ p1011_live_neighbors G t v,
      ¬ G.Adj x.val y.val := by
  classical
  intro x hx y hy
  have hx' : x.val ∈ G.neighborSet v := (Finset.mem_filter.mp hx).2
  have hy' : y.val ∈ G.neighborSet v := (Finset.mem_filter.mp hy).2
  by_cases he : x.val = y.val
  · simpa only [he] using (G.irrefl (v := y.val))
  · exact G.isIndepSet_neighborSet_of_triangleFree ht v hx' hy' he

private theorem p1011_live_neighbors_card {V : Type*} [Fintype V]
    (G : SimpleGraph V) (t : Finset V) (v : V) :
    (p1011_live_neighbors G t v).card ≤ (G.neighborSet v).ncard := by
  classical
  rw [← Nat.card_eq_finsetCard (p1011_live_neighbors G t v), ← Nat.card_coe_set_eq]
  refine Nat.card_le_card_of_injective
    (fun u : ↥(p1011_live_neighbors G t v) =>
      (⟨u.val.val, (Finset.mem_filter.mp u.property).2⟩ : ↑(G.neighborSet v))) ?_
  intro a b h
  have he : a.val.val = b.val.val := congrArg (fun x : ↑(G.neighborSet v) => x.val) h
  exact Subtype.ext (Subtype.ext he)


private theorem p1011_graph_growth_of_good {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (s : Finset V) (v : V) (hv : v ∈ s)
    (good : Finset (p1011ColorOn G k (s.erase v))) (ell : ℝ) (hell : 0 ≤ ell)
    (hmass : p1011Count G k (s.erase v) ≤ 2 * (good.card : ℝ))
    (hmean : (2 * ell) * (good.card : ℝ) ≤
      ∑ c ∈ good, ((p1011_free_at_erase s v c).card : ℝ)) :
    ell * p1011Count G k (s.erase v) ≤ p1011Count G k s := by
  classical
  rw [p1011_count_erase_sum s v hv]
  rw [p1011Count, Nat.card_eq_fintype_card] at hmass ⊢
  simpa only [Finset.card_univ] using
    (p1011_growth_from_good_mass Finset.univ good (Finset.subset_univ _)
      (fun c => ((p1011_free_at_erase s v c).card : ℝ))
      (fun _ _ => Nat.cast_nonneg _) ell hell
      (by simpa only [Finset.card_univ] using hmass) hmean)


private theorem p1011_first_moment_thresholds :
    ∀ᶠ k : ℕ in Filter.atTop,
      1 ≤ k ∧ 900000 * Real.log (k : ℝ) ≤ (k : ℝ) ^ (1 / 100 : ℝ) ∧
        (100 / 49 : ℝ) ≤ (k : ℝ) ^ (1 / 25 : ℝ) := by
  have hc : Filter.Tendsto (fun k : ℕ => (k : ℝ)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop
  have ho := (isLittleO_log_rpow_atTop (r := (1 / 100 : ℝ)) (by norm_num)).bound
    (c := (1 / 900000 : ℝ)) (by norm_num)
  have ho' : ∀ᶠ k : ℕ in Filter.atTop,
      ‖Real.log (k : ℝ)‖ ≤ (1 / 900000 : ℝ) * ‖(k : ℝ) ^ (1 / 100 : ℝ)‖ :=
    hc.eventually ho
  have ht : Filter.Tendsto (fun k : ℕ => (k : ℝ) ^ (1 / 25 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (y := (1 / 25 : ℝ)) (by norm_num)).comp hc
  have ht' := ht.eventually (Filter.eventually_ge_atTop (100 / 49 : ℝ))
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), ho', ht'] with k hk ha hb
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg hkR
  have hp : 0 ≤ (k : ℝ) ^ (1 / 100 : ℝ) := Real.rpow_nonneg (by positivity) _
  rw [Real.norm_eq_abs, abs_of_nonneg hlog, Real.norm_eq_abs, abs_of_nonneg hp] at ha
  exact ⟨hk, by linarith, hb⟩


private noncomputable def p1011_good_exterior_equiv {V : Type*}
    {G : SimpleGraph V} {k : ℕ} (t : Finset V) (N : Finset (↑t : Set V))
    (P : p1011ColorOn G k t → Prop) [DecidablePred P]
    (b : {w : (↑t : Set V) // w ∉ N} → Fin k)
    (hP : ∀ c : p1011ColorOn G k t, (∀ w, c.val w.val = b w) → P c) :
    {c : p1011ColorOn G k t // P c ∧
      ((fun w : {w : (↑t : Set V) // w ∉ N} => c.val w.val) = b)} ≃
      p1011Fiber (G.induce (↑t : Set V)) N b := by
  refine
    { toFun := fun c =>
        ⟨c.val.val, fun w => congrFun c.property.2 w, c.val.property⟩
      invFun := fun x =>
        ⟨⟨x.val, x.property.2⟩, hP ⟨x.val,x.property.2⟩ x.property.1,
          funext x.property.1⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro c
    exact Subtype.ext (Subtype.ext rfl)
  · intro x
    exact Subtype.ext rfl

private theorem p1011_good_exterior_invariant {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (t : Finset V) (N : Finset (↑t : Set V))
    (hind : ∀ x ∈ N, ∀ y ∈ N, ¬ G.Adj x.val y.val)
    (c d : p1011ColorOn G k t)
    (hagree : ∀ x : (↑t : Set V), x ∉ N → c.val x = d.val x) :
    (by classical
        exact (N.filter fun u =>
          (p1011_free_at_erase t u.val (p1011_color_restrict_erase t u.val c)).card ≤ 100) =
        (N.filter fun u =>
          (p1011_free_at_erase t u.val (p1011_color_restrict_erase t u.val d)).card ≤ 100)) := by
  classical
  exact Finset.filter_congr (fun u hu => by
    rw [p1011_free_depends_only_on_exterior t N hind c d hagree u hu])

private theorem p1011_center_color_available_iff {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (s : Finset V) (v : V)
    (c : p1011ColorOn G k (s.erase v)) (a : Fin k) :
    a ∈ p1011_free_at_erase s v c ↔
      ∀ u : ↥(p1011_live_neighbors G (s.erase v) v), a ≠ c.val u.val := by
  classical
  simp only [p1011_free_at_erase, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h u
    exact h u.val (Finset.mem_filter.mp u.property).2
  · intro h u hu
    exact h ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩


private theorem p1011_graph_good_mean_from_palette {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} (s : Finset V) (v : V) (ell : ℝ)
    (hind : ∀ x ∈ p1011_live_neighbors G (s.erase v) v,
        ∀ y ∈ p1011_live_neighbors G (s.erase v) v, ¬ G.Adj x.val y.val)
    (hpal : ∀ L : ↥(p1011_live_neighbors G (s.erase v) v) → Finset (Fin k),
      ((Finset.univ.filter (fun u => (L u).card ≤ 100)).card : ℝ) ≤ (k : ℝ) /5000 →
      (by
        classical
        exact (2 * ell) * (Fintype.card ((u : ↥(p1011_live_neighbors G (s.erase v) v)) → ↥(L u)) : ℝ) ≤
          ∑ g : (u : ↥(p1011_live_neighbors G (s.erase v) v)) → ↥(L u),
            (((Finset.univ : Finset (Fin k)).filter
              (fun a => ∀ u, a ≠ (g u).val)).card : ℝ))) :
    (by classical exact
      let Good : Finset (p1011ColorOn G k (s.erase v)) := Finset.univ.filter (fun c =>
        (((p1011_live_neighbors G (s.erase v) v).filter (fun u =>
          (p1011_free_at_erase (s.erase v) u.val
            (p1011_color_restrict_erase (s.erase v) u.val c)).card ≤ 100)).card : ℝ)
          ≤ (k : ℝ) /5000)
      (2 * ell) * (Good.card : ℝ) ≤ ∑ c ∈ Good, ((p1011_free_at_erase s v c).card : ℝ)) := by
  classical
  let t := s.erase v
  let N := p1011_live_neighbors G t v
  let C := p1011ColorOn G k t
  let P (c : C) : Prop :=
    (((N.filter fun u =>
      (p1011_free_at_erase t u.val (p1011_color_restrict_erase t u.val c)).card ≤ 100).card) : ℝ)
      ≤ (k : ℝ) /5000
  let Good : Finset C := Finset.univ.filter P
  let label (c : C) (x : {x : (↑t : Set V) // x ∉ N}) : Fin k := c.val x.val
  let free (c : C) : ℝ := (p1011_free_at_erase s v c).card
  change (2 * ell) * (Good.card : ℝ) ≤ ∑ c ∈ Good, free c
  apply p1011_good_fiber_means Good (Good.image label) label
    (fun _ hc => Finset.mem_image_of_mem label hc) free (2 * ell)
  intro b hb
  obtain ⟨c₀,hc₀,rfl⟩ := Finset.mem_image.mp hb
  have hp₀ : P c₀ := (Finset.mem_filter.mp hc₀).2
  have hP (c : C) (hc : ∀ x, c.val x.val = label c₀ x) : P c := by
    change (((N.filter fun u =>
      (p1011_free_at_erase t u.val (p1011_color_restrict_erase t u.val c)).card ≤ 100).card) : ℝ)
      ≤ _
    rw [p1011_good_exterior_invariant t N hind c c₀
      (fun x hx => hc ⟨x,hx⟩)]
    exact hp₀
  let L := p1011Lists (G.induce (↑t : Set V)) N (label c₀)
  have hLists (u : ↥N) :
      p1011_free_at_erase t u.val.val (p1011_color_restrict_erase t u.val.val c₀) =
        L u := p1011_free_eq_exterior_list t N hind c₀ u.val u.property
  have hsmallN :
      (Finset.univ.filter (fun u : ↥N => (L u).card ≤ 100)).card =
      (N.filter (fun u =>
        (p1011_free_at_erase t u.val (p1011_color_restrict_erase t u.val c₀)).card ≤ 100)).card := by
    refine Finset.card_bij (fun u _ => u.val) ?_ ?_ ?_
    · intro u hu
      refine Finset.mem_filter.mpr ⟨u.property, ?_⟩
      rw [hLists u]
      exact (Finset.mem_filter.mp hu).2
    · intro x _ y _ he
      exact Subtype.ext he
    · intro u hu
      let u' : ↥N := ⟨u,(Finset.mem_filter.mp hu).1⟩
      refine ⟨u', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [← hLists u']
      exact (Finset.mem_filter.mp hu).2
  have hsmall : ((Finset.univ.filter (fun u : ↥N => (L u).card ≤ 100)).card : ℝ) ≤
      (k : ℝ) /5000 := by rw [hsmallN]; exact hp₀
  let F := Good.filter (fun c => label c = label c₀)
  let E₁ : ↥F ≃ {c : C // P c ∧ label c = label c₀} :=
    { toFun := fun c => ⟨c.val, (Finset.mem_filter.mp (Finset.mem_filter.mp c.property).1).2,
        (Finset.mem_filter.mp c.property).2⟩
      invFun := fun c => ⟨c.val, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, c.property.1⟩, c.property.2⟩⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }
  let E := E₁.trans ((p1011_good_exterior_equiv t N P (label c₀) hP).trans
    (p1011_graphExtensionEquiv (G.induce (↑t : Set V)) N (label c₀) hind
      (fun u w h => c₀.property u.val w.val h)))
  let freePi (g : (u : ↥N) → ↥(L u)) : ℝ :=
    ((Finset.univ.filter (fun a : Fin k => ∀ u, a ≠ (g u).val)).card : ℝ)
  have heval (c : ↥F) (u : ↥N) : ((E c) u).val = c.val.val u.val := rfl
  have heq (c : ↥F) : free c.val = freePi (E c) := by
    have hfin : p1011_free_at_erase s v c.val =
        (Finset.univ.filter (fun a : Fin k => ∀ u, a ≠ ((E c) u).val)) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa only [heval] using p1011_center_color_available_iff s v c.val a
    change ((p1011_free_at_erase s v c.val).card : ℝ) = _
    rw [hfin]
  have hcard : F.card = Fintype.card ((u : ↥N) → ↥(L u)) := by
    rw [← Fintype.card_coe F]
    exact Fintype.card_congr E
  have hsum : (∑ c ∈ F, free c) = ∑ g : (u : ↥N) → ↥(L u), freePi g := by
    rw [← Finset.sum_coe_sort]
    exact Fintype.sum_equiv E (fun c => free c.val) freePi heq
  change (2 * ell) * (F.card : ℝ) ≤ ∑ c ∈ F, free c
  rw [hcard, hsum]
  exact hpal L hsmall
theorem goal : (
  ∀ᶠ k : ℕ in Filter.atTop,
      ∀ (m : ℕ) (G : SimpleGraph (Fin m)), G.CliqueFree 3 → ¬ G.Colorable k →
        ∃ v : Fin m, (9 / 10 : ℝ) * (k : ℝ) * Real.log (k : ℝ) ≤ ((G.neighborSet v).ncard : ℝ)
) :=
  by
    classical
    have pm1011_fiber_cap {A B : Type} [DecidableEq B]
        (S : Finset A) (D : Finset B) (r : A → B) (t : ℕ)
        (hm : ∀ s ∈ S, r s ∈ D)
        (hf : ∀ d ∈ D, (S.filter (fun s => r s = d)).card ≤ t) :
        S.card ≤ D.card * t := by
      calc
        S.card = ∑ d ∈ D, (S.filter (fun s => r s = d)).card := by
          simpa using (Finset.sum_fiberwise_of_maps_to hm (fun _ => (1 : ℕ))).symm
        _ ≤ ∑ _d ∈ D, t := Finset.sum_le_sum hf
        _ = _ := by simp [nsmul_eq_mul]

    have pm1011_sum_indicator {A : Type} (S : Finset A) (p : A → Prop)
        [DecidablePred p] (x : ℝ) :
        (∑ a ∈ S, if p a then x else 0) = ((S.filter p).card : ℝ) * x := by
      rw [← Finset.sum_filter]
      simp [nsmul_eq_mul]

    have pm1011_good_fraction {C I : Type}
        (all : Finset C) (N : Finset I) (small : I → C → Prop)
        [DecidableRel small] (cap : I → ℕ) (ell k : ℝ)
        (hell : 0 < ell) (hk : 0 < k)
        (hbad : ∀ u ∈ N, (all.filter (small u)).card ≤ cap u * 100)
        (hIH : ∀ u ∈ N, ell * (cap u : ℝ) ≤ (all.card : ℝ))
        (hbudget : 2*(N.card : ℝ)*100 ≤ ell*(k/5000)) :
        (all.card : ℝ) ≤ 2 * ((all.filter (fun c =>
              ((N.filter (fun u => small u c)).card : ℝ) ≤ k/5000)).card : ℝ) := by
      let b : C → ℝ := fun c => ((N.filter (fun u => small u c)).card : ℝ)
      let a : I → ℝ := fun u => ((all.filter (small u)).card : ℝ)
      let G := all.filter (fun c => b c ≤ k/5000)
      let B := all.filter (fun c => ¬ b c ≤ k/5000)
      change (all.card : ℝ) ≤ 2 * (G.card : ℝ)
      have ha : ∀ u ∈ N, ell * a u ≤ (all.card : ℝ)*100 := by
        intro u hu
        have hu' : a u ≤ (cap u : ℝ)*100 := by
          dsimp [a]
          exact_mod_cast hbad u hu
        calc
          ell * a u ≤ ell * ((cap u : ℝ)*100) := mul_le_mul_of_nonneg_left hu' hell.le
          _ = (ell*(cap u : ℝ))*100 := by ring
          _ ≤ (all.card : ℝ)*100 := mul_le_mul_of_nonneg_right (hIH u hu) (by norm_num)
      have hdouble : (∑ c ∈ all, b c) = ∑ u ∈ N, a u := by
        calc
          (∑ c ∈ all, b c) = ∑ c ∈ all, ∑ u ∈ N, if small u c then (1 : ℝ) else 0 := by
            apply Finset.sum_congr rfl
            intro c hc
            simpa [b] using (pm1011_sum_indicator N (fun u => small u c) 1).symm
          _ = ∑ u ∈ N, ∑ c ∈ all, if small u c then (1 : ℝ) else 0 := Finset.sum_comm
          _ = _ := by
            apply Finset.sum_congr rfl
            intro u hu
            simpa [a] using pm1011_sum_indicator all (small u) 1
      have hmark : (B.card : ℝ)*(k/5000) ≤ ∑ c ∈ all, b c := by
        rw [← pm1011_sum_indicator all (fun c => ¬ b c ≤ k/5000) (k/5000)]
        apply Finset.sum_le_sum
        intro c hc
        by_cases h : b c ≤ k/5000
        · simp [h,b]
        · simpa [h] using (lt_of_not_ge h).le
      have hscaled : ell*((B.card : ℝ)*(k/5000)) ≤ (N.card : ℝ)*((all.card : ℝ)*100) := by
        calc
          ell*((B.card : ℝ)*(k/5000)) ≤ ell*(∑ c ∈ all, b c) := mul_le_mul_of_nonneg_left hmark hell.le
          _ = ∑ u ∈ N, ell*(a u) := by rw [hdouble, Finset.mul_sum]
          _ ≤ ∑ _u ∈ N, (all.card : ℝ)*100 := Finset.sum_le_sum ha
          _ = _ := by simp [nsmul_eq_mul]
      have hhalf : 2*(B.card : ℝ) ≤ (all.card : ℝ) := by
        have hpos : 0 < ell*(k/5000) := mul_pos hell (by positivity)
        by_contra! hn
        have hlt := mul_lt_mul_of_pos_right hn hpos
        have hh : (2 * (B.card : ℝ)) * (ell * (k/5000)) ≤
            (all.card : ℝ) * (ell * (k/5000)) := by
          calc
            (2*(B.card : ℝ))*(ell*(k/5000)) = 2*(ell*((B.card : ℝ)*(k/5000))) := by ring
            _ ≤ 2*((N.card : ℝ)*((all.card : ℝ)*100)) := mul_le_mul_of_nonneg_left hscaled (by norm_num)
            _ = (all.card : ℝ)*(2*(N.card : ℝ)*100) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg _)
        exact (not_lt_of_ge hh) hlt
      have hsplit : (all.card : ℝ) = (G.card : ℝ) + (B.card : ℝ) := by
        calc
          (all.card : ℝ) = ∑ _c ∈ all, (1 : ℝ) := by simp
          _ = ∑ c ∈ all, ((if b c ≤ k/5000 then (1 : ℝ) else 0) +
                (if ¬ b c ≤ k/5000 then (1 : ℝ) else 0)) := by
            apply Finset.sum_congr rfl
            intro c hc
            by_cases h : b c ≤ k/5000 <;> simp [h]
          _ = _ := by rw [Finset.sum_add_distrib, pm1011_sum_indicator, pm1011_sum_indicator]; simp [G,B]
      linarith


    have p1011_lowdegree_good_mass {V : Type} [DecidableEq V]
        {G : SimpleGraph V} {k : ℕ} (s : Finset V) (v : V)
        (ell : ℝ) (hell : 0 < ell) (hk : 0 < (k : ℝ))
        (hIH : ∀ u ∈ s.erase v, ell * p1011Count G k ((s.erase v).erase u) ≤
          p1011Count G k (s.erase v))
        (hbudget : 2*((p1011_live_neighbors G (s.erase v) v).card : ℝ)*100 ≤ ell*((k:ℝ)/5000)) :
        (by
          classical
          exact p1011Count G k (s.erase v) ≤ 2 *
            (((Finset.univ : Finset (p1011ColorOn G k (s.erase v))).filter (fun c =>
              (((p1011_live_neighbors G (s.erase v) v).filter (fun u =>
                (p1011_free_at_erase (s.erase v) u.val
                  (p1011_color_restrict_erase (s.erase v) u.val c)).card ≤ 100)).card : ℝ)
                ≤ (k : ℝ) /5000)).card : ℝ)) := by
      classical
      let t := s.erase v
      let N := p1011_live_neighbors G t v
      let C := p1011ColorOn G k t
      let small (u : (↑t : Set V)) (c : C) : Prop :=
        (p1011_free_at_erase t u.val (p1011_color_restrict_erase t u.val c)).card ≤ 100
      let cap (u : (↑t : Set V)) : ℕ := Fintype.card (p1011ColorOn G k (t.erase u.val))
      have hbad (u : (↑t : Set V)) (_ : u ∈ N) :
          ((Finset.univ : Finset C).filter (small u)).card ≤ cap u * 100 := by
        let D := p1011ColorOn G k (t.erase u.val)
        let erase : C → D := p1011_color_restrict_erase t u.val
        apply pm1011_fiber_cap _ Finset.univ erase 100 (fun _ _ => Finset.mem_univ _)
        intro b _
        let F := ((Finset.univ : Finset C).filter (small u)).filter (fun c => erase c = b)
        change F.card ≤ 100
        by_cases hne : F.Nonempty
        · obtain ⟨c,hc⟩ := hne
          have hcs := (Finset.mem_filter.mp (Finset.mem_filter.mp hc).1).2
          have hcb : erase c = b := (Finset.mem_filter.mp hc).2
          change (p1011_free_at_erase t u.val (erase c)).card ≤ 100 at hcs
          rw [hcb] at hcs
          apply le_trans _ hcs
          let e := p1011_single_erase_fiber t u.val u.property b
          rw [← Nat.card_eq_finsetCard F, ← Nat.card_eq_finsetCard (p1011_free_at_erase t u.val b)]
          refine Nat.card_le_card_of_injective
            (fun x : ↥F => e ⟨x.val,(Finset.mem_filter.mp x.property).2⟩) ?_
          intro x y hxy
          exact Subtype.ext (congrArg (fun z : {c : C // erase c = b} => z.val)
            (e.injective hxy))
        · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
      have hih (u : (↑t : Set V)) (_ : u ∈ N) :
          ell * (cap u : ℝ) ≤ ((Finset.univ : Finset C).card : ℝ) := by
        simpa only [p1011Count, Nat.card_eq_fintype_card, Finset.card_univ] using
          hIH u.val u.property
      simpa only [p1011Count, Nat.card_eq_fintype_card, Finset.card_univ] using
        pm1011_good_fraction (Finset.univ : Finset C) N small cap ell (k:ℝ)
          hell hk hbad hih hbudget


    have pm1011_log_miss (m : ℝ) (hm : 1 < m) :
        -1/(m-1) ≤ Real.log (1-1/m) := by
      have hm0 : 0 < m := by linarith
      have hden : 0 < m-1 := sub_pos.mpr hm
      have hx : 0 < 1-1/m := sub_pos.mpr ((div_lt_iff₀ hm0).2 (by simpa using hm))
      have he : 1-(1-1/m)⁻¹ = -1/(m-1) := by
        field_simp [ne_of_gt hm0, ne_of_gt hden, ne_of_gt hx]
        <;> ring
      rw [← he]
      exact Real.one_sub_inv_le_log_of_pos hx

    have pm1011_exp_jensen {α : Type} (S : Finset α) (hS : S.Nonempty) (f : α → ℝ) :
        (S.card:ℝ) * Real.exp ((∑ i ∈ S, f i) / (S.card:ℝ)) ≤ ∑ i ∈ S, Real.exp (f i) := by
      have hs : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hS
      let a := (∑ i ∈ S, f i)/(S.card:ℝ)
      have ha : (S.card:ℝ)*a = ∑ i ∈ S, f i := by dsimp [a]; field_simp [hs.ne']
      have hsum : (∑ i ∈ S, (1+(f i-a))) = (S.card:ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, ha, sub_self, add_zero]
      change (S.card:ℝ)*Real.exp a ≤ _
      calc
        _ = Real.exp a * ∑ i ∈ S, (1+(f i-a)) := by rw [hsum,mul_comm]
        _ = ∑ i ∈ S, Real.exp a * (1+(f i-a)) := Finset.mul_sum _ _ _
        _ ≤ ∑ i ∈ S, Real.exp (f i) := by
          apply Finset.sum_le_sum
          intro i hi
          calc
            _ ≤ Real.exp a * Real.exp (f i-a) :=
              mul_le_mul_of_nonneg_left
                (by simpa only [add_comm] using Real.add_one_le_exp (f i-a)) (Real.exp_pos _).le
            _ = _ := by rw [← Real.exp_add]; congr 1; ring

    have pm1011_missing_colors {ι : Type} {k : ℕ}
        (I : Finset ι) (U : Finset (Fin k)) (L : ι → Finset (Fin k))
        (hk : 1 ≤ k) (hI : (I.card:ℝ) ≤ (9/10:ℝ)*k*Real.log k)
        (hU : (49/50:ℝ)*k ≤ (U.card:ℝ)) (hL : ∀ i∈I, 101 ≤ (L i).card) :
        (49/50:ℝ)*(k:ℝ)^(1/20:ℝ) ≤
          ∑ c∈U, ∏ i∈I, if c∈L i then 1-1/((L i).card:ℝ) else 1 := by
      let m (i : ι) : ℝ := (L i).card
      let a (i : ι) (c : Fin k) : ℝ := if c ∈ L i then 1/(m i-1) else 0
      let f (c : Fin k) : ℝ := -(∑ i ∈ I, a i c)
      let X : ℝ := ∑ c ∈ U, ∑ i ∈ I, a i c
      have hkR : (1:ℝ) ≤ (k:ℝ) := by exact_mod_cast hk
      have hk0 : 0 < (k:ℝ) := zero_lt_one.trans_le hkR
      have hlog := Real.log_nonneg hkR
      have hU0 : 0 < (U.card:ℝ) := lt_of_lt_of_le (mul_pos (by norm_num) hk0) hU
      have hUne : U.Nonempty := Finset.card_pos.mp (by exact_mod_cast hU0)
      have hm (i : ι) (hi : i ∈ I) : (101:ℝ) ≤ m i := by dsimp [m]; exact_mod_cast hL i hi
      have hrow (i : ι) (hi : i ∈ I) : (∑ c ∈ U, a i c) ≤ (101/100:ℝ) := by
        have hcN : (U.filter (fun c => c ∈ L i)).card ≤ (L i).card :=
          Finset.card_le_card (fun c hc => (Finset.mem_filter.mp hc).2)
        have hc : ((U.filter (fun c => c ∈ L i)).card:ℝ) ≤ m i := by dsimp [m]; exact_mod_cast hcN
        have hd : 0 < m i-1 := by linarith [hm i hi]
        simp only [a, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        rw [show ((U.filter (fun c => c ∈ L i)).card:ℝ) * (1/(m i-1)) =
              ((U.filter (fun c => c ∈ L i)).card:ℝ)/(m i-1) by ring]
        exact (div_le_iff₀ hd).2 (by nlinarith only [hm i hi,hc])
      have hX : X ≤ (101/100:ℝ)*(I.card:ℝ) := by
        dsimp [X]
        rw [Finset.sum_comm]
        calc
          _ ≤ ∑ _i ∈ I, (101/100:ℝ) := Finset.sum_le_sum hrow
          _ = _ := by simp [mul_comm]
      have hXX : X ≤ (19/20:ℝ)*Real.log (k:ℝ)*(U.card:ℝ) := by
        calc
          _ ≤ (101/100:ℝ)*(I.card:ℝ) := hX
          _ ≤ (101/100:ℝ)*((9/10:ℝ)*(k:ℝ)*Real.log (k:ℝ)) :=
            mul_le_mul_of_nonneg_left hI (by norm_num)
          _ ≤ (19/20:ℝ)*Real.log (k:ℝ)*((49/50:ℝ)*(k:ℝ)) := by
            nlinarith only [mul_nonneg hk0.le hlog]
          _ ≤ _ := mul_le_mul_of_nonneg_left hU (mul_nonneg (by norm_num) hlog)
      have hmean : -(19/20:ℝ)*Real.log (k:ℝ) ≤ (∑ c ∈ U, f c)/(U.card:ℝ) := by
        apply (le_div_iff₀ hU0).2
        simp only [f, Finset.sum_neg_distrib]
        change -(19/20:ℝ)*Real.log (k:ℝ)*(U.card:ℝ) ≤ -X
        nlinarith only [hXX]
      have hprod (c : Fin k) : Real.exp (f c) ≤
          ∏ i ∈ I, if c ∈ L i then 1-1/((L i).card:ℝ) else 1 := by
        simp only [f, ← Finset.sum_neg_distrib, Real.exp_sum]
        apply Finset.prod_le_prod₀
        · intro i hi
          exact (Real.exp_pos _).le
        · intro i hi
          by_cases hmem : c ∈ L i
          · simp only [a, if_pos hmem]
            change Real.exp (-(1/(m i-1))) ≤ 1-1/m i
            have hv : 1 < m i := by linarith [hm i hi]
            have hv0 : 0 < m i := by linarith
            have hp : 0 < 1-1/m i := sub_pos.mpr ((div_lt_iff₀ hv0).2 (by simpa using hv))
            rw [← Real.exp_log hp]
            apply Real.exp_le_exp.mpr
            convert pm1011_log_miss (m i) hv using 1 <;> ring
          · simp [a,hmem]
      have hpow : (k:ℝ)*Real.exp (-(19/20:ℝ)*Real.log (k:ℝ)) = (k:ℝ)^(1/20:ℝ) := by
        calc
          _ = Real.exp (Real.log (k:ℝ))*Real.exp (-(19/20:ℝ)*Real.log (k:ℝ)) :=
            congrArg (fun x : ℝ => x * Real.exp (-(19/20:ℝ)*Real.log (k:ℝ))) (Real.exp_log hk0).symm
          _ = _ := by rw [←Real.exp_add,Real.rpow_def_of_pos hk0]; congr 1; ring
      calc
        _ = ((49/50:ℝ)*(k:ℝ))*Real.exp (-(19/20:ℝ)*Real.log (k:ℝ)) := by rw [mul_assoc,hpow]
        _ ≤ (U.card:ℝ)*Real.exp (-(19/20:ℝ)*Real.log (k:ℝ)) :=
          mul_le_mul_of_nonneg_right hU (Real.exp_pos _).le
        _ ≤ (U.card:ℝ)*Real.exp ((∑ c ∈ U, f c)/(U.card:ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmean) hU0.le
        _ ≤ ∑ c ∈ U, Real.exp (f c) := pm1011_exp_jensen U hUne f
        _ ≤ _ := Finset.sum_le_sum (fun c _ => hprod c)


    have p1011_missing_sum {ι C : Type} [Fintype ι] [Fintype C]
        [DecidableEq C] (L : ι → Finset C) (U : Finset C) :
        (by classical exact
          (∑ g : ((i : ι) → ↥(L i)), ((U.filter fun a => ∀ i, a ≠ (g i).val).card)) =
            ∑ a ∈ U, ∏ i, ((L i).erase a).card) := by
      classical
      let P := (i : ι) → ↥(L i)
      have count (a : C) : (∑ g : P, if ∀ i, a ≠ (g i).val then 1 else 0) =
          ∏ i, ((L i).erase a).card := by
        let E : {g : P // ∀ i, a ≠ (g i).val} ≃ ((i : ι) → ↥((L i).erase a)) :=
          { toFun := fun g i => ⟨(g.val i).val, Finset.mem_erase.mpr
              ⟨(g.property i).symm, (g.val i).property⟩⟩
            invFun := fun g =>
              ⟨fun i => ⟨(g i).val, (Finset.mem_erase.mp (g i).property).2⟩,
                fun i => (Finset.mem_erase.mp (g i).property).1.symm⟩
            left_inv := fun g => Subtype.ext (funext fun i => Subtype.ext rfl)
            right_inv := fun g => funext fun i => Subtype.ext rfl }
        calc
          _ = (Finset.univ.filter fun g : P => ∀ i, a ≠ (g i).val).card := by
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
          _ = Fintype.card {g : P // ∀ i, a ≠ (g i).val} := by rw [Fintype.card_subtype]
          _ = _ := by rw [Fintype.card_congr E, Fintype.card_pi]; simp only [Fintype.card_coe]
      calc
        (∑ g : P, (U.filter fun a => ∀ i, a ≠ (g i).val).card) =
            ∑ g : P, ∑ a ∈ U, if ∀ i, a ≠ (g i).val then (1 : ℕ) else 0 := by
          apply Finset.sum_congr rfl
          intro g _
          rw [Finset.card_eq_sum_ones, Finset.sum_filter]
        _ = ∑ a ∈ U, ∑ g : P, if ∀ i, a ≠ (g i).val then (1 : ℕ) else 0 := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl (fun a _ => count a)

    have p1011_palette_fiber_mean {ι : Type} [Fintype ι] {k : ℕ}
        (L : ι → Finset (Fin k)) (hk : 1 ≤ k)
        (hI : (Fintype.card ι : ℝ) ≤ (9/10:ℝ)*k*Real.log k)
        (hsmall : ((Finset.univ.filter fun i => (L i).card ≤ 100).card : ℝ) ≤ (k : ℝ)/5000)
        (hpow : (100/49:ℝ) ≤ (k:ℝ)^(1/25:ℝ)) :
        (by classical exact
          (2*(k:ℝ)^(1/100:ℝ)) * (Fintype.card ((i : ι) → ↥(L i)) : ℝ) ≤
            ∑ g : (i : ι) → ↥(L i),
              (((Finset.univ : Finset (Fin k)).filter (fun a => ∀ i, a ≠ (g i).val)).card : ℝ)) := by
      classical
      let S : Finset ι := Finset.univ.filter (fun i => (L i).card ≤ 100)
      let I : Finset ι := Finset.univ.filter (fun i => 101 ≤ (L i).card)
      let B : Finset (Fin k) := S.biUnion L
      let U : Finset (Fin k) := Finset.univ \ B
      have hk0 : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hB : B.card ≤ S.card * 100 := by
        calc
          B.card ≤ ∑ i ∈ S, (L i).card := Finset.card_biUnion_le
          _ ≤ ∑ _i ∈ S, 100 := Finset.sum_le_sum (fun i hi => (Finset.mem_filter.mp hi).2)
          _ = _ := by simp [nsmul_eq_mul]
      have hBU : U.card + B.card = k := by
        have hEq : U.card = k - B.card := by simp [U, Finset.card_sdiff_of_subset]
        have hle : B.card ≤ k := by simpa using Finset.card_le_card (Finset.subset_univ B)
        omega
      have hBR : (B.card : ℝ) ≤ (S.card : ℝ)*100 := by exact_mod_cast hB
      have hBUR : (U.card : ℝ) + (B.card : ℝ) = (k : ℝ) := by exact_mod_cast hBU
      have hUr : (49/50:ℝ)*(k:ℝ) ≤ (U.card:ℝ) := by
        change (S.card : ℝ) ≤ (k:ℝ)/5000 at hsmall
        linarith only [hBR,hBUR,hsmall]
      have hIr : (I.card:ℝ) ≤ (9/10:ℝ)*(k:ℝ)*Real.log (k:ℝ) := by
        have hc : I.card ≤ Fintype.card ι := by
          simpa using Finset.card_le_card (Finset.subset_univ I)
        exact (show (I.card:ℝ) ≤ (Fintype.card ι:ℝ) by exact_mod_cast hc).trans hI
      let weight (a : Fin k) (i : ι) : ℝ :=
        if a∈L i then 1-1/((L i).card:ℝ) else 1
      have hfilter (a : Fin k) (ha : a∈U) :
          (∏ i : ι, weight a i) = ∏ i ∈ I, weight a i := by
        symm
        apply Finset.prod_eq_of_subset (Finset.subset_univ I)
        intro i _ hi
        have hs : i ∈ S := by
          have hh : ¬101 ≤ (L i).card := fun hh =>
            hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hh⟩)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        have hab : a ∉ B := (Finset.mem_sdiff.mp ha).2
        have hh : a ∉ L i := fun hm => hab (Finset.mem_biUnion.mpr ⟨i,hs,hm⟩)
        simp [weight,hh]
      have hj :
          (49/50:ℝ)*(k:ℝ)^(1/20:ℝ) ≤ ∑ a ∈ U, ∏ i ∈ I, weight a i :=
        pm1011_missing_colors I U L hk hIr hUr (fun i hi => (Finset.mem_filter.mp hi).2)
      have hp : (2*(k:ℝ)^(1/100:ℝ)) ≤ (49/50:ℝ)*(k:ℝ)^(1/20:ℝ) := by
        rw [show (1/20:ℝ)=(1/100:ℝ)+(1/25:ℝ) by norm_num, Real.rpow_add hk0]
        have hh := mul_le_mul_of_nonneg_left hpow
          (show 0 ≤ (49/50:ℝ)*(k:ℝ)^(1/100:ℝ) by positivity)
        nlinarith only [hh]
      let M : ℝ := Fintype.card ((i : ι) → ↥(L i))
      have hM : 0 ≤ M := Nat.cast_nonneg _
      have hMp : M = ∏ i : ι, ((L i).card : ℝ) := by
        dsimp [M]
        rw [Fintype.card_pi]
        push_cast
        simp only [Fintype.card_coe]
      have hterm (a : Fin k) (i : ι) :
          (((L i).erase a).card : ℝ) = ((L i).card : ℝ) * weight a i := by
        by_cases ha : a∈L i
        · have hpos : 1 ≤ (L i).card := Finset.card_pos.mpr ⟨a,ha⟩
          have hne : ((L i).card : ℝ) ≠ 0 := by exact_mod_cast (show (L i).card ≠ 0 by omega)
          simp only [weight, ite_eq_left ha, Finset.card_erase_of_mem ha, Nat.cast_sub hpos, Nat.cast_one]
          field_simp [hne] <;> ring
        · simp [weight,ha,Finset.erase_eq_of_notMem ha]
      have hsum :
          (∑ g : (i : ι) → ↥(L i), ((U.filter fun a => ∀ i, a ≠ (g i).val).card : ℝ)) =
            M * (∑ a ∈ U, ∏ i ∈ I, weight a i) := by
        calc
          _ = ∑ a ∈ U, ∏ i : ι, (((L i).erase a).card : ℝ) := by
            exact_mod_cast p1011_missing_sum L U
          _ = ∑ a ∈ U, M * (∏ i ∈ I, weight a i) := by
            apply Finset.sum_congr rfl
            intro a ha
            simp_rw [hterm a]
            rw [Finset.prod_mul_distrib, ← hMp, hfilter a ha]
          _ = _ := (Finset.mul_sum _ _ _).symm
      calc
        _ ≤ (∑ g : (i : ι) → ↥(L i), ((U.filter fun a => ∀ i, a ≠ (g i).val).card : ℝ)) := by
          rw [hsum, mul_comm (2*(k:ℝ)^(1/100:ℝ))]
          exact mul_le_mul_of_nonneg_left (hp.trans hj) hM
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro g _
          exact_mod_cast (Finset.card_le_card (fun a ha =>
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩))


    have p1011_colorable_from_first_moment {V : Type} [Fintype V]
        (G : SimpleGraph V) (k : ℕ) (hk : 1 ≤ k)
        (hscale : 900000 * Real.log (k : ℝ) ≤ (k : ℝ) ^ (1 / 100 : ℝ))
        (hpow : (100 / 49 : ℝ) ≤ (k : ℝ) ^ (1 / 25 : ℝ))
        (htf : G.CliqueFree 3)
        (hcap : ∀ v : V, ((G.neighborSet v).ncard : ℝ) ≤
          (9 / 10 : ℝ) * (k : ℝ) * Real.log (k : ℝ)) : G.Colorable k := by
      classical
      let ell : ℝ := (k : ℝ) ^ (1 / 100 : ℝ)
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      have hell : 0 < ell := Real.rpow_pos_of_pos hkpos _
      apply p1011_colorable_of_induced_growth G k ell hell
      intro s v hv _ hIH
      let t := s.erase v
      let N := p1011_live_neighbors G t v
      let Good : Finset (p1011ColorOn G k t) := Finset.univ.filter (fun c =>
        (((N.filter (fun u =>
          (p1011_free_at_erase t u.val (p1011_color_restrict_erase t u.val c)).card ≤ 100)).card) : ℝ)
          ≤ (k : ℝ) /5000)
      have hN : (N.card : ℝ) ≤ (9 / 10 : ℝ) * (k : ℝ) * Real.log (k : ℝ) := by
        have ha : (N.card : ℝ) ≤ ((G.neighborSet v).ncard : ℝ) := by
          exact_mod_cast p1011_live_neighbors_card G t v
        exact ha.trans (hcap v)
      have hb : 2 * (N.card : ℝ) * 100 ≤ ell * ((k : ℝ) /5000) := by
        calc
          _ ≤ 2 * ((9 / 10 : ℝ) * (k : ℝ) * Real.log (k : ℝ)) * 100 := by linarith only [hN]
          _ = (900000 * Real.log (k : ℝ)) * ((k : ℝ) /5000) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hscale (by positivity)
      have hm : p1011Count G k t ≤ 2 * (Good.card : ℝ) :=
        p1011_lowdegree_good_mass s v ell hell hkpos hIH hb
      have hgood : (2 * ell) * (Good.card : ℝ) ≤
          ∑ c ∈ Good, ((p1011_free_at_erase s v c).card : ℝ) := by
        apply p1011_graph_good_mean_from_palette s v ell
          (p1011_live_neighbors_independent G htf t v)
        intro L hsmall
        have hd : (Fintype.card ↥N : ℝ) ≤ (9 / 10 : ℝ) * (k : ℝ) * Real.log (k : ℝ) := by
          simpa only [Fintype.card_coe] using hN
        first
        | simpa only [ell] using p1011_palette_fiber_mean L hk hd hsmall hpow
        | convert p1011_palette_fiber_mean L hk hd hsmall hpow using 5 <;>
            first | rfl | exact Subsingleton.elim _ _
      exact p1011_graph_growth_of_good s v hv Good ell hell.le hm hgood
    filter_upwards [p1011_first_moment_thresholds] with k hk
    intro m G htf hbad
    by_contra! hn
    exact hbad (p1011_colorable_from_first_moment G k hk.1 hk.2.1 hk.2.2 htf
      (fun v => (hn v).le))

end ProofMeshHelpers
example : proofMeshFrozenType := @goal
end ProofMesh.Node_p1011_pm_high_degree09_20261209_v1
end
