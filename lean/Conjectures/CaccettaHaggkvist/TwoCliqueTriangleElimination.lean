import Mathlib

open scoped BigOperators

namespace TwoCliqueProof

private lemma trans_sink {V : Type} [Fintype V] (A : V → V → Prop)
    (hir : ∀ i, ¬ A i i) (hanti : ∀ u v, A u v → ¬ A v u) (K : Finset V)
    (hcl : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → A u v ∨ A v u)
    (htri : ∀ a b c, A a b → A b c → ¬ A c a)
    (hKne : K.Nonempty) :
    ∃ s ∈ K, ∀ k ∈ K, ¬ A s k := by
  classical
  let d : V → ℕ := fun u => (K.filter (fun v => A u v)).card
  have hd_inj : ∀ u ∈ K, ∀ v ∈ K, d u = d v → u = v := by
    intro u hu v hv hduv
    by_contra huv
    have hlt : ∀ x ∈ K, ∀ y ∈ K, A x y → d y < d x := by
      intro x hx y hy hxy
      have hsub : K.filter (fun w => A y w) ⊆ K.filter (fun w => A x w) := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwK, hyw⟩
        have hxw_ne : x ≠ w := fun h => hanti x y hxy (h ▸ hyw)
        have hxw_or : A x w ∨ A w x := hcl x hx w hwK (hxw_ne)
        exact Finset.mem_filter.mpr ⟨hwK, hxw_or.resolve_right (htri x y w hxy hyw)⟩
      have hssub : K.filter (fun w => A y w) ⊂ K.filter (fun w => A x w) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hsub, ?_⟩
        intro heq
        have hyin : y ∈ K.filter (fun w => A x w) := Finset.mem_filter.mpr ⟨hy, hxy⟩
        rw [← heq] at hyin
        exact hir y (Finset.mem_filter.mp hyin).2
      exact Finset.card_lt_card hssub
    rcases hcl u hu v hv huv with huv' | hvu'
    · have := hlt u hu v hv huv'; omega
    · have := hlt v hv u hu hvu'; omega
  have hd_lt : ∀ u ∈ K, d u < K.card := by
    intro u hu
    have hsub : K.filter (fun v => A u v) ⊆ K.erase u := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxK, hux⟩
      exact Finset.mem_erase.mpr ⟨fun hxu => hir u (hxu ▸ hux), hxK⟩
    have hcard := Finset.card_le_card hsub
    have hErase : (K.erase u).card = K.card - 1 := Finset.card_erase_of_mem hu
    have hpos : 0 < K.card := Finset.card_pos.mpr ⟨u, hu⟩
    dsimp [d]
    omega
  have hinj : Set.InjOn d (K : Set V) := fun u hu v hv h => hd_inj u hu v hv h
  have himg_card : (K.image d).card = K.card := Finset.card_image_of_injOn hinj
  have himg_sub : K.image d ⊆ Finset.range K.card := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    exact Finset.mem_range.mpr (hd_lt u hu)
  have hEq : K.image d = Finset.range K.card := by
    apply Finset.eq_of_subset_of_card_le himg_sub
    rw [Finset.card_range, himg_card]
  have h0mem : (0 : ℕ) ∈ K.image d := by
    rw [hEq, Finset.mem_range]
    exact Finset.card_pos.mpr hKne
  rcases Finset.mem_image.mp h0mem with ⟨s, hs, hd0⟩
  refine ⟨s, hs, ?_⟩
  intro k hk hsk
  have hkf : k ∈ K.filter (fun v => A s v) := Finset.mem_filter.mpr ⟨hk, hsk⟩
  have hpos : 0 < d s := Finset.card_pos.mpr ⟨k, hkf⟩
  omega

private lemma clique_bound {V : Type} [Fintype V] (A : V → V → Prop) [DecidableRel A] (r : ℕ)
    (hir : ∀ i, ¬ A i i) (hanti : ∀ u v, A u v → ¬ A v u) (K U : Finset V)
    (hcl : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → A u v ∨ A v u)
    (htri : ∀ a b c, A a b → A b c → ¬ A c a)
    (hUK : U ⊆ K)
    (hUcard : r ≤ U.card)
    (hout : ∀ u ∈ U, r ≤ (K.filter (fun v => A u v)).card) :
    2 * r ≤ K.card := by
  classical
  let d : V → ℕ := fun u => (K.filter (fun v => A u v)).card
  have hd_inj : ∀ u ∈ K, ∀ v ∈ K, d u = d v → u = v := by
    intro u hu v hv hduv
    by_contra huv
    have hlt : ∀ x ∈ K, ∀ y ∈ K, A x y → d y < d x := by
      intro x hx y hy hxy
      have hsub : K.filter (fun w => A y w) ⊆ K.filter (fun w => A x w) := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwK, hyw⟩
        have hxw_ne : x ≠ w := fun h => hanti x y hxy (h ▸ hyw)
        have hxw_or : A x w ∨ A w x := hcl x hx w hwK (hxw_ne)
        exact Finset.mem_filter.mpr ⟨hwK, hxw_or.resolve_right (htri x y w hxy hyw)⟩
      have hssub : K.filter (fun w => A y w) ⊂ K.filter (fun w => A x w) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨hsub, ?_⟩
        intro heq
        have hyin : y ∈ K.filter (fun w => A x w) := Finset.mem_filter.mpr ⟨hy, hxy⟩
        rw [← heq] at hyin
        exact hir y (Finset.mem_filter.mp hyin).2
      exact Finset.card_lt_card hssub
    rcases hcl u hu v hv huv with huv' | hvu'
    · have := hlt u hu v hv huv'; omega
    · have := hlt v hv u hu hvu'; omega
  have hd_lt : ∀ u ∈ K, d u < K.card := by
    intro u hu
    have hsub : K.filter (fun v => A u v) ⊆ K.erase u := by
      intro x hx
      rcases Finset.mem_filter.mp hx with ⟨hxK, hux⟩
      exact Finset.mem_erase.mpr ⟨fun hxu => hir u (hxu ▸ hux), hxK⟩
    have hcard := Finset.card_le_card hsub
    have hErase : (K.erase u).card = K.card - 1 := Finset.card_erase_of_mem hu
    have hpos : 0 < K.card := Finset.card_pos.mpr ⟨u, hu⟩
    dsimp [d]
    omega
  have hinj : Set.InjOn d (K : Set V) := fun u hu v hv h => hd_inj u hu v hv h
  have himgK_card : (K.image d).card = K.card := Finset.card_image_of_injOn hinj
  have himgK_sub : K.image d ⊆ Finset.range K.card := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    exact Finset.mem_range.mpr (hd_lt u hu)
  have himgK_eq : K.image d = Finset.range K.card := by
    apply Finset.eq_of_subset_of_card_le himgK_sub
    rw [Finset.card_range, himgK_card]
  have hrK : r ≤ K.card := le_trans hUcard (Finset.card_le_card hUK)
  have hSmall_sub : Finset.range r ⊆ K.image d := by
    intro x hx
    rw [Finset.mem_range] at hx
    rw [himgK_eq, Finset.mem_range]
    exact lt_of_lt_of_le hx hrK
  have hUimg_sub : U.image d ⊆ K.image d := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
    exact Finset.mem_image.mpr ⟨u, hUK hu, rfl⟩
  have hUimg_card : (U.image d).card = U.card := by
    have hinjU : Set.InjOn d (U : Set V) :=
      fun u hu v hv h => hd_inj u (hUK hu) v (hUK hv) h
    exact Finset.card_image_of_injOn hinjU
  have hdisj : Disjoint (Finset.range r) (U.image d) := by
    rw [Finset.disjoint_left]
    intro x hx hxU
    rw [Finset.mem_range] at hx
    rcases Finset.mem_image.mp hxU with ⟨u, hu, hxu⟩
    have hge : r ≤ d u := hout u hu
    rw [hxu] at hge
    omega
  have hunion_sub : (Finset.range r) ∪ (U.image d) ⊆ K.image d :=
    Finset.union_subset hSmall_sub hUimg_sub
  have hcard := Finset.card_le_card hunion_sub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_range, hUimg_card] at hcard
  omega

theorem main : (by
  classical
  exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Cycle : Rel → ℕ → Prop := fun A m =>
      ∃ f : Fin m → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r =>
      0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    let IsClique : Rel → Finset V → Prop := fun A K =>
      ∀ u ∈ K, ∀ v ∈ K, u ≠ v → A u v ∨ A v u
    let TwoCliques : Rel → Prop := fun A =>
      ∃ K1 K2 : Finset V, IsClique A K1 ∧ IsClique A K2 ∧ ∀ v : V, v ∈ K1 ∨ v ∈ K2
    ∀ A r, Prem A r → ¬ Cycle A 2 → ¬ Cycle A 3 → TwoCliques A → 4 * r ≤ Fintype.card V) := by
  classical
  intro V hV hNV
  intro Rel Out Cycle Prem IsClique TwoCliques
  intro A r hPrem hC2 hC3 hTwo
  rcases hPrem with ⟨hrpos, hir, houtdeg⟩
  have hAnti : ∀ u v : V, A u v → ¬ A v u := by
    intro u v huv hvu
    have huvne : u ≠ v := fun h => hir u (h ▸ huv)
    apply hC2
    refine ⟨fun i : Fin 2 => if i = 0 then u else v, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · exact absurd hij huvne
      · exact absurd hij.symm huvne
    · intro i
      fin_cases i <;> simp [huv, hvu]
  have hNoTri : ∀ a b c : V, A a b → A b c → ¬ A c a := by
    intro a b c hab hbc hca
    have habne : a ≠ b := fun h => hir a (h ▸ hab)
    have hbcne : b ≠ c := fun h => hir b (h ▸ hbc)
    have hacne : a ≠ c := fun h => hAnti a b hab (h ▸ hbc)
    apply hC3
    refine ⟨fun i : Fin 3 => if i = 0 then a else if i = 1 then b else c, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp at hij ⊢
      · exact absurd hij habne
      · exact absurd hij hacne
      · exact absurd hij.symm habne
      · exact absurd hij hbcne
      · exact absurd hij.symm hacne
      · exact absurd hij.symm hbcne
    · intro i
      fin_cases i <;> simp [hab, hbc, hca]
  rcases hTwo with ⟨K1, K2, hcl1, hcl2, hcover⟩
  let K2' : Finset V := K2 \ K1
  have hcl2' : IsClique A K2' := by
    intro u hu v hv huv
    exact hcl2 u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1 huv
  have hcover' : ∀ v : V, v ∈ K1 ∨ v ∈ K2' := by
    intro v
    rcases hcover v with hv1 | hv2
    · exact Or.inl hv1
    · by_cases hv1 : v ∈ K1
      · exact Or.inl hv1
      · exact Or.inr (Finset.mem_sdiff.mpr ⟨hv2, hv1⟩)
  have no_univ_clique : ∀ K : Finset V, (∀ v : V, v ∈ K) → IsClique A K → False := by
    intro K hK hcl
    have hKne : K.Nonempty := by
      rcases hNV with ⟨v⟩
      exact ⟨v, hK v⟩
    rcases trans_sink A hir hAnti K hcl hNoTri hKne with ⟨s, hsK, hs_sink⟩
    have hOutEmpty : Out A s = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro w hw
      exact hs_sink w (hK w) (Finset.mem_filter.mp hw).2
    have hd := houtdeg s
    rw [hOutEmpty] at hd
    simp at hd
    omega
  have hK1ne : K1.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply no_univ_clique K2
    · intro v
      rcases hcover v with hv1 | hv2
      · rw [hne] at hv1
        simp at hv1
      · exact hv2
    · exact hcl2
  have hK2'ne : K2'.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply no_univ_clique K1
    · intro v
      rcases hcover' v with hv1 | hv2
      · exact hv1
      · have hfalse : v ∈ (∅ : Finset V) := by simpa [hne] using hv2
        simp at hfalse
    · exact hcl1
  -- first clique sink
  rcases trans_sink A hir hAnti K1 hcl1 hNoTri hK1ne with ⟨s, hsK1, hs_sink⟩
  have hsOut_sub : Out A s ⊆ K2' := by
    intro u hu
    have hsu : A s u := (Finset.mem_filter.mp hu).2
    have huNotK1 : u ∉ K1 := fun hu1 => hs_sink u hu1 hsu
    rcases hcover' u with hu1 | hu2
    · exact absurd hu1 huNotK1
    · exact hu2
  have hs_back : ∀ u ∈ Out A s, ∀ k ∈ K1, ¬ A u k := by
    intro u hu k hk huk
    have hsu : A s u := (Finset.mem_filter.mp hu).2
    by_cases hks : k = s
    · subst k
      exact hAnti s u hsu huk
    · have hsk_or : A s k ∨ A k s := hcl1 s hsK1 k hk (fun h => hks h.symm)
      have hsk_not : ¬ A s k := hs_sink k hk
      have hks_pt : A k s := hsk_or.resolve_left hsk_not
      exact hNoTri k s u hks_pt hsu huk
  have hs_out_in_K2' : ∀ u ∈ Out A s, ∀ w : V, A u w → w ∈ K2' := by
    intro u hu w huw
    have hwNotK1 : w ∉ K1 := fun hw1 => hs_back u hu w hw1 huw
    rcases hcover' w with hw1 | hw2
    · exact absurd hw1 hwNotK1
    · exact hw2
  have hOutS_filt : Out A s = K2'.filter (fun w : V => A s w) := by
    apply Finset.ext
    intro w
    constructor
    · intro hw
      have hws : A s w := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨hsOut_sub hw, hws⟩
    · intro hw
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2⟩
  have hboundK2 : 2 * r ≤ K2'.card := by
    apply clique_bound (V := V) (A := A) (r := r) hir hAnti K2' (Out A s) hcl2' hNoTri hsOut_sub
    · simpa [hOutS_filt] using houtdeg s
    · intro u hu
      have hfilt : K2'.filter (fun w : V => A u w) = Out A u := by
        apply Finset.ext
        intro w
        constructor
        · intro hw
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2⟩
        · intro hw
          have huw : A u w := (Finset.mem_filter.mp hw).2
          exact Finset.mem_filter.mpr ⟨hs_out_in_K2' u hu w huw, huw⟩
      rw [hfilt]
      exact houtdeg u
  -- second clique sink
  rcases trans_sink A hir hAnti K2' hcl2' hNoTri hK2'ne with ⟨t, htK2', ht_sink⟩
  have htOut_sub : Out A t ⊆ K1 := by
    intro u hu
    have htu : A t u := (Finset.mem_filter.mp hu).2
    have huNotK2' : u ∉ K2' := fun hu1 => ht_sink u hu1 htu
    rcases hcover' u with hu1 | hu2
    · exact hu1
    · exact absurd hu2 huNotK2'
  have ht_back : ∀ u ∈ Out A t, ∀ k ∈ K2', ¬ A u k := by
    intro u hu k hk huk
    have htu : A t u := (Finset.mem_filter.mp hu).2
    by_cases hkt : k = t
    · subst k
      exact hAnti t u htu huk
    · have htk_or : A t k ∨ A k t := hcl2' t htK2' k hk (fun h => hkt h.symm)
      have htk_not : ¬ A t k := ht_sink k hk
      have hkt_pt : A k t := htk_or.resolve_left htk_not
      exact hNoTri k t u hkt_pt htu huk
  have ht_out_in_K1 : ∀ u ∈ Out A t, ∀ w : V, A u w → w ∈ K1 := by
    intro u hu w huw
    have hwNotK2' : w ∉ K2' := fun hw1 => ht_back u hu w hw1 huw
    rcases hcover' w with hw1 | hw2
    · exact hw1
    · exact absurd hw2 hwNotK2'
  have hboundK1 : 2 * r ≤ K1.card := by
    apply clique_bound (V := V) (A := A) (r := r) hir hAnti K1 (Out A t) hcl1 hNoTri htOut_sub
    · exact houtdeg t
    · intro u hu
      have hfilt : K1.filter (fun w : V => A u w) = Out A u := by
        apply Finset.ext
        intro w
        constructor
        · intro hw
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ w, (Finset.mem_filter.mp hw).2⟩
        · intro hw
          have huw : A u w := (Finset.mem_filter.mp hw).2
          exact Finset.mem_filter.mpr ⟨ht_out_in_K1 u hu w huw, huw⟩
      rw [hfilt]
      exact houtdeg u
  have hunion : K1 ∪ K2' = Finset.univ := by
    apply Finset.eq_univ_iff_forall.mpr
    intro v
    rcases hcover' v with hv | hv
    · exact Finset.mem_union_left _ hv
    · exact Finset.mem_union_right _ hv
  have hdisj : Disjoint K1 K2' := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx2).2 hx1
  have hcardV : Fintype.card V = K1.card + K2'.card := by
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj]
  omega
end TwoCliqueProof


theorem Conjectures.CaccettaHaggkvist.TwoCliqueTriangleElimination :
    (by
      classical
      exact ∀ (V : Type) [Fintype V] [Nonempty V],
    let Rel : Type := V → V → Prop
    let Out : Rel → V → Finset V := fun A v => Finset.univ.filter (A v)
    let Cycle : Rel → ℕ → Prop := fun A m =>
      ∃ f : Fin m → V, Function.Injective f ∧
        ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)
    let Prem : Rel → ℕ → Prop := fun A r =>
      0 < r ∧ (∀ i, ¬ A i i) ∧ ∀ i, r ≤ (Out A i).card
    let IsClique : Rel → Finset V → Prop := fun A K =>
      ∀ u ∈ K, ∀ v ∈ K, u ≠ v → A u v ∨ A v u
    let TwoCliques : Rel → Prop := fun A =>
      ∃ K1 K2 : Finset V, IsClique A K1 ∧ IsClique A K2 ∧ ∀ v : V, v ∈ K1 ∨ v ∈ K2
    ∀ A r, Prem A r → ¬ Cycle A 2 → ¬ Cycle A 3 → TwoCliques A → 4 * r ≤ Fintype.card V) := by
  classical
  exact TwoCliqueProof.main
