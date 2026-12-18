import Conjectures.WrittenOnTheWall.EvenShellTraceability.Source021

/- 本文件改编自 Ali Hamdan 及其署名贡献者的公开证明，调整文件布局与声明可见性；许可及完整致谢见入口文件。 -/
universe u
open Graph189Conditions

section
namespace OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R2
section Aux
open SimpleGraph OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
lemma h11 [Nontrivial V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hH : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G)
    (hn : 2 * secondSmallestDegree G + 3 ≤ Fintype.card V) : ∀ v, 2 ≤ G.degree v := by
  classical
  intro v
  by_contra hlt
  push Not at hlt
  have hpos : 0 < G.degree v := by
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨p⟩ := hconn.preconnected v w
    cases p with
    | nil => exact absurd rfl hw
    | cons h _ =>
      rw [← card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨_, (mem_neighborFinset _ _ _).mpr h⟩
  have h1 : G.degree v = 1 := by omega
  obtain ⟨c', hc', huniq⟩ := (G.degree_eq_one_iff_existsUnique_adj).mp h1
  have hdist : ∀ w, w ≠ v → G.dist v w = 1 + G.dist c' w := by
    intro w hw
    apply le_antisymm
    · have := hconn.dist_triangle (u := v) (v := c') (w := w)
      have h2 : G.dist v c' = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hc'
      omega
    · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist v w
      cases p with
      | nil => exact absurd rfl hw
      | @cons _ z _ h q =>
        have hz : z = c' := huniq z h
        subst hz
        have := SimpleGraph.dist_le q
        simp only [Walk.length_cons] at hp
        omega
  have key : ∀ w, Even (G.dist c' w) ↔ ¬ Even (G.dist v w) := by
    intro w
    by_cases hw : w = v
    · subst hw
      have : G.dist c' w = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hc'.symm
      simp [this]
    · rw [hdist w hw, Nat.even_iff, Nat.even_iff]
      omega
  have hsum : distEven G v + distEven G c' = Fintype.card V := by
    unfold distEven
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
      (fun w => Even (G.dist v w))
    simp only [key] at *
    rw [Finset.card_univ] at this
    simpa [key] using this
  have := hH v
  have := hH c'
  omega
lemma sigma_ge [Nontrivial V] [DecidableRel G.Adj] (h : ∀ v, 2 ≤ G.degree v) :
    2 ≤ secondSmallestDegree G := by
  have hlen : 1 < (degreeSequence G).length := by
    simp only [degreeSequence, Multiset.length_sort, Multiset.card_map, Finset.card_val,
      Finset.card_univ]
    exact Fintype.one_lt_card
  have hmem : secondSmallestDegree G ∈ degreeSequence G := by
    unfold secondSmallestDegree
    rw [List.getD_eq_getElem _ _ hlen]
    exact List.getElem_mem _
  simp only [degreeSequence, Multiset.mem_sort, Multiset.mem_map] at hmem
  obtain ⟨v, -, hv⟩ := hmem
  rw [← hv]; exact h v
lemma lemma4x [DecidableRel G.Adj] (hconn : G.Connected) (l : List V) (hne : l ≠ [])
    (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → (∀ v ∈ l, v ∈ l') → l'.length ≤ l.length)
    (hlt : l.length < Fintype.card V) (h2 : 2 ≤ l.length) :
    (∀ y, G.Adj (l.head hne) y → y ∈ l) ∧ (∀ y, G.Adj (l.getLast hne) y → y ∈ l) ∧
      G.degree (l.head hne) + G.degree (l.getLast hne) + 1 ≤ l.length ∧
      (∀ j, j + 1 < l.length → G.Adj (l.head hne) (l.getD (j + 1) (l.head hne)) →
        ¬ G.Adj (l.getD j (l.head hne)) (l.getLast hne)) ∧
      G.degree (l.head hne) ≤ ((Finset.range (l.length - 1)).filter
        (fun j => G.Adj (l.head hne) (l.getD (j + 1) (l.head hne)))).card ∧
      G.degree (l.getLast hne) ≤ ((Finset.range (l.length - 1)).filter
        (fun j => G.Adj (l.getD j (l.head hne)) (l.getLast hne))).card := by
  classical
  set n := Fintype.card V with hn
  have hlnd := hnd
  have hlch := hch
  set q0 := l.head hne
  set z := l.getLast hne
  have ext_head : ∀ y, G.Adj q0 y → y ∈ l := by
    intro y hy
    by_contra hyl
    have := hmax (y :: l) (List.nodup_cons.2 ⟨hyl, hlnd⟩)
      (List.IsChain.cons_of_ne_nil hne hlch ((hy).symm))
      (fun v hv => List.mem_cons_of_mem _ hv)
    simp only [List.length_cons] at this
    omega
  have ext_last : ∀ y, G.Adj z y → y ∈ l := by
    intro y hy
    by_contra hyl
    have hch : (l ++ [y]).IsChain G.Adj := by
      refine List.isChain_append.2 ⟨hlch, List.isChain_singleton _, ?_⟩
      intro x hx y' hy'
      rw [List.getLast?_eq_some_getLast hne] at hx
      simp at hx hy'
      subst hx hy'
      exact hy
    have hnd : (l ++ [y]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hlnd, List.nodup_singleton _, ?_⟩
      intro a ha b hb
      simp at hb
      subst hb
      rintro rfl
      exact hyl ha
    have := hmax _ hnd hch (fun v hv => List.mem_append_left _ hv)
    simp only [List.length_append, List.length_singleton] at this
    omega
  have hl_ne := hne
  set m := l.length with hm
  have hq0 : l.getD 0 q0 = q0 := getD_zero l hl_ne q0
  have hz : l.getD (m - 1) q0 = z := getD_last l hl_ne q0
  have htwo : 2 ≤ m := h2
  have hneEnds : q0 ≠ z := by
    intro he
    have ieq : l[0]'(by omega) = l[m-1]'(by omega) := by
      rw [← List.getD_eq_getElem (d := q0), ← List.getD_eq_getElem (d := q0), hq0, hz]
      exact he
    have hh := hlnd.getElem_inj_iff.mp ieq
    omega
  let S := (Finset.range (m - 1)).filter (fun j => G.Adj q0 (l.getD (j + 1) q0))
  let T := (Finset.range (m - 1)).filter (fun j => G.Adj (l.getD j q0) z)
  have hS : G.degree q0 ≤ S.card := by
    rw [← card_neighborFinset_eq_degree]
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := S)
      (f := fun j => l.getD (j + 1) q0))
    intro y hy
    rw [mem_neighborFinset] at hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (ext_head y hy)
    have hk0 : k ≠ 0 := by
      rintro rfl
      apply hy.ne
      rw [← List.getD_eq_getElem (d := q0), hq0]
    rw [Finset.mem_image]
    refine ⟨k - 1, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rw [show k - 1 + 1 = k by omega, List.getD_eq_getElem _ _ hk]
      exact hy
    · rw [show k - 1 + 1 = k by omega, List.getD_eq_getElem _ _ hk]
  have hT : G.degree z ≤ T.card := by
    rw [← card_neighborFinset_eq_degree]
    refine le_trans (Finset.card_le_card ?_) (Finset.card_image_le (s := T)
      (f := fun j => l.getD j q0))
    intro y hy
    rw [mem_neighborFinset] at hy
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (ext_last y hy)
    have hkm : k ≠ m - 1 := by
      rintro rfl
      apply hy.ne
      rw [← List.getD_eq_getElem (d := q0), hz]
    rw [Finset.mem_image]
    refine ⟨k, ?_, List.getD_eq_getElem _ _ hk⟩
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [List.getD_eq_getElem _ _ hk]
    exact (hy).symm
  have hdisj : ∀ j, j ∈ S → j ∈ T → False := by
    intro j hjS hjT
    rw [Finset.mem_filter, Finset.mem_range] at hjS hjT
    obtain ⟨hjm, hA⟩ := hjS
    obtain ⟨-, hB⟩ := hjT
    set c := l.take (j + 1) ++ (l.drop (j + 1)).reverse with hcdef
    have hperm : c.Perm l := by
      have := (List.Perm.append_left (l.take (j + 1)) (List.reverse_perm (l.drop (j + 1))))
      rw [List.take_append_drop] at this
      exact this
    have hcnd : c.Nodup := hperm.nodup_iff.mpr hlnd
    have hj1 : j < m := by omega
    have hj2 : j + 1 < m := by omega
    have e1 : (l.take (j + 1)).getLast? = some (l.getD j q0) := by
      rw [List.getLast?_take, List.getD_eq_getElem _ _ hj1]
      simp [List.getElem?_eq_getElem hj1]
    have e2 : (l.drop (j + 1)).reverse.head? = some z := by
      rw [List.head?_reverse, List.getLast?_drop, if_neg (by omega), List.getLast?_eq_some_getLast hl_ne]
    have e3 : c.getLast? = some (l.getD (j + 1) q0) := by
      rw [hcdef, List.getLast?_append, List.getLast?_reverse, List.head?_drop,
        List.getElem?_eq_getElem hj2, List.getD_eq_getElem _ _ hj2]
      rfl
    have e4 : c.head? = some q0 := by
      rw [hcdef, List.head?_append, List.head?_take]
      simp [List.head?_eq_some_head hl_ne, q0]
    have hcyc : c.IsChain G.Adj ∧ ∀ a ∈ c.getLast?, ∀ b ∈ c.head?, G.Adj a b := by
      refine ⟨List.isChain_append.2 ⟨hlch.take _, ?_, ?_⟩, ?_⟩
      · rw [List.isChain_reverse]
        exact (hlch.drop _).imp (fun a b h => h.symm)
      · intro x hx y hy
        rw [e1] at hx
        rw [e2] at hy
        simp at hx hy
        subst hx hy
        exact hB
      · intro a ha b hb
        rw [e3] at ha
        rw [e4] at hb
        simp at ha hb
        subst ha hb
        exact (hA).symm
    have hall : ∀ w, w ∈ l := by
      intro w
      by_contra hw
      obtain ⟨p⟩ := hconn q0 w
      obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {x | x ∈ l} (List.head_mem hl_ne) hw
      have hqc : d.fst ∈ c := hperm.mem_iff.mpr hd1
      obtain ⟨c', hc'p, hc'ch, hc'h⟩ := rot hcyc hqc
      have hnd' : (d.snd :: c').Nodup := by
        refine List.nodup_cons.2 ⟨?_, (hc'p.trans hperm).nodup_iff.mpr hlnd⟩
        intro hmem
        exact hd2 ((hc'p.trans hperm).mem_iff.mp hmem)
      have hch' : (d.snd :: c').IsChain G.Adj := by
        refine List.isChain_cons.2 ⟨?_, hc'ch⟩
        intro y hy
        rw [hc'h] at hy
        simp at hy
        subst hy
        exact (d.adj).symm
      have := hmax _ hnd' hch' (fun v hv => List.mem_cons_of_mem _
        ((hc'p.trans hperm).mem_iff.mpr hv))
      rw [List.length_cons, (hc'p.trans hperm).length_eq] at this
      omega
    have hmn' : m = n := by
      have h1 : l.toFinset = Finset.univ := by
        ext w
        simp [hall w]
      have h2 := List.toFinset_card_of_nodup hlnd
      rw [h1, Finset.card_univ] at h2
      omega
    omega
  have hdisj' : Disjoint S T := Finset.disjoint_left.mpr (fun j h1 h2 => hdisj j h1 h2)
  have hsub : S ∪ T ⊆ Finset.range (m - 1) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (Finset.mem_filter.mp hx).1
    · exact (Finset.mem_filter.mp hx).1
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj', Finset.card_range] at hcard
  refine ⟨ext_head, ext_last, by omega, ?_, hS, hT⟩
  intro j hj hA hB
  apply hdisj j
  · simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hA⟩
  · simp only [T, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hB⟩
lemma longer_of_perm_x (l : List V) (hnd : l.Nodup)
    (hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → (∀ v ∈ l, v ∈ l') → l'.length ≤ l.length)
    (y : V) (hy : y ∉ l) {c : List V} (hc : c.Perm (y :: l)) (hch : c.IsChain G.Adj) : False := by
  have hnd' : c.Nodup := hc.nodup_iff.mpr (List.nodup_cons.2 ⟨hy, hnd⟩)
  have := hmax c hnd' hch (fun v hv => hc.mem_iff.mpr (List.mem_cons_of_mem _ hv))
  rw [hc.length_eq] at this
  simp only [List.length_cons] at this
  omega
lemma no_insert_x (l : List V) (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → (∀ v ∈ l, v ∈ l') → l'.length ≤ l.length)
    (y : V) (hy : y ∉ l) (k : ℕ) (hk0 : 0 < k) (hk : k < l.length)
    (h1 : G.Adj (l[k - 1]'(by omega)) y) (h2 : G.Adj y (l[k]'hk)) : False := by
  refine longer_of_perm_x l hnd hmax y hy (c := l.take k ++ y :: l.drop k)
    (List.perm_middle.trans ?_) ?_
  · rw [List.take_append_drop]
  · refine List.isChain_append.2 ⟨hch.take _, ?_, ?_⟩
    · refine List.isChain_cons.2 ⟨?_, hch.drop _⟩
      intro z hz
      rw [List.head?_drop, List.getElem?_eq_getElem hk] at hz
      simp only [Option.mem_def, Option.some.injEq] at hz
      subst hz
      exact h2
    · intro x hx z hz
      rw [List.getLast?_take, if_neg (by omega)] at hx
      simp only [List.getElem?_eq_getElem (by omega : k - 1 < l.length), Option.some_or,
        Option.mem_def, Option.some.injEq] at hx
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
      subst hx hz
      exact h1
lemma lemma5abx [DecidableRel G.Adj] (hconn : G.Connected) (l : List V) (hne : l ≠ [])
    (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → (∀ v ∈ l, v ∈ l') → l'.length ≤ l.length)
    (y : V) (hy : y ∉ l) (j : ℕ) (hj : j < l.length) (hadj : G.Adj y (l.getD j y)) :
    0 < j ∧ j + 1 < l.length ∧ ¬ G.Adj y (l.getD (j + 1) y) ∧ ¬ G.Adj y (l.getD (j - 1) y) ∧
      ¬ G.Adj (l.head hne) (l.getD (j + 1) y) ∧ ¬ G.Adj (l.getLast hne) (l.getD (j - 1) y) := by
  have hjd : l.getD j y = l[j] := List.getD_eq_getElem _ _ hj
  rw [hjd] at hadj
  have hlast : l.getLast hne = l[l.length - 1]'(by omega) := List.getLast_eq_getElem _
  have hhead : l.head hne = l[0]'(by omega) := by
    cases l with
    | nil => exact absurd rfl hne
    | cons a t => rfl
  have h0 : 0 < j := by
    by_contra h
    have hj0 : j = 0 := by omega
    subst hj0
    refine longer_of_perm_x l hnd hmax y hy (c := y :: l) (List.Perm.refl _) ?_
    refine List.IsChain.cons_of_ne_nil hne hch ?_
    rw [hhead]
    exact hadj
  have h1 : j + 1 < l.length := by
    by_contra h
    have hjl : j = l.length - 1 := by omega
    subst hjl
    refine longer_of_perm_x l hnd hmax y hy (c := l ++ [y]) (List.perm_append_comm.trans (List.Perm.refl _)) ?_
    refine List.isChain_append.2 ⟨hch, List.isChain_singleton _, ?_⟩
    intro x hx y' hy'
    rw [List.getLast?_eq_some_getLast hne] at hx
    simp at hx hy'
    subst hx hy'
    rw [hlast]
    exact hadj.symm
  refine ⟨h0, h1, ?_, ?_, ?_, ?_⟩
  · rw [List.getD_eq_getElem _ _ h1]
    intro hadj2
    exact no_insert_x l hnd hch hmax y hy (j + 1) (by omega) h1 (by simpa using hadj.symm) hadj2
  · rw [List.getD_eq_getElem _ _ (by omega : j - 1 < l.length)]
    intro hadj2
    exact no_insert_x l hnd hch hmax y hy j h0 hj hadj2.symm hadj
  · rw [List.getD_eq_getElem _ _ h1, hhead]
    intro hadj2
    refine longer_of_perm_x l hnd hmax y hy
      (c := y :: ((l.take (j + 1)).reverse ++ l.drop (j + 1))) ?_ ?_
    · refine List.Perm.cons _ ?_
      exact ((List.reverse_perm _).append_right _).trans (by rw [List.take_append_drop])
    · refine List.isChain_cons.2 ⟨?_, ?_⟩
      · intro z hz
        rw [List.head?_append, List.head?_reverse] at hz
        have e : (l.take (j + 1)).getLast? = some l[j] := by
          rw [List.getLast?_take]
          simp [List.getElem?_eq_getElem hj]
        rw [e] at hz
        simp only [Option.some_or, Option.mem_def, Option.some.injEq] at hz
        subst hz
        exact hadj.symm.symm
      · refine List.isChain_append.2 ⟨?_, hch.drop _, ?_⟩
        · rw [List.isChain_reverse]
          exact (hch.take _).imp (fun a b h => h.symm)
        · intro x hx z hz
          rw [List.getLast?_reverse] at hx
          rw [List.head?_drop, List.getElem?_eq_getElem h1] at hz
          simp only [Option.mem_def, Option.some.injEq] at hx hz
          subst hz
          have : (l.take (j + 1)).head? = some l[0] := by
            rw [List.head?_take, if_neg (by omega), List.head?_eq_some_head hne, hhead]
          rw [this] at hx
          simp only [Option.some.injEq] at hx
          subst hx
          exact hadj2
  · rw [List.getD_eq_getElem _ _ (by omega : j - 1 < l.length), hlast]
    intro hadj2
    refine longer_of_perm_x l hnd hmax y hy
      (c := (l.take j ++ (l.drop j).reverse) ++ [y]) ?_ ?_
    · refine List.perm_append_singleton _ _ |>.trans (List.Perm.cons _ ?_)
      exact (List.Perm.append_left _ (List.reverse_perm _)).trans (by rw [List.take_append_drop])
    · have e1 : (l.take j).getLast? = some l[j - 1] := by
        rw [List.getLast?_take, if_neg (by omega)]
        simp [List.getElem?_eq_getElem (by omega : j - 1 < l.length)]
      have e2 : (l.drop j).reverse.head? = some l[l.length - 1] := by
        rw [List.head?_reverse, List.getLast?_drop, if_neg (by omega),
          List.getLast?_eq_some_getLast hne, hlast]
      refine List.isChain_append.2 ⟨?_, List.isChain_singleton _, ?_⟩
      · refine List.isChain_append.2 ⟨hch.take _, ?_, ?_⟩
        · rw [List.isChain_reverse]
          exact (hch.drop _).imp (fun a b h => h.symm)
        · intro x hx z hz
          rw [e1] at hx
          rw [e2] at hz
          simp only [Option.mem_def, Option.some.injEq] at hx hz
          subst hx hz
          exact hadj2.symm
      · intro x hx z hz
        simp at hz
        subst hz
        have e3 : (l.take j ++ (l.drop j).reverse).getLast? = some l[j] := by
          rw [List.getLast?_append, List.getLast?_reverse, List.head?_drop,
            List.getElem?_eq_getElem hj]
          rfl
        rw [e3] at hx
        simp only [Option.mem_def, Option.some.injEq] at hx
        subst hx
        exact hadj.symm
lemma exists_longest_x0 [DecidableRel G.Adj] (x₀ : V) :
    ∃ l : List V, l ≠ [] ∧ l.Nodup ∧ l.IsChain G.Adj ∧ x₀ ∈ l ∧
      ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → x₀ ∈ l' → l'.length ≤ l.length := by
  classical
  let PP : ℕ → Prop := fun k => ∃ l : List V, (l.Nodup ∧ l.IsChain G.Adj ∧ x₀ ∈ l) ∧ l.length = k
  have h1 : PP 1 := ⟨[x₀], ⟨by simp, List.isChain_singleton _, by simp⟩, rfl⟩
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨x₀⟩
  obtain ⟨l, ⟨hlnd, hlch, hlx⟩, hlM⟩ := Nat.findGreatest_spec (P := PP) hpos h1
  have hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → x₀ ∈ l' →
      l'.length ≤ Nat.findGreatest PP (Fintype.card V) :=
    fun l' a b c => Nat.le_findGreatest a.length_le_card ⟨l', ⟨a, b, c⟩, rfl⟩
  exact ⟨l, List.ne_nil_of_mem hlx, hlnd, hlch, hlx, fun l' a b c => hlM ▸ hmax l' a b c⟩
lemma chain_rev {l : List V} (h : l.IsChain G.Adj) : l.reverse.IsChain G.Adj := by
  rw [List.isChain_reverse]
  exact h.imp (fun a b h => h.symm)
lemma rot_head [DecidableRel G.Adj] (x₀ : V) (hδ : ∀ v, 2 ≤ G.degree v) (l : List V)
    (hne : l ≠ []) (hnd : l.Nodup) (hch : l.IsChain G.Adj) (hx : x₀ ∈ l)
    (hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → x₀ ∈ l' → l'.length ≤ l.length)
    (hh : l.head hne = x₀) :
    ∃ l' : List V, ∃ h : l' ≠ [], l'.Nodup ∧ l'.IsChain G.Adj ∧ x₀ ∈ l' ∧
      l'.length = l.length ∧ l'.head h ≠ x₀ ∧ l'.getLast h ≠ x₀ := by
  classical
  cases l with
  | nil => exact absurd rfl hne
  | cons a t =>
    have hax : a = x₀ := hh
    subst hax
    have hxt : a ∉ t := (List.nodup_cons.mp hnd).1
    have hnt : t.Nodup := (List.nodup_cons.mp hnd).2
    have hnbr : ∀ y, G.Adj a y → y ∈ t := by
      intro y hy
      by_contra hyt
      have hyl : y ∉ a :: t := by
        simp only [List.mem_cons, not_or]
        exact ⟨hy.ne.symm, hyt⟩
      have := hmax (y :: a :: t) (List.nodup_cons.2 ⟨hyl, hnd⟩)
        (List.IsChain.cons_of_ne_nil hne hch hy.symm) (by simp)
      simp only [List.length_cons] at this
      omega
    have hcard : 1 < (G.neighborFinset a).card := by
      rw [card_neighborFinset_eq_degree]; have := hδ a; omega
    cases t with
    | nil =>
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (G.neighborFinset a).card)
      simpa using hnbr y ((mem_neighborFinset _ _ _).mp hy)
    | cons u t' =>
      obtain ⟨w, hw, hwu⟩ := Finset.exists_mem_ne hcard u
      have hwadj : G.Adj a w := (mem_neighborFinset _ _ _).mp hw
      have hwt : w ∈ u :: t' := hnbr w hwadj
      obtain ⟨A, B, hAB⟩ := List.append_of_mem hwt
      have hA : A ≠ [] := by
        rintro rfl
        simp only [List.nil_append, List.cons.injEq] at hAB
        exact hwu hAB.1.symm
      have hch' : (A ++ w :: B).IsChain G.Adj := by
        rw [← hAB]; exact (List.isChain_cons.mp hch).2
      rw [List.isChain_append] at hch'
      have hlink : ∀ y ∈ A.head?, G.Adj a y := by
        intro y hy
        have hAh : (u :: t').head? = A.head? := by
          rw [hAB]
          cases A with
          | nil => exact absurd rfl hA
          | cons a1 A' => rfl
        exact (List.isChain_cons.mp hch).1 y (by rw [hAh]; exact hy)
      have hperm : (A.reverse ++ a :: w :: B).Perm (a :: u :: t') := by
        rw [List.perm_iff_count]
        intro z
        have h2 : (u :: t') = A ++ w :: B := hAB
        rw [h2]
        simp [List.count_cons, List.count_append]
        omega
      have hnd' : (A.reverse ++ a :: w :: B).Nodup := hperm.nodup_iff.mpr hnd
      refine ⟨A.reverse ++ a :: w :: B, by simp, hnd', ?_, by simp, hperm.length_eq, ?_, ?_⟩
      · rw [List.isChain_append]
        refine ⟨chain_rev hch'.1, ?_, ?_⟩
        · exact List.isChain_cons.mpr ⟨fun y hy => by
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
            subst hy; exact hwadj, hch'.2.1⟩
        · intro x hx y hy
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
          subst hy
          rw [List.getLast?_reverse] at hx
          exact (hlink x hx).symm
      · have hxA : a ∉ A := fun h => hxt (by rw [hAB]; exact List.mem_append_left _ h)
        intro hh2
        have hmem : (A.reverse ++ a :: w :: B).head (by simp) ∈ A.reverse := by
          rw [List.head_append_of_ne_nil (by simpa using hA)]
          exact List.head_mem _
        rw [hh2] at hmem
        exact hxA (List.mem_reverse.mp hmem)
      · intro hh2
        have hg := List.getLast_eq_getElem (l := A.reverse ++ a :: w :: B) (by simp)
        have hi : (A.reverse ++ a :: w :: B)[A.reverse.length]'(by simp) = a := by
          rw [List.getElem_append_right (by omega)]; simp
        have hinj := (List.Nodup.getElem_inj_iff hnd').mp (hi.trans (hh2.symm.trans hg))
        simp at hinj
lemma h18 [DecidableRel G.Adj] (hconn : G.Connected) (x₀ : V) (hδ : ∀ v, 2 ≤ G.degree v)
    (hlt : ∀ l : List V, l.Nodup → l.IsChain G.Adj → x₀ ∈ l → l.length < Fintype.card V) :
    ∃ l : List V, ∃ h : l ≠ [], l.Nodup ∧ l.IsChain G.Adj ∧ x₀ ∈ l ∧
      l.head h ≠ x₀ ∧ l.getLast h ≠ x₀ ∧
      (∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → x₀ ∈ l' → l'.length ≤ l.length) := by
  obtain ⟨l, hne, hnd, hch, hx, hmax⟩ := exists_longest_x0 (G := G) x₀
  by_cases h1 : l.head hne = x₀
  · obtain ⟨l', h', hnd', hch', hx', hlen, h2, h3⟩ :=
      rot_head x₀ hδ l hne hnd hch hx hmax h1
    exact ⟨l', h', hnd', hch', hx', h2, h3, fun l'' a b c => (hmax l'' a b c).trans hlen.ge⟩
  by_cases h2 : l.getLast hne = x₀
  · have hrne : l.reverse ≠ [] := by simpa using hne
    have hhead : l.reverse.head hrne = x₀ := by
      rw [List.head_reverse]; exact h2
    have hmaxr : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → x₀ ∈ l' →
        l'.length ≤ l.reverse.length := by
      intro l' a b c; rw [List.length_reverse]; exact hmax l' a b c
    obtain ⟨l', h', hnd', hch', hx', hlen, h3, h4⟩ :=
      rot_head x₀ hδ l.reverse hrne (List.nodup_reverse.mpr hnd) (chain_rev hch)
        (List.mem_reverse.mpr hx) hmaxr hhead
    exact ⟨l', h', hnd', hch', hx', h3, h4, fun l'' a b c => (hmaxr l'' a b c).trans hlen.ge⟩
  · exact ⟨l, hne, hnd, hch, hx, h1, h2, hmax⟩
lemma Cadre.hmax_sup [Nontrivial V] [DecidableRel G.Adj] {x₀ : V} {l : List V}
    (hconn : G.Connected) (hb : ∀ c : V, (G.induce {x | x ≠ c}).Connected)
    (hH : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G)
    (hmin : ∀ v, G.degree x₀ ≤ G.degree v)
    (hx0 : ∀ v, v ≠ x₀ → secondSmallestDegree G ≤ G.degree v)
    (hδ : ∀ v, 2 ≤ G.degree v) (hne : l ≠ []) (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hmem : x₀ ∈ l) (hhd : l.head hne ≠ x₀) (hlast : l.getLast hne ≠ x₀)
    (hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → x₀ ∈ l' → l'.length ≤ l.length)
    (hlt : l.length < Fintype.card V) :
    ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → (∀ v ∈ l, v ∈ l') → l'.length ≤ l.length := by
  intro l' h1 h2 h3
  exact hmax l' h1 h2 (h3 x₀ hmem)
lemma Cadre.reverse [Nontrivial V] [DecidableRel G.Adj] {x₀ : V} {l : List V}
    (hconn : G.Connected) (hb : ∀ c : V, (G.induce {x | x ≠ c}).Connected)
    (hH : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G)
    (hmin : ∀ v, G.degree x₀ ≤ G.degree v)
    (hx0 : ∀ v, v ≠ x₀ → secondSmallestDegree G ≤ G.degree v)
    (hδ : ∀ v, 2 ≤ G.degree v) (hne : l ≠ []) (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hmem : x₀ ∈ l) (hhd : l.head hne ≠ x₀) (hlast : l.getLast hne ≠ x₀)
    (hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → x₀ ∈ l' → l'.length ≤ l.length)
    (hlt : l.length < Fintype.card V) :
    ∃ hne' : l.reverse ≠ [], l.reverse.Nodup ∧ l.reverse.IsChain G.Adj ∧ x₀ ∈ l.reverse ∧
      l.reverse.head hne' ≠ x₀ ∧ l.reverse.getLast hne' ≠ x₀ ∧
      (∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → x₀ ∈ l' → l'.length ≤ l.reverse.length) ∧
      l.reverse.length < Fintype.card V := by
  have hne' : l.reverse ≠ [] := by simpa using hne
  refine ⟨hne', List.nodup_reverse.mpr hnd, chain_rev hch, List.mem_reverse.mpr hmem, ?_, ?_, ?_, ?_⟩
  · rw [List.head_reverse]; exact hlast
  · rw [List.getLast_reverse]; exact hhd
  · intro l' a b c; rw [List.length_reverse]; exact hmax l' a b c
  · rw [List.length_reverse]; exact hlt
lemma Cadre.exists_cadre [Nontrivial V] [DecidableRel G.Adj] (hconn : G.Connected)
    (hH : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G)
    (hn : 2 * secondSmallestDegree G + 3 ≤ Fintype.card V) {x₀ : V}
    (hmin : ∀ v, G.degree x₀ ≤ G.degree v) :
    (∃ a b : V, ∃ p : G.Walk a b, p.IsHamiltonian) ∨
      ∃ l : List V, ∃ hne : l ≠ [], l.Nodup ∧ l.IsChain G.Adj ∧ x₀ ∈ l ∧
        l.head hne ≠ x₀ ∧ l.getLast hne ≠ x₀ ∧
        (∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → x₀ ∈ l' → l'.length ≤ l.length) ∧
        l.length < Fintype.card V := by
  classical
  have hδ := h11 hconn hH hn
  by_cases hall : ∀ l : List V, l.Nodup → l.IsChain G.Adj → x₀ ∈ l → l.length < Fintype.card V
  · right
    obtain ⟨l, hne, hnd, hch, hx, h1h, hlast, hmax⟩ := h18 hconn x₀ hδ hall
    exact ⟨l, hne, hnd, hch, hx, h1h, hlast, hmax, hall l hnd hch hx⟩
  · left
    push Not at hall
    obtain ⟨l, hnd, hch, hx, hlen⟩ := hall
    have hne : l ≠ [] := List.ne_nil_of_mem hx
    exact ham_of_list l hne hnd hch (le_antisymm hnd.length_le_card hlen)
lemma card_le_gamma [DecidableRel G.Adj] (hconn : G.Connected)
    (hH : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G) (v : V) (S : Finset V)
    (hS : ∀ w ∈ S, G.dist v w = 2) : S.card ≤ secondSmallestDegree G := by
  classical
  have hsub : S ⊆ (Finset.univ.filter fun w => Even (G.dist v w)).erase v := by
    intro w hw
    have h2 := hS w hw
    have hwv : w ≠ v := by
      rintro rfl
      simp at h2
    simp [hwv, h2]
  have hvm : v ∈ Finset.univ.filter fun w => Even (G.dist v w) := by simp
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hvm] at this
  have h3 := hH v
  unfold distEven at h3
  omega
lemma cut_closed (hb : ∀ c : V, (G.induce {x | x ≠ c}).Connected) (c : V) (S : Finset V)
    (hc : c ∉ S) (hS : S.Nonempty) (hcl : ∀ v ∈ S, ∀ w, G.Adj v w → w ≠ c → w ∈ S)
    (hout : ∃ w, w ≠ c ∧ w ∉ S) : False := by
  classical
  obtain ⟨s, hs⟩ := hS
  obtain ⟨w, hwc, hwS⟩ := hout
  have hsc : s ≠ c := fun h => hc (h ▸ hs)
  obtain ⟨p⟩ := (hb c) ⟨s, hsc⟩ ⟨w, hwc⟩
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart {x | x.1 ∈ S} hs hwS
  exact hd2 (hcl _ hd1 _ d.adj d.snd.2)
lemma Cadre.no_longer [Nontrivial V] [DecidableRel G.Adj] {x₀ : V} {l : List V}
    (hconn : G.Connected) (hb : ∀ c : V, (G.induce {x | x ≠ c}).Connected)
    (hH : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G)
    (hmin : ∀ v, G.degree x₀ ≤ G.degree v)
    (hx0 : ∀ v, v ≠ x₀ → secondSmallestDegree G ≤ G.degree v)
    (hδ : ∀ v, 2 ≤ G.degree v) (hne : l ≠ []) (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hmem : x₀ ∈ l) (hhd : l.head hne ≠ x₀) (hlast : l.getLast hne ≠ x₀)
    (hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → x₀ ∈ l' → l'.length ≤ l.length)
    (hlt : l.length < Fintype.card V)
    (l' : List V) (h1 : l'.Nodup) (h2 : l'.IsChain G.Adj) (h3 : x₀ ∈ l')
    (h4 : l.length < l'.length) : False := by
  have := hmax l' h1 h2 h3
  omega
lemma b5_chain3 {A B C : List V} (hB : B ≠ []) (hA : A.IsChain G.Adj) (hb : B.IsChain G.Adj)
    (hc : C.IsChain G.Adj) (hAB : ∀ x ∈ A.getLast?, ∀ y ∈ B.head?, G.Adj x y)
    (hBC : ∀ x ∈ B.getLast?, ∀ y ∈ C.head?, G.Adj x y) : (A ++ B ++ C).IsChain G.Adj := by
  rw [List.isChain_append]
  refine ⟨List.isChain_append.2 ⟨hA, hb, hAB⟩, hc, ?_⟩
  intro x hx y hy
  rw [List.getLast?_append_of_ne_nil _ hB] at hx
  exact hBC x hx y hy
lemma b5_idx {l : List V} {x : V} (h : x ∈ l) : ∃ i, i < l.length ∧ l.getD i x = x := by
  obtain ⟨i, hi, e⟩ := List.mem_iff_getElem.mp h
  exact ⟨i, hi, by rw [List.getD_eq_getElem _ _ hi]; exact e⟩
lemma b5_mem_td {l : List V} {x : V} {A B i : ℕ} (hi : i < l.length) (h : l.getD i x = x)
    (hc : i < A ∨ B ≤ i) : x ∈ l.take A ∨ x ∈ l.drop B := by
  rw [List.getD_eq_getElem _ _ hi] at h
  rcases hc with hc | hc
  · left
    exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by simpa using h⟩
  · right
    refine List.mem_iff_getElem.mpr ⟨i - B, by simp; omega, ?_⟩
    rw [List.getElem_drop]
    have : B + (i - B) = i := by omega
    simpa [this] using h
lemma b5_head_drop {l : List V} {b : ℕ} (d : V) (hb : b < l.length) :
    (l.drop b).head? = some (l.getD b d) := by
  rw [List.head?_drop, List.getD_eq_getElem _ _ hb, List.getElem?_eq_getElem hb]
lemma b5_last_take {l : List V} {a : ℕ} (d : V) (ha : a < l.length) :
    (l.take (a + 1)).getLast? = some (l.getD a d) := by
  rw [List.getLast?_take, List.getD_eq_getElem _ _ ha]
  simp [List.getElem?_eq_getElem ha]
lemma b5_nodup_td {l : List V} (hnd : l.Nodup) {A B : ℕ} (hAB : A ≤ B) :
    (l.take A ++ l.drop B).Nodup := by
  have hsub : (l.take A ++ l.drop B).Sublist l := by
    have h1 : l.drop B = (l.drop A).drop (B - A) := by
      rw [List.drop_drop]; congr 1; omega
    have h2 : (l.take A ++ (l.drop A).drop (B - A)).Sublist (l.take A ++ l.drop A) :=
      List.Sublist.append (List.Sublist.refl _) (List.drop_sublist _ _)
    rw [h1]
    simpa using h2
  exact hsub.nodup hnd
lemma Cadre.no_mid [Nontrivial V] [DecidableRel G.Adj] {x₀ : V} {l : List V}
    (hconn : G.Connected) (hb : ∀ c : V, (G.induce {x | x ≠ c}).Connected)
    (hH : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G)
    (hmin : ∀ v, G.degree x₀ ≤ G.degree v)
    (hx0 : ∀ v, v ≠ x₀ → secondSmallestDegree G ≤ G.degree v)
    (hδ : ∀ v, 2 ≤ G.degree v) (hne : l ≠ []) (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hmem : x₀ ∈ l) (hhd : l.head hne ≠ x₀) (hlast : l.getLast hne ≠ x₀)
    (hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → x₀ ∈ l' → l'.length ≤ l.length)
    (hlt : l.length < Fintype.card V)
    (s : List V) (hs : s ≠ []) (snd : s.Nodup) (sch : s.IsChain G.Adj) (sl : ∀ v ∈ s, v ∉ l) (a b : ℕ) (hab : a < b) (hb' : b < l.length)
    (h1 : G.Adj (l.getD a x₀) (s.head hs)) (h2 : G.Adj (s.getLast hs) (l.getD b x₀))
    (hx : ∀ i, a < i → i < b → l.getD i x₀ ≠ x₀) (hlen : b - a - 1 < s.length) : False := by
  have hT : (l.take (a + 1)).length = a + 1 := by simp; omega
  have hD : (l.drop b).length = l.length - b := by simp
  refine Cadre.no_longer hconn hb hH hmin hx0 hδ hne hnd hch hmem hhd hlast hmax hlt
    (l.take (a + 1) ++ s ++ l.drop b) ?_ ?_ ?_ ?_
  · have hTD := b5_nodup_td hnd (A := a + 1) (B := b) (by omega)
    rw [List.nodup_append]
    refine ⟨List.nodup_append.2 ⟨hnd.sublist (List.take_sublist _ _), snd, ?_⟩,
      hnd.sublist (List.drop_sublist _ _), ?_⟩
    · intro x hx y hy hxy
      exact sl y hy (hxy ▸ List.take_subset _ _ hx)
    · intro x hx y hy
      rcases List.mem_append.mp hx with hx | hx
      · exact (List.nodup_append.1 hTD).2.2 x hx y hy
      · rintro rfl
        exact sl x hx (List.drop_subset _ _ hy)
  · refine b5_chain3 hs (hch.take _) sch (hch.drop _) ?_ ?_
    · intro x hx y hy
      rw [b5_last_take x₀ (by omega)] at hx
      rw [List.head?_eq_head hs] at hy
      simp only [Option.mem_def, Option.some.injEq] at hx hy
      subst hx; subst hy; exact h1
    · intro x hx y hy
      rw [b5_head_drop x₀ hb'] at hy
      rw [List.getLast?_eq_getLast hs] at hx
      simp only [Option.mem_def, Option.some.injEq] at hx hy
      subst hx; subst hy; exact h2
  · obtain ⟨i, hi, hxi⟩ := b5_idx hmem
    have hc : i < a + 1 ∨ b ≤ i := by
      by_contra hcon
      push Not at hcon
      exact hx i (by omega) hcon.2 (by rw [hxi])
    rcases b5_mem_td hi hxi hc with h | h
    · simp [h]
    · simp [h]
  · simp only [List.length_append, hT, hD]
    omega
lemma ring_card (J : Finset ℕ) (h0 : 0 ∉ J) :
    (J.image (· + 1) ∪ J.image (· - 1)).card + (J.filter (fun j => j + 2 ∈ J)).card =
      2 * J.card := by
  have h1 : (J.image (· + 1)).card = J.card :=
    Finset.card_image_of_injective _ (add_left_injective 1)
  have h2 : (J.image (· - 1)).card = J.card := by
    refine Finset.card_image_of_injOn ?_
    intro a ha b hb hab
    have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
    have hb0 : b ≠ 0 := fun h => h0 (h ▸ hb)
    simp only at hab
    omega
  have h3 : J.image (· + 1) ∩ J.image (· - 1) = (J.filter (fun j => j + 2 ∈ J)).image (· + 1) := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb, hbx⟩⟩
      have hb0 : b ≠ 0 := fun h => h0 (h ▸ hb)
      refine ⟨a, ⟨ha, ?_⟩, rfl⟩
      have : b = a + 2 := by omega
      rw [← this]; exact hb
    · rintro ⟨a, ⟨ha, ha2⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, ⟨a + 2, ha2, by simp⟩⟩
  have h4 : ((J.filter (fun j => j + 2 ∈ J)).image (· + 1)).card = (J.filter (fun j => j + 2 ∈ J)).card :=
    Finset.card_image_of_injective _ (add_left_injective 1)
  have h5 := Finset.card_union_add_card_inter (J.image (· + 1)) (J.image (· - 1))
  rw [h3, h4, h1, h2] at h5
  omega
lemma T_lt (J : Finset ℕ) (hJ : J.Nonempty) :
    (J.filter (fun j => j + 2 ∈ J)).card + 1 ≤ J.card := by
  have hsub : J.filter (fun j => j + 2 ∈ J) ⊆ J.erase (J.max' hJ) := by
    intro j hj
    rw [Finset.mem_filter] at hj
    rw [Finset.mem_erase]
    refine ⟨?_, hj.1⟩
    have := Finset.le_max' J _ hj.2
    omega
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.max'_mem J hJ)] at this
  have := Finset.card_pos.mpr hJ
  omega
lemma Cadre.J_bounds [Nontrivial V] [DecidableRel G.Adj] {x₀ : V} {l : List V}
    (hconn : G.Connected) (hb : ∀ c : V, (G.induce {x | x ≠ c}).Connected)
    (hH : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G)
    (hmin : ∀ v, G.degree x₀ ≤ G.degree v)
    (hx0 : ∀ v, v ≠ x₀ → secondSmallestDegree G ≤ G.degree v)
    (hδ : ∀ v, 2 ≤ G.degree v) (hne : l ≠ []) (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hmem : x₀ ∈ l) (hhd : l.head hne ≠ x₀) (hlast : l.getLast hne ≠ x₀)
    (hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → x₀ ∈ l' → l'.length ≤ l.length)
    (hlt : l.length < Fintype.card V)
    {y : V} (hy : y ∉ l) {j : ℕ} (hj : j ∈ ((Finset.range l.length).filter (fun i => G.Adj y (l.getD i x₀)))) : 0 < j ∧ j + 1 < l.length := by
  rw [Finset.mem_filter, Finset.mem_range] at hj
  obtain ⟨hjl, hadj⟩ := hj
  have hhs := Cadre.hmax_sup hconn hb hH hmin hx0 hδ hne hnd hch hmem hhd hlast hmax hlt
  have hgd : l.getD j y = l.getD j x₀ := by
    rw [List.getD_eq_getElem _ _ hjl, List.getD_eq_getElem _ _ hjl]
  have := lemma5abx hconn l hne hnd hch hhs y hy j hjl (by rw [hgd]; exact hadj)
  exact ⟨this.1, this.2.1⟩
lemma Cadre.dset_dist [Nontrivial V] [DecidableRel G.Adj] {x₀ : V} {l : List V}
    (hconn : G.Connected) (hb : ∀ c : V, (G.induce {x | x ≠ c}).Connected)
    (hH : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G)
    (hmin : ∀ v, G.degree x₀ ≤ G.degree v)
    (hx0 : ∀ v, v ≠ x₀ → secondSmallestDegree G ≤ G.degree v)
    (hδ : ∀ v, 2 ≤ G.degree v) (hne : l ≠ []) (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hmem : x₀ ∈ l) (hhd : l.head hne ≠ x₀) (hlast : l.getLast hne ≠ x₀)
    (hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → x₀ ∈ l' → l'.length ≤ l.length)
    (hlt : l.length < Fintype.card V)
    {y : V} (hy : y ∉ l) {i : ℕ} (hi : i ∈ (((Finset.range l.length).filter (fun i => G.Adj y (l.getD i x₀))).image (· + 1) ∪ ((Finset.range l.length).filter (fun i => G.Adj y (l.getD i x₀))).image (· - 1))) :
    i < l.length ∧ G.dist y (l.getD i x₀) = 2 := by
  have hhs := Cadre.hmax_sup hconn hb hH hmin hx0 hδ hne hnd hch hmem hhd hlast hmax hlt
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hi
  have key : ∀ j, j < l.length → G.Adj y (l.getD j x₀) →
      (j + 1 < l.length ∧ G.dist y (l.getD (j + 1) x₀) = 2) ∧
        (0 < j ∧ G.dist y (l.getD (j - 1) x₀) = 2) := by
    intro j hjl hadj
    have hgd : ∀ k, k < l.length → l.getD k y = l.getD k x₀ := by
      intro k hk; rw [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ hk]
    have h5 := lemma5abx hconn l hne hnd hch hhs y hy j hjl (by rw [hgd j hjl]; exact hadj)
    obtain ⟨h0, h1, h2, h3, -, -⟩ := h5
    have hk1 : j + 1 < l.length := h1
    have hk2 : j - 1 < l.length := by omega
    rw [hgd _ hk1] at h2
    rw [hgd _ hk2] at h3
    have hch' : ∀ k, k + 1 < l.length → G.Adj (l.getD k x₀) (l.getD (k + 1) x₀) := by
      intro k hk
      have := List.isChain_iff_getElem.mp hch k hk
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hk]
      exact this
    have hne1 : l.getD (j + 1) x₀ ≠ y := by
      intro h; apply hy; rw [← h, List.getD_eq_getElem _ _ hk1]; exact List.getElem_mem _
    have hne2 : l.getD (j - 1) x₀ ≠ y := by
      intro h; apply hy; rw [← h, List.getD_eq_getElem _ _ hk2]; exact List.getElem_mem _
    refine ⟨⟨hk1, dist_two hconn hadj (hch' j hk1) h2 hne1⟩, ⟨h0, ?_⟩⟩
    have hj1 : j - 1 + 1 = j := by omega
    have hc2 : G.Adj (l.getD j x₀) (l.getD (j - 1) x₀) := by
      have := hch' (j - 1) (by omega)
      rw [hj1] at this
      exact this.symm
    exact dist_two hconn hadj hc2 h3 hne2
  rcases hi with ⟨j, ⟨hjl, hadj⟩, rfl⟩ | ⟨j, ⟨hjl, hadj⟩, rfl⟩
  · exact ⟨(key j hjl hadj).1.1, (key j hjl hadj).1.2⟩
  · have := (key j hjl hadj).2
    exact ⟨by omega, this.2⟩
lemma Cadre.degree_split [Nontrivial V] [DecidableRel G.Adj] {x₀ : V} {l : List V}
    (hconn : G.Connected) (hb : ∀ c : V, (G.induce {x | x ≠ c}).Connected)
    (hH : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G)
    (hmin : ∀ v, G.degree x₀ ≤ G.degree v)
    (hx0 : ∀ v, v ≠ x₀ → secondSmallestDegree G ≤ G.degree v)
    (hδ : ∀ v, 2 ≤ G.degree v) (hne : l ≠ []) (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hmem : x₀ ∈ l) (hhd : l.head hne ≠ x₀) (hlast : l.getLast hne ≠ x₀)
    (hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → x₀ ∈ l' → l'.length ≤ l.length)
    (hlt : l.length < Fintype.card V)
    {y : V} (hy : y ∉ l) :
    G.degree y = (((Finset.range l.length).filter (fun i => G.Adj y (l.getD i x₀)))).card + ((Finset.univ.filter (fun t => t ∉ l)).filter (G.Adj y)).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hdisj : Disjoint (((Finset.range l.length).filter (fun i => G.Adj y (l.getD i x₀))).image
      (fun i => l.getD i x₀)) ((Finset.univ.filter (fun t => t ∉ l)).filter (G.Adj y)) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range, Finset.mem_univ, true_and] at hw1 hw2
    obtain ⟨i, ⟨hi, _⟩, rfl⟩ := hw1
    apply hw2.1
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
  have hN : G.neighborFinset y = ((Finset.range l.length).filter (fun i => G.Adj y (l.getD i x₀))).image
      (fun i => l.getD i x₀) ∪ ((Finset.univ.filter (fun t => t ∉ l)).filter (G.Adj y)) := by
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range, Finset.mem_univ, true_and]
    constructor
    · intro hw
      by_cases hwl : w ∈ l
      · left
        obtain ⟨i, hi, hiw⟩ := List.mem_iff_getElem.mp hwl
        refine ⟨i, ⟨hi, ?_⟩, ?_⟩
        · rw [List.getD_eq_getElem _ _ hi, hiw]; exact hw
        · rw [List.getD_eq_getElem _ _ hi, hiw]
      · right; exact ⟨hwl, hw⟩
    · rintro (⟨i, ⟨hi, hadj⟩, rfl⟩ | ⟨_, hw⟩)
      · exact hadj
      · exact hw
  rw [hN, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn]
  intro i hi j hj hij
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi hj
  simp only at hij
  rw [List.getD_eq_getElem _ _ hi.1, List.getD_eq_getElem _ _ hj.1] at hij
  exact (List.Nodup.getElem_inj_iff hnd).mp hij
lemma Cadre.count_Q2 [Nontrivial V] [DecidableRel G.Adj] {x₀ : V} {l : List V}
    (hconn : G.Connected) (hb : ∀ c : V, (G.induce {x | x ≠ c}).Connected)
    (hH : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G)
    (hmin : ∀ v, G.degree x₀ ≤ G.degree v)
    (hx0 : ∀ v, v ≠ x₀ → secondSmallestDegree G ≤ G.degree v)
    (hδ : ∀ v, 2 ≤ G.degree v) (hne : l ≠ []) (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hmem : x₀ ∈ l) (hhd : l.head hne ≠ x₀) (hlast : l.getLast hne ≠ x₀)
    (hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → x₀ ∈ l' → l'.length ≤ l.length)
    (hlt : l.length < Fintype.card V)
    (y : V) (hy : y ∉ l) (Bp K2 : Finset V)
    (hB : ∀ w ∈ Bp, w ∈ l ∧ ¬ G.Adj y w ∧ ∃ z, z ∉ l ∧ G.Adj y z ∧ G.Adj z w)
    (hK : ∀ w ∈ K2, w ∉ l ∧ w ≠ y ∧ ¬ G.Adj y w ∧ ∃ z, G.Adj y z ∧ G.Adj z w) :
    ((((Finset.range l.length).filter (fun i => G.Adj y (l.getD i x₀))).image (· + 1) ∪ ((Finset.range l.length).filter (fun i => G.Adj y (l.getD i x₀))).image (· - 1))).card + Bp.card + K2.card ≤ secondSmallestDegree G := by
  classical
  have hhs := Cadre.hmax_sup hconn hb hH hmin hx0 hδ hne hnd hch hmem hhd hlast hmax hlt
  have hDd : ∀ i ∈ (((Finset.range l.length).filter (fun i => G.Adj y (l.getD i x₀))).image (· + 1) ∪ ((Finset.range l.length).filter (fun i => G.Adj y (l.getD i x₀))).image (· - 1)),
      i < l.length ∧ G.dist y (l.getD i x₀) = 2 := fun i hi =>
    Cadre.dset_dist hconn hb hH hmin hx0 hδ hne hnd hch hmem hhd hlast hmax hlt hy hi
  have hdisjDB : Disjoint ((((Finset.range l.length).filter (fun i => G.Adj y (l.getD i x₀))).image (· + 1) ∪ ((Finset.range l.length).filter (fun i => G.Adj y (l.getD i x₀))).image (· - 1)).image (fun i => l.getD i x₀)) Bp := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    obtain ⟨i, hiD, rfl⟩ := Finset.mem_image.mp hw1
    obtain ⟨-, -, z, hz, hyz, hzw⟩ := hB _ hw2
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hiD
    rcases hiD with ⟨j, ⟨hjl, hadj⟩, rfl⟩ | ⟨j, ⟨hjl, hadj⟩, rfl⟩
    · have hjb := Cadre.J_bounds hconn hb hH hmin hx0 hδ hne hnd hch hmem hhd hlast hmax hlt hy
        (j := j) (by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hjl, hadj⟩)
      refine Cadre.no_mid hconn hb hH hmin hx0 hδ hne hnd hch hmem hhd hlast hmax hlt [y, z] (by simp) (by simp; exact G.ne_of_adj hyz) (by simp [hyz]) (by intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption) j (j + 1) (by omega) hjb.2 (by simpa using hadj.symm) (by simpa using hzw) (by intro i h1 h2; omega) (by simp)
    · have hjb := Cadre.J_bounds hconn hb hH hmin hx0 hδ hne hnd hch hmem hhd hlast hmax hlt hy
        (j := j) (by simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨hjl, hadj⟩)
      refine Cadre.no_mid hconn hb hH hmin hx0 hδ hne hnd hch hmem hhd hlast hmax hlt [z, y] (by simp) (by simp; exact (G.ne_of_adj hyz).symm) (by simp [hyz.symm]) (by intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption) (j - 1) j (by omega) (by omega) (by simpa using hzw.symm) (by simpa using hadj) (by intro i h1 h2; omega) (by simp only [List.length_cons, List.length_nil]; omega)
  have hdisjK : Disjoint ((((Finset.range l.length).filter (fun i => G.Adj y (l.getD i x₀))).image (· + 1) ∪ ((Finset.range l.length).filter (fun i => G.Adj y (l.getD i x₀))).image (· - 1)).image (fun i => l.getD i x₀) ∪ Bp) K2 := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hwl : w ∈ l := by
      rcases Finset.mem_union.mp hw1 with h | h
      · obtain ⟨i, hiD, rfl⟩ := Finset.mem_image.mp h
        rw [List.getD_eq_getElem _ _ (hDd i hiD).1]; exact List.getElem_mem _
      · exact (hB w h).1
    exact (hK w hw2).1 hwl
  have hinj : Set.InjOn (fun i => l.getD i x₀) (((((Finset.range l.length).filter (fun i => G.Adj y (l.getD i x₀))).image (· + 1) ∪ ((Finset.range l.length).filter (fun i => G.Adj y (l.getD i x₀))).image (· - 1)) : Finset ℕ) : Set ℕ) := by
    intro i hi j hj hij
    have hi' := (hDd i hi).1
    have hj' := (hDd j hj).1
    simp only at hij
    rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at hij
    exact (List.Nodup.getElem_inj_iff hnd).mp hij
  have hcard := card_le_gamma hconn hH y
    ((((((Finset.range l.length).filter (fun i => G.Adj y (l.getD i x₀))).image (· + 1) ∪ ((Finset.range l.length).filter (fun i => G.Adj y (l.getD i x₀))).image (· - 1)).image (fun i => l.getD i x₀) ∪ Bp) ∪ K2)) (by
      intro w hw
      rcases Finset.mem_union.mp hw with h | h
      · rcases Finset.mem_union.mp h with h | h
        · obtain ⟨i, hiD, rfl⟩ := Finset.mem_image.mp h
          exact (hDd i hiD).2
        · obtain ⟨hwl, hnadj, z, -, hyz, hzw⟩ := hB w h
          exact dist_two hconn hyz hzw hnadj (fun h => hy (h ▸ hwl))
      · obtain ⟨-, hwy, hnadj, z, hyz, hzw⟩ := hK w h
        exact dist_two hconn hyz hzw hnadj hwy)
  rw [Finset.card_union_of_disjoint hdisjK, Finset.card_union_of_disjoint hdisjDB,
    Finset.card_image_of_injOn hinj] at hcard
  exact hcard
lemma b15_adj {l : List V} (d : V) (hch : l.IsChain G.Adj) {i : ℕ} (hi : i + 1 < l.length) :
    G.Adj (l.getD i d) (l.getD (i + 1) d) := by
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi]
  exact List.isChain_iff_getElem.1 hch i hi
lemma b15_inj {l : List V} (d : V) (hnd : l.Nodup) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.length) (h : l.getD i d = l.getD j d) : i = j := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  exact (List.Nodup.getElem_inj_iff hnd).1 h
lemma b15_mem {l : List V} (d : V) {i : ℕ} (hi : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ hi]
  exact List.getElem_mem _
lemma b15_dflt {l : List V} {i : ℕ} (hi : i < l.length) (d d' : V) : l.getD i d = l.getD i d' := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hi]
lemma b17_decomp (l : List V) (d : V) {i : ℕ} (hi : i + 1 < l.length) :
    l = l.take i ++ l.getD i d :: l.getD (i + 1) d :: l.drop (i + 2) := by
  have h := List.take_append_drop i l
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)] at h
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi]
  exact h.symm
lemma b17_long {x₀ : V} {l s c : List V} (hnd : l.Nodup) (sl : ∀ v ∈ s, v ∉ l)
    (snd : s.Nodup) (hs : s ≠ []) (hmem : x₀ ∈ l)
    (hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → x₀ ∈ l' → l'.length ≤ l.length)
    (hc : c.Perm (s ++ l)) (hch : c.IsChain G.Adj) : False := by
  have hnd' : (s ++ l).Nodup :=
    List.nodup_append.2 ⟨snd, hnd, (fun a ha b hb h => sl a ha (h ▸ hb))⟩
  have h := hmax c (hc.nodup_iff.2 hnd') hch (hc.mem_iff.2 (List.mem_append_right _ hmem))
  rw [hc.length_eq, List.length_append] at h
  have := List.length_pos_of_ne_nil hs
  omega
lemma b17_perm1 (t d s : List V) (u x : V) :
    (t ++ x :: u :: (s ++ d)).Perm (s ++ (t ++ u :: x :: d)) := by
  refine List.perm_iff_count.2 (fun a => ?_)
  simp only [List.count_append, List.count_cons]
  split_ifs <;> omega
lemma b17_perm2 (t d s : List V) (w x : V) :
    (t ++ (s ++ w :: x :: d)).Perm (s ++ (t ++ x :: w :: d)) := by
  refine List.perm_iff_count.2 (fun a => ?_)
  simp only [List.count_append, List.count_cons]
  split_ifs <;> omega
lemma b17_head_app {s : List V} (hs : s ≠ []) (d : List V) : (s ++ d).head? = some (s.head hs) := by
  cases s with
  | nil => exact absurd rfl hs
  | cons a t => rfl
lemma b17_last_take {l : List V} (d : V) {p : ℕ} (hp : 1 ≤ p) (hpl : p ≤ l.length) :
    (l.take p).getLast? = some (l.getD (p - 1) d) := by
  rw [List.getLast?_take, if_neg (by omega), List.getD_eq_getElem _ _ (by omega)]
  simp [List.getElem?_eq_getElem (by omega : p - 1 < l.length)]
lemma b17_head_drop {l : List V} (d : V) {n : ℕ} (hn : n < l.length) :
    (l.drop n).head? = some (l.getD n d) := by
  rw [List.head?_drop, List.getD_eq_getElem _ _ hn, List.getElem?_eq_getElem hn]
lemma Cadre.hole_x0 [Nontrivial V] [DecidableRel G.Adj] {x₀ : V} {l : List V}
    (hconn : G.Connected) (hb : ∀ c : V, (G.induce {x | x ≠ c}).Connected)
    (hH : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G)
    (hmin : ∀ v, G.degree x₀ ≤ G.degree v)
    (hx0 : ∀ v, v ≠ x₀ → secondSmallestDegree G ≤ G.degree v)
    (hδ : ∀ v, 2 ≤ G.degree v) (hne : l ≠ []) (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hmem : x₀ ∈ l) (hhd : l.head hne ≠ x₀) (hlast : l.getLast hne ≠ x₀)
    (hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → x₀ ∈ l' → l'.length ≤ l.length)
    (hlt : l.length < Fintype.card V)
    (S : Finset V) (hS : ∀ y ∈ S, y ∉ l) (p : ℕ) (hp : 1 ≤ p) (hp3 : p + 3 < l.length)
    (hx : l.getD (p + 1) x₀ = x₀)
    (hSA : ∀ y ∈ S, G.Adj y (l.getD p x₀) ∨ G.Adj y (l.getD (p + 2) x₀))
    (s : List V) (hs : s ≠ []) (snd : s.Nodup) (sch : s.IsChain G.Adj) (sl : ∀ v ∈ s, v ∉ l)
    (h1 : G.Adj (l.getD p x₀) (s.head hs)) (h2 : G.Adj (s.getLast hs) (l.getD (p + 2) x₀)) :
    S.card + 2 ≤ secondSmallestDegree G := by
  have hp2 : p + 2 < l.length := by omega
  have hA : G.Adj (l.getD p x₀) x₀ := by
    have := b15_adj (G := G) x₀ hch (i := p) (by omega)
    rwa [hx] at this
  have hB : G.Adj x₀ (l.getD (p + 2) x₀) := by
    have := b15_adj (G := G) x₀ hch (i := p + 1) (by omega)
    rwa [hx] at this
  have hAa : G.Adj (l.getD (p - 1) x₀) (l.getD p x₀) := by
    have := b15_adj (G := G) x₀ hch (i := p - 1) (by omega)
    rwa [Nat.sub_add_cancel hp] at this
  have hBb : G.Adj (l.getD (p + 2) x₀) (l.getD (p + 3) x₀) :=
    b15_adj (G := G) x₀ hch (i := p + 2) (by omega)
  have hsl := List.getLast?_eq_getLast hs
  have hna : ¬ G.Adj (l.getD (p - 1) x₀) x₀ := by
    intro hadj
    refine b17_long (l := l) (s := s) (c := l.take p ++ x₀ :: l.getD p x₀ :: (s ++ l.drop (p + 2)))
      hnd sl snd hs hmem hmax ?_ ?_
    · have hd := b17_decomp l x₀ (i := p) (by omega)
      rw [hx] at hd
      have := b17_perm1 (l.take p) (l.drop (p + 2)) s (l.getD p x₀) x₀
      rwa [← hd] at this
    · refine List.isChain_append.2 ⟨hch.take _, ?_, ?_⟩
      · refine List.isChain_cons.2 ⟨?_, List.isChain_cons.2 ⟨?_, List.isChain_append.2 ⟨sch, hch.drop _, ?_⟩⟩⟩
        · intro z hz
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
          subst hz; exact hA.symm
        · intro z hz
          rw [b17_head_app hs, Option.mem_def, Option.some.injEq] at hz
          subst hz; exact h1
        · intro z hz w hw
          rw [hsl, Option.mem_def, Option.some.injEq] at hz
          rw [b17_head_drop x₀ hp2, Option.mem_def, Option.some.injEq] at hw
          subst hz hw; exact h2
      · intro z hz w hw
        rw [b17_last_take x₀ hp (by omega), Option.mem_def, Option.some.injEq] at hz
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw
        subst hz hw; exact hadj
  have hnb : ¬ G.Adj x₀ (l.getD (p + 3) x₀) := by
    intro hadj
    refine b17_long (l := l) (s := s) (c := l.take (p + 1) ++ (s ++ l.getD (p + 2) x₀ :: x₀ :: l.drop (p + 3)))
      hnd sl snd hs hmem hmax ?_ ?_
    · have hd := b17_decomp l x₀ (i := p + 1) (by omega)
      rw [hx] at hd
      have := b17_perm2 (l.take (p + 1)) (l.drop (p + 1 + 2)) s (l.getD (p + 1 + 1) x₀) x₀
      rwa [← hd] at this
    · refine List.isChain_append.2 ⟨hch.take _, List.isChain_append.2 ⟨sch, ?_, ?_⟩, ?_⟩
      · refine List.isChain_cons.2 ⟨?_, List.isChain_cons.2 ⟨?_, hch.drop _⟩⟩
        · intro z hz
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
          subst hz; exact hB.symm
        · intro z hz
          rw [b17_head_drop x₀ (by omega), Option.mem_def, Option.some.injEq] at hz
          subst hz; exact hadj
      · intro z hz w hw
        rw [hsl, Option.mem_def, Option.some.injEq] at hz
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hw
        subst hz hw; exact h2
      · intro z hz w hw
        rw [List.getLast?_take, if_neg (by omega)] at hz
        have hw' := hw
        rw [b17_head_app hs, Option.mem_def, Option.some.injEq] at hw'
        subst hw'
        simp only [List.getElem?_eq_getElem (by omega : p + 1 - 1 < l.length), Option.some_or,
          Option.mem_def, Option.some.injEq] at hz
        subst hz
        have e1 : l[p + 1 - 1]'(by omega) = l.getD p x₀ := by
          rw [List.getD_eq_getElem _ _ (by omega)]; simp
        rw [e1]; exact h1
  have hne_a : l.getD (p - 1) x₀ ≠ x₀ := by
    intro h
    have := b15_inj x₀ hnd (by omega) (by omega) (h.trans hx.symm)
    omega
  have hne_b : l.getD (p + 3) x₀ ≠ x₀ := by
    intro h
    have := b15_inj x₀ hnd (by omega) (by omega) (h.trans hx.symm)
    omega
  have hab : l.getD (p - 1) x₀ ≠ l.getD (p + 3) x₀ := by
    intro h
    have := b15_inj x₀ hnd (by omega) (by omega) h
    omega
  have hSd : ∀ y ∈ S, G.dist x₀ y = 2 := by
    intro y hy
    have hyl := hS y hy
    have hyx : y ≠ x₀ := fun h => hyl (h ▸ hmem)
    have hmx := Cadre.hmax_sup hconn hb hH hmin hx0 hδ hne hnd hch hmem hhd hlast hmax hlt
    have key : ¬ G.Adj y x₀ := by
      intro hadj
      have hadj' : G.Adj y (l.getD (p + 1) y) := by
        rw [b15_dflt (l := l) (i := p + 1) (by omega) y x₀, hx]; exact hadj
      obtain ⟨-, -, h5, h6, -, -⟩ := lemma5abx hconn l hne hnd hch hmx y hyl (p + 1) (by omega) hadj'
      rw [Nat.add_sub_cancel] at h6
      rcases hSA y hy with h | h
      · exact h6 (by rwa [b15_dflt (l := l) (i := p) (by omega) y x₀])
      · exact h5 (by rwa [b15_dflt (l := l) (i := p + 1 + 1) (by omega) y x₀])
    rcases hSA y hy with h | h
    · exact dist_two hconn hA.symm h.symm (fun h' => key h'.symm) hyx
    · exact dist_two hconn hB h.symm (fun h' => key h'.symm) hyx
  have hall : ∀ w ∈ insert (l.getD (p - 1) x₀) (insert (l.getD (p + 3) x₀) S), G.dist x₀ w = 2 := by
    intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact dist_two hconn hA.symm hAa.symm (fun h' => hna h'.symm) hne_a
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact dist_two hconn hB hBb hnb hne_b
    · exact hSd w hw
  have hc := card_le_gamma hconn hH x₀ _ hall
  have hAS : l.getD (p - 1) x₀ ∉ S := fun h => hS _ h (b15_mem x₀ (by omega))
  have hBS : l.getD (p + 3) x₀ ∉ S := fun h => hS _ h (b15_mem x₀ (by omega))
  rw [Finset.card_insert_of_notMem (by rw [Finset.mem_insert]; rintro (h | h); exacts [hab h, hAS h]),
    Finset.card_insert_of_notMem hBS] at hc
  omega
lemma b10_side [Nontrivial V] [DecidableRel G.Adj] {x₀ : V} {l : List V}
    (hconn : G.Connected) (hb : ∀ c : V, (G.induce {x | x ≠ c}).Connected)
    (hH : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G)
    (hmin : ∀ v, G.degree x₀ ≤ G.degree v)
    (hx0 : ∀ v, v ≠ x₀ → secondSmallestDegree G ≤ G.degree v)
    (hδ : ∀ v, 2 ≤ G.degree v) (hne : l ≠ []) (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hmem : x₀ ∈ l) (hhd : l.head hne ≠ x₀) (hlast : l.getLast hne ≠ x₀)
    (hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → x₀ ∈ l' → l'.length ≤ l.length)
    (hlt : l.length < Fintype.card V)
    (y z : V) (hy : y ∉ l) (hz : z ∉ l) (hyz : G.Adj y z)
    (hNy : ∀ w, w ∉ l → G.Adj y w → w = z) :
    (∀ i, i < l.length → G.Adj z (l.getD i x₀) → G.Adj y (l.getD i x₀)) ∧
    secondSmallestDegree G = ((Finset.range l.length).filter (fun i => G.Adj y (l.getD i x₀))).card + 1 ∧
    ((((Finset.range l.length).filter (fun i => G.Adj y (l.getD i x₀))).filter (fun j => j + 2 ∈ ((Finset.range l.length).filter (fun i => G.Adj y (l.getD i x₀))))).card + 1 =
      ((Finset.range l.length).filter (fun i => G.Adj y (l.getD i x₀))).card) := by
  classical
  obtain ⟨J, hJ⟩ : ∃ J : Finset ℕ, J = (Finset.range l.length).filter (fun i => G.Adj y (l.getD i x₀)) := ⟨_, rfl⟩
  rw [← hJ]
  have hjb : ∀ j ∈ J, 0 < j ∧ j + 1 < l.length := by
    intro j hj
    rw [hJ] at hj
    exact Cadre.J_bounds hconn hb hH hmin hx0 hδ hne hnd hch hmem hhd hlast hmax hlt hy hj
  have h0 : 0 ∉ J := fun h => (Nat.lt_irrefl 0) (hjb 0 h).1
  have hdeg := Cadre.degree_split hconn hb hH hmin hx0 hδ hne hnd hch hmem hhd hlast hmax hlt hy
  rw [← hJ] at hdeg
  have hR : (Finset.univ.filter (fun t => t ∉ l)).filter (G.Adj y) = {z} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, hadj⟩; exact hNy w hw hadj
    · rintro rfl; exact ⟨hz, hyz⟩
  rw [hR, Finset.card_singleton] at hdeg
  have hy0 : y ≠ x₀ := fun h => hy (h ▸ hmem)
  have hdy := hx0 y hy0
  have hσ2 := sigma_ge hδ
  obtain ⟨Bp, hBp⟩ : ∃ Bp : Finset V, Bp = Finset.univ.filter (fun w => w ∈ l ∧ ¬ G.Adj y w ∧ G.Adj z w) := ⟨_, rfl⟩
  have hQ := Cadre.count_Q2 hconn hb hH hmin hx0 hδ hne hnd hch hmem hhd hlast hmax hlt y hy Bp ∅
    (by
      intro w hw
      rw [hBp] at hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact ⟨hw.1, hw.2.1, z, hz, hyz, hw.2.2⟩)
    (by intro w hw; simp at hw)
  rw [← hJ] at hQ
  simp only [Finset.card_empty] at hQ
  have hring := ring_card J h0
  have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
  have hT := T_lt J hJne
  have hBp0 : Bp.card = 0 := by omega
  refine ⟨?_, by omega, by omega⟩
  intro i hi hadj
  by_contra hn
  have hmemBp : l.getD i x₀ ∈ Bp := by
    rw [hBp]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, hn, hadj⟩
    rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem _
  rw [Finset.card_eq_zero.mp hBp0] at hmemBp
  simp at hmemBp
lemma Cadre.no_edge_comp [Nontrivial V] [DecidableRel G.Adj] {x₀ : V} {l : List V}
    (hconn : G.Connected) (hb : ∀ c : V, (G.induce {x | x ≠ c}).Connected)
    (hH : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G)
    (hmin : ∀ v, G.degree x₀ ≤ G.degree v)
    (hx0 : ∀ v, v ≠ x₀ → secondSmallestDegree G ≤ G.degree v)
    (hδ : ∀ v, 2 ≤ G.degree v) (hne : l ≠ []) (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hmem : x₀ ∈ l) (hhd : l.head hne ≠ x₀) (hlast : l.getLast hne ≠ x₀)
    (hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → x₀ ∈ l' → l'.length ≤ l.length)
    (hlt : l.length < Fintype.card V)
    (y z : V) (hy : y ∉ l) (hz : z ∉ l) (hyz : G.Adj y z)
    (hNy : ∀ w, w ∉ l → G.Adj y w → w = z) (hNz : ∀ w, w ∉ l → G.Adj z w → w = y) : False := by
  classical
  obtain ⟨hs1, hσ1, ht1⟩ := b10_side hconn hb hH hmin hx0 hδ hne hnd hch hmem hhd hlast hmax hlt y z hy hz hyz hNy
  obtain ⟨hs2, -, -⟩ := b10_side hconn hb hH hmin hx0 hδ hne hnd hch hmem hhd hlast hmax hlt z y hz hy hyz.symm hNz
  obtain ⟨J, hJ⟩ : ∃ J : Finset ℕ, J = (Finset.range l.length).filter (fun i => G.Adj y (l.getD i x₀)) := ⟨_, rfl⟩
  rw [← hJ] at hσ1 ht1
  have hjb : ∀ j ∈ J, 0 < j ∧ j + 1 < l.length := by
    intro j hj
    rw [hJ] at hj
    exact Cadre.J_bounds hconn hb hH hmin hx0 hδ hne hnd hch hmem hhd hlast hmax hlt hy hj
  have hJmem : ∀ j, j ∈ J ↔ j < l.length ∧ G.Adj y (l.getD j x₀) := by
    intro j; rw [hJ]; simp only [Finset.mem_filter, Finset.mem_range]
  have hσ2 := sigma_ge hδ
  have hxj : ∀ j ∈ J.filter (fun j => j + 2 ∈ J), l.getD (j + 1) x₀ = x₀ := by
    intro j hj
    rw [Finset.mem_filter] at hj
    obtain ⟨hjJ, hj2⟩ := hj
    by_contra hne1
    obtain ⟨hjl, hjadj⟩ := (hJmem j).mp hjJ
    obtain ⟨hj2l, hj2adj⟩ := (hJmem (j + 2)).mp hj2
    exact Cadre.no_mid hconn hb hH hmin hx0 hδ hne hnd hch hmem hhd hlast hmax hlt [y, z] (by simp)
      (by simp; exact G.ne_of_adj hyz) (by simp [hyz])
      (by intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption) j (j + 2) (by omega) hj2l
      (by simpa using hjadj.symm) (by simpa using hs2 (j + 2) hj2l hj2adj)
      (by intro i h1 h2; have : i = j + 1 := by omega
          subst this; exact hne1) (by simp)
  have hT1 : (J.filter (fun j => j + 2 ∈ J)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb'
    have ha' := hxj a ha
    have hb'' := hxj b hb'
    have haJ := (Finset.mem_filter.mp ha)
    have hbJ := (Finset.mem_filter.mp hb')
    have hal := (hjb a haJ.1).2
    have hbl := (hjb b hbJ.1).2
    have e1 := ha'
    have e2 := hb''
    rw [List.getD_eq_getElem _ _ hal] at e1
    rw [List.getD_eq_getElem _ _ hbl] at e2
    have := (List.Nodup.getElem_inj_iff hnd).mp (e1.trans e2.symm)
    omega
  have hcpos : 0 < J.card := by omega
  have hc : J.card = 1 ∨ J.card = 2 := by omega
  rcases hc with hc | hc
  ·
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc
    have hpJ : p ∈ J := by rw [hp]; exact Finset.mem_singleton_self p
    obtain ⟨hpl, hpadj⟩ := (hJmem p).mp hpJ
    obtain ⟨hp0, hp1⟩ := hjb p hpJ
    have hxp : l.getD p x₀ ∈ l := by rw [List.getD_eq_getElem _ _ hpl]; exact List.getElem_mem _
    have hidx : ∀ i, i < l.length → G.Adj y (l.getD i x₀) → i = p := by
      intro i hi hadj
      have : i ∈ J := (hJmem i).mpr ⟨hi, hadj⟩
      rw [hp] at this; exact Finset.mem_singleton.mp this
    refine cut_closed hb (l.getD p x₀) {y, z} ?_ ⟨y, by simp⟩ ?_ ?_
    · intro h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h
      · exact hy (h ▸ hxp)
      · exact hz (h ▸ hxp)
    · intro v hv w hvw hwc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      by_cases hwl : w ∈ l
      · exfalso
        obtain ⟨i, hi, hiw⟩ := List.mem_iff_getElem.mp hwl
        have hgi : l.getD i x₀ = w := by rw [List.getD_eq_getElem _ _ hi, hiw]
        rcases hv with rfl | rfl
        · have := hidx i hi (by rw [hgi]; exact hvw)
          apply hwc; rw [← hgi, this]
        · have := hidx i hi (hs1 i hi (by rw [hgi]; exact hvw))
          apply hwc; rw [← hgi, this]
      · rcases hv with rfl | rfl
        · exact Or.inr (hNy w hwl hvw)
        · exact Or.inl (hNz w hwl hvw)
    · refine ⟨l.getD 0 x₀, ?_, ?_⟩
      · intro h
        rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hpl] at h
        have h' := (List.Nodup.getElem_inj_iff hnd).mp h
        omega
      · have h0l : l.getD 0 x₀ ∈ l := by rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
        intro h
        simp only [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h
        · exact hy (h ▸ h0l)
        · exact hz (h ▸ h0l)
  ·
    have htc : (J.filter (fun j => j + 2 ∈ J)).card = 1 := by omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < (J.filter (fun j => j + 2 ∈ J)).card)
    have hxj' := hxj j hj
    obtain ⟨hjJ, hj2⟩ := Finset.mem_filter.mp hj
    obtain ⟨hjl, hjadj⟩ := (hJmem j).mp hjJ
    obtain ⟨hj2l, hj2adj⟩ := (hJmem (j + 2)).mp hj2
    obtain ⟨hj0, -⟩ := hjb j hjJ
    obtain ⟨-, hj3⟩ := hjb (j + 2) hj2
    have hres := Cadre.hole_x0 hconn hb hH hmin hx0 hδ hne hnd hch hmem hhd hlast hmax hlt {y, z}
      (by intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl <;> assumption) j hj0 (by omega) hxj'
      (by intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · exact Or.inl hjadj
          · exact Or.inl (hs2 j hjl hjadj))
      [y, z] (by simp) (by simp; exact G.ne_of_adj hyz) (by simp [hyz])
      (by intro v hv; simp at hv; rcases hv with rfl | rfl <;> assumption)
      (by simpa using hjadj.symm) (by simpa using hs2 (j + 2) hj2l hj2adj)
    rw [Finset.card_pair (G.ne_of_adj hyz)] at hres
    omega
lemma Cadre.Rdeg2 [Nontrivial V] [DecidableRel G.Adj] {x₀ : V} {l : List V}
    (hconn : G.Connected) (hb : ∀ c : V, (G.induce {x | x ≠ c}).Connected)
    (hH : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G)
    (hmin : ∀ v, G.degree x₀ ≤ G.degree v)
    (hx0 : ∀ v, v ≠ x₀ → secondSmallestDegree G ≤ G.degree v)
    (hδ : ∀ v, 2 ≤ G.degree v) (hne : l ≠ []) (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hmem : x₀ ∈ l) (hhd : l.head hne ≠ x₀) (hlast : l.getLast hne ≠ x₀)
    (hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → x₀ ∈ l' → l'.length ≤ l.length)
    (hlt : l.length < Fintype.card V)
    (y : V) (hy : y ∉ l) : 2 ≤ ((Finset.univ.filter (fun t => t ∉ l)).filter (G.Adj y)).card := by
  classical
  by_contra hlt2
  push Not at hlt2
  obtain ⟨J, hJ⟩ : ∃ J : Finset ℕ, J = (Finset.range l.length).filter (fun i => G.Adj y (l.getD i x₀)) := ⟨_, rfl⟩
  have hjb : ∀ j ∈ J, 0 < j ∧ j + 1 < l.length := by
    intro j hj
    rw [hJ] at hj
    exact Cadre.J_bounds hconn hb hH hmin hx0 hδ hne hnd hch hmem hhd hlast hmax hlt hy hj
  have h0 : 0 ∉ J := fun h => (Nat.lt_irrefl 0) (hjb 0 h).1
  have hdeg := Cadre.degree_split hconn hb hH hmin hx0 hδ hne hnd hch hmem hhd hlast hmax hlt hy
  rw [← hJ] at hdeg
  have hy0 : y ≠ x₀ := fun h => hy (h ▸ hmem)
  have hdy := hx0 y hy0
  have hσ2 := sigma_ge hδ
  have hring := ring_card J h0
  have hk : ((Finset.univ.filter (fun t => t ∉ l)).filter (G.Adj y)).card = 0 ∨
      ((Finset.univ.filter (fun t => t ∉ l)).filter (G.Adj y)).card = 1 := by omega
  rcases hk with hk | hk
  · have hQ := Cadre.count_Q2 hconn hb hH hmin hx0 hδ hne hnd hch hmem hhd hlast hmax hlt y hy ∅ ∅
      (by intro w hw; simp at hw) (by intro w hw; simp at hw)
    rw [← hJ] at hQ
    simp only [Finset.card_empty] at hQ
    have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
    have hT := T_lt J hJne
    omega
  · obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hk
    have hzmem : z ∈ (Finset.univ.filter (fun t => t ∉ l)).filter (G.Adj y) := by rw [hz]; exact Finset.mem_singleton_self z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hzmem
    have hNy : ∀ w, w ∉ l → G.Adj y w → w = z := by
      intro w hw hadj
      have : w ∈ (Finset.univ.filter (fun t => t ∉ l)).filter (G.Adj y) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hw, hadj⟩
      rw [hz] at this; exact Finset.mem_singleton.mp this
    by_cases hex : ∃ w, w ∉ l ∧ G.Adj z w ∧ w ≠ y
    · obtain ⟨w, hwl, hzw, hwy⟩ := hex
      have hnadj : ¬ G.Adj y w := by
        intro h
        have := hNy w hwl h
        subst this
        exact G.loopless.irrefl _ hzw
      have hQ := Cadre.count_Q2 hconn hb hH hmin hx0 hδ hne hnd hch hmem hhd hlast hmax hlt y hy ∅ {w}
        (by intro w hw; simp at hw)
        (by intro w' hw'; rw [Finset.mem_singleton] at hw'; subst hw'; exact ⟨hwl, hwy, hnadj, z, hzmem.2, hzw⟩)
      rw [← hJ] at hQ
      simp only [Finset.card_empty, Finset.card_singleton] at hQ
      have hJne : J.Nonempty := Finset.card_pos.mp (by omega)
      have hT := T_lt J hJne
      omega
    · push Not at hex
      exact Cadre.no_edge_comp hconn hb hH hmin hx0 hδ hne hnd hch hmem hhd hlast hmax hlt y z hy hzmem.1 hzmem.2 hNy
        hex
lemma Cadre.m_ge [Nontrivial V] [DecidableRel G.Adj] {x₀ : V} {l : List V}
    (hconn : G.Connected) (hb : ∀ c : V, (G.induce {x | x ≠ c}).Connected)
    (hH : ∀ x, distEven G x ≤ 1 + secondSmallestDegree G)
    (hmin : ∀ v, G.degree x₀ ≤ G.degree v)
    (hx0 : ∀ v, v ≠ x₀ → secondSmallestDegree G ≤ G.degree v)
    (hδ : ∀ v, 2 ≤ G.degree v) (hne : l ≠ []) (hnd : l.Nodup) (hch : l.IsChain G.Adj)
    (hmem : x₀ ∈ l) (hhd : l.head hne ≠ x₀) (hlast : l.getLast hne ≠ x₀)
    (hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → x₀ ∈ l' → l'.length ≤ l.length)
    (hlt : l.length < Fintype.card V) :
    2 * secondSmallestDegree G + 2 ≤ l.length := by
  classical
  by_contra hcon
  push Not at hcon
  have hhs := Cadre.hmax_sup hconn hb hH hmin hx0 hδ hne hnd hch hmem hhd hlast hmax hlt
  set σ := secondSmallestDegree G with hσ
  set a := l.head hne with ha
  set b := l.getLast hne with hbd
  set m := l.length with hm
  have hm2 : 2 ≤ m := by
    by_contra h2
    have h1 : m = 1 := by have := List.length_pos_of_ne_nil hne; omega
    obtain ⟨e, he⟩ := List.length_eq_one_iff.mp h1
    subst he
    simp at hmem hhd
    exact hhd hmem.symm
  obtain ⟨hNa, hNb, hsum, hdisj, hSd, hTd⟩ := lemma4x hconn l hne hnd hch hhs hlt hm2
  simp only [← ha, ← hbd] at hNa hNb hsum hdisj hSd hTd
  have hxa : σ ≤ G.degree a := hx0 a hhd
  have hxb : σ ≤ G.degree b := hx0 b hlast
  have hsum' : G.degree a + G.degree b + 1 ≤ m := hsum
  have hmσ : m = 2 * σ + 1 := by omega
  set f : ℕ → V := fun i => l.getD i a with hf
  have hf_get : ∀ i (hi : i < m), f i = l[i] := fun i hi => List.getD_eq_getElem _ _ hi
  have hf_mem : ∀ i, i < m → f i ∈ l := fun i hi => by rw [hf_get i hi]; exact List.getElem_mem _
  have hf_inj : ∀ i j, i < m → j < m → f i = f j → i = j := by
    intro i j hi hj h
    rw [hf_get i hi, hf_get j hj] at h
    exact hnd.getElem_inj_iff.mp h
  have hf_ex : ∀ w ∈ l, ∃ i, i < m ∧ f i = w := by
    intro w hw
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    exact ⟨k, hk, hf_get k hk⟩
  have hf0 : f 0 = a := by
    rw [hf_get 0 (by omega)]
    cases l with
    | nil => exact absurd rfl hne
    | cons x t => rfl
  set S := (Finset.range (m - 1)).filter (fun j => G.Adj a (f (j + 1))) with hS
  set T := (Finset.range (m - 1)).filter (fun j => G.Adj (f j) b) with hT
  have hSc : σ ≤ S.card := hxa.trans hSd
  have hTc : σ ≤ T.card := hxb.trans hTd
  have hdisjST : Disjoint S T := by
    refine Finset.disjoint_left.mpr (fun j h1 h2 => ?_)
    simp only [hS, hT, Finset.mem_filter, Finset.mem_range] at h1 h2
    exact hdisj j (by omega) h1.2 h2.2
  have hunion : S ∪ T = Finset.range (m - 1) := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx <;> exact (Finset.mem_filter.mp hx).1
    · rw [Finset.card_union_of_disjoint hdisjST, Finset.card_range]
      omega
  have hTcard : T.card = σ := by
    have hc := Finset.card_union_of_disjoint hdisjST
    rw [hunion, Finset.card_range] at hc
    omega
  have hpart : ∀ j, j + 1 < m → G.Adj a (f (j + 1)) ∨ G.Adj (f j) b := by
    intro j hj
    have : j ∈ S ∪ T := by rw [hunion]; simp; omega
    rcases Finset.mem_union.mp this with h | h
    · exact Or.inl (Finset.mem_filter.mp h).2
    · exact Or.inr (Finset.mem_filter.mp h).2
  have hNa' : ∀ y, y ∉ l → ¬ G.Adj a y := fun y hy h => hy (hNa y h)
  have hyN : ∀ y, y ∉ l → ∀ j, (hj : j < m) → G.Adj y (f j) → G.Adj a (f j) ∧ f j ≠ a := by
    intro y hy j hj hw
    have hy' : l.getD j y = f j := by
      rw [List.getD_eq_getElem _ _ hj, hf_get j hj]
    obtain ⟨h0, h1, -, -, -, h6⟩ := lemma5abx hconn l hne hnd hch hhs y hy j hj
      (by rw [hy']; exact hw)
    have hy1 : l.getD (j - 1) y = f (j - 1) := by
      rw [List.getD_eq_getElem _ _ (by omega), hf_get (j - 1) (by omega)]
    rw [← hbd, hy1] at h6
    have h6' : ¬ G.Adj b (f (j - 1)) := h6
    refine ⟨?_, fun h => ?_⟩
    · rcases hpart (j - 1) (by omega) with h | h
      · rw [show j - 1 + 1 = j by omega] at h
        exact h
      · exact absurd h.symm h6'
    · have := hf_inj j 0 hj (by omega) (h.trans hf0.symm)
      omega
  have hd2 : ∀ u, u ≠ a → ¬ G.Adj a u → 2 ≤ G.dist a u := by
    intro u hu1 hu2
    have h0 : G.dist a u ≠ 0 := fun h => hu1 (hconn.dist_eq_zero_iff.mp h).symm
    have h1 : G.dist a u ≠ 1 := fun h => hu2 (SimpleGraph.dist_eq_one_iff_adj.mp h)
    omega
  have hdist2 : ∀ y, y ∉ l → ∀ j, (hj : j < m) → G.Adj y (f j) → G.dist a y = 2 := by
    intro y hy j hj hadj
    obtain ⟨h1, -⟩ := hyN y hy j hj hadj
    refine dist_two hconn h1 hadj.symm (hNa' y hy) ?_
    intro h
    exact hy (by rw [h]; exact List.head_mem hne)
  set Timg := T.image (fun i => f (i + 1)) with hTimg
  have hTi_card : Timg.card = σ := by
    rw [hTimg, Finset.card_image_of_injOn, hTcard]
    intro i hi i' hi' h
    have hi1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hi1' := Finset.mem_range.mp (Finset.mem_filter.mp hi').1
    have := hf_inj (i + 1) (i' + 1) (by omega) (by omega) h
    omega
  have hTimg_l : ∀ u ∈ Timg, u ∈ l := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    have := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    exact hf_mem _ (by omega)
  have hTimg_d : ∀ u ∈ Timg, 2 ≤ G.dist a u := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    have hi1 := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    apply hd2
    · intro h
      have := hf_inj (i + 1) 0 (by omega) (by omega) (h.trans hf0.symm)
      omega
    · intro h
      exact Finset.disjoint_left.mp hdisjST
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi1, h⟩) hi
  have hTim : ∀ k, k < m → k ≠ 0 → ¬ G.Adj a (f k) → f k ∈ Timg := by
    intro k hk hk0 hna
    rcases hpart (k - 1) (by omega) with h | h
    · rw [show k - 1 + 1 = k by omega] at h; exact absurd h hna
    · exact Finset.mem_image.mpr ⟨k - 1, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), h⟩, by rw [show k - 1 + 1 = k by omega]⟩
  set U := Finset.univ.filter (fun w => 2 ≤ G.dist a w) with hU
  set Rs := Finset.univ.filter (fun t => t ∉ l) with hRs
  have hRU : Rs ∪ Timg ⊆ U := by
    intro u hu
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases Finset.mem_union.mp hu with h | h
    · have hul : u ∉ l := by simpa [hRs] using h
      apply hd2
      · intro h'; exact hul (by rw [h']; exact List.head_mem hne)
      · exact hNa' u hul
    · exact hTimg_d u h
  have hdisjRT : Disjoint Rs Timg :=
    Finset.disjoint_left.mpr (fun u h1 h2 => by simp [hRs] at h1; exact h1 (hTimg_l u h2))
  have hUcard : Rs.card + σ ≤ U.card := by
    have := Finset.card_le_card hRU
    rw [Finset.card_union_of_disjoint hdisjRT, hTi_card] at this
    exact this
  set F := Finset.univ.filter (fun w => 3 ≤ G.dist a w ∧ Odd (G.dist a w)) with hF
  set R₀ := Rs.filter (fun y => ∀ j, j < m → ¬ G.Adj y (f j)) with hR₀
  have hFsub : F ⊆ insert x₀ R₀ := by
    intro w hwF
    simp only [hF, Finset.mem_filter, Finset.mem_univ, true_and] at hwF
    obtain ⟨hw3, -⟩ := hwF
    rw [Finset.mem_insert]
    by_cases hwl : w ∈ l
    · left
      obtain ⟨k, hk, rfl⟩ := hf_ex w hwl
      have hk0 : k ≠ 0 := by rintro rfl; rw [hf0] at hw3; simp at hw3
      have hna : ¬ G.Adj a (f k) := fun h => by
        have := SimpleGraph.dist_eq_one_iff_adj.mpr h; omega
      have hwT : f k ∈ Timg := hTim k hk hk0 hna
      by_contra hwx
      have hdeg := hx0 (f k) hwx
      have hnb : G.neighborFinset (f k) ⊆ Timg.erase (f k) := by
        intro u hu
        rw [SimpleGraph.mem_neighborFinset] at hu
        have hu2 := lemma3a hconn a (f k) hw3 u hu
        rw [Finset.mem_erase]
        refine ⟨hu.ne.symm, ?_⟩
        by_cases hul : u ∈ l
        · obtain ⟨k', hk', rfl⟩ := hf_ex u hul
          have hk0' : k' ≠ 0 := by rintro rfl; rw [hf0] at hu2; simp at hu2
          apply hTim k' hk' hk0'
          intro h
          have := SimpleGraph.dist_eq_one_iff_adj.mpr h; omega
        · exfalso
          exact hna (hyN u hul k hk hu.symm).1
      have hdw := Finset.card_le_card hnb
      rw [Finset.card_erase_of_mem hwT, hTi_card, SimpleGraph.card_neighborFinset_eq_degree] at hdw
      have hpos : 0 < Timg.card := Finset.card_pos.mpr ⟨_, hwT⟩
      omega
    · right
      simp only [hR₀, hRs, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hwl, fun j hj hadj => ?_⟩
      have := hdist2 w hwl j hj hadj
      omega
  have h3b : U.card ≤ σ + F.card := lemma3b hconn a (hH a)
  have hFc : F.card ≤ R₀.card + 1 := by
    have h1 := Finset.card_le_card hFsub
    have h2 := Finset.card_insert_le x₀ R₀
    omega
  obtain ⟨v, hv, y, hy, hvy⟩ := exists_out_edge hconn l hne hnd hlt
  have hyRs : y ∈ Rs := by simp [hRs, hy]
  have h2y := Cadre.Rdeg2 hconn hb hH hmin hx0 hδ hne hnd hch hmem hhd hlast hmax hlt y hy
  have hR3 : 3 ≤ Rs.card := by
    have hsub : (Finset.univ.filter (fun t => t ∉ l)).filter (G.Adj y) ⊆ Rs.erase y := by
      intro w hw
      rw [Finset.mem_erase]
      refine ⟨?_, (Finset.mem_filter.mp hw).1⟩
      rintro rfl
      exact G.loopless.irrefl _ (Finset.mem_filter.mp hw).2
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hyRs] at this
    omega
  set R₁ := Rs.filter (fun y => ¬ ∀ j, j < m → ¬ G.Adj y (f j)) with hR₁
  have hsplit : R₀.card + R₁.card = Rs.card := Finset.card_filter_add_card_filter_not _
  have hR1le : R₁.card ≤ 1 := by omega
  have hyR1 : y ∈ R₁ := by
    obtain ⟨j, hj, rfl⟩ := hf_ex v hv
    simp only [hR₁, Finset.mem_filter]
    exact ⟨hyRs, fun h => h j hj hvy.symm⟩
  have hR1eq : ∀ w ∈ R₁, w = y := fun w hw =>
    Finset.card_le_one.mp hR1le w hw y hyR1
  have hy0 : y ∉ R₀ := by
    intro h
    simp only [hR₀, Finset.mem_filter] at h
    simp only [hR₁, Finset.mem_filter] at hyR1
    exact hyR1.2 h.2
  have hR0pos : R₀.Nonempty := Finset.card_pos.mp (by omega)
  refine cut_closed hb y R₀ hy0 hR0pos ?_ ⟨a, ?_, ?_⟩
  · intro w hw w' hww' hw'y
    simp only [hR₀, Finset.mem_filter] at hw
    by_cases hwl : w' ∈ l
    · obtain ⟨j, hj, rfl⟩ := hf_ex w' hwl
      exact absurd hww' (hw.2 j hj)
    · by_contra hn
      have hw'R : w' ∈ R₁ := by
        simp only [hR₁, hR₀, Finset.mem_filter] at hn ⊢
        have hw'Rs : w' ∈ Rs := by simp [hRs, hwl]
        exact ⟨hw'Rs, fun h => hn ⟨hw'Rs, h⟩⟩
      exact hw'y (hR1eq w' hw'R)
  · intro h
    exact hy (by rw [← h]; exact List.head_mem hne)
  · intro h
    simp only [hR₀, hRs, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h.1 (List.head_mem hne)
lemma b25_hx0 [Nontrivial V] [DecidableRel G.Adj] {x₀ : V}
    (hmin : ∀ v, G.degree x₀ ≤ G.degree v) : ∀ v, v ≠ x₀ → secondSmallestDegree G ≤ G.degree v := by
  intro v hv
  by_contra hlt
  push Not at hlt
  have hlen : 1 < (degreeSequence G).length := by
    simp only [degreeSequence, Multiset.length_sort, Multiset.card_map, Finset.card_val,
      Finset.card_univ]
    exact Fintype.one_lt_card
  have hsorted : (degreeSequence G).Pairwise (· ≤ ·) := by
    simp [degreeSequence]
  have hb : secondSmallestDegree G = (degreeSequence G)[1] := by
    unfold secondSmallestDegree
    rw [List.getD_eq_getElem _ _ hlen]
  have hle1 : ((degreeSequence G).filter (fun d => decide (d < secondSmallestDegree G))).length ≤ 1 := by
    rcases hds : degreeSequence G with _ | ⟨a, _ | ⟨b, tail⟩⟩
    · simp [hds] at hlen
    · simp [hds] at hlen
    · have hbb : secondSmallestDegree G = b := by
        simp [secondSmallestDegree, hds]
      rw [hds] at hsorted
      have ht : ∀ t ∈ tail, b ≤ t := by
        intro t ht
        exact (List.pairwise_cons.mp (List.pairwise_cons.mp hsorted).2).1 t ht
      rw [hbb]
      simp only [List.filter_cons]
      have : tail.filter (fun d => decide (d < b)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro t htt; have := ht t htt; simp; omega
      simp only [this]
      by_cases h1 : a < b <;> simp [h1]
  have hcnt : 2 ≤ (Finset.univ.filter (fun w => G.degree w < secondSmallestDegree G)).card := by
    have h2 : ({x₀, v} : Finset V) ⊆ Finset.univ.filter (fun w => G.degree w < secondSmallestDegree G) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hw with rfl | rfl
      · exact lt_of_le_of_lt (hmin v) hlt
      · exact hlt
    have := Finset.card_le_card h2
    rwa [Finset.card_pair (Ne.symm hv)] at this
  have heq : ((degreeSequence G).filter (fun d => decide (d < secondSmallestDegree G))).length
      = (Finset.univ.filter (fun w => G.degree w < secondSmallestDegree G)).card := by
    have hm : (degreeSequence G : Multiset ℕ) = Finset.univ.val.map (fun w => G.degree w) := by
      simp [degreeSequence]
    have := congrArg (fun m : Multiset ℕ => (m.filter (fun d => d < secondSmallestDegree G)).card) hm
    simp only [Multiset.filter_map, Multiset.card_map] at this
    rw [Finset.card_def, Finset.filter_val]
    have h3 : (Multiset.filter (fun d => d < secondSmallestDegree G) (degreeSequence G : Multiset ℕ)).card
        = ((degreeSequence G).filter (fun d => decide (d < secondSmallestDegree G))).length := by
      simp [Multiset.filter_coe]
    rw [← h3]
    simpa [Function.comp_def] using this
  omega
end Aux
end OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R2
end

section
open Finset SimpleGraph Graph189ExteriorGap
open OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2_H2_R2
namespace Graph189SixOrder
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem of_deletions (hc : G.Connected)
    (bound : MaxEvenBound G)
    (six : G.secondSmallestDegree=6) (order : Fintype.card V≤19)
    (hn : 2*G.secondSmallestDegree+3 ≤ Fintype.card V) (uncut : ∀ c : V, (G.induce {v : V | v≠c}).Connected) :
    Traceable G := by
  classical
  have upper (v : V) : G.distEven v≤1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans bound
  have cap (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by simpa only [Nat.add_comm] using upper v
  obtain ⟨z,hz⟩ := G.exists_minimal_degree_vertex
  have hmin (v : V) : G.degree z ≤ G.degree v := by rw [←hz]; exact G.minDegree_le_degree v
  have high := b25_hx0 (G:=G) hmin
  obtain ham | ⟨l,hne,hnd,hch,hmem,hhd,hlast,hmax,hlt⟩ := Cadre.exists_cadre hc upper hn hmin
  · exact ham
  exfalso
  have minLength := Cadre.m_ge hc uncut upper hmin high (h11 hc upper hn) hne hnd hch hmem hhd hlast hmax hlt
  let p := Walk.ofSupport l hne hch
  have supp : p.support=l := Walk.support_ofSupport hne hch
  have hp : p.IsPath := Walk.IsPath.mk' (by rwa [supp])
  have contains : z∈p.support := by rwa [supp]
  obtain ⟨i,hi,atZ⟩ := List.mem_iff_getElem.mp contains
  let t : Fin p.support.length := ⟨i,hi⟩
  have eq : p.support[t.val]=z := atZ
  have longest {a b} (q : G.Walk a b) (hq : q.IsPath) (seen : z∈q.support) : q.length ≤ p.length := by
    have h := hmax q.support hq.support_nodup q.isChain_adj_support seen
    rw [←supp,q.length_support,p.length_support] at h
    omega
  have mx : ∀ {a b}, ∀ q : G.Walk a b, q.IsPath → p.support[t.val]∈q.support → q.length ≤ p.length :=
    fun q hq h => longest q hq (eq ▸ h)
  let E := (p.support.toFinsetᶜ : Finset V)
  have total := card_add_card_compl p.support.toFinset
  rw [List.toFinset_card_of_nodup hp.support_nodup] at total
  change p.support.length+E.card=Fintype.card V at total
  rw [←supp] at minLength hlt
  have nonempty : E.Nonempty := card_pos.mp (by omega)
  obtain ⟨size,routes,M,sz,links⟩ := Graph189SixExterior.data p hp t mx six order cap
    (fun miss => high _ (fun e => miss (by simpa only [e] using contains))) nonempty (by change E.card≤5; omega)
  change E.card=5 at size
  have common {i j} (r : G.Walk i j) (hr : r.IsPath) (retained : p.support[t.val]∈r.support)
      (same : r.length=p.length) (w : V) (hw : w∈r.support) (x : V) (hx : x∉r.support)
      (y : V) (hy : y∉r.support) (wx : G.Adj w x) : G.Adj w y := by
    have count := card_add_card_compl r.support.toFinset
    rw [List.toFinset_card_of_nodup hr.support_nodup] at count
    have len : r.support.length=p.support.length := by rw [r.length_support,same,←p.length_support]
    have keep : z∈r.support := eq ▸ retained
    obtain ⟨j,hj,atZ⟩ := List.mem_iff_getElem.mp keep
    let T : Fin r.support.length := ⟨j,hj⟩
    have mx' : ∀ {u v}, ∀ q : G.Walk u v, q.IsPath → r.support[T.val]∈q.support → q.length ≤ r.length := by
      intro _ _ q hq ht
      rw [same]
      apply longest q hq
      simpa only [T,atZ] using ht
    obtain ⟨_,_,_,_,both⟩ := Graph189SixExterior.data r hr T mx' six order cap
      (fun miss => high _ (fun e => miss (by simpa only [e] using keep))) (card_pos.mp (by omega)) (by omega)
    obtain ⟨l,hl,ev⟩ := List.mem_iff_getElem.mp hw
    rw [←ev] at wx ⊢
    exact (both y (by simpa using hy) ⟨l,hl⟩).mpr ((both x (by simpa using hx) ⟨l,hl⟩).mp wx)
  exact two_mark_exchange p hp t mx E (by omega) (fun {v} h => by simpa [E] using h)
    routes M sz links common (by omega) (by intro v _; have := cap v; omega)
theorem traceable (hc : G.Connected)
    (bound : MaxEvenBound G)
    (six : G.secondSmallestDegree=6) (order : Fintype.card V≤19) :
    Traceable G := by
  classical
  have upper (v : V) : G.distEven v≤1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans bound
  by_cases short : Fintype.card V≤2*G.secondSmallestDegree+2
  · exact OMA.R_WrittenOnTheWallII_GraphConjecture189_conjecture189_R2.theorem_C hc upper short
  have hn : 2*G.secondSmallestDegree+3 ≤ Fintype.card V := by omega
  by_cases uncut : ∀ c : V, (G.induce {v : V | v≠c}).Connected
  swap
  · push Not at uncut
    exact Graph189CutH1.cut_vertex_case G hc upper hn uncut
  exact of_deletions hc bound six order hn uncut
end Graph189SixOrder
end

section
open Finset SimpleGraph
namespace Graph189SixOriginal
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V} [DecidableRel G.Adj]
theorem traceable_six (hc : G.Connected)
    (cap : MaxEvenBound G)
    (degree : G.secondSmallestDegree=6) : Traceable G := by
  classical
  by_cases small : Fintype.card V≤19
  · exact Graph189SixOrder.traceable hc cap degree small
  exact Graph189SixAllConnected.large hc cap degree (by omega)
end Graph189SixOriginal
end

section
open SimpleGraph Finset
namespace Graph189FullProof
theorem original : Graph189ParentAssembly.ExactStatement.{u} := by
  intro V _ _ _ G _ hc cap
  classical
  by_contra bad
  have lo : 7 ≤ G.secondSmallestDegree := by
    by_contra! lower
    by_cases two : G.secondSmallestDegree≤2
    · exact bad (Graph189LowDegreeResidual.traceable_low_degree hc cap two)
    by_cases three : G.secondSmallestDegree=3
    · exact bad (Graph189ThreeOriginal.traceable_three hc cap three)
    by_cases four : G.secondSmallestDegree=4
    · exact bad (Graph189FourOriginal.traceable_four hc cap four)
    by_cases five : G.secondSmallestDegree=5
    · exact bad (Graph189FiveOriginal.traceable_five hc cap five)
    exact bad (Graph189SixOriginal.traceable_six hc cap (by omega))
  by_cases big : 3*G.secondSmallestDegree+2 < Fintype.card V
  swap
  · exact bad (Graph189ModerateSeven.original hc cap lo (by omega))
  have floor : 4*G.secondSmallestDegree ≤ Fintype.card V+5 := by
    by_contra! short
    exact bad (Graph189ModerateEight.original_below_four hc cap lo short)
  have upper (v : V) : G.distEven v≤1+G.secondSmallestDegree :=
    (le_max' _ _ (mem_image_of_mem _ (mem_univ v))).trans cap
  have point (v : V) : G.distEven v ≤ G.secondSmallestDegree+1 := by
    simpa only [Nat.add_comm] using upper v
  have uncut : ∀v : V,(G.induce {u : V | u≠v}).Connected := by
    intro v
    by_contra h
    exact bad (Graph189CutH1.cut_vertex_case G hc upper (by omega) ⟨v,h⟩)
  have two := Graph189ParentConnectivity.two_of_deletions hc (by omega) uncut
  have minimum : 3 ≤ G.minDegree := by
    by_contra! low
    obtain ⟨z,hz⟩ := G.exists_minimal_degree_vertex
    have lower := Graph189CutSides.connectivity_le_degree (G:=G) z
    have eq : G.degree z=2 := by omega
    have count := Graph189LayerCutoff.order_of_small_degree G hc z G.secondSmallestDegree point (by omega)
    rw [eq] at count
    omega
  by_cases highConn : 3 ≤ G.vertexConnectivity
  · by_cases large : 22 ≤ G.secondSmallestDegree
    · by_cases five : 5 ≤ G.vertexConnectivity
      · exact bad (Graph189WidthSectors.five hc cap five (by omega))
      by_cases four : G.vertexConnectivity=4
      · by_cases high : 31 ≤ G.secondSmallestDegree
        · exact bad (Graph189FourCut.traceable_of_31 hc cap four high)
        exact bad (Graph189WidthSectors.four hc cap four (by omega) (by omega))
      exact bad (Graph189ThreeConnectivity.traceable_ge22 hc cap large (by omega))
    have hi : G.secondSmallestDegree≤21 := by omega
    by_cases endOrder : Fintype.card V≤5*G.secondSmallestDegree-5
    · exact bad (Graph189ExteriorLeaf.three_connected_of_long_cycles hc cap lo hi endOrder
        minimum highConn (Graph189FanCycle.induced_long_cycles G))
    exact bad (Graph189LastCliqueOrders.traceable hc cap lo hi (by omega))
  have conn : G.vertexConnectivity=2 := by omega
  obtain ⟨A,B,p,q,ne,sides,conA,conB,twoA,twoB,least⟩ :=
    Graph189TwoCutSelect.exists_connected_least_cut conn (by omega) minimum lo point
  have size : ({p,q}:Finset V).card=2 := by simp [ne]
  have sc : ({p,q}:Finset V).card ≤ G.vertexConnectivity := by omega
  let C (H : Finset V) := ∃x∈H,∀i∈({p,q}:Finset V),G.Adj x i
  have free {H : Finset V} (absent : ¬C H) (v : V) (vh : v∈H) : ¬(G.Adj v p ∧ G.Adj v q) := by
    rintro ⟨vp,vq⟩
    apply absent
    refine ⟨v,vh,fun i hi => ?_⟩
    rcases (show i=p ∨ i=q by simpa using hi) with rfl|rfl
    · exact vp
    · exact vq
  apply bad
  by_cases a : C A
  · by_cases b : C B
    · exact Graph189SmallMixedPair.both hc cap lo minimum big sides rfl ne sc conA conB twoA twoB least a b
    by_cases adj : G.Adj p q
    · exact Graph189AdjacentPrivateCut.above_moderate hc cap sides.swap sc rfl adj lo big (free b)
    exact Graph189SmallMixedPair.nonadjacent_no_upper hc cap lo minimum big floor sides sc rfl ne adj
      conA conB a (free b) (Or.inl least)
  by_cases b : C B
  · by_cases adj : G.Adj p q
    · exact Graph189AdjacentPrivateCut.above_moderate hc cap sides sc rfl adj lo big (free a)
    exact Graph189SmallMixedPair.nonadjacent_no_upper hc cap lo minimum big floor sides.swap sc rfl ne adj
      conB conA b (free a) (Or.inr (least B A {p,q} sides.swap size))
  exact Graph189SmallPrivatePair.private_from_seven hc cap lo big minimum floor sides rfl ne sc (free a) (free b) conA conB
end Graph189FullProof
end
