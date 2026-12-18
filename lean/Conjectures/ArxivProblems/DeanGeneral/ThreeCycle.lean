import Conjectures.ArxivProblems.DeanGeneral.ThreeTrees

namespace DeanThreeProof
open SimpleGraph

/- Adapted from Open Math Agents #9511, MrSeizy and contributors, Apache 2.0. -/
/- ### Section 4: Chen-Saito one-deficient theorem and main proof -/

def wVert {V : Type*} {G : SimpleGraph V} : ∀ {u v : V}, G.Walk u v → ℕ → V
  | u, _, .nil, _ => u
  | u, _, .cons _ _, 0 => u
  | _, _, .cons _ rest, k + 1 => wVert rest k

@[simp]
lemma wVert_zero {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    wVert p 0 = u := by
  cases p <;> rfl

lemma wVert_length {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    wVert p p.length = v := by
  induction p with
  | nil => rfl
  | cons _ rest ih =>
    simp only [Walk.length_cons, wVert]
    exact ih

lemma wVert_adj_succ {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    ∀ {k : ℕ}, k < p.length → G.Adj (wVert p k) (wVert p (k + 1)) := by
  induction p with
  | nil =>
    intro k hk
    simp at hk
  | cons hadj rest ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [wVert, wVert_zero]
      exact hadj
    | succ k' =>
      simp only [Walk.length_cons] at hk
      exact ih (by omega)

lemma wVert_mem_support {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    ∀ {k : ℕ}, k ≤ p.length → wVert p k ∈ p.support := by
  induction p with
  | nil =>
    intro _ _
    simp [wVert]
  | cons _ rest ih =>
    intro k hk
    cases k with
    | zero => simp [wVert]
    | succ k' =>
      simp only [Walk.length_cons] at hk
      simp only [wVert, Walk.support_cons, List.mem_cons]
      exact Or.inr (ih (by omega))

lemma wVert_mem_tail {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) :
    ∀ {k : ℕ}, 1 ≤ k → k ≤ p.length → wVert p k ∈ p.support.tail := by
  cases p with
  | nil =>
    intro k hk1 hk2
    simp at hk2
    omega
  | cons _ rest =>
    intro k hk1 hk2
    cases k with
    | zero => omega
    | succ k' =>
      simp only [Walk.length_cons] at hk2
      simp only [wVert, Walk.support_cons, List.tail_cons]
      exact wVert_mem_support rest (by omega)

lemma mem_support_iff_wVert {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (w : V) :
    w ∈ p.support ↔ ∃ k ≤ p.length, wVert p k = w := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_singleton, Walk.length_nil, Nat.le_zero, exists_eq_left,
      wVert]
    exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
  | cons _ rest ih =>
    simp only [Walk.support_cons, List.mem_cons, Walk.length_cons, ih]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨k + 1, by omega, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      cases k with
      | zero => exact Or.inl rfl
      | succ k' => exact Or.inr ⟨k', by omega, rfl⟩

lemma nodup_tail_wVert_inj {V : Type*} {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hnd : p.support.tail.Nodup) :
    ∀ {i j : ℕ}, 1 ≤ i → i ≤ p.length → 1 ≤ j → j ≤ p.length →
      wVert p i = wVert p j → i = j := by
  induction p with
  | nil =>
    intro i _ hi1 hi2
    simp at hi2
    omega
  | @cons a b c _ rest ih =>
    simp only [Walk.support_cons, List.tail_cons, Walk.length_cons] at hnd ⊢
    rw [support_eq_cons_tail rest, List.nodup_cons] at hnd
    intro i j hi1 hi2 hj1 hj2 heq
    cases i with
    | zero => omega
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        simp only [wVert] at heq
        cases i' with
        | zero =>
          cases j' with
          | zero => rfl
          | succ j'' =>
            exfalso
            rw [wVert_zero] at heq
            have hv := wVert_mem_tail rest (k := j'' + 1) (by omega) (by omega)
            rw [← heq] at hv
            exact hnd.1 hv
        | succ i'' =>
          cases j' with
          | zero =>
            exfalso
            rw [wVert_zero] at heq
            have hv := wVert_mem_tail rest (k := i'' + 1) (by omega) (by omega)
            rw [heq] at hv
            exact hnd.1 hv
          | succ j'' =>
            exact congrArg (· + 1) (ih hnd.2 (by omega) (by omega) (by omega) (by omega) heq)

lemma isCycle_to_cyclicSeq {V : Type*} [DecidableEq V] {G : SimpleGraph V} {v0 : V}
    {C : G.Walk v0 v0} (hC : C.IsCycle) :
    let m := C.length
    let c := fun i ↦ wVert C (i % m)
    IsCyclicSeq G m c ∧
      (∀ w : V, w ∈ C.support ↔ ∃ i < m, c i = w) ∧
      C.support.toFinset = (Finset.range m).image c ∧
      C.support.toFinset.card = m := by
  set m := C.length
  set c : ℕ → V := fun i ↦ wVert C (i % m)
  have hm3 : 3 ≤ m := hC.three_le_length
  have hm_pos : 0 < m := by omega
  have hnd : C.support.tail.Nodup := hC.support_nodup
  have hinj : ∀ {i j : ℕ}, i < m → j < m → c i = c j → i = j := by
    intro i j hi hj heq
    dsimp only [c] at heq
    rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at heq
    by_cases hi0 : i = 0
    · subst i
      by_cases hj0 : j = 0
      · exact hj0.symm
      · exfalso
        rw [wVert_zero] at heq
        have heq_m : wVert C m = wVert C j := (wVert_length C).trans heq
        have := nodup_tail_wVert_inj hnd (by omega) le_rfl (by omega) (by omega) heq_m
        omega
    · by_cases hj0 : j = 0
      · subst j
        exfalso
        rw [wVert_zero] at heq
        have heq_m : wVert C i = wVert C m := heq.trans (wVert_length C).symm
        have := nodup_tail_wVert_inj hnd (by omega) (by omega) (by omega) le_rfl heq_m
        omega
      · exact nodup_tail_wVert_inj hnd (by omega) (by omega) (by omega) (by omega) heq
  have hadj_c : ∀ i : ℕ, G.Adj (c i) (c (i + 1)) := by
    intro i
    dsimp only [c]
    set r := i % m
    have hr : r < m := Nat.mod_lt i hm_pos
    have hadj_r : G.Adj (wVert C r) (wVert C (r + 1)) := wVert_adj_succ C hr
    have hdiv := Nat.div_add_mod i m
    by_cases hrm : r + 1 < m
    · have hmod1 : (i + 1) % m = r + 1 := by
        have heq_i : i + 1 = (r + 1) + m * (i / m) := by omega
        rw [heq_i, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrm]
      rwa [hmod1]
    · have hrm_eq : r + 1 = m := by omega
      have hmod0 : (i + 1) % m = 0 := by
        have heq_i : i + 1 = m * (i / m + 1) := by
          have : m * (i / m + 1) = m * (i / m) + m := by ring
          omega
        rw [heq_i, Nat.mul_mod_right]
      rw [hmod0, wVert_zero]
      rw [hrm_eq] at hadj_r
      change G.Adj (wVert C r) (wVert C C.length) at hadj_r
      rwa [wVert_length C] at hadj_r
  have hc : IsCyclicSeq G m c :=
    { three_le := hm3
      per := fun i ↦ by dsimp only [c]; rw [Nat.add_mod_right]
      adj := hadj_c
      inj := hinj }
  have hsupp : ∀ w : V, w ∈ C.support ↔ ∃ i < m, c i = w := by
    intro w
    rw [mem_support_iff_wVert]
    constructor
    · rintro ⟨k, hkm, rfl⟩
      by_cases hlt : k < m
      · refine ⟨k, hlt, ?_⟩
        dsimp only [c]
        rw [Nat.mod_eq_of_lt hlt]
      · have hkeq : k = m := by omega
        subst k
        refine ⟨0, hm_pos, ?_⟩
        dsimp only [c]
        rw [Nat.zero_mod, wVert_zero, wVert_length]
    · rintro ⟨i, him, rfl⟩
      refine ⟨i, le_of_lt him, ?_⟩
      dsimp only [c]
      rw [Nat.mod_eq_of_lt him]
  have hfin : C.support.toFinset = (Finset.range m).image c := by
    ext w
    rw [List.mem_toFinset, hsupp, Finset.mem_image]
    simp only [Finset.mem_range]
  have hcard : C.support.toFinset.card = m := by
    rw [hfin, Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj heq
    exact hinj (Finset.mem_coe.mp hi |> Finset.mem_range.mp)
      (Finset.mem_coe.mp hj |> Finset.mem_range.mp) heq
  exact ⟨hc, hsupp, hfin, hcard⟩

lemma cycle_of_path_and_edge {V : Type*} {G : SimpleGraph V} {a b : V}
    {p : G.Walk a b} (hp : p.IsPath) (hlen : 2 ≤ p.length) (hadj : G.Adj a b) :
    ∃ C : G.Walk a a, C.IsCycle ∧ C.length = p.length + 1 ∧
      ∀ v ∈ C.support, v ∈ p.support := by
  set e : G.Walk a b := .cons hadj .nil
  have he : e.IsPath := Walk.IsPath.cons Walk.IsPath.nil
    (by simp only [Walk.support_nil, List.mem_singleton]; exact G.ne_of_adj hadj)
  have hdisj : p.support.tail.Disjoint e.reverse.support.tail := by
    rw [List.disjoint_left]
    intro t htp hte
    have hte_rev : t ∈ e.reverse.support.tail := hte
    have h_eq_rev : e.reverse.support = [b, a] := by
      rw [Walk.support_reverse]
      simp [e]
    rw [h_eq_rev] at hte_rev
    simp only [List.tail_cons, List.mem_singleton] at hte_rev
    have hnd := hp.support_nodup
    rw [support_eq_cons_tail p, List.nodup_cons] at hnd
    exact hnd.1 (hte_rev ▸ htp)
  refine ⟨p.append e.reverse, hp.isCycle_append he.reverse hdisj (Or.inl (by omega)), ?_, ?_⟩
  · simp [e, Walk.length_append]
  · intro v hv
    rw [Walk.support_append] at hv
    rcases List.mem_append.mp hv with hv1 | hv2
    · exact hv1
    · have h_eq_rev : e.reverse.support = [b, a] := by
        rw [Walk.support_reverse]
        simp [e]
      rw [h_eq_rev] at hv2
      simp only [List.tail_cons, List.mem_singleton] at hv2
      rw [hv2]
      exact Walk.start_mem_support p

lemma exists_cycle_of_deg_ge_two {U : Type*} [Fintype U] [DecidableEq U] [Nonempty U]
    (H : SimpleGraph U) [DecidableRel H.Adj] (hdeg : ∀ u : U, 2 ≤ H.degree u) :
    ∃ (v : U) (C : H.Walk v v), C.IsCycle := by
  classical
  have hcard_pos : 0 < Fintype.card U := Fintype.card_pos
  have path_lt : ∀ {a b : U} {p : H.Walk a b}, p.IsPath → p.length < Fintype.card U := by
    intro a b p hp
    have hle := hp.support_nodup.length_le_card
    rw [Walk.length_support] at hle
    omega
  set S : Finset ℕ := (Finset.range (Fintype.card U)).filter
    (fun k ↦ ∃ (a b : U) (p : H.Walk a b), p.IsPath ∧ p.length = k)
  have h0S : 0 ∈ S := by
    obtain ⟨u0⟩ := ‹Nonempty U›
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨hcard_pos, u0, u0, .nil, Walk.IsPath.nil, rfl⟩
  set L := S.max' ⟨0, h0S⟩
  have hLS : L ∈ S := S.max'_mem ⟨0, h0S⟩
  simp only [S, Finset.mem_filter, Finset.mem_range] at hLS
  rcases hLS with ⟨_, a, b, p, hp, hpL⟩
  have hnb_sub : ∀ w ∈ H.neighborFinset a, w ∈ p.support := by
    intro w hw
    by_contra hnot
    have hadj_aw : H.Adj a w := (H.mem_neighborFinset _ _).mp hw
    set p' : H.Walk w b := .cons hadj_aw.symm p
    have hp'_path : p'.IsPath := Walk.IsPath.cons hp hnot
    have hL1_mem : L + 1 ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨by simpa [p', hpL] using path_lt hp'_path, w, b, p', hp'_path, by simp [p', hpL]⟩
    have hle_max : L + 1 ≤ L := S.le_max' (L + 1) hL1_mem
    omega
  have hnb_card : 2 ≤ (H.neighborFinset a).card := by
    rw [card_neighborFinset_eq_degree]
    exact hdeg a
  cases p with
  | nil =>
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (H.neighborFinset a).card)
    have hwa : w = a := by simpa using hnb_sub w hw
    exact (H.ne_of_adj ((H.mem_neighborFinset _ _).mp hw) hwa.symm).elim
  | @cons _ a1 _ hadj_a1 rest =>
    obtain ⟨w, hw_nb, hwa1⟩ := Finset.exists_mem_ne hnb_card a1
    have hadj_aw : H.Adj a w := (H.mem_neighborFinset _ _).mp hw_nb
    have hw_supp : w ∈ (Walk.cons hadj_a1 rest).support := hnb_sub w hw_nb
    set q := (Walk.cons hadj_a1 rest).takeUntil w hw_supp
    have hq_path : q.IsPath := hp.takeUntil hw_supp
    have hq_ge1 : 1 ≤ q.length := one_le_length_of_ne (H.ne_of_adj hadj_aw) q
    have hq_ge2 : 2 ≤ q.length := by
      by_contra hlt2
      have hq1 : q.length = 1 := by omega
      have hspec := Walk.take_spec (Walk.cons hadj_a1 rest) hw_supp
      change q.append _ = Walk.cons hadj_a1 rest at hspec
      have hw1 := congrArg (fun x ↦ wVert x 1) hspec
      have h_rhs : wVert (Walk.cons hadj_a1 rest) 1 = a1 := wVert_zero rest
      have walk_len1 : ∀ {x y : U} (w1 : H.Walk x y) (w2 : H.Walk y b),
          w1.length = 1 → wVert (w1.append w2) 1 = y := by
        intro x y w1 w2 hw_len
        cases w1 with
        | nil => cases hw_len
        | @cons _ _ _ _ q_tl =>
          cases q_tl with
          | nil => exact wVert_zero w2
          | cons _ _ => cases hw_len
      have h_lhs : wVert (q.append ((Walk.cons hadj_a1 rest).dropUntil w hw_supp)) 1 = w :=
        walk_len1 q _ hq1
      exact hwa1 (h_lhs.symm.trans (hw1.trans h_rhs))
    obtain ⟨C, hC, _, _⟩ := cycle_of_path_and_edge hq_path hq_ge2 hadj_aw
    exact ⟨a, C, hC⟩

lemma two_paths_across_comp {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r u v q0 w_out : V}
    (h2G : IsTwoConn G) (hdeg : ∀ w : V, w ≠ r → 3 ≤ G.degree w)
    (huv : u ≠ v)
    (hq0 : q0 ∈ Finset.univ \ ({u, v} : Finset V))
    (hQ_card : 2 ≤ (compIn G (Finset.univ \ ({u, v} : Finset V)) q0).card)
    (hw_out_Q : w_out ∉ compIn G (Finset.univ \ ({u, v} : Finset V)) q0)
    (hw_out_u : w_out ≠ u) (hw_out_v : w_out ≠ v) :
    let Q := compIn G (Finset.univ \ ({u, v} : Finset V)) q0
    ∃ (p1 p2 : G.Walk u v), p1.IsPath ∧ p2.IsPath ∧ p1.length % 3 ≠ p2.length % 3 ∧
      (∀ t ∈ p1.support, t ∈ Q ∨ t = u ∨ t = v) ∧
      (∀ t ∈ p2.support, t ∈ Q ∨ t = u ∨ t = v) := by
  set U := Finset.univ \ ({u, v} : Finset V)
  set Q := compIn G U q0
  have hq0Q : q0 ∈ Q := self_mem_compIn hq0
  have hu_not_Q : u ∉ Q := fun hm ↦ by
    have h := compIn_subset hm; simp [U] at h
  have hv_not_Q : v ∉ Q := fun hm ↦ by
    have h := compIn_subset hm; simp [U] at h
  -- Both `u` and `v` have neighbors in `Q` since `IsTwoConn G` and `w_out ∉ Q ∪ {u, v}`.
  have hex_u : ∃ qu ∈ Q, G.Adj u qu := by
    have hq0_ne_v : q0 ≠ v := fun h ↦ hv_not_Q (h ▸ hq0Q)
    obtain ⟨p, hp⟩ := (reachable_induce_iff (U := {t : V | t ≠ v}) hq0_ne_v hw_out_v).mp
      ((h2G.2 v) ⟨q0, hq0_ne_v⟩ ⟨w_out, hw_out_v⟩)
    obtain ⟨qu, hquQ, z_ex, hz_exQ, hadj_qz, hz_supp, _⟩ := first_exit Q hq0Q hw_out_Q p
    have hz_ne_v : z_ex ≠ v := hp z_ex hz_supp
    have hz_eq_u : z_ex = u := by
      by_contra hneu
      have hzU : z_ex ∈ U := by simp [U, hneu, hz_ne_v]
      exact compIn_no_edge_out hquQ hzU hz_exQ hadj_qz
    rw [hz_eq_u] at hadj_qz
    exact ⟨qu, hquQ, hadj_qz.symm⟩
  have hex_v : ∃ qv ∈ Q, G.Adj v qv := by
    have hq0_ne_u : q0 ≠ u := fun h ↦ hu_not_Q (h ▸ hq0Q)
    obtain ⟨p, hp⟩ := (reachable_induce_iff (U := {t : V | t ≠ u}) hq0_ne_u hw_out_u).mp
      ((h2G.2 u) ⟨q0, hq0_ne_u⟩ ⟨w_out, hw_out_u⟩)
    obtain ⟨qv, hqvQ, z_ex, hz_exQ, hadj_qz, hz_supp, _⟩ := first_exit Q hq0Q hw_out_Q p
    have hz_ne_u : z_ex ≠ u := hp z_ex hz_supp
    have hz_eq_v : z_ex = v := by
      by_contra hnev
      have hzU : z_ex ∈ U := by simp [U, hz_ne_u, hnev]
      exact compIn_no_edge_out hqvQ hzU hz_exQ hadj_qz
    rw [hz_eq_v] at hadj_qz
    exact ⟨qv, hqvQ, hadj_qz.symm⟩
  rcases hex_u with ⟨qu, hquQ, hadj_u_qu⟩
  rcases hex_v with ⟨qv, hqvQ, hadj_v_qv⟩
  set SQ := Q ∪ ({u, v} : Finset V)
  set GQ := G.induce (SQ : Set V)
  set uQ : {w : V // w ∈ (SQ : Set V)} := ⟨u, by simp [SQ]⟩
  set vQ : {w : V // w ∈ (SQ : Set V)} := ⟨v, by simp [SQ]⟩
  set zQ : {w : V // w ∈ (SQ : Set V)} :=
    if hrSQ : r ∈ (SQ : Set V) then ⟨r, hrSQ⟩ else uQ
  have huvQ : uQ ≠ vQ := fun heq ↦ huv (Subtype.mk.inj heq)
  have hcard_SQ : 4 ≤ Fintype.card (SQ : Set V) := by
    have hc_eq : Fintype.card (SQ : Set V) = SQ.card := by
      exact Fintype.card_coe SQ
    have hdisj_Q_uv : Disjoint Q ({u, v} : Finset V) := by
      simp [Finset.disjoint_insert_right, hu_not_Q, hv_not_Q]
    have hcard_u : SQ.card = Q.card + 2 := by
      rw [Finset.card_union_of_disjoint hdisj_Q_uv, Finset.card_pair huv]
    omega
  have h2GQ : IsTwoConn (addEdge GQ uQ vQ) := by
    set KQ := addEdge GQ uQ vQ
    have hadj_uvQ : KQ.Adj uQ vQ := addEdge_adj_self GQ huvQ
    have hQ_conn := connected_induce_compIn (G := G) hq0
    have hcut_uQ : (KQ.induce {t | t ≠ uQ}).Connected := by
      apply connected_induce_of_base vQ huvQ.symm
      intro t ht
      by_cases htv : t = vQ
      · subst htv; exact Reachable.refl _
      · have htQ : t.1 ∈ Q := by
          have hm : t.1 ∈ SQ := t.2
          simp only [SQ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with hm | h_eq | h_eq
          · exact hm
          · exact (ht (Subtype.ext h_eq)).elim
          · exact (htv (Subtype.ext h_eq)).elim
        obtain ⟨p⟩ := hQ_conn.preconnected ⟨qv, hqvQ⟩ ⟨t.1, htQ⟩
        let mapQ : ∀ {x1 x2 : {w : V // w ∈ (Q : Set V)}}
            (wlk : (G.induce (Q : Set V)).Walk x1 x2),
            (KQ.induce {z | z ≠ uQ}).Walk
              ⟨⟨x1.1, Finset.mem_coe.mpr (Finset.mem_union_left _ x1.2)⟩,
                fun heq ↦ hu_not_Q (Subtype.mk.inj heq ▸ x1.2)⟩
              ⟨⟨x2.1, Finset.mem_coe.mpr (Finset.mem_union_left _ x2.2)⟩,
                fun heq ↦ hu_not_Q (Subtype.mk.inj heq ▸ x2.2)⟩ := by
          intro x1 x2 wlk
          induction wlk with
          | nil => exact .nil
          | @cons y1 y2 _ hadj tl ihtl =>
            have hadj' : (KQ.induce {z | z ≠ uQ}).Adj
                ⟨⟨y1.1, Finset.mem_coe.mpr (Finset.mem_union_left _ y1.2)⟩,
                  fun heq ↦ hu_not_Q (Subtype.mk.inj heq ▸ y1.2)⟩
                ⟨⟨y2.1, Finset.mem_coe.mpr (Finset.mem_union_left _ y2.2)⟩,
                  fun heq ↦ hu_not_Q (Subtype.mk.inj heq ▸ y2.2)⟩ :=
              Or.inl (induce_adj_val hadj)
            exact .cons hadj' ihtl
        have hqv_ne : (⟨qv, Finset.mem_coe.mpr (Finset.mem_union_left _ hqvQ)⟩ :
            {w : V // w ∈ (SQ : Set V)}) ≠ uQ :=
          fun heq ↦ hu_not_Q (Subtype.mk.inj heq ▸ hqvQ)
        have hadj_v_qvQ : (KQ.induce {z | z ≠ uQ}).Adj ⟨vQ, huvQ.symm⟩ ⟨_, hqv_ne⟩ :=
          Or.inl hadj_v_qv
        exact hadj_v_qvQ.reachable.trans ⟨mapQ p⟩
    have hcut_vQ : (KQ.induce {t | t ≠ vQ}).Connected := by
      apply connected_induce_of_base uQ huvQ
      intro t ht
      by_cases htu : t = uQ
      · subst htu; exact Reachable.refl _
      · have htQ : t.1 ∈ Q := by
          have hm : t.1 ∈ SQ := t.2
          simp only [SQ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with hm | h_eq | h_eq
          · exact hm
          · exact (htu (Subtype.ext h_eq)).elim
          · exact (ht (Subtype.ext h_eq)).elim
        obtain ⟨p⟩ := hQ_conn.preconnected ⟨qu, hquQ⟩ ⟨t.1, htQ⟩
        let mapQ : ∀ {x1 x2 : {w : V // w ∈ (Q : Set V)}}
            (wlk : (G.induce (Q : Set V)).Walk x1 x2),
            (KQ.induce {z | z ≠ vQ}).Walk
              ⟨⟨x1.1, Finset.mem_coe.mpr (Finset.mem_union_left _ x1.2)⟩,
                fun heq ↦ hv_not_Q (Subtype.mk.inj heq ▸ x1.2)⟩
              ⟨⟨x2.1, Finset.mem_coe.mpr (Finset.mem_union_left _ x2.2)⟩,
                fun heq ↦ hv_not_Q (Subtype.mk.inj heq ▸ x2.2)⟩ := by
          intro x1 x2 wlk
          induction wlk with
          | nil => exact .nil
          | @cons y1 y2 _ hadj tl ihtl =>
            have hadj' : (KQ.induce {z | z ≠ vQ}).Adj
                ⟨⟨y1.1, Finset.mem_coe.mpr (Finset.mem_union_left _ y1.2)⟩,
                  fun heq ↦ hv_not_Q (Subtype.mk.inj heq ▸ y1.2)⟩
                ⟨⟨y2.1, Finset.mem_coe.mpr (Finset.mem_union_left _ y2.2)⟩,
                  fun heq ↦ hv_not_Q (Subtype.mk.inj heq ▸ y2.2)⟩ :=
              Or.inl (induce_adj_val hadj)
            exact .cons hadj' ihtl
        have hqu_ne : (⟨qu, Finset.mem_coe.mpr (Finset.mem_union_left _ hquQ)⟩ :
            {w : V // w ∈ (SQ : Set V)}) ≠ vQ :=
          fun heq ↦ hv_not_Q (Subtype.mk.inj heq ▸ hquQ)
        have hadj_u_quQ : (KQ.induce {z | z ≠ vQ}).Adj ⟨uQ, huvQ⟩ ⟨_, hqu_ne⟩ :=
          Or.inl hadj_u_qu
        exact hadj_u_quQ.reachable.trans ⟨mapQ p⟩
    refine ⟨?_, fun c ↦ ?_⟩
    · have hr0 : ∀ t, KQ.Reachable uQ t := by
        intro t
        by_cases htv : t = vQ
        · subst htv; exact hadj_uvQ.reachable
        · obtain ⟨p⟩ := hcut_vQ ⟨uQ, huvQ⟩ ⟨t, htv⟩
          exact ⟨liftWalk p⟩
      exact @Connected.mk _ KQ (fun t1 t2 ↦ (hr0 t1).symm.trans (hr0 t2)) ⟨uQ⟩
    · by_cases hcu : c = uQ
      · subst hcu; exact hcut_uQ
      · by_cases hcv : c = vQ
        · subst hcv; exact hcut_vQ
        · have hcQ : c.1 ∈ Q := by
            have hm : c.1 ∈ SQ := c.2
            simp only [SQ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with hm | h_eq | h_eq
            · exact hm
            · exact (hcu (Subtype.ext h_eq)).elim
            · exact (hcv (Subtype.ext h_eq)).elim
          have hu_ne_c : uQ ≠ c := Ne.symm hcu
          have hv_ne_c : vQ ≠ c := Ne.symm hcv
          have hadj_uv_sub : (KQ.induce {t | t ≠ c}).Adj ⟨uQ, hu_ne_c⟩ ⟨vQ, hv_ne_c⟩ :=
            hadj_uvQ
          apply connected_induce_of_base uQ hu_ne_c
          intro t ht
          by_cases htu : t = uQ
          · subst htu; exact Reachable.refl _
          · by_cases htv : t = vQ
            · subst htv; exact hadj_uv_sub.reachable
            · have htQ : t.1 ∈ Q := by
                have hm : t.1 ∈ SQ := t.2
                simp only [SQ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
                rcases hm with hm | h_eq | h_eq
                · exact hm
                · exact (htu (Subtype.ext h_eq)).elim
                · exact (htv (Subtype.ext h_eq)).elim
              have htc1 : t.1 ≠ c.1 := fun heq ↦ ht (Subtype.ext heq)
              have hwc1 : w_out ≠ c.1 := fun h ↦ hw_out_Q (h ▸ hcQ)
              obtain ⟨p, hp⟩ := (reachable_induce_iff (U := {w : V | w ≠ c.1})
                htc1 hwc1).mp ((h2G.2 c.1) ⟨t.1, htc1⟩ ⟨w_out, hwc1⟩)
              obtain ⟨q', hq'Q, w_ex, hw_exQ, hadj_qw, _, r_wk, hr_wk⟩ :=
                first_exit Q htQ hw_out_Q p
              have hw_uv : w_ex = u ∨ w_ex = v := by
                by_contra hnot
                push Not at hnot
                have hwU : w_ex ∈ U := by simp [U, hnot.1, hnot.2]
                exact compIn_no_edge_out hq'Q hwU hw_exQ hadj_qw
              have hq'_sub : (⟨q', Finset.mem_coe.mpr (Finset.mem_union_left _ hq'Q)⟩ :
                  {w : V // w ∈ (SQ : Set V)}) ≠ c := by
                intro heq
                exact hp q' (hr_wk q' (Walk.end_mem_support r_wk)).2 (Subtype.mk.inj heq)
              have liftToKQ : ∀ {x1 x2 : V} (hx1 : x1 ∈ Q) (hx2 : x2 ∈ Q)
                  (h1c : (⟨x1, Finset.mem_coe.mpr (Finset.mem_union_left _ hx1)⟩ :
                    {w : V // w ∈ (SQ : Set V)}) ≠ c)
                  (h2c : (⟨x2, Finset.mem_coe.mpr (Finset.mem_union_left _ hx2)⟩ :
                    {w : V // w ∈ (SQ : Set V)}) ≠ c)
                  (wlk : G.Walk x1 x2),
                  (∀ s ∈ wlk.support, ∃ hs : s ∈ Q,
                    (⟨s, Finset.mem_coe.mpr (Finset.mem_union_left _ hs)⟩ :
                      {w : V // w ∈ (SQ : Set V)}) ≠ c) →
                  (KQ.induce {z | z ≠ c}).Reachable ⟨_, h1c⟩ ⟨_, h2c⟩ := by
                intro x1 x2 hx1 hx2 h1c h2c wlk
                induction wlk with
                | nil => intro _; exact Reachable.refl _
                | @cons s1 s2 _ hadj_s tl ihtl =>
                  intro hmem
                  obtain ⟨hs2Q, hs2c⟩ := hmem s2 (by simp)
                  have hadj_KQ : (KQ.induce {z | z ≠ c}).Adj ⟨_, h1c⟩ ⟨_, hs2c⟩ :=
                    Or.inl hadj_s
                  exact hadj_KQ.reachable.trans
                    (ihtl hs2Q hx2 hs2c h2c (fun s hs ↦ hmem s (by simp [hs])))
              have hr_KQ : (KQ.induce {z | z ≠ c}).Reachable ⟨t, ht⟩ ⟨_, hq'_sub⟩ := by
                have ht_eq : (⟨t.1, Finset.mem_coe.mpr (Finset.mem_union_left _ htQ)⟩ :
                    {w : V // w ∈ (SQ : Set V)}) = t := Subtype.ext rfl
                have hr0_KQ := liftToKQ htQ hq'Q (ht_eq.symm ▸ ht) hq'_sub r_wk
                  (fun s hs ↦ ⟨(hr_wk s hs).1,
                    fun heq ↦ hp s (hr_wk s hs).2 (Subtype.mk.inj heq)⟩)
                convert hr0_KQ
              rcases hw_uv with hwu | hwv
              · rw [hwu] at hadj_qw
                have hadj_uq : (KQ.induce {z | z ≠ c}).Adj ⟨uQ, hu_ne_c⟩ ⟨_, hq'_sub⟩ :=
                  Or.inl hadj_qw.symm
                exact hadj_uq.reachable.trans hr_KQ.symm
              · rw [hwv] at hadj_qw
                have hadj_vq : (KQ.induce {z | z ≠ c}).Adj ⟨vQ, hv_ne_c⟩ ⟨_, hq'_sub⟩ :=
                  Or.inl hadj_qw.symm
                exact hadj_uv_sub.reachable.trans (hadj_vq.reachable.trans hr_KQ.symm)
  have hdegGQ : ∀ w : {x : V // x ∈ (SQ : Set V)},
      w ≠ uQ → w ≠ vQ → w ≠ zQ → 3 ≤ GQ.degree w := by
    intro w hwu hwv hwz
    have hwQ : w.1 ∈ Q := by
      have hm : w.1 ∈ SQ := w.2
      simp only [SQ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | h_eq | h_eq
      · exact hm
      · exact (hwu (Subtype.ext h_eq)).elim
      · exact (hwv (Subtype.ext h_eq)).elim
    have hw_eq : (⟨w.1, Finset.mem_coe.mpr (Finset.mem_union_left _ hwQ)⟩ :
        {x : V // x ∈ (SQ : Set V)}) = w := Subtype.ext rfl
    rw [← hw_eq, degree_induce_compIn_union hwQ]
    · apply hdeg w.1
      intro hwr
      apply hwz
      dsimp only [zQ]
      rw [dite_eq_left (hwr ▸ w.2)]
      exact Subtype.ext hwr
    · intro t ht
      simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at ht
      exact ht
  obtain ⟨q1, q2, hq1_path, hq2_path, hq_mod⟩ :=
    two_paths_mod3_z _ GQ uQ vQ zQ le_rfl hcard_SQ huvQ h2GQ hdegGQ
  have supp_lift : ∀ (qi : GQ.Walk uQ vQ),
      ∀ t ∈ (liftWalk qi).support, t ∈ Q ∨ t = u ∨ t = v := by
    intro qi t ht
    have htSQ : t ∈ SQ := Finset.mem_coe.mp (support_liftWalk_subset qi t ht)
    simp only [SQ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at htSQ
    exact htSQ
  refine ⟨liftWalk q1, liftWalk q2, isPath_liftWalk hq1_path, isPath_liftWalk hq2_path, ?_,
    supp_lift q1, supp_lift q2⟩
  simpa using hq_mod

lemma no_two_large_comps {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {r u v q1 q2 : V}
    (hno_mod3 : ¬ HasMod3Cycle G)
    (h2G : IsTwoConn G) (hdeg : ∀ w : V, w ≠ r → 3 ≤ G.degree w)
    (huv : u ≠ v)
    (hq1 : q1 ∈ Finset.univ \ ({u, v} : Finset V))
    (hq2 : q2 ∈ Finset.univ \ ({u, v} : Finset V))
    (hdisj : Disjoint (compIn G (Finset.univ \ ({u, v} : Finset V)) q1)
                      (compIn G (Finset.univ \ ({u, v} : Finset V)) q2))
    (hcard1 : 2 ≤ (compIn G (Finset.univ \ ({u, v} : Finset V)) q1).card)
    (hcard2 : 2 ≤ (compIn G (Finset.univ \ ({u, v} : Finset V)) q2).card) :
    False := by
  set U := Finset.univ \ ({u, v} : Finset V)
  set Q1 := compIn G U q1
  set Q2 := compIn G U q2
  have hq1_Q1 : q1 ∈ Q1 := self_mem_compIn hq1
  have hq2_Q2 : q2 ∈ Q2 := self_mem_compIn hq2
  have hq2_not_Q1 : q2 ∉ Q1 := Finset.disjoint_right.mp hdisj hq2_Q2
  have hq1_not_Q2 : q1 ∉ Q2 := Finset.disjoint_left.mp hdisj hq1_Q1
  have hq1_uv : q1 ≠ u ∧ q1 ≠ v := by
    simp only [U, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and, not_or] at hq1
    exact hq1
  have hq2_uv : q2 ≠ u ∧ q2 ≠ v := by
    simp only [U, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
      Finset.mem_singleton, true_and, not_or] at hq2
    exact hq2
  obtain ⟨p1, p2, hp1, hp2, hp_mod, hp1_s, hp2_s⟩ :=
    two_paths_across_comp h2G hdeg huv hq1 hcard1 hq2_not_Q1 hq2_uv.1 hq2_uv.2
  obtain ⟨r1, r2, hr1, hr2, hr_mod, hr1_s, hr2_s⟩ :=
    two_paths_across_comp h2G hdeg huv hq2 hcard2 hq1_not_Q2 hq1_uv.1 hq1_uv.2
  have pair_disj : ∀ (pa rb : G.Walk u v),
      (∀ t ∈ pa.support, t ∈ Q1 ∨ t = u ∨ t = v) →
      (∀ t ∈ rb.support, t ∈ Q2 ∨ t = u ∨ t = v) →
      ∀ t ∈ pa.support, t ∈ rb.support → t = u ∨ t = v := by
    intro pa rb hpa hrb t h1 h2
    rcases hpa t h1 with ht1 | htu | htv
    · rcases hrb t h2 with ht2 | htu | htv
      · exact (Finset.disjoint_left.mp hdisj ht1 ht2).elim
      · exact Or.inl htu
      · exact Or.inr htv
    · exact Or.inl htu
    · exact Or.inr htv
  have hcomb : (p1.length + r1.length) % 3 = 0 ∨ (p1.length + r2.length) % 3 = 0 ∨
      (p2.length + r1.length) % 3 = 0 ∨ (p2.length + r2.length) % 3 = 0 := by omega
  rcases hcomb with h0 | h0 | h0 | h0
  · exact hno_mod3 (cycle_of_two_paths_mod3 huv hp1 hr1 (pair_disj p1 r1 hp1_s hr1_s) h0)
  · exact hno_mod3 (cycle_of_two_paths_mod3 huv hp1 hr2 (pair_disj p1 r2 hp1_s hr2_s) h0)
  · exact hno_mod3 (cycle_of_two_paths_mod3 huv hp2 hr1 (pair_disj p2 r1 hp2_s hr1_s) h0)
  · exact hno_mod3 (cycle_of_two_paths_mod3 huv hp2 hr2 (pair_disj p2 r2 hp2_s hr2_s) h0)

lemma sort_three_lt {m : ℕ} {s : Finset ℕ} (hs3 : 3 ≤ s.card) (hlt : ∀ i ∈ s, i < m) :
    ∃ i0 i1 i2 : ℕ, i0 ∈ s ∧ i1 ∈ s ∧ i2 ∈ s ∧ i0 < i1 ∧ i1 < i2 ∧ i2 < m := by
  have hne0 : s.Nonempty := Finset.card_pos.mp (by omega)
  set i0 := s.min' hne0
  have hi0 : i0 ∈ s := s.min'_mem hne0
  set s1 := s.erase i0
  have hs1_card : 2 ≤ s1.card := by rw [Finset.card_erase_of_mem hi0]; omega
  have hne1 : s1.Nonempty := Finset.card_pos.mp (by omega)
  set i1 := s1.min' hne1
  have hi1_s1 : i1 ∈ s1 := s1.min'_mem hne1
  have hi1 : i1 ∈ s := Finset.mem_of_mem_erase hi1_s1
  have hi0_lt_i1 : i0 < i1 := lt_of_le_of_ne (s.min'_le i1 hi1) (Finset.ne_of_mem_erase hi1_s1).symm
  set s2 := s1.erase i1
  have hs2_card : 1 ≤ s2.card := by rw [Finset.card_erase_of_mem hi1_s1]; omega
  have hne2 : s2.Nonempty := Finset.card_pos.mp (by omega)
  set i2 := s2.min' hne2
  have hi2_s2 : i2 ∈ s2 := s2.min'_mem hne2
  have hi2_s1 : i2 ∈ s1 := Finset.mem_of_mem_erase hi2_s2
  have hi2 : i2 ∈ s := Finset.mem_of_mem_erase hi2_s1
  have hi1_lt_i2 : i1 < i2 := lt_of_le_of_ne (s1.min'_le i2 hi2_s1) (Finset.ne_of_mem_erase hi2_s2).symm
  exact ⟨i0, i1, i2, hi0, hi1, hi2, hi0_lt_i1, hi1_lt_i2, hlt i2 hi2⟩

theorem one_deficient :
    ∀ (N : ℕ) {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (r : V),
      Fintype.card V = N →
      3 ≤ Fintype.card V →
      G.Connected →
      (∀ v : V, v ≠ r → 3 ≤ G.degree v) →
      HasMod3Cycle G := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro V _ _ G _ r hN hcard3 hG_conn hdeg
    by_contra hno_mod3
    -- Triangle-free helper.
    have no_tri : ∀ x y z : V, G.Adj x y → G.Adj y z → ¬ G.Adj x z := by
      intro x y z hxy hyz hxz
      apply hno_mod3
      have hne_yz : y ≠ z := G.ne_of_adj hyz
      set p : G.Walk x z := .cons hxy (.cons hyz .nil)
      have hp : p.IsPath := by
        apply Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil (by simp [hne_yz]))
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false, not_or]
        exact ⟨G.ne_of_adj hxy, G.ne_of_adj hxz⟩
      obtain ⟨C, hC, hC_len, _⟩ := cycle_of_path_and_edge hp (by simp [p]) hxz
      exact ⟨x, C, hC, by rw [hC_len]; simp [p]⟩
    -- Step 2.1: `5 ≤ Fintype.card V`.
    have hcard5 : 5 ≤ Fintype.card V := by
      by_contra hlt5
      -- Pick a vertex `u ≠ r`: since `3 ≤ Fintype.card V`, `u` has degree `≥ 3`, so `4 ≤ card V`!
      obtain ⟨u, _, hur⟩ : ∃ u ∈ (Finset.univ : Finset V), u ≠ r :=
        Finset.exists_mem_ne (by simp; omega) r
      have hu3 : 3 ≤ G.degree u := hdeg u hur
      have hlt_u := G.degree_lt_card_verts u
      have hcard4 : Fintype.card V = 4 := by omega
      -- Since `card V = 4` and `3 ≤ G.degree u`, `u` is adjacent to all 3 other vertices!
      -- Also pick `v ≠ r` with `v ≠ u`: `v` also has `3 ≤ G.degree v`, so `v` is adjacent to a third vertex `w`, forming triangle `u - v - w`!
      have hsub_ur : ({u, r} : Finset V).card ≤ 2 := Finset.card_le_two
      obtain ⟨v, _, hv_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := {u, r}) (t := Finset.univ) (by simp [hcard4]; omega)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_not
      have hv3 : 3 ≤ G.degree v := hdeg v hv_not.2
      -- Both `G.neighborFinset u` and `G.neighborFinset v` have size `3` inside `Finset.univ` of size `4`:
      -- Look at `G.neighborFinset u ∩ G.neighborFinset v`: inside `univ \ {u, v}` (size 2), `u` has `≥ 2` neighbors (`v` plus `≥ 2` others!) and `v` has `≥ 2` neighbors (`u` plus `≥ 2` others!), so they share a neighbor `w` AND `G.Adj u v`!
      have hadj_uv : G.Adj u v := by
        by_contra hnot_uv
        have hsub : G.neighborFinset u ⊆ Finset.univ \ ({u, v} : Finset V) := by
          intro t ht
          have hadj_ut := (G.mem_neighborFinset _ _).mp ht
          rw [Finset.mem_sdiff]
          refine ⟨Finset.mem_univ t, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨(G.ne_of_adj hadj_ut).symm, fun htv ↦ hnot_uv (htv ▸ hadj_ut)⟩
        have hc1 := Finset.card_le_card hsub
        have hc2 : (Finset.univ \ ({u, v} : Finset V)).card = 2 := by
          have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({u, v} : Finset V))
          rw [Finset.card_univ, Finset.card_pair (Ne.symm hv_not.1), hcard4] at hs
          omega
        rw [card_neighborFinset_eq_degree] at hc1
        omega
      have hex_w : ∃ w : V, w ∈ G.neighborFinset u ∩ G.neighborFinset v := by
        by_contra hemp
        push Not at hemp
        have hdisj_nb : Disjoint (G.neighborFinset u) (G.neighborFinset v) :=
          Finset.disjoint_left.mpr (fun w hwu hwv ↦ hemp w (Finset.mem_inter.mpr ⟨hwu, hwv⟩))
        have hle_u : (G.neighborFinset u ∪ G.neighborFinset v).card ≤ Fintype.card V :=
          Finset.card_le_univ _
        rw [Finset.card_union_of_disjoint hdisj_nb, card_neighborFinset_eq_degree,
          card_neighborFinset_eq_degree] at hle_u
        omega
      rcases hex_w with ⟨w, hw⟩
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw
      exact no_tri u v w hadj_uv hw.2 hw.1
    -- Step 2.2: `IsTwoConn G` (1-cut reduction using IH on a component avoiding `r`).
    have h2G : IsTwoConn G := by
      refine ⟨hG_conn, fun b ↦ ?_⟩
      by_contra hb_cut
      set Ub := Finset.univ.erase b
      have hUb_ne : Ub.Nonempty := by
        apply Finset.card_pos.mp
        rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ]
        omega
      have hnc_Ub : ¬ (G.induce (Ub : Set V)).Connected := by
        intro hconn
        apply hb_cut
        apply connected_induce_of_base hUb_ne.choose (Finset.mem_erase.mp hUb_ne.choose_spec).1
        intro a ha
        have haUb : a ∈ Ub := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
        obtain ⟨p, hp⟩ := (reachable_induce_iff hUb_ne.choose_spec haUb).mp
          (hconn.preconnected ⟨_, hUb_ne.choose_spec⟩ ⟨a, haUb⟩)
        exact (reachable_induce_iff _ ha).mpr ⟨p, fun w hw ↦ (Finset.mem_erase.mp (hp w hw)).1⟩
      obtain ⟨u1, hu1, u2, hu2, hdisj12⟩ :=
        not_connected_induce_exists_disjoint_compIn hUb_ne hnc_Ub
      -- At least one of `compIn G Ub u1` and `compIn G Ub u2` avoids `r`!
      have hex_no_r : ∃ u0 ∈ Ub, r ∉ compIn G Ub u0 ∧
          ∃ w_other ∈ Ub, w_other ∉ compIn G Ub u0 := by
        by_cases hr1 : r ∈ compIn G Ub u1
        · refine ⟨u2, hu2, Finset.disjoint_left.mp hdisj12 hr1, u1, hu1, ?_⟩
          exact Finset.disjoint_left.mp hdisj12 (self_mem_compIn hu1)
        · refine ⟨u1, hu1, hr1, u2, hu2, ?_⟩
          exact Finset.disjoint_right.mp hdisj12 (self_mem_compIn hu2)
      rcases hex_no_r with ⟨u0, hu0, hr_not_C0, w_other, hw_other_Ub, hw_not_C0⟩
      set C0 := compIn G Ub u0
      have hu0_C0 : u0 ∈ C0 := self_mem_compIn hu0
      set S0 := C0 ∪ ({b} : Finset V)
      have hb_not_C0 : b ∉ C0 := fun hm ↦ (Finset.mem_erase.mp (compIn_subset hm)).1 rfl
      have hdeg_u0 : 3 ≤ (G.induce (S0 : Set V)).degree
          ⟨u0, Finset.mem_coe.mpr (Finset.mem_union_left _ hu0_C0)⟩ := by
        rw [degree_induce_compIn_union hu0_C0]
        · exact hdeg u0 (fun h ↦ hr_not_C0 (h ▸ hu0_C0))
        · intro w hw
          simp only [Ub, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase,
            and_true, true_and, not_not] at hw
          exact Finset.mem_singleton.mpr hw
      have hcard_S0 : 4 ≤ Fintype.card (S0 : Set V) := by
        have hlt := (G.induce (S0 : Set V)).degree_lt_card_verts
          ⟨u0, Finset.mem_coe.mpr (Finset.mem_union_left _ hu0_C0)⟩
        omega
      have hlt_S0 : Fintype.card (S0 : Set V) < N := by
        have hc_eq : Fintype.card (S0 : Set V) = S0.card := by
          exact Fintype.card_coe S0
        have hlt_card : S0.card < Fintype.card V := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
          refine ⟨w_other, Finset.mem_univ _, ?_⟩
          simp [S0, hw_not_C0, (Finset.mem_erase.mp hw_other_Ub).1]
        omega
      -- `G.induce S0` is connected!
      have hconn_S0 : (G.induce (S0 : Set V)).Connected := by
        obtain ⟨p_ub⟩ := hG_conn u0 b
        obtain ⟨q', hq'C0, w_ex, hw_exC0, hadj_qw, _, _, _⟩ :=
          first_exit C0 hu0_C0 hb_not_C0 p_ub
        have hw_eq_b : w_ex = b := by
          by_contra hneb
          exact compIn_no_edge_out hq'C0 (Finset.mem_erase.mpr ⟨hneb, Finset.mem_univ _⟩)
            hw_exC0 hadj_qw
        rw [hw_eq_b] at hadj_qw
        have hbS0 : b ∈ (S0 : Set V) := by simp [S0]
        apply connected_induce_of_base b hbS0
        intro a haS0
        have ha_cases : a ∈ C0 ∨ a = b := by
          have hm : a ∈ S0 := Finset.mem_coe.mp haS0
          simp only [S0, Finset.mem_union, Finset.mem_singleton] at hm
          exact hm
        rcases ha_cases with haC0 | rfl
        · have hC0_conn := connected_induce_compIn (G := G) hu0
          obtain ⟨p_qa⟩ := hC0_conn.preconnected ⟨q', hq'C0⟩ ⟨a, haC0⟩
          have hq'S0 : q' ∈ (S0 : Set V) := Finset.mem_coe.mpr (Finset.mem_union_left _ hq'C0)
          have hadj_bq : (G.induce (S0 : Set V)).Adj ⟨b, hbS0⟩ ⟨q', hq'S0⟩ := hadj_qw.symm
          have hreach_qa : (G.induce (S0 : Set V)).Reachable ⟨q', hq'S0⟩ ⟨a, haS0⟩ :=
            (reachable_induce_iff hq'S0 haS0).mpr ⟨liftWalk p_qa, fun t ht ↦
              Finset.mem_coe.mpr (Finset.mem_union_left _
                (Finset.mem_coe.mp (support_liftWalk_subset p_qa t ht)))⟩
          exact hadj_bq.reachable.trans hreach_qa
        · exact Reachable.refl _
      have hdeg_S0 : ∀ v : {w : V // w ∈ (S0 : Set V)},
          v ≠ ⟨b, by simp [S0]⟩ → 3 ≤ (G.induce (S0 : Set V)).degree v := by
        intro v hvb
        have hvC0 : v.1 ∈ C0 := by
          have hm : v.1 ∈ S0 := v.2
          simp only [S0, Finset.mem_union, Finset.mem_singleton] at hm
          rcases hm with hm | h_eq
          · exact hm
          · exact (hvb (Subtype.ext h_eq)).elim
        have hv_eq : (⟨v.1, Finset.mem_coe.mpr (Finset.mem_union_left _ hvC0)⟩ :
            {w : V // w ∈ (S0 : Set V)}) = v := Subtype.ext rfl
        rw [← hv_eq, degree_induce_compIn_union hvC0]
        · exact hdeg v.1 (fun h ↦ hr_not_C0 (h ▸ hvC0))
        · intro w hw
          simp only [Ub, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_erase,
            and_true, true_and, not_not] at hw
          exact Finset.mem_singleton.mpr hw
      have hcyc_S0 := ih _ hlt_S0 (G.induce (S0 : Set V)) ⟨b, by simp [S0]⟩
        rfl (by omega) hconn_S0 hdeg_S0
      exact hno_mod3 (HasMod3Cycle.of_embedding (Embedding.induce (S0 : Set V)) hcyc_S0)
    -- Step 2.4: `G` has no `4`-cycle (maximal `K_{2, t}` + `contractTwo` + `two_paths_mod3_z`).
    have no_c4 : ¬ ∃ a1 b1 a2 b2 : V,
        a1 ≠ a2 ∧ b1 ≠ b2 ∧ G.Adj a1 b1 ∧ G.Adj b1 a2 ∧ G.Adj a2 b2 ∧ G.Adj b2 a1 := by
      rintro ⟨a1, b1, a2, b2, ha12, hb12, hab11, hba12, hab22, hba21⟩
      classical
      let IsK2t : Finset V × Finset V → Prop := fun p ↦
        p.1.card = 2 ∧ 2 ≤ p.2.card ∧ Disjoint p.1 p.2 ∧
          ∀ s ∈ p.1, ∀ t ∈ p.2, G.Adj s t
      have hinit : IsK2t ({a1, a2}, {b1, b2}) := by
        refine ⟨Finset.card_pair ha12, by rw [Finset.card_pair hb12], ?_, ?_⟩
        · rw [Finset.disjoint_left]
          intro x hxS hxT
          simp only [Finset.mem_insert, Finset.mem_singleton] at hxS hxT
          rcases hxS with rfl | rfl <;> rcases hxT with h_eq | h_eq
          · exact G.ne_of_adj hab11 h_eq
          · exact G.ne_of_adj hba21 h_eq.symm
          · exact G.ne_of_adj hba12 h_eq.symm
          · exact G.ne_of_adj hab22 h_eq
        · intro s hs t ht
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
          rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
          · exact hab11
          · exact hba21.symm
          · exact hba12.symm
          · exact hab22
      set FK := (Finset.univ : Finset (Finset V × Finset V)).filter IsK2t
      have hFK_ne : FK.Nonempty := ⟨({a1, a2}, {b1, b2}),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinit⟩⟩
      obtain ⟨⟨S, T⟩, hST_mem, hST_max⟩ :=
        Finset.exists_max_image FK (fun p ↦ p.2.card) hFK_ne
      have hST : IsK2t (S, T) := (Finset.mem_filter.mp hST_mem).2
      dsimp only [IsK2t] at hST
      rcases hST with ⟨hS_card, hT_card, hdisj_ST, hadj_ST⟩
      have hmax_T : ∀ S' T' : Finset V, IsK2t (S', T') → T'.card ≤ T.card :=
        fun S' T' h' ↦ hST_max (S', T') (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
      obtain ⟨s1, s2, hs12, hS_eq⟩ : ∃ s1 s2 : V, s1 ≠ s2 ∧ S = {s1, s2} := by
        rcases Finset.card_eq_two.mp hS_card with ⟨x, y, hxy, heq⟩
        exact ⟨x, y, hxy, heq⟩
      have hs1S : s1 ∈ S := by rw [hS_eq]; simp
      have hs2S : s2 ∈ S := by rw [hS_eq]; simp
      have hS_indep : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := by
        intro x hx y hy hxy
        obtain ⟨t0, ht0⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
        exact no_tri x y t0 hxy (hadj_ST y hy t0 ht0) (hadj_ST x hx t0 ht0)
      have hT_indep : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y := by
        intro x hx y hy hxy
        exact no_tri x y s1 hxy (hadj_ST s1 hs1S y hy).symm (hadj_ST s1 hs1S x hx).symm
      -- Helper to build `w - y1 - s1 - t3 - s2 - y2 - w` (`6`-cycle) from two paths `(4 + 2 = 6)`.
      have six_cycle_T : ∀ (w y1 y2 t3 : V),
          w ∉ S ∪ T → y1 ∈ T → y2 ∈ T → t3 ∈ T →
          y1 ≠ y2 → t3 ≠ y1 → t3 ≠ y2 →
          G.Adj w y1 → G.Adj w y2 → False := by
        intro w y1 y2 t3 hwST hy1T hy2T ht3T hy12 ht31 ht32 hwy1 hwy2
        apply hno_mod3
        have hw_ne_S : ∀ s ∈ S, w ≠ s := fun s hs h ↦ hwST (h ▸ Finset.mem_union_left _ hs)
        have hw_ne_T : ∀ t ∈ T, w ≠ t := fun t ht h ↦ hwST (h ▸ Finset.mem_union_right _ ht)
        have hST_ne : ∀ s ∈ S, ∀ t ∈ T, s ≠ t :=
          fun s hs t ht h ↦ Finset.disjoint_left.mp hdisj_ST hs (h ▸ ht)
        set P1 : G.Walk w s2 :=
          .cons hwy1 (.cons (hadj_ST s1 hs1S y1 hy1T).symm
            (.cons (hadj_ST s1 hs1S t3 ht3T) (.cons (hadj_ST s2 hs2S t3 ht3T).symm .nil)))
        set P2 : G.Walk w s2 := .cons hwy2 (.cons (hadj_ST s2 hs2S y2 hy2T).symm .nil)
        have hP2 : P2.IsPath := by
          apply Walk.IsPath.cons
            (Walk.IsPath.cons Walk.IsPath.nil (by simp [(hST_ne s2 hs2S y2 hy2T).symm]))
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false, not_or]
          exact ⟨hw_ne_T y2 hy2T, hw_ne_S s2 hs2S⟩
        have hP1 : P1.IsPath := by
          have hs_a : (Walk.cons (hadj_ST s2 hs2S t3 ht3T).symm .nil).IsPath :=
            Walk.IsPath.cons Walk.IsPath.nil (by simp [(hST_ne s2 hs2S t3 ht3T).symm])
          have hs_b : (Walk.cons (hadj_ST s1 hs1S t3 ht3T)
              (.cons (hadj_ST s2 hs2S t3 ht3T).symm .nil)).IsPath := by
            apply Walk.IsPath.cons hs_a
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false, not_or]
            exact ⟨hST_ne s1 hs1S t3 ht3T, hs12⟩
          have hs_c : (Walk.cons (hadj_ST s1 hs1S y1 hy1T).symm
              (.cons (hadj_ST s1 hs1S t3 ht3T)
                (.cons (hadj_ST s2 hs2S t3 ht3T).symm .nil))).IsPath := by
            apply Walk.IsPath.cons hs_b
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
              List.not_mem_nil, or_false, not_or]
            exact ⟨(hST_ne s1 hs1S y1 hy1T).symm, ht31.symm, (hST_ne s2 hs2S y1 hy1T).symm⟩
          apply Walk.IsPath.cons hs_c
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false, not_or]
          exact ⟨hw_ne_T y1 hy1T, hw_ne_S s1 hs1S, hw_ne_T t3 ht3T, hw_ne_S s2 hs2S⟩
        apply cycle_of_two_paths_mod3 (hw_ne_S s2 hs2S) hP1 hP2
        · intro v hv1 hv2
          simp only [P1, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hv1
          simp only [P2, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hv2
          rcases hv2 with hvw | hvy2 | hvs2
          · exact Or.inl hvw
          · exfalso
            rw [hvy2] at hv1
            rcases hv1 with h1 | h2 | h3 | h4 | h5
            · exact hw_ne_T y2 hy2T h1.symm
            · exact hy12 h2.symm
            · exact hST_ne s1 hs1S y2 hy2T h3.symm
            · exact ht32 h4.symm
            · exact hST_ne s2 hs2S y2 hy2T h5.symm
          · exact Or.inr hvs2
        · simp [P1, P2]
      -- Every `w ∉ S ∪ T` has `≤ 1` neighbor in `S ∪ T`!
      have hle1_ST : ∀ w : V, w ∉ S ∪ T → (G.neighborFinset w ∩ (S ∪ T)).card ≤ 1 := by
        intro w hwST
        rw [Finset.card_le_one]
        intro y1 hy1 y2 hy2
        by_contra hy12
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hy1 hy2
        rcases Finset.mem_union.mp hy1.2 with hy1S | hy1T <;>
          rcases Finset.mem_union.mp hy2.2 with hy2S | hy2T
        · -- Both `y1, y2 ∈ S`: `S = {y1, y2}`, so `(S, insert w T)` beats `(S, T)`!
          have hpair_S : ({y1, y2} : Finset V) = S := by
            apply Finset.eq_of_subset_of_card_le
            · intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            · rw [hS_card, Finset.card_pair hy12]
          have hw_not_T : w ∉ T := fun hm ↦ hwST (Finset.mem_union_right _ hm)
          have hw_not_S : w ∉ S := fun hm ↦ hwST (Finset.mem_union_left _ hm)
          have hk' : IsK2t (S, insert w T) := by
            refine ⟨hS_card, by rw [Finset.card_insert_of_notMem hw_not_T]; omega,
              Finset.disjoint_insert_right.mpr ⟨hw_not_S, hdisj_ST⟩, ?_⟩
            intro s hs t ht
            rcases Finset.mem_insert.mp ht with rfl | htT
            · rw [← hpair_S, Finset.mem_insert, Finset.mem_singleton] at hs
              rcases hs with rfl | rfl
              · exact hy1.1.symm
              · exact hy2.1.symm
            · exact hadj_ST s hs t htT
          have hle := hmax_T S (insert w T) hk'
          rw [Finset.card_insert_of_notMem hw_not_T] at hle
          omega
        · exact no_tri w y1 y2 hy1.1 (hadj_ST y1 hy1S y2 hy2T) hy2.1
        · exact no_tri w y2 y1 hy2.1 (hadj_ST y2 hy2S y1 hy1T) hy1.1
        · -- Both `y1, y2 ∈ T`:
          by_cases hT3 : 3 ≤ T.card
          · obtain ⟨t3, ht3T, ht3_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
              (s := {y1, y2}) (t := T) (by rw [Finset.card_pair hy12]; omega)
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht3_not
            exact six_cycle_T w y1 y2 t3 hwST hy1T hy2T ht3T hy12
              ht3_not.1 ht3_not.2 hy1.1 hy2.1
          · have hT2 : T.card = 2 := by omega
            have hpair_T : ({y1, y2} : Finset V) = T := by
              apply Finset.eq_of_subset_of_card_le
              · intro z hz
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl <;> assumption
              · rw [hT2, Finset.card_pair hy12]
            have hw_not_S : w ∉ S := fun hm ↦ hwST (Finset.mem_union_left _ hm)
            have hw_not_T : w ∉ T := fun hm ↦ hwST (Finset.mem_union_right _ hm)
            have hk' : IsK2t (T, insert w S) := by
              refine ⟨hT2, by rw [Finset.card_insert_of_notMem hw_not_S, hS_card]; omega,
                Finset.disjoint_insert_right.mpr ⟨hw_not_T, hdisj_ST.symm⟩, ?_⟩
              intro t ht s hs
              rcases Finset.mem_insert.mp hs with rfl | hsS
              · rw [← hpair_T, Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl
                · exact hy1.1.symm
                · exact hy2.1.symm
              · exact (hadj_ST s hsS t ht).symm
            have hle := hmax_T T (insert w S) hk'
            rw [Finset.card_insert_of_notMem hw_not_S, hS_card, hT2] at hle
            omega
      -- Pick `b0 ∈ T` with `b0 ≠ r`; `b0` has degree `≥ 3`, so it has a neighbor `q0 ∉ S ∪ T`!
      obtain ⟨b0, hb0T, hb0r⟩ : ∃ b0 ∈ T, b0 ≠ r := by
        by_cases hrT : r ∈ T
        · exact Finset.exists_mem_ne (by omega : 1 < T.card) r
        · obtain ⟨b0, hb0T⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
          exact ⟨b0, hb0T, fun h ↦ hrT (h ▸ hb0T)⟩
      have hex_q0 : ∃ q0 : V, q0 ∉ S ∪ T ∧ G.Adj b0 q0 := by
        by_contra hall
        push Not at hall
        have hsub : G.neighborFinset b0 ⊆ S := by
          intro z hz
          have hadj_bz := (G.mem_neighborFinset _ _).mp hz
          have hzST : z ∈ S ∪ T := by
            by_contra hnot
            exact hall z hnot hadj_bz
          rcases Finset.mem_union.mp hzST with hzS | hzT
          · exact hzS
          · exact (hT_indep b0 hb0T z hzT hadj_bz).elim
        have hc1 := Finset.card_le_card hsub
        rw [card_neighborFinset_eq_degree, hS_card] at hc1
        have := hdeg b0 hb0r
        omega
      rcases hex_q0 with ⟨q0, hq0_not_ST, hadj_b0_q0⟩
      set U_ST := Finset.univ \ (S ∪ T)
      have hq0U : q0 ∈ U_ST := Finset.mem_sdiff.mpr ⟨Finset.mem_univ q0, hq0_not_ST⟩
      set Q := compIn G U_ST q0
      have hq0Q : q0 ∈ Q := self_mem_compIn hq0U
      have hdisj_Q_ST : Disjoint Q (S ∪ T) := by
        rw [Finset.disjoint_left]
        intro x hxQ hxST
        exact (Finset.mem_sdiff.mp (compIn_subset hxQ)).2 hxST
      have hbdy_Q : ∀ q ∈ Q, ∀ w ∉ Q, G.Adj q w → w ∈ S ∪ T := by
        intro q hqQ w hwQ hadj_qw
        by_cases hwU : w ∈ U_ST
        · exact (compIn_no_edge_out hqQ hwU hwQ hadj_qw).elim
        · simp only [U_ST, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hwU
          exact hwU
      have hQ_card : 2 ≤ Q.card := by
        by_contra hlt2
        have hQ1 : Q.card = 1 := by
          have := Finset.card_pos.mpr ⟨q0, hq0Q⟩; omega
        obtain ⟨q_only, hq_eq⟩ := Finset.card_eq_one.mp hQ1
        have hq0_eq : q0 = q_only := Finset.mem_singleton.mp (hq_eq ▸ hq0Q)
        subst q_only
        have hsub : G.neighborFinset q0 ⊆ G.neighborFinset q0 ∩ (S ∪ T) := by
          intro w hw
          have hadj_qw := (G.mem_neighborFinset _ _).mp hw
          have hw_not_Q : w ∉ Q := by
            rw [hq_eq, Finset.mem_singleton]
            exact (G.ne_of_adj hadj_qw).symm
          exact Finset.mem_inter.mpr ⟨hw, hbdy_Q q0 hq0Q w hw_not_Q hadj_qw⟩
        have hc1 := Finset.card_le_card hsub
        rw [card_neighborFinset_eq_degree] at hc1
        have hc2 := hle1_ST q0 hq0_not_ST
        have hc3 := h2G.two_le_degree (by omega) q0
        omega
      set NQ := (S ∪ T).filter (fun y ↦ ∃ q ∈ Q, G.Adj q y)
      have hb0_NQ : b0 ∈ NQ := Finset.mem_filter.mpr
        ⟨Finset.mem_union_right _ hb0T, q0, hq0Q, hadj_b0_q0.symm⟩
      have hNQ_card : 2 ≤ NQ.card := by
        by_contra hlt2
        have hNQ_sub : NQ ⊆ {b0} := by
          intro y hy
          rw [Finset.mem_singleton]
          exact Finset.card_le_one.mp (by omega : NQ.card ≤ 1) y hy b0 hb0_NQ
        have hq0_ne_b0 : q0 ≠ b0 := (G.ne_of_adj hadj_b0_q0).symm
        have hs1_ne_b0 : s1 ≠ b0 :=
          fun h ↦ Finset.disjoint_left.mp hdisj_ST hs1S (h ▸ hb0T)
        have hs1_not_Q : s1 ∉ Q :=
          fun hm ↦ Finset.disjoint_left.mp hdisj_Q_ST hm (Finset.mem_union_left _ hs1S)
        obtain ⟨p, hp⟩ := (reachable_induce_iff (U := {t : V | t ≠ b0})
          hq0_ne_b0 hs1_ne_b0).mp ((h2G.2 b0) ⟨q0, hq0_ne_b0⟩ ⟨s1, hs1_ne_b0⟩)
        obtain ⟨q', hq'Q, w_ex, hw_exQ, hadj_qw, hw_supp, _⟩ :=
          first_exit Q hq0Q hs1_not_Q p
        have hw_NQ : w_ex ∈ NQ := Finset.mem_filter.mpr
          ⟨hbdy_Q q' hq'Q w_ex hw_exQ hadj_qw, q', hq'Q, hadj_qw⟩
        exact hp w_ex hw_supp (Finset.mem_singleton.mp (hNQ_sub hw_NQ))
      -- Split on whether `NQ` meets `S` or `NQ ⊆ T`!
      by_cases hNQ_S : ∃ s0 ∈ NQ, s0 ∈ S
      · -- Case A: `NQ` meets BOTH `S` (`s0`) and `T` (`b0`), contract `(S, T)`!
        rcases hNQ_S with ⟨s0, hs0_NQ, hs0S⟩
        rcases (Finset.mem_filter.mp hs0_NQ).2 with ⟨qs0, hqs0Q, hadj_qs0⟩
        have hdisj_QS : Disjoint Q S :=
          Finset.disjoint_of_subset_right Finset.subset_union_left hdisj_Q_ST
        have hdisj_QT : Disjoint Q T :=
          Finset.disjoint_of_subset_right Finset.subset_union_right hdisj_Q_ST
        set G2 := contractTwo G Q S T
        have h2G2 : IsTwoConn (addEdge G2 (.inr 0) (.inr 1)) :=
          isTwoConn_addEdge_contractTwo h2G hq0U hdisj_QS hbdy_Q
            ⟨qs0, hqs0Q, s0, hs0S, hadj_qs0⟩ ⟨q0, hq0Q, b0, hb0T, hadj_b0_q0.symm⟩
        have hcard_G2 : 4 ≤ Fintype.card ({v : V // v ∈ Q} ⊕ Fin 2) := by
          simp [Fintype.card_sum, Fintype.card_coe]; omega
        set zG2 : {v : V // v ∈ Q} ⊕ Fin 2 :=
          if hrQ : r ∈ Q then .inl ⟨r, hrQ⟩ else .inr 0
        have hdeg_G2 : ∀ x : {v : V // v ∈ Q} ⊕ Fin 2,
            x ≠ .inr 0 → x ≠ .inr 1 → x ≠ zG2 → 3 ≤ G2.degree x := by
          intro x hx0 hx1 hxz
          cases x with
          | inr j => fin_cases j; exact (hx0 rfl).elim; exact (hx1 rfl).elim
          | inl a =>
            have har : a.1 ≠ r := by
              intro h
              apply hxz
              dsimp only [zG2]
              rw [dite_eq_left (h ▸ a.2)]
              exact congrArg Sum.inl (Subtype.ext h)
            have ha_not_ST : a.1 ∉ S ∪ T := Finset.disjoint_left.mp hdisj_Q_ST a.2
            have hleS : (G.neighborFinset a.1 ∩ S).card ≤ 1 :=
              (Finset.card_le_card (Finset.inter_subset_inter_left Finset.subset_union_left)).trans
                (hle1_ST a.1 ha_not_ST)
            have hleT : (G.neighborFinset a.1 ∩ T).card ≤ 1 :=
              (Finset.card_le_card (Finset.inter_subset_inter_left Finset.subset_union_right)).trans
                (hle1_ST a.1 ha_not_ST)
            exact (hdeg a.1 har).trans (degree_le_contractTwo a (hbdy_Q a.1 a.2) hleS hleT)
        obtain ⟨c1, c2, hc1_path, hc2_path, hc_mod⟩ :=
          two_paths_mod3_z _ G2 (.inr 0) (.inr 1) zG2 le_rfl hcard_G2
            (by intro h; simp at h) h2G2 hdeg_G2
        obtain ⟨u1, hu1S, v1, hv1T, p1, hp1_path, hp1_len, hp1_supp⟩ :=
          lift_walk_contractTwo hdisj_QS hdisj_QT hdisj_ST c1 hc1_path
        obtain ⟨u2, hu2S, v2, hv2T, p2, hp2_path, hp2_len, hp2_supp⟩ :=
          lift_walk_contractTwo hdisj_QS hdisj_QT hdisj_ST c2 hc2_path
        -- Close `pi : G.Walk ui vi` (`ui ∈ S, vi ∈ T`) when `pi.length % 3 ∈ {0, 2}`!
        have close_ST : ∀ (ui vi : V) (hui : ui ∈ S) (hvi : vi ∈ T) (pi : G.Walk ui vi),
            pi.IsPath → (∀ t ∈ pi.support, t ∈ Q ∨ t = ui ∨ t = vi) →
            pi.length % 3 ≠ 1 → False := by
          intro ui vi hui hvi pi hpi_path hpi_supp hmod_ne1
          have hui_ne_vi : ui ≠ vi :=
            fun h ↦ Finset.disjoint_left.mp hdisj_ST hui (h ▸ hvi)
          by_cases hm2 : pi.length % 3 = 2
          · -- Close with direct edge `ui - vi` (`pi.length ≥ 2` since `pi.length % 3 = 2`)!
            obtain ⟨C, hC, hC_len, _⟩ :=
              cycle_of_path_and_edge hpi_path (by omega) (hadj_ST ui hui vi hvi)
            exact hno_mod3 ⟨ui, C, hC, Nat.dvd_of_mod_eq_zero (by rw [hC_len]; omega)⟩
          · -- `pi.length % 3 = 0`: close with 3-edge path `ui - v' - u' - vi` in `K_{S, T}`!
            have hm0 : pi.length % 3 = 0 := by omega
            obtain ⟨u', hu'S, hu'ne⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) ui
            obtain ⟨v', hv'T, hv'ne⟩ := Finset.exists_mem_ne (by omega : 1 < T.card) vi
            have hST_ne : ∀ s ∈ S, ∀ t ∈ T, s ≠ t :=
              fun s hs t ht h ↦ Finset.disjoint_left.mp hdisj_ST hs (h ▸ ht)
            set q3 : G.Walk ui vi :=
              .cons (hadj_ST ui hui v' hv'T)
                (.cons (hadj_ST u' hu'S v' hv'T).symm (.cons (hadj_ST u' hu'S vi hvi) .nil))
            have hq3_path : q3.IsPath := by
              have h_a : (Walk.cons (hadj_ST u' hu'S vi hvi) .nil).IsPath :=
                Walk.IsPath.cons Walk.IsPath.nil (by simp [hST_ne u' hu'S vi hvi])
              have h_b : (Walk.cons (hadj_ST u' hu'S v' hv'T).symm
                  (.cons (hadj_ST u' hu'S vi hvi) .nil)).IsPath := by
                apply Walk.IsPath.cons h_a
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false, not_or]
                exact ⟨(hST_ne u' hu'S v' hv'T).symm, hv'ne⟩
              apply Walk.IsPath.cons h_b
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false, not_or]
              exact ⟨hST_ne ui hui v' hv'T, hu'ne.symm, hui_ne_vi⟩
            apply hno_mod3 (cycle_of_two_paths_mod3 hui_ne_vi hpi_path hq3_path ?_ ?_)
            · intro t ht1 ht2
              simp only [q3, Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false] at ht2
              rcases hpi_supp t ht1 with htQ | rfl | rfl
              · exfalso
                rcases ht2 with rfl | rfl | rfl | rfl
                · exact Finset.disjoint_left.mp hdisj_QS htQ hui
                · exact Finset.disjoint_left.mp hdisj_QT htQ hv'T
                · exact Finset.disjoint_left.mp hdisj_QS htQ hu'S
                · exact Finset.disjoint_left.mp hdisj_QT htQ hvi
              · exact Or.inl rfl
              · exact Or.inr rfl
            · simp only [q3, Walk.length_cons, Walk.length_nil]
              omega
        by_cases hp1_ne1 : p1.length % 3 ≠ 1
        · exact close_ST u1 v1 hu1S hv1T p1 hp1_path hp1_supp hp1_ne1
        · have hp2_ne1 : p2.length % 3 ≠ 1 := by omega
          exact close_ST u2 v2 hu2S hv2T p2 hp2_path hp2_supp hp2_ne1
      · -- Case C: `NQ ⊆ T`!
        push Not at hNQ_S
        have hNQ_sub_T : NQ ⊆ T := by
          intro y hy
          rcases Finset.mem_union.mp (Finset.mem_filter.mp hy).1 with hyS | hyT
          · exact (hNQ_S y hy hyS).elim
          · exact hyT
        by_cases hT3 : 3 ≤ T.card
        · -- `3 ≤ T.card`: contract `({b0}, NQ.erase b0)` and close with length `2` or `4` in `K_{S, T}`!
          obtain ⟨b1_t, hb1_NQ, hb1_ne_b0⟩ := Finset.exists_mem_ne hNQ_card b0
          set X0 : Finset V := {b0}
          set X1 : Finset V := NQ.erase b0
          have hdisj_QT : Disjoint Q T :=
            Finset.disjoint_of_subset_right Finset.subset_union_right hdisj_Q_ST
          have hdisj_QX0 : Disjoint Q X0 :=
            Finset.disjoint_of_subset_right (by simp [X0, hb0T]) hdisj_QT
          have hdisj_QX1 : Disjoint Q X1 :=
            Finset.disjoint_of_subset_right
              ((Finset.erase_subset b0 NQ).trans hNQ_sub_T) hdisj_QT
          have hdisj_01 : Disjoint X0 X1 :=
            Finset.disjoint_singleton_left.mpr (Finset.notMem_erase b0 NQ)
          have hbdy_Q01 : ∀ q ∈ Q, ∀ w ∉ Q, G.Adj q w → w ∈ X0 ∪ X1 := by
            intro q hqQ w hwQ hadj_qw
            have hwNQ : w ∈ NQ :=
              Finset.mem_filter.mpr ⟨hbdy_Q q hqQ w hwQ hadj_qw, q, hqQ, hadj_qw⟩
            by_cases hwb0 : w = b0
            · rw [hwb0]; simp [X0]
            · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwb0, hwNQ⟩)
          rcases (Finset.mem_filter.mp hb1_NQ).2 with ⟨qb1, hqb1Q, hadj_qb1⟩
          set G2 := contractTwo G Q X0 X1
          have h2G2 : IsTwoConn (addEdge G2 (.inr 0) (.inr 1)) :=
            isTwoConn_addEdge_contractTwo h2G hq0U hdisj_QX0 hbdy_Q01
              ⟨q0, hq0Q, b0, by simp [X0], hadj_b0_q0.symm⟩
              ⟨qb1, hqb1Q, b1_t, Finset.mem_erase.mpr ⟨hb1_ne_b0, hb1_NQ⟩, hadj_qb1⟩
          have hcard_G2 : 4 ≤ Fintype.card ({v : V // v ∈ Q} ⊕ Fin 2) := by
            simp [Fintype.card_sum, Fintype.card_coe]; omega
          set zG2 : {v : V // v ∈ Q} ⊕ Fin 2 :=
            if hrQ : r ∈ Q then .inl ⟨r, hrQ⟩ else .inr 0
          have hdeg_G2 : ∀ x : {v : V // v ∈ Q} ⊕ Fin 2,
              x ≠ .inr 0 → x ≠ .inr 1 → x ≠ zG2 → 3 ≤ G2.degree x := by
            intro x hx0 hx1 hxz
            cases x with
            | inr j => fin_cases j; exact (hx0 rfl).elim; exact (hx1 rfl).elim
            | inl a =>
              have har : a.1 ≠ r := by
                intro h
                apply hxz
                dsimp only [zG2]
                rw [dite_eq_left (h ▸ a.2)]
                exact congrArg Sum.inl (Subtype.ext h)
              have ha_not_ST : a.1 ∉ S ∪ T := Finset.disjoint_left.mp hdisj_Q_ST a.2
              have hsub0 : X0 ⊆ S ∪ T := by
                simp [X0, Finset.mem_union_right _ hb0T]
              have hsub1 : X1 ⊆ S ∪ T :=
                ((Finset.erase_subset b0 NQ).trans hNQ_sub_T).trans Finset.subset_union_right
              exact (hdeg a.1 har).trans (degree_le_contractTwo a (hbdy_Q01 a.1 a.2)
                ((Finset.card_le_card (Finset.inter_subset_inter_left hsub0)).trans
                  (hle1_ST a.1 ha_not_ST))
                ((Finset.card_le_card (Finset.inter_subset_inter_left hsub1)).trans
                  (hle1_ST a.1 ha_not_ST)))
          obtain ⟨c1, c2, hc1_path, hc2_path, hc_mod⟩ :=
            two_paths_mod3_z _ G2 (.inr 0) (.inr 1) zG2 le_rfl hcard_G2
              (by intro h; simp at h) h2G2 hdeg_G2
          obtain ⟨u0_1, hu0_1, t_1, ht1_X1, p1, hp1_path, hp1_len, hp1_supp⟩ :=
            lift_walk_contractTwo hdisj_QX0 hdisj_QX1 hdisj_01 c1 hc1_path
          obtain ⟨u0_2, hu0_2, t_2, ht2_X1, p2, hp2_path, hp2_len, hp2_supp⟩ :=
            lift_walk_contractTwo hdisj_QX0 hdisj_QX1 hdisj_01 c2 hc2_path
          rw [Finset.mem_singleton] at hu0_1 hu0_2
          subst u0_1; subst u0_2
          have close_TT : ∀ (ti : V) (hti_X1 : ti ∈ X1) (pi : G.Walk b0 ti),
              pi.IsPath → (∀ t ∈ pi.support, t ∈ Q ∨ t = b0 ∨ t = ti) →
              pi.length % 3 ≠ 0 → False := by
            intro ti hti_X1 pi hpi_path hpi_supp hmod_ne0
            have hti_ne_b0 : ti ≠ b0 := (Finset.mem_erase.mp hti_X1).1
            have hti_T : ti ∈ T := hNQ_sub_T (Finset.mem_of_mem_erase hti_X1)
            have hST_ne : ∀ s ∈ S, ∀ t ∈ T, s ≠ t :=
              fun s hs t ht h ↦ Finset.disjoint_left.mp hdisj_ST hs (h ▸ ht)
            have hdisj_QS : Disjoint Q S :=
              Finset.disjoint_of_subset_right Finset.subset_union_left hdisj_Q_ST
            by_cases hm1 : pi.length % 3 = 1
            · -- Close with 2-edge path `b0 - s1 - ti`!
              set q2 : G.Walk b0 ti :=
                .cons (hadj_ST s1 hs1S b0 hb0T).symm (.cons (hadj_ST s1 hs1S ti hti_T) .nil)
              have hq2_path : q2.IsPath := by
                apply Walk.IsPath.cons
                  (Walk.IsPath.cons Walk.IsPath.nil (by simp [hST_ne s1 hs1S ti hti_T]))
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false, not_or]
                exact ⟨(hST_ne s1 hs1S b0 hb0T).symm, hti_ne_b0.symm⟩
              apply hno_mod3 (cycle_of_two_paths_mod3 hti_ne_b0.symm hpi_path hq2_path ?_ ?_)
              · intro t ht1 ht2
                simp only [q2, Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at ht2
                rcases hpi_supp t ht1 with htQ | rfl | rfl
                · exfalso
                  rcases ht2 with rfl | rfl | rfl
                  · exact Finset.disjoint_left.mp hdisj_QT htQ hb0T
                  · exact Finset.disjoint_left.mp hdisj_QS htQ hs1S
                  · exact Finset.disjoint_left.mp hdisj_QT htQ hti_T
                · exact Or.inl rfl
                · exact Or.inr rfl
              · simp only [q2, Walk.length_cons, Walk.length_nil]
                omega
            · -- `pi.length % 3 = 2`: pick `t3 ∈ T \ {b0, ti}`, close with 4-edge path `b0 - s1 - t3 - s2 - ti`!
              obtain ⟨t3, ht3T, ht3_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
                (s := {b0, ti}) (t := T) (by rw [Finset.card_pair hti_ne_b0.symm]; omega)
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ht3_not
              set q4 : G.Walk b0 ti :=
                .cons (hadj_ST s1 hs1S b0 hb0T).symm
                  (.cons (hadj_ST s1 hs1S t3 ht3T)
                    (.cons (hadj_ST s2 hs2S t3 ht3T).symm
                      (.cons (hadj_ST s2 hs2S ti hti_T) .nil)))
              have hq4_path : q4.IsPath := by
                have h_a : (Walk.cons (hadj_ST s2 hs2S ti hti_T) .nil).IsPath :=
                  Walk.IsPath.cons Walk.IsPath.nil (by simp [hST_ne s2 hs2S ti hti_T])
                have h_b : (Walk.cons (hadj_ST s2 hs2S t3 ht3T).symm
                    (.cons (hadj_ST s2 hs2S ti hti_T) .nil)).IsPath := by
                  apply Walk.IsPath.cons h_a
                  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                    List.not_mem_nil, or_false, not_or]
                  exact ⟨(hST_ne s2 hs2S t3 ht3T).symm, ht3_not.2⟩
                have h_c : (Walk.cons (hadj_ST s1 hs1S t3 ht3T)
                    (.cons (hadj_ST s2 hs2S t3 ht3T).symm
                      (.cons (hadj_ST s2 hs2S ti hti_T) .nil))).IsPath := by
                  apply Walk.IsPath.cons h_b
                  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                    List.not_mem_nil, or_false, not_or]
                  exact ⟨hST_ne s1 hs1S t3 ht3T, hs12, hST_ne s1 hs1S ti hti_T⟩
                apply Walk.IsPath.cons h_c
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false, not_or]
                exact ⟨(hST_ne s1 hs1S b0 hb0T).symm, Ne.symm ht3_not.1,
                  (hST_ne s2 hs2S b0 hb0T).symm, hti_ne_b0.symm⟩
              apply hno_mod3 (cycle_of_two_paths_mod3 hti_ne_b0.symm hpi_path hq4_path ?_ ?_)
              · intro t ht1 ht2
                simp only [q4, Walk.support_cons, Walk.support_nil, List.mem_cons,
                  List.not_mem_nil, or_false] at ht2
                rcases hpi_supp t ht1 with htQ | rfl | rfl
                · exfalso
                  rcases ht2 with rfl | rfl | rfl | rfl | rfl
                  · exact Finset.disjoint_left.mp hdisj_QT htQ hb0T
                  · exact Finset.disjoint_left.mp hdisj_QS htQ hs1S
                  · exact Finset.disjoint_left.mp hdisj_QT htQ ht3T
                  · exact Finset.disjoint_left.mp hdisj_QS htQ hs2S
                  · exact Finset.disjoint_left.mp hdisj_QT htQ hti_T
                · exact Or.inl rfl
                · exact Or.inr rfl
              · simp only [q4, Walk.length_cons, Walk.length_nil]
                omega
          by_cases hp1_ne0 : p1.length % 3 ≠ 0
          · exact close_TT t_1 ht1_X1 p1 hp1_path hp1_supp hp1_ne0
          · have hp2_ne0 : p2.length % 3 ≠ 0 := by omega
            exact close_TT t_2 ht2_X1 p2 hp2_path hp2_supp hp2_ne0
        · -- `T.card = 2`: `T` is a 2-cut separating `Q` (`≥ 2`) from `compIn G (univ \ T) s_i` (`≥ 2`)!
          have hT2 : T.card = 2 := by omega
          rcases Finset.card_eq_two.mp hT2 with ⟨t1, t2, ht12, hT_eq⟩
          obtain ⟨si, hsiS, hsir⟩ : ∃ si ∈ S, si ≠ r := by
            by_cases hrS : r ∈ S
            · exact Finset.exists_mem_ne (by omega : 1 < S.card) r
            · exact ⟨s1, hs1S, fun h ↦ hrS (h ▸ hs1S)⟩
          -- `si` has degree `≥ 3`, `S` is independent, `T.card = 2`, so `si` has a neighbor `w_si ∉ S ∪ T`!
          have hex_wsi : ∃ wsi : V, wsi ∉ S ∪ T ∧ G.Adj si wsi := by
            by_contra hall
            push Not at hall
            have hsub : G.neighborFinset si ⊆ T := by
              intro z hz
              have hadj_sz := (G.mem_neighborFinset _ _).mp hz
              have hzST : z ∈ S ∪ T := by
                by_contra hnot
                exact hall z hnot hadj_sz
              rcases Finset.mem_union.mp hzST with hzS | hzT
              · exact (hS_indep si hsiS z hzS hadj_sz).elim
              · exact hzT
            have hc1 := Finset.card_le_card hsub
            rw [card_neighborFinset_eq_degree, hT2] at hc1
            have := hdeg si hsir
            omega
          rcases hex_wsi with ⟨wsi, hwsi_not_ST, hadj_si_wsi⟩
          set U_T := Finset.univ \ ({t1, t2} : Finset V)
          have hU_T_eq : U_T = Finset.univ \ T := by rw [hT_eq]
          have hq0_UT : q0 ∈ U_T := by
            rw [hU_T_eq]
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ q0,
              fun hm ↦ hq0_not_ST (Finset.mem_union_right _ hm)⟩
          have hsi_UT : si ∈ U_T := by
            rw [hU_T_eq]
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ si,
              Finset.disjoint_left.mp hdisj_ST hsiS⟩
          have hwsi_UT : wsi ∈ U_T := by
            rw [hU_T_eq]
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ wsi,
              fun hm ↦ hwsi_not_ST (Finset.mem_union_right _ hm)⟩
          -- Show `compIn G U_T q0 = Q`!
          have hQ_eq_UT : compIn G U_T q0 = Q := by
            apply Finset.Subset.antisymm
            · intro x hx
              rcases mem_compIn_iff.mp hx with ⟨_, p, hp⟩
              by_contra hxQ
              obtain ⟨q', hq'Q, w_ex, hw_exQ, hadj_qw, hw_supp, _⟩ :=
                first_exit Q hq0Q hxQ p
              have hw_NQ : w_ex ∈ NQ :=
                Finset.mem_filter.mpr ⟨hbdy_Q q' hq'Q w_ex hw_exQ hadj_qw, q', hq'Q, hadj_qw⟩
              have hw_T : w_ex ∈ T := hNQ_sub_T hw_NQ
              have hw_UT : w_ex ∈ U_T := hp w_ex hw_supp
              rw [hU_T_eq] at hw_UT
              exact (Finset.mem_sdiff.mp hw_UT).2 hw_T
            · intro x hx
              rcases mem_compIn_iff.mp hx with ⟨_, p, hp⟩
              rw [mem_compIn_iff]
              have hsub_U : U_ST ⊆ U_T := by
                rw [hU_T_eq]
                exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) Finset.subset_union_right
              exact ⟨hsub_U (compIn_subset hx), p, fun w hw ↦ hsub_U (hp w hw)⟩
          have hsi_not_Q : si ∉ compIn G U_T q0 := by
            rw [hQ_eq_UT]
            exact fun hm ↦ Finset.disjoint_left.mp hdisj_Q_ST hm (Finset.mem_union_left _ hsiS)
          have hdisj_Q_Qsi : Disjoint (compIn G U_T q0) (compIn G U_T si) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            rcases mem_compIn_iff.mp hx1 with ⟨_, p1, hp1⟩
            rcases mem_compIn_iff.mp hx2 with ⟨_, p2, hp2⟩
            apply hsi_not_Q
            rw [mem_compIn_iff]
            refine ⟨hsi_UT, p1.append p2.reverse, fun w hw ↦ ?_⟩
            rw [Walk.support_append] at hw
            rcases List.mem_append.mp hw with hw1 | hw2
            · exact hp1 w hw1
            · have hw2' := List.mem_of_mem_tail hw2
              rw [Walk.support_reverse, List.mem_reverse] at hw2'
              exact hp2 w hw2'
          have hcard_Qsi : 2 ≤ (compIn G U_T si).card := by
            have hsi_mem : si ∈ compIn G U_T si := self_mem_compIn hsi_UT
            have hwsi_mem : wsi ∈ compIn G U_T si := by
              rw [mem_compIn_iff]
              refine ⟨hwsi_UT, .cons hadj_si_wsi .nil, ?_⟩
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false]
              rintro w (rfl | rfl)
              · exact hsi_UT
              · exact hwsi_UT
            have hne_sw : si ≠ wsi := G.ne_of_adj hadj_si_wsi
            have hsub_pair : ({si, wsi} : Finset V) ⊆ compIn G U_T si := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            have hc := Finset.card_le_card hsub_pair
            rw [Finset.card_pair hne_sw] at hc
            exact hc
          exact no_two_large_comps hno_mod3 h2G hdeg ht12 hq0_UT hsi_UT
            hdisj_Q_Qsi (by rw [hQ_eq_UT]; exact hQ_card) hcard_Qsi
    -- Consequence of `no_tri` and `no_c4`: every simple cycle in `G` has length `≥ 5`!
    have five_le_cycle : ∀ {w0 : V} {C : G.Walk w0 w0}, C.IsCycle → 5 ≤ C.length := by
      intro w0 C hC
      obtain ⟨hc, _, _, _⟩ := isCycle_to_cyclicSeq hC
      have hm3 : 3 ≤ C.length := hC.three_le_length
      have hne3 : C.length ≠ 3 := fun h3 ↦ hno_mod3 ⟨w0, C, hC, by rw [h3]⟩
      have hne4 : C.length ≠ 4 := by
        intro h4
        apply no_c4
        let c := fun i ↦ wVert C (i % C.length)
        have hc4 : c 4 = c 0 := by
          have h_eq4 : (4 : ℕ) = 0 + C.length := by omega
          dsimp only [c]
          rw [h_eq4]
          exact hc.per 0
        refine ⟨c 0, c 1, c 2, c 3,
          fun h ↦ by have := hc.inj (by omega) (by omega) h; omega,
          fun h ↦ by have := hc.inj (by omega) (by omega) h; omega,
          hc.adj 0, hc.adj 1, hc.adj 2, ?_⟩
        have h34 : G.Adj (c 3) (c 4) := hc.adj 3
        rwa [hc4] at h34
      omega
    -- Step 2.5: Choose an optimal cycle `C` in `G - r` and apply `cycle_tree_mod3`!
    classical
    -- First show `G - r` contains at least one cycle.
    have hex_cycle_no_r : ∃ (v0 : V) (C : G.Walk v0 v0), C.IsCycle ∧ r ∉ C.support := by
      set Sr : Set V := {v : V | v ≠ r}
      obtain ⟨u0, _, hu0r⟩ : ∃ u0 ∈ (Finset.univ : Finset V), u0 ≠ r :=
        Finset.exists_mem_ne (by simp; omega) r
      have : Nonempty {v : V // v ∈ Sr} := ⟨⟨u0, hu0r⟩⟩
      have hdeg_Sr : ∀ u : {v : V // v ∈ Sr}, 2 ≤ (G.induce Sr).degree u := by
        intro u
        have hu_deg : 3 ≤ G.degree u.1 := hdeg u.1 u.2
        rw [← card_neighborFinset_eq_degree] at hu_deg ⊢
        -- Every neighbor `w ≠ r` of `u.1` in `G` lifts to `(G.induce Sr).neighborFinset u`!
        have hsub : G.neighborFinset u.1 \ {r} ⊆
            ((G.induce Sr).neighborFinset u).image Subtype.val := by
          intro w hw
          rw [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hw
          rw [Finset.mem_image]
          exact ⟨⟨w, hw.2⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hw.1, rfl⟩
        have hc1 := Finset.card_le_card hsub
        have hc2 := Finset.card_image_le (f := Subtype.val) (s := (G.induce Sr).neighborFinset u)
        have hc3 : G.neighborFinset u.1 ⊆ insert r (G.neighborFinset u.1 \ {r}) := by
          intro w hw
          by_cases hwr : w = r
          · rw [hwr]; exact Finset.mem_insert_self r _
          · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hw, Finset.notMem_singleton.mpr hwr⟩)
        have hc4 := (Finset.card_le_card hc3).trans (Finset.card_insert_le _ _)
        omega
      obtain ⟨v_sub, C_sub, hC_sub⟩ := exists_cycle_of_deg_ge_two (G.induce Sr) hdeg_Sr
      set C_lift := C_sub.map (Embedding.induce (G := G) Sr).toHom
      have hC_lift : C_lift.IsCycle := hC_sub.map (Embedding.induce (G := G) Sr).injective
      refine ⟨(Embedding.induce (G := G) Sr).toHom v_sub, C_lift, hC_lift, ?_⟩
      intro hr_mem
      dsimp only [C_lift] at hr_mem
      rw [Walk.support_map, List.mem_map] at hr_mem
      rcases hr_mem with ⟨x, _, hxr⟩
      exact x.2 hxr
    -- Score function: `R0.card * (M0 + 1) + (M0 - C.length)` where `M0 := Fintype.card V`.
    set M0 := Fintype.card V
    let scoreOf : ∀ {v0 : V}, G.Walk v0 v0 → ℕ := fun C ↦
      (compIn G (Finset.univ \ C.support.toFinset) r).card * (M0 + 1) + (M0 - C.length)
    have score_lt : ∀ {v0 : V} (C : G.Walk v0 v0), scoreOf C < (M0 + 1) * (M0 + 2) := by
      intro v0 C
      dsimp only [scoreOf]
      have hc1 : (compIn G (Finset.univ \ C.support.toFinset) r).card ≤ M0 :=
        Finset.card_le_univ _
      have hc2 : M0 - C.length ≤ M0 := Nat.sub_le _ _
      nlinarith
    set Scyc : Finset ℕ := (Finset.range ((M0 + 1) * (M0 + 2))).filter
      (fun k ↦ ∃ (v0 : V) (C : G.Walk v0 v0), C.IsCycle ∧ r ∉ C.support ∧ scoreOf C = k)
    have hScyc_ne : Scyc.Nonempty := by
      rcases hex_cycle_no_r with ⟨v0, C0, hC0, hr0⟩
      exact ⟨scoreOf C0, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (score_lt C0), v0, C0, hC0, hr0, rfl⟩⟩
    set k_max := Scyc.max' hScyc_ne
    have hk_mem : k_max ∈ Scyc := Scyc.max'_mem hScyc_ne
    simp only [Scyc, Finset.mem_filter, Finset.mem_range] at hk_mem
    rcases hk_mem with ⟨_, v0, C, hC, hr_not_C, hC_score⟩
    have score_le_max : ∀ {w0 : V} (C' : G.Walk w0 w0),
        C'.IsCycle → r ∉ C'.support → scoreOf C' ≤ scoreOf C := by
      intro w0 C' hC' hr'
      rw [hC_score]
      exact Scyc.le_max' (scoreOf C') (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (score_lt C'), w0, C', hC', hr', rfl⟩)
    -- Unpack cyclic sequence `c` of `C`.
    obtain ⟨hc, hC_supp, hVc_eq, hVc_card⟩ := isCycle_to_cyclicSeq hC
    set m := C.length
    set c : ℕ → V := fun i ↦ wVert C (i % m)
    set Vc := C.support.toFinset
    have hm5 : 5 ≤ m := five_le_cycle hC
    have hm_le_M0 : m ≤ M0 := by
      rw [← hVc_card]
      exact Finset.card_le_univ Vc
    have hm_mod3 : m % 3 ≠ 0 := fun hm0 ↦ hno_mod3 ⟨v0, C, hC, Nat.dvd_of_mod_eq_zero hm0⟩
    have hc_mem_Vc : ∀ i : ℕ, c i ∈ Vc := by
      intro i
      rw [List.mem_toFinset, hC_supp]
      exact ⟨i % m, Nat.mod_lt i (by omega), hc.mod_eq i⟩
    have hr_not_Vc : r ∉ Vc := by rwa [List.mem_toFinset]
    set U := Finset.univ \ Vc
    have hrU : r ∈ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr_not_Vc⟩
    set R0 := compIn G U r
    have hr_R0 : r ∈ R0 := self_mem_compIn hrU
    -- Step 2.5a: `C` is chordless!
    have hchord : ∀ i j : ℕ, i < j → j < m → G.Adj (c i) (c j) →
        j = i + 1 ∨ (i = 0 ∧ j = m - 1) := by
      intro i j hij hj hadj_ij
      by_contra hnot
      push Not at hnot
      have hlen_ge2 : 2 ≤ j - i := by omega
      have hlen_lt : j - i < m := by omega
      have hij_eq : i + (j - i) = j := by omega
      set a0 : G.Walk (c i) (c (i + (j - i))) := cArc hc i (j - i)
      have ha0_path : a0.IsPath := cArc_isPath hc i (by omega)
      set a : G.Walk (c i) (c j) := a0.copy rfl (congrArg c hij_eq)
      have ha_path : a.IsPath := (Walk.isPath_copy _ _ _).mpr ha0_path
      have ha_len : a.length = j - i := by rw [Walk.length_copy, cArc_length]
      obtain ⟨C1, hC1, hC1_len, hC1_sub⟩ :=
        cycle_of_path_and_edge ha_path (by omega) hadj_ij
      have hC1_Vc : C1.support.toFinset ⊆ Vc := by
        intro w hw
        rw [List.mem_toFinset] at hw
        have hwa := hC1_sub w hw
        rw [Walk.support_copy, mem_cArc_support] at hwa
        rcases hwa with ⟨t, _, rfl⟩
        exact hc_mem_Vc (i + t)
      have hr_not_C1 : r ∉ C1.support :=
        fun hm ↦ hr_not_Vc (hC1_Vc (List.mem_toFinset.mpr hm))
      have hR0_sub : R0 ⊆ compIn G (Finset.univ \ C1.support.toFinset) r := by
        intro w hw
        rcases mem_compIn_iff.mp hw with ⟨hwU, p, hp⟩
        have hsub_U : U ⊆ Finset.univ \ C1.support.toFinset :=
          Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hC1_Vc
        exact mem_compIn_iff.mpr ⟨hsub_U hwU, p, fun t ht ↦ hsub_U (hp t ht)⟩
      have hR0_le : R0.card ≤ (compIn G (Finset.univ \ C1.support.toFinset) r).card :=
        Finset.card_le_card hR0_sub
      have hC1_lt : C1.length < m := by
        rw [hC1_len, ha_len]
        omega
      have hle_sc := score_le_max C1 hC1 hr_not_C1
      dsimp only [scoreOf] at hle_sc
      change (compIn G (Finset.univ \ C1.support.toFinset) r).card * (M0 + 1) + (M0 - C1.length) ≤
        R0.card * (M0 + 1) + (M0 - m) at hle_sc
      have hsub_lt : M0 - m < M0 - C1.length := by omega
      nlinarith
    -- Every `c i` (`i < m`) has a neighbor in `U = Finset.univ \ Vc`!
    have hex_nb_U : ∀ i : ℕ, i < m → ∃ w ∈ U, G.Adj (c i) w := by
      intro i hi
      have hnb_Vc_sub : G.neighborFinset (c i) ∩ Vc ⊆ {c (i + m - 1), c (i + 1)} := by
        intro w hw
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hw
        have hw_C : w ∈ C.support := List.mem_toFinset.mp hw.2
        rw [hC_supp] at hw_C
        rcases hw_C with ⟨j, hj, rfl⟩
        have hij_ne : i ≠ j := fun h ↦ G.ne_of_adj hw.1 (congrArg c h)
        by_cases hij : i < j
        · rcases hchord i j hij hj hw.1 with rfl | ⟨rfl, rfl⟩
          · simp
          · simp
        · have hji : j < i := by omega
          rcases hchord j i hji hi hw.1.symm with h_eq | ⟨rfl, rfl⟩
          · have h_im : i + m - 1 = j + m := by omega
            rw [h_im, hc.per]
            simp
          · have h_m : m - 1 + 1 = 0 + m := by omega
            rw [h_m, hc.per]
            simp
      have hc1 := (Finset.card_le_card hnb_Vc_sub).trans Finset.card_le_two
      have hci_ne_r : c i ≠ r := fun h ↦ hr_not_Vc (h ▸ hc_mem_Vc i)
      have hc2 : 3 ≤ (G.neighborFinset (c i)).card := by
        rw [card_neighborFinset_eq_degree]
        exact hdeg (c i) hci_ne_r
      obtain ⟨w, hw_nb, hw_not_inter⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := G.neighborFinset (c i) ∩ Vc) (t := G.neighborFinset (c i)) (by omega)
      have hw_not_Vc : w ∉ Vc := fun hm ↦ hw_not_inter (Finset.mem_inter.mpr ⟨hw_nb, hm⟩)
      exact ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw_not_Vc⟩,
        (G.mem_neighborFinset _ _).mp hw_nb⟩
    -- Step 2.5b: `U = R0` (so `G - C` is connected)!
    have hU_eq_R0 : U = R0 := by
      apply Finset.Subset.antisymm _ compIn_subset
      intro d0 hd0U
      by_contra hd0_not_R0
      set D := compIn G U d0
      have hd0D : d0 ∈ D := self_mem_compIn hd0U
      have hdisj_D_R0 : Disjoint D R0 := by
        rw [Finset.disjoint_left]
        intro x hxD hxR0
        rcases mem_compIn_iff.mp hxD with ⟨_, p1, hp1⟩
        rcases mem_compIn_iff.mp hxR0 with ⟨_, p2, hp2⟩
        apply hd0_not_R0
        rw [mem_compIn_iff]
        refine ⟨hd0U, p2.append p1.reverse, fun w hw ↦ ?_⟩
        rw [Walk.support_append] at hw
        rcases List.mem_append.mp hw with hw1 | hw2
        · exact hp2 w hw1
        · have hw2' := List.mem_of_mem_tail hw2
          rw [Walk.support_reverse, List.mem_reverse] at hw2'
          exact hp1 w hw2'
      have hr_not_D : r ∉ D := fun hm ↦ Finset.disjoint_left.mp hdisj_D_R0 hm hr_R0
      have hdisj_D_Vc : Disjoint D Vc := by
        rw [Finset.disjoint_left]
        intro x hxD hxVc
        exact (Finset.mem_sdiff.mp (compIn_subset hxD)).2 hxVc
      have hbdy_D : ∀ d ∈ D, ∀ w ∉ D, G.Adj d w → w ∈ Vc := by
        intro d hdD w hwD hadj_dw
        by_cases hwU : w ∈ U
        · exact (compIn_no_edge_out hdD hwU hwD hadj_dw).elim
        · simp only [U, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hwU
          exact hwU
      set ND := Vc.filter (fun w ↦ ∃ d ∈ D, G.Adj d w)
      -- Show `3 ≤ ND.card`!
      have hND_card3 : 3 ≤ ND.card := by
        by_cases hD2 : 2 ≤ D.card
        · -- First show `2 ≤ ND.card` by `h2G : IsTwoConn G`.
          have hND_ge2 : 2 ≤ ND.card := by
            by_contra hlt2
            by_cases hND0 : ND.card = 0
            · obtain ⟨p⟩ := hG_conn d0 (c 0)
              obtain ⟨q', hq'D, w_ex, hw_exD, hadj_qw, _, _, _⟩ :=
                first_exit D hd0D (Finset.disjoint_right.mp hdisj_D_Vc (hc_mem_Vc 0)) p
              have hw_ND : w_ex ∈ ND :=
                Finset.mem_filter.mpr ⟨hbdy_D q' hq'D w_ex hw_exD hadj_qw, q', hq'D, hadj_qw⟩
              rw [Finset.card_eq_zero.mp hND0] at hw_ND
              simp at hw_ND
            · have hND1 : ND.card = 1 := by omega
              obtain ⟨y0, hy0_eq⟩ := Finset.card_eq_one.mp hND1
              obtain ⟨d_pick, hd_pickD, hd_ne_y0⟩ : ∃ d_pick ∈ D, d_pick ≠ y0 :=
                Finset.exists_mem_ne (by omega : 1 < D.card) y0
              have hr_ne_y0 : r ≠ y0 := by
                intro h
                subst y0
                have hm : r ∈ ND := by rw [hy0_eq]; simp
                exact hr_not_Vc (Finset.mem_filter.mp hm).1
              obtain ⟨p, hp⟩ := (reachable_induce_iff (U := {t : V | t ≠ y0})
                hd_ne_y0 hr_ne_y0).mp ((h2G.2 y0) ⟨d_pick, hd_ne_y0⟩ ⟨r, hr_ne_y0⟩)
              obtain ⟨q', hq'D, w_ex, hw_exD, hadj_qw, hw_supp, _⟩ :=
                first_exit D hd_pickD hr_not_D p
              have hw_ND : w_ex ∈ ND :=
                Finset.mem_filter.mpr ⟨hbdy_D q' hq'D w_ex hw_exD hadj_qw, q', hq'D, hadj_qw⟩
              rw [hy0_eq, Finset.mem_singleton] at hw_ND
              exact hp w_ex hw_supp hw_ND
          by_contra hlt3
          have hND2 : ND.card = 2 := by omega
          rcases Finset.card_eq_two.mp hND2 with ⟨u1, u2, hu12, hND_eq⟩
          have hu1_Vc : u1 ∈ Vc := (Finset.mem_filter.mp (by rw [hND_eq]; simp : u1 ∈ ND)).1
          have hu2_Vc : u2 ∈ Vc := (Finset.mem_filter.mp (by rw [hND_eq]; simp : u2 ∈ ND)).1
          obtain ⟨i1, hi1, rfl⟩ := (hC_supp u1).mp (List.mem_toFinset.mp hu1_Vc)
          obtain ⟨i2, hi2, rfl⟩ := (hC_supp u2).mp (List.mem_toFinset.mp hu2_Vc)
          -- Order `{i1, i2}` as `ia < ib < m`!
          obtain ⟨ia, ib, hia_ib, hib_m, hND_pair⟩ :
              ∃ ia ib : ℕ, ia < ib ∧ ib < m ∧ ND = {c ia, c ib} := by
            have hij_ne : i1 ≠ i2 := fun h ↦ hu12 (congrArg c h)
            by_cases hlt : i1 < i2
            · exact ⟨i1, i2, hlt, hi2, hND_eq⟩
            · refine ⟨i2, i1, by omega, hi1, ?_⟩
              rw [hND_eq, Finset.pair_comm]
          have hcab_ne : c ia ≠ c ib := fun h ↦ (Nat.ne_of_lt hia_ib) (hc.inj (by omega) hib_m h)
          set U_ab := Finset.univ \ ({c ia, c ib} : Finset V)
          have hD_eq_Uab : compIn G U_ab d0 = D := by
            apply Finset.Subset.antisymm
            · intro x hx
              rcases mem_compIn_iff.mp hx with ⟨_, p, hp⟩
              by_contra hxD
              have hd0_Uab : d0 ∈ U_ab := by
                have hsub : U ⊆ U_ab :=
                  Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (by
                    intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz;
                    rcases hz with rfl | rfl <;> exact hc_mem_Vc _)
                exact hsub hd0U
              obtain ⟨q', hq'D, w_ex, hw_exD, hadj_qw, hw_supp, _⟩ :=
                first_exit D hd0D hxD p
              have hw_ND : w_ex ∈ ND :=
                Finset.mem_filter.mpr ⟨hbdy_D q' hq'D w_ex hw_exD hadj_qw, q', hq'D, hadj_qw⟩
              rw [hND_pair] at hw_ND
              exact (Finset.mem_sdiff.mp (hp w_ex hw_supp)).2 hw_ND
            · intro x hx
              rcases mem_compIn_iff.mp hx with ⟨_, p, hp⟩
              have hsub : U ⊆ U_ab :=
                Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (by
                  intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz;
                  rcases hz with rfl | rfl <;> exact hc_mem_Vc _)
              exact mem_compIn_iff.mpr ⟨hsub (compIn_subset hx), p, fun w hw ↦ hsub (hp w hw)⟩
          -- Find 2 adjacent cycle vertices in `Vc \ {c ia, c ib}`!
          have hex_adj_pair : ∃ y1 y2 : V, y1 ∈ Vc ∧ y1 ∈ U_ab ∧ y2 ∈ U_ab ∧ G.Adj y1 y2 := by
            by_cases hgap1 : ia + 2 < ib
            · refine ⟨c (ia + 1), c (ia + 2), hc_mem_Vc _, ?_, ?_, hc.adj (ia + 1)⟩
              · simp only [U_ab, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                  Finset.mem_singleton, true_and, not_or]
                exact ⟨fun h ↦ by have := hc.inj (by omega) (by omega) h; omega,
                  fun h ↦ by have := hc.inj (by omega) hib_m h; omega⟩
              · simp only [U_ab, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                  Finset.mem_singleton, true_and, not_or]
                exact ⟨fun h ↦ by have := hc.inj (by omega) (by omega) h; omega,
                  fun h ↦ by have := hc.inj (by omega) hib_m h; omega⟩
            · have hgap2 : ib + 2 < ia + m := by omega
              refine ⟨c (ib + 1), c (ib + 2), hc_mem_Vc _, ?_, ?_, hc.adj (ib + 1)⟩
              · simp only [U_ab, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                  Finset.mem_singleton, true_and, not_or]
                refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
                · have h' : c (ib + 1) = c (ia + m) := by rw [hc.per]; exact h
                  have := eq_of_mod_eq_of_lt_add (m := m) (a := ib + 1) (b := ia + m)
                    (by omega) (by omega) (hc.eq_iff.mp h')
                  omega
                · have := eq_of_mod_eq_of_lt_add (m := m) (a := ib) (b := ib + 1)
                    (by omega) (by omega) (hc.eq_iff.mp h.symm)
                  omega
              · simp only [U_ab, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
                  Finset.mem_singleton, true_and, not_or]
                refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
                · have h' : c (ib + 2) = c (ia + m) := by rw [hc.per]; exact h
                  have := eq_of_mod_eq_of_lt_add (m := m) (a := ib + 2) (b := ia + m)
                    (by omega) (by omega) (hc.eq_iff.mp h')
                  omega
                · have := eq_of_mod_eq_of_lt_add (m := m) (a := ib) (b := ib + 2)
                    (by omega) (by omega) (hc.eq_iff.mp h.symm)
                  omega
          rcases hex_adj_pair with ⟨y1, y2, hy1_Vc, hy1_Uab, hy2_Uab, hadj_y12⟩
          have hd0_Uab : d0 ∈ U_ab := by
            have hsub : U ⊆ U_ab :=
              Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (by
                intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz;
                rcases hz with rfl | rfl <;> exact hc_mem_Vc _)
            exact hsub hd0U
          have hy1_not_D : y1 ∉ compIn G U_ab d0 := by
            rw [hD_eq_Uab]
            exact Finset.disjoint_right.mp hdisj_D_Vc hy1_Vc
          have hdisj_D_Qy : Disjoint (compIn G U_ab d0) (compIn G U_ab y1) := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            rcases mem_compIn_iff.mp hx1 with ⟨_, p1, hp1⟩
            rcases mem_compIn_iff.mp hx2 with ⟨_, p2, hp2⟩
            apply hy1_not_D
            rw [mem_compIn_iff]
            refine ⟨hy1_Uab, p1.append p2.reverse, fun w hw ↦ ?_⟩
            rw [Walk.support_append] at hw
            rcases List.mem_append.mp hw with hw1 | hw2
            · exact hp1 w hw1
            · have hw2' := List.mem_of_mem_tail hw2
              rw [Walk.support_reverse, List.mem_reverse] at hw2'
              exact hp2 w hw2'
          have hcard_Qy : 2 ≤ (compIn G U_ab y1).card := by
            have hy1_m : y1 ∈ compIn G U_ab y1 := self_mem_compIn hy1_Uab
            have hy2_m : y2 ∈ compIn G U_ab y1 := by
              rw [mem_compIn_iff]
              refine ⟨hy2_Uab, .cons hadj_y12 .nil, ?_⟩
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                List.not_mem_nil, or_false]
              rintro w (rfl | rfl)
              · exact hy1_Uab
              · exact hy2_Uab
            have hsub_p : ({y1, y2} : Finset V) ⊆ compIn G U_ab y1 := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> assumption
            have hc_p := Finset.card_le_card hsub_p
            rw [Finset.card_pair (G.ne_of_adj hadj_y12)] at hc_p
            exact hc_p
          exact no_two_large_comps hno_mod3 h2G hdeg hcab_ne hd0_Uab hy1_Uab
            hdisj_D_Qy (by rw [hD_eq_Uab]; exact hD2) hcard_Qy
        · -- `D.card = 1`: `D = {d0}`, `d0 ≠ r`, so `G.neighborFinset d0 ⊆ ND` gives `3 ≤ ND.card`!
          have hD1 : D.card = 1 := by
            have := Finset.card_pos.mpr ⟨d0, hd0D⟩; omega
          obtain ⟨d_only, hd_eq⟩ := Finset.card_eq_one.mp hD1
          have hd0_eq : d0 = d_only := Finset.mem_singleton.mp (hd_eq ▸ hd0D)
          subst d_only
          have hsub_nb : G.neighborFinset d0 ⊆ ND := by
            intro w hw
            have hadj_dw := (G.mem_neighborFinset _ _).mp hw
            have hw_not_D : w ∉ D := by
              rw [hd_eq, Finset.mem_singleton]
              exact (G.ne_of_adj hadj_dw).symm
            exact Finset.mem_filter.mpr ⟨hbdy_D d0 hd0D w hw_not_D hadj_dw, d0, hd0D, hadj_dw⟩
          have hc1 := Finset.card_le_card hsub_nb
          rw [card_neighborFinset_eq_degree] at hc1
          have hc2 := hdeg d0 (fun h ↦ hr_not_D (h ▸ hd0D))
          omega
      -- Now `3 ≤ ND.card`! Also `R0` has an exit neighbor `z ∈ Vc`!
      have hex_z : ∃ z ∈ Vc, ∃ r' ∈ R0, G.Adj r' z := by
        have hc0_not_R0 : c 0 ∉ R0 :=
          fun hm ↦ (Finset.mem_sdiff.mp (compIn_subset hm)).2 (hc_mem_Vc 0)
        obtain ⟨p⟩ := hG_conn r (c 0)
        obtain ⟨r', hr'R0, z, hz_not_R0, hadj_rz, _, _, _⟩ :=
          first_exit R0 hr_R0 hc0_not_R0 p
        have hz_Vc : z ∈ Vc := by
          by_contra hz_not_Vc
          exact compIn_no_edge_out hr'R0 (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz_not_Vc⟩)
            hz_not_R0 hadj_rz
        exact ⟨z, hz_Vc, r', hr'R0, hadj_rz⟩
      rcases hex_z with ⟨z, hz_Vc, r', hr'R0, hadj_r'z⟩
      obtain ⟨tz, htz_m, hctz⟩ := (hC_supp z).mp (List.mem_toFinset.mp hz_Vc)
      -- Pull `ND` back to indices in `Finset.range m` and pick `i0 < i1 < i2 < m`.
      set idxND := (Finset.range m).filter (fun i ↦ c i ∈ ND)
      have hND_sub_img : ND ⊆ idxND.image c := by
        intro w hw
        have hw_Vc : w ∈ Vc := (Finset.mem_filter.mp hw).1
        obtain ⟨i, hi, rfl⟩ := (hC_supp w).mp (List.mem_toFinset.mp hw_Vc)
        exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hw⟩, rfl⟩
      have hidx_card : 3 ≤ idxND.card :=
        (hND_card3.trans (Finset.card_le_card hND_sub_img)).trans Finset.card_image_le
      obtain ⟨i0, i1, i2, hi0_m, hi1_m, hi2_m, hi01, hi12, hi2_lt⟩ :=
        sort_three_lt hidx_card (fun i hi ↦ Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
      have hci0_ND : c i0 ∈ ND := (Finset.mem_filter.mp hi0_m).2
      have hci1_ND : c i1 ∈ ND := (Finset.mem_filter.mp hi1_m).2
      have hci2_ND : c i2 ∈ ND := (Finset.mem_filter.mp hi2_m).2
      -- Find an arc `A_arc : G.Walk xa xb` between two vertices `xa ≠ xb` of `ND` inside `Vc \ {z}`!
      have hex_arc : ∃ (xa xb : V), xa ∈ ND ∧ xb ∈ ND ∧ xa ≠ xb ∧
          ∃ A_arc : G.Walk xa xb, A_arc.IsPath ∧
            ∀ w ∈ A_arc.support, w ∈ Vc ∧ w ≠ z := by
        by_cases htz0 : tz ≤ i0
        · -- Use `A12` from `c i1` to `c i2`!
          have h12_eq : i1 + (i2 - i1) = i2 := by omega
          set a0 : G.Walk (c i1) (c (i1 + (i2 - i1))) := cArc hc i1 (i2 - i1)
          set A_arc : G.Walk (c i1) (c i2) := a0.copy rfl (congrArg c h12_eq)
          refine ⟨c i1, c i2, hci1_ND, hci2_ND,
            fun h ↦ (Nat.ne_of_lt hi12) (hc.inj (by omega) hi2_lt h),
            A_arc, (Walk.isPath_copy _ _ _).mpr (cArc_isPath hc i1 (by omega)), ?_⟩
          intro w hw
          rw [Walk.support_copy, mem_cArc_support] at hw
          rcases hw with ⟨t, ht, rfl⟩
          refine ⟨hc_mem_Vc _, fun h_eq ↦ ?_⟩
          rw [← hctz] at h_eq
          have := hc.inj (by omega) htz_m h_eq
          omega
        · by_cases htz1 : tz ≤ i1
          · -- `i0 < tz ≤ i1`: use `A20` from `c i2` to `c i0`!
            have h20_eq : c (i2 + (m + i0 - i2)) = c i0 := by
              have : i2 + (m + i0 - i2) = i0 + m := by omega
              rw [this, hc.per]
            set a0 : G.Walk (c i2) (c (i2 + (m + i0 - i2))) := cArc hc i2 (m + i0 - i2)
            set A_arc : G.Walk (c i2) (c i0) := a0.copy rfl h20_eq
            refine ⟨c i2, c i0, hci2_ND, hci0_ND,
              fun h ↦ (Nat.ne_of_lt (hi01.trans hi12)).symm (hc.inj hi2_lt (by omega) h),
              A_arc, (Walk.isPath_copy _ _ _).mpr (cArc_isPath hc i2 (by omega)), ?_⟩
            intro w hw
            rw [Walk.support_copy, mem_cArc_support] at hw
            rcases hw with ⟨t, ht, rfl⟩
            refine ⟨hc_mem_Vc _, fun h_eq ↦ ?_⟩
            rw [← hctz] at h_eq
            have := eq_of_mod_eq_of_lt_add (m := m) (a := tz) (b := i2 + t)
              (by omega) (by omega) (hc.eq_iff.mp h_eq.symm)
            omega
          · -- `i1 < tz < m`: use `A01` from `c i0` to `c i1`!
            have h01_eq : i0 + (i1 - i0) = i1 := by omega
            set a0 : G.Walk (c i0) (c (i0 + (i1 - i0))) := cArc hc i0 (i1 - i0)
            set A_arc : G.Walk (c i0) (c i1) := a0.copy rfl (congrArg c h01_eq)
            refine ⟨c i0, c i1, hci0_ND, hci1_ND,
              fun h ↦ (Nat.ne_of_lt hi01) (hc.inj (by omega) (by omega) h),
              A_arc, (Walk.isPath_copy _ _ _).mpr (cArc_isPath hc i0 (by omega)), ?_⟩
            intro w hw
            rw [Walk.support_copy, mem_cArc_support] at hw
            rcases hw with ⟨t, ht, rfl⟩
            refine ⟨hc_mem_Vc _, fun h_eq ↦ ?_⟩
            rw [← hctz] at h_eq
            have := hc.inj (by omega) htz_m h_eq
            omega
      rcases hex_arc with ⟨xa, xb, hxa_ND, hxb_ND, hxab, A_arc, hA_path, hA_supp⟩
      rcases (Finset.mem_filter.mp hxa_ND).2 with ⟨da, hdaD, hadj_da⟩
      rcases (Finset.mem_filter.mp hxb_ND).2 with ⟨db, hdbD, hadj_db⟩
      -- Connect `da` to `db` by a simple path inside `D`!
      have hD_conn := connected_induce_compIn (G := G) hd0U
      obtain ⟨pD_raw⟩ := hD_conn.preconnected ⟨da, hdaD⟩ ⟨db, hdbD⟩
      set pD_sub := pD_raw.toPath
      set pD : G.Walk da db := liftWalk pD_sub.1
      have hpD_path : pD.IsPath := isPath_liftWalk pD_sub.2
      have hpD_D : ∀ w ∈ pD.support, w ∈ D :=
        fun w hw ↦ Finset.mem_coe.mp (support_liftWalk_subset pD_sub.1 w hw)
      have hxb_not_pD : xb ∉ pD.support :=
        fun hm ↦ Finset.disjoint_left.mp hdisj_D_Vc (hpD_D xb hm) (Finset.mem_filter.mp hxb_ND).1
      have hpD_xb_path : (pD.append (.cons hadj_db .nil)).IsPath := by
        apply append_isPath hpD_path
          (Walk.IsPath.cons Walk.IsPath.nil (by simp [G.ne_of_adj hadj_db]))
        intro w hw1 hw2
        simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hw2
        rcases hw2 with rfl | rfl
        · rfl
        · exact (hxb_not_pD hw1).elim
      have hxa_not_pDxb : xa ∉ (pD.append (.cons hadj_db .nil)).support := by
        intro hm
        rw [Walk.support_append] at hm
        simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_append,
          List.mem_singleton] at hm
        rcases hm with hm1 | h_eq
        · exact Finset.disjoint_left.mp hdisj_D_Vc (hpD_D xa hm1) (Finset.mem_filter.mp hxa_ND).1
        · exact hxab h_eq
      set qD : G.Walk xa xb := .cons hadj_da.symm (pD.append (.cons hadj_db .nil))
      have hqD_path : qD.IsPath := Walk.IsPath.cons hpD_xb_path hxa_not_pDxb
      have hqD_len : 2 ≤ qD.length := by
        simp [qD, Walk.length_append]
      -- Combine `A_arc` and `qD.reverse` into a simple cycle `C_new`!
      have hdisj_tails : A_arc.support.tail.Disjoint qD.reverse.support.tail := by
        rw [List.disjoint_left]
        intro w hwA hwQ
        have hndA := hA_path.support_nodup
        rw [support_eq_cons_tail A_arc, List.nodup_cons] at hndA
        have hndQ := hqD_path.reverse.support_nodup
        rw [support_eq_cons_tail qD.reverse, List.nodup_cons] at hndQ
        have hw_ne_xa : w ≠ xa := fun h ↦ hndA.1 (h ▸ hwA)
        have hw_ne_xb : w ≠ xb := fun h ↦ hndQ.1 (h ▸ hwQ)
        have hw_Vc : w ∈ Vc := (hA_supp w (List.mem_of_mem_tail hwA)).1
        have hw_qD : w ∈ qD.support := by
          have hm := List.mem_of_mem_tail hwQ
          rwa [Walk.support_reverse, List.mem_reverse] at hm
        simp only [qD, Walk.support_cons, Walk.support_append, Walk.support_nil, List.tail_cons,
          List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hw_qD
        rcases hw_qD with rfl | hw_pD | rfl
        · exact hw_ne_xa rfl
        · exact Finset.disjoint_left.mp hdisj_D_Vc (hpD_D w hw_pD) hw_Vc
        · exact hw_ne_xb rfl
      set C_new : G.Walk xa xa := A_arc.append qD.reverse
      have hC_new : C_new.IsCycle :=
        hA_path.isCycle_append hqD_path.reverse hdisj_tails
          (Or.inr (by rw [Walk.length_reverse]; omega))
      have hCnew_supp : ∀ w ∈ C_new.support, (w ∈ Vc ∧ w ≠ z) ∨ w ∈ D := by
        intro w hw
        rw [Walk.support_append] at hw
        rcases List.mem_append.mp hw with hw1 | hw2
        · exact Or.inl (hA_supp w hw1)
        · have hwQ := List.mem_of_mem_tail hw2
          rw [Walk.support_reverse, List.mem_reverse] at hwQ
          simp only [qD, Walk.support_cons, Walk.support_append, Walk.support_nil, List.tail_cons,
            List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hwQ
          rcases hwQ with hw_xa | hw_pD | hw_xb
          · rw [hw_xa]; exact Or.inl (hA_supp xa (Walk.start_mem_support A_arc))
          · exact Or.inr (hpD_D w hw_pD)
          · rw [hw_xb]; exact Or.inl (hA_supp xb (Walk.end_mem_support A_arc))
      have hr_not_Cnew : r ∉ C_new.support := by
        intro hm
        rcases hCnew_supp r hm with ⟨hrVc, _⟩ | hrD
        · exact hr_not_Vc hrVc
        · exact hr_not_D hrD
      set U_new := Finset.univ \ C_new.support.toFinset
      have hR0_Unew : R0 ⊆ U_new := by
        intro w hwR0
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ w, fun hm ↦ ?_⟩
        rcases hCnew_supp w (List.mem_toFinset.mp hm) with ⟨hwVc, _⟩ | hwD
        · exact (Finset.mem_sdiff.mp (compIn_subset hwR0)).2 hwVc
        · exact Finset.disjoint_right.mp hdisj_D_R0 hwR0 hwD
      have hz_Unew : z ∈ U_new := by
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ z, fun hm ↦ ?_⟩
        rcases hCnew_supp z (List.mem_toFinset.mp hm) with ⟨_, hznz⟩ | hzD
        · exact hznz rfl
        · exact Finset.disjoint_left.mp hdisj_D_Vc hzD hz_Vc
      have hins_sub : insert z R0 ⊆ compIn G U_new r := by
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwR0
        · rcases mem_compIn_iff.mp hr'R0 with ⟨_, pr', hpr'⟩
          have hr'_R0_walk := walk_in_U_stays_in_compIn hr_R0 pr' hpr'
          rw [mem_compIn_iff]
          refine ⟨hz_Unew, pr'.append (.cons hadj_r'z .nil), fun t ht ↦ ?_⟩
          rw [Walk.support_append] at ht
          simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_append,
            List.mem_singleton] at ht
          rcases ht with ht1 | rfl
          · exact hR0_Unew (hr'_R0_walk t ht1)
          · exact hz_Unew
        · rcases mem_compIn_iff.mp hwR0 with ⟨_, pw, hpw⟩
          have hpw_R0 := walk_in_U_stays_in_compIn hr_R0 pw hpw
          exact mem_compIn_iff.mpr ⟨hR0_Unew hwR0, pw, fun t ht ↦ hR0_Unew (hpw_R0 t ht)⟩
      have hz_not_R0 : z ∉ R0 :=
        fun hm ↦ (Finset.mem_sdiff.mp (compIn_subset hm)).2 hz_Vc
      have hcard_gt : R0.card + 1 ≤ (compIn G U_new r).card := by
        have hc := Finset.card_le_card hins_sub
        rwa [Finset.card_insert_of_notMem hz_not_R0] at hc
      have hle_sc := score_le_max C_new hC_new hr_not_Cnew
      dsimp only [scoreOf] at hle_sc
      change (compIn G U_new r).card * (M0 + 1) + (M0 - C_new.length) ≤
        R0.card * (M0 + 1) + (M0 - m) at hle_sc
      have hsub_le : M0 - m ≤ M0 := Nat.sub_le _ _
      nlinarith
    -- Step 2.5c: `(G.induce (U : Set V)).Connected` (`U = R0`), take spanning tree `T`, apply `cycle_tree_mod3`!
    have hU_conn : (G.induce (U : Set V)).Connected := by
      rw [hU_eq_R0]
      exact connected_induce_compIn (G := G) hrU
    obtain ⟨T, hT_le, hT_tree⟩ := hU_conn.exists_isTree_le
    have hTG : ∀ x y : {w : V // w ∈ (U : Set V)}, T.Adj x y → G.Adj x.1 y.1 :=
      fun x y hxy ↦ induce_adj_val (hT_le hxy)
    have hc_not_U : ∀ i : ℕ, c i ∉ U :=
      fun i hm ↦ (Finset.mem_sdiff.mp hm).2 (hc_mem_Vc i)
    let u_fn : ℕ → {w : V // w ∈ (U : Set V)} := fun i ↦
      if hi : i < m then
        ⟨(hex_nb_U i hi).choose, Finset.mem_coe.mpr (hex_nb_U i hi).choose_spec.1⟩
      else ⟨r, Finset.mem_coe.mpr hrU⟩
    have hu_adj : ∀ i : ℕ, i < m → G.Adj (c i) (u_fn i).1 := by
      intro i hi
      dsimp only [u_fn]
      rw [dite_eq_left hi]
      exact (hex_nb_U i hi).choose_spec.2
    exact hno_mod3 (cycle_tree_mod3 G hm5 hm_mod3 hc hc_not_U hT_tree hTG u_fn hu_adj)

end DeanThreeProof

theorem deanThree :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      3 ≤ G.minDegree → ∃ m ∈ G.cycleLengths, 3 ∣ m := by
  intro V _ _ G _ hG
  cases isEmpty_or_nonempty V
  · simp at hG
  · rename_i hne
    obtain ⟨v0⟩ := hne
    rw [DeanThreeProof.hasMod3Cycle_iff_cycleLengths]
    set C0 := DeanThreeProof.compIn G Finset.univ v0
    have hv0_C0 : v0 ∈ C0 := DeanThreeProof.self_mem_compIn (Finset.mem_univ v0)
    have hdeg_C0 : ∀ u : {w : V // w ∈ (C0 : Set V)},
        3 ≤ (G.induce (C0 : Set V)).degree u := by
      intro u
      have hu_C0 : u.1 ∈ C0 := Finset.mem_coe.mp u.2
      have hdeg_eq : (G.induce (C0 : Set V)).degree u = G.degree u.1 := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree,
          ← SimpleGraph.card_neighborFinset_eq_degree]
        apply Finset.card_bij (fun (w : {x : V // x ∈ (C0 : Set V)}) _ ↦ w.1)
        · intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          rw [SimpleGraph.mem_neighborFinset]
          exact hw
        · intro w1 _ w2 _ heq
          exact Subtype.ext heq
        · intro w hw
          rw [SimpleGraph.mem_neighborFinset] at hw
          have hw_C0 : w ∈ C0 := by
            by_contra hw_not
            exact DeanThreeProof.compIn_no_edge_out hu_C0 (Finset.mem_univ w) hw_not hw
          exact ⟨⟨w, Finset.mem_coe.mpr hw_C0⟩,
            (SimpleGraph.mem_neighborFinset _ _ _).mpr hw, rfl⟩
      rw [hdeg_eq]
      exact hG.trans (G.minDegree_le_degree u.1)
    have hcard_C0 : 4 ≤ Fintype.card (C0 : Set V) := by
      have hlt := (G.induce (C0 : Set V)).degree_lt_card_verts
        ⟨v0, Finset.mem_coe.mpr hv0_C0⟩
      have h3 := hdeg_C0 ⟨v0, Finset.mem_coe.mpr hv0_C0⟩
      omega
    have hconn_C0 : (G.induce (C0 : Set V)).Connected :=
      DeanThreeProof.connected_induce_compIn (G := G) (Finset.mem_univ v0)
    have hmod3_sub := DeanThreeProof.one_deficient _ (G.induce (C0 : Set V))
      ⟨v0, Finset.mem_coe.mpr hv0_C0⟩ rfl (by omega) hconn_C0 (fun u _ ↦ hdeg_C0 u)
    exact DeanThreeProof.HasMod3Cycle.of_embedding (SimpleGraph.Embedding.induce (C0 : Set V))
      hmod3_sub
