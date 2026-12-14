import Mathlib
import Conjectures.Erdos.TuzaFourDegenerateHighEdges.ShortForest

namespace TuzaFourDegenerateAux

open Finset

/-! ### Part 3: Four-High Link Anchors -/

section LinkAnchors

variable {V : Type} [DecidableEq V]

/-- A simple nonempty path in edge set `D`. -/
def IsSimplePath (D : Finset (Finset V)) (p : List V) : Prop :=
  p.Nodup ∧ p ≠ [] ∧
  (∀ x ∈ p, x ∈ supp D) ∧
  (∀ i (hi : i + 1 < p.length), {p[i], p[i + 1]} ∈ D)

lemma isSimplePath_length_le {D : Finset (Finset V)} {p : List V} (hp : IsSimplePath D p) :
    p.length ≤ (supp D).card := by
  have h1 : p.length = p.toFinset.card := (List.toFinset_card_of_nodup hp.1).symm
  rw [h1]
  refine Finset.card_le_card ?_
  intro x hx
  exact hp.2.2.1 x (List.mem_toFinset.mp hx)

lemma exists_maximal_path {D : Finset (Finset V)} (hG : IsGraph D) :
    ∀ k : ℕ, ∀ p : List V, IsSimplePath D p → (supp D).card - p.length ≤ k →
      ∃ (q : List V) (hq : IsSimplePath D q), p.length ≤ q.length ∧
        ∀ v ∈ nbrs D (q[q.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hq.2.1) (by omega))),
          v ∈ q := by
  intro k
  induction k with
  | zero =>
    intro p hp hk
    refine ⟨p, hp, le_rfl, ?_⟩
    intro v hv
    by_contra hvp
    have hv_supp : v ∈ supp D := by
      obtain ⟨_, he⟩ := (mem_nbrs_iff hG).mp hv
      exact mem_supp_iff.mpr ⟨_, he, by simp⟩
    have hsub : insert v p.toFinset ⊆ supp D := by
      intro x hx; simp only [mem_insert, List.mem_toFinset] at hx
      rcases hx with rfl | hxp
      · exact hv_supp
      · exact hp.2.2.1 x hxp
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simpa [List.mem_toFinset] using hvp),
        List.toFinset_card_of_nodup hp.1] at hcard
    omega
  | succ k ih =>
    intro p hp hk
    have hplen : 0 < p.length := List.length_pos_iff.mpr hp.2.1
    set last := p[p.length - 1]'(Nat.sub_lt hplen (by omega))
    by_cases hall : ∀ v ∈ nbrs D last, v ∈ p
    · exact ⟨p, hp, le_rfl, hall⟩
    · push Not at hall
      obtain ⟨v, hv_nbr, hvp⟩ := hall
      obtain ⟨hvlast, hlvD⟩ := (mem_nbrs_iff hG).mp hv_nbr
      let p' := p ++ [v]
      have hp' : IsSimplePath D p' := by
        refine ⟨?_, by simp [p'], ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hp.1, List.nodup_singleton v, ?_⟩
          intro x hx y hy heq
          simp only [List.mem_singleton] at hy
          subst hy; subst heq; exact hvp hx
        · intro x hx
          simp only [p', List.mem_append, List.mem_singleton] at hx
          rcases hx with hxp | hxv
          · exact hp.2.2.1 x hxp
          · rw [hxv]; exact mem_supp_iff.mpr ⟨{last, v}, hlvD, by simp⟩
        · intro i hi
          have hlen' : p'.length = p.length + 1 := by simp [p']
          by_cases hlt : i + 1 < p.length
          · have h1 : p'[i] = p[i] := List.getElem_append_left (by omega)
            have h2 : p'[i + 1] = p[i + 1] := List.getElem_append_left hlt
            rw [h1, h2]
            exact hp.2.2.2 i hlt
          · have hi_eq : i = p.length - 1 := by omega
            have h1 : p'[i] = last := by
              rw [List.getElem_append_left (by omega)]
              simp [last, hi_eq]
            have h2 : p'[i + 1] = v := by
              rw [List.getElem_append_right (by omega)]
              have h0 : i + 1 - p.length = 0 := by omega
              simp [h0]
            rw [h1, h2]
            exact hlvD
      have hlen_le := isSimplePath_length_le hp'
      have hp'len : p'.length = p.length + 1 := by simp [p']
      obtain ⟨q, hq, hle, hmax⟩ := ih p' hp' (by omega)
      exact ⟨q, hq, by omega, hmax⟩

lemma extract_simple_cycle {D : Finset (Finset V)}
    (hG : IsGraph D) (hDne : D.Nonempty) (hdeg2 : ∀ x ∈ supp D, 2 ≤ deg D x) :
    ∃ cyc : List V,
      3 ≤ cyc.length ∧
      cyc.Nodup ∧
      (∀ i (hi : i < cyc.length),
        {cyc[i], cyc[if h : i + 1 < cyc.length then i + 1 else 0]'(by split_ifs <;> omega)} ∈ D) := by
  obtain ⟨e0, he0D⟩ := hDne
  obtain ⟨u0, _, _, rfl⟩ := Finset.card_eq_two.mp (hG e0 he0D)
  have hp0 : IsSimplePath D [u0] := by
    refine ⟨List.nodup_singleton u0, by simp, ?_, ?_⟩
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx
      exact mem_supp_iff.mpr ⟨_, he0D, by simp⟩
    · intro i hi; simp at hi
  obtain ⟨q, hq, _, hmax⟩ := exists_maximal_path hG (supp D).card [u0] hp0 (Nat.sub_le _ _)
  have hqpos : 0 < q.length := List.length_pos_iff.mpr hq.2.1
  set last := q[q.length - 1]'(Nat.sub_lt hqpos (by omega))
  have hlast_supp : last ∈ supp D := hq.2.2.1 last (List.getElem_mem _)
  have hdeg_last : 2 ≤ (nbrs D last).card := by
    rw [← deg_eq_card_nbrs hG]; exact hdeg2 last hlast_supp
  have hq3 : 3 ≤ q.length := by
    have hsub : insert last (nbrs D last) ⊆ q.toFinset := by
      intro x hx; simp only [mem_insert] at hx
      rw [List.mem_toFinset]
      rcases hx with rfl | hxn
      · exact List.getElem_mem _
      · exact hmax x hxn
    have hnot : last ∉ nbrs D last := by
      rw [mem_nbrs_iff hG]; intro h'; exact h'.1 rfl
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hnot, List.toFinset_card_of_nodup hq.1] at hc
    omega
  set prev := q[q.length - 2]'(by omega)
  have hex_v : ∃ v ∈ nbrs D last, v ≠ prev := by
    have hcard : ((nbrs D last).erase prev).card ≥ 1 := by
      have := Finset.card_erase_le (s := nbrs D last) (a := prev)
      by_cases hmem : prev ∈ nbrs D last
      · rw [Finset.card_erase_of_mem hmem]; omega
      · rw [Finset.erase_eq_of_notMem hmem]; omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < ((nbrs D last).erase prev).card)
    exact ⟨v, mem_of_mem_erase hv, ne_of_mem_erase hv⟩
  obtain ⟨v, hv_nbr, hv_prev⟩ := hex_v
  have hv_q : v ∈ q := hmax v hv_nbr
  obtain ⟨i, hi_lt, hi_eq⟩ := List.mem_iff_getElem.mp hv_q
  have hv_last : v ≠ last := ((mem_nbrs_iff hG).mp hv_nbr).1
  have hi_le : i + 3 ≤ q.length := by
    have hne1 : i ≠ q.length - 1 := fun h' => hv_last (by rw [← hi_eq]; simp [last, h'])
    have hne2 : i ≠ q.length - 2 := fun h' => hv_prev (by rw [← hi_eq]; simp [prev, h'])
    omega
  let cyc := q.drop i
  have hclen : cyc.length = q.length - i := List.length_drop
  refine ⟨cyc, by omega, hq.1.drop, ?_⟩
  intro j hj
  by_cases hj1 : j + 1 < cyc.length
  · simp only [hj1, ↓reduceDIte]
    have h1 : cyc[j] = q[i + j]'(by omega) := List.getElem_drop
    have h2 : cyc[j + 1] = q[i + (j + 1)]'(by omega) := List.getElem_drop
    rw [h1, h2]
    have hstep := hq.2.2.2 (i + j) (by omega)
    simpa [Nat.add_assoc] using hstep
  · simp only [hj1, ↓reduceDIte]
    have hj_eq : j = cyc.length - 1 := by omega
    have h1 : cyc[j] = last := by
      rw [List.getElem_drop]
      have : i + j = q.length - 1 := by omega
      simp [last, this]
    have h2 : cyc[0]'(by omega) = v := by
      rw [List.getElem_drop]
      simpa using hi_eq
    rw [h1, h2]
    exact ((mem_nbrs_iff hG).mp hv_nbr).2

/-- Rotate a simple cycle `cyc` so that if any vertex is in `high E`, then `cyc[0] ∈ high E`. -/
lemma rotate_cycle_high {E D : Finset (Finset V)} {cyc : List V}
    (hlen : 3 ≤ cyc.length) (hnodup : cyc.Nodup)
    (hedges : ∀ i (hi : i < cyc.length),
      {cyc[i], cyc[if h : i + 1 < cyc.length then i + 1 else 0]'(by split_ifs <;> omega)} ∈ D) :
    ∃ (c' : List V) (hclen : c'.length = cyc.length),
      c'.Nodup ∧
      (∀ i (hi : i < c'.length),
        {c'[i], c'[if h : i + 1 < c'.length then i + 1 else 0]'(by split_ifs <;> omega)} ∈ D) ∧
      ((∃ (i : ℕ) (hi : i < c'.length), c'[i] ∈ high E) → c'[0]'(by omega) ∈ high E) := by
  by_cases hex : ∃ (i : ℕ) (hi : i < cyc.length), cyc[i] ∈ high E
  · obtain ⟨s, hs, hsH⟩ := hex
    let c' := cyc.drop s ++ cyc.take s
    have hclen : c'.length = cyc.length := by
      simp [c', List.length_append, List.length_drop, List.length_take]
      omega
    have hcnodup : c'.Nodup := by
      have hperm : c'.Perm cyc := by
        simpa [c'] using List.perm_append_comm.trans (by rw [List.take_append_drop])
      exact hperm.nodup_iff.mpr hnodup
    have hget : ∀ j (hj : j < c'.length),
        c'[j] = cyc[if h : s + j < cyc.length then s + j else s + j - cyc.length]'(by split_ifs <;> omega) := by
      intro j hj
      dsimp only [c']
      by_cases hlt : j < cyc.length - s
      · rw [List.getElem_append_left (by rw [List.length_drop]; exact hlt), List.getElem_drop]
        have h1 : s + j < cyc.length := by omega
        simp only [h1, ↓reduceDIte]
      · rw [List.getElem_append_right (by rw [List.length_drop]; omega), List.getElem_take]
        have h1 : ¬ (s + j < cyc.length) := by omega
        simp only [h1, ↓reduceDIte]
        congr 1; rw [List.length_drop]; omega
    refine ⟨c', hclen, hcnodup, ?_, ?_⟩
    · intro j hj
      rw [hget j hj, hget _ (by split_ifs <;> omega)]
      set idx := if h : s + j < cyc.length then s + j else s + j - cyc.length
      have hidx_lt : idx < cyc.length := by dsimp [idx]; split_ifs <;> omega
      have hnext_eq :
          (if h : s + (if h' : j + 1 < c'.length then j + 1 else 0) < cyc.length
            then s + (if h' : j + 1 < c'.length then j + 1 else 0)
            else s + (if h' : j + 1 < c'.length then j + 1 else 0) - cyc.length) =
          (if h : idx + 1 < cyc.length then idx + 1 else 0) := by
        dsimp only [idx]
        split_ifs <;> omega
      have hstep := hedges idx hidx_lt
      simpa only [hnext_eq] using hstep
    · intro _
      rw [hget 0 (by omega)]
      simp only [Nat.add_zero, hs, ↓reduceDIte]
      exact hsH
  · exact ⟨cyc, rfl, hnodup, hedges, fun h' => False.elim (hex h')⟩

/-- Helper: in a simple cycle inside `D ⊆ E` where no edge of `D` is contained in `high E`,
any vertex `cyc[r] ∉ high E` has `E`-edges equal to its two incident cycle edges. -/
lemma cycle_low_vertex_edges {E D : Finset (Finset V)} {cyc : List V}
    (_hG : IsGraph E) (hdeg2 : ∀ x ∈ supp E, 2 ≤ deg E x)
    (hDE : D ⊆ E) (hlen : 3 ≤ cyc.length) (hnodup : cyc.Nodup)
    (hedges : ∀ i (hi : i < cyc.length),
      {cyc[i], cyc[if h : i + 1 < cyc.length then i + 1 else 0]'(by split_ifs <;> omega)} ∈ D)
    {r : ℕ} (hr : r < cyc.length) (hlow : cyc[r] ∉ high E)
    {e : Finset V} (heE : e ∈ E) (hre : cyc[r] ∈ e) :
    e = {cyc[r], cyc[if h : r + 1 < cyc.length then r + 1 else 0]'(by split_ifs <;> omega)} ∨
    e = {cyc[if h : 0 < r then r - 1 else cyc.length - 1]'(by split_ifs <;> omega), cyc[r]} := by
  set nxt := if h : r + 1 < cyc.length then r + 1 else 0
  set prv := if h : 0 < r then r - 1 else cyc.length - 1
  have hnxt_lt : nxt < cyc.length := by dsimp [nxt]; split_ifs <;> omega
  have hprv_lt : prv < cyc.length := by dsimp [prv]; split_ifs <;> omega
  have hprv_next : (if h : prv + 1 < cyc.length then prv + 1 else 0) = r := by
    dsimp [prv]; split_ifs <;> omega
  have he1 : {cyc[r], cyc[nxt]} ∈ E := hDE (hedges r hr)
  have he2 : {cyc[prv], cyc[r]} ∈ E := by
    have := hDE (hedges prv hprv_lt)
    simpa only [hprv_next] using this
  have hne_idx : nxt ≠ prv := by dsimp [nxt, prv]; split_ifs <;> omega
  have hne_v : cyc[nxt] ≠ cyc[prv] := fun h' => hne_idx ((List.Nodup.getElem_inj_iff hnodup).mp h')
  have hne_r_nxt : cyc[r] ≠ cyc[nxt] := fun h' => by
    have := (List.Nodup.getElem_inj_iff hnodup).mp h'
    dsimp [nxt] at this; split_ifs at this <;> omega
  have hne_e : ({cyc[r], cyc[nxt]} : Finset V) ≠ {cyc[prv], cyc[r]} := fun h' => by
    have : cyc[nxt] ∈ ({cyc[prv], cyc[r]} : Finset V) := by rw [← h']; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with h1 | h2
    · exact hne_v h1
    · exact hne_r_nxt h2.symm
  have hdeg_eq2 : deg E cyc[r] = 2 := by
    have h2 := hdeg2 cyc[r] (mem_supp_iff.mpr ⟨e, heE, hre⟩)
    have h3 : ¬ 3 ≤ deg E cyc[r] := fun hge => hlow (mem_filter.mpr ⟨mem_supp_iff.mpr ⟨e, heE, hre⟩, hge⟩)
    omega
  have hsub : ({({cyc[r], cyc[nxt]} : Finset V), {cyc[prv], cyc[r]}} : Finset (Finset V)) ⊆
      E.filter (fun f => cyc[r] ∈ f) := by
    intro f hf; simp only [mem_insert, mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact mem_filter.mpr ⟨he1, by simp⟩
    · exact mem_filter.mpr ⟨he2, by simp⟩
  have hfl_eq : E.filter (fun f => cyc[r] ∈ f) = {{cyc[r], cyc[nxt]}, {cyc[prv], cyc[r]}} :=
    (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hne_e, ← deg, hdeg_eq2])).symm
  have he_in : e ∈ E.filter (fun f => cyc[r] ∈ f) := mem_filter.mpr ⟨heE, hre⟩
  rw [hfl_eq] at he_in
  simp only [mem_insert, mem_singleton] at he_in
  exact he_in

/-- Matching-cover from a simple cycle inside `J` of even length `2 * m`. -/
lemma cycle_matching_cover_even {E D : Finset (Finset V)} {cyc : List V} {m : ℕ}
    (hG : IsGraph E) (hdeg2 : ∀ x ∈ supp E, 2 ≤ deg E x)
    (hDE : D ⊆ E) (hDJ : ∀ e ∈ D, ¬ e ⊆ high E)
    (hlen : cyc.length = 2 * m) (hm2 : 2 ≤ m) (hnodup : cyc.Nodup)
    (hedges : ∀ i (hi : i < cyc.length),
      {cyc[i], cyc[if h : i + 1 < cyc.length then i + 1 else 0]'(by split_ifs <;> omega)} ∈ D) :
    ∃ (M : Finset (Finset V)) (C : Finset V),
      M.Nonempty ∧ M ⊆ E ∧ C ⊆ supp E ∧ C.card ≤ M.card ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
      (∀ e ∈ E \ M, (e ∩ supp M).Nonempty → (e ∩ C).Nonempty) := by
  classical
  let eFn : Fin m → Finset V := fun j =>
    {cyc[2 * j.val]'(by omega), cyc[2 * j.val + 1]'(by omega)}
  let cFn : Fin m → V := fun j =>
    let idx1 := 2 * j.val + 1
    let idx2 := if h : idx1 + 1 < cyc.length then idx1 + 1 else 0
    if cyc[idx1]'(by omega) ∈ high E then cyc[idx1]'(by omega) else cyc[idx2]'(by dsimp [idx2]; split_ifs <;> omega)
  let M : Finset (Finset V) := (Finset.univ : Finset (Fin m)).image eFn
  let C : Finset V := (Finset.univ : Finset (Fin m)).image cFn
  have heFn_in : ∀ j : Fin m, eFn j ∈ D := by
    intro j
    have hstep := hedges (2 * j.val) (by omega)
    have hlt : 2 * j.val + 1 < cyc.length := by omega
    simpa only [eFn, hlt, ↓reduceDIte] using hstep
  have heFn_disj : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → Disjoint (eFn j₁) (eFn j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [eFn, mem_insert, mem_singleton] at hw1 hw2
    rcases hw1 with rfl | rfl <;> rcases hw2 with h' | h'
    all_goals have heq := (List.Nodup.getElem_inj_iff hnodup).mp h'
    all_goals exact hne (Fin.ext (by omega))
  have heFn_inj : Function.Injective eFn := by
    intro j₁ j₂ heq
    by_contra hne
    have hdj := heFn_disj j₁ j₂ hne
    rw [heq, disjoint_self] at hdj
    have : cyc[2 * j₂.val]'(by omega) ∈ eFn j₂ := by simp [eFn]
    rw [hdj] at this; exact notMem_empty _ this
  have hMcard : M.card = m := by
    rw [Finset.card_image_of_injective _ heFn_inj, Finset.card_fin]
  have hCcard : C.card ≤ m := (Finset.card_image_le).trans (by simp)
  have hcyc_supp : ∀ i (hi : i < cyc.length), cyc[i] ∈ supp E := fun i hi =>
    mem_supp_iff.mpr ⟨_, hDE (hedges i hi), by simp⟩
  have hC_sub : C ⊆ supp E := by
    intro w hw
    obtain ⟨j, _, rfl⟩ := mem_image.mp hw
    dsimp only [cFn]
    split_ifs <;> exact hcyc_supp _ _
  have hhigh_in_C : ∀ r (hr : r < cyc.length), cyc[r] ∈ high E → cyc[r] ∈ C := by
    intro r hr hrH
    rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
    · -- r = 2 * t (even): predecessor odd index is 2 * j' + 1
      let j' : Fin m := ⟨if t = 0 then m - 1 else t - 1, by split_ifs <;> omega⟩
      have hnext : (if h : (2 * j'.val + 1) + 1 < cyc.length then (2 * j'.val + 1) + 1 else 0) = r := by
        dsimp [j']; split_ifs <;> omega
      have hnotH : cyc[2 * j'.val + 1]'(by omega) ∉ high E := by
        intro h1
        have heD := hedges (2 * j'.val + 1) (by omega)
        apply hDJ _ heD
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact h1
        · simpa only [hnext] using hrH
      refine mem_image.mpr ⟨j', mem_univ _, ?_⟩
      dsimp only [cFn]
      simp only [hnotH, ↓reduceIte, hnext]
    · -- r = 2 * t + 1 (odd): j = t
      let j : Fin m := ⟨t, by omega⟩
      refine mem_image.mpr ⟨j, mem_univ _, ?_⟩
      dsimp only [cFn]
      have hr_eq : 2 * j.val + 1 = r := by dsimp [j]; omega
      simp only [hr_eq, hrH, ↓reduceIte]
  refine ⟨M, C, Finset.card_pos.mp (by omega), ?_, hC_sub, by omega, ?_, ?_⟩
  · intro e he; obtain ⟨j, _, rfl⟩ := mem_image.mp he; exact hDE (heFn_in j)
  · intro e he f hf hef
    obtain ⟨j₁, _, rfl⟩ := mem_image.mp he
    obtain ⟨j₂, _, rfl⟩ := mem_image.mp hf
    exact heFn_disj j₁ j₂ (fun h' => hef (by rw [h']))
  · intro e he hmeet
    obtain ⟨heE, heM⟩ := mem_sdiff.mp he
    obtain ⟨x, hx⟩ := hmeet
    obtain ⟨hxe, hxM⟩ := mem_inter.mp hx
    obtain ⟨f, hfM, hxf⟩ := mem_supp_iff.mp hxM
    obtain ⟨j, _, rfl⟩ := mem_image.mp hfM
    have hx_cyc : ∃ (r : ℕ) (hr : r < cyc.length), x = cyc[r] ∧ (r = 2 * j.val ∨ r = 2 * j.val + 1) := by
      simp only [eFn, mem_insert, mem_singleton] at hxf
      rcases hxf with rfl | rfl
      · exact ⟨2 * j.val, by omega, rfl, Or.inl rfl⟩
      · exact ⟨2 * j.val + 1, by omega, rfl, Or.inr rfl⟩
    obtain ⟨r, hr, rfl, hr_j⟩ := hx_cyc
    by_cases hrC : cyc[r] ∈ C
    · exact ⟨cyc[r], mem_inter.mpr ⟨hxe, hrC⟩⟩
    · have hlow : cyc[r] ∉ high E := fun hH => hrC (hhigh_in_C r hr hH)
      rcases cycle_low_vertex_edges hG hdeg2 hDE (by omega) hnodup hedges hr hlow heE hxe with he1 | he2
      · rcases hr_j with rfl | rfl
        · -- e = {cyc[2j], cyc[2j+1]} = eFn j ∈ M, contradiction!
          exfalso
          have hlt : 2 * j.val + 1 < cyc.length := by omega
          simp only [hlt, ↓reduceDIte] at he1
          exact heM (he1.symm ▸ mem_image.mpr ⟨j, mem_univ _, rfl⟩)
        · -- e = {cyc[2j+1], cyc[next(2j+1)]}: covered by cFn j!
          refine ⟨cFn j, mem_inter.mpr ⟨?_, mem_image.mpr ⟨j, mem_univ _, rfl⟩⟩⟩
          rw [he1]; dsimp only [cFn]
          by_cases hH : cyc[2 * j.val + 1]'(by omega) ∈ high E
          · simp only [hH, ↓reduceIte, mem_insert, mem_singleton]; exact Or.inl trivial
          · simp only [hH, ↓reduceIte, mem_insert, mem_singleton]; exact Or.inr trivial
      · rcases hr_j with rfl | rfl
        · -- e = {cyc[prev(2j)], cyc[2j]}: prev(2j) = 2j' + 1 for j' = j - 1 mod m, covered by cFn j'!
          let j' : Fin m := ⟨if j.val = 0 then m - 1 else j.val - 1, by split_ifs <;> omega⟩
          have hprv_eq : (if h : 0 < 2 * j.val then 2 * j.val - 1 else cyc.length - 1) = 2 * j'.val + 1 := by
            dsimp [j']; split_ifs <;> omega
          have hnxt_eq : (if h : (2 * j'.val + 1) + 1 < cyc.length then (2 * j'.val + 1) + 1 else 0) = 2 * j.val := by
            dsimp [j']; split_ifs <;> omega
          refine ⟨cFn j', mem_inter.mpr ⟨?_, mem_image.mpr ⟨j', mem_univ _, rfl⟩⟩⟩
          rw [he2]; dsimp only [cFn]
          by_cases hH : cyc[2 * j'.val + 1]'(by omega) ∈ high E
          · simp only [hprv_eq, hH, ↓reduceIte, mem_insert, mem_singleton]; exact Or.inl trivial
          · simp only [hnxt_eq, hH, ↓reduceIte, mem_insert, mem_singleton]; exact Or.inr trivial
        · -- e = {cyc[2j], cyc[2j+1]} = eFn j ∈ M, contradiction!
          exfalso
          have hpos : 0 < 2 * j.val + 1 := by omega
          simp only [hpos, ↓reduceDIte, Nat.add_sub_cancel] at he2
          exact heM (he2.symm ▸ mem_image.mpr ⟨j, mem_univ _, rfl⟩)

/-- Matching-cover from a simple cycle inside `J` of odd length `2 * m + 1`, rotated so high hits index 0. -/
lemma cycle_matching_cover_odd {E D : Finset (Finset V)} {cyc : List V} {m : ℕ}
    (hG : IsGraph E) (hdeg2 : ∀ x ∈ supp E, 2 ≤ deg E x)
    (hDE : D ⊆ E) (hDJ : ∀ e ∈ D, ¬ e ⊆ high E)
    (hlen : cyc.length = 2 * m + 1) (hm1 : 1 ≤ m) (hnodup : cyc.Nodup)
    (hedges : ∀ i (hi : i < cyc.length),
      {cyc[i], cyc[if h : i + 1 < cyc.length then i + 1 else 0]'(by split_ifs <;> omega)} ∈ D)
    (hrot : (∃ (i : ℕ) (hi : i < cyc.length), cyc[i] ∈ high E) → cyc[0]'(by omega) ∈ high E) :
    ∃ (M : Finset (Finset V)) (C : Finset V),
      M.Nonempty ∧ M ⊆ E ∧ C ⊆ supp E ∧ C.card ≤ M.card ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
      (∀ e ∈ E \ M, (e ∩ supp M).Nonempty → (e ∩ C).Nonempty) := by
  classical
  let eFn : Fin m → Finset V := fun j =>
    {cyc[2 * j.val + 1]'(by omega), cyc[2 * j.val + 2]'(by omega)}
  let cFn : Fin m → V := fun j =>
    if h0 : j.val = 0 then cyc[0]'(by omega)
    else if cyc[2 * j.val]'(by omega) ∈ high E then cyc[2 * j.val]'(by omega)
    else cyc[2 * j.val + 1]'(by omega)
  let M : Finset (Finset V) := (Finset.univ : Finset (Fin m)).image eFn
  let C : Finset V := (Finset.univ : Finset (Fin m)).image cFn
  have heFn_in : ∀ j : Fin m, eFn j ∈ D := by
    intro j
    have hstep := hedges (2 * j.val + 1) (by omega)
    have hlt : (2 * j.val + 1) + 1 < cyc.length := by omega
    simpa only [eFn, hlt, ↓reduceDIte] using hstep
  have heFn_disj : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → Disjoint (eFn j₁) (eFn j₂) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [eFn, mem_insert, mem_singleton] at hw1 hw2
    rcases hw1 with rfl | rfl <;> rcases hw2 with h' | h'
    all_goals have heq := (List.Nodup.getElem_inj_iff hnodup).mp h'
    all_goals exact hne (Fin.ext (by omega))
  have heFn_inj : Function.Injective eFn := by
    intro j₁ j₂ heq
    by_contra hne
    have hdj := heFn_disj j₁ j₂ hne
    rw [heq, disjoint_self] at hdj
    have : cyc[2 * j₂.val + 1]'(by omega) ∈ eFn j₂ := by simp [eFn]
    rw [hdj] at this; exact notMem_empty _ this
  have hMcard : M.card = m := by
    rw [Finset.card_image_of_injective _ heFn_inj, Finset.card_fin]
  have hCcard : C.card ≤ m := (Finset.card_image_le).trans (by simp)
  have hC_sub : C ⊆ supp E := by
    intro w hw
    obtain ⟨j, _, rfl⟩ := mem_image.mp hw
    dsimp only [cFn]
    split_ifs
    · exact mem_supp_iff.mpr ⟨_, hDE (hedges 0 (by omega)), by simp⟩
    · exact mem_supp_iff.mpr ⟨_, hDE (hedges (2 * j.val) (by omega)), by simp⟩
    · exact mem_supp_iff.mpr ⟨eFn j, hDE (heFn_in j), by simp [eFn]⟩
  have hc0_in_C : cyc[0]'(by omega) ∈ C := by
    refine mem_image.mpr ⟨⟨0, by omega⟩, mem_univ _, ?_⟩
    simp [cFn]
  have hhigh_in_C : ∀ r (hr : r < cyc.length), 1 ≤ r → cyc[r] ∈ high E → cyc[r] ∈ C := by
    intro r hr hr1 hrH
    have h0H : cyc[0]'(by omega) ∈ high E := hrot ⟨r, hr, hrH⟩
    have hr_ne1 : r ≠ 1 := by
      intro h'; subst h'
      have he0 := hedges 0 (by omega)
      have hlt : 0 + 1 < cyc.length := by omega
      simp only [hlt, ↓reduceDIte] at he0
      apply hDJ _ he0
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    have hr_ne_last : r ≠ 2 * m := by
      intro h'; subst h'
      have heL := hedges (2 * m) (by omega)
      have hlt : ¬ (2 * m + 1 < cyc.length) := by omega
      simp only [hlt, ↓reduceDIte] at heL
      apply hDJ _ heL
      intro w hw; simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl <;> assumption
    -- So 2 ≤ r ≤ 2 * m - 1!
    rcases Nat.even_or_odd r with ⟨t, ht⟩ | ⟨t, ht⟩
    · -- r = 2 * t with 1 ≤ t < m
      let j : Fin m := ⟨t, by omega⟩
      refine mem_image.mpr ⟨j, mem_univ _, ?_⟩
      dsimp only [cFn]
      have hj0 : ¬ (j.val = 0) := by dsimp [j]; omega
      have hr_eq : 2 * j.val = r := by dsimp [j]; omega
      simp only [hj0, ↓reduceDIte, hr_eq, hrH, ↓reduceIte]
    · -- r = 2 * t + 1 with 1 ≤ t < m
      let j : Fin m := ⟨t, by omega⟩
      have hnotH : cyc[2 * j.val]'(by omega) ∉ high E := by
        intro h1
        have heD := hedges (2 * j.val) (by omega)
        have hlt : 2 * j.val + 1 < cyc.length := by dsimp [j]; omega
        simp only [hlt, ↓reduceDIte] at heD
        apply hDJ _ heD
        intro w hw; simp only [mem_insert, mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact h1
        · have hr_eq : 2 * j.val + 1 = r := by dsimp [j]; omega
          simpa only [hr_eq] using hrH
      refine mem_image.mpr ⟨j, mem_univ _, ?_⟩
      dsimp only [cFn]
      have hj0 : ¬ (j.val = 0) := by dsimp [j]; omega
      have hr_eq : 2 * j.val + 1 = r := by dsimp [j]; omega
      simp only [hj0, ↓reduceDIte, hnotH, ↓reduceIte, hr_eq]
  refine ⟨M, C, Finset.card_pos.mp (by omega), ?_, hC_sub, by omega, ?_, ?_⟩
  · intro e he; obtain ⟨j, _, rfl⟩ := mem_image.mp he; exact hDE (heFn_in j)
  · intro e he f hf hef
    obtain ⟨j₁, _, rfl⟩ := mem_image.mp he
    obtain ⟨j₂, _, rfl⟩ := mem_image.mp hf
    exact heFn_disj j₁ j₂ (fun h' => hef (by rw [h']))
  · intro e he hmeet
    obtain ⟨heE, heM⟩ := mem_sdiff.mp he
    obtain ⟨x, hx⟩ := hmeet
    obtain ⟨hxe, hxM⟩ := mem_inter.mp hx
    obtain ⟨f, hfM, hxf⟩ := mem_supp_iff.mp hxM
    obtain ⟨j, _, rfl⟩ := mem_image.mp hfM
    have hx_cyc : ∃ (r : ℕ) (hr : r < cyc.length), x = cyc[r] ∧ (r = 2 * j.val + 1 ∨ r = 2 * j.val + 2) := by
      simp only [eFn, mem_insert, mem_singleton] at hxf
      rcases hxf with rfl | rfl
      · exact ⟨2 * j.val + 1, by omega, rfl, Or.inl rfl⟩
      · exact ⟨2 * j.val + 2, by omega, rfl, Or.inr rfl⟩
    obtain ⟨r, hr, rfl, hr_j⟩ := hx_cyc
    have hr1 : 1 ≤ r := by rcases hr_j with rfl | rfl <;> omega
    by_cases hrC : cyc[r] ∈ C
    · exact ⟨cyc[r], mem_inter.mpr ⟨hxe, hrC⟩⟩
    · have hlow : cyc[r] ∉ high E := fun hH => hrC (hhigh_in_C r hr hr1 hH)
      rcases cycle_low_vertex_edges hG hdeg2 hDE (by omega) hnodup hedges hr hlow heE hxe with he1 | he2
      · rcases hr_j with rfl | rfl
        · -- e = {cyc[2j+1], cyc[2j+2]} = eFn j ∈ M, contradiction!
          exfalso
          have hlt : (2 * j.val + 1) + 1 < cyc.length := by omega
          simp only [hlt, ↓reduceDIte] at he1
          exact heM (he1.symm ▸ mem_image.mpr ⟨j, mem_univ _, rfl⟩)
        · -- e = {cyc[2j+2], cyc[next(2j+2)]}
          by_cases hlast : j.val + 1 = m
          · -- next(2j+2) = 0, covered by cyc[0] ∈ C!
            have hnot : ¬ ((2 * j.val + 2) + 1 < cyc.length) := by omega
            simp only [hnot, ↓reduceDIte] at he1
            exact ⟨cyc[0]'(by omega), mem_inter.mpr ⟨by rw [he1]; simp, hc0_in_C⟩⟩
          · -- j' = j + 1 ≥ 1, covered by cFn j'!
            let j' : Fin m := ⟨j.val + 1, by omega⟩
            have hlt : (2 * j.val + 2) + 1 < cyc.length := by omega
            simp only [hlt, ↓reduceDIte] at he1
            have hj'0 : ¬ (j'.val = 0) := by dsimp [j']; omega
            have hidx1 : 2 * j'.val = 2 * j.val + 2 := by dsimp [j']; omega
            refine ⟨cFn j', mem_inter.mpr ⟨?_, mem_image.mpr ⟨j', mem_univ _, rfl⟩⟩⟩
            rw [he1]; dsimp only [cFn]
            simp only [hj'0, ↓reduceDIte, hidx1, hlow, ↓reduceIte, mem_insert, mem_singleton]
            exact Or.inr trivial
      · rcases hr_j with rfl | rfl
        · -- e = {cyc[2j], cyc[2j+1]}
          have hpos : 0 < 2 * j.val + 1 := by omega
          simp only [hpos, ↓reduceDIte, Nat.add_sub_cancel] at he2
          by_cases hj0 : j.val = 0
          · -- e = {cyc[0], cyc[1]}, covered by cyc[0] ∈ C!
            refine ⟨cyc[0]'(by omega), mem_inter.mpr ⟨?_, hc0_in_C⟩⟩
            rw [he2]; simp [hj0]
          · -- j ≥ 1, covered by cFn j!
            refine ⟨cFn j, mem_inter.mpr ⟨?_, mem_image.mpr ⟨j, mem_univ _, rfl⟩⟩⟩
            rw [he2]; dsimp only [cFn]
            by_cases hH : cyc[2 * j.val]'(by omega) ∈ high E <;> simp [hj0, hH]
        · -- e = {cyc[2j+1], cyc[2j+2]} = eFn j ∈ M, contradiction!
          exfalso
          have hpos : 0 < 2 * j.val + 2 := by omega
          have hsub : 2 * j.val + 2 - 1 = 2 * j.val + 1 := by omega
          simp only [hpos, ↓reduceDIte, hsub] at he2
          exact heM (he2.symm ▸ mem_image.mpr ⟨j, mem_univ _, rfl⟩)

/-- Combine even and odd cycle matching-covers. -/
lemma cycle_matching_cover {E D : Finset (Finset V)}
    (hG : IsGraph E) (hdeg2 : ∀ x ∈ supp E, 2 ≤ deg E x)
    (hDE : D ⊆ E) (hDne : D.Nonempty) (hDJ : ∀ e ∈ D, ¬ e ⊆ high E)
    (hDdeg2 : ∀ x ∈ supp D, 2 ≤ deg D x) :
    ∃ (M : Finset (Finset V)) (C : Finset V),
      M.Nonempty ∧ M ⊆ E ∧ C ⊆ supp E ∧ C.card ≤ M.card ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
      (∀ e ∈ E \ M, (e ∩ supp M).Nonempty → (e ∩ C).Nonempty) := by
  have hDG : IsGraph D := fun e he => hG e (hDE he)
  obtain ⟨cyc, hlen, hnodup, hedges⟩ := extract_simple_cycle hDG hDne hDdeg2
  rcases Nat.even_or_odd cyc.length with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hm' : cyc.length = 2 * m := by omega
    exact cycle_matching_cover_even hG hdeg2 hDE hDJ hm' (by omega) hnodup hedges
  · obtain ⟨c', hclen, hcnodup, hcedges, hrot⟩ := rotate_cycle_high (E := E) hlen hnodup hedges
    exact cycle_matching_cover_odd (m := m) hG hdeg2 hDE hDJ (by omega) (by omega) hcnodup hcedges hrot

/-- Contraction step for two adjacent `ELL` edges in a graph whose `J` is a forest. -/
lemma contract_two_ELL_step {E : Finset (Finset V)}
    (hG : IsGraph E) (hdeg2 : ∀ x ∈ supp E, 2 ≤ deg E x)
    (hH4 : (high E).card ≤ 4)
    (hfor : ∀ D : Finset (Finset V), D ⊆ E → D.Nonempty →
      (∀ e ∈ D, ¬ e ⊆ high E) → ∃ x ∈ supp D, deg D x = 1)
    {e₁ e₂ : Finset V} (he1 : e₁ ∈ E) (he2 : e₂ ∈ E) (hne12 : e₁ ≠ e₂)
    (h1H : Disjoint e₁ (high E)) (h2H : Disjoint e₂ (high E))
    (hnd12 : ¬ Disjoint e₁ e₂)
    (ih : ∀ E' : Finset (Finset V), E'.card < E.card →
      E'.Nonempty → IsGraph E' → (∀ x ∈ supp E', 2 ≤ deg E' x) → (high E').card ≤ 4 →
      ∃ (M' : Finset (Finset V)) (C' : Finset V),
        M'.Nonempty ∧ M' ⊆ E' ∧ C' ⊆ supp E' ∧ C'.card ≤ M'.card ∧
        (∀ e ∈ M', ∀ f ∈ M', e ≠ f → Disjoint e f) ∧
        (∀ e ∈ E' \ M', (e ∩ supp M').Nonempty → (e ∩ C').Nonempty)) :
    ∃ (M : Finset (Finset V)) (C : Finset V),
      M.Nonempty ∧ M ⊆ E ∧ C ⊆ supp E ∧ C.card ≤ M.card ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
      (∀ e ∈ E \ M, (e ∩ supp M).Nonempty → (e ∩ C).Nonempty) := by
  classical
  obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.mp hnd12
  obtain ⟨u, huw, he1_eq⟩ := other_of_mem_edge (hG e₁ he1) hw1
  obtain ⟨z, hzw, he2_eq⟩ := other_of_mem_edge (hG e₂ he2) hw2
  have huz : u ≠ z := fun h' => hne12 (by rw [he1_eq, he2_eq, h'])
  have huwE : {u, w} ∈ E := by rw [pair_comm]; exact he1_eq ▸ he1
  have hwzE : {w, z} ∈ E := he2_eq ▸ he2
  have huH : u ∉ high E := Finset.disjoint_left.mp h1H (by rw [he1_eq]; simp)
  have hwH : w ∉ high E := Finset.disjoint_left.mp h1H hw1
  have hzH : z ∉ high E := Finset.disjoint_left.mp h2H (by rw [he2_eq]; simp)
  have hdeg_low : ∀ x ∈ supp E, x ∉ high E → deg E x = 2 := by
    intro x hx hxH
    have := hdeg2 x hx
    have h3 : ¬ 3 ≤ deg E x := fun hge => hxH (mem_filter.mpr ⟨hx, hge⟩)
    omega
  have hdegu : deg E u = 2 := hdeg_low u (mem_supp_iff.mpr ⟨{u, w}, huwE, by simp⟩) huH
  have hdegw : deg E w = 2 := hdeg_low w (mem_supp_iff.mpr ⟨{u, w}, huwE, by simp⟩) hwH
  have hw_nu : w ∈ nbrs E u := (mem_nbrs_iff hG).mpr ⟨huw.symm, huwE⟩
  have hcu : (nbrs E u).card = 2 := by rw [← deg_eq_card_nbrs hG, hdegu]
  obtain ⟨a, haw, hnu_eq⟩ := other_of_mem_edge hcu hw_nu
  have ha_nu : a ∈ nbrs E u := by rw [hnu_eq]; simp
  obtain ⟨hau, huaE⟩ := (mem_nbrs_iff hG).mp ha_nu
  have hauE : {a, u} ∈ E := by rwa [pair_comm]
  -- Edges incident to u are exactly {{a, u}, {u, w}}, and to w are exactly {{u, w}, {w, z}}!
  have hne_au_uw : ({a, u} : Finset V) ≠ {u, w} := fun h' => by
    have : a ∈ ({u, w} : Finset V) := by rw [← h']; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl <;> [exact hau rfl; exact haw rfl]
  have hne_uw_wz : ({u, w} : Finset V) ≠ {w, z} := fun h' => by
    have : u ∈ ({w, z} : Finset V) := by rw [← h']; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl <;> [exact huw rfl; exact huz rfl]
  have hne_au_wz : ({a, u} : Finset V) ≠ {w, z} := fun h' => by
    have : u ∈ ({w, z} : Finset V) := by rw [← h']; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl <;> [exact huw rfl; exact huz rfl]
  have hu_inc : E.filter (fun e => u ∈ e) = {{a, u}, {u, w}} :=
    (Finset.eq_of_subset_of_card_le
      (by intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, by simp⟩)
      (by rw [Finset.card_pair hne_au_uw, ← deg, hdegu])).symm
  have hw_inc : E.filter (fun e => w ∈ e) = {{u, w}, {w, z}} :=
    (Finset.eq_of_subset_of_card_le
      (by intro e he; simp only [mem_insert, mem_singleton] at he
          rcases he with rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, by simp⟩)
      (by rw [Finset.card_pair hne_uw_wz, ← deg, hdegw])).symm
  -- Claim 1: a ≠ z (else 3-cycle {z, u}, {u, w}, {w, z} in J)
  have haz : a ≠ z := by
    intro h'; subst h'
    let D : Finset (Finset V) := {{a, u}, {u, w}, {w, a}}
    have hDE : D ⊆ E := by
      intro f hf; simp only [D, mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl | rfl <;> assumption
    have hDJ : ∀ f ∈ D, ¬ f ⊆ high E := by
      intro f hf hs; simp only [D, mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      · exact huH (hs (by simp))
      · exact huH (hs (by simp))
      · exact hwH (hs (by simp))
    obtain ⟨v, hvD, hdeg1⟩ := hfor D hDE ⟨{u, w}, by simp [D]⟩ hDJ
    obtain ⟨f, hfD, hvf⟩ := mem_supp_iff.mp hvD
    have hv_cases : v = a ∨ v = u ∨ v = w := by
      simp only [D, mem_insert, mem_singleton] at hfD
      rcases hfD with rfl | rfl | rfl <;> simp only [mem_insert, mem_singleton] at hvf
      · rcases hvf with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
      · rcases hvf with rfl | rfl <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl)]
      · rcases hvf with rfl | rfl <;> [exact Or.inr (Or.inr rfl); exact Or.inl rfl]
    have h2 : 2 ≤ deg D v := by
      rcases hv_cases with hva | hvu | hvw
      · rw [hva]
        have hsub : ({({a, u} : Finset V), {w, a}} : Finset (Finset V)) ⊆ D.filter (fun g => a ∈ g) := by
          intro g hg; simp only [mem_insert, mem_singleton] at hg; rcases hg with rfl | rfl <;> simp [D]
        have := Finset.card_le_card hsub; rwa [Finset.card_pair hne_au_wz] at this
      · rw [hvu]
        have hsub : ({({a, u} : Finset V), {u, w}} : Finset (Finset V)) ⊆ D.filter (fun g => u ∈ g) := by
          intro g hg; simp only [mem_insert, mem_singleton] at hg; rcases hg with rfl | rfl <;> simp [D]
        have := Finset.card_le_card hsub; rwa [Finset.card_pair hne_au_uw] at this
      · rw [hvw]
        have hsub : ({({u, w} : Finset V), {w, a}} : Finset (Finset V)) ⊆ D.filter (fun g => w ∈ g) := by
          intro g hg; simp only [mem_insert, mem_singleton] at hg; rcases hg with rfl | rfl <;> simp [D]
        have := Finset.card_le_card hsub; rwa [Finset.card_pair hne_uw_wz] at this
    omega
  -- Claim 2: {a, z} ∉ E (else 4-cycle {a, u}, {u, w}, {w, z}, {a, z} in J)
  have haz_notE : {a, z} ∉ E := by
    intro hazE
    let D : Finset (Finset V) := {{a, u}, {u, w}, {w, z}, {a, z}}
    have hDE : D ⊆ E := by
      intro f hf; simp only [D, mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl <;> assumption
    have hDJ : ∀ f ∈ D, ¬ f ⊆ high E := by
      intro f hf hs; simp only [D, mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl | rfl | rfl
      · exact huH (hs (by simp))
      · exact huH (hs (by simp))
      · exact hwH (hs (by simp))
      · exact hzH (hs (by simp))
    have hne_au_az : ({a, u} : Finset V) ≠ {a, z} := fun h' => by
      have : u ∈ ({a, z} : Finset V) := by rw [← h']; simp
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> [exact hau rfl; exact huz rfl]
    have hne_wz_az : ({w, z} : Finset V) ≠ {a, z} := fun h' => by
      have : w ∈ ({a, z} : Finset V) := by rw [← h']; simp
      simp only [mem_insert, mem_singleton] at this
      rcases this with rfl | rfl <;> [exact haw rfl; exact hzw rfl]
    obtain ⟨v, hvD, hdeg1⟩ := hfor D hDE ⟨{u, w}, by simp [D]⟩ hDJ
    obtain ⟨f, hfD, hvf⟩ := mem_supp_iff.mp hvD
    have hv_cases : v = a ∨ v = u ∨ v = w ∨ v = z := by
      simp only [D, mem_insert, mem_singleton] at hfD
      rcases hfD with rfl | rfl | rfl | rfl <;> simp only [mem_insert, mem_singleton] at hvf
      · rcases hvf with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl)]
      · rcases hvf with rfl | rfl <;> [exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl))]
      · rcases hvf with rfl | rfl <;> [exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))]
      · rcases hvf with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr (Or.inr (Or.inr rfl))]
    have h2 : 2 ≤ deg D v := by
      rcases hv_cases with hva | hvu | hvw | hvz
      · rw [hva]
        have hsub : ({({a, u} : Finset V), {a, z}} : Finset (Finset V)) ⊆ D.filter (fun g => a ∈ g) := by
          intro g hg; simp only [mem_insert, mem_singleton] at hg; rcases hg with rfl | rfl <;> simp [D]
        have := Finset.card_le_card hsub; rwa [Finset.card_pair hne_au_az] at this
      · rw [hvu]
        have hsub : ({({a, u} : Finset V), {u, w}} : Finset (Finset V)) ⊆ D.filter (fun g => u ∈ g) := by
          intro g hg; simp only [mem_insert, mem_singleton] at hg; rcases hg with rfl | rfl <;> simp [D]
        have := Finset.card_le_card hsub; rwa [Finset.card_pair hne_au_uw] at this
      · rw [hvw]
        have hsub : ({({u, w} : Finset V), {w, z}} : Finset (Finset V)) ⊆ D.filter (fun g => w ∈ g) := by
          intro g hg; simp only [mem_insert, mem_singleton] at hg; rcases hg with rfl | rfl <;> simp [D]
        have := Finset.card_le_card hsub; rwa [Finset.card_pair hne_uw_wz] at this
      · rw [hvz]
        have hsub : ({({w, z} : Finset V), {a, z}} : Finset (Finset V)) ⊆ D.filter (fun g => z ∈ g) := by
          intro g hg; simp only [mem_insert, mem_singleton] at hg; rcases hg with rfl | rfl <;> simp [D]
        have := Finset.card_le_card hsub; rwa [Finset.card_pair hne_wz_az] at this
    omega
  -- Define contracted graph E'
  let E0 := ((E.erase {a, u}).erase {u, w}).erase {w, z}
  let E' := insert {a, z} E0
  have haz_notE0 : {a, z} ∉ E0 := fun h' =>
    haz_notE (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase h')))
  have hE'card : E'.card < E.card := by
    have h1 : (E.erase {a, u}).card + 1 = E.card := Finset.card_erase_add_one hauE
    have h2 : ((E.erase {a, u}).erase {u, w}).card + 1 = (E.erase {a, u}).card :=
      Finset.card_erase_add_one (mem_erase.mpr ⟨hne_au_uw.symm, huwE⟩)
    have h3 : E0.card + 1 = ((E.erase {a, u}).erase {u, w}).card :=
      Finset.card_erase_add_one (mem_erase.mpr ⟨hne_uw_wz.symm, mem_erase.mpr ⟨hne_au_wz.symm, hwzE⟩⟩)
    have h4 : E'.card = E0.card + 1 := Finset.card_insert_of_notMem haz_notE0
    omega
  have hE'G : IsGraph E' := by
    intro e he; simp only [E', mem_insert] at he
    rcases he with rfl | he0
    · exact Finset.card_pair haz
    · exact hG e (mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase he0)))
  have hu_not_E' : u ∉ supp E' := by
    intro hm
    obtain ⟨e, he', hue⟩ := mem_supp_iff.mp hm
    simp only [E', mem_insert] at he'
    rcases he' with rfl | he0
    · simp only [mem_insert, mem_singleton] at hue
      rcases hue with rfl | rfl <;> [exact hau rfl; exact huz rfl]
    · have heE : e ∈ E := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase he0))
      have he_in : e ∈ E.filter (fun f => u ∈ f) := mem_filter.mpr ⟨heE, hue⟩
      rw [hu_inc] at he_in; simp only [mem_insert, mem_singleton] at he_in
      rcases he_in with rfl | rfl
      · exact ne_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase he0)) rfl
      · exact ne_of_mem_erase (mem_of_mem_erase he0) rfl
  have hw_not_E' : w ∉ supp E' := by
    intro hm
    obtain ⟨e, he', hwe⟩ := mem_supp_iff.mp hm
    simp only [E', mem_insert] at he'
    rcases he' with rfl | he0
    · simp only [mem_insert, mem_singleton] at hwe
      rcases hwe with rfl | rfl <;> [exact haw rfl; exact hzw rfl]
    · have heE : e ∈ E := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase he0))
      have he_in : e ∈ E.filter (fun f => w ∈ f) := mem_filter.mpr ⟨heE, hwe⟩
      rw [hw_inc] at he_in; simp only [mem_insert, mem_singleton] at he_in
      rcases he_in with rfl | rfl
      · exact ne_of_mem_erase (mem_of_mem_erase he0) rfl
      · exact ne_of_mem_erase he0 rfl
  have hdeg_eq : ∀ x : V, x ≠ u → x ≠ w → deg E' x = deg E x := by
    intro x hxu hxw
    unfold deg
    by_cases hxa : x = a
    · subst hxa
      have h1 : E'.filter (fun e => x ∈ e) = insert {x, z} ((E.filter (fun e => x ∈ e)).erase {x, u}) := by
        ext e; simp only [E', E0, mem_filter, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨h1, h2, h3, heE⟩, hxe⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h3, heE, hxe⟩
        · rintro (rfl | ⟨h3, heE, hxe⟩)
          · exact ⟨Or.inl rfl, by simp⟩
          · refine ⟨Or.inr ⟨?_, ?_, h3, heE⟩, hxe⟩
            · intro h'; rw [h'] at hxe; simp only [mem_insert, mem_singleton] at hxe
              rcases hxe with rfl | rfl <;> [exact haw rfl; exact haz rfl]
            · intro h'; rw [h'] at hxe; simp only [mem_insert, mem_singleton] at hxe
              rcases hxe with rfl | rfl <;> [exact hau rfl; exact haw rfl]
      rw [h1, Finset.card_insert_of_notMem (fun hm => haz_notE (mem_filter.mp (mem_of_mem_erase hm)).1),
          Finset.card_erase_add_one (mem_filter.mpr ⟨hauE, by simp⟩)]
    · by_cases hxz : x = z
      · subst hxz
        have h1 : E'.filter (fun e => x ∈ e) = insert {a, x} ((E.filter (fun e => x ∈ e)).erase {w, x}) := by
          ext e; simp only [E', E0, mem_filter, mem_insert, mem_erase]
          constructor
          · rintro ⟨rfl | ⟨h1, h2, h3, heE⟩, hxe⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨h1, heE, hxe⟩
          · rintro (rfl | ⟨h1, heE, hxe⟩)
            · exact ⟨Or.inl rfl, by simp⟩
            · refine ⟨Or.inr ⟨h1, ?_, ?_, heE⟩, hxe⟩
              · intro h'; rw [h'] at hxe; simp only [mem_insert, mem_singleton] at hxe
                rcases hxe with rfl | rfl <;> [exact huz rfl; exact hzw rfl]
              · intro h'; rw [h'] at hxe; simp only [mem_insert, mem_singleton] at hxe
                rcases hxe with rfl | rfl <;> [exact haz rfl; exact huz rfl]
        rw [h1, Finset.card_insert_of_notMem (fun hm => haz_notE (mem_filter.mp (mem_of_mem_erase hm)).1),
            Finset.card_erase_add_one (mem_filter.mpr ⟨hwzE, by simp⟩)]
      · have h1 : E'.filter (fun e => x ∈ e) = E.filter (fun e => x ∈ e) := by
          ext e; simp only [E', E0, mem_filter, mem_insert, mem_erase]
          constructor
          · rintro ⟨rfl | ⟨_, _, _, heE⟩, hxe⟩
            · simp only [mem_insert, mem_singleton] at hxe
              rcases hxe with rfl | rfl <;> [exact False.elim (hxa rfl); exact False.elim (hxz rfl)]
            · exact ⟨heE, hxe⟩
          · rintro ⟨heE, hxe⟩
            refine ⟨Or.inr ⟨?_, ?_, ?_, heE⟩, hxe⟩
            · intro h'; rw [h'] at hxe; simp only [mem_insert, mem_singleton] at hxe
              rcases hxe with rfl | rfl <;> [exact hxw rfl; exact hxz rfl]
            · intro h'; rw [h'] at hxe; simp only [mem_insert, mem_singleton] at hxe
              rcases hxe with rfl | rfl <;> [exact hxu rfl; exact hxw rfl]
            · intro h'; rw [h'] at hxe; simp only [mem_insert, mem_singleton] at hxe
              rcases hxe with rfl | rfl <;> [exact hxa rfl; exact hxu rfl]
        rw [h1]
  have hE'supp_sub : supp E' ⊆ supp E := by
    intro x hx
    have hxu : x ≠ u := fun h' => hu_not_E' (h' ▸ hx)
    have hxw : x ≠ w := fun h' => hw_not_E' (h' ▸ hx)
    have hpos : 0 < deg E' x := deg_pos_iff_mem_supp.mpr hx
    rw [hdeg_eq x hxu hxw] at hpos
    exact deg_pos_iff_mem_supp.mp hpos
  have hE'deg2 : ∀ x ∈ supp E', 2 ≤ deg E' x := by
    intro x hx
    have hxu : x ≠ u := fun h' => hu_not_E' (h' ▸ hx)
    have hxw : x ≠ w := fun h' => hw_not_E' (h' ▸ hx)
    rw [hdeg_eq x hxu hxw]
    exact hdeg2 x (hE'supp_sub hx)
  have hhigh_eq : high E' = high E := by
    ext x; simp only [high, mem_filter]
    constructor
    · rintro ⟨hx', h3⟩
      have hxu : x ≠ u := fun h' => hu_not_E' (h' ▸ hx')
      have hxw : x ≠ w := fun h' => hw_not_E' (h' ▸ hx')
      rw [hdeg_eq x hxu hxw] at h3
      exact ⟨hE'supp_sub hx', h3⟩
    · rintro ⟨hx, h3⟩
      have hxu : x ≠ u := fun h' => huH (h' ▸ mem_filter.mpr ⟨hx, h3⟩)
      have hxw : x ≠ w := fun h' => hwH (h' ▸ mem_filter.mpr ⟨hx, h3⟩)
      rw [← hdeg_eq x hxu hxw] at h3
      exact ⟨deg_pos_iff_mem_supp.mp (by omega), h3⟩
  -- Apply IH to E'
  obtain ⟨M', C', hM'ne, hM'sub, hC'sub, hC'card, hM'match, hM'cov⟩ :=
    ih E' hE'card ⟨{a, z}, by simp [E']⟩ hE'G hE'deg2 (by rw [hhigh_eq]; exact hH4)
  have hu_not_M' : u ∉ supp M' := fun hm => hu_not_E' (supp_mono hM'sub hm)
  have hw_not_M' : w ∉ supp M' := fun hm => hw_not_E' (supp_mono hM'sub hm)
  have hu_not_C' : u ∉ C' := fun hm => hu_not_E' (hC'sub hm)
  have hw_not_C' : w ∉ C' := fun hm => hw_not_E' (hC'sub hm)
  have hE0_sub_E : E0 ⊆ E :=
    (erase_subset _ _).trans ((erase_subset _ _).trans (erase_subset _ _))
  -- Lift (M', C') back to E in 3 cases
  by_cases hazM' : {a, z} ∈ M'
  · -- Case 1: {a, z} ∈ M' ⇒ M = insert {a, u} (insert {w, z} (M'.erase {a, z})), C = insert u C'
    let M0 := M'.erase {a, z}
    let M := insert {a, u} (insert {w, z} M0)
    let C := insert u C'
    have hM0_sub_E0 : M0 ⊆ E0 := by
      intro e he
      have he' := hM'sub (mem_of_mem_erase he)
      simp only [E', mem_insert] at he'
      exact he'.resolve_left (ne_of_mem_erase he)
    have hM0_disj_az : ∀ e ∈ M0, Disjoint e {a, z} := fun e he =>
      hM'match e (mem_of_mem_erase he) {a, z} hazM' (ne_of_mem_erase he)
    have hM0_disj_au : ∀ e ∈ M0, Disjoint e {a, u} := by
      intro e he; rw [Finset.disjoint_right]; intro x hx hxe
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.disjoint_left.mp (hM0_disj_az e he) hxe (by simp)
      · exact hu_not_M' (mem_supp_iff.mpr ⟨e, mem_of_mem_erase he, hxe⟩)
    have hM0_disj_wz : ∀ e ∈ M0, Disjoint e {w, z} := by
      intro e he; rw [Finset.disjoint_right]; intro x hx hxe
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hw_not_M' (mem_supp_iff.mpr ⟨e, mem_of_mem_erase he, hxe⟩)
      · exact Finset.disjoint_left.mp (hM0_disj_az e he) hxe (by simp)
    have hdj_au_wz : Disjoint ({a, u} : Finset V) {w, z} := by
      rw [Finset.disjoint_left]; intro x hx
      simp only [mem_insert, mem_singleton] at hx ⊢
      rcases hx with rfl | rfl <;> [simp [haw, haz]; simp [huw, huz]]
    have hau_not_M0 : {a, u} ∉ M0 := fun hm => hu_not_M' (mem_supp_iff.mpr ⟨{a, u}, mem_of_mem_erase hm, by simp⟩)
    have hwz_not_M0 : {w, z} ∉ M0 := fun hm => hw_not_M' (mem_supp_iff.mpr ⟨{w, z}, mem_of_mem_erase hm, by simp⟩)
    have hMcard : M.card = M'.card + 1 := by
      have h0 : M0.card + 1 = M'.card := Finset.card_erase_add_one hazM'
      have h1 : (insert ({w, z} : Finset V) M0).card = M0.card + 1 := Finset.card_insert_of_notMem hwz_not_M0
      have h2 : M.card = (insert ({w, z} : Finset V) M0).card + 1 :=
        Finset.card_insert_of_notMem (by simp [hne_au_wz, hau_not_M0])
      omega
    have hCcard : C.card ≤ M.card := by
      have := Finset.card_insert_le u C'
      change (insert u C').card ≤ M.card
      omega
    refine ⟨M, C, ⟨{a, u}, by simp [M]⟩, ?_, ?_, hCcard, ?_, ?_⟩
    · intro e he; simp only [M, mem_insert] at he
      rcases he with rfl | rfl | he0
      · exact hauE
      · exact hwzE
      · exact hE0_sub_E (hM0_sub_E0 he0)
    · intro x hx; simp only [C, mem_insert] at hx
      rcases hx with hxu | hx'
      · rw [hxu]; exact mem_supp_iff.mpr ⟨{a, u}, hauE, by simp⟩
      · exact hE'supp_sub (hC'sub hx')
    · intro e he f hf hef; simp only [M, mem_insert] at he hf
      rcases he with rfl | rfl | he0 <;> rcases hf with rfl | rfl | hf0
      · exact False.elim (hef rfl)
      · exact hdj_au_wz
      · exact (hM0_disj_au f hf0).symm
      · exact hdj_au_wz.symm
      · exact False.elim (hef rfl)
      · exact (hM0_disj_wz f hf0).symm
      · exact hM0_disj_au e he0
      · exact hM0_disj_wz e he0
      · exact hM'match e (mem_of_mem_erase he0) f (mem_of_mem_erase hf0) hef
    · intro e he hmeet
      obtain ⟨heE, heM⟩ := mem_sdiff.mp he
      by_cases heuw : e = {u, w}
      · exact ⟨u, mem_inter.mpr ⟨by rw [heuw]; simp, by simp [C]⟩⟩
      · have he_ne_au : e ≠ {a, u} := fun h' => heM (by rw [h']; simp [M])
        have he_ne_wz : e ≠ {w, z} := fun h' => heM (by rw [h']; simp [M])
        have heE0 : e ∈ E0 :=
          mem_erase.mpr ⟨he_ne_wz, mem_erase.mpr ⟨heuw, mem_erase.mpr ⟨he_ne_au, heE⟩⟩⟩
        have he_not_u : u ∉ e := fun hue => by
          have : e ∈ E.filter (fun f => u ∈ f) := mem_filter.mpr ⟨heE, hue⟩
          rw [hu_inc] at this; simp only [mem_insert, mem_singleton] at this
          rcases this with h1 | h2 <;> [exact he_ne_au h1; exact heuw h2]
        have he_not_w : w ∉ e := fun hwe => by
          have : e ∈ E.filter (fun f => w ∈ f) := mem_filter.mpr ⟨heE, hwe⟩
          rw [hw_inc] at this; simp only [mem_insert, mem_singleton] at this
          rcases this with h1 | h2 <;> [exact heuw h1; exact he_ne_wz h2]
        have heM' : e ∉ M' := fun hm => by
          by_cases h' : e = {a, z}
          · exact haz_notE0 (h' ▸ heE0)
          · exact heM (by simp [M, M0, h', hm])
        have hmeet' : (e ∩ supp M').Nonempty := by
          obtain ⟨x, hx⟩ := hmeet
          obtain ⟨hxe, hxM⟩ := mem_inter.mp hx
          obtain ⟨f, hfM, hxf⟩ := mem_supp_iff.mp hxM
          simp only [M, mem_insert] at hfM
          rcases hfM with rfl | rfl | hf0
          · simp only [mem_insert, mem_singleton] at hxf
            rcases hxf with hxa | hxu
            · rw [hxa] at hxe; exact ⟨a, mem_inter.mpr ⟨hxe, mem_supp_iff.mpr ⟨{a, z}, hazM', by simp⟩⟩⟩
            · rw [hxu] at hxe; exact False.elim (he_not_u hxe)
          · simp only [mem_insert, mem_singleton] at hxf
            rcases hxf with hxw | hxz
            · rw [hxw] at hxe; exact False.elim (he_not_w hxe)
            · rw [hxz] at hxe; exact ⟨z, mem_inter.mpr ⟨hxe, mem_supp_iff.mpr ⟨{a, z}, hazM', by simp⟩⟩⟩
          · exact ⟨x, mem_inter.mpr ⟨hxe, mem_supp_iff.mpr ⟨f, mem_of_mem_erase hf0, hxf⟩⟩⟩
        obtain ⟨c, hc⟩ := hM'cov e (mem_sdiff.mpr ⟨mem_insert_of_mem heE0, heM'⟩) hmeet'
        exact ⟨c, mem_inter.mpr ⟨(mem_inter.mp hc).1, mem_insert_of_mem (mem_inter.mp hc).2⟩⟩
  · -- {a, z} ∉ M', so M' ⊆ E0 ⊆ E!
    have hM'sub_E0 : M' ⊆ E0 := by
      intro e he
      have he' := hM'sub he
      simp only [E', mem_insert] at he'
      exact he'.resolve_left (fun h' => hazM' (h' ▸ he))
    by_cases hmeet_az : (({a, z} : Finset V) ∩ supp M').Nonempty
    · -- Case 2: {a, z} ∈ E' \ M' meets supp M', so a ∈ C' ∨ z ∈ C'!
      have hcov_az := hM'cov {a, z} (mem_sdiff.mpr ⟨by simp [E'], hazM'⟩) hmeet_az
      obtain ⟨c0, hc0⟩ := hcov_az
      obtain ⟨hc0_az, hc0_C'⟩ := mem_inter.mp hc0
      have hM'_disj_uw : ∀ e ∈ M', Disjoint e {u, w} := by
        intro e he; rw [Finset.disjoint_right]; intro x hx hxe
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hu_not_M' (mem_supp_iff.mpr ⟨e, he, hxe⟩)
        · exact hw_not_M' (mem_supp_iff.mpr ⟨e, he, hxe⟩)
      have huw_not_M' : {u, w} ∉ M' := fun hm => hu_not_M' (mem_supp_iff.mpr ⟨{u, w}, hm, by simp⟩)
      let M := insert {u, w} M'
      have hMcard : M.card = M'.card + 1 := Finset.card_insert_of_notMem huw_not_M'
      have hM_sub : M ⊆ E := by
        intro e he; simp only [M, mem_insert] at he
        rcases he with rfl | he'
        · exact huwE
        · exact hE0_sub_E (hM'sub_E0 he')
      have hM_match : ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f := by
        intro e he f hf hef; simp only [M, mem_insert] at he hf
        rcases he with rfl | he' <;> rcases hf with rfl | hf'
        · exact False.elim (hef rfl)
        · exact (hM'_disj_uw f hf').symm
        · exact hM'_disj_uw e he'
        · exact hM'match e he' f hf' hef
      simp only [mem_insert, mem_singleton] at hc0_az
      rcases hc0_az with hc0a | hc0z
      · -- Subcase 2a: a ∈ C', take C = insert w C'
        rw [hc0a] at hc0_C'
        let C := insert w C'
        refine ⟨M, C, ⟨{u, w}, by simp [M]⟩, hM_sub, ?_, ?_, hM_match, ?_⟩
        · intro x hx; simp only [C, mem_insert] at hx
          rcases hx with hxw | hx'
          · rw [hxw]; exact mem_supp_iff.mpr ⟨{u, w}, huwE, by simp⟩
          · exact hE'supp_sub (hC'sub hx')
        · have := Finset.card_insert_le w C'; change (insert w C').card ≤ M.card; omega
        · intro e he hmeet
          obtain ⟨heE, heM⟩ := mem_sdiff.mp he
          by_cases heau : e = {a, u}
          · exact ⟨a, mem_inter.mpr ⟨by rw [heau]; simp, mem_insert_of_mem hc0_C'⟩⟩
          · by_cases hewz : e = {w, z}
            · exact ⟨w, mem_inter.mpr ⟨by rw [hewz]; simp, by simp [C]⟩⟩
            · have he_ne_uw : e ≠ {u, w} := fun h' => heM (by rw [h']; simp [M])
              have heE0 : e ∈ E0 :=
                mem_erase.mpr ⟨hewz, mem_erase.mpr ⟨he_ne_uw, mem_erase.mpr ⟨heau, heE⟩⟩⟩
              have he_not_u : u ∉ e := fun hue => by
                have : e ∈ E.filter (fun f => u ∈ f) := mem_filter.mpr ⟨heE, hue⟩
                rw [hu_inc] at this; simp only [mem_insert, mem_singleton] at this
                rcases this with h1 | h2 <;> [exact heau h1; exact he_ne_uw h2]
              have he_not_w : w ∉ e := fun hwe => by
                have : e ∈ E.filter (fun f => w ∈ f) := mem_filter.mpr ⟨heE, hwe⟩
                rw [hw_inc] at this; simp only [mem_insert, mem_singleton] at this
                rcases this with h1 | h2 <;> [exact he_ne_uw h1; exact hewz h2]
              have hmeet' : (e ∩ supp M').Nonempty := by
                obtain ⟨x, hx⟩ := hmeet
                obtain ⟨hxe, hxM⟩ := mem_inter.mp hx
                obtain ⟨f, hfM, hxf⟩ := mem_supp_iff.mp hxM
                simp only [M, mem_insert] at hfM
                rcases hfM with rfl | hf'
                · simp only [mem_insert, mem_singleton] at hxf
                  rcases hxf with rfl | rfl <;> [exact False.elim (he_not_u hxe); exact False.elim (he_not_w hxe)]
                · exact ⟨x, mem_inter.mpr ⟨hxe, mem_supp_iff.mpr ⟨f, hf', hxf⟩⟩⟩
              obtain ⟨c, hc⟩ := hM'cov e (mem_sdiff.mpr ⟨mem_insert_of_mem heE0, fun hm => heM (mem_insert_of_mem hm)⟩) hmeet'
              exact ⟨c, mem_inter.mpr ⟨(mem_inter.mp hc).1, mem_insert_of_mem (mem_inter.mp hc).2⟩⟩
      · -- Subcase 2b: z ∈ C', take C = insert u C'
        rw [hc0z] at hc0_C'
        let C := insert u C'
        refine ⟨M, C, ⟨{u, w}, by simp [M]⟩, hM_sub, ?_, ?_, hM_match, ?_⟩
        · intro x hx; simp only [C, mem_insert] at hx
          rcases hx with hxu | hx'
          · rw [hxu]; exact mem_supp_iff.mpr ⟨{u, w}, huwE, by simp⟩
          · exact hE'supp_sub (hC'sub hx')
        · have := Finset.card_insert_le u C'; change (insert u C').card ≤ M.card; omega
        · intro e he hmeet
          obtain ⟨heE, heM⟩ := mem_sdiff.mp he
          by_cases heau : e = {a, u}
          · exact ⟨u, mem_inter.mpr ⟨by rw [heau]; simp, by simp [C]⟩⟩
          · by_cases hewz : e = {w, z}
            · exact ⟨z, mem_inter.mpr ⟨by rw [hewz]; simp, mem_insert_of_mem hc0_C'⟩⟩
            · have he_ne_uw : e ≠ {u, w} := fun h' => heM (by rw [h']; simp [M])
              have heE0 : e ∈ E0 :=
                mem_erase.mpr ⟨hewz, mem_erase.mpr ⟨he_ne_uw, mem_erase.mpr ⟨heau, heE⟩⟩⟩
              have he_not_u : u ∉ e := fun hue => by
                have : e ∈ E.filter (fun f => u ∈ f) := mem_filter.mpr ⟨heE, hue⟩
                rw [hu_inc] at this; simp only [mem_insert, mem_singleton] at this
                rcases this with h1 | h2 <;> [exact heau h1; exact he_ne_uw h2]
              have he_not_w : w ∉ e := fun hwe => by
                have : e ∈ E.filter (fun f => w ∈ f) := mem_filter.mpr ⟨heE, hwe⟩
                rw [hw_inc] at this; simp only [mem_insert, mem_singleton] at this
                rcases this with h1 | h2 <;> [exact he_ne_uw h1; exact hewz h2]
              have hmeet' : (e ∩ supp M').Nonempty := by
                obtain ⟨x, hx⟩ := hmeet
                obtain ⟨hxe, hxM⟩ := mem_inter.mp hx
                obtain ⟨f, hfM, hxf⟩ := mem_supp_iff.mp hxM
                simp only [M, mem_insert] at hfM
                rcases hfM with rfl | hf'
                · simp only [mem_insert, mem_singleton] at hxf
                  rcases hxf with rfl | rfl <;> [exact False.elim (he_not_u hxe); exact False.elim (he_not_w hxe)]
                · exact ⟨x, mem_inter.mpr ⟨hxe, mem_supp_iff.mpr ⟨f, hf', hxf⟩⟩⟩
              obtain ⟨c, hc⟩ := hM'cov e (mem_sdiff.mpr ⟨mem_insert_of_mem heE0, fun hm => heM (mem_insert_of_mem hm)⟩) hmeet'
              exact ⟨c, mem_inter.mpr ⟨(mem_inter.mp hc).1, mem_insert_of_mem (mem_inter.mp hc).2⟩⟩
    · -- Case 3: {a, z} ∉ M' and Disjoint {a, z} (supp M') ⇒ keep M = M', C = C'!
      rw [Finset.not_nonempty_iff_eq_empty] at hmeet_az
      have ha_not_M' : a ∉ supp M' := fun hm => by
        have : a ∈ ({a, z} : Finset V) ∩ supp M' := mem_inter.mpr ⟨by simp, hm⟩
        rw [hmeet_az] at this; exact notMem_empty _ this
      have hz_not_M' : z ∉ supp M' := fun hm => by
        have : z ∈ ({a, z} : Finset V) ∩ supp M' := mem_inter.mpr ⟨by simp, hm⟩
        rw [hmeet_az] at this; exact notMem_empty _ this
      refine ⟨M', C', hM'ne, hM'sub_E0.trans hE0_sub_E, hC'sub.trans hE'supp_sub, hC'card, hM'match, ?_⟩
      intro e he hmeet
      obtain ⟨heE, heM'⟩ := mem_sdiff.mp he
      obtain ⟨x, hx⟩ := hmeet
      obtain ⟨hxe, hxM'⟩ := mem_inter.mp hx
      have he_ne_au : e ≠ {a, u} := fun h' => by
        rw [h'] at hxe; simp only [mem_insert, mem_singleton] at hxe
        rcases hxe with rfl | rfl <;> [exact ha_not_M' hxM'; exact hu_not_M' hxM']
      have he_ne_uw : e ≠ {u, w} := fun h' => by
        rw [h'] at hxe; simp only [mem_insert, mem_singleton] at hxe
        rcases hxe with rfl | rfl <;> [exact hu_not_M' hxM'; exact hw_not_M' hxM']
      have he_ne_wz : e ≠ {w, z} := fun h' => by
        rw [h'] at hxe; simp only [mem_insert, mem_singleton] at hxe
        rcases hxe with rfl | rfl <;> [exact hw_not_M' hxM'; exact hz_not_M' hxM']
      have heE0 : e ∈ E0 :=
        mem_erase.mpr ⟨he_ne_wz, mem_erase.mpr ⟨he_ne_uw, mem_erase.mpr ⟨he_ne_au, heE⟩⟩⟩
      exact hM'cov e (mem_sdiff.mpr ⟨mem_insert_of_mem heE0, heM'⟩) ⟨x, mem_inter.mpr ⟨hxe, hxM'⟩⟩

/-- Every nonempty simple graph of minimum degree at least 2 with at most 4 vertices of degree ≥ 3
admits a nonempty matching `M` and anchor set `C` with `C.card ≤ M.card` covering all edges of `E \ M`
that meet `supp M`. -/
theorem four_high_link_anchors
    (E : Finset (Finset V))
    (hEne : E.Nonempty)
    (hG : IsGraph E)
    (hdeg2 : ∀ x ∈ supp E, 2 ≤ deg E x)
    (hH4 : (high E).card ≤ 4) :
    ∃ (M : Finset (Finset V)) (C : Finset V),
      M.Nonempty ∧ M ⊆ E ∧ C ⊆ supp E ∧ C.card ≤ M.card ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint e f) ∧
      (∀ e ∈ E \ M, (e ∩ supp M).Nonempty → (e ∩ C).Nonempty) := by
  classical
  induction hcard : E.card using Nat.strong_induction_on generalizing E with
  | ind n ih =>
    by_cases hcyc : ∃ D : Finset (Finset V), D ⊆ E ∧ D.Nonempty ∧
        (∀ e ∈ D, ¬ e ⊆ high E) ∧ (∀ x ∈ supp D, 2 ≤ deg D x)
    · obtain ⟨D, hDE, hDne, hDJ, hDdeg2⟩ := hcyc
      exact cycle_matching_cover hG hdeg2 hDE hDne hDJ hDdeg2
    · have hfor : ∀ D : Finset (Finset V), D ⊆ E → D.Nonempty →
          (∀ e ∈ D, ¬ e ⊆ high E) → ∃ x ∈ supp D, deg D x = 1 := by
        intro D hDE hDne hDJ
        by_contra hno
        push Not at hno
        apply hcyc
        refine ⟨D, hDE, hDne, hDJ, fun x hx => ?_⟩
        have hpos : 0 < deg D x := deg_pos_iff_mem_supp.mpr hx
        have hne1 := hno x hx
        omega
      by_cases hLL : ∃ e₁ ∈ E, ∃ e₂ ∈ E, e₁ ≠ e₂ ∧
          Disjoint e₁ (high E) ∧ Disjoint e₂ (high E) ∧ ¬ Disjoint e₁ e₂
      · obtain ⟨e₁, he1, e₂, he2, hne12, h1H, h2H, hnd12⟩ := hLL
        exact contract_two_ELL_step hG hdeg2 hH4 hfor he1 he2 hne12 h1H h2H hnd12
          (fun E' hlt h1 h2 h3 h4 => ih E'.card (by omega) E' h1 h2 h3 h4 rfl)
      · push Not at hLL
        obtain ⟨M, C, hMne, hMsub, hCsub, hCcard, hMmatch, hMcov⟩ :=
          short_forest_matching_cover E hEne hG hdeg2 hfor hH4 hLL
        exact ⟨M, C, hMne, hMsub, hCsub, hCcard, hMmatch, fun e he _ => hMcov e he⟩

end LinkAnchors

end TuzaFourDegenerateAux
