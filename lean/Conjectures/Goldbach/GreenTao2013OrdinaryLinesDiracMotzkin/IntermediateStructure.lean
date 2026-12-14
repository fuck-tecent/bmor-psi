import Conjectures.Goldbach.GreenTao2013OrdinaryLinesDiracMotzkin.PartitionLemma

namespace Conjectures.Goldbach.GreenTao2013

open Classical

private lemma line_eq_of_two_inc {p q l1 l2 : RP2} (hne : p ≠ q)
    (hp1 : incident p l1) (hp2 : incident p l2) (hq1 : incident q l1) (hq2 : incident q l2) :
    l1 = l2 :=
  (join_unique hne hp1 hq1).trans (join_unique hne hp2 hq2).symm

/-- Loose explicit constants for Proposition 5.3. -/
def prop53M (K : ℕ) : ℕ := 3 * (4 + 160 * 3 ^ 4913 * K)
def prop53L (K : ℕ) : ℕ := max 30 (10 * prop53M K)
def prop53B (K : ℕ) : ℕ := 4 + 160 * 3 ^ (160 * prop53L K + 113) * K
def prop53T (K : ℕ) : ℕ := 10 * (prop53M K + 1) * (prop53B K + 1) + 20 * (prop53M K) ^ 2 + 100
def prop53N0 (K : ℕ) : ℕ := 200 * (prop53M K + 1) * (prop53T K + 1) + 40 * prop53L K + 1228

/-- Deduplicate a list of irreducible components up to SameSet. -/
private noncomputable def dedupComps : List IrredComp → List IrredComp
  | [] => []
  | c :: cs =>
    let rest := dedupComps cs
    if ∃ c' ∈ rest, c.SameSet c' then rest else c :: rest

private lemma dedupComps_length_le (cs : List IrredComp) :
    (dedupComps cs).length ≤ cs.length := by
  induction cs with
  | nil => simp [dedupComps]
  | cons c cs ih =>
    simp only [dedupComps]
    split_ifs <;> simp only [List.length_cons] <;> omega

private lemma dedupComps_mem_iff (cs : List IrredComp) (p : RP2) :
    (∃ c ∈ dedupComps cs, c.mem p) ↔ (∃ c ∈ cs, c.mem p) := by
  induction cs with
  | nil => simp [dedupComps]
  | cons c cs ih =>
    simp only [dedupComps]
    split_ifs with h
    · obtain ⟨c', hc', hss⟩ := h
      constructor
      · intro ⟨d, hd, hdp⟩
        obtain ⟨e, he, hep⟩ := ih.mp ⟨d, hd, hdp⟩
        exact ⟨e, List.mem_cons_of_mem _ he, hep⟩
      · rintro ⟨d, hd, hdp⟩
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact ⟨c', hc', (hss p).mp hdp⟩
        · exact ih.mpr ⟨d, hd', hdp⟩
    · constructor
      · rintro ⟨d, hd, hdp⟩
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact ⟨d, List.mem_cons_self, hdp⟩
        · obtain ⟨e, he, hep⟩ := ih.mp ⟨d, hd', hdp⟩
          exact ⟨e, List.mem_cons_of_mem _ he, hep⟩
      · rintro ⟨d, hd, hdp⟩
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact ⟨d, List.mem_cons_self, hdp⟩
        · obtain ⟨e, he, hep⟩ := ih.mpr ⟨d, hd', hdp⟩
          exact ⟨e, List.mem_cons_of_mem _ he, hep⟩

private lemma dedupComps_pairwise (cs : List IrredComp) :
    (dedupComps cs).Pairwise (fun a b => ¬ a.SameSet b) := by
  induction cs with
  | nil => simp [dedupComps]
  | cons c cs ih =>
    simp only [dedupComps]
    split_ifs with h
    · exact ih
    · refine List.pairwise_cons.mpr ⟨?_, ih⟩
      intro b hb hss
      exact h ⟨b, hb, hss⟩

private lemma irredComp_deg_pos (C : IrredComp) : 1 ≤ C.deg := by
  cases C <;> simp [IrredComp.deg]

/-- Two irreducible components with the same zero set containing at least 7 points must have the same degree. -/
private lemma deg_eq_of_sameSet_of_card_ge_seven {C1 C2 : IrredComp}
    (hss : C1.SameSet C2) {S : Finset RP2} (hS : 7 ≤ S.card)
    (h1 : ∀ p ∈ S, C1.mem p) : C1.deg = C2.deg := by
  have h2 : ∀ p ∈ S, C2.mem p := fun p hp => (hss p).mp (h1 p hp)
  cases C1 with
  | line l1 =>
    cases C2 with
    | line l2 => rfl
    | conic Q2 hQ2 =>
      have hle := irredQuad_line_le_two hQ2 l1 S (fun p hp => h1 p hp) (fun p hp => h2 p hp)
      omega
    | cubic F2 hF2 =>
      have hle := irredCubic_line_le_three hF2 l1 S (fun p hp => h1 p hp) (fun p hp => h2 p hp)
      omega
  | conic Q1 hQ1 =>
    cases C2 with
    | line l2 =>
      have hle := irredQuad_line_le_two hQ1 l2 S (fun p hp => h2 p hp) (fun p hp => h1 p hp)
      omega
    | conic Q2 hQ2 => rfl
    | cubic F2 hF2 =>
      have hle := quad_cubic_bezout hQ1 hF2 S (fun p hp => h1 p hp) (fun p hp => h2 p hp)
      omega
  | cubic F1 hF1 =>
    cases C2 with
    | line l2 =>
      have hle := irredCubic_line_le_three hF1 l2 S (fun p hp => h2 p hp) (fun p hp => h1 p hp)
      omega
    | conic Q2 hQ2 =>
      have hle := quad_cubic_bezout hQ2 hF1 S (fun p hp => h2 p hp) (fun p hp => h1 p hp)
      omega
    | cubic F2 hF2 => rfl

/-- Multi-component intersection points among a list of irreducible components have size at most 9 * len^2. -/
private lemma bad_points_card_le (P : Finset RP2) (cs : List IrredComp) :
    (P.filter (fun p => ∃ c1 ∈ cs, ∃ c2 ∈ cs, ¬ c1.SameSet c2 ∧ c1.mem p ∧ c2.mem p)).card ≤
      9 * cs.length ^ 2 := by
  let S := P.filter (fun p => ∃ c1 ∈ cs, ∃ c2 ∈ cs, ¬ c1.SameSet c2 ∧ c1.mem p ∧ c2.mem p)
  let pairs : Finset (Fin cs.length × Fin cs.length) := Finset.univ
  let f : Fin cs.length × Fin cs.length → Finset RP2 := fun ij =>
    if (cs[ij.1]).SameSet (cs[ij.2]) then ∅
    else P.filter (fun p => (cs[ij.1]).mem p ∧ (cs[ij.2]).mem p)
  have hsub : S ⊆ pairs.biUnion f := by
    intro p hp
    simp only [S, Finset.mem_filter] at hp
    obtain ⟨hpP, c1, hc1, c2, hc2, hne, h1, h2⟩ := hp
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc1
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc2
    rw [Finset.mem_biUnion]
    refine ⟨(⟨i, hi⟩, ⟨j, hj⟩), Finset.mem_univ _, ?_⟩
    dsimp only [f]
    split_ifs with hss
    · exact absurd hss hne
    · exact Finset.mem_filter.mpr ⟨hpP, h1, h2⟩
  calc S.card
      ≤ (pairs.biUnion f).card := Finset.card_le_card hsub
    _ ≤ ∑ ij ∈ pairs, (f ij).card := Finset.card_biUnion_le
    _ ≤ ∑ _ij ∈ pairs, 9 := by
        refine Finset.sum_le_sum fun ij _ => ?_
        dsimp only [f]
        by_cases hss : (cs[ij.1]).SameSet (cs[ij.2])
        · rw [ite_eq_left_iff.mpr (fun h => absurd hss h)]; simp
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hss)]
          exact irredComp_bezout_le_nine hss _ (fun p hp => (Finset.mem_filter.mp hp).2.1)
            (fun p hp => (Finset.mem_filter.mp hp).2.2)
    _ = 9 * cs.length ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
        ring

/-- Any line through a point lying on a unique component γ of degree >= 2 (with >= 7 points)
    meets P in at most 3 * cs.length points. -/
private lemma line_through_unique_high_deg_card_le {P : Finset RP2} {cs : List IrredComp}
    (hcov : ∀ p ∈ P, ∃ c ∈ cs, c.mem p)
    {γ : IrredComp} (hγ_deg : 2 ≤ γ.deg) (hγ_card : 7 ≤ (P.filter (fun x => γ.mem x)).card)
    {p0 : RP2} (_hp0_γ : γ.mem p0) (hp0_uniq : ∀ c ∈ cs, c.mem p0 → c.SameSet γ)
    (l : RP2) (hl_p0 : incident p0 l) :
    (P.filter (fun q => incident q l)).card ≤ 3 * cs.length := by
  have hsub : P.filter (fun q => incident q l) ⊆
      (Finset.univ : Finset (Fin cs.length)).biUnion (fun i =>
        P.filter (fun q => incident q l ∧ (cs[i]).mem q)) := by
    intro q hq
    simp only [Finset.mem_filter] at hq
    obtain ⟨c, hc, hcq⟩ := hcov q hq.1
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    rw [Finset.mem_biUnion]
    exact ⟨⟨i, hi⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hq.1, hq.2, hcq⟩⟩
  calc (P.filter (fun q => incident q l)).card
      ≤ ((Finset.univ : Finset (Fin cs.length)).biUnion (fun i =>
          P.filter (fun q => incident q l ∧ (cs[i]).mem q))).card := Finset.card_le_card hsub
    _ ≤ ∑ i : Fin cs.length, (P.filter (fun q => incident q l ∧ (cs[i]).mem q)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin cs.length, 3 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hne : ¬ (IrredComp.line l).SameSet (cs[i]) := by
          intro hss
          have hmem_p0 : (cs[i]).mem p0 := (hss p0).mp hl_p0
          have hss_γ : (cs[i]).SameSet γ := hp0_uniq (cs[i]) (List.getElem_mem _) hmem_p0
          have hline_γ : (IrredComp.line l).SameSet γ := IrredComp.sameSet_trans hss hss_γ
          have hdeg := deg_eq_of_sameSet_of_card_ge_seven (IrredComp.sameSet_symm hline_γ)
            hγ_card (fun x hx => (Finset.mem_filter.mp hx).2)
          change γ.deg = 1 at hdeg; omega
        exact irredComp_line_bezout_le_three l hne _
          (fun x hx => (Finset.mem_filter.mp hx).2.1)
          (fun x hx => (Finset.mem_filter.mp hx).2.2)
    _ = 3 * cs.length := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, Nat.mul_comm]

/-- For a point p0 lying uniquely on γ ∈ cs (deg γ >= 2) and any non-line piece of parts p0
    with L > 9 * cs.length, γ appears in piece.comps (up to SameSet) and every component of
    piece.comps is SameSet to some element of cs. -/
private lemma nonline_piece_comps_spec {P : Finset RP2} {cs : List IrredComp}
    (hcov : ∀ p ∈ P, ∃ c ∈ cs, c.mem p)
    {L : ℕ} (hL : 9 * cs.length < L)
    {γ : IrredComp} {p0 : RP2} (hp0_uniq : ∀ c ∈ cs, c.mem p0 → c.SameSet γ)
    {piece : PartitionPiece P p0 L} (hnl : piece.isLine = false) :
    (∀ C ∈ piece.comps, ∃ c ∈ cs, C.SameSet c) ∧
    (∃ C0 ∈ piece.comps, C0.SameSet γ) := by
  have hall : ∀ C ∈ piece.comps, ∃ c ∈ cs, C.SameSet c := by
    intro C hC
    have hcard : 9 * cs.length < (P.filter (fun x => C.mem x)).card :=
      lt_of_lt_of_le hL (piece.hcomps_size hnl C hC)
    exact irredComp_mem_of_cover (S := P.filter (fun x => C.mem x))
      (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun x hx => hcov x (Finset.mem_filter.mp hx).1) hcard
  refine ⟨hall, ?_⟩
  obtain ⟨C0, hC0, hC0p⟩ := piece.hcomps_p hnl
  obtain ⟨c, hc, hss⟩ := hall C0 hC0
  have hcp : c.mem p0 := (hss p0).mp hC0p
  exact ⟨C0, hC0, IrredComp.sameSet_trans hss (hp0_uniq c hc hcp)⟩

/-- In the cubic case (deg γ = 3), every non-line piece lies entirely in γ. -/
private lemma nonline_piece_subset_cubic {P : Finset RP2} {cs : List IrredComp}
    (hcov : ∀ p ∈ P, ∃ c ∈ cs, c.mem p)
    {L : ℕ} (hL : 9 * cs.length < L) (hL7 : 7 ≤ L)
    {γ : IrredComp} (hγ_deg : γ.deg = 3)
    {p0 : RP2} (hp0_uniq : ∀ c ∈ cs, c.mem p0 → c.SameSet γ)
    {piece : PartitionPiece P p0 L} (hnl : piece.isLine = false) :
    ∀ q ∈ piece.pts, γ.mem q := by
  obtain ⟨_, C0, hC0, hC0_ss⟩ := nonline_piece_comps_spec hcov hL hp0_uniq hnl
  have hC0_card : 7 ≤ (P.filter (fun x => C0.mem x)).card :=
    le_trans hL7 (piece.hcomps_size hnl C0 hC0)
  have hC0_deg : C0.deg = 3 := by
    rw [deg_eq_of_sameSet_of_card_ge_seven hC0_ss hC0_card (fun x hx => (Finset.mem_filter.mp hx).2)]
    exact hγ_deg
  have hlen1 : piece.comps = [C0] := by
    have hdeg_sum := piece.hcomps_deg hnl
    cases hcomps : piece.comps with
    | nil => simp [hcomps] at hC0
    | cons a tl =>
      rw [hcomps] at hC0 hdeg_sum
      cases tl with
      | nil =>
        simp only [List.mem_singleton] at hC0
        rw [hC0]
      | cons b tl2 =>
        simp only [List.map_cons, List.sum_cons] at hdeg_sum
        have ha := irredComp_deg_pos a
        have hb := irredComp_deg_pos b
        rcases List.mem_cons.mp hC0 with rfl | hC0'
        · omega
        · rcases List.mem_cons.mp hC0' with rfl | hC0''
          · omega
          · have hC0_le : C0.deg ≤ (tl2.map IrredComp.deg).sum :=
              List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hC0'')
            omega
  intro q hq
  obtain ⟨C, hC, hCq⟩ := piece.hcomps_pts hnl q hq
  rw [hlen1, List.mem_singleton] at hC
  subst hC
  exact (hC0_ss q).mp hCq

/-- In the conic case (deg γ = 2), every triple line of a non-line piece contains
    exactly one point of P \ {p0} on γ and one point of P \ {p0} off γ (lying on a line in cs). -/
private lemma nonline_piece_conic_balance {P : Finset RP2} {cs : List IrredComp}
    (hcov : ∀ p ∈ P, ∃ c ∈ cs, c.mem p)
    {L : ℕ} (hL : 9 * cs.length < L) (hL7 : 7 ≤ L)
    {γ : IrredComp} (hγ_deg : γ.deg = 2)
    {p0 : RP2} (hp0P : p0 ∈ P) (hp0_γ : γ.mem p0)
    (hp0_uniq : ∀ c ∈ cs, c.mem p0 → c.SameSet γ)
    {piece : PartitionPiece P p0 L} (hnl : piece.isLine = false) :
    (piece.pts.filter (fun x => γ.mem x)).card = piece.tripleLines.card ∧
    (piece.pts.filter (fun x => ¬ γ.mem x)).card = piece.tripleLines.card ∧
    (∀ l ∈ piece.tripleLines, ((linePoints P l).filter (fun x => ¬ γ.mem x)).card = 1) ∧
    (∀ q ∈ piece.pts, ¬ γ.mem q → ∃ l : RP2, IrredComp.line l ∈ cs ∧ incident q l) := by
  obtain ⟨hall, C0, hC0, hC0_ss⟩ := nonline_piece_comps_spec hcov hL hp0_uniq hnl
  have hC0_card : 7 ≤ (P.filter (fun x => C0.mem x)).card :=
    le_trans hL7 (piece.hcomps_size hnl C0 hC0)
  have hC0_deg : C0.deg = 2 := by
    rw [deg_eq_of_sameSet_of_card_ge_seven hC0_ss hC0_card (fun x hx => (Finset.mem_filter.mp hx).2)]
    exact hγ_deg
  -- Extract conic form Q0 from C0
  have hC0_line_le2 : ∀ (l : RP2) (S : Finset RP2),
      (∀ x ∈ S, C0.mem x) → (∀ x ∈ S, incident x l) → S.card ≤ 2 := by
    cases C0 with
    | line _ => simp [IrredComp.deg] at hC0_deg
    | conic Q hQ => exact fun l S h1 h2 => irredQuad_line_le_two hQ l S h2 h1
    | cubic _ _ => simp [IrredComp.deg] at hC0_deg
  -- Analyze piece.comps: either [C0] or {C0, C1} with C1.deg = 1
  have hcomps_cases :
      piece.comps = [C0] ∨
      ∃ l1 : RP2, (∀ C ∈ piece.comps, C = C0 ∨ C = IrredComp.line l1) ∧
        IrredComp.line l1 ∈ piece.comps ∧ ¬ incident p0 l1 := by
    have hdeg_sum := piece.hcomps_deg hnl
    cases hcs : piece.comps with
    | nil => simp [hcs] at hC0
    | cons a tl =>
      rw [hcs] at hC0 hdeg_sum
      cases tl with
      | nil =>
        simp only [List.mem_singleton] at hC0
        exact Or.inl (by rw [hC0])
      | cons b tl2 =>
        cases tl2 with
        | nil =>
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hdeg_sum
          have ha := irredComp_deg_pos a
          have hb := irredComp_deg_pos b
          have hget_line : ∀ C1 : IrredComp, C1.deg = 1 → C1 ∈ piece.comps →
              ∃ l1 : RP2, C1 = IrredComp.line l1 ∧ ¬ incident p0 l1 := by
            intro C1 hdeg1 hC1_mem
            cases C1 with
            | line l1 =>
              refine ⟨l1, rfl, ?_⟩
              intro hp0l1
              obtain ⟨c, hc, hss⟩ := hall (IrredComp.line l1) hC1_mem
              have hcp0 : c.mem p0 := (hss p0).mp hp0l1
              have hss_γ : (IrredComp.line l1).SameSet γ :=
                IrredComp.sameSet_trans hss (hp0_uniq c hc hcp0)
              have hcard_l1 : 7 ≤ (P.filter (fun x => (IrredComp.line l1).mem x)).card :=
                le_trans hL7 (piece.hcomps_size hnl (IrredComp.line l1) hC1_mem)
              have hdegeq := deg_eq_of_sameSet_of_card_ge_seven hss_γ hcard_l1
                (fun x hx => (Finset.mem_filter.mp hx).2)
              change 1 = γ.deg at hdegeq; omega
            | conic _ _ => simp [IrredComp.deg] at hdeg1
            | cubic _ _ => simp [IrredComp.deg] at hdeg1
          rcases List.mem_cons.mp hC0 with rfl | hC0'
          · have hb1 : b.deg = 1 := by omega
            obtain ⟨l1, rfl, hnl1⟩ := hget_line b hb1 (by rw [hcs]; simp)
            refine Or.inr ⟨l1, ?_, by simp, hnl1⟩
            intro C hC; simp only [List.mem_cons, List.not_mem_nil, or_false] at hC; exact hC
          · simp only [List.mem_singleton] at hC0'; subst hC0'
            have ha1 : a.deg = 1 := by omega
            obtain ⟨l1, rfl, hnl1⟩ := hget_line a ha1 (by rw [hcs]; simp)
            refine Or.inr ⟨l1, ?_, by simp, hnl1⟩
            intro C hC; simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
            exact hC.symm
        | cons c tl3 =>
          simp only [List.map_cons, List.sum_cons] at hdeg_sum
          have ha := irredComp_deg_pos a
          have hb := irredComp_deg_pos b
          have hc := irredComp_deg_pos c
          rcases List.mem_cons.mp hC0 with rfl | h1
          · omega
          · rcases List.mem_cons.mp h1 with rfl | h2
            · omega
            · rcases List.mem_cons.mp h2 with rfl | h3
              · omega
              · have hle : C0.deg ≤ (tl3.map IrredComp.deg).sum :=
                  List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem h3)
                omega
  -- Helper: pairwise disjointness of (linePoints P l).erase p0 for distinct l ∈ tripleLines
  have hdisj : Set.PairwiseDisjoint (piece.tripleLines : Set RP2)
      (fun l => (linePoints P l).erase p0) := by
    intro l1 hl1 l2 hl2 hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [Finset.mem_erase, linePoints, Finset.mem_filter] at hq1 hq2
    have heq := line_eq_of_two_inc hq1.1 hq1.2.2 hq2.2.2
      (piece.htriple_p hnl l1 hl1) (piece.htriple_p hnl l2 hl2)
    exact hne heq
  rcases hcomps_cases with hcomps1 | ⟨l1, hcomps2, hl1_mem, hp0_nl1⟩
  · -- Impossible for tripleLines to be nonempty since a line meets C0 in <= 2 points
    have hempty : piece.tripleLines = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro l hl
      have hcard3 := piece.htriple_card hnl l hl
      have hsub_C0 : ∀ x ∈ linePoints P l, C0.mem x := by
        intro x hx
        by_cases hxp : x = p0
        · rw [hxp]; exact (hC0_ss p0).mpr hp0_γ
        · have hx_pts : x ∈ piece.pts := by
            rw [piece.htriple_eq hnl, Finset.mem_biUnion]
            exact ⟨l, hl, Finset.mem_erase.mpr ⟨hxp, hx⟩⟩
          obtain ⟨C, hC, hCx⟩ := piece.hcomps_pts hnl x hx_pts
          rw [hcomps1, List.mem_singleton] at hC; subst hC; exact hCx
      have hle2 := hC0_line_le2 l (linePoints P l) hsub_C0 (fun x hx => (Finset.mem_filter.mp hx).2)
      omega
    have hpts_empty : piece.pts = ∅ := by rw [piece.htriple_eq hnl, hempty]; simp
    simp [hempty, hpts_empty]
  · -- Every triple line l has exactly 1 point of (linePoints P l).erase p0 on γ and 1 off γ
    have hline_split : ∀ l ∈ piece.tripleLines,
        (((linePoints P l).erase p0).filter (fun x => γ.mem x)).card = 1 ∧
        (((linePoints P l).erase p0).filter (fun x => ¬ γ.mem x)).card = 1 := by
      intro l hl
      have hcard3 := piece.htriple_card hnl l hl
      have hp0_in : p0 ∈ linePoints P l := Finset.mem_filter.mpr ⟨hp0P, piece.htriple_p hnl l hl⟩
      have hcard2 : ((linePoints P l).erase p0).card = 2 := by
        rw [Finset.card_erase_of_mem hp0_in, hcard3]
      -- At most 1 point of (linePoints P l).erase p0 is on γ (since p0 ∈ γ and |l ∩ C0| ≤ 2)
      have hon_le1 : (((linePoints P l).erase p0).filter (fun x => γ.mem x)).card ≤ 1 := by
        have hS_sub : insert p0 (((linePoints P l).erase p0).filter (fun x => γ.mem x)) ⊆
            linePoints P l := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact hp0_in
          · exact (Finset.mem_erase.mp (Finset.mem_filter.mp hx').1).2
        have hle2 : (insert p0 (((linePoints P l).erase p0).filter (fun x => γ.mem x))).card ≤ 2 := by
          refine hC0_line_le2 l _ ?_ (fun x hx => (Finset.mem_filter.mp (hS_sub hx)).2)
          intro x hx
          rcases Finset.mem_insert.mp hx with hxp | hx'
          · rw [hxp]; exact (hC0_ss p0).mpr hp0_γ
          · exact (hC0_ss x).mpr (Finset.mem_filter.mp hx').2
        rw [Finset.card_insert_of_notMem (by simp)] at hle2
        omega
      -- At most 1 point of (linePoints P l).erase p0 is off γ (otherwise both lie on l1, so l = l1, so p0 ∈ l1)
      have hoff_le1 : (((linePoints P l).erase p0).filter (fun x => ¬ γ.mem x)).card ≤ 1 := by
        by_contra hgt
        push Not at hgt
        obtain ⟨x1, hx1, x2, hx2, hne⟩ := Finset.one_lt_card.mp hgt
        have hmem_l1 : ∀ x ∈ ((linePoints P l).erase p0).filter (fun x => ¬ γ.mem x), incident x l1 := by
          intro x hx
          have hx_er := (Finset.mem_filter.mp hx).1
          have hx_ng := (Finset.mem_filter.mp hx).2
          have hx_pts : x ∈ piece.pts := by
            rw [piece.htriple_eq hnl, Finset.mem_biUnion]
            exact ⟨l, hl, hx_er⟩
          obtain ⟨C, hC, hCx⟩ := piece.hcomps_pts hnl x hx_pts
          rcases hcomps2 C hC with rfl | rfl
          · exact absurd ((hC0_ss x).mp hCx) hx_ng
          · exact hCx
        have hx1_l : incident x1 l := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hx1).1).2).2
        have hx2_l : incident x2 l := (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hx2).1).2).2
        have hll1 : l = l1 := line_eq_of_two_inc hne hx1_l (hmem_l1 x1 hx1) hx2_l (hmem_l1 x2 hx2)
        exact hp0_nl1 (hll1 ▸ piece.htriple_p hnl l hl)
      have hsum := Finset.card_filter_add_card_filter_not (s := (linePoints P l).erase p0) (p := fun x => γ.mem x)
      omega
    -- Now compute piece.pts filtered by γ and ¬ γ using disjoint biUnion
    have hbi_on : piece.pts.filter (fun x => γ.mem x) =
        piece.tripleLines.biUnion (fun l => ((linePoints P l).erase p0).filter (fun x => γ.mem x)) := by
      rw [piece.htriple_eq hnl]; ext x; simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨l, hl, hx⟩, hγ⟩; exact ⟨l, hl, hx, hγ⟩
      · rintro ⟨l, hl, hx, hγ⟩; exact ⟨⟨l, hl, hx⟩, hγ⟩
    have hbi_off : piece.pts.filter (fun x => ¬ γ.mem x) =
        piece.tripleLines.biUnion (fun l => ((linePoints P l).erase p0).filter (fun x => ¬ γ.mem x)) := by
      rw [piece.htriple_eq hnl]; ext x; simp only [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨l, hl, hx⟩, hγ⟩; exact ⟨l, hl, hx, hγ⟩
      · rintro ⟨l, hl, hx, hγ⟩; exact ⟨⟨l, hl, hx⟩, hγ⟩
    have hdisj_on : Set.PairwiseDisjoint (piece.tripleLines : Set RP2)
        (fun l => ((linePoints P l).erase p0).filter (fun x => γ.mem x)) :=
      fun l1 hl1 l2 hl2 hne =>
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hdisj hl1 hl2 hne)
    have hdisj_off : Set.PairwiseDisjoint (piece.tripleLines : Set RP2)
        (fun l => ((linePoints P l).erase p0).filter (fun x => ¬ γ.mem x)) :=
      fun l1 hl1 l2 hl2 hne =>
        Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hdisj hl1 hl2 hne)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hbi_on, Finset.card_biUnion hdisj_on]
      calc ∑ l ∈ piece.tripleLines, (((linePoints P l).erase p0).filter (fun x => γ.mem x)).card
          = ∑ _l ∈ piece.tripleLines, 1 := Finset.sum_congr rfl fun l hl => (hline_split l hl).1
        _ = piece.tripleLines.card := by simp
    · rw [hbi_off, Finset.card_biUnion hdisj_off]
      calc ∑ l ∈ piece.tripleLines, (((linePoints P l).erase p0).filter (fun x => ¬ γ.mem x)).card
          = ∑ _l ∈ piece.tripleLines, 1 := Finset.sum_congr rfl fun l hl => (hline_split l hl).2
        _ = piece.tripleLines.card := by simp
    · intro l hl
      have heq : (linePoints P l).filter (fun x => ¬ γ.mem x) =
          ((linePoints P l).erase p0).filter (fun x => ¬ γ.mem x) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hx, hng⟩
          refine ⟨⟨?_, hx⟩, hng⟩
          rintro rfl; exact hng hp0_γ
        · rintro ⟨⟨_, hx⟩, hng⟩; exact ⟨hx, hng⟩
      rw [heq]; exact (hline_split l hl).2
    · intro q hq hng
      obtain ⟨C, hC, hCq⟩ := piece.hcomps_pts hnl q hq
      rcases hcomps2 C hC with rfl | rfl
      · exact absurd ((hC0_ss q).mp hCq) hng
      · obtain ⟨c, hc, hss⟩ := hall (IrredComp.line l1) hl1_mem
        have hcard_l1 : 7 ≤ (P.filter (fun x => (IrredComp.line l1).mem x)).card :=
          le_trans hL7 (piece.hcomps_size hnl (IrredComp.line l1) hl1_mem)
        have hc_deg : c.deg = 1 := by
          rw [← deg_eq_of_sameSet_of_card_ge_seven hss hcard_l1 (fun x hx => (Finset.mem_filter.mp hx).2)]
          rfl
        cases c with
        | line l2 => exact ⟨l2, hc, (hss q).mp hCq⟩
        | conic _ _ => simp [IrredComp.deg] at hc_deg
        | cubic _ _ => simp [IrredComp.deg] at hc_deg

set_option maxHeartbeats 800000 in
/-- Core of Proposition 5.3 with abstract Nat parameters (avoids unfolding large exponents). -/
private theorem intermediate_structure_core
    (P : Finset RP2) (K M L B T : ℕ)
    (hord : (ordinaryLines P).card ≤ K * P.card)
    (hL_ge30 : 30 ≤ L) (hL_ge10M : 10 * M ≤ L)
    (hT_def : T = 10 * (M + 1) * (B + 1) + 20 * M ^ 2 + 100)
    (cs0 : List IrredComp) (hcs0_len : cs0.length ≤ M) (hcs0_cov : ∀ p ∈ P, ∃ c ∈ cs0, c.mem p)
    (parts : ∀ p : ↥P, List (PartitionPiece P p.1 L))
    (hparts_all : ∀ p : ↥P,
      (∀ q ∈ P.erase p.1, ∃ piece ∈ parts p, q ∈ piece.pts) ∧
      (parts p).Pairwise (fun A B => Disjoint A.pts B.pts))
    (hparts_sum_B : ∑ p : ↥P, (parts p).length ≤ B * P.card) :
    (∃ (F : CubicForm), IsIrredCubic F ∧
      (P.filter (fun p => ¬ vanishesCubic F p)).card ≤ 20 * M * B) ∨
    (∃ (Q : QuadForm), IsIrredQuad Q ∧
      ∃ (ls : List RP2), ls.length ≤ M + 10 * B ∧
        (∀ p ∈ P, ¬ vanishesQuad Q p → ∃ l ∈ ls, incident p l) ∧
        (P.filter (fun p => vanishesQuad Q p)).card ≤
          (P.filter (fun p => ¬ vanishesQuad Q p)).card + 30 * M * B + 1 ∧
        (P.filter (fun p => ¬ vanishesQuad Q p)).card ≤
          (P.filter (fun p => vanishesQuad Q p)).card + 30 * M * B + 1 ∧
        (ordinaryLines (P.filter (fun p => ¬ vanishesQuad Q p))).card ≤
          (K + 9 * M ^ 2 + B) * P.card) ∨
    (∃ (ls : List RP2), ls.length ≤ M ∧
      (P.filter (fun p => ∀ l ∈ ls, ¬ incident p l)).card ≤
        9 * M ^ 2 + M * T) := by
  let cs := dedupComps cs0
  have hcs_len : cs.length ≤ M := (dedupComps_length_le cs0).trans hcs0_len
  have hcs_cov : ∀ p ∈ P, ∃ c ∈ cs, c.mem p := fun p hp => (dedupComps_mem_iff cs0 p).mpr (hcs0_cov p hp)
  have hL_gt_9cs : 9 * cs.length < L := by omega
  -- Step 2: Bad points (on >= 2 distinct components of cs)
  let Bad := P.filter (fun p => ∃ c1 ∈ cs, ∃ c2 ∈ cs, ¬ c1.SameSet c2 ∧ c1.mem p ∧ c2.mem p)
  have hBad_card : Bad.card ≤ 9 * M ^ 2 := by
    calc Bad.card ≤ 9 * cs.length ^ 2 := bad_points_card_le P cs
      _ ≤ 9 * M ^ 2 := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_left hcs_len 2)
  -- For each γ ∈ cs, P' γ = points on γ and no non-SameSet component in cs
  let P' : IrredComp → Finset RP2 := fun γ =>
    P.filter (fun p => γ.mem p ∧ ∀ c ∈ cs, c.mem p → c.SameSet γ)
  have hP'_sub_γ : ∀ γ, P' γ ⊆ P.filter (fun p => γ.mem p) :=
    fun γ p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2.1⟩
  have hγ_sub_P'_Bad : ∀ γ ∈ cs, P.filter (fun p => γ.mem p) ⊆ P' γ ∪ Bad := by
    intro γ hγ p hp
    simp only [Finset.mem_filter] at hp
    by_cases huniq : ∀ c ∈ cs, c.mem p → c.SameSet γ
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp.1, hp.2, huniq⟩)
    · push Not at huniq
      obtain ⟨c, hc, hcp, hne⟩ := huniq
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp.1, c, hc, γ, hγ, hne, hcp, hp.2⟩)
  have hγ_card_le : ∀ γ ∈ cs, (P.filter (fun p => γ.mem p)).card ≤ (P' γ).card + 9 * M ^ 2 := by
    intro γ hγ
    calc (P.filter (fun p => γ.mem p)).card
        ≤ (P' γ ∪ Bad).card := Finset.card_le_card (hγ_sub_P'_Bad γ hγ)
      _ ≤ (P' γ).card + Bad.card := Finset.card_union_le _ _
      _ ≤ (P' γ).card + 9 * M ^ 2 := by omega
  have hparts_cov : ∀ p : ↥P, ∀ q ∈ P.erase p.1, ∃ piece ∈ parts p, q ∈ piece.pts := fun p => (hparts_all p).1
  have hparts_disj : ∀ (p : ↥P) (i j : Fin (parts p).length), i ≠ j →
      Disjoint ((parts p)[i]).pts ((parts p)[j]).pts := by
    intro p i j hij
    have hpw := List.pairwise_iff_getElem.mp (hparts_all p).2
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hpw i.1 j.1 i.2 j.2 hlt
    · exact (hpw j.1 i.1 j.2 i.2 hgt).symm
  -- Pigeonhole helper: for any nonempty S ⊆ P, there is p0 ∈ S with (parts p0).length * S.card ≤ B * P.card
  have hpigeon : ∀ S : Finset RP2, S ⊆ P → S.Nonempty →
      ∃ p0 : ↥P, p0.1 ∈ S ∧ (parts p0).length * S.card ≤ B * P.card := by
    intro S hSP hSne
    let Ssub : Finset ↥P := Finset.univ.filter (fun p : ↥P => p.1 ∈ S)
    have hSsub_card : Ssub.card = S.card := by
      refine Finset.card_bij (fun p _ => p.1) (fun p hp => (Finset.mem_filter.mp hp).2)
        (fun a _ b _ h => Subtype.ext h) (fun x hx => ⟨⟨x, hSP hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
    have hSsub_ne : Ssub.Nonempty := by
      rw [← Finset.card_pos, hSsub_card]; exact Finset.card_pos.mpr hSne
    obtain ⟨p0, hp0_mem, hp0_min⟩ := Finset.exists_min_image Ssub (fun p => (parts p).length) hSsub_ne
    refine ⟨p0, (Finset.mem_filter.mp hp0_mem).2, ?_⟩
    calc (parts p0).length * S.card
        = Ssub.card * (parts p0).length := by rw [hSsub_card, Nat.mul_comm]
      _ = ∑ _p ∈ Ssub, (parts p0).length := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ p ∈ Ssub, (parts p).length := Finset.sum_le_sum fun p hp => hp0_min p hp
      _ ≤ ∑ p : ↥P, (parts p).length := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ B * P.card := hparts_sum_B
  -- Case split on whether there is a cubic or conic in cs with |P' γ| >= T
  by_cases hcubic : ∃ γ ∈ cs, γ.deg = 3 ∧ T ≤ (P' γ).card
  · -- CASE (i): Irreducible cubic
    left
    obtain ⟨γ, hγ_mem, hγ_deg, hγ_T⟩ := hcubic
    have hP'_ne : (P' γ).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p0, hp0_in, hp0_bound⟩ := hpigeon (P' γ) (Finset.filter_subset _ _) hP'_ne
    have hp0_γ : γ.mem p0.1 := (Finset.mem_filter.mp hp0_in).2.1
    have hp0_uniq : ∀ c ∈ cs, c.mem p0.1 → c.SameSet γ := (Finset.mem_filter.mp hp0_in).2.2
    have hγ_card7 : 7 ≤ (P.filter (fun x => γ.mem x)).card :=
      le_trans (by omega) (Finset.card_le_card (hP'_sub_γ γ))
    -- Every point of P off γ lies in a line piece of parts p0
    have hoff_sub : P.filter (fun x => ¬ γ.mem x) ⊆
        ((parts p0).filter (fun pc => pc.isLine)).toFinset.biUnion (fun pc => pc.pts) := by
      intro x hx
      simp only [Finset.mem_filter] at hx
      have hne : x ≠ p0.1 := fun h => hx.2 (h ▸ hp0_γ)
      obtain ⟨pc, hpc_mem, hx_pc⟩ := hparts_cov p0 x (Finset.mem_erase.mpr ⟨hne, hx.1⟩)
      rw [Finset.mem_biUnion]
      refine ⟨pc, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hpc_mem, ?_⟩), hx_pc⟩
      by_contra hnl
      have hnl' : pc.isLine = false := by cases h : pc.isLine <;> simp_all
      exact hx.2 (nonline_piece_subset_cubic hcs_cov hL_gt_9cs (by omega) hγ_deg hp0_uniq hnl' x hx_pc)
    have hoff_card : (P.filter (fun x => ¬ γ.mem x)).card ≤ 3 * M * (parts p0).length := by
      calc (P.filter (fun x => ¬ γ.mem x)).card
          ≤ (((parts p0).filter (fun pc => pc.isLine)).toFinset.biUnion (fun pc => pc.pts)).card :=
            Finset.card_le_card hoff_sub
        _ ≤ ∑ pc ∈ ((parts p0).filter (fun pc => pc.isLine)).toFinset, pc.pts.card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _pc ∈ ((parts p0).filter (fun pc => pc.isLine)).toFinset, (3 * M) := by
            refine Finset.sum_le_sum fun pc hpc => ?_
            have hfl : pc.isLine = true := (List.mem_filter.mp (List.mem_toFinset.mp hpc)).2
            have hsub_l : pc.pts ⊆ P.filter (fun q => incident q pc.line) :=
              fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (pc.hsub hq), pc.hline_pts hfl q hq⟩
            calc pc.pts.card ≤ (P.filter (fun q => incident q pc.line)).card := Finset.card_le_card hsub_l
              _ ≤ 3 * cs.length :=
                line_through_unique_high_deg_card_le hcs_cov (by omega) hγ_card7 hp0_γ hp0_uniq pc.line (pc.hline_p hfl)
              _ ≤ 3 * M := Nat.mul_le_mul_left 3 hcs_len
        _ = ((parts p0).filter (fun pc => pc.isLine)).toFinset.card * (3 * M) := by
            rw [Finset.sum_const, smul_eq_mul]
        _ ≤ (parts p0).length * (3 * M) := by
            refine Nat.mul_le_mul_right _ ?_
            exact (List.toFinset_card_le _).trans (List.length_filter_le _ _)
        _ = 3 * M * (parts p0).length := Nat.mul_comm _ _
    -- Bootstrap: P.card = |P ∩ γ| + |P \ γ| <= |P' γ| + 9*M^2 + 3*M*c
    have hP_split := Finset.card_filter_add_card_filter_not (s := P) (p := fun x => γ.mem x)
    have hγ_le := hγ_card_le γ hγ_mem
    have hn0_ge : P.card ≤ 4 * (P' γ).card := by
      have hmul : P.card * (P' γ).card ≤ ((P' γ).card + 9 * M ^ 2) * (P' γ).card + 3 * M * B * P.card := by
        calc P.card * (P' γ).card
            = ((P.filter (fun x => γ.mem x)).card + (P.filter (fun x => ¬ γ.mem x)).card) * (P' γ).card := by
              rw [hP_split]
          _ ≤ ((P' γ).card + 9 * M ^ 2 + 3 * M * (parts p0).length) * (P' γ).card := by
              refine Nat.mul_le_mul_right _ (by omega)
          _ = ((P' γ).card + 9 * M ^ 2) * (P' γ).card + 3 * M * ((parts p0).length * (P' γ).card) := by ring
          _ ≤ ((P' γ).card + 9 * M ^ 2) * (P' γ).card + 3 * M * (B * P.card) := by
              exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hp0_bound) _
          _ = ((P' γ).card + 9 * M ^ 2) * (P' γ).card + 3 * M * B * P.card := by ring
      have h3MB : 2 * (3 * M * B) ≤ (P' γ).card := by nlinarith only [hT_def, hγ_T]
      have h9M2 : 9 * M ^ 2 ≤ (P' γ).card := by nlinarith only [hT_def, hγ_T]
      have hstep : P.card * (P' γ).card ≤ 4 * (P' γ).card * (P' γ).card := by
        nlinarith only [hmul, h3MB, h9M2]
      exact Nat.le_of_mul_le_mul_right hstep (by omega)
    have hc_le : (parts p0).length ≤ 4 * B := by
      have hmul : (parts p0).length * (P' γ).card ≤ 4 * B * (P' γ).card := by
        calc (parts p0).length * (P' γ).card ≤ B * P.card := hp0_bound
          _ ≤ B * (4 * (P' γ).card) := Nat.mul_le_mul_left B hn0_ge
          _ = 4 * B * (P' γ).card := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by omega)
    have hoff_final : (P.filter (fun x => ¬ γ.mem x)).card ≤ 20 * M * B := by
      calc (P.filter (fun x => ¬ γ.mem x)).card ≤ 3 * M * (parts p0).length := hoff_card
        _ ≤ 3 * M * (4 * B) := Nat.mul_le_mul_left _ hc_le
        _ ≤ 20 * M * B := by nlinarith only []
    cases γ with
    | line _ => simp [IrredComp.deg] at hγ_deg
    | conic _ _ => simp [IrredComp.deg] at hγ_deg
    | cubic F hF => exact ⟨F, hF, hoff_final⟩
  · by_cases hconic : ∃ γ ∈ cs, γ.deg = 2 ∧ T ≤ (P' γ).card
    · -- CASE (ii): Irreducible conic + lines
      right; left
      obtain ⟨γ, hγ_mem, hγ_deg, hγ_T⟩ := hconic
      have hP'_ne : (P' γ).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨p0, hp0_in, hp0_bound⟩ := hpigeon (P' γ) (Finset.filter_subset _ _) hP'_ne
      have hp0_γ : γ.mem p0.1 := (Finset.mem_filter.mp hp0_in).2.1
      have hp0_uniq : ∀ c ∈ cs, c.mem p0.1 → c.SameSet γ := (Finset.mem_filter.mp hp0_in).2.2
      have hγ_card7 : 7 ≤ (P.filter (fun x => γ.mem x)).card :=
        le_trans (by omega) (Finset.card_le_card (hP'_sub_γ γ))
      -- Bound total size of all line pieces of parts p0
      let linePcs := (parts p0).filter (fun pc => pc.isLine)
      let nonLinePcs := (parts p0).filter (fun pc => !pc.isLine)
      have hline_union_card : (linePcs.toFinset.biUnion (fun pc => pc.pts)).card ≤ 3 * M * (parts p0).length := by
        calc (linePcs.toFinset.biUnion (fun pc => pc.pts)).card
            ≤ ∑ pc ∈ linePcs.toFinset, pc.pts.card := Finset.card_biUnion_le
          _ ≤ ∑ _pc ∈ linePcs.toFinset, (3 * M) := by
              refine Finset.sum_le_sum fun pc hpc => ?_
              have hfl : pc.isLine = true := (List.mem_filter.mp (List.mem_toFinset.mp hpc)).2
              have hsub_l : pc.pts ⊆ P.filter (fun q => incident q pc.line) :=
                fun q hq => Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (pc.hsub hq), pc.hline_pts hfl q hq⟩
              calc pc.pts.card ≤ (P.filter (fun q => incident q pc.line)).card := Finset.card_le_card hsub_l
                _ ≤ 3 * cs.length :=
                  line_through_unique_high_deg_card_le hcs_cov (by omega) hγ_card7 hp0_γ hp0_uniq pc.line (pc.hline_p hfl)
                _ ≤ 3 * M := Nat.mul_le_mul_left 3 hcs_len
          _ = linePcs.toFinset.card * (3 * M) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (parts p0).length * (3 * M) := Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (List.length_filter_le _ _))
          _ = 3 * M * (parts p0).length := Nat.mul_comm _ _
      -- Sum on non-line pieces: |pts ∩ γ| = |pts \ γ| for every non-line piece
      have hdisj_idx : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (parts p0).length))
          (fun (i : Fin (parts p0).length) => ((parts p0)[i]).pts) := fun i _ j _ hij => hparts_disj p0 i j hij
      let nlIdx := (Finset.univ : Finset (Fin (parts p0).length)).filter (fun i => ((parts p0)[i]).isLine = false)
      let S_on := ∑ i ∈ nlIdx, (((parts p0)[i]).pts.filter (fun x => γ.mem x)).card
      let S_off := ∑ i ∈ nlIdx, (((parts p0)[i]).pts.filter (fun x => ¬ γ.mem x)).card
      have hS_eq : S_on = S_off := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hnl : ((parts p0)[i]).isLine = false := (Finset.mem_filter.mp hi).2
        have hbal := nonline_piece_conic_balance hcs_cov hL_gt_9cs (by omega) hγ_deg p0.2 hp0_γ hp0_uniq hnl
        rw [hbal.1, hbal.2.1]
      have hS_on_le : S_on ≤ (P.filter (fun x => γ.mem x)).card := by
        have hdisj_on : Set.PairwiseDisjoint (nlIdx : Set (Fin (parts p0).length))
            (fun i => ((parts p0)[i]).pts.filter (fun x => γ.mem x)) := fun i _ j _ hij =>
          Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hdisj_idx (Finset.mem_univ i) (Finset.mem_univ j) hij)
        dsimp only [S_on]; rw [← Finset.card_biUnion hdisj_on]
        refine Finset.card_le_card fun x hx => ?_
        rw [Finset.mem_biUnion] at hx
        obtain ⟨i, _, hx'⟩ := hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (((parts p0)[i]).hsub (Finset.mem_filter.mp hx').1), (Finset.mem_filter.mp hx').2⟩
      have hS_off_le : S_off ≤ (P.filter (fun x => ¬ γ.mem x)).card := by
        have hdisj_off : Set.PairwiseDisjoint (nlIdx : Set (Fin (parts p0).length))
            (fun i => ((parts p0)[i]).pts.filter (fun x => ¬ γ.mem x)) := fun i _ j _ hij =>
          Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hdisj_idx (Finset.mem_univ i) (Finset.mem_univ j) hij)
        dsimp only [S_off]; rw [← Finset.card_biUnion hdisj_off]
        refine Finset.card_le_card fun x hx => ?_
        rw [Finset.mem_biUnion] at hx
        obtain ⟨i, _, hx'⟩ := hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase (((parts p0)[i]).hsub (Finset.mem_filter.mp hx').1), (Finset.mem_filter.mp hx').2⟩
      have hon_le : (P.filter (fun x => γ.mem x)).card ≤ 1 + S_on + 3 * M * (parts p0).length := by
        have hsub : P.filter (fun x => γ.mem x) ⊆
            insert p0.1 (nlIdx.biUnion (fun i => ((parts p0)[i]).pts.filter (fun x => γ.mem x)) ∪
              linePcs.toFinset.biUnion (fun pc => pc.pts)) := by
          intro x hx
          simp only [Finset.mem_filter] at hx
          by_cases hxp : x = p0.1
          · exact Finset.mem_insert.mpr (Or.inl hxp)
          · apply Finset.mem_insert_of_mem
            obtain ⟨pc, hpc, hxpc⟩ := hparts_cov p0 x (Finset.mem_erase.mpr ⟨hxp, hx.1⟩)
            by_cases hfl : pc.isLine = true
            · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨pc, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hpc, hfl⟩), hxpc⟩)
            · have hnl : pc.isLine = false := by cases h : pc.isLine <;> simp_all
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpc
              exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnl⟩,
                Finset.mem_filter.mpr ⟨hxpc, hx.2⟩⟩)
        calc (P.filter (fun x => γ.mem x)).card
            ≤ (insert p0.1 (nlIdx.biUnion (fun i => ((parts p0)[i]).pts.filter (fun x => γ.mem x)) ∪
                linePcs.toFinset.biUnion (fun pc => pc.pts))).card := Finset.card_le_card hsub
          _ ≤ 1 + (nlIdx.biUnion (fun i => ((parts p0)[i]).pts.filter (fun x => γ.mem x)) ∪
                linePcs.toFinset.biUnion (fun pc => pc.pts)).card := by
              have := Finset.card_insert_le p0.1 (nlIdx.biUnion (fun i => ((parts p0)[i]).pts.filter (fun x => γ.mem x)) ∪
                linePcs.toFinset.biUnion (fun pc => pc.pts))
              omega
          _ ≤ 1 + ((nlIdx.biUnion (fun i => ((parts p0)[i]).pts.filter (fun x => γ.mem x))).card +
                (linePcs.toFinset.biUnion (fun pc => pc.pts)).card) := Nat.add_le_add_left (Finset.card_union_le _ _) 1
          _ ≤ 1 + (S_on + 3 * M * (parts p0).length) := by
              exact Nat.add_le_add_left (Nat.add_le_add Finset.card_biUnion_le hline_union_card) 1
          _ = 1 + S_on + 3 * M * (parts p0).length := by omega
      have hoff_le : (P.filter (fun x => ¬ γ.mem x)).card ≤ S_off + 3 * M * (parts p0).length := by
        have hsub : P.filter (fun x => ¬ γ.mem x) ⊆
            nlIdx.biUnion (fun i => ((parts p0)[i]).pts.filter (fun x => ¬ γ.mem x)) ∪
              linePcs.toFinset.biUnion (fun pc => pc.pts) := by
          intro x hx
          simp only [Finset.mem_filter] at hx
          have hxp : x ≠ p0.1 := fun h => hx.2 (h ▸ hp0_γ)
          obtain ⟨pc, hpc, hxpc⟩ := hparts_cov p0 x (Finset.mem_erase.mpr ⟨hxp, hx.1⟩)
          by_cases hfl : pc.isLine = true
          · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨pc, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hpc, hfl⟩), hxpc⟩)
          · have hnl : pc.isLine = false := by cases h : pc.isLine <;> simp_all
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hpc
            exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨⟨i, hi⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnl⟩,
              Finset.mem_filter.mpr ⟨hxpc, hx.2⟩⟩)
        calc (P.filter (fun x => ¬ γ.mem x)).card
            ≤ (nlIdx.biUnion (fun i => ((parts p0)[i]).pts.filter (fun x => ¬ γ.mem x)) ∪
                linePcs.toFinset.biUnion (fun pc => pc.pts)).card := Finset.card_le_card hsub
          _ ≤ (nlIdx.biUnion (fun i => ((parts p0)[i]).pts.filter (fun x => ¬ γ.mem x))).card +
                (linePcs.toFinset.biUnion (fun pc => pc.pts)).card := Finset.card_union_le _ _
          _ ≤ S_off + 3 * M * (parts p0).length := Nat.add_le_add Finset.card_biUnion_le hline_union_card
      -- Bootstrap P.card <= 8 * (P' γ).card
      have hP_split := Finset.card_filter_add_card_filter_not (s := P) (p := fun x => γ.mem x)
      have hγ_le := hγ_card_le γ hγ_mem
      have hn0_ge : P.card ≤ 8 * (P' γ).card := by
        have hmul : P.card * (P' γ).card ≤ 2 * ((P' γ).card + 9 * M ^ 2) * (P' γ).card + 3 * M * B * P.card := by
          calc P.card * (P' γ).card
              = ((P.filter (fun x => γ.mem x)).card + (P.filter (fun x => ¬ γ.mem x)).card) * (P' γ).card := by
                rw [hP_split]
            _ ≤ (2 * ((P' γ).card + 9 * M ^ 2) + 3 * M * (parts p0).length) * (P' γ).card := by
                refine Nat.mul_le_mul_right _ (by omega)
            _ = 2 * ((P' γ).card + 9 * M ^ 2) * (P' γ).card + 3 * M * ((parts p0).length * (P' γ).card) := by ring
            _ ≤ 2 * ((P' γ).card + 9 * M ^ 2) * (P' γ).card + 3 * M * (B * P.card) :=
                Nat.add_le_add_left (Nat.mul_le_mul_left _ hp0_bound) _
            _ = 2 * ((P' γ).card + 9 * M ^ 2) * (P' γ).card + 3 * M * B * P.card := by ring
        have h3MB : 2 * (3 * M * B) ≤ (P' γ).card := by nlinarith only [hT_def, hγ_T]
        have h9M2 : 9 * M ^ 2 ≤ (P' γ).card := by nlinarith only [hT_def, hγ_T]
        have hstep : P.card * (P' γ).card ≤ 8 * (P' γ).card * (P' γ).card := by
          nlinarith only [hmul, h3MB, h9M2]
        exact Nat.le_of_mul_le_mul_right hstep (by omega)
      have hc_le : (parts p0).length ≤ 8 * B := by
        have hmul : (parts p0).length * (P' γ).card ≤ 8 * B * (P' γ).card := by
          calc (parts p0).length * (P' γ).card ≤ B * P.card := hp0_bound
            _ ≤ B * (8 * (P' γ).card) := Nat.mul_le_mul_left B hn0_ge
            _ = 8 * B * (P' γ).card := by ring
        exact Nat.le_of_mul_le_mul_right hmul (by omega)
      have h3Mc : 3 * M * (parts p0).length ≤ 30 * M * B := by
        calc 3 * M * (parts p0).length ≤ 3 * M * (8 * B) := Nat.mul_le_mul_left _ hc_le
          _ ≤ 30 * M * B := by nlinarith only []
      -- Build the covering lines for P \ γ
      let ls : List RP2 :=
        cs.filterMap (fun c => match c with | IrredComp.line l => some l | _ => none) ++
        linePcs.map (fun pc => pc.line)
      have hls_len : ls.length ≤ M + 10 * B := by
        rw [List.length_append, List.length_map]
        have h1 : (cs.filterMap (fun c => match c with | IrredComp.line l => some l | _ => none)).length ≤ M :=
          (List.length_filterMap_le _ _).trans hcs_len
        have h2 : linePcs.length ≤ (parts p0).length := List.length_filter_le _ _
        omega
      have hls_cov : ∀ p ∈ P, ¬ γ.mem p → ∃ l ∈ ls, incident p l := by
        intro p hpP hpng
        have hne : p ≠ p0.1 := fun h => hpng (h ▸ hp0_γ)
        obtain ⟨pc, hpc, hppc⟩ := hparts_cov p0 p (Finset.mem_erase.mpr ⟨hne, hpP⟩)
        by_cases hfl : pc.isLine = true
        · refine ⟨pc.line, List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hpc, hfl⟩)), pc.hline_pts hfl p hppc⟩
        · have hnl : pc.isLine = false := by cases h : pc.isLine <;> simp_all
          have hbal := nonline_piece_conic_balance hcs_cov hL_gt_9cs (by omega) hγ_deg p0.2 hp0_γ hp0_uniq hnl
          obtain ⟨l, hl_cs, hpl⟩ := hbal.2.2.2 p hppc hpng
          exact ⟨l, List.mem_append_left _ (List.mem_filterMap.mpr ⟨IrredComp.line l, hl_cs, rfl⟩), hpl⟩
      -- Bound ordinaryLines (P \ γ)
      let Poff := P.filter (fun x => ¬ γ.mem x)
      have hord_off : (ordinaryLines Poff).card ≤ (K + 9 * M ^ 2 + B) * P.card := by
        let S1 := ordinaryLines P
        let S2 := (Bad ×ˢ P).image (fun pq => join pq.1 pq.2)
        let S3 := (Finset.univ : Finset ↥P).biUnion (fun p => ((parts p).map (fun pc => pc.line)).toFinset)
        have hsub : ordinaryLines Poff ⊆ S1 ∪ S2 ∪ S3 := by
          intro l hl
          simp only [ordinaryLines, Finset.mem_filter] at hl
          obtain ⟨hl_all, hl_card2⟩ := hl
          have htwo : ∃ q1 ∈ linePoints Poff l, ∃ q2 ∈ linePoints Poff l, q1 ≠ q2 :=
            Finset.one_lt_card.mp (by omega)
          obtain ⟨q1, hq1, q2, hq2, hq12⟩ := htwo
          have hq1P : q1 ∈ P := (Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).1
          have hq1_ng : ¬ γ.mem q1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq1).1).2
          have hq1_l : incident q1 l := (Finset.mem_filter.mp hq1).2
          have hq2P : q2 ∈ P := (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).1
          have hq2_ng : ¬ γ.mem q2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hq2).1).2
          have hq2_l : incident q2 l := (Finset.mem_filter.mp hq2).2
          by_cases hhit : ∃ p' ∈ P, γ.mem p' ∧ incident p' l
          · obtain ⟨p', hp'P, hp'γ, hp'l⟩ := hhit
            by_cases hbad : p' ∈ Bad
            · apply Finset.mem_union_left
              apply Finset.mem_union_right
              rw [Finset.mem_image]
              refine ⟨(p', q1), Finset.mem_product.mpr ⟨hbad, hq1P⟩, ?_⟩
              have hne : p' ≠ q1 := fun h => hq1_ng (h ▸ hp'γ)
              exact line_eq_of_two_inc hne (incident_join_left hne) hp'l (incident_join_right hne) hq1_l
            · apply Finset.mem_union_right
              have hp'_uniq : ∀ c ∈ cs, c.mem p' → c.SameSet γ := by
                intro c hc hcp'
                by_contra hne
                exact hbad (Finset.mem_filter.mpr ⟨hp'P, c, hc, γ, hγ_mem, hne, hcp', hp'γ⟩)
              let p's : ↥P := ⟨p', hp'P⟩
              have hne1 : q1 ≠ p' := fun h => hq1_ng (h ▸ hp'γ)
              obtain ⟨pc, hpc_mem, hq1_pc⟩ := hparts_cov p's q1 (Finset.mem_erase.mpr ⟨hne1, hq1P⟩)
              by_cases hfl : pc.isLine = true
              · have hl_eq : pc.line = l :=
                  line_eq_of_two_inc hne1 (pc.hline_pts hfl q1 hq1_pc) hq1_l (pc.hline_p hfl) hp'l
                rw [Finset.mem_biUnion]
                exact ⟨p's, Finset.mem_univ _, List.mem_toFinset.mpr (hl_eq ▸ List.mem_map_of_mem hpc_mem)⟩
              · exfalso
                have hnl : pc.isLine = false := by cases h : pc.isLine <;> simp_all
                have hbal := nonline_piece_conic_balance hcs_cov hL_gt_9cs (by omega) hγ_deg hp'P hp'γ hp'_uniq hnl
                rw [pc.htriple_eq hnl, Finset.mem_biUnion] at hq1_pc
                obtain ⟨l', hl'_mem, hq1_l'⟩ := hq1_pc
                have hq1_inc_l' : incident q1 l' := (Finset.mem_filter.mp (Finset.mem_erase.mp hq1_l').2).2
                have hl'_eq : l' = l := line_eq_of_two_inc hne1 hq1_inc_l' hq1_l (pc.htriple_p hnl l' hl'_mem) hp'l
                have hcard1 := hbal.2.2.1 l' hl'_mem
                rw [hl'_eq] at hcard1
                have hsub2 : ({q1, q2} : Finset RP2) ⊆ (linePoints P l).filter (fun x => ¬ γ.mem x) := by
                  intro x hx
                  rcases Finset.mem_insert.mp hx with rfl | hx2
                  · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hq1P, hq1_l⟩, hq1_ng⟩
                  · rw [Finset.mem_singleton] at hx2; subst hx2
                    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hq2P, hq2_l⟩, hq2_ng⟩
                have hge2 := Finset.card_le_card hsub2
                rw [Finset.card_pair hq12] at hge2
                omega
          · -- No point of P ∩ γ lies on l, so linePoints P l = linePoints Poff l
            apply Finset.mem_union_left; apply Finset.mem_union_left
            have hlp_eq : linePoints P l = linePoints Poff l := by
              ext x; simp only [linePoints, Poff, Finset.mem_filter]
              constructor
              · rintro ⟨hxP, hxl⟩
                refine ⟨⟨hxP, ?_⟩, hxl⟩
                intro hxγ; exact hhit ⟨x, hxP, hxγ, hxl⟩
              · rintro ⟨⟨hxP, _⟩, hxl⟩; exact ⟨hxP, hxl⟩
            have hl_in_all : l ∈ linesOf P := by
              rw [linesOf, Finset.mem_image]
              refine ⟨(q1, q2), Finset.mem_offDiag.mpr ⟨hq1P, hq2P, hq12⟩, ?_⟩
              exact line_eq_of_two_inc hq12 (incident_join_left hq12) hq1_l (incident_join_right hq12) hq2_l
            exact Finset.mem_filter.mpr ⟨hl_in_all, by rw [hlp_eq]; exact hl_card2⟩
        have hS1 : S1.card ≤ K * P.card := hord
        have hS2 : S2.card ≤ 9 * M ^ 2 * P.card := by
          calc S2.card ≤ (Bad ×ˢ P).card := Finset.card_image_le
            _ = Bad.card * P.card := Finset.card_product _ _
            _ ≤ 9 * M ^ 2 * P.card := Nat.mul_le_mul_right _ hBad_card
        have hS3 : S3.card ≤ B * P.card := by
          calc S3.card ≤ ∑ p : ↥P, ((parts p).map (fun pc => pc.line)).toFinset.card := Finset.card_biUnion_le
            _ ≤ ∑ p : ↥P, (parts p).length := Finset.sum_le_sum fun p _ => (List.toFinset_card_le _).trans (by rw [List.length_map])
            _ ≤ B * P.card := hparts_sum_B
        calc (ordinaryLines Poff).card
            ≤ (S1 ∪ S2 ∪ S3).card := Finset.card_le_card hsub
          _ ≤ (S1 ∪ S2).card + S3.card := Finset.card_union_le _ _
          _ ≤ S1.card + S2.card + S3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ ≤ K * P.card + 9 * M ^ 2 * P.card + B * P.card := Nat.add_le_add (Nat.add_le_add hS1 hS2) hS3
          _ = (K + 9 * M ^ 2 + B) * P.card := by ring
      cases γ with
      | line _ => simp [IrredComp.deg] at hγ_deg
      | cubic _ _ => simp [IrredComp.deg] at hγ_deg
      | conic Q hQ =>
        refine ⟨Q, hQ, ls, hls_len, hls_cov, ?_, ?_, hord_off⟩
        · change (P.filter (fun p => (IrredComp.conic Q hQ).mem p)).card ≤
            (P.filter (fun p => ¬ (IrredComp.conic Q hQ).mem p)).card + 30 * M * B + 1
          linarith only [hon_le, hS_eq, hS_off_le, h3Mc]
        · change (P.filter (fun p => ¬ (IrredComp.conic Q hQ).mem p)).card ≤
            (P.filter (fun p => (IrredComp.conic Q hQ).mem p)).card + 30 * M * B + 1
          linarith only [hoff_le, hS_eq, hS_on_le, h3Mc]
    · -- CASE (iii): Union of lines + O_K(1) points
      right; right
      let ls : List RP2 := cs.filterMap (fun c => match c with | IrredComp.line l => some l | _ => none)
      have hls_len : ls.length ≤ M := by
        calc ls.length ≤ cs.length := List.length_filterMap_le _ _
          _ ≤ M := hcs_len
      refine ⟨ls, hls_len, ?_⟩
      -- Every point not on any line in ls is either in Bad or in P' γ for some γ ∈ cs with deg γ >= 2
      have hsub : P.filter (fun p => ∀ l ∈ ls, ¬ incident p l) ⊆
          Bad ∪ (Finset.univ : Finset (Fin cs.length)).biUnion (fun i =>
            if 2 ≤ (cs[i]).deg then P' (cs[i]) else ∅) := by
        intro p hp
        simp only [Finset.mem_filter] at hp
        by_cases hbad : p ∈ Bad
        · exact Finset.mem_union_left _ hbad
        · apply Finset.mem_union_right
          obtain ⟨c, hc, hcp⟩ := hcs_cov p hp.1
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
          have huniq : ∀ c' ∈ cs, c'.mem p → c'.SameSet (cs[i]) := by
            intro c' hc' hc'p
            by_contra hne
            exact hbad (Finset.mem_filter.mpr ⟨hp.1, c', hc', cs[i], List.getElem_mem _, hne, hc'p, hcp⟩)
          have hdeg2 : 2 ≤ (cs[i]).deg := by
            cases hci : cs[i] with
            | line l =>
              exfalso
              have hl_in : l ∈ ls := List.mem_filterMap.mpr ⟨IrredComp.line l, hci ▸ List.getElem_mem _, rfl⟩
              exact hp.2 l hl_in (by rw [hci] at hcp; exact hcp)
            | conic _ _ => simp [IrredComp.deg]
            | cubic _ _ => simp [IrredComp.deg]
          rw [Finset.mem_biUnion]
          refine ⟨⟨i, hi⟩, Finset.mem_univ _, ?_⟩
          split_ifs with h2
          · exact Finset.mem_filter.mpr ⟨hp.1, hcp, huniq⟩
          · exact absurd hdeg2 h2
      have hhigh_lt : ∀ i : Fin cs.length, 2 ≤ (cs[i]).deg → (P' (cs[i])).card ≤ T := by
        intro i hdeg2
        have hdeg_le3 : (cs[i]).deg ≤ 3 := by cases cs[i] <;> simp [IrredComp.deg]
        by_contra hgt
        push Not at hgt
        have h3or2 : (cs[i]).deg = 3 ∨ (cs[i]).deg = 2 := by omega
        rcases h3or2 with h3 | h2
        · exact hcubic ⟨cs[i], List.getElem_mem _, h3, by omega⟩
        · exact hconic ⟨cs[i], List.getElem_mem _, h2, by omega⟩
      calc (P.filter (fun p => ∀ l ∈ ls, ¬ incident p l)).card
          ≤ (Bad ∪ (Finset.univ : Finset (Fin cs.length)).biUnion (fun i =>
              if 2 ≤ (cs[i]).deg then P' (cs[i]) else ∅)).card := Finset.card_le_card hsub
        _ ≤ Bad.card + ((Finset.univ : Finset (Fin cs.length)).biUnion (fun i =>
              if 2 ≤ (cs[i]).deg then P' (cs[i]) else ∅)).card := Finset.card_union_le _ _
        _ ≤ 9 * M ^ 2 + ∑ i : Fin cs.length, (if 2 ≤ (cs[i]).deg then P' (cs[i]) else ∅).card := by
            exact Nat.add_le_add hBad_card Finset.card_biUnion_le
        _ ≤ 9 * M ^ 2 + ∑ _i : Fin cs.length, T := by
            refine Nat.add_le_add_left (Finset.sum_le_sum fun i _ => ?_) _
            split_ifs with h2
            · exact hhigh_lt i h2
            · exact Nat.zero_le _
        _ = 9 * M ^ 2 + cs.length * T := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ 9 * M ^ 2 + M * T := Nat.add_le_add_left (Nat.mul_le_mul_right T hcs_len) _


/-- Green-Tao Proposition 5.3 (Intermediate structure theorem). -/
theorem intermediate_structure_prop_5_3
    (P : Finset RP2) (hnc : ∀ l : RP2, linePoints P l ≠ P)
    (K : ℕ) (hord : (ordinaryLines P).card ≤ K * P.card)
    (hcard : prop53N0 K ≤ P.card) :
    (∃ (F : CubicForm), IsIrredCubic F ∧
      (P.filter (fun p => ¬ vanishesCubic F p)).card ≤ 20 * prop53M K * prop53B K) ∨
    (∃ (Q : QuadForm), IsIrredQuad Q ∧
      ∃ (ls : List RP2), ls.length ≤ prop53M K + 10 * prop53B K ∧
        (∀ p ∈ P, ¬ vanishesQuad Q p → ∃ l ∈ ls, incident p l) ∧
        (P.filter (fun p => vanishesQuad Q p)).card ≤
          (P.filter (fun p => ¬ vanishesQuad Q p)).card + 30 * prop53M K * prop53B K + 1 ∧
        (P.filter (fun p => ¬ vanishesQuad Q p)).card ≤
          (P.filter (fun p => vanishesQuad Q p)).card + 30 * prop53M K * prop53B K + 1 ∧
        (ordinaryLines (P.filter (fun p => ¬ vanishesQuad Q p))).card ≤
          (K + 9 * (prop53M K) ^ 2 + prop53B K) * P.card) ∨
    (∃ (ls : List RP2), ls.length ≤ prop53M K ∧
      (P.filter (fun p => ∀ l ∈ ls, ¬ incident p l)).card ≤
        9 * (prop53M K) ^ 2 + prop53M K * prop53T K) := by
  have hL_ge30 : 30 ≤ prop53L K := le_max_left 30 (10 * prop53M K)
  have hL_ge10M : 10 * prop53M K ≤ prop53L K := le_max_right 30 (10 * prop53M K)
  have hcard_1228 : 1228 ≤ P.card :=
    le_trans (Nat.le_add_left 1228 _) hcard
  have hcard_L : 40 * prop53L K + 28 ≤ P.card := by
    refine le_trans ?_ hcard
    unfold prop53N0
    have h1 : 40 * prop53L K ≤ 200 * (prop53M K + 1) * (prop53T K + 1) + 40 * prop53L K :=
      Nat.le_add_left _ _
    exact Nat.add_le_add h1 (by decide)
  obtain ⟨cs0, hcs0_len, hcs0_cov⟩ := cheap_structure_prop_5_1 P hnc K hord hcard_1228
  obtain ⟨parts, hparts_all, hparts_sum⟩ := partition_lemma_5_2 P hnc (prop53L K) hL_ge30 hcard_L
  have hparts_sum_B : ∑ p : ↥P, (parts p).length ≤ prop53B K * P.card := by
    have h1 : 160 * 3 ^ (160 * prop53L K + 113) * (ordinaryLines P).card ≤
        160 * 3 ^ (160 * prop53L K + 113) * (K * P.card) :=
      Nat.mul_le_mul_left _ hord
    calc ∑ p : ↥P, (parts p).length
        ≤ 4 * P.card + 160 * 3 ^ (160 * prop53L K + 113) * (ordinaryLines P).card := hparts_sum
      _ ≤ 4 * P.card + 160 * 3 ^ (160 * prop53L K + 113) * (K * P.card) := Nat.add_le_add_left h1 (4 * P.card)
      _ = (4 + 160 * 3 ^ (160 * prop53L K + 113) * K) * P.card := by
          rw [Nat.add_mul, Nat.mul_assoc (160 * 3 ^ (160 * prop53L K + 113))]
      _ = prop53B K * P.card := rfl
  exact intermediate_structure_core P K (prop53M K) (prop53L K) (prop53B K) (prop53T K)
    hord hL_ge30 hL_ge10M rfl cs0 hcs0_len hcs0_cov parts hparts_all hparts_sum_B

end Conjectures.Goldbach.GreenTao2013
