import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace ThreeCliqueTSProof

section Digraph
variable {V : Type} [Fintype V] [DecidableEq V]

private def Out (A : V → V → Prop) [DecidableRel A] (v : V) : Finset V :=
  Finset.univ.filter (A v)

private def Cycle (A : V → V → Prop) (m : ℕ) : Prop :=
  ∃ f : Fin m → V, Function.Injective f ∧
    ∀ i, A (f i) (f ⟨(i.val + 1) % m, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩)

private def IsClique (A : V → V → Prop) (K : Finset V) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, u ≠ v → A u v ∨ A v u

omit [Fintype V] [DecidableEq V] in
private lemma no_two_cycle {A : V → V → Prop} (h2 : ¬ Cycle A 2) {u v : V}
    (huv : A u v) (hvu : A v u) (hne : u ≠ v) : False := by
  apply h2
  refine ⟨![u, v], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> simpa

omit [Fintype V] [DecidableEq V] in
private lemma no_three_cycle {A : V → V → Prop} (hirr : ∀ x, ¬ A x x)
    (h3 : ¬ Cycle A 3) {u v w : V} (huv : A u v) (hvw : A v w) (hwu : A w u) : False := by
  have h1 : u ≠ v := fun h => hirr u (h ▸ huv)
  have h2' : v ≠ w := fun h => hirr v (h ▸ hvw)
  have h3' : w ≠ u := fun h => hirr w (h ▸ hwu)
  apply h3
  refine ⟨![u, v, w], ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> simpa

omit [Fintype V] [DecidableEq V] in
private lemma exists_sink_of_clique {A : V → V → Prop} [DecidableRel A]
    (hirr : ∀ x, ¬ A x x) (h2 : ¬ Cycle A 2) (h3 : ¬ Cycle A 3)
    {K : Finset V} (hK : IsClique A K) (hne : K.Nonempty) :
    ∃ s ∈ K, ∀ u ∈ K, u ≠ s → A u s := by
  let inDeg : V → ℕ := fun v => (K.filter (fun u => A u v)).card
  obtain ⟨s, hsK, hsmax⟩ := K.exists_max_image inDeg hne
  refine ⟨s, hsK, fun u huK hus => ?_⟩
  rcases hK u huK s hsK hus with hus' | hsu
  · exact hus'
  · exfalso
    have hsub : K.filter (fun w => A w s) ⊂ K.filter (fun w => A w u) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro w hw
        rw [Finset.mem_filter] at hw ⊢
        refine ⟨hw.1, ?_⟩
        have hwu_ne : w ≠ u := fun h => no_two_cycle h2 hsu (h ▸ hw.2) (Ne.symm hus)
        rcases hK w hw.1 u huK hwu_ne with hwu | huw
        · exact hwu
        · exact False.elim (no_three_cycle hirr h3 hsu huw hw.2)
      · intro heq
        have hs_in : s ∈ K.filter (fun w => A w u) := Finset.mem_filter.mpr ⟨hsK, hsu⟩
        rw [← heq, Finset.mem_filter] at hs_in
        exact hirr s hs_in.2
    have hlt := Finset.card_lt_card hsub
    have hle := hsmax u huK
    dsimp only [inDeg] at hle
    omega

private lemma out_disjoint_of_mem_out_sink {A : V → V → Prop} [DecidableRel A]
    (hirr : ∀ x, ¬ A x x) (h2 : ¬ Cycle A 2) (h3 : ¬ Cycle A 3)
    {K : Finset V} {s u : V} (_hsK : s ∈ K) (hsink : ∀ w ∈ K, w ≠ s → A w s)
    (hu : A s u) : Disjoint (Out A u) K := by
  rw [Finset.disjoint_left]
  intro w hwu hwK
  have huw : A u w := (Finset.mem_filter.mp hwu).2
  by_cases hws : w = s
  · rw [hws] at huw
    exact no_two_cycle h2 hu huw (fun h => hirr s (h ▸ hu))
  · exact no_three_cycle hirr h3 hu huw (hsink w hwK hws)

private lemma sink_out_disjoint_clique {A : V → V → Prop} [DecidableRel A]
    (hirr : ∀ x, ¬ A x x) (h2 : ¬ Cycle A 2)
    {K : Finset V} {s : V} (_hsK : s ∈ K) (hsink : ∀ w ∈ K, w ≠ s → A w s) :
    Disjoint (Out A s) K := by
  rw [Finset.disjoint_left]
  intro w hws hwK
  have hsw : A s w := (Finset.mem_filter.mp hws).2
  by_cases hweq : w = s
  · rw [hweq] at hsw; exact hirr s hsw
  · exact no_two_cycle h2 hsw (hsink w hwK hweq) (Ne.symm hweq)

private lemma two_clique_impossible [Nonempty V] {A : V → V → Prop} [DecidableRel A] {r : ℕ}
    (hr : 0 < r) (hirr : ∀ x, ¬ A x x) (hdeg : ∀ v, r ≤ (Out A v).card)
    (h2 : ¬ Cycle A 2) (h3 : ¬ Cycle A 3) (hV : Fintype.card V ≤ 3 * r)
    {K1 K2 : Finset V} (hK1 : IsClique A K1) (hK2 : IsClique A K2)
    (hdisj : Disjoint K1 K2) (hcov : ∀ v : V, v ∈ K1 ∨ v ∈ K2) : False := by
  have hcardV : K1.card + K2.card = Fintype.card V := by
    rw [← Finset.card_union_of_disjoint hdisj]
    have hun : K1 ∪ K2 = Finset.univ := by ext v; simp [hcov v]
    rw [hun, Finset.card_univ]
  have hne1 : K1.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    have hK2u : K2 = Finset.univ := by ext v; simpa using hcov v
    have hne2 : K2.Nonempty := by rw [hK2u]; exact Finset.univ_nonempty
    obtain ⟨s, hs, hsink⟩ := exists_sink_of_clique hirr h2 h3 hK2 hne2
    have hdj := sink_out_disjoint_clique hirr h2 hs hsink
    have hemp_o : Out A s = ∅ := Finset.eq_empty_of_forall_notMem fun v hv =>
      Finset.disjoint_left.mp hdj hv (hK2u.symm ▸ Finset.mem_univ v)
    have := hdeg s
    rw [hemp_o, Finset.card_empty] at this
    omega
  have hne2 : K2.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    have hK1u : K1 = Finset.univ := by ext v; simpa using hcov v
    obtain ⟨s, hs, hsink⟩ := exists_sink_of_clique hirr h2 h3 hK1 hne1
    have hdj := sink_out_disjoint_clique hirr h2 hs hsink
    have hemp_o : Out A s = ∅ := Finset.eq_empty_of_forall_notMem fun v hv =>
      Finset.disjoint_left.mp hdj hv (hK1u.symm ▸ Finset.mem_univ v)
    have := hdeg s
    rw [hemp_o, Finset.card_empty] at this
    omega
  obtain ⟨s1, hs1, hsink1⟩ := exists_sink_of_clique hirr h2 h3 hK1 hne1
  obtain ⟨s2, hs2, hsink2⟩ := exists_sink_of_clique hirr h2 h3 hK2 hne2
  have hsub1 : Out A s1 ⊆ K2 := by
    intro v hv
    have hdj := sink_out_disjoint_clique hirr h2 hs1 hsink1
    have hnot1 : v ∉ K1 := Finset.disjoint_left.mp hdj hv
    exact (hcov v).resolve_left hnot1
  have hsub2 : Out A s2 ⊆ K1 := by
    intro v hv
    have hdj := sink_out_disjoint_clique hirr h2 hs2 hsink2
    have hnot2 : v ∉ K2 := Finset.disjoint_left.mp hdj hv
    exact (hcov v).resolve_right hnot2
  have hne_o1 : (Out A s1).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hr (hdeg s1))
  have hne_o2 : (Out A s2).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hr (hdeg s2))
  have hcl_o1 : IsClique A (Out A s1) := fun u hu v hv hne => hK2 u (hsub1 hu) v (hsub1 hv) hne
  have hcl_o2 : IsClique A (Out A s2) := fun u hu v hv hne => hK1 u (hsub2 hu) v (hsub2 hv) hne
  obtain ⟨u1, hu1, hsu1⟩ := exists_sink_of_clique hirr h2 h3 hcl_o1 hne_o1
  obtain ⟨u2, hu2, hsu2⟩ := exists_sink_of_clique hirr h2 h3 hcl_o2 hne_o2
  have hu1_sub : Out A u1 ⊆ K2 \ Out A s1 := by
    intro v hv
    have hdj1 := out_disjoint_of_mem_out_sink hirr h2 h3 hs1 hsink1 (Finset.mem_filter.mp hu1).2
    have hdj2 := sink_out_disjoint_clique hirr h2 hu1 hsu1
    exact Finset.mem_sdiff.mpr ⟨(hcov v).resolve_left (Finset.disjoint_left.mp hdj1 hv),
      Finset.disjoint_left.mp hdj2 hv⟩
  have hu2_sub : Out A u2 ⊆ K1 \ Out A s2 := by
    intro v hv
    have hdj1 := out_disjoint_of_mem_out_sink hirr h2 h3 hs2 hsink2 (Finset.mem_filter.mp hu2).2
    have hdj2 := sink_out_disjoint_clique hirr h2 hu2 hsu2
    exact Finset.mem_sdiff.mpr ⟨(hcov v).resolve_right (Finset.disjoint_left.mp hdj1 hv),
      Finset.disjoint_left.mp hdj2 hv⟩
  have hK2_ge : 2 * r ≤ K2.card := by
    have h1 := Finset.card_le_card hu1_sub
    rw [Finset.card_sdiff] at h1
    have h1' : (Out A u1).card ≤ K2.card - (Out A s1).card := by
      simpa [Finset.inter_eq_left.mpr hsub1] using h1
    have h2' := Finset.card_le_card hsub1
    have h3' := hdeg s1
    have h4' := hdeg u1
    omega
  have hK1_ge : 2 * r ≤ K1.card := by
    have h1 := Finset.card_le_card hu2_sub
    rw [Finset.card_sdiff] at h1
    have h1' : (Out A u2).card ≤ K1.card - (Out A s2).card := by
      simpa [Finset.inter_eq_left.mpr hsub2] using h1
    have h2' := Finset.card_le_card hsub2
    have h3' := hdeg s2
    have h4' := hdeg u2
    omega
  omega

private lemma pair_sink_bounds {A : V → V → Prop} [DecidableRel A] {r : ℕ}
    (hr : 0 < r) (hirr : ∀ x, ¬ A x x) (hdeg : ∀ v, r ≤ (Out A v).card)
    (h2 : ¬ Cycle A 2) (h3 : ¬ Cycle A 3)
    {Ci Cj Ck : Finset V} (hCi : IsClique A Ci) (hCj : IsClique A Cj)
    (hdisj_ij : Disjoint Ci Cj) (hdisj_ik : Disjoint Ci Ck) (hdisj_jk : Disjoint Cj Ck)
    (hcov : ∀ v : V, v ∈ Ci ∨ v ∈ Cj ∨ v ∈ Ck)
    {sk : V} (hsk : sk ∈ Ck) (hsinkk : ∀ w ∈ Ck, w ≠ sk → A w sk) :
    let p : ℕ := (Out A sk ∩ Ci).card
    let q : ℕ := (Out A sk ∩ Cj).card
    r ≤ p + q ∧
    7 * r ≤ 4 * (Ci.card + Cj.card) ∧
    (2 * r ≤ Ci.card + Cj.card ∨
      (1 ≤ p ∧ 1 ≤ q ∧
        2 * r + 2 * p + q ≤ 2 * (Ci.card + Cj.card) ∧
        2 * r + p + 2 * q ≤ 2 * (Ci.card + Cj.card))) := by
  intro p q
  have hsub_sk : Out A sk ⊆ Ci ∪ Cj := by
    intro v hv
    have hnotk : v ∉ Ck := Finset.disjoint_left.mp (sink_out_disjoint_clique hirr h2 hsk hsinkk) hv
    rcases hcov v with h | h | h
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ h
    · exact False.elim (hnotk h)
  have hpq : r ≤ p + q := by
    have hun : Out A sk = (Out A sk ∩ Ci) ∪ (Out A sk ∩ Cj) := by
      ext v; simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun hv => by rcases Finset.mem_union.mp (hsub_sk hv) with h | h; exact Or.inl ⟨hv, h⟩; exact Or.inr ⟨hv, h⟩,
             fun h => h.elim And.left And.left⟩
    have hdj : Disjoint (Out A sk ∩ Ci) (Out A sk ∩ Cj) :=
      hdisj_ij.mono Finset.inter_subset_right Finset.inter_subset_right
    have hcard : (Out A sk).card = p + q := by rw [hun, Finset.card_union_of_disjoint hdj]
    have := hdeg sk
    omega
  have one_side : ∀ (X Y : Finset V), IsClique A X → IsClique A Y →
      Disjoint X Y → Disjoint X Ck → Disjoint Y Ck →
      (∀ v : V, v ∈ X ∨ v ∈ Y ∨ v ∈ Ck) →
      let px := (Out A sk ∩ X).card
      let qy := (Out A sk ∩ Y).card
      1 ≤ px →
      (r + px + qy ≤ X.card + Y.card) ∨ (2 * r + 2 * px + qy ≤ 2 * (X.card + Y.card)) := by
    intro X Y hX hY hdXY hdXk hdYk hcovXY px qy hpx1
    let AX : Finset V := Out A sk ∩ X
    let BY : Finset V := Out A sk ∩ Y
    have hAXne : AX.Nonempty := Finset.card_pos.mp (by dsimp only [AX, px] at hpx1 ⊢; omega)
    have hAXcl : IsClique A AX := fun u hu v hv hne =>
      hX u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2 hne
    obtain ⟨x0, hx0, hsinx0⟩ := exists_sink_of_clique hirr h2 h3 hAXcl hAXne
    have hx0_out_Ck : Disjoint (Out A x0) Ck :=
      out_disjoint_of_mem_out_sink hirr h2 h3 hsk hsinkk (Finset.mem_filter.mp (Finset.mem_inter.mp hx0).1).2
    have hx0_out_AX : Disjoint (Out A x0) AX := sink_out_disjoint_clique hirr h2 hx0 hsinx0
    let Bp : Finset V := Out A x0 ∩ BY
    have hx0_sub : Out A x0 ⊆ (X \ AX) ∪ (Y \ BY) ∪ Bp := by
      intro v hv
      have hnotk : v ∉ Ck := Finset.disjoint_left.mp hx0_out_Ck hv
      rcases hcovXY v with hX' | hY' | hK'
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_sdiff.mpr ⟨hX', Finset.disjoint_left.mp hx0_out_AX hv⟩))
      · by_cases hvB : v ∈ BY
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hv, hvB⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hY', hvB⟩))
      · exact False.elim (hnotk hK')
    have hx0_card : r ≤ (X.card - px) + (Y.card - qy) + Bp.card := by
      have h1 := Finset.card_le_card hx0_sub
      have h2' := (Finset.card_union_le ((X \ AX) ∪ (Y \ BY)) Bp).trans
        (Nat.add_le_add_right (Finset.card_union_le (X \ AX) (Y \ BY)) Bp.card)
      have h3' : (X \ AX).card = X.card - px := by
        rw [Finset.card_sdiff]
        simp only [Finset.inter_eq_left.mpr (Finset.inter_subset_right : AX ⊆ X), AX, px]
      have h4' : (Y \ BY).card = Y.card - qy := by
        rw [Finset.card_sdiff]
        simp only [Finset.inter_eq_left.mpr (Finset.inter_subset_right : BY ⊆ Y), BY, qy]
      have h5' := hdeg x0
      omega
    have hpx_le : px ≤ X.card := Finset.card_le_card Finset.inter_subset_right
    have hqy_le : qy ≤ Y.card := Finset.card_le_card Finset.inter_subset_right
    by_cases hBp0 : Bp.card = 0
    · left; omega
    · right
      have hBpne : Bp.Nonempty := Finset.card_pos.mp (by omega)
      have hBpcl : IsClique A Bp := fun u hu v hv hne =>
        hY u (Finset.mem_inter.mp (Finset.mem_inter.mp hu).2).2
           v (Finset.mem_inter.mp (Finset.mem_inter.mp hv).2).2 hne
      obtain ⟨y1, hy1, hsiny1⟩ := exists_sink_of_clique hirr h2 h3 hBpcl hBpne
      have hy1_out_Ck : Disjoint (Out A y1) Ck :=
        out_disjoint_of_mem_out_sink hirr h2 h3 hsk hsinkk
          (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hy1).2).1).2
      have hy1_out_AX : Disjoint (Out A y1) AX :=
        out_disjoint_of_mem_out_sink hirr h2 h3 hx0 hsinx0
          (Finset.mem_filter.mp (Finset.mem_inter.mp hy1).1).2
      have hy1_out_Bp : Disjoint (Out A y1) Bp := sink_out_disjoint_clique hirr h2 hy1 hsiny1
      have hy1_sub : Out A y1 ⊆ (X \ AX) ∪ (Y \ Bp) := by
        intro v hv
        have hnotk : v ∉ Ck := Finset.disjoint_left.mp hy1_out_Ck hv
        rcases hcovXY v with hX' | hY' | hK'
        · exact Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨hX', Finset.disjoint_left.mp hy1_out_AX hv⟩)
        · exact Finset.mem_union_right _
            (Finset.mem_sdiff.mpr ⟨hY', Finset.disjoint_left.mp hy1_out_Bp hv⟩)
        · exact False.elim (hnotk hK')
      have hBp_subY : Bp ⊆ Y := fun v hv => (Finset.mem_inter.mp (Finset.mem_inter.mp hv).2).2
      have hy1_card : r ≤ (X.card - px) + (Y.card - Bp.card) := by
        have h1 := (Finset.card_le_card hy1_sub).trans (Finset.card_union_le _ _)
        have h3' : (X \ AX).card = X.card - px := by
          rw [Finset.card_sdiff]
          simp only [Finset.inter_eq_left.mpr (Finset.inter_subset_right : AX ⊆ X), AX, px]
        have h4' : (Y \ Bp).card = Y.card - Bp.card := by
          rw [Finset.card_sdiff]
          simp only [Finset.inter_eq_left.mpr hBp_subY]
        have h5' := hdeg y1
        omega
      have hBp_le : Bp.card ≤ Y.card := Finset.card_le_card hBp_subY
      omega
  have hp_le : p ≤ Ci.card := Finset.card_le_card Finset.inter_subset_right
  have hq_le : q ≤ Cj.card := Finset.card_le_card Finset.inter_subset_right
  by_cases h2r : 2 * r ≤ Ci.card + Cj.card
  · exact ⟨hpq, by omega, Or.inl h2r⟩
  · have hp1 : 1 ≤ p := by
      by_contra hp0
      have hq1 : 1 ≤ q := by omega
      have hres := one_side Cj Ci hCj hCi hdisj_ij.symm hdisj_jk hdisj_ik
        (fun v => by rcases hcov v with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h)) hq1
      rcases hres with h | h <;> omega
    have hq1 : 1 ≤ q := by
      by_contra hq0
      have hres := one_side Ci Cj hCi hCj hdisj_ij hdisj_ik hdisj_jk hcov hp1
      rcases hres with h | h <;> omega
    have hA := one_side Ci Cj hCi hCj hdisj_ij hdisj_ik hdisj_jk hcov hp1
    have hB := one_side Cj Ci hCj hCi hdisj_ij.symm hdisj_jk hdisj_ik
      (fun v => by rcases hcov v with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h)) hq1
    have hA' : 2 * r + 2 * p + q ≤ 2 * (Ci.card + Cj.card) := by rcases hA with h | h <;> omega
    have hB' : 2 * r + p + 2 * q ≤ 2 * (Ci.card + Cj.card) := by rcases hB with h | h <;> omega
    exact ⟨hpq, by omega, Or.inr ⟨hp1, hq1, hA', hB'⟩⟩

private lemma overlap_card_bound {A : V → V → Prop} [DecidableRel A] {r : ℕ}
    (hirr : ∀ x, ¬ A x x) (hdeg : ∀ v, r ≤ (Out A v).card)
    (h2 : ¬ Cycle A 2) (h3 : ¬ Cycle A 3)
    {Ci Cj Ck : Finset V} (hCk : IsClique A Ck)
    (hcov : ∀ v : V, v ∈ Ci ∨ v ∈ Cj ∨ v ∈ Ck)
    {si sj : V} (hsi : si ∈ Ci) (hsinki : ∀ w ∈ Ci, w ≠ si → A w si)
    (hsj : sj ∈ Cj) (hsinkj : ∀ w ∈ Cj, w ≠ sj → A w sj) :
    let ov := (Out A si ∩ Out A sj ∩ Ck).card
    ov = 0 ∨ r + ov ≤ Ck.card := by
  intro ov
  by_cases h0 : ov = 0
  · exact Or.inl h0
  · right
    let O := Out A si ∩ Out A sj ∩ Ck
    have hOne : O.Nonempty := Finset.card_pos.mp (by dsimp only [O, ov] at h0 ⊢; omega)
    have hOcl : IsClique A O := fun u hu v hv hne =>
      hCk u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2 hne
    obtain ⟨x, hxO, hsinx⟩ := exists_sink_of_clique hirr h2 h3 hOcl hOne
    have hx_i : A si x := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hxO).1).1).2
    have hx_j : A sj x := (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hxO).1).2).2
    have hdji := out_disjoint_of_mem_out_sink hirr h2 h3 hsi hsinki hx_i
    have hdjj := out_disjoint_of_mem_out_sink hirr h2 h3 hsj hsinkj hx_j
    have hdjO := sink_out_disjoint_clique hirr h2 hxO hsinx
    have hsub : Out A x ⊆ Ck \ O := by
      intro v hv
      have hnoti : v ∉ Ci := Finset.disjoint_left.mp hdji hv
      have hnotj : v ∉ Cj := Finset.disjoint_left.mp hdjj hv
      have hnotO : v ∉ O := Finset.disjoint_left.mp hdjO hv
      rcases hcov v with h | h | h
      · exact False.elim (hnoti h)
      · exact False.elim (hnotj h)
      · exact Finset.mem_sdiff.mpr ⟨h, hnotO⟩
    have hOsub : O ⊆ Ck := Finset.inter_subset_right
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hOsub] at h1
    have h2' := Finset.card_le_card hOsub
    have h3' := hdeg x
    dsimp only [O, ov] at *
    omega

private lemma no_edge_between_sinks {A : V → V → Prop} [DecidableRel A] {r : ℕ}
    (hr : 0 < r) (hirr : ∀ x, ¬ A x x) (hdeg : ∀ v, r ≤ (Out A v).card)
    (h2 : ¬ Cycle A 2) (h3 : ¬ Cycle A 3) (hV : Fintype.card V ≤ 3 * r)
    {C0 C1 C2 : Finset V} (hC0 : IsClique A C0) (hC1 : IsClique A C1) (hC2 : IsClique A C2)
    (hd01 : Disjoint C0 C1) (hd02 : Disjoint C0 C2) (hd12 : Disjoint C1 C2)
    (hcov : ∀ v : V, v ∈ C0 ∨ v ∈ C1 ∨ v ∈ C2)
    {s0 s1 s2 : V}
    (hs0 : s0 ∈ C0) (hsink0 : ∀ w ∈ C0, w ≠ s0 → A w s0)
    (hs1 : s1 ∈ C1) (hsink1 : ∀ w ∈ C1, w ≠ s1 → A w s1)
    (hs2 : s2 ∈ C2) (hsink2 : ∀ w ∈ C2, w ≠ s2 → A w s2)
    (h01 : A s0 s1) : False := by
  have hsumC : C0.card + C1.card + C2.card = Fintype.card V := by
    have hun : C0 ∪ C1 ∪ C2 = Finset.univ := by
      ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rcases hcov v with h | h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h
    have hd01_2 : Disjoint (C0 ∪ C1) C2 := Finset.disjoint_union_left.mpr ⟨hd02, hd12⟩
    rw [← Finset.card_union_of_disjoint hd01, ← Finset.card_union_of_disjoint hd01_2, hun, Finset.card_univ]
  -- Out(s1) ⊆ C2
  have hs1_sub : Out A s1 ⊆ C2 := by
    intro v hv
    have hnot0 : v ∉ C0 := Finset.disjoint_left.mp (out_disjoint_of_mem_out_sink hirr h2 h3 hs0 hsink0 h01) hv
    have hnot1 : v ∉ C1 := Finset.disjoint_left.mp (sink_out_disjoint_clique hirr h2 hs1 hsink1) hv
    rcases hcov v with h | h | h
    · exact False.elim (hnot0 h)
    · exact False.elim (hnot1 h)
    · exact h
  -- First show ¬ A s2 s1
  have hnot21 : ¬ A s2 s1 := by
    intro h21
    have hdj := out_disjoint_of_mem_out_sink hirr h2 h3 hs2 hsink2 h21
    have hne : (Out A s1).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hr (hdeg s1))
    obtain ⟨v, hv⟩ := hne
    exact Finset.disjoint_left.mp hdj hv (hs1_sub hv)
  -- Show ¬ A s2 s0
  have hnot20 : ¬ A s2 s0 := by
    intro h20
    have hs0_sub : Out A s0 ⊆ C1 := by
      intro v hv
      have hnot2 : v ∉ C2 := Finset.disjoint_left.mp (out_disjoint_of_mem_out_sink hirr h2 h3 hs2 hsink2 h20) hv
      have hnot0 : v ∉ C0 := Finset.disjoint_left.mp (sink_out_disjoint_clique hirr h2 hs0 hsink0) hv
      rcases hcov v with h | h | h
      · exact False.elim (hnot0 h)
      · exact h
      · exact False.elim (hnot2 h)
    have hnot12 : ¬ A s1 s2 := fun h12 => no_three_cycle hirr h3 h01 h12 h20
    have hs1_sub' : Out A s1 ⊆ C2.erase s2 := by
      intro v hv
      refine Finset.mem_erase.mpr ⟨?_, hs1_sub hv⟩
      intro heq; subst heq; exact hnot12 (Finset.mem_filter.mp hv).2
    have hC1_ge : r ≤ C1.card := (hdeg s0).trans (Finset.card_le_card hs0_sub)
    have hC2_ge : r + 1 ≤ C2.card := by
      have h1 := (hdeg s1).trans (Finset.card_le_card hs1_sub')
      rw [Finset.card_erase_of_mem hs2] at h1
      have h2' : 1 ≤ C2.card := Finset.card_pos.mpr ⟨s2, hs2⟩
      omega
    -- Out(s2) ⊆ C0: actually wait, s2 could have edges into C0 and C1? No, we just proved ¬A s2 s1 and s2 → s0 doesn't forbid s2 → C1!
    -- Wait: s0 → s1 → C2, s2 → s0, so let's check sink of Out(s0) ⊆ C1 and sink of Out(s1) ⊆ C2!
    -- Actually, we can just use 2*r ≤ C0.card + C2.card from Out(s1) ⊆ C2 and 2*r ≤ C2.card + C1.card from Out(s0) ⊆ C1!
    -- Let w be sink of Out(s0) ⊆ C1: Out(w) ∩ C0 = ∅, Out(w) ∩ Out(s0) = ∅ => r ≤ (C1 - r) + C2 => 2r ≤ C1 + C2.
    -- Better: Out(s0) ⊆ C1 and s1 ∈ Out(s0), so s1 IS the sink of Out(s0)!!
    -- Wait: s1 ∈ Out(s0) and s1 is sink of C1, so Out(s1) ⊆ C2 \ {s2} and Out(s0) ⊆ C1 =>
    -- wait, let's check if s2 → s0 really gives Out(s2) ⊆ C0! No, s2 → s0 only implies Out(s0) ⊆ C1.
    -- Instead let's get a contradiction directly from C0 + C2 ≥ 2r and C1 ≥ r and C2 ≥ r + 1?
    -- Wait: C0 + C2 ≥ 2r AND C1 ≥ r gives C0 + C1 + C2 ≥ 3r; since C0 + C1 + C2 ≤ 3r, we get C1 = r, C0 + C2 = 2r!
    -- And Out(s0) ⊆ C1 with |Out(s0)| ≥ r and |C1| = r forces Out(s0) = C1!
    -- Now let u ∈ Out(s2) ∩ C1: then u ∈ Out(s0) ∩ Out(s2) ∩ C1, so Out(u) ⊆ C1, so r ≤ |Out(u)| ≤ |C1| - 1 = r - 1!
    -- So Out(s2) ∩ C1 = ∅! Hence Out(s2) ⊆ C0, so C0 ≥ r!
    -- Then C0 + C1 + C2 ≥ r + r + (r + 1) = 3r + 1 > 3r! BOOM!!
    have hne_o1 : (Out A s1).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hr (hdeg s1))
    have hcl_o1 : IsClique A (Out A s1) := fun u hu v hv hne => hC2 u (hs1_sub hu) v (hs1_sub hv) hne
    obtain ⟨w, hw, hsinw⟩ := exists_sink_of_clique hirr h2 h3 hcl_o1 hne_o1
    have hw_sub : Out A w ⊆ C0 ∪ (C2 \ Out A s1) := by
      intro v hv
      have hnot1 : v ∉ C1 := Finset.disjoint_left.mp (out_disjoint_of_mem_out_sink hirr h2 h3 hs1 hsink1 (Finset.mem_filter.mp hw).2) hv
      have hnoto1 : v ∉ Out A s1 := Finset.disjoint_left.mp (sink_out_disjoint_clique hirr h2 hw hsinw) hv
      rcases hcov v with h | h | h
      · exact Finset.mem_union_left _ h
      · exact False.elim (hnot1 h)
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h, hnoto1⟩)
    have hC02 : 2 * r ≤ C0.card + C2.card := by
      have h1 := (Finset.card_le_card hw_sub).trans (Finset.card_union_le _ _)
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hs1_sub] at h1
      have h2' := Finset.card_le_card hs1_sub
      have h3' := hdeg w
      have h4' := hdeg s1
      omega
    have hC1_eq : C1.card = r := by omega
    have hs0_eq : Out A s0 = C1 := Finset.eq_of_subset_of_card_le hs0_sub (by have := hdeg s0; omega)
    have hs2_sub : Out A s2 ⊆ C0 := by
      intro v hv
      have hnot2 : v ∉ C2 := Finset.disjoint_left.mp (sink_out_disjoint_clique hirr h2 hs2 hsink2) hv
      rcases hcov v with h | h | h
      · exact h
      · exfalso
        have hv0 : A s0 v := (Finset.mem_filter.mp (hs0_eq.symm ▸ h)).2
        have hv2 : A s2 v := (Finset.mem_filter.mp hv).2
        have hdj0 := out_disjoint_of_mem_out_sink hirr h2 h3 hs0 hsink0 hv0
        have hdj2 := out_disjoint_of_mem_out_sink hirr h2 h3 hs2 hsink2 hv2
        have hv_sub : Out A v ⊆ C1.erase v := by
          intro z hz
          have hnot0 : z ∉ C0 := Finset.disjoint_left.mp hdj0 hz
          have hnot2' : z ∉ C2 := Finset.disjoint_left.mp hdj2 hz
          have hne : z ≠ v := fun heq => hirr v (heq ▸ (Finset.mem_filter.mp hz).2)
          rcases hcov z with h' | h' | h'
          · exact False.elim (hnot0 h')
          · exact Finset.mem_erase.mpr ⟨hne, h'⟩
          · exact False.elim (hnot2' h')
        have h1 := (hdeg v).trans (Finset.card_le_card hv_sub)
        rw [Finset.card_erase_of_mem h] at h1
        omega
      · exact False.elim (hnot2 h)
    have hC0_ge : r ≤ C0.card := (hdeg s2).trans (Finset.card_le_card hs2_sub)
    omega
  -- Show 2*r ≤ C0.card + C2.card (from sink of Out(s1) ⊆ C2)
  have hne_o1 : (Out A s1).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hr (hdeg s1))
  have hcl_o1 : IsClique A (Out A s1) := fun u hu v hv hne => hC2 u (hs1_sub hu) v (hs1_sub hv) hne
  obtain ⟨w1, hw1, hsinw1⟩ := exists_sink_of_clique hirr h2 h3 hcl_o1 hne_o1
  have hw1_sub : Out A w1 ⊆ C0 ∪ (C2 \ Out A s1) := by
    intro v hv
    have hnot1 : v ∉ C1 := Finset.disjoint_left.mp (out_disjoint_of_mem_out_sink hirr h2 h3 hs1 hsink1 (Finset.mem_filter.mp hw1).2) hv
    have hnoto1 : v ∉ Out A s1 := Finset.disjoint_left.mp (sink_out_disjoint_clique hirr h2 hw1 hsinw1) hv
    rcases hcov v with h | h | h
    · exact Finset.mem_union_left _ h
    · exact False.elim (hnot1 h)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h, hnoto1⟩)
  have hC02 : 2 * r ≤ C0.card + C2.card := by
    have h1 := (Finset.card_le_card hw1_sub).trans (Finset.card_union_le _ _)
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hs1_sub] at h1
    have h2' := Finset.card_le_card hs1_sub
    have h3' := hdeg w1
    have h4' := hdeg s1
    omega
  have hC1_le : C1.card ≤ r := by omega
  -- Show ¬ A s1 s2
  have hnot12 : ¬ A s1 s2 := by
    intro h12
    have hs2_sub : Out A s2 ⊆ C0.erase s0 := by
      intro v hv
      have hnot1 : v ∉ C1 := Finset.disjoint_left.mp (out_disjoint_of_mem_out_sink hirr h2 h3 hs1 hsink1 h12) hv
      have hnot2 : v ∉ C2 := Finset.disjoint_left.mp (sink_out_disjoint_clique hirr h2 hs2 hsink2) hv
      have hne0 : v ≠ s0 := fun heq => hnot20 (heq ▸ (Finset.mem_filter.mp hv).2)
      rcases hcov v with h | h | h
      · exact Finset.mem_erase.mpr ⟨hne0, h⟩
      · exact False.elim (hnot1 h)
      · exact False.elim (hnot2 h)
    have hne_o2 : (Out A s2).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hr (hdeg s2))
    have hcl_o2 : IsClique A (Out A s2) := fun u hu v hv hne =>
      hC0 u (Finset.mem_of_mem_erase (hs2_sub hu)) v (Finset.mem_of_mem_erase (hs2_sub hv)) hne
    obtain ⟨v0, hv0, hsinv0⟩ := exists_sink_of_clique hirr h2 h3 hcl_o2 hne_o2
    have hv0_sub : Out A v0 ⊆ C1 ∪ (C0 \ Out A s2) := by
      intro v hv
      have hnot2 : v ∉ C2 := Finset.disjoint_left.mp (out_disjoint_of_mem_out_sink hirr h2 h3 hs2 hsink2 (Finset.mem_filter.mp hv0).2) hv
      have hnoto2 : v ∉ Out A s2 := Finset.disjoint_left.mp (sink_out_disjoint_clique hirr h2 hv0 hsinv0) hv
      rcases hcov v with h | h | h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h, hnoto2⟩)
      · exact Finset.mem_union_left _ h
      · exact False.elim (hnot2 h)
    have hs2_subC0 : Out A s2 ⊆ C0 := fun v hv => Finset.mem_of_mem_erase (hs2_sub hv)
    have hC01 : 2 * r ≤ C0.card + C1.card := by
      have h1 := (Finset.card_le_card hv0_sub).trans (Finset.card_union_le _ _)
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hs2_subC0] at h1
      have h2' := Finset.card_le_card hs2_subC0
      have h3' := hdeg v0
      have h4' := hdeg s2
      omega
    have hC2_ge : r ≤ C2.card := (hdeg s1).trans (Finset.card_le_card hs1_sub)
    have hC01_eq : C0.card + C1.card = 2 * r := by omega
    have hdeg_s2 : (Out A s2).card = r := by
      have h1 := (Finset.card_le_card hv0_sub).trans (Finset.card_union_le _ _)
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hs2_subC0] at h1
      have h2' := Finset.card_le_card hs2_subC0
      have h3' := hdeg v0
      have h4' := hdeg s2
      omega
    have hv0_eq : Out A v0 = C1 ∪ (C0 \ Out A s2) := by
      apply Finset.eq_of_subset_of_card_le hv0_sub
      have hdj : Disjoint C1 (C0 \ Out A s2) := hd01.symm.mono_right Finset.sdiff_subset
      rw [Finset.card_union_of_disjoint hdj, Finset.card_sdiff,
          Finset.inter_eq_left.mpr hs2_subC0]
      have h2' := Finset.card_le_card hs2_subC0
      have h3' := hdeg v0
      omega
    have hs1_in : s1 ∈ Out A v0 := by rw [hv0_eq]; exact Finset.mem_union_left _ hs1
    exact no_three_cycle hirr h3 (Finset.mem_filter.mp hs1_in).2 h12 (Finset.mem_filter.mp hv0).2
  -- Now ¬ A s1 s2, so Out(s1) ⊆ C2 \ {s2}, hence C2 ≥ r + 1 and C0 + C1 ≤ 2*r - 1
  have hs1_sub' : Out A s1 ⊆ C2.erase s2 := by
    intro v hv
    refine Finset.mem_erase.mpr ⟨?_, hs1_sub hv⟩
    intro heq; subst heq; exact hnot12 (Finset.mem_filter.mp hv).2
  have hC2_ge : r + 1 ≤ C2.card := by
    have h1 := (hdeg s1).trans (Finset.card_le_card hs1_sub')
    rw [Finset.card_erase_of_mem hs2] at h1
    have h2' : 1 ≤ C2.card := Finset.card_pos.mpr ⟨s2, hs2⟩
    omega
  have hC01_lt : C0.card + C1.card < 2 * r := by omega
  -- Show ¬ A s0 s2
  have hnot02 : ¬ A s0 s2 := by
    intro h02
    have hs2_sub : Out A s2 ⊆ C1 := by
      intro v hv
      have hnot0 : v ∉ C0 := Finset.disjoint_left.mp (out_disjoint_of_mem_out_sink hirr h2 h3 hs0 hsink0 h02) hv
      have hnot2 : v ∉ C2 := Finset.disjoint_left.mp (sink_out_disjoint_clique hirr h2 hs2 hsink2) hv
      rcases hcov v with h | h | h
      · exact False.elim (hnot0 h)
      · exact h
      · exact False.elim (hnot2 h)
    have hC1_ge : r ≤ C1.card := (hdeg s2).trans (Finset.card_le_card hs2_sub)
    have hne_o2 : (Out A s2).Nonempty := Finset.card_pos.mp (lt_of_lt_of_le hr (hdeg s2))
    have hcl_o2 : IsClique A (Out A s2) := fun u hu v hv hne => hC1 u (hs2_sub hu) v (hs2_sub hv) hne
    obtain ⟨w2, hw2, hsinw2⟩ := exists_sink_of_clique hirr h2 h3 hcl_o2 hne_o2
    have hw2_sub : Out A w2 ⊆ C0 ∪ (C1 \ Out A s2) := by
      intro v hv
      have hnot2 : v ∉ C2 := Finset.disjoint_left.mp (out_disjoint_of_mem_out_sink hirr h2 h3 hs2 hsink2 (Finset.mem_filter.mp hw2).2) hv
      have hnoto2 : v ∉ Out A s2 := Finset.disjoint_left.mp (sink_out_disjoint_clique hirr h2 hw2 hsinw2) hv
      rcases hcov v with h | h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨h, hnoto2⟩)
      · exact False.elim (hnot2 h)
    have hC01_ge : 2 * r ≤ C0.card + C1.card := by
      have h1 := (Finset.card_le_card hw2_sub).trans (Finset.card_union_le _ _)
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hs2_sub] at h1
      have h2' := Finset.card_le_card hs2_sub
      have h3' := hdeg w2
      have h4' := hdeg s2
      omega
    omega
  -- Now apply pair_sink_bounds to s2 and overlap_card_bound to C1, C2!
  have hps2 := pair_sink_bounds hr hirr hdeg h2 h3 hC0 hC1 hd01 hd02 hd12 hcov hs2 hsink2
  obtain ⟨hp2_sum, _, hps2_or⟩ := hps2
  rcases hps2_or with h2r | ⟨_, _, h2p20, _⟩
  · omega
  -- p01 + p02 >= r
  have hp0_sum : r ≤ (Out A s0 ∩ C1).card + (Out A s0 ∩ C2).card :=
    (pair_sink_bounds hr hirr hdeg h2 h3 hC1 hC2 hd12 hd01.symm hd02.symm
      (fun v => by rcases hcov v with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h))
      hs0 hsink0).1
  -- Overlap in C1 must be 0 since C1.card ≤ r
  have hov1_0 : (Out A s0 ∩ Out A s2 ∩ C1).card = 0 := by
    have hov := overlap_card_bound hirr hdeg h2 h3 hC1
      (fun v => by rcases hcov v with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
      hs0 hsink0 hs2 hsink2
    rcases hov with h | h <;> omega
  have hp01_p21 : (Out A s0 ∩ C1).card + (Out A s2 ∩ C1).card ≤ C1.card := by
    have hdj : Disjoint (Out A s0 ∩ C1) (Out A s2 ∩ C1) := by
      rw [Finset.disjoint_iff_inter_eq_empty]
      have heq : (Out A s0 ∩ C1) ∩ (Out A s2 ∩ C1) = Out A s0 ∩ Out A s2 ∩ C1 := by
        ext v; simp only [Finset.mem_inter]; exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, _⟩⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, ⟨h3, h2⟩⟩⟩
      rw [heq, Finset.card_eq_zero.mp hov1_0]
    rw [← Finset.card_union_of_disjoint hdj]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
  -- Overlap in C2: both Out(s0) ∩ C2 and Out(s1) ∩ C2 lie in C2.erase s2
  have hs0_C2_sub : Out A s0 ∩ C2 ⊆ C2.erase s2 := by
    intro v hv
    refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_inter.mp hv).2⟩
    intro heq; subst heq; exact hnot02 (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2
  have hs1_C2_sub : Out A s1 ∩ C2 ⊆ C2.erase s2 := fun v hv => hs1_sub' (Finset.mem_inter.mp hv).1
  have hs1_C2_card : r ≤ (Out A s1 ∩ C2).card := by
    have : Out A s1 ∩ C2 = Out A s1 := Finset.inter_eq_left.mpr hs1_sub
    rw [this]; exact hdeg s1
  have hov2_ge : (Out A s0 ∩ C2).card + r ≤ (C2.card - 1) + (Out A s0 ∩ Out A s1 ∩ C2).card := by
    have hun := Finset.card_union_add_card_inter (Out A s0 ∩ C2) (Out A s1 ∩ C2)
    have hsubU : (Out A s0 ∩ C2) ∪ (Out A s1 ∩ C2) ⊆ C2.erase s2 := Finset.union_subset hs0_C2_sub hs1_C2_sub
    have hcardU := Finset.card_le_card hsubU
    rw [Finset.card_erase_of_mem hs2] at hcardU
    have hinter : (Out A s0 ∩ C2) ∩ (Out A s1 ∩ C2) = Out A s0 ∩ Out A s1 ∩ C2 := by
      ext v; simp only [Finset.mem_inter]; exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, _⟩⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, ⟨h3, h2⟩⟩⟩
    rw [hinter] at hun
    omega
  have hov2_le := overlap_card_bound hirr hdeg h2 h3 hC2 hcov hs0 hsink0 hs1 hsink1
  have h2C2 : 2 * r + (Out A s0 ∩ C2).card + 1 ≤ 2 * C2.card := by
    rcases hov2_le with h | h <;> omega
  -- Final 1-line contradiction!
  omega


private lemma r_ge_ten {r c0 c1 c2 p01 p02 p10 p12 p20 p21 ov1 ov2 : ℕ}
    (hc01 : c0 ≤ c1) (hc12 : c1 ≤ c2) (hsum : c0 + c1 + c2 ≤ 3 * r)
    (hp0 : r ≤ p01 + p02) (hp1 : r ≤ p10 + p12) (hp2 : r ≤ p20 + p21)
    (hie0 : p10 + p20 ≤ c0 - 1)
    (hie1 : p01 + p21 ≤ (c1 - 1) + ov1)
    (hie2 : p02 + p12 ≤ (c2 - 1) + ov2)
    (hov1 : ov1 = 0 ∨ r + ov1 ≤ c1)
    (hov2 : ov2 = 0 ∨ r + ov2 ≤ c2)
    (hb01 : 2 * r ≤ c0 + c1 ∨ (1 ≤ p20 ∧ 1 ≤ p21 ∧ 2 * r + 2 * p20 + p21 ≤ 2 * (c0 + c1) ∧ 2 * r + p20 + 2 * p21 ≤ 2 * (c0 + c1)))
    (hb02 : 2 * r ≤ c0 + c2 ∨ (1 ≤ p10 ∧ 1 ≤ p12 ∧ 2 * r + 2 * p10 + p12 ≤ 2 * (c0 + c2) ∧ 2 * r + p10 + 2 * p12 ≤ 2 * (c0 + c2)))
    (hb12 : 2 * r ≤ c1 + c2 ∨ (1 ≤ p01 ∧ 1 ≤ p02 ∧ 2 * r + 2 * p01 + p02 ≤ 2 * (c1 + c2) ∧ 2 * r + p01 + 2 * p02 ≤ 2 * (c1 + c2)))
    (hpos0 : 1 ≤ c0) (hpos1 : 1 ≤ c1) (hpos2 : 1 ≤ c2) : 10 ≤ r := by
  rcases hov1 with ha | ha <;>
  rcases hov2 with hb | hb <;>
  rcases hb01 with hc | ⟨_, _, hc1, hc2⟩ <;>
  rcases hb02 with hd | ⟨_, _, hd1, hd2⟩ <;>
  rcases hb12 with he | ⟨_, _, he1, he2⟩ <;>
  omega

omit [Fintype V] in
private lemma ordered_partition_of_three_cliques {A : V → V → Prop}
    {K1 K2 K3 : Finset V}
    (hK1 : IsClique A K1) (hK2 : IsClique A K2) (hK3 : IsClique A K3)
    (hKcov : ∀ v : V, v ∈ K1 ∨ v ∈ K2 ∨ v ∈ K3) :
    ∃ C : Fin 3 → Finset V,
      (∀ i, IsClique A (C i)) ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
      (∀ v : V, ∃ i, v ∈ C i) ∧
      (C 0).card ≤ (C 1).card ∧ (C 1).card ≤ (C 2).card := by
  let D0 : Finset V := K1
  let D1 : Finset V := K2 \ K1
  let D2 : Finset V := K3 \ (K1 ∪ K2)
  have hD0cl : IsClique A D0 := hK1
  have hD1cl : IsClique A D1 := fun u hu v hv hne =>
    hK2 u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1 hne
  have hD2cl : IsClique A D2 := fun u hu v hv hne =>
    hK3 u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1 hne
  have hd01 : Disjoint D0 D1 := Finset.disjoint_sdiff
  have hd02 : Disjoint D0 D2 := Finset.disjoint_left.mpr fun v hv0 hv2 =>
    (Finset.mem_sdiff.mp hv2).2 (Finset.mem_union_left _ hv0)
  have hd12 : Disjoint D1 D2 := Finset.disjoint_left.mpr fun v hv1 hv2 =>
    (Finset.mem_sdiff.mp hv2).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hv1).1)
  have hDcov : ∀ v : V, v ∈ D0 ∨ v ∈ D1 ∨ v ∈ D2 := by
    intro v
    by_cases h1 : v ∈ K1
    · exact Or.inl h1
    · by_cases h2' : v ∈ K2
      · exact Or.inr (Or.inl (Finset.mem_sdiff.mpr ⟨h2', h1⟩))
      · rcases hKcov v with h | h | h
        · exact False.elim (h1 h)
        · exact False.elim (h2' h)
        · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨h, by simp [h1, h2']⟩))
  have mk : ∀ (X Y Z : Finset V),
      IsClique A X → IsClique A Y → IsClique A Z →
      Disjoint X Y → Disjoint X Z → Disjoint Y Z →
      (∀ v : V, v ∈ X ∨ v ∈ Y ∨ v ∈ Z) →
      X.card ≤ Y.card → Y.card ≤ Z.card →
      ∃ C : Fin 3 → Finset V,
        (∀ i, IsClique A (C i)) ∧
        (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
        (∀ v : V, ∃ i, v ∈ C i) ∧
        (C 0).card ≤ (C 1).card ∧ (C 1).card ≤ (C 2).card := by
    intro X Y Z hX hY hZ hXY hXZ hYZ hc h1 h2
    refine ⟨![X, Y, Z], ?_, ?_, ?_, h1, h2⟩
    · intro i; fin_cases i <;> assumption
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Disjoint.symm]
    · intro v; rcases hc v with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
  by_cases h01 : D0.card ≤ D1.card
  · by_cases h12 : D1.card ≤ D2.card
    · exact mk D0 D1 D2 hD0cl hD1cl hD2cl hd01 hd02 hd12 hDcov h01 h12
    · by_cases h02 : D0.card ≤ D2.card
      · exact mk D0 D2 D1 hD0cl hD2cl hD1cl hd02 hd01 hd12.symm
          (fun v => by rcases hDcov v with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
          h02 (by omega)
      · exact mk D2 D0 D1 hD2cl hD0cl hD1cl hd02.symm hd12.symm hd01
          (fun v => by rcases hDcov v with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h)
          (by omega) h01
  · by_cases h02 : D0.card ≤ D2.card
    · exact mk D1 D0 D2 hD1cl hD0cl hD2cl hd01.symm hd12 hd02
        (fun v => by rcases hDcov v with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h))
        (by omega) h02
    · by_cases h12 : D1.card ≤ D2.card
      · exact mk D1 D2 D0 hD1cl hD2cl hD0cl hd12 hd01.symm hd02.symm
          (fun v => by rcases hDcov v with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h))
          h12 (by omega)
      · exact mk D2 D1 D0 hD2cl hD1cl hD0cl hd12.symm hd02.symm hd01.symm
          (fun v => by rcases hDcov v with h | h | h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h); exact Or.inl h)
          (by omega) (by omega)

private lemma main_theorem [Nonempty V] {A : V → V → Prop} [DecidableRel A] {r : ℕ}
    (hr : 0 < r) (hirr : ∀ x, ¬ A x x) (hdeg : ∀ v, r ≤ (Out A v).card)
    (h2 : ¬ Cycle A 2) (h3 : ¬ Cycle A 3) (hV : Fintype.card V ≤ 3 * r)
    {K1 K2 K3 : Finset V} (hK1 : IsClique A K1) (hK2 : IsClique A K2) (hK3 : IsClique A K3)
    (hKcov : ∀ v : V, v ∈ K1 ∨ v ∈ K2 ∨ v ∈ K3) :
    10 ≤ r ∧
    ∃ (C : Fin 3 → Finset V) (s : Fin 3 → V),
      (∀ i, IsClique A (C i)) ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
      (∀ v : V, ∃ i, v ∈ C i) ∧
      (C 0).card ≤ (C 1).card ∧ (C 1).card ≤ (C 2).card ∧
      (∀ i, s i ∈ C i ∧ ∀ u ∈ C i, u ≠ s i → A u (s i)) ∧
      (∀ i j, i ≠ j → ¬ A (s i) (s j)) ∧
      (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
        let p : ℕ := (Out A (s k) ∩ C i).card
        let q : ℕ := (Out A (s k) ∩ C j).card
        let ov : ℕ := (Out A (s i) ∩ Out A (s j) ∩ C k).card
        4 * ov ≤ r ∧ 7 * r ≤ 4 * ((C i).card + (C j).card) ∧
        (2 * r ≤ (C i).card + (C j).card ∨
          (1 ≤ p ∧ 1 ≤ q ∧
            2 * r + 2 * p + q ≤ 2 * ((C i).card + (C j).card) ∧
            2 * r + p + 2 * q ≤ 2 * ((C i).card + (C j).card)))) ∧
      (Out A (s 1) ∩ Out A (s 2) ∩ C 0).card = 0 ∧
      3 ≤ (Out A (s 0) ∩ Out A (s 2) ∩ C 1).card + (Out A (s 0) ∩ Out A (s 1) ∩ C 2).card ∧
      r ≤ 2 * (C 0).card ∧ (C 0).card < r ∧ r < (C 2).card ∧ 4 * (C 2).card ≤ 5 * r := by
  obtain ⟨C, hCcl, hCdisj, hCcov, hC01, hC12⟩ :=
    ordered_partition_of_three_cliques hK1 hK2 hK3 hKcov
  have hCcov3 : ∀ v : V, v ∈ C 0 ∨ v ∈ C 1 ∨ v ∈ C 2 := fun v => by
    obtain ⟨i, hi⟩ := hCcov v
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  have hCsum : (C 0).card + (C 1).card + (C 2).card = Fintype.card V := by
    have hun : C 0 ∪ C 1 ∪ C 2 = Finset.univ := by
      ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
      rcases hCcov3 v with h | h | h; exact Or.inl (Or.inl h); exact Or.inl (Or.inr h); exact Or.inr h
    have hd : Disjoint (C 0 ∪ C 1) (C 2) :=
      Finset.disjoint_union_left.mpr ⟨hCdisj 0 2 (by decide), hCdisj 1 2 (by decide)⟩
    rw [← Finset.card_union_of_disjoint (hCdisj 0 1 (by decide)),
        ← Finset.card_union_of_disjoint hd, hun, Finset.card_univ]
  have hCne : ∀ i : Fin 3, (C i).Nonempty := fun i => by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    match i with
    | 0 =>
      exact two_clique_impossible hr hirr hdeg h2 h3 hV
        (hCcl 1) (hCcl 2) (hCdisj 1 2 (by decide))
        (fun v => by rcases hCcov3 v with h | h | h; rw [hemp] at h; exact False.elim (Finset.notMem_empty v h); exact Or.inl h; exact Or.inr h)
    | 1 =>
      exact two_clique_impossible hr hirr hdeg h2 h3 hV
        (hCcl 0) (hCcl 2) (hCdisj 0 2 (by decide))
        (fun v => by rcases hCcov3 v with h | h | h; exact Or.inl h; rw [hemp] at h; exact False.elim (Finset.notMem_empty v h); exact Or.inr h)
    | 2 =>
      exact two_clique_impossible hr hirr hdeg h2 h3 hV
        (hCcl 0) (hCcl 1) (hCdisj 0 1 (by decide))
        (fun v => by rcases hCcov3 v with h | h | h; exact Or.inl h; exact Or.inr h; rw [hemp] at h; exact False.elim (Finset.notMem_empty v h))
  have hs_ex : ∀ i : Fin 3, ∃ s ∈ C i, ∀ u ∈ C i, u ≠ s → A u s := fun i =>
    exists_sink_of_clique hirr h2 h3 (hCcl i) (hCne i)
  choose s hs_mem hs_sink using hs_ex
  have hno_sink_edge : ∀ i j : Fin 3, i ≠ j → ¬ A (s i) (s j) := fun i j hij hAij => by
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
    · exact no_edge_between_sinks hr hirr hdeg h2 h3 hV
        (hCcl 0) (hCcl 1) (hCcl 2) (hCdisj 0 1 (by decide)) (hCdisj 0 2 (by decide)) (hCdisj 1 2 (by decide))
        hCcov3 (hs_mem 0) (hs_sink 0) (hs_mem 1) (hs_sink 1) (hs_mem 2) (hs_sink 2) hAij
    · exact no_edge_between_sinks hr hirr hdeg h2 h3 hV
        (hCcl 0) (hCcl 2) (hCcl 1) (hCdisj 0 2 (by decide)) (hCdisj 0 1 (by decide)) (hCdisj 2 1 (by decide))
        (fun v => by rcases hCcov3 v with h | h | h; exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h))
        (hs_mem 0) (hs_sink 0) (hs_mem 2) (hs_sink 2) (hs_mem 1) (hs_sink 1) hAij
    · exact no_edge_between_sinks hr hirr hdeg h2 h3 hV
        (hCcl 1) (hCcl 0) (hCcl 2) (hCdisj 1 0 (by decide)) (hCdisj 1 2 (by decide)) (hCdisj 0 2 (by decide))
        (fun v => by rcases hCcov3 v with h | h | h; exact Or.inr (Or.inl h); exact Or.inl h; exact Or.inr (Or.inr h))
        (hs_mem 1) (hs_sink 1) (hs_mem 0) (hs_sink 0) (hs_mem 2) (hs_sink 2) hAij
    · exact no_edge_between_sinks hr hirr hdeg h2 h3 hV
        (hCcl 1) (hCcl 2) (hCcl 0) (hCdisj 1 2 (by decide)) (hCdisj 1 0 (by decide)) (hCdisj 2 0 (by decide))
        (fun v => by rcases hCcov3 v with h | h | h; exact Or.inr (Or.inr h); exact Or.inl h; exact Or.inr (Or.inl h))
        (hs_mem 1) (hs_sink 1) (hs_mem 2) (hs_sink 2) (hs_mem 0) (hs_sink 0) hAij
    · exact no_edge_between_sinks hr hirr hdeg h2 h3 hV
        (hCcl 2) (hCcl 0) (hCcl 1) (hCdisj 2 0 (by decide)) (hCdisj 2 1 (by decide)) (hCdisj 0 1 (by decide))
        (fun v => by rcases hCcov3 v with h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h); exact Or.inl h)
        (hs_mem 2) (hs_sink 2) (hs_mem 0) (hs_sink 0) (hs_mem 1) (hs_sink 1) hAij
    · exact no_edge_between_sinks hr hirr hdeg h2 h3 hV
        (hCcl 2) (hCcl 1) (hCcl 0) (hCdisj 2 1 (by decide)) (hCdisj 2 0 (by decide)) (hCdisj 1 0 (by decide))
        (fun v => by rcases hCcov3 v with h | h | h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h); exact Or.inl h)
        (hs_mem 2) (hs_sink 2) (hs_mem 1) (hs_sink 1) (hs_mem 0) (hs_sink 0) hAij
  have hcov_perm : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → ∀ v : V, v ∈ C i ∨ v ∈ C j ∨ v ∈ C k := by
    intro i j k hij hik hjk v
    obtain ⟨m, hm⟩ := hCcov v
    have : m = i ∨ m = j ∨ m = k := by omega
    rcases this with rfl | rfl | rfl
    · exact Or.inl hm
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr hm)
  have hpair_all : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      let p := (Out A (s k) ∩ C i).card
      let q := (Out A (s k) ∩ C j).card
      let ov := (Out A (s i) ∩ Out A (s j) ∩ C k).card
      r ≤ p + q ∧ (ov = 0 ∨ r + ov ≤ (C k).card) ∧
      4 * ov ≤ r ∧ 7 * r ≤ 4 * ((C i).card + (C j).card) ∧
      (2 * r ≤ (C i).card + (C j).card ∨
        (1 ≤ p ∧ 1 ≤ q ∧
          2 * r + 2 * p + q ≤ 2 * ((C i).card + (C j).card) ∧
          2 * r + p + 2 * q ≤ 2 * ((C i).card + (C j).card))) := by
    intro i j k hij hik hjk
    have hpb := pair_sink_bounds hr hirr hdeg h2 h3
      (hCcl i) (hCcl j) (hCdisj i j hij) (hCdisj i k hik) (hCdisj j k hjk)
      (hcov_perm i j k hij hik hjk) (hs_mem k) (hs_sink k)
    have hov := overlap_card_bound hirr hdeg h2 h3 (hCcl k)
      (hcov_perm i j k hij hik hjk) (hs_mem i) (hs_sink i) (hs_mem j) (hs_sink j)
    have hsum_ijk : (C i).card + (C j).card + (C k).card = Fintype.card V := by
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
      have hj : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> simp
      have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
        rcases hk with rfl | rfl | rfl
      all_goals try exact False.elim (hij rfl)
      all_goals try exact False.elim (hik rfl)
      all_goals try exact False.elim (hjk rfl)
      all_goals omega
    refine ⟨hpb.1, hov, ?_, hpb.2.1, hpb.2.2⟩
    have h7 := hpb.2.1
    rcases hov with h | h <;> omega
  have hp012 := hpair_all 0 1 2 (by decide) (by decide) (by decide)
  have hp021 := hpair_all 0 2 1 (by decide) (by decide) (by decide)
  have hp120 := hpair_all 1 2 0 (by decide) (by decide) (by decide)
  have hinc_exc : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
      (Out A (s i) ∩ C k).card + (Out A (s j) ∩ C k).card ≤
      ((C k).card - 1) + (Out A (s i) ∩ Out A (s j) ∩ C k).card := by
    intro i j k _ hik hjk
    have hsi_sub : Out A (s i) ∩ C k ⊆ (C k).erase (s k) := by
      intro v hv
      refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_inter.mp hv).2⟩
      intro heq; subst heq; exact hno_sink_edge i k hik (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2
    have hsj_sub : Out A (s j) ∩ C k ⊆ (C k).erase (s k) := by
      intro v hv
      refine Finset.mem_erase.mpr ⟨?_, (Finset.mem_inter.mp hv).2⟩
      intro heq; subst heq; exact hno_sink_edge j k hjk (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2
    have hun := Finset.card_union_add_card_inter (Out A (s i) ∩ C k) (Out A (s j) ∩ C k)
    have hcardU := Finset.card_le_card (Finset.union_subset hsi_sub hsj_sub)
    rw [Finset.card_erase_of_mem (hs_mem k)] at hcardU
    have hinter : (Out A (s i) ∩ C k) ∩ (Out A (s j) ∩ C k) = Out A (s i) ∩ Out A (s j) ∩ C k := by
      ext v; simp only [Finset.mem_inter]; exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, _⟩⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, ⟨h3, h2⟩⟩⟩
    rw [hinter] at hun
    omega
  have hie0 := hinc_exc 1 2 0 (by decide) (by decide) (by decide)
  have hie1 := hinc_exc 0 2 1 (by decide) (by decide) (by decide)
  have hie2 := hinc_exc 0 1 2 (by decide) (by decide) (by decide)
  have hpos0 : 1 ≤ (C 0).card := Finset.card_pos.mpr (hCne 0)
  have hpos1 : 1 ≤ (C 1).card := Finset.card_pos.mpr (hCne 1)
  have hpos2 : 1 ≤ (C 2).card := Finset.card_pos.mpr (hCne 2)
  have hov0_zero : (Out A (s 1) ∩ Out A (s 2) ∩ C 0).card = 0 := by
    rcases hp120.2.1 with h | h <;> omega
  have hov12_ge3 : 3 ≤ (Out A (s 0) ∩ Out A (s 2) ∩ C 1).card + (Out A (s 0) ∩ Out A (s 1) ∩ C 2).card := by
    have := hp012.1; have := hp021.1; have := hp120.1
    omega
  have hC2_gt : r < (C 2).card := by
    rcases hp021.2.1 with h1 | h1 <;> rcases hp012.2.1 with h2' | h2' <;> omega
  have hC0_lt : (C 0).card < r := by
    rcases hp021.2.1 with h1 | h1 <;> rcases hp012.2.1 with h2' | h2' <;> omega
  have h4C2 : 4 * (C 2).card ≤ 5 * r := by
    have := hp012.2.2.2.1
    omega
  have hr_le_2C0 : r ≤ 2 * (C 0).card := by
    have := hp012.2.2.2.1
    omega
  have hie0' : (Out A (s 1) ∩ C 0).card + (Out A (s 2) ∩ C 0).card ≤ (C 0).card - 1 := by omega
  have hr10 : 10 ≤ r :=
    r_ge_ten hC01 hC12 (by omega) hp120.1 hp021.1 hp012.1 hie0' hie1 hie2
      hp021.2.1 hp012.2.1 hp012.2.2.2.2 hp021.2.2.2.2 hp120.2.2.2.2 hpos0 hpos1 hpos2
  refine ⟨hr10, C, s, hCcl, hCdisj, hCcov, hC01, hC12,
    fun i => ⟨hs_mem i, hs_sink i⟩, hno_sink_edge, ?_,
    hov0_zero, hov12_ge3, hr_le_2C0, hC0_lt, hC2_gt, h4C2⟩
  intro i j k hij hik hjk
  have hp := hpair_all i j k hij hik hjk
  exact ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩

end Digraph

end ThreeCliqueTSProof

theorem Conjectures.CaccettaHaggkvist.ThreeCliqueTriangleStructure : (by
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
    let ThreeCliques : Rel → Prop := fun A =>
      ∃ K1 K2 K3 : Finset V, IsClique A K1 ∧ IsClique A K2 ∧ IsClique A K3 ∧
        ∀ v : V, v ∈ K1 ∨ v ∈ K2 ∨ v ∈ K3
    let StructuredThreeClique : Rel → ℕ → Prop := fun A r =>
      ∃ (C : Fin 3 → Finset V) (s : Fin 3 → V),
        (∀ i, IsClique A (C i)) ∧
        (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧
        (∀ v : V, ∃ i, v ∈ C i) ∧
        (C 0).card ≤ (C 1).card ∧ (C 1).card ≤ (C 2).card ∧
        (∀ i, s i ∈ C i ∧ ∀ u ∈ C i, u ≠ s i → A u (s i)) ∧
        (∀ i j, i ≠ j → ¬ A (s i) (s j)) ∧
        (∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
          let p : ℕ := (Out A (s k) ∩ C i).card
          let q : ℕ := (Out A (s k) ∩ C j).card
          let ov : ℕ := (Out A (s i) ∩ Out A (s j) ∩ C k).card
          4 * ov ≤ r ∧ 7 * r ≤ 4 * ((C i).card + (C j).card) ∧
          (2 * r ≤ (C i).card + (C j).card ∨
            (1 ≤ p ∧ 1 ≤ q ∧
              2 * r + 2 * p + q ≤ 2 * ((C i).card + (C j).card) ∧
              2 * r + p + 2 * q ≤ 2 * ((C i).card + (C j).card)))) ∧
        (Out A (s 1) ∩ Out A (s 2) ∩ C 0).card = 0 ∧
        3 ≤ (Out A (s 0) ∩ Out A (s 2) ∩ C 1).card + (Out A (s 0) ∩ Out A (s 1) ∩ C 2).card ∧
        r ≤ 2 * (C 0).card ∧ (C 0).card < r ∧ r < (C 2).card ∧ 4 * (C 2).card ≤ 5 * r
    ∀ A r, Prem A r → ¬ Cycle A 2 → ¬ Cycle A 3 → Fintype.card V ≤ 3 * r → ThreeCliques A →
      10 ≤ r ∧ StructuredThreeClique A r) := by
  classical
  intro V _ _ Rel Out Cycle Prem IsClique ThreeCliques StructuredThreeClique
    A r hprem h2 h3 hV h3cl
  obtain ⟨hr, hirr, hdeg⟩ := hprem
  obtain ⟨K1, K2, K3, hK1, hK2, hK3, hKcov⟩ := h3cl
  exact ThreeCliqueTSProof.main_theorem hr hirr hdeg h2 h3 hV hK1 hK2 hK3 hKcov
