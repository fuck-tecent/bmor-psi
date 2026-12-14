import Mathlib
import Conjectures.Vizing.ArbitraryCenterPartitionLedger

namespace Conjectures.Vizing.ReservationAux

open Finset
open scoped Classical

private lemma dom_pos_and_le_card {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    {k : ℕ} (hk : IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧
      ∀ x ∈ (Finset.univ : Finset V), ∃ g ∈ S, g = x ∨ G.Adj g x} k) :
    1 ≤ k ∧ k ≤ Fintype.card V := by
  constructor
  · obtain ⟨S, hScard, hScov⟩ := hk.1
    obtain ⟨x0⟩ := ‹Nonempty V›
    obtain ⟨g, hgS, _⟩ := hScov x0 (Finset.mem_univ x0)
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨g, hgS⟩
    omega
  · have huniv : Fintype.card V ∈ {m : ℕ | ∃ S : Finset V, S.card = m ∧
        ∀ x ∈ (Finset.univ : Finset V), ∃ g ∈ S, g = x ∨ G.Adj g x} :=
      ⟨Finset.univ, Finset.card_univ, fun x _ => ⟨x, Finset.mem_univ x, Or.inl rfl⟩⟩
    exact hk.2 huniv

private lemma pack_le_dom {V : Type} [Fintype V] (G : SimpleGraph V)
    {k u : ℕ}
    (hk : IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧
      ∀ x ∈ (Finset.univ : Finset V), ∃ g ∈ S, g = x ∨ G.Adj g x} k)
    (hu : IsGreatest {m : ℕ | ∃ P : Finset V, P.card = m ∧
      ∀ g ∈ P, ∀ x ∈ P, g ≠ x →
        Disjoint (Finset.univ.filter fun y => y = g ∨ G.Adj y g)
                 (Finset.univ.filter fun y => y = x ∨ G.Adj y x)} u) :
    u ≤ k := by
  obtain ⟨S, hScard, hScov⟩ := hk.1
  obtain ⟨P, hPcard, hPpack⟩ := hu.1
  have hf : ∀ g ∈ P, ∃ s ∈ S, s = g ∨ G.Adj s g := fun g _ => hScov g (Finset.mem_univ g)
  choose f hfS hfadj using hf
  have hle : P.card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (fun g => if hg : g ∈ P then f g hg else g) ?_ ?_
    · intro g hg
      have hg' : g ∈ P := hg
      simp only [Finset.mem_coe, hg', ↓reduceDIte]
      exact hfS g hg'
    · intro g1 hg1 g2 hg2 heq
      have hg1' : g1 ∈ P := hg1
      have hg2' : g2 ∈ P := hg2
      simp only [hg1', hg2', ↓reduceDIte] at heq
      by_contra hne
      have hdisj := hPpack g1 hg1' g2 hg2' hne
      have h1 : f g1 hg1' ∈ Finset.univ.filter (fun y => y = g1 ∨ G.Adj y g1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfadj g1 hg1'⟩
      have h2 : f g1 hg1' ∈ Finset.univ.filter (fun y => y = g2 ∨ G.Adj y g2) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq ▸ hfadj g2 hg2'⟩
      exact Finset.disjoint_left.mp hdisj h1 h2
  omega

private lemma exists_max_indep {W : Type} (H : SimpleGraph W) (M : Finset W) :
    ∃ I ⊆ M, (∀ h1 ∈ I, ∀ h2 ∈ I, ¬ H.Adj h1 h2) ∧
      (∀ h ∈ M, ∃ h' ∈ I, h' = h ∨ H.Adj h' h) := by
  let isInd : Finset W → Prop := fun I => ∀ h1 ∈ I, ∀ h2 ∈ I, ¬ H.Adj h1 h2
  let F := M.powerset.filter isInd
  have hFne : F.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset M, by simp [isInd]⟩⟩
  obtain ⟨I, hIF, hImax⟩ := Finset.exists_max_image F Finset.card hFne
  have hIM : I ⊆ M := Finset.mem_powerset.mp (Finset.mem_filter.mp hIF).1
  have hIind : isInd I := (Finset.mem_filter.mp hIF).2
  refine ⟨I, hIM, hIind, ?_⟩
  intro h hhM
  by_contra hnocov
  push Not at hnocov
  have hhI : h ∉ I := fun hmem => (hnocov h hmem).1 rfl
  have hinsF : insert h I ∈ F := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hhM hIM), ?_⟩
    intro h1 hh1 h2 hh2 hadj
    simp only [Finset.mem_insert] at hh1 hh2
    rcases hh1 with h1h | hh1 <;> rcases hh2 with h2h | hh2
    · exact H.loopless.irrefl _ (h1h ▸ h2h ▸ hadj)
    · exact (hnocov h2 hh2).2 (h1h ▸ hadj).symm
    · exact (hnocov h1 hh1).2 (h2h ▸ hadj)
    · exact hIind h1 hh1 h2 hh2 hadj
  have hle := hImax (insert h I) hinsF
  rw [Finset.card_insert_of_notMem hhI] at hle
  omega

private lemma two_gamma_le_card_add_u {V : Type} [Fintype V] (G : SimpleGraph V)
    {u : ℕ}
    (hu : IsGreatest {m : ℕ | ∃ P : Finset V, P.card = m ∧
      ∀ g ∈ P, ∀ x ∈ P, g ≠ x →
        Disjoint (Finset.univ.filter fun y => y = g ∨ G.Adj y g)
                 (Finset.univ.filter fun y => y = x ∨ G.Adj y x)} u) :
    ∀ (R : Finset V) (r : ℕ),
      IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧ ∀ x ∈ R, ∃ g ∈ S, g = x ∨ G.Adj g x} r →
      2 * r ≤ R.card + u := by
  intro R
  induction hn : R.card using Nat.strong_induction_on generalizing R with
  | ind n ih =>
    intro r hr
    by_cases hpack : ∀ g ∈ R, ∀ x ∈ R, g ≠ x →
        Disjoint (Finset.univ.filter fun y => y = g ∨ G.Adj y g)
                 (Finset.univ.filter fun y => y = x ∨ G.Adj y x)
    · have hrle : r ≤ R.card := hr.2 ⟨R, rfl, fun x hx => ⟨x, hx, Or.inl rfl⟩⟩
      have hRleu : R.card ≤ u := hu.2 ⟨R, rfl, hpack⟩
      omega
    · push Not at hpack
      obtain ⟨x, hxR, y, hyR, hxy, hndisj⟩ := hpack
      rw [Finset.not_disjoint_iff] at hndisj
      obtain ⟨w, hwx, hwy⟩ := hndisj
      have hwx' : w = x ∨ G.Adj w x := (Finset.mem_filter.mp hwx).2
      have hwy' : w = y ∨ G.Adj w y := (Finset.mem_filter.mp hwy).2
      let R' := (R.erase x).erase y
      have hyR1 : y ∈ R.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyR⟩
      have hR'card : R'.card + 2 = R.card := by
        have h1 : (R.erase x).card + 1 = R.card := Finset.card_erase_add_one hxR
        have h2 : R'.card + 1 = (R.erase x).card := Finset.card_erase_add_one hyR1
        omega
      let Tset := {m : ℕ | ∃ S : Finset V, S.card = m ∧ ∀ z ∈ R', ∃ g ∈ S, g = z ∨ G.Adj g z}
      have hTne : Tset.Nonempty := ⟨R'.card, R', rfl, fun z hz => ⟨z, hz, Or.inl rfl⟩⟩
      let r' := sInf Tset
      have hr' : IsLeast Tset r' := ⟨Nat.sInf_mem hTne, fun _ hm => Nat.sInf_le hm⟩
      have hih := ih R'.card (by omega) R' rfl r' hr'
      obtain ⟨S', hS'card, hS'cov⟩ := hr'.1
      have hcovR : ∀ z ∈ R, ∃ g ∈ insert w S', g = z ∨ G.Adj g z := by
        intro z hzR
        by_cases hzx : z = x
        · exact ⟨w, Finset.mem_insert_self w S', hzx ▸ hwx'⟩
        · by_cases hzy : z = y
          · exact ⟨w, Finset.mem_insert_self w S', hzy ▸ hwy'⟩
          · have hzR' : z ∈ R' :=
              Finset.mem_erase.mpr ⟨hzy, Finset.mem_erase.mpr ⟨hzx, hzR⟩⟩
            obtain ⟨g, hgS', hgz⟩ := hS'cov z hzR'
            exact ⟨g, Finset.mem_insert_of_mem hgS', hgz⟩
      have hrle : r ≤ (insert w S').card := hr.2 ⟨insert w S', rfl, hcovR⟩
      have hinsle : (insert w S').card ≤ r' + 1 := by
        calc (insert w S').card ≤ S'.card + 1 := Finset.card_insert_le w S'
        _ = r' + 1 := by rw [hS'card]
      omega

private lemma reservation_nat {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset (V × W))
    (hdom : ∀ x : V × W, ∃ y ∈ D, y = x ∨ (G.boxProd H).Adj y x)
    {k l u : ℕ}
    (hk : IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧
      ∀ x ∈ (Finset.univ : Finset V), ∃ g ∈ S, g = x ∨ G.Adj g x} k)
    (hl : IsLeast {m : ℕ | ∃ S : Finset W, S.card = m ∧
      ∀ y ∈ (Finset.univ : Finset W), ∃ h ∈ S, h = y ∨ H.Adj h y} l)
    (hu : IsGreatest {m : ℕ | ∃ P : Finset V, P.card = m ∧
      ∀ g ∈ P, ∀ x ∈ P, g ≠ x →
        Disjoint (Finset.univ.filter fun y => y = g ∨ G.Adj y g)
                 (Finset.univ.filter fun y => y = x ∨ G.Adj y x)} u) :
    u * l ≤ D.card ∧
    ∀ (i : ℕ) (S : Finset W),
      (∀ h : W, (S ∩ Finset.univ.filter (fun y : W => y = h ∨ H.Adj y h)).card ≤ i) →
      S.card * (k - u) ≤ i * (D.card - u * l) := by
  let NG : V → Finset V := fun g => Finset.univ.filter (fun x : V => x = g ∨ G.Adj x g)
  let NH : W → Finset W := fun h => Finset.univ.filter (fun y : W => y = h ∨ H.Adj y h)
  obtain ⟨P, hPcard, hPpack⟩ := hu.1
  let C : V → Finset W := fun g => Finset.univ.filter (fun h : W => (g, h) ∈ D)
  let M : V → Finset W := fun g => Finset.univ \ (C g).biUnion NH
  have hIex : ∀ g : V, ∃ I ⊆ M g, (∀ h1 ∈ I, ∀ h2 ∈ I, ¬ H.Adj h1 h2) ∧
      (∀ h ∈ M g, ∃ h' ∈ I, h' = h ∨ H.Adj h' h) :=
    fun g => exists_max_indep H (M g)
  choose I hIM hIind hIcov using hIex
  have hw_ex : ∀ (g : V) (h : W), h ∈ I g → ∃ g' : V, g' ≠ g ∧ G.Adj g' g ∧ (g', h) ∈ D := by
    intro g h hhI
    have hhM : h ∈ M g := hIM g hhI
    have hnotC : h ∉ (C g).biUnion NH := (Finset.mem_sdiff.mp hhM).2
    obtain ⟨⟨g', h'⟩, hmemD, hadj⟩ := hdom (g, h)
    rcases hadj with heq | hbox
    · have hg' : g' = g := congrArg Prod.fst heq
      have hh' : h' = h := congrArg Prod.snd heq
      exfalso
      apply hnotC
      exact Finset.mem_biUnion.mpr
        ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ h, hg' ▸ hh' ▸ hmemD⟩,
         Finset.mem_filter.mpr ⟨Finset.mem_univ h, Or.inl rfl⟩⟩
    · rw [SimpleGraph.boxProd_adj] at hbox
      rcases hbox with ⟨hGadj, hh'⟩ | ⟨hHadj, hg'⟩
      · exact ⟨g', hGadj.ne, hGadj, by dsimp only at hh'; rw [← hh']; exact hmemD⟩
      · exfalso
        apply hnotC
        exact Finset.mem_biUnion.mpr
          ⟨h', Finset.mem_filter.mpr ⟨Finset.mem_univ h', by dsimp only at hg'; rw [← hg']; exact hmemD⟩,
           Finset.mem_filter.mpr ⟨Finset.mem_univ h, Or.inr hHadj.symm⟩⟩
  let wg : ∀ (g : V) (h : W), V := fun g h =>
    if hh : h ∈ I g then (hw_ex g h hh).choose else g
  have hwg_spec : ∀ (g : V) (h : W) (hh : h ∈ I g),
      wg g h ≠ g ∧ G.Adj (wg g h) g ∧ (wg g h, h) ∈ D := by
    intro g h hh
    simp only [wg, hh, ↓reduceDIte]
    exact (hw_ex g h hh).choose_spec
  let Rrow : V → Finset (V × W) := fun g => (C g).image (fun h => (g, h))
  let Rshell : V → Finset (V × W) := fun g => (I g).image (fun h => (wg g h, h))
  let Res : V → Finset (V × W) := fun g => Rrow g ∪ Rshell g
  have hRes_sub_D : ∀ g, Res g ⊆ D := by
    intro g z hz
    simp only [Res, Rrow, Rshell, Finset.mem_union, Finset.mem_image] at hz
    rcases hz with ⟨h, hhC, rfl⟩ | ⟨h, hhI, rfl⟩
    · exact (Finset.mem_filter.mp hhC).2
    · exact (hwg_spec g h hhI).2.2
  have hRes_fst : ∀ g z, z ∈ Res g → z.1 ∈ NG g := by
    intro g z hz
    simp only [Res, Rrow, Rshell, Finset.mem_union, Finset.mem_image] at hz
    rcases hz with ⟨h, _, rfl⟩ | ⟨h, hhI, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr (hwg_spec g h hhI).2.1⟩
  have hRes_disj_parts : ∀ g, Disjoint (Rrow g) (Rshell g) := by
    intro g
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Rrow, Rshell, Finset.mem_image] at hz1 hz2
    obtain ⟨h1, _, rfl⟩ := hz1
    obtain ⟨h2, hh2I, heq⟩ := hz2
    have hf : wg g h2 = g := congrArg Prod.fst heq
    exact (hwg_spec g h2 hh2I).1 hf
  have hRes_card : ∀ g, l ≤ (Res g).card := by
    intro g
    have hcovH : ∀ y ∈ (Finset.univ : Finset W), ∃ h ∈ C g ∪ I g, h = y ∨ H.Adj h y := by
      intro y _
      by_cases hy : y ∈ (C g).biUnion NH
      · obtain ⟨h, hhC, hyNH⟩ := Finset.mem_biUnion.mp hy
        have hy' := (Finset.mem_filter.mp hyNH).2
        refine ⟨h, Finset.mem_union_left _ hhC, ?_⟩
        rcases hy' with rfl | hH
        · exact Or.inl rfl
        · exact Or.inr hH.symm
      · have hyM : y ∈ M g := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
        obtain ⟨h', hh'I, h'y⟩ := hIcov g y hyM
        exact ⟨h', Finset.mem_union_right _ hh'I, h'y⟩
    have hl_le : l ≤ (C g ∪ I g).card := hl.2 ⟨C g ∪ I g, rfl, hcovH⟩
    have hunion : (C g ∪ I g).card ≤ (C g).card + (I g).card := Finset.card_union_le (C g) (I g)
    have hRrow_card : (Rrow g).card = (C g).card :=
      Finset.card_image_of_injective (C g) (fun _ _ h => congrArg Prod.snd h)
    have hRshell_card : (Rshell g).card = (I g).card :=
      Finset.card_image_of_injective (I g) (fun _ _ h => congrArg Prod.snd h)
    have hcard : (Res g).card = (C g).card + (I g).card := by
      rw [Finset.card_union_of_disjoint (hRes_disj_parts g), hRrow_card, hRshell_card]
    omega
  let ResAll : Finset (V × W) := P.biUnion Res
  have hResAll_sub : ResAll ⊆ D := by
    intro z hz
    obtain ⟨g, _, hzg⟩ := Finset.mem_biUnion.mp hz
    exact hRes_sub_D g hzg
  have hRes_pw_disj : Set.PairwiseDisjoint (P : Set V) Res := by
    intro g1 hg1 g2 hg2 hne
    change Disjoint (Res g1) (Res g2)
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    exact Finset.disjoint_left.mp (hPpack g1 hg1 g2 hg2 hne) (hRes_fst g1 z hz1) (hRes_fst g2 z hz2)
  have hResAll_card : u * l ≤ ResAll.card := by
    rw [Finset.card_biUnion hRes_pw_disj]
    calc u * l = ∑ _g ∈ P, l := by rw [Finset.sum_const, smul_eq_mul, hPcard]
      _ ≤ ∑ g ∈ P, (Res g).card := Finset.sum_le_sum (fun g _ => hRes_card g)
  have hul_le_D : u * l ≤ D.card := le_trans hResAll_card (Finset.card_le_card hResAll_sub)
  refine ⟨hul_le_D, ?_⟩
  let Free : Finset (V × W) := D \ ResAll
  have hFree_card : Free.card ≤ D.card - u * l := by
    rw [Finset.card_sdiff_of_subset hResAll_sub]
    omega
  have hblock_free : ∀ h : W, k - u ≤ (Free.filter (fun z => z.2 ∈ NH h)).card := by
    intro h
    let Bh := Free.filter (fun z => z.2 ∈ NH h)
    let Xh := Bh.image Prod.fst
    let fh : V → V := fun g => if h ∈ I g then wg g h else g
    let Sh := Xh ∪ P.image fh
    have hSh_cov : ∀ x ∈ (Finset.univ : Finset V), ∃ g ∈ Sh, g = x ∨ G.Adj g x := by
      intro x _
      obtain ⟨⟨g', y⟩, hmemD, hdomxy⟩ := hdom (x, h)
      have hyNH : y ∈ NH h := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
        rcases hdomxy with heq | hbox
        · exact Or.inl (congrArg Prod.snd heq)
        · rw [SimpleGraph.boxProd_adj] at hbox
          rcases hbox with ⟨_, hyh⟩ | ⟨hH, _⟩
          · exact Or.inl hyh
          · exact Or.inr hH
      have hg'x : g' = x ∨ G.Adj g' x := by
        rcases hdomxy with heq | hbox
        · exact Or.inl (congrArg Prod.fst heq)
        · rw [SimpleGraph.boxProd_adj] at hbox
          rcases hbox with ⟨hG, _⟩ | ⟨_, hgx⟩
          · exact Or.inr hG
          · exact Or.inl hgx
      by_cases hres : (g', y) ∈ ResAll
      · obtain ⟨g, hgP, hzg⟩ := Finset.mem_biUnion.mp hres
        refine ⟨fh g, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨g, hgP, rfl⟩), ?_⟩
        by_cases hhI : h ∈ I g
        · simp only [fh, hhI, ↓reduceIte]
          simp only [Res, Rrow, Rshell, Finset.mem_union, Finset.mem_image] at hzg
          rcases hzg with ⟨y', hy'C, heq⟩ | ⟨y', hy'I, heq⟩
          · exfalso
            have hyy' : y' = y := congrArg Prod.snd heq
            have hnotC : h ∉ (C g).biUnion NH := (Finset.mem_sdiff.mp (hIM g hhI)).2
            apply hnotC
            refine Finset.mem_biUnion.mpr ⟨y', hy'C, ?_⟩
            have hy' := (Finset.mem_filter.mp (hyy' ▸ hyNH)).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, ?_⟩
            rcases hy' with rfl | hH
            · exact Or.inl rfl
            · exact Or.inr hH.symm
          · have hyy' : y' = y := congrArg Prod.snd heq
            have hg'w : wg g y' = g' := congrArg Prod.fst heq
            have hy'eq : y' = h := by
              have hy' := (Finset.mem_filter.mp (hyy' ▸ hyNH)).2
              rcases hy' with rfl | hH
              · rfl
              · exact (hIind g y' hy'I h hhI hH).elim
            rw [← hy'eq, hg'w]
            exact hg'x
        · simp only [fh, hhI, ↓reduceIte]
          simp only [Res, Rrow, Rshell, Finset.mem_union, Finset.mem_image] at hzg
          rcases hzg with ⟨y', _, heq⟩ | ⟨y', hy'I, heq⟩
          · have hg'g : g = g' := congrArg Prod.fst heq
            rw [hg'g]
            exact hg'x
          · have hyy' : y' = y := congrArg Prod.snd heq
            have hg'w : wg g y' = g' := congrArg Prod.fst heq
            have hyne : y ≠ h := fun hyeq => hhI (by rw [← hyeq, ← hyy']; exact hy'I)
            have hg'eqx : g' = x := by
              rcases hdomxy with heq' | hbox
              · exact (hyne (congrArg Prod.snd heq')).elim
              · rw [SimpleGraph.boxProd_adj] at hbox
                rcases hbox with ⟨_, hyh⟩ | ⟨_, hgx⟩
                · exact (hyne hyh).elim
                · exact hgx
            rw [← hg'eqx, ← hg'w]
            exact Or.inr (hwg_spec g y' hy'I).2.1.symm
      · have hmemFree : (g', y) ∈ Free := Finset.mem_sdiff.mpr ⟨hmemD, hres⟩
        have hmemBh : (g', y) ∈ Bh := Finset.mem_filter.mpr ⟨hmemFree, hyNH⟩
        exact ⟨g', Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(g', y), hmemBh, rfl⟩), hg'x⟩
    have hkle : k ≤ Sh.card := hk.2 ⟨Sh, rfl, hSh_cov⟩
    have hShle : Sh.card ≤ Xh.card + (P.image fh).card := Finset.card_union_le Xh (P.image fh)
    have hXhle : Xh.card ≤ Bh.card := Finset.card_image_le
    have hPle : (P.image fh).card ≤ P.card := Finset.card_image_le
    change k - u ≤ Bh.card
    omega
  intro i S hS
  have hNH_symm : ∀ a b : W, a ∈ NH b ↔ b ∈ NH a := by
    intro a b
    simp only [NH, Finset.mem_filter, Finset.mem_univ, true_and]
    exact or_congr eq_comm (H.adj_comm a b)
  have hsum1 : S.card * (k - u) ≤ ∑ s ∈ S, (Free.filter (fun z => z.2 ∈ NH s)).card := by
    calc S.card * (k - u) = ∑ _s ∈ S, (k - u) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ s ∈ S, (Free.filter (fun z => z.2 ∈ NH s)).card :=
        Finset.sum_le_sum (fun s _ => hblock_free s)
  have hdouble : (∑ s ∈ S, (Free.filter (fun z => z.2 ∈ NH s)).card) =
      ∑ z ∈ Free, (S ∩ NH z.2).card := by
    calc (∑ s ∈ S, (Free.filter (fun z => z.2 ∈ NH s)).card)
        = ∑ s ∈ S, ∑ z ∈ Free, if z.2 ∈ NH s then 1 else 0 := by
          apply Finset.sum_congr rfl
          intro s _
          rw [Finset.card_filter]
      _ = ∑ z ∈ Free, ∑ s ∈ S, if z.2 ∈ NH s then 1 else 0 := Finset.sum_comm
      _ = ∑ z ∈ Free, (S ∩ NH z.2).card := by
          apply Finset.sum_congr rfl
          intro z _
          rw [← Finset.card_filter]
          congr 1
          ext s
          simp only [Finset.mem_filter, Finset.mem_inter, hNH_symm z.2 s]
  have hsum2 : (∑ z ∈ Free, (S ∩ NH z.2).card) ≤ Free.card * i := by
    calc (∑ z ∈ Free, (S ∩ NH z.2).card)
        ≤ ∑ _z ∈ Free, i := Finset.sum_le_sum (fun z _ => hS z.2)
      _ = Free.card * i := by rw [Finset.sum_const, smul_eq_mul]
  calc S.card * (k - u)
      ≤ Free.card * i := by omega
    _ = i * Free.card := Nat.mul_comm _ _
    _ ≤ i * (D.card - u * l) := Nat.mul_le_mul_left i hFree_card

private lemma budget_diff_le {V W : Type} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset (V × W))
    (hdom : ∀ x : V × W, ∃ y ∈ D, y = x ∨ (G.boxProd H).Adj y x)
    {k l u v : ℕ}
    (hk : IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧
      ∀ x ∈ (Finset.univ : Finset V), ∃ g ∈ S, g = x ∨ G.Adj g x} k)
    (hl : IsLeast {m : ℕ | ∃ S : Finset W, S.card = m ∧
      ∀ y ∈ (Finset.univ : Finset W), ∃ h ∈ S, h = y ∨ H.Adj h y} l)
    (hu : IsGreatest {m : ℕ | ∃ P : Finset V, P.card = m ∧
      ∀ g ∈ P, ∀ x ∈ P, g ≠ x →
        Disjoint (Finset.univ.filter fun y => y = g ∨ G.Adj y g)
                 (Finset.univ.filter fun y => y = x ∨ G.Adj y x)} u)
    (hv : IsGreatest {m : ℕ | ∃ Q : Finset W, Q.card = m ∧
      ∀ h ∈ Q, ∀ y ∈ Q, h ≠ y →
        Disjoint (Finset.univ.filter fun z => z = h ∨ H.Adj z h)
                 (Finset.univ.filter fun z => z = y ∨ H.Adj z y)} v) :
    (v : ℝ) / (l : ℝ) - (u : ℝ) / (k : ℝ) ≤ 3 * ((D.card : ℝ) / ((k : ℝ) * (l : ℝ))) - 2 := by
  let NG : V → Finset V := fun g => Finset.univ.filter (fun x : V => x = g ∨ G.Adj x g)
  let NH : W → Finset W := fun h => Finset.univ.filter (fun y : W => y = h ∨ H.Adj y h)
  obtain ⟨Q, hQcard, hQpack⟩ := hv.1
  let Z : Finset W := Finset.univ \ Q.biUnion NH
  let Iset := {m : ℕ | ∃ S : Finset W, S.card = m ∧ ∀ y ∈ Z, ∃ h ∈ S, h = y ∨ H.Adj h y}
  have hIne : Iset.Nonempty := ⟨Z.card, Z, rfl, fun y hy => ⟨y, hy, Or.inl rfl⟩⟩
  have hIleast : IsLeast Iset (sInf Iset) := ⟨Nat.sInf_mem hIne, fun _ hm => Nat.sInf_le hm⟩
  obtain ⟨I, hIcard, hIcov⟩ := hIleast.1
  have hIleast' : IsLeast Iset I.card := hIcard.symm ▸ hIleast
  have hf_ex : ∀ y ∈ Z, ∃ i ∈ I, i = y ∨ H.Adj i y := hIcov
  choose f hfI hfadj using hf_ex
  let π : W → Finset W := fun i => Z.filter (fun y => ∃ hy : y ∈ Z, f y hy = i)
  have hπ_union : I.biUnion π = Z := by
    ext y
    simp only [π, Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, hyZ, _⟩; exact hyZ
    · intro hyZ
      exact ⟨f y hyZ, hfI y hyZ, hyZ, hyZ, rfl⟩
  have hπ_sub : ∀ i ∈ I, π i ⊆ NH i := by
    intro i _ y hy
    obtain ⟨_, hyZ', hfy⟩ := Finset.mem_filter.mp hy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
    rcases hfadj y hyZ' with h1 | h2
    · exact Or.inl (h1.symm.trans hfy)
    · exact Or.inr (hfy ▸ h2.symm)
  have hπ_disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (π i) (π j) := by
    intro i _ j _ hij
    rw [Finset.disjoint_left]
    intro y hyi hyj
    obtain ⟨_, _, h1⟩ := Finset.mem_filter.mp hyi
    obtain ⟨_, _, h2⟩ := Finset.mem_filter.mp hyj
    exact hij (h1.symm.trans h2)
  let γ : Finset V → ℕ := fun R =>
    sInf {m : ℕ | ∃ S : Finset V, S.card = m ∧ ∀ x ∈ R, ∃ g ∈ S, g = x ∨ G.Adj g x}
  have hγ : ∀ R, IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧
      ∀ x ∈ R, ∃ g ∈ S, g = x ∨ G.Adj g x} (γ R) := by
    intro R
    have hne : {m : ℕ | ∃ S : Finset V, S.card = m ∧
        ∀ x ∈ R, ∃ g ∈ S, g = x ∨ G.Adj g x}.Nonempty :=
      ⟨R.card, R, rfl, fun x hx => ⟨x, hx, Or.inl rfl⟩⟩
    exact ⟨Nat.sInf_mem hne, fun _ hm => Nat.sInf_le hm⟩
  have hled := Conjectures.Vizing.ArbitraryCenterPartitionLedger V W G H D hdom k l u v
    hk hl hu hv Q I π hIleast' hπ_union hπ_sub hπ_disj γ hγ
  have hEJ := hled.1
  have hpack_res := hled.2.2 hQpack
  have hbudget := hpack_res.1
  have he_nn : 0 ≤ ∑ h ∈ Q, ((∑ j ∈ NH h, ((Finset.univ.filter fun g : V => (g, j) ∈ D).card : ℝ)) - (k : ℝ)) :=
    Finset.sum_nonneg (fun h _ => (hEJ h).1)
  have hj_nn : 0 ≤ ∑ h ∈ Q, (((∑ j ∈ NH h, ((Finset.univ.filter fun g : V => (g, j) ∈ D).card : ℝ)) - (k : ℝ)) +
      ((Finset.univ.filter fun g : V => (g, h) ∈ D).card : ℝ) - (k : ℝ) + (u : ℝ)) :=
    Finset.sum_nonneg (fun h _ => (hEJ h).2)
  have hulek : u ≤ k := pack_le_dom G hk hu
  have hΔ_nn : (0 : ℝ) ≤ (Q.card : ℝ) + (I.card : ℝ) - (l : ℝ) := by
    have hcovQI : ∀ y ∈ (Finset.univ : Finset W), ∃ h ∈ Q ∪ I, h = y ∨ H.Adj h y := by
      intro y _
      by_cases hy : y ∈ Q.biUnion NH
      · obtain ⟨h, hhQ, hyNH⟩ := Finset.mem_biUnion.mp hy
        refine ⟨h, Finset.mem_union_left _ hhQ, ?_⟩
        rcases (Finset.mem_filter.mp hyNH).2 with rfl | hH
        · exact Or.inl rfl
        · exact Or.inr hH.symm
      · have hyZ : y ∈ Z := Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hy⟩
        obtain ⟨h, hhI, hyh⟩ := hIcov y hyZ
        exact ⟨h, Finset.mem_union_right _ hhI, hyh⟩
    have hl_le : l ≤ (Q ∪ I).card := hl.2 ⟨Q ∪ I, rfl, hcovQI⟩
    have hunion : (Q ∪ I).card ≤ Q.card + I.card := Finset.card_union_le Q I
    have hnat : l ≤ Q.card + I.card := le_trans hl_le hunion
    have hreal : (l : ℝ) ≤ (Q.card : ℝ) + (I.card : ℝ) := by exact_mod_cast hnat
    linarith
  have h2ku_nn : (0 : ℝ) ≤ 2 * (k : ℝ) - (u : ℝ) := by
    have : (u : ℝ) ≤ (k : ℝ) := by exact_mod_cast hulek
    linarith
  let A : W → Finset V := fun h => Finset.univ.filter (fun g : V => (g, h) ∈ D)
  let T : V → Finset W := fun g => Finset.univ.filter (fun h : W => (g, h) ∈ D)
  let X : W → Finset V := fun i => (π i).biUnion A
  let F : W → Finset V := fun i => Finset.univ \ (X i).biUnion NG
  have hK_nn : ∀ g : V, (0 : ℝ) ≤ ((T g).card : ℝ) - ((T g ∩ Q).card : ℝ) -
      ((I.filter fun i => g ∈ F i).card : ℝ) := by
    intro g
    let Ig := I.filter (fun i => g ∈ F i)
    let TgQ := T g \ Q
    have hcov_rep : ∀ y ∈ Z, ∃ h ∈ (I \ Ig) ∪ TgQ, h = y ∨ H.Adj h y := by
      intro y hyZ
      have hyU : y ∈ I.biUnion π := hπ_union.symm ▸ hyZ
      obtain ⟨i, hiI, hyπ⟩ := Finset.mem_biUnion.mp hyU
      by_cases hig : i ∈ Ig
      · have hgFi : g ∈ F i := (Finset.mem_filter.mp hig).2
        have hgNotNG : g ∉ (X i).biUnion NG := (Finset.mem_sdiff.mp hgFi).2
        obtain ⟨⟨g', h'⟩, hmemD, hdomgy⟩ := hdom (g, y)
        rcases hdomgy with heq | hbox
        · have hg' : g' = g := congrArg Prod.fst heq
          have hh' : h' = y := congrArg Prod.snd heq
          exfalso
          apply hgNotNG
          refine Finset.mem_biUnion.mpr ⟨g, Finset.mem_biUnion.mpr
            ⟨y, hyπ, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg' ▸ hh' ▸ hmemD⟩⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ g, Or.inl rfl⟩⟩
        · rw [SimpleGraph.boxProd_adj] at hbox
          rcases hbox with ⟨hG, hh'⟩ | ⟨hH, hg'⟩
          · exfalso
            apply hgNotNG
            refine Finset.mem_biUnion.mpr ⟨g', Finset.mem_biUnion.mpr
              ⟨y, hyπ, Finset.mem_filter.mpr ⟨Finset.mem_univ g', by dsimp only at hh'; rw [← hh']; exact hmemD⟩⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ g, Or.inr hG.symm⟩⟩
          · have hh'Tg : h' ∈ T g :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ h', by dsimp only at hg'; rw [← hg']; exact hmemD⟩
            have hh'nQ : h' ∉ Q := by
              intro hh'Q
              have hyNotQ : y ∉ Q.biUnion NH := (Finset.mem_sdiff.mp hyZ).2
              exact hyNotQ (Finset.mem_biUnion.mpr ⟨h', hh'Q,
                Finset.mem_filter.mpr ⟨Finset.mem_univ y, Or.inr hH.symm⟩⟩)
            exact ⟨h', Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hh'Tg, hh'nQ⟩), Or.inr hH⟩
      · have hyNH : y ∈ NH i := hπ_sub i hiI hyπ
        refine ⟨i, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hiI, hig⟩), ?_⟩
        rcases (Finset.mem_filter.mp hyNH).2 with rfl | hH
        · exact Or.inl rfl
        · exact Or.inr hH.symm
    have hIle : I.card ≤ ((I \ Ig) ∪ TgQ).card := hIleast'.2 ⟨(I \ Ig) ∪ TgQ, rfl, hcov_rep⟩
    have hunion : ((I \ Ig) ∪ TgQ).card ≤ (I \ Ig).card + TgQ.card := Finset.card_union_le _ _
    have hIg_sub : Ig ⊆ I := Finset.filter_subset _ I
    have hsdiffI : (I \ Ig).card = I.card - Ig.card := Finset.card_sdiff_of_subset hIg_sub
    have hIg_le_I : Ig.card ≤ I.card := Finset.card_le_card hIg_sub
    have hTg_split : (T g ∩ Q).card + TgQ.card = (T g).card := by
      have h1 : TgQ.card + (T g ∩ Q).card = (T g).card := Finset.card_sdiff_add_card_inter (T g) Q
      omega
    have hnat : (T g ∩ Q).card + Ig.card ≤ (T g).card := by omega
    have hreal : ((T g ∩ Q).card : ℝ) + (Ig.card : ℝ) ≤ ((T g).card : ℝ) := by exact_mod_cast hnat
    linarith
  have hL_nn : ∀ g : V, (0 : ℝ) ≤ ((T g ∩ Z).card : ℝ) - ((I.filter fun i => g ∈ X i).card : ℝ) := by
    intro g
    let Ixg := I.filter (fun i => g ∈ X i)
    have hpick : ∀ i ∈ Ixg, ∃ h ∈ π i, g ∈ A h := by
      intro i hi
      exact Finset.mem_biUnion.mp (Finset.mem_filter.mp hi).2
    choose ph hphπ hphA using hpick
    have hle : Ixg.card ≤ (T g ∩ Z).card := by
      refine Finset.card_le_card_of_injOn (fun i => if hi : i ∈ Ixg then ph i hi else i) ?_ ?_
      · intro i hi
        have hi' : i ∈ Ixg := hi
        simp only [Finset.mem_coe, hi', ↓reduceDIte]
        have hiI : i ∈ I := (Finset.mem_filter.mp hi').1
        have hmemZ : ph i hi' ∈ Z := hπ_union ▸ Finset.mem_biUnion.mpr ⟨i, hiI, hphπ i hi'⟩
        have hmemTg : ph i hi' ∈ T g :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hphA i hi')).2⟩
        exact Finset.mem_inter.mpr ⟨hmemTg, hmemZ⟩
      · intro i1 hi1 i2 hi2 heq
        have hi1' : i1 ∈ Ixg := hi1
        have hi2' : i2 ∈ Ixg := hi2
        simp only [hi1', hi2', ↓reduceDIte] at heq
        by_contra hne
        have hdisj := hπ_disj i1 (Finset.mem_filter.mp hi1').1 i2 (Finset.mem_filter.mp hi2').1 hne
        exact Finset.disjoint_left.mp hdisj (hphπ i1 hi1') (heq ▸ hphπ i2 hi2')
    have hreal : (Ixg.card : ℝ) ≤ ((T g ∩ Z).card : ℝ) := by exact_mod_cast hle
    linarith
  have hδ_nn : ∀ i ∈ I, (0 : ℝ) ≤ ((F i).card : ℝ) + (u : ℝ) - 2 * (γ (F i) : ℝ) := by
    intro i _
    have hnat : 2 * γ (F i) ≤ (F i).card + u := two_gamma_le_card_add_u G hu (F i) (γ (F i)) (hγ (F i))
    have hreal : 2 * (γ (F i) : ℝ) ≤ ((F i).card : ℝ) + (u : ℝ) := by exact_mod_cast hnat
    linarith
  have hB0_nn : (0 : ℝ) ≤ (2 * (k : ℝ) - (u : ℝ)) * ((Q.card : ℝ) + (I.card : ℝ) - (l : ℝ)) +
      (∑ g : V, (((T g).card : ℝ) - ((T g ∩ Q).card : ℝ) - ((I.filter fun i => g ∈ F i).card : ℝ) +
        2 * (((T g ∩ Z).card : ℝ) - ((I.filter fun i => g ∈ X i).card : ℝ)))) +
      ∑ i ∈ I, (((F i).card : ℝ) + (u : ℝ) - 2 * (γ (F i) : ℝ)) := by
    have h1 : 0 ≤ (2 * (k : ℝ) - (u : ℝ)) * ((Q.card : ℝ) + (I.card : ℝ) - (l : ℝ)) :=
      mul_nonneg h2ku_nn hΔ_nn
    have h2 : 0 ≤ ∑ g : V, (((T g).card : ℝ) - ((T g ∩ Q).card : ℝ) - ((I.filter fun i => g ∈ F i).card : ℝ) +
        2 * (((T g ∩ Z).card : ℝ) - ((I.filter fun i => g ∈ X i).card : ℝ))) :=
      Finset.sum_nonneg (fun g _ => by linarith [hK_nn g, hL_nn g])
    have h3 : 0 ≤ ∑ i ∈ I, (((F i).card : ℝ) + (u : ℝ) - 2 * (γ (F i) : ℝ)) :=
      Finset.sum_nonneg hδ_nn
    linarith
  have hM_ineq : (0 : ℝ) ≤ 3 * (D.card : ℝ) - (v : ℝ) * (k : ℝ) - (l : ℝ) * (2 * (k : ℝ) - (u : ℝ)) := by
    have hQeq : (Q.card : ℝ) = (v : ℝ) := by exact_mod_cast hQcard
    rw [← hQeq]
    linarith [hbudget, he_nn, hj_nn, hB0_nn]
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (dom_pos_and_le_card G hk).1
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (dom_pos_and_le_card H hl).1
  have hklpos : (0 : ℝ) < (k : ℝ) * (l : ℝ) := mul_pos hkpos hlpos
  have hdiv : (0 : ℝ) ≤ (3 * (D.card : ℝ) - (v : ℝ) * (k : ℝ) - (l : ℝ) * (2 * (k : ℝ) - (u : ℝ))) / ((k : ℝ) * (l : ℝ)) :=
    div_nonneg hM_ineq (le_of_lt hklpos)
  have hident : (3 * (D.card : ℝ) - (v : ℝ) * (k : ℝ) - (l : ℝ) * (2 * (k : ℝ) - (u : ℝ))) / ((k : ℝ) * (l : ℝ)) =
      3 * ((D.card : ℝ) / ((k : ℝ) * (l : ℝ))) - 2 - ((v : ℝ) / (l : ℝ) - (u : ℝ) / (k : ℝ)) := by
    field_simp
    ring
  linarith

private lemma copy_N_construction {V W : Type} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    (N M_num : ℕ) (hMleN : M_num ≤ N)
    (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset (V × W))
    (hdom : ∀ x : V × W, ∃ y ∈ D, y = x ∨ (G.boxProd H).Adj y x)
    {k l u : ℕ}
    (hk : IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧
      ∀ x ∈ (Finset.univ : Finset V), ∃ g ∈ S, g = x ∨ G.Adj g x} k)
    (hl : IsLeast {m : ℕ | ∃ S : Finset W, S.card = m ∧
      ∀ y ∈ (Finset.univ : Finset W), ∃ h ∈ S, h = y ∨ H.Adj h y} l)
    (hu : IsGreatest {m : ℕ | ∃ P : Finset V, P.card = m ∧
      ∀ g ∈ P, ∀ x ∈ P, g ≠ x →
        Disjoint (Finset.univ.filter fun y => y = g ∨ G.Adj y g)
                 (Finset.univ.filter fun y => y = x ∨ G.Adj y x)} u)
    (hd : (D.card : ℝ) / ((k : ℝ) * (l : ℝ)) ≤ (M_num : ℝ) / (N : ℝ)) (hNpos : 0 < N) :
    ∃ G' : SimpleGraph (Fin N × V),
      IsLeast {m : ℕ | ∃ S : Finset (Fin N × V), S.card = m ∧
        ∀ x, ∃ g ∈ S, g = x ∨ G'.Adj g x} (N * k) ∧
      IsGreatest {m : ℕ | ∃ S : Finset (Fin N × V), S.card = m ∧
        ∀ g ∈ S, ∀ x ∈ S, g ≠ x →
          ¬ ∃ y, (y = g ∨ G'.Adj y g) ∧ (y = x ∨ G'.Adj y x)} (N * u) ∧
      ∃ D' : Finset ((Fin N × V) × W), D'.card = M_num * k * l ∧
        ∀ x, ∃ y ∈ D', y = x ∨ (G'.boxProd H).Adj y x := by
  let G' : SimpleGraph (Fin N × V) := {
    Adj := fun a b => a.1 = b.1 ∧ G.Adj a.2 b.2
    symm := ⟨fun _ _ ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
    loopless := ⟨fun _ ⟨_, h2⟩ => G.loopless.irrefl _ h2⟩
  }
  refine ⟨G', ?_, ?_, ?_⟩
  · constructor
    · obtain ⟨S, hScard, hScov⟩ := hk.1
      refine ⟨(Finset.univ : Finset (Fin N)) ×ˢ S, ?_, ?_⟩
      · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, hScard]
      · intro ⟨i, x⟩
        obtain ⟨g, hgS, hgx⟩ := hScov x (Finset.mem_univ x)
        refine ⟨(i, g), Finset.mem_product.mpr ⟨Finset.mem_univ i, hgS⟩, ?_⟩
        rcases hgx with rfl | hG
        · exact Or.inl rfl
        · exact Or.inr ⟨rfl, hG⟩
    · rintro m ⟨S, rfl, hScov⟩
      have hslice : ∀ i : Fin N, k ≤ (Finset.univ.filter (fun g : V => (i, g) ∈ S)).card := by
        intro i
        refine hk.2 ⟨Finset.univ.filter (fun g : V => (i, g) ∈ S), rfl, ?_⟩
        intro x _
        obtain ⟨⟨j, g⟩, hjgS, hjgx⟩ := hScov (i, x)
        rcases hjgx with heq | ⟨hji, hG⟩
        · have hj : j = i := congrArg Prod.fst heq
          have hg : g = x := congrArg Prod.snd heq
          exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hj ▸ hg ▸ hjgS⟩, Or.inl rfl⟩
        · exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, by dsimp only at hji; rw [← hji]; exact hjgS⟩, Or.inr hG⟩
      have hsum : ∑ i : Fin N, (Finset.univ.filter (fun g : V => (i, g) ∈ S)).card = S.card := by
        calc (∑ i : Fin N, (Finset.univ.filter (fun g : V => (i, g) ∈ S)).card)
            = ∑ p : Fin N × V, if p ∈ S then 1 else 0 := by
              simp only [Finset.card_filter, Fintype.sum_prod_type]
          _ = S.card := by rw [← Finset.card_filter]; simp
      calc N * k = ∑ _i : Fin N, k := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ i : Fin N, (Finset.univ.filter (fun g : V => (i, g) ∈ S)).card :=
          Finset.sum_le_sum (fun i _ => hslice i)
        _ = S.card := hsum
  · constructor
    · obtain ⟨P, hPcard, hPpack⟩ := hu.1
      refine ⟨(Finset.univ : Finset (Fin N)) ×ˢ P, ?_, ?_⟩
      · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, hPcard]
      · rintro ⟨i1, g1⟩ h1 ⟨i2, g2⟩ h2 hne ⟨⟨iy, y⟩, hy1, hy2⟩
        have hg1P : g1 ∈ P := (Finset.mem_product.mp h1).2
        have hg2P : g2 ∈ P := (Finset.mem_product.mp h2).2
        have hi1 : iy = i1 := by
          rcases hy1 with heq | ⟨h, _⟩
          · exact congrArg Prod.fst heq
          · exact h
        have hi2 : iy = i2 := by
          rcases hy2 with heq | ⟨h, _⟩
          · exact congrArg Prod.fst heq
          · exact h
        have h12 : i1 = i2 := hi1.symm.trans hi2
        have hgne : g1 ≠ g2 := fun hge => hne (Prod.ext h12 hge)
        have hgy1 : y = g1 ∨ G.Adj y g1 := by
          rcases hy1 with heq | ⟨_, h⟩
          · exact Or.inl (congrArg Prod.snd heq)
          · exact Or.inr h
        have hgy2 : y = g2 ∨ G.Adj y g2 := by
          rcases hy2 with heq | ⟨_, h⟩
          · exact Or.inl (congrArg Prod.snd heq)
          · exact Or.inr h
        exact Finset.disjoint_left.mp (hPpack g1 hg1P g2 hg2P hgne)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hgy1⟩)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hgy2⟩)
    · rintro m ⟨P, rfl, hPpack⟩
      have hslice : ∀ i : Fin N, (Finset.univ.filter (fun g : V => (i, g) ∈ P)).card ≤ u := by
        intro i
        refine hu.2 ⟨Finset.univ.filter (fun g : V => (i, g) ∈ P), rfl, ?_⟩
        intro g1 hg1 g2 hg2 hne
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        have h1 : (i, g1) ∈ P := (Finset.mem_filter.mp hg1).2
        have h2 : (i, g2) ∈ P := (Finset.mem_filter.mp hg2).2
        have hne' : (i, g1) ≠ (i, g2) := fun h => hne (congrArg Prod.snd h)
        apply hPpack (i, g1) h1 (i, g2) h2 hne'
        refine ⟨(i, y), ?_, ?_⟩
        · rcases (Finset.mem_filter.mp hy1).2 with rfl | hG
          · exact Or.inl rfl
          · exact Or.inr ⟨rfl, hG⟩
        · rcases (Finset.mem_filter.mp hy2).2 with rfl | hG
          · exact Or.inl rfl
          · exact Or.inr ⟨rfl, hG⟩
      have hsum : ∑ i : Fin N, (Finset.univ.filter (fun g : V => (i, g) ∈ P)).card = P.card := by
        calc (∑ i : Fin N, (Finset.univ.filter (fun g : V => (i, g) ∈ P)).card)
            = ∑ p : Fin N × V, if p ∈ P then 1 else 0 := by
              simp only [Finset.card_filter, Fintype.sum_prod_type]
          _ = P.card := by rw [← Finset.card_filter]; simp
      calc P.card = ∑ i : Fin N, (Finset.univ.filter (fun g : V => (i, g) ∈ P)).card := hsum.symm
        _ ≤ ∑ _i : Fin N, u := Finset.sum_le_sum (fun i _ => hslice i)
        _ = N * u := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · let D0 : Finset ((Fin N × V) × W) :=
      ((Finset.univ : Finset (Fin N)) ×ˢ D).image (fun x => ((x.1, x.2.1), x.2.2))
    have hD0_card : D0.card = N * D.card := by
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      · rintro ⟨i1, g1, h1⟩ ⟨i2, g2, h2⟩ heq
        simp only [Prod.mk.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
        rfl
    have hD0_dom : ∀ x : (Fin N × V) × W, ∃ y ∈ D0, y = x ∨ (G'.boxProd H).Adj y x := by
      rintro ⟨⟨i, g⟩, h⟩
      obtain ⟨⟨g', h'⟩, hmemD, hdomgh⟩ := hdom (g, h)
      refine ⟨((i, g'), h'), Finset.mem_image.mpr
        ⟨(i, (g', h')), Finset.mem_product.mpr ⟨Finset.mem_univ i, hmemD⟩, rfl⟩, ?_⟩
      rcases hdomgh with heq | hbox
      · have hg' : g' = g := congrArg Prod.fst heq
        have hh' : h' = h := congrArg Prod.snd heq
        exact Or.inl (by rw [hg', hh'])
      · rw [SimpleGraph.boxProd_adj] at hbox
        refine Or.inr ?_
        rw [SimpleGraph.boxProd_adj]
        rcases hbox with ⟨hG, hh'⟩ | ⟨hH, hg'⟩
        · exact Or.inl ⟨⟨rfl, hG⟩, hh'⟩
        · exact Or.inr ⟨hH, Prod.ext rfl hg'⟩
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (dom_pos_and_le_card G hk).1
    have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (dom_pos_and_le_card H hl).1
    have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
    have hD0_le : D0.card ≤ M_num * k * l := by
      rw [hD0_card]
      have hreal : (N : ℝ) * (D.card : ℝ) ≤ (M_num : ℝ) * ((k : ℝ) * (l : ℝ)) := by
        have hklpos : (0 : ℝ) < (k : ℝ) * (l : ℝ) := mul_pos hkpos hlpos
        have hmul := (div_le_iff₀ hklpos).mp hd
        have hmul2 := (mul_le_mul_iff_of_pos_left hNposR).mpr hmul
        have hcancel : (N : ℝ) * ((M_num : ℝ) / (N : ℝ) * ((k : ℝ) * (l : ℝ))) =
            (M_num : ℝ) * ((k : ℝ) * (l : ℝ)) := by field_simp
        linarith
      have hnat : ((N * D.card : ℕ) : ℝ) ≤ ((M_num * k * l : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast hnat
    have hM_le_univ : M_num * k * l ≤ Fintype.card ((Fin N × V) × W) := by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
      have hkV : k ≤ Fintype.card V := (dom_pos_and_le_card G hk).2
      have hlW : l ≤ Fintype.card W := (dom_pos_and_le_card H hl).2
      calc M_num * k * l ≤ N * k * l := Nat.mul_le_mul_right l (Nat.mul_le_mul_right k hMleN)
        _ ≤ N * Fintype.card V * Fintype.card W := Nat.mul_le_mul (Nat.mul_le_mul_left N hkV) hlW
    obtain ⟨D', hD0sub, hD'card⟩ := Finset.exists_superset_card_eq hD0_le hM_le_univ
    refine ⟨D', hD'card, ?_⟩
    intro x
    obtain ⟨y, hyD0, hyx⟩ := hD0_dom x
    exact ⟨y, hD0sub hyD0, hyx⟩

end Conjectures.Vizing.ReservationAux

open Conjectures.Vizing.ReservationAux in
theorem Conjectures.Vizing.ReservationAndExactDensitySlice : (by
  classical
  exact ∀ (V W : Type) [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
      (G : SimpleGraph V) (H : SimpleGraph W) (D : Finset (V × W)),
    (∀ x : V × W, ∃ y ∈ D, y = x ∨ (G.boxProd H).Adj y x) →
    let NG := fun g : V => Finset.univ.filter (fun x : V => x = g ∨ G.Adj x g)
    let NH := fun h : W => Finset.univ.filter (fun y : W => y = h ∨ H.Adj y h)
    let covG := fun (S T : Finset V) => ∀ x ∈ T, ∃ g ∈ S, g = x ∨ G.Adj g x
    let covH := fun (S T : Finset W) => ∀ y ∈ T, ∃ h ∈ S, h = y ∨ H.Adj h y
    let packG := fun P : Finset V => ∀ g ∈ P, ∀ x ∈ P, g ≠ x → Disjoint (NG g) (NG x)
    let packH := fun Q : Finset W => ∀ h ∈ Q, ∀ y ∈ Q, h ≠ y → Disjoint (NH h) (NH y)
    ∀ (k l u v : ℕ),
    IsLeast {m : ℕ | ∃ S : Finset V, S.card = m ∧ covG S Finset.univ} k →
    IsLeast {m : ℕ | ∃ S : Finset W, S.card = m ∧ covH S Finset.univ} l →
    IsGreatest {m : ℕ | ∃ S : Finset V, S.card = m ∧ packG S} u →
    IsGreatest {m : ℕ | ∃ S : Finset W, S.card = m ∧ packH S} v →
    let n := (k : ℝ) * (l : ℝ)
    let M := (D.card : ℝ)
    let d := M / n
    let p := (u : ℝ) / (k : ℝ)
    let q := (v : ℝ) / (l : ℝ)
    let t := 3 * d - 2
    p+q-p*q ≤ d ∧
    (∀ (i : ℕ) (S : Finset W), (∀ h : W, (S ∩ NH h).card ≤ i) →
      (S.card : ℝ) * (1-p) ≤ (i : ℝ) * (l : ℝ) * (d-p)) ∧
    (d ≤ 1401/2000 →
      max p q < 251/500 ∧
      ∃ G' : SimpleGraph (Fin 2000 × V),
        IsLeast {m : ℕ | ∃ S : Finset (Fin 2000 × V), S.card = m ∧
          ∀ x, ∃ g ∈ S, g = x ∨ G'.Adj g x} (2000*k) ∧
        IsGreatest {m : ℕ | ∃ S : Finset (Fin 2000 × V), S.card = m ∧
          ∀ g ∈ S, ∀ x ∈ S, g ≠ x →
            ¬ ∃ y, (y = g ∨ G'.Adj y g) ∧ (y = x ∨ G'.Adj y x)} (2000*u) ∧
        ∃ D' : Finset ((Fin 2000 × V) × W), D'.card = 1401*k*l ∧
          ∀ x, ∃ y ∈ D', y = x ∨ (G'.boxProd H).Adj y x)) := by
  classical
  intro V W _ _ _ _ G H D hdom NG NH covG covH packG packH k l u v hk hl hu hv n M d p q _t
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (dom_pos_and_le_card G hk).1
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (dom_pos_and_le_card H hl).1
  have hulek : u ≤ k := pack_le_dom G hk hu
  have hvlel : v ≤ l := pack_le_dom H hl hv
  have hp_le1 : p ≤ 1 := (div_le_one hkpos).mpr (by exact_mod_cast hulek)
  have hq_le1 : q ≤ 1 := (div_le_one hlpos).mpr (by exact_mod_cast hvlel)
  have hres := reservation_nat G H D hdom hk hl hu
  have hpart2 : ∀ (i : ℕ) (S : Finset W), (∀ h : W, (S ∩ NH h).card ≤ i) →
      (S.card : ℝ) * (1 - p) ≤ (i : ℝ) * (l : ℝ) * (d - p) := by
    intro i S hS
    have hnat := hres.2 i S hS
    have hreal : (S.card : ℝ) * ((k : ℝ) - (u : ℝ)) ≤ (i : ℝ) * ((D.card : ℝ) - (u : ℝ) * (l : ℝ)) := by
      have hcast : ((S.card * (k - u) : ℕ) : ℝ) ≤ ((i * (D.card - u * l) : ℕ) : ℝ) := by
        exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hulek, Nat.cast_sub hres.1, Nat.cast_mul] at hcast
      exact hcast
    have hdiv : (S.card : ℝ) * ((k : ℝ) - (u : ℝ)) / (k : ℝ) ≤
        (i : ℝ) * ((D.card : ℝ) - (u : ℝ) * (l : ℝ)) / (k : ℝ) :=
      div_le_div_of_nonneg_right hreal (le_of_lt hkpos)
    have hL : (S.card : ℝ) * ((k : ℝ) - (u : ℝ)) / (k : ℝ) = (S.card : ℝ) * (1 - p) := by
      simp only [p]; field_simp
    have hR : (i : ℝ) * ((D.card : ℝ) - (u : ℝ) * (l : ℝ)) / (k : ℝ) = (i : ℝ) * (l : ℝ) * (d - p) := by
      simp only [d, M, n, p]; field_simp
    linarith
  have hpart1 : p + q - p * q ≤ d := by
    obtain ⟨Q, hQcard, hQpack⟩ := hv.1
    have hQ1 : ∀ h : W, (Q ∩ NH h).card ≤ 1 := by
      intro h
      by_contra hgt
      have h1lt : 1 < (Q ∩ NH h).card := by omega
      obtain ⟨h1, hh1, h2, hh2, h12⟩ := Finset.one_lt_card.mp h1lt
      have h1Q : h1 ∈ Q := (Finset.mem_inter.mp hh1).1
      have h2Q : h2 ∈ Q := (Finset.mem_inter.mp hh2).1
      have h1NH : h1 ∈ NH h := (Finset.mem_inter.mp hh1).2
      have h2NH : h2 ∈ NH h := (Finset.mem_inter.mp hh2).2
      have hh1' : h ∈ NH h1 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, ?_⟩
        rcases (Finset.mem_filter.mp h1NH).2 with rfl | hH
        · exact Or.inl rfl
        · exact Or.inr hH.symm
      have hh2' : h ∈ NH h2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ h, ?_⟩
        rcases (Finset.mem_filter.mp h2NH).2 with rfl | hH
        · exact Or.inl rfl
        · exact Or.inr hH.symm
      exact Finset.disjoint_left.mp (hQpack h1 h1Q h2 h2Q h12) hh1' hh2'
    have hQbound := hpart2 1 Q hQ1
    rw [hQcard] at hQbound
    simp only [Nat.cast_one, one_mul] at hQbound
    have hdiv := div_le_div_of_nonneg_right hQbound (le_of_lt hlpos)
    have hL : (v : ℝ) * (1 - p) / (l : ℝ) = q * (1 - p) := by
      simp only [q]; ring
    have hR : (l : ℝ) * (d - p) / (l : ℝ) = d - p := by
      field_simp
    linarith
  have hpart3 : d ≤ 1401 / 2000 →
      max p q < 251 / 500 ∧
      ∃ G' : SimpleGraph (Fin 2000 × V),
        IsLeast {m : ℕ | ∃ S : Finset (Fin 2000 × V), S.card = m ∧
          ∀ x, ∃ g ∈ S, g = x ∨ G'.Adj g x} (2000 * k) ∧
        IsGreatest {m : ℕ | ∃ S : Finset (Fin 2000 × V), S.card = m ∧
          ∀ g ∈ S, ∀ x ∈ S, g ≠ x →
            ¬ ∃ y, (y = g ∨ G'.Adj y g) ∧ (y = x ∨ G'.Adj y x)} (2000 * u) ∧
        ∃ D' : Finset ((Fin 2000 × V) × W), D'.card = 1401 * k * l ∧
          ∀ x, ∃ y ∈ D', y = x ∨ (G'.boxProd H).Adj y x := by
    intro hd
    have hqp : q - p ≤ 3 * d - 2 := budget_diff_le G H D hdom hk hl hu hv
    have hpq : p - q ≤ 3 * d - 2 := by
      let Dswap := D.image Prod.swap
      have hdom_swap : ∀ x : W × V, ∃ y ∈ Dswap, y = x ∨ (H.boxProd G).Adj y x := by
        rintro ⟨h, g⟩
        obtain ⟨⟨g', h'⟩, hmemD, hdomgh⟩ := hdom (g, h)
        refine ⟨(h', g'), Finset.mem_image.mpr ⟨(g', h'), hmemD, rfl⟩, ?_⟩
        rcases hdomgh with heq | hbox
        · have hg' : g' = g := congrArg Prod.fst heq
          have hh' : h' = h := congrArg Prod.snd heq
          subst hg'; subst hh'
          exact Or.inl rfl
        · rw [SimpleGraph.boxProd_adj] at hbox
          refine Or.inr ?_
          rw [SimpleGraph.boxProd_adj]
          rcases hbox with ⟨hG, hh'⟩ | ⟨hH, hg'⟩
          · exact Or.inr ⟨hG, hh'⟩
          · exact Or.inl ⟨hH, hg'⟩
      have hbud := budget_diff_le H G Dswap hdom_swap hl hk hv hu
      have hcard_swap : Dswap.card = D.card :=
        Finset.card_image_of_injective D Prod.swap_injective
      rw [hcard_swap, mul_comm (l : ℝ) (k : ℝ)] at hbud
      exact hbud
    have hmax : max p q < 251 / 500 := by
      rw [max_lt_iff]
      constructor
      · by_contra hpge
        push Not at hpge
        have hqge : 801 / 2000 ≤ q := by linarith
        nlinarith
      · by_contra hqge
        push Not at hqge
        have hpge : 801 / 2000 ≤ p := by linarith
        nlinarith
    exact ⟨hmax, copy_N_construction 2000 1401 (by omega) G H D hdom hk hl hu (by simpa using hd) (by omega)⟩
  exact ⟨hpart1, hpart2, hpart3⟩
