import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Fin

theorem Conjectures.TuranHypergraphs.TwoShadowEquivalence : (by
  classical
  exact ∀ (n : ℕ),
    let V : Type := Fin (2*n)
    let Block : Type := Finset V
    let Fam : Type := Finset Block
    let All : Fam := (Finset.univ : Block).powersetCard 3
    let Part : Block → Block → Prop := fun A B => Disjoint A B ∧ A ∪ B = Finset.univ ∧ A.card = n ∧ B.card = n
    let Base : Block → Block → Fam := fun A B => A.powersetCard 3 ∪ B.powersetCard 3
    let Split : Block → Block → Fam → Fam → Prop := fun A B H X => Part A B ∧ H ⊆ Base A B ∧ X ⊆ All \ Base A B
    let Inside : Fam → Block → Fam := fun X S => X.filter (fun x => x ⊆ S)
    let Three : Block → Block → Fam → Fam → Prop := fun A B H X => ∀ h ∈ H, h ⊆ A → ∀ q ∈ B.powersetCard 2, (Inside X (h ∪ q)).Nonempty
    let Marks : Block → Fam → Block → Block := fun B X h => B.filter (fun b => ∃ p ∈ h.powersetCard 2, insert b p ∈ X)
    let Pairs : Block → Fam → Block → Fam := fun B X h => (B.powersetCard 2).filter (fun q => ∃ a ∈ h, insert a q ∈ X)
    let Small : Block → Fam → Block → Prop := fun B X h => (B \ Marks B X h).powersetCard 2 ⊆ Pairs B X h
    (∀ A B H X, Split A B H X → (Three A B H X ↔ (∀ h ∈ H, h ⊆ A → Small B X h)))) := by
  classical
  intro n V Block Fam All Part Base Split Inside Three Marks Pairs Small A B H X sp
  constructor
  · intro cover h hh ha q hq
    obtain ⟨hqsub, hqc⟩ := Finset.mem_powersetCard.mp hq
    have qB : q ⊆ B := fun t ht => (Finset.mem_sdiff.mp (hqsub ht)).1
    have qB₂ : q ∈ B.powersetCard 2 := Finset.mem_powersetCard.mpr ⟨qB, hqc⟩
    refine Finset.mem_filter.mpr ⟨qB₂, ?_⟩
    obtain ⟨x, hx⟩ := cover h hh ha q qB₂
    obtain ⟨hxX, hxsub⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxall, hxmixed⟩ := Finset.mem_sdiff.mp (sp.2.2 hxX)
    have hxc := (Finset.mem_powersetCard.mp hxall).2
    have outside : ∃ b ∈ x, b ∉ h := by
      by_contra hn
      have notout : ∀ b ∈ x, b ∈ h := fun b hb => Classical.byContradiction (fun bad => hn ⟨b,hb,bad⟩)
      have xa : x ⊆ A := fun t ht => ha (notout t ht)
      exact hxmixed (Finset.mem_union_left _ (Finset.mem_powersetCard.mpr ⟨xa, hxc⟩))
    obtain ⟨b, hb, hbh⟩ := outside
    have hbq := (Finset.mem_union.mp (hxsub hb)).resolve_left hbh
    have qx : q ⊆ x := by
      intro t ht
      by_contra htx
      have rest : x.erase b ⊆ h := by
        intro c hc
        obtain ⟨hne, hcx⟩ := Finset.mem_erase.mp hc
        by_contra hch
        have hcq := (Finset.mem_union.mp (hxsub hcx)).resolve_left hch
        have big : 2 < q.card := Finset.two_lt_card.mpr
          ⟨c, hcq, b, hbq, t, ht, hne, fun e => htx (e ▸ hcx), fun e => htx (e ▸ hb)⟩
        omega
      have memp : x.erase b ∈ h.powersetCard 2 := Finset.mem_powersetCard.mpr
        ⟨rest, by rw [Finset.card_erase_of_mem hb, hxc]⟩
      have mark : b ∈ Marks B X h := Finset.mem_filter.mpr
        ⟨qB hbq, x.erase b, memp, by rwa [Finset.insert_erase hb]⟩
      exact (Finset.mem_sdiff.mp (hqsub hbq)).2 mark
    have extra : ∃ a ∈ x, a ∉ q := by
      by_contra hno
      have hle := Finset.card_le_card (show x ⊆ q from fun a hax => Classical.byContradiction (fun bad => hno ⟨a,hax,bad⟩))
      omega
    obtain ⟨a, hax, haq⟩ := extra
    have hah := (Finset.mem_union.mp (hxsub hax)).resolve_right haq
    have eq : insert a q = x := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset hax qx) (by rw [Finset.card_insert_of_notMem haq, hqc, hxc])
    exact ⟨a, hah, by rwa [eq]⟩
  · intro small h hh ha q hq
    obtain ⟨qB, hqc⟩ := Finset.mem_powersetCard.mp hq
    by_cases marked : ∃ b ∈ q, b ∈ Marks B X h
    · obtain ⟨b, hb, hmark⟩ := marked
      obtain ⟨p, hp, hpX⟩ := (Finset.mem_filter.mp hmark).2
      have psub := (Finset.mem_powersetCard.mp hp).1
      exact ⟨insert b p, Finset.mem_filter.mpr ⟨hpX, Finset.insert_subset
        (Finset.mem_union_right _ hb) (fun _ ht => Finset.mem_union_left _ (psub ht))⟩⟩
    have sub : q ⊆ B \ Marks B X h := fun t ht =>
      Finset.mem_sdiff.mpr ⟨qB ht, fun hm => marked ⟨t, ht, hm⟩⟩
    have pair := small h hh ha (Finset.mem_powersetCard.mpr ⟨sub, hqc⟩)
    obtain ⟨a, hah, hax⟩ := (Finset.mem_filter.mp pair).2
    exact ⟨insert a q, Finset.mem_filter.mpr ⟨hax, Finset.insert_subset
      (Finset.mem_union_left _ hah) (fun _ ht => Finset.mem_union_right _ ht)⟩⟩
