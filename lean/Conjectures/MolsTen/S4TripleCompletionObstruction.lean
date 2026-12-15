import Mathlib

private lemma generalized_missing_pair
    (L : Fin 3 → Fin 10 × Fin 10 → Fin 10)
    (hL : (∀ a : Fin 3, Function.Bijective (fun p : Fin 10 × Fin 10 => (p.1, L a p))) ∧
      (∀ a : Fin 3, Function.Bijective (fun p : Fin 10 × Fin 10 => (p.2, L a p))) ∧
      (∀ a e : Fin 3, a ≠ e → Function.Bijective (fun p : Fin 10 × Fin 10 => (L a p, L e p))))
    (b : Fin 10) (D : Finset (Fin 3 × Fin 10)) (S K : Finset (Fin 10))
    (hS : ∀ c ∈ S, ∀ d ∈ D, L d.1 (b, c) ≠ d.2)
    (hK : ∀ c ∈ K, ∀ d ∈ D, ∃ y : Fin 10, y ≠ b ∧ L d.1 (y, c) = d.2)
    (hco : ∀ d ∈ D, ∀ e ∈ D, d.1 ≠ e.1 →
      ∃ p : Fin 10 × Fin 10, p.1 ≠ b ∧ L d.1 p = d.2 ∧ L e.1 p = e.2)
    (hcard : 10 < D.card + (S ∪ K).card) : False := by
  classical
  have hex : ∀ d : Fin 3 × Fin 10, ∃ c : Fin 10, L d.1 (b, c) = d.2 := by
    intro d
    obtain ⟨⟨x, c⟩, hx⟩ := (hL.1 d.1).2 (b, d.2)
    have hxb : x = b := congrArg Prod.fst hx
    subst hxb
    exact ⟨c, congrArg Prod.snd hx⟩
  let f : Fin 3 × Fin 10 → Fin 10 := fun d => Classical.choose (hex d)
  have hf_eq : ∀ d, L d.1 (b, f d) = d.2 := fun d => Classical.choose_spec (hex d)
  have hf_not_mem : ∀ d ∈ D, f d ∈ (Finset.univ \ (S ∪ K)) := by
    intro d hd
    rw [Finset.mem_sdiff, Finset.mem_union]
    refine ⟨Finset.mem_univ _, ?_⟩
    rintro (hcS | hcK)
    · exact hS (f d) hcS d hd (hf_eq d)
    · obtain ⟨y, hyb, hyL⟩ := hK (f d) hcK d hd
      have hinj := (hL.2.1 d.1).1
      have hpair : ((y, f d).2, L d.1 (y, f d)) = ((b, f d).2, L d.1 (b, f d)) :=
        Prod.ext rfl (hyL.trans (hf_eq d).symm)
      exact hyb (congrArg Prod.fst (hinj hpair))
  have hf_inj : Set.InjOn f D := by
    intro d hd e he hfe
    by_cases hax : d.1 = e.1
    · refine Prod.ext hax ?_
      calc
        d.2 = L d.1 (b, f d) := (hf_eq d).symm
        _ = L e.1 (b, f e) := by rw [hax, hfe]
        _ = e.2 := hf_eq e
    · obtain ⟨p, hpb, hpd, hpe⟩ := hco d hd e he hax
      have hinj := (hL.2.2 d.1 e.1 hax).1
      have hpair : (L d.1 p, L e.1 p) = (L d.1 (b, f d), L e.1 (b, f d)) :=
        Prod.ext (hpd.trans (hf_eq d).symm) (hpe.trans (by rw [hfe, hf_eq e]))
      exact False.elim (hpb (congrArg Prod.fst (hinj hpair)))
  have himg_sub : D.image f ⊆ Finset.univ \ (S ∪ K) := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    exact hf_not_mem d hd
  have hle1 : D.card ≤ (D.image f).card := (Finset.card_image_of_injOn hf_inj).ge
  have hle2 : (D.image f).card ≤ (Finset.univ \ (S ∪ K)).card := Finset.card_le_card himg_sub
  have hsdiff : (Finset.univ \ (S ∪ K)).card + (S ∪ K).card = 10 := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (S ∪ K))
  omega

private lemma universal_triple_completion
    (L : Fin 3 → Fin 10 × Fin 10 → Fin 10)
    (hL : (∀ a : Fin 3, Function.Bijective (fun p : Fin 10 × Fin 10 => (p.1, L a p))) ∧
      (∀ a : Fin 3, Function.Bijective (fun p : Fin 10 × Fin 10 => (p.2, L a p))) ∧
      (∀ a e : Fin 3, a ≠ e → Function.Bijective (fun p : Fin 10 × Fin 10 => (L a p, L e p))))
    (hblk : ∀ p : Fin 10 × Fin 10,
      (((L 0 p).val < 4 ∧ (L 1 p).val < 4) → (L 2 p).val < 4) ∧
      (((L 0 p).val < 4 ∧ (L 2 p).val < 4) → (L 1 p).val < 4) ∧
      (((L 1 p).val < 4 ∧ (L 2 p).val < 4) → (L 0 p).val < 4))
    (b c₀ c₁ : Fin 10)
    (hbc₁ : (b, c₁) ∈ Finset.univ.filter (fun p => (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4))
    (htB : ((Finset.univ.filter (fun p => (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter
      (fun p => p.1 = b)).card = 1)
    (hne : c₀ ≠ c₁)
    (htC : ((Finset.univ.filter (fun p => (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter
      (fun p => p.2 = c₀)).card = 3)
    (havoid : ∀ p ∈ Finset.univ.filter (fun p => (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4),
      p.2 = c₀ → L 0 p ≠ L 0 (b, c₁) ∧ L 1 p ≠ L 1 (b, c₁) ∧ L 2 p ≠ L 2 (b, c₁)) : False := by
  classical
  let Blk : Finset (Fin 10 × Fin 10) :=
    Finset.univ.filter (fun p => (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)
  change (b, c₁) ∈ Blk at hbc₁
  change (Blk.filter (fun p => p.1 = b)).card = 1 at htB
  change (Blk.filter (fun p => p.2 = c₀)).card = 3 at htC
  have huniq_b : ∀ p ∈ Blk, p.1 = b → p = (b, c₁) := by
    intro p hp hpb
    have hsub : {(b, c₁)} ⊆ Blk.filter (fun q => q.1 = b) := by
      intro q hq
      rw [Finset.mem_singleton] at hq
      subst hq
      exact Finset.mem_filter.mpr ⟨hbc₁, rfl⟩
    have heq : {(b, c₁)} = Blk.filter (fun q => q.1 = b) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [htB, Finset.card_singleton])
    have hmem : p ∈ ({(b, c₁)} : Finset (Fin 10 × Fin 10)) := by
      rw [heq]
      exact Finset.mem_filter.mpr ⟨hp, hpb⟩
    exact Finset.mem_singleton.mp hmem
  let D : Finset (Fin 3 × Fin 10) :=
    Finset.univ.filter (fun d => d.2.val < 4 ∧ d.2 ≠ L d.1 (b, c₁))
  let S : Finset (Fin 10) := {c₁}
  let K : Finset (Fin 10) := {c₀}
  have hbc₁4 : ∀ a : Fin 3, (L a (b, c₁)).val < 4 := by
    have h := (Finset.mem_filter.mp hbc₁).2
    intro a
    match a with
    | 0 => exact h.1
    | 1 => exact h.2.1
    | 2 => exact h.2.2
  have hFc₀_ax : ∀ a : Fin 3,
      ((Blk.filter (fun p => p.2 = c₀)).image (fun p => L a p)) =
        (Finset.univ : Finset (Fin 10)).filter (fun u => u.val < 4 ∧ u ≠ L a (b, c₁)) := by
    intro a
    let Fc₀ := Blk.filter (fun p => p.2 = c₀)
    let T := (Finset.univ : Finset (Fin 10)).filter (fun u => u.val < 4 ∧ u ≠ L a (b, c₁))
    have hsub : Fc₀.image (fun p => L a p) ⊆ T := by
      intro u hu
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
      have hpBlk : p ∈ Blk := (Finset.mem_filter.mp hp).1
      have hpc₀ : p.2 = c₀ := (Finset.mem_filter.mp hp).2
      have h4 : (L a p).val < 4 := by
        have h := (Finset.mem_filter.mp hpBlk).2
        match a with
        | 0 => exact h.1
        | 1 => exact h.2.1
        | 2 => exact h.2.2
      have hav := havoid p hpBlk hpc₀
      have hneL : L a p ≠ L a (b, c₁) := by
        match a with
        | 0 => exact hav.1
        | 1 => exact hav.2.1
        | 2 => exact hav.2.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4, hneL⟩
    have hinj : Set.InjOn (fun p => L a p) Fc₀ := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hc1 : p₁.2 = c₀ := (Finset.mem_filter.mp hp₁).2
      have hc2 : p₂.2 = c₀ := (Finset.mem_filter.mp hp₂).2
      exact (hL.2.1 a).1 (Prod.ext (hc1.trans hc2.symm) heq)
    have hTcard : T.card = 3 := by
      let A4 : Finset (Fin 10) := Finset.univ.filter (fun u : Fin 10 => u.val < 4)
      have hA4card : A4.card = 4 := by decide
      have hmem4 : L a (b, c₁) ∈ A4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc₁4 a⟩
      have hTeq : T = A4.erase (L a (b, c₁)) := by
        ext u
        simp only [T, A4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
        tauto
      rw [hTeq, Finset.card_erase_of_mem hmem4, hA4card]
    have himgcard : (Fc₀.image (fun p => L a p)).card = 3 := by
      rw [Finset.card_image_of_injOn hinj, htC]
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hTcard, himgcard])
  have hDcard : D.card = 9 := by
    have hD_eq : D = Finset.map
        ⟨fun x : (a : Fin 3) × Fin 10 => (x.1, x.2),
          fun ⟨a₁, u₁⟩ ⟨a₂, u₂⟩ h => by cases h; rfl⟩
        ((Finset.univ : Finset (Fin 3)).sigma (fun a =>
          (Finset.univ : Finset (Fin 10)).filter (fun u : Fin 10 => u.val < 4 ∧ u ≠ L a (b, c₁)))) := by
      ext ⟨a, u⟩
      simp [D]
      exact ⟨fun h => ⟨a, u, h, rfl⟩, fun ⟨_, _, h, heq⟩ => by cases heq; exact h⟩
    rw [hD_eq, Finset.card_map, Finset.card_sigma]
    have hsum : ∀ a : Fin 3,
        ((Finset.univ : Finset (Fin 10)).filter (fun u => u.val < 4 ∧ u ≠ L a (b, c₁))).card = 3 := by
      intro a
      let A4 : Finset (Fin 10) := Finset.univ.filter (fun u : Fin 10 => u.val < 4)
      have hmem4 : L a (b, c₁) ∈ A4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbc₁4 a⟩
      have hTeq : (Finset.univ : Finset (Fin 10)).filter (fun u => u.val < 4 ∧ u ≠ L a (b, c₁)) =
          A4.erase (L a (b, c₁)) := by
        ext u
        simp only [A4, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
        tauto
      rw [hTeq, Finset.card_erase_of_mem hmem4]
      have : A4.card = 4 := by decide
      omega
    simp [hsum]
  have hSKcard : (S ∪ K).card = 2 := by
    have hdisj : Disjoint S K := Finset.disjoint_singleton.mpr hne.symm
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton, Finset.card_singleton]
  refine generalized_missing_pair L hL b D S K ?_ ?_ ?_ (by omega)
  · intro c hc d hd
    rw [Finset.mem_singleton] at hc
    subst hc
    exact (Finset.mem_filter.mp hd).2.2.symm
  · intro c hc d hd
    have hc_eq : c = c₀ := Finset.mem_singleton.mp hc
    have hdmem : d.2 ∈ (Finset.univ : Finset (Fin 10)).filter
        (fun u : Fin 10 => u.val < 4 ∧ u ≠ L d.1 (b, c₁)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩
    rw [← hFc₀_ax d.1] at hdmem
    obtain ⟨p, hp, hpL⟩ := Finset.mem_image.mp hdmem
    have hpBlk : p ∈ Blk := (Finset.mem_filter.mp hp).1
    have hpc₀ : p.2 = c₀ := (Finset.mem_filter.mp hp).2
    have hpb : p.1 ≠ b := by
      intro hb
      have hpeq := huniq_b p hpBlk hb
      exact hne ((congrArg Prod.snd hpeq).symm.trans hpc₀).symm
    have hp_eq : p = (p.1, c) := Prod.ext rfl (hpc₀.trans hc_eq.symm)
    exact ⟨p.1, hpb, by rw [← hp_eq]; exact hpL⟩
  · intro d hd e he hde
    obtain ⟨p, hp⟩ := (hL.2.2 d.1 e.1 hde).2 (d.2, e.2)
    have hpd : L d.1 p = d.2 := congrArg Prod.fst hp
    have hpe : L e.1 p = e.2 := congrArg Prod.snd hp
    have hd4 : (L d.1 p).val < 4 := by rw [hpd]; exact (Finset.mem_filter.mp hd).2.1
    have he4 : (L e.1 p).val < 4 := by rw [hpe]; exact (Finset.mem_filter.mp he).2.1
    have hpBlk : p ∈ Blk := by
      have h012 := hblk p
      rcases d with ⟨ad, ud⟩; rcases e with ⟨ae, ue⟩
      dsimp only at hde hd4 he4
      have hall : (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4 := by
        fin_cases ad <;> fin_cases ae <;> simp at hde <;> simp only at hd4 he4 <;>
          exact ⟨by tauto, by tauto, by tauto⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩
    have hpb : p.1 ≠ b := by
      intro hb
      have hpeq := huniq_b p hpBlk hb
      have hcontr : d.2 = L d.1 (b, c₁) := by rw [← hpd, hpeq]
      exact (Finset.mem_filter.mp hd).2.2 hcontr
    exact ⟨p, hpb, hpd, hpe⟩

private lemma klein_table_no_ext
    (kleinVal : Fin 16 → Fin 3 → Fin 10)
    (pts : Fin 16 → Fin 10 × Fin 10)
    (hinj : Function.Injective pts)
    (hkv4 : ∀ x : Fin 16, ∀ a : Fin 3, (kleinVal x a).val < 4)
    (b c₀ c₁ : Fin 10)
    (hne : c₀ ≠ c₁)
    (x1 : Fin 16) (hx1 : pts x1 = (b, c₁))
    (hb1 : (Finset.univ.filter (fun x : Fin 16 => (pts x).1 = b)).card = 1)
    (hc3 : (Finset.univ.filter (fun x : Fin 16 => (pts x).2 = c₀)).card = 3)
    (havoid : ∀ x : Fin 16, (pts x).2 = c₀ →
      kleinVal x 0 ≠ kleinVal x1 0 ∧ kleinVal x 1 ≠ kleinVal x1 1 ∧ kleinVal x 2 ≠ kleinVal x1 2)
    (L : Fin 3 → Fin 10 × Fin 10 → Fin 10)
    (hL : (∀ a : Fin 3, Function.Bijective (fun p : Fin 10 × Fin 10 => (p.1, L a p))) ∧
      (∀ a : Fin 3, Function.Bijective (fun p : Fin 10 × Fin 10 => (p.2, L a p))) ∧
      (∀ a e : Fin 3, a ≠ e → Function.Bijective (fun p : Fin 10 × Fin 10 => (L a p, L e p))))
    (hmatch : ∀ x : Fin 16, ∀ a : Fin 3, L a (pts x) = kleinVal x a) : False := by
  classical
  let BlkPts : Finset (Fin 10 × Fin 10) := Finset.univ.image pts
  have hBlkPts_card : BlkPts.card = 16 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hBlkPts_sub : ∀ a e : Fin 3, a ≠ e →
      BlkPts ⊆ Finset.univ.filter (fun p : Fin 10 × Fin 10 => (L a p).val < 4 ∧ (L e p).val < 4) := by
    intro a e _ p hp
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hmatch]; exact hkv4 x a,
      by rw [hmatch]; exact hkv4 x e⟩
  have hpair_card : ∀ a e : Fin 3, a ≠ e →
      (Finset.univ.filter (fun p : Fin 10 × Fin 10 => (L a p).val < 4 ∧ (L e p).val < 4)).card = 16 := by
    intro a e hae
    let eae := Equiv.ofBijective _ (hL.2.2 a e hae)
    have hcard : (Finset.univ.filter (fun p : Fin 10 × Fin 10 => (L a p).val < 4 ∧ (L e p).val < 4)).card =
        (Finset.univ.filter (fun q : Fin 10 × Fin 10 => q.1.val < 4 ∧ q.2.val < 4)).card := by
      refine Finset.card_bij (fun p _ => eae p) ?_ ?_ ?_
      · intro p hp
        simpa [Finset.mem_filter, eae] using (Finset.mem_filter.mp hp).2
      · intro p₁ _ p₂ _ h
        exact eae.injective h
      · intro q hq
        refine ⟨eae.symm q, ?_, by simp⟩
        have heq := Equiv.apply_symm_apply eae q
        have hq4 := (Finset.mem_filter.mp hq).2
        have hq1 : L a (eae.symm q) = q.1 := congrArg Prod.fst heq
        have hq2 : L e (eae.symm q) = q.2 := congrArg Prod.snd heq
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq1 ▸ hq4.1, hq2 ▸ hq4.2⟩
    rw [hcard]
    decide
  have hpair_eq : ∀ a e : Fin 3, a ≠ e →
      BlkPts = Finset.univ.filter (fun p : Fin 10 × Fin 10 => (L a p).val < 4 ∧ (L e p).val < 4) := by
    intro a e hae
    exact Finset.eq_of_subset_of_card_le (hBlkPts_sub a e hae)
      (by rw [hBlkPts_card, hpair_card a e hae])
  have hBlk_eq : Finset.univ.filter
      (fun p : Fin 10 × Fin 10 => (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4) = BlkPts := by
    ext p
    constructor
    · intro hp
      have hp01 : p ∈ Finset.univ.filter
          (fun q : Fin 10 × Fin 10 => (L 0 q).val < 4 ∧ (L 1 q).val < 4) := by
        have h := (Finset.mem_filter.mp hp).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.1⟩
      rwa [← hpair_eq 0 1 (by decide)] at hp01
    · intro hp
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [hmatch]; exact hkv4 x 0,
        by rw [hmatch]; exact hkv4 x 1,
        by rw [hmatch]; exact hkv4 x 2⟩
  have hblk : ∀ p : Fin 10 × Fin 10,
      (((L 0 p).val < 4 ∧ (L 1 p).val < 4) → (L 2 p).val < 4) ∧
      (((L 0 p).val < 4 ∧ (L 2 p).val < 4) → (L 1 p).val < 4) ∧
      (((L 1 p).val < 4 ∧ (L 2 p).val < 4) → (L 0 p).val < 4) := by
    intro p
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have hp : p ∈ BlkPts := by
        rw [hpair_eq 0 1 (by decide)]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [← hBlk_eq] at hp
      exact (Finset.mem_filter.mp hp).2.2.2
    · intro h
      have hp : p ∈ BlkPts := by
        rw [hpair_eq 0 2 (by decide)]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [← hBlk_eq] at hp
      exact (Finset.mem_filter.mp hp).2.2.1
    · intro h
      have hp : p ∈ BlkPts := by
        rw [hpair_eq 1 2 (by decide)]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      rw [← hBlk_eq] at hp
      exact (Finset.mem_filter.mp hp).2.1
  have hbc₁ : (b, c₁) ∈ Finset.univ.filter
      (fun p => (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4) := by
    rw [hBlk_eq]
    exact Finset.mem_image.mpr ⟨x1, Finset.mem_univ _, hx1⟩
  have htB : ((Finset.univ.filter (fun p => (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter
      (fun p => p.1 = b)).card = 1 := by
    rw [hBlk_eq, ← hb1]
    refine Finset.card_bij (fun p _ => Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp ‹_›).1)) ?_ ?_ ?_
    · intro p hp
      have hpimg := (Finset.mem_filter.mp hp).1
      have hpb := (Finset.mem_filter.mp hp).2
      have hspec := Classical.choose_spec (Finset.mem_image.mp hpimg)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hspec.2]
      exact hpb
    · intro p₁ hp₁ p₂ hp₂ hch
      have h1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hp₁).1)).2
      have h2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hp₂).1)).2
      rw [← h1, ← h2, hch]
    · intro x hx
      refine ⟨pts x, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩,
        (Finset.mem_filter.mp hx).2⟩, ?_⟩
      apply hinj
      exact (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩))).2
  have htC : ((Finset.univ.filter (fun p => (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)).filter
      (fun p => p.2 = c₀)).card = 3 := by
    rw [hBlk_eq, ← hc3]
    refine Finset.card_bij (fun p _ => Classical.choose (Finset.mem_image.mp (Finset.mem_filter.mp ‹_›).1)) ?_ ?_ ?_
    · intro p hp
      have hpimg := (Finset.mem_filter.mp hp).1
      have hpc := (Finset.mem_filter.mp hp).2
      have hspec := Classical.choose_spec (Finset.mem_image.mp hpimg)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hspec.2]
      exact hpc
    · intro p₁ hp₁ p₂ hp₂ hch
      have h1 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hp₁).1)).2
      have h2 := (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_filter.mp hp₂).1)).2
      rw [← h1, ← h2, hch]
    · intro x hx
      refine ⟨pts x, Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩,
        (Finset.mem_filter.mp hx).2⟩, ?_⟩
      apply hinj
      exact (Classical.choose_spec (Finset.mem_image.mp (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩))).2
  have havoidL : ∀ p ∈ Finset.univ.filter (fun p => (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4),
      p.2 = c₀ → L 0 p ≠ L 0 (b, c₁) ∧ L 1 p ≠ L 1 (b, c₁) ∧ L 2 p ≠ L 2 (b, c₁) := by
    intro p hp hpc
    rw [hBlk_eq] at hp
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
    have hav := havoid x hpc
    rw [← hx1]
    refine ⟨?_, ?_, ?_⟩
    · rw [hmatch x 0, hmatch x1 0]; exact hav.1
    · rw [hmatch x 1, hmatch x1 1]; exact hav.2.1
    · rw [hmatch x 2, hmatch x1 2]; exact hav.2.2
  exact universal_triple_completion L hL hblk b c₀ c₁ hbc₁ htB hne htC havoidL

theorem Conjectures.MolsTen.S4TripleCompletionObstruction : (by
  classical
  let Label : Type := Fin 10
  let Axis : Type := Fin 3
  let Point : Type := Label × Label
  let Levels : Type := Axis → Point → Label
  let IsArray : Levels → Prop := fun L =>
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
    (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))
  let HasBlock4 : Levels → Prop := fun L =>
    ∀ p : Point, ((((L 0 p).val < 4 ∧ (L 1 p).val < 4) → (L 2 p).val < 4) ∧
      (((L 0 p).val < 4 ∧ (L 2 p).val < 4) → (L 1 p).val < 4) ∧
      (((L 1 p).val < 4 ∧ (L 2 p).val < 4) → (L 0 p).val < 4))
  let Blk : Levels → Finset Point := fun L =>
    Finset.univ.filter (fun p : Point => (L 0 p).val < 4 ∧ (L 1 p).val < 4 ∧ (L 2 p).val < 4)
  let tB : Levels → Label → ℕ := fun L b =>
    ((Blk L).filter (fun p : Point => p.1 = b)).card
  let tC : Levels → Label → ℕ := fun L c =>
    ((Blk L).filter (fun p : Point => p.2 = c)).card
  let kleinVal : Fin 16 → Axis → Label := fun x =>
    ![⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩,
      ⟨((x.val / 4) ^^^ (x.val % 4)) % 4, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]
  let klein2 : Fin 16 → Point := ![(4,1),(1,4),(2,2),(0,5),(2,3),(0,6),(5,0),(6,1),(0,7),(3,2),(1,8),(7,0),(1,9),(8,0),(9,1),(3,3)]
  let klein5 : Fin 16 → Point := ![(4,0),(2,2),(1,4),(0,5),(5,1),(0,6),(2,3),(6,0),(0,7),(7,1),(3,2),(1,8),(1,9),(3,3),(8,0),(9,1)]
  exact ((∀ (L : Levels) (b c₀ c₁ : Label), IsArray L → HasBlock4 L → (Blk L).card = 16 →
    (b, c₁) ∈ Blk L → tB L b = 1 → c₀ ≠ c₁ → tC L c₀ = 3 →
    (∀ p ∈ Blk L, p.2 = c₀ → L 0 p ≠ L 0 (b, c₁) ∧ L 1 p ≠ L 1 (b, c₁) ∧ L 2 p ≠ L 2 (b, c₁)) → False) ∧
    (¬ ∃ L : Levels, IsArray L ∧ ∀ x : Fin 16, ∀ a : Axis, L a (klein2 x) = kleinVal x a) ∧
    (¬ ∃ L : Levels, IsArray L ∧ ∀ x : Fin 16, ∀ a : Axis, L a (klein5 x) = kleinVal x a))) := by
  classical
  dsimp only
  let kleinVal : Fin 16 → Fin 3 → Fin 10 := fun x =>
    ![⟨x.val / 4, by omega⟩, ⟨x.val % 4, by omega⟩,
      ⟨((x.val / 4) ^^^ (x.val % 4)) % 4, Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)⟩]
  let klein2 : Fin 16 → Fin 10 × Fin 10 :=
    ![(4,1),(1,4),(2,2),(0,5),(2,3),(0,6),(5,0),(6,1),(0,7),(3,2),(1,8),(7,0),(1,9),(8,0),(9,1),(3,3)]
  let klein5 : Fin 16 → Fin 10 × Fin 10 :=
    ![(4,0),(2,2),(1,4),(0,5),(5,1),(0,6),(2,3),(6,0),(0,7),(7,1),(3,2),(1,8),(1,9),(3,3),(8,0),(9,1)]
  refine ⟨?_, ?_, ?_⟩
  · intro L b c₀ c₁ hL hblk _ hbc₁ htB hne htC havoid
    exact universal_triple_completion L hL hblk b c₀ c₁ hbc₁ htB hne htC havoid
  · rintro ⟨L, hL, hmatch⟩
    exact klein_table_no_ext kleinVal klein2 (by decide) (by decide) 4 0 1 (by decide) 0 (by decide)
      (by decide) (by decide) (by decide) L hL hmatch
  · rintro ⟨L, hL, hmatch⟩
    exact klein_table_no_ext kleinVal klein5 (by decide) (by decide) 7 0 1 (by decide) 9 (by decide)
      (by decide) (by decide) (by decide) L hL hmatch
