import Mathlib

theorem Conjectures.MolsTen.S4GeneralizedMissingPair : (by
  classical
  let Label : Type := Fin 10
  let Axis : Type := Fin 3
  let Point : Type := Label × Label
  let Levels : Type := Axis → Point → Label
  let IsArray : Levels → Prop := fun L =>
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.1, L a p))) ∧
    (∀ a : Axis, Function.Bijective (fun p : Point => (p.2, L a p))) ∧
    (∀ a e : Axis, a ≠ e → Function.Bijective (fun p : Point => (L a p, L e p)))
  exact (∀ (L : Levels) (b : Label) (D : Finset (Axis × Label)) (S K : Finset Label),
    IsArray L →
    (∀ c ∈ S, ∀ d ∈ D, L d.1 (b, c) ≠ d.2) →
    (∀ c ∈ K, ∀ d ∈ D, ∃ y : Label, y ≠ b ∧ L d.1 (y, c) = d.2) →
    (∀ d ∈ D, ∀ e ∈ D, d.1 ≠ e.1 → ∃ p : Point, p.1 ≠ b ∧ L d.1 p = d.2 ∧ L e.1 p = e.2) →
    10 < D.card + (S ∪ K).card → False)) := by
  classical
  dsimp
  intro L b D S K hL hS hK hco hcard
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
      have hpair : ((y, f d).2, L d.1 (y, f d)) = ((b, f d).2, L d.1 (b, f d)) := by
        exact Prod.ext rfl (hyL.trans (hf_eq d).symm)
      have hpt : (y, f d) = (b, f d) := hinj hpair
      exact hyb (congrArg Prod.fst hpt)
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
      have hpair : (L d.1 p, L e.1 p) = (L d.1 (b, f d), L e.1 (b, f d)) := by
        refine Prod.ext ?_ ?_
        · exact hpd.trans (hf_eq d).symm
        · exact hpe.trans (by rw [hfe, hf_eq e])
      have hpt : p = (b, f d) := hinj hpair
      exact False.elim (hpb (congrArg Prod.fst hpt))
  have himg_sub : D.image f ⊆ Finset.univ \ (S ∪ K) := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    exact hf_not_mem d hd
  have hle1 : D.card ≤ (D.image f).card := (Finset.card_image_of_injOn hf_inj).ge
  have hle2 : (D.image f).card ≤ (Finset.univ \ (S ∪ K)).card := Finset.card_le_card himg_sub
  have hsdiff : (Finset.univ \ (S ∪ K)).card + (S ∪ K).card = 10 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (S ∪ K))
    simpa using h
  omega
