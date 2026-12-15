import Mathlib

private def tetSix_srch (tab : List (List ℕ)) (ok : List ℕ → Bool) : ℕ → List ℕ → Bool
  | 0, ch =>
    match tab.find? (fun t => !(t.any (fun e => ch.contains e))) with
    | none => ok ch
    | some _ => true
  | n + 1, ch =>
    match tab.find? (fun t => !(t.any (fun e => ch.contains e))) with
    | none => false
    | some t => t.all (fun e => tetSix_srch tab ok n (e :: ch))

private theorem tetSix_srch_sound (tab : List (List ℕ)) (ok : List ℕ → Bool) :
    ∀ (n : ℕ) (ch : List ℕ) (D : Finset ℕ), tetSix_srch tab ok n ch = true → ch.Nodup →
      (∀ e ∈ ch, e ∈ D) → D.card = ch.length + n → (∀ t ∈ tab, ∃ e ∈ D, e ∈ t) →
      ∃ ch' : List ℕ, ok ch' = true ∧ ch'.toFinset = D := by
  intro n
  induction n with
  | zero =>
    intro ch D hs hnd hsub hcard hcov
    have hD : ch.toFinset = D := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        exact hsub x (List.mem_toFinset.mp hx)
      · rw [List.toFinset_card_of_nodup hnd, hcard]; simp
    unfold tetSix_srch at hs
    cases hf : tab.find? (fun t => !(t.any (fun e => ch.contains e))) with
    | none => rw [hf] at hs; exact ⟨ch, hs, hD⟩
    | some t =>
      exfalso
      have h1 := List.find?_some hf
      have h2 := List.mem_of_find?_eq_some hf
      obtain ⟨e, he, het⟩ := hcov t h2
      rw [← hD] at he
      simp at h1
      exact h1 e het (List.mem_toFinset.mp he)
  | succ n ih =>
    intro ch D hs hnd hsub hcard hcov
    unfold tetSix_srch at hs
    cases hf : tab.find? (fun t => !(t.any (fun e => ch.contains e))) with
    | none => rw [hf] at hs; simp at hs
    | some t =>
      rw [hf] at hs
      have h1 := List.find?_some hf
      have h2 := List.mem_of_find?_eq_some hf
      obtain ⟨e, he, het⟩ := hcov t h2
      simp at h1
      have hs' := List.all_eq_true.mp hs e het
      refine ih (e :: ch) D hs' (List.nodup_cons.mpr ⟨h1 e het, hnd⟩) ?_ ?_ hcov
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact he
        · exact hsub x hx
      · rw [hcard, List.length_cons]; omega

private def tetSix_enc {N : ℕ} (e : Finset (Fin N)) : ℕ := ∑ i ∈ e, 2 ^ i.val

private theorem tetSix_main {N : ℕ} (tab : List (Finset (Fin N) × List ℕ))
    (htab : ∀ p ∈ tab, p.1.card = 4 ∧
      ∀ e ∈ (Finset.univ : Finset (Fin N)).powersetCard 3, e ⊆ p.1 → tetSix_enc e ∈ p.2)
    (hinj : ∀ e ∈ (Finset.univ : Finset (Fin N)).powersetCard 3,
      ∀ f ∈ (Finset.univ : Finset (Fin N)).powersetCard 3, tetSix_enc e = tetSix_enc f → e = f)
    (ok : List ℕ → Bool) (n : ℕ)
    (hs : tetSix_srch (tab.map Prod.snd) ok n [] = true)
    (C : Finset (Finset (Fin N)))
    (hC : C ⊆ (Finset.univ : Finset (Fin N)).powersetCard 3)
    (hcov : ∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard 4, ∃ e ∈ C, e ⊆ S)
    (hcard : C.card = n) :
    ∃ ch : List ℕ, ok ch = true ∧ ch.toFinset = C.image tetSix_enc := by
  refine tetSix_srch_sound _ ok n [] (C.image tetSix_enc) hs List.nodup_nil (by simp) ?_ ?_
  · rw [Finset.card_image_of_injOn, hcard]; simp
    intro e he f hf h
    exact hinj e (hC he) f (hC hf) h
  · intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    obtain ⟨h4, hp2⟩ := htab p hp
    obtain ⟨e, he, heS⟩ := hcov p.1 (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h4⟩)
    exact ⟨tetSix_enc e, Finset.mem_image_of_mem _ he, hp2 e (hC he) heS⟩

private theorem tetSix_compl {N : ℕ} (F : Finset (Finset (Fin N))) (hF : ∀ e ∈ F, e.card = 3)
    (hfree : ∀ S : Finset (Fin N), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) :
    (Finset.univ : Finset (Fin N)).powersetCard 3 \ F ⊆
        (Finset.univ : Finset (Fin N)).powersetCard 3 ∧
      (∀ S ∈ (Finset.univ : Finset (Fin N)).powersetCard 4,
        ∃ e ∈ (Finset.univ : Finset (Fin N)).powersetCard 3 \ F, e ⊆ S) ∧
      ((Finset.univ : Finset (Fin N)).powersetCard 3 \ F).card + F.card = N.choose 3 := by
  refine ⟨Finset.sdiff_subset, ?_, ?_⟩
  · intro S hS
    have h := hfree S (Finset.mem_powersetCard.mp hS).2
    rw [Finset.not_subset] at h
    obtain ⟨e, he, heF⟩ := h
    have he' := Finset.mem_powersetCard.mp he
    exact ⟨e, Finset.mem_sdiff.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, he'.2⟩, heF⟩,
      he'.1⟩
  · have hsub : F ⊆ (Finset.univ : Finset (Fin N)).powersetCard 3 := fun e he =>
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hF e he⟩
    rw [Finset.card_sdiff_add_card_eq_card hsub, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin]

private def tetSix_tab5 : List (Finset (Fin 5) × List ℕ) :=
  [({0, 1, 2, 3}, [7, 11, 13, 14]),
   ({0, 1, 2, 4}, [7, 19, 21, 22]),
   ({0, 1, 3, 4}, [11, 19, 25, 26]),
   ({0, 2, 3, 4}, [13, 21, 25, 28]),
   ({1, 2, 3, 4}, [14, 22, 26, 28])]

private def tetSix_tab6 : List (Finset (Fin 6) × List ℕ) :=
  [({0, 1, 2, 3}, [7, 11, 13, 14]),
   ({0, 1, 2, 4}, [7, 19, 21, 22]),
   ({0, 1, 2, 5}, [7, 35, 37, 38]),
   ({0, 1, 3, 4}, [11, 19, 25, 26]),
   ({0, 1, 3, 5}, [11, 35, 41, 42]),
   ({0, 1, 4, 5}, [19, 35, 49, 50]),
   ({0, 2, 3, 4}, [13, 21, 25, 28]),
   ({0, 2, 3, 5}, [13, 37, 41, 44]),
   ({0, 2, 4, 5}, [21, 37, 49, 52]),
   ({0, 3, 4, 5}, [25, 41, 49, 56]),
   ({1, 2, 3, 4}, [14, 22, 26, 28]),
   ({1, 2, 3, 5}, [14, 38, 42, 44]),
   ({1, 2, 4, 5}, [22, 38, 50, 52]),
   ({1, 3, 4, 5}, [26, 42, 50, 56]),
   ({2, 3, 4, 5}, [28, 44, 52, 56])]

private def tetSix_known : List (List ℕ × Finset (Fin 6) × Finset (Fin 6) × Finset (Fin 6)) :=
  [([7, 11, 28, 44, 49, 50], {0, 1}, {2, 3}, {4, 5}),
   ([13, 14, 19, 35, 52, 56], {0, 1}, {4, 5}, {2, 3}),
   ([7, 19, 28, 41, 42, 52], {0, 1}, {2, 4}, {3, 5}),
   ([11, 21, 22, 35, 44, 56], {0, 1}, {3, 5}, {2, 4}),
   ([7, 25, 26, 35, 44, 52], {0, 1}, {2, 5}, {3, 4}),
   ([11, 19, 28, 37, 38, 56], {0, 1}, {3, 4}, {2, 5}),
   ([7, 13, 26, 42, 49, 52], {0, 2}, {1, 3}, {4, 5}),
   ([11, 14, 21, 37, 50, 56], {0, 2}, {4, 5}, {1, 3}),
   ([7, 21, 26, 41, 44, 50], {0, 2}, {1, 4}, {3, 5}),
   ([13, 19, 22, 37, 42, 56], {0, 2}, {3, 5}, {1, 4}),
   ([7, 25, 28, 37, 42, 50], {0, 2}, {1, 5}, {3, 4}),
   ([13, 21, 26, 35, 38, 56], {0, 2}, {3, 4}, {1, 5}),
   ([11, 13, 22, 38, 49, 56], {0, 3}, {1, 2}, {4, 5}),
   ([7, 14, 25, 41, 50, 52], {0, 3}, {4, 5}, {1, 2}),
   ([11, 22, 25, 37, 44, 50], {0, 3}, {1, 4}, {2, 5}),
   ([13, 19, 26, 38, 41, 52], {0, 3}, {2, 5}, {1, 4}),
   ([11, 21, 28, 38, 41, 50], {0, 3}, {1, 5}, {2, 4}),
   ([13, 22, 25, 35, 42, 52], {0, 3}, {2, 4}, {1, 5}),
   ([14, 19, 21, 38, 41, 56], {0, 4}, {1, 2}, {3, 5}),
   ([7, 22, 25, 42, 44, 49], {0, 4}, {3, 5}, {1, 2}),
   ([14, 19, 25, 37, 42, 52], {0, 4}, {1, 3}, {2, 5}),
   ([11, 21, 26, 38, 44, 49], {0, 4}, {2, 5}, {1, 3}),
   ([13, 19, 28, 38, 42, 49], {0, 4}, {1, 5}, {2, 3}),
   ([14, 21, 25, 35, 44, 50], {0, 4}, {2, 3}, {1, 5}),
   ([14, 22, 25, 35, 37, 56], {0, 5}, {1, 2}, {3, 4}),
   ([7, 26, 28, 38, 41, 49], {0, 5}, {3, 4}, {1, 2}),
   ([14, 21, 26, 35, 41, 52], {0, 5}, {1, 3}, {2, 4}),
   ([11, 22, 28, 37, 42, 49], {0, 5}, {2, 4}, {1, 3}),
   ([13, 22, 26, 35, 44, 49], {0, 5}, {1, 4}, {2, 3}),
   ([14, 19, 28, 37, 41, 50], {0, 5}, {2, 3}, {1, 4})]

private def tetSix_ok (ch : List ℕ) : Bool :=
  tetSix_known.any (fun k => ch.all (fun c => k.1.contains c) && k.1.all (fun c => ch.contains c))

private theorem tetSix_htab5 : ∀ p ∈ tetSix_tab5, p.1.card = 4 ∧
    ∀ e ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, e ⊆ p.1 → tetSix_enc e ∈ p.2 := by
  decide +kernel

private theorem tetSix_hinj5 : ∀ e ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3,
    ∀ f ∈ (Finset.univ : Finset (Fin 5)).powersetCard 3, tetSix_enc e = tetSix_enc f → e = f := by
  decide +kernel

private theorem tetSix_htab6 : ∀ p ∈ tetSix_tab6, p.1.card = 4 ∧
    ∀ e ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3, e ⊆ p.1 → tetSix_enc e ∈ p.2 := by
  decide +kernel

private theorem tetSix_hinj6 : ∀ e ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3,
    ∀ f ∈ (Finset.univ : Finset (Fin 6)).powersetCard 3, tetSix_enc e = tetSix_enc f → e = f := by
  decide +kernel

private theorem tetSix_low5 : ∀ n < 3,
    tetSix_srch (tetSix_tab5.map Prod.snd) (fun _ => false) n [] = true := by
  decide +kernel

private theorem tetSix_low6 : ∀ n < 6,
    tetSix_srch (tetSix_tab6.map Prod.snd) (fun _ => false) n [] = true := by
  decide +kernel

private theorem tetSix_exact6 :
    tetSix_srch (tetSix_tab6.map Prod.snd) tetSix_ok 6 [] = true := by
  decide +kernel

private theorem tetSix_knownOK : ∀ k ∈ tetSix_known,
    k.2.1.card = 2 ∧ k.2.2.1.card = 2 ∧ k.2.2.2.card = 2 ∧
    Disjoint k.2.1 k.2.2.1 ∧ Disjoint k.2.2.1 k.2.2.2 ∧ Disjoint k.2.2.2 k.2.1 ∧
    k.2.1 ∪ k.2.2.1 ∪ k.2.2.2 = Finset.univ ∧
    (((Finset.univ : Finset (Fin 6)).powersetCard 3).filter (fun e =>
          ((e ∩ k.2.1).card = 2 ∧ (e ∩ k.2.2.1).card = 1) ∨
          ((e ∩ k.2.2.1).card = 2 ∧ (e ∩ k.2.2.2).card = 1) ∨
          ((e ∩ k.2.2.2).card = 2 ∧ (e ∩ k.2.1).card = 1))).image tetSix_enc = k.1.toFinset := by
  decide +kernel

theorem Conjectures.TuranHypergraphs.TetrahedronOrderSixUniqueness : (by
  classical
  exact
    (∀ F : Finset (Finset (Fin 4)), (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin 4), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) → F.card ≤ 3) ∧
    (∀ F : Finset (Finset (Fin 5)), (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin 5), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) → F.card ≤ 7) ∧
    (∀ F : Finset (Finset (Fin 6)), (∀ e ∈ F, e.card = 3) →
      (∀ S : Finset (Fin 6), S.card = 4 → ¬ S.powersetCard 3 ⊆ F) → F.card ≤ 14) ∧
    (∀ C : Finset (Finset (Fin 6)),
      C ⊆ (Finset.univ : Finset (Fin 6)).powersetCard 3 →
      (∀ S ∈ (Finset.univ : Finset (Fin 6)).powersetCard 4, ∃ e ∈ C, e ⊆ S) →
      C.card = 6 →
      ∃ V0 V1 V2 : Finset (Fin 6),
        V0.card = 2 ∧ V1.card = 2 ∧ V2.card = 2 ∧
        Disjoint V0 V1 ∧ Disjoint V1 V2 ∧ Disjoint V2 V0 ∧
        V0 ∪ V1 ∪ V2 = Finset.univ ∧
        C = ((Finset.univ : Finset (Fin 6)).powersetCard 3).filter (fun e =>
          ((e ∩ V0).card = 2 ∧ (e ∩ V1).card = 1) ∨
          ((e ∩ V1).card = 2 ∧ (e ∩ V2).card = 1) ∨
          ((e ∩ V2).card = 2 ∧ (e ∩ V0).card = 1)))) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F hF hfree
    have h := hfree Finset.univ (by simp)
    have hsub : F ⊆ (Finset.univ : Finset (Fin 4)).powersetCard 3 := fun e he =>
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hF e he⟩
    have hlt : F.card < ((Finset.univ : Finset (Fin 4)).powersetCard 3).card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => h heq.ge⟩)
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hlt
    have : Nat.choose 4 3 = 4 := by decide
    omega
  · intro F hF hfree
    obtain ⟨hC, hcov, hcard⟩ := tetSix_compl F hF hfree
    have h10 : Nat.choose 5 3 = 10 := by decide
    by_contra hcon
    have hlt : ((Finset.univ : Finset (Fin 5)).powersetCard 3 \ F).card < 3 := by omega
    obtain ⟨ch, hok, -⟩ := tetSix_main tetSix_tab5 tetSix_htab5 tetSix_hinj5 (fun _ => false) _
      (tetSix_low5 _ hlt) _ hC hcov rfl
    exact Bool.false_ne_true hok
  · intro F hF hfree
    obtain ⟨hC, hcov, hcard⟩ := tetSix_compl F hF hfree
    have h20 : Nat.choose 6 3 = 20 := by decide
    by_contra hcon
    have hlt : ((Finset.univ : Finset (Fin 6)).powersetCard 3 \ F).card < 6 := by omega
    obtain ⟨ch, hok, -⟩ := tetSix_main tetSix_tab6 tetSix_htab6 tetSix_hinj6 (fun _ => false) _
      (tetSix_low6 _ hlt) _ hC hcov rfl
    exact Bool.false_ne_true hok
  · intro C hC hcov hcard
    obtain ⟨ch, hok, hch⟩ := tetSix_main tetSix_tab6 tetSix_htab6 tetSix_hinj6 tetSix_ok 6
      tetSix_exact6 C hC hcov hcard
    unfold tetSix_ok at hok
    obtain ⟨k, hk, hk2⟩ := List.any_eq_true.mp hok
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hk2
    have hck : ch.toFinset = k.1.toFinset := by
      ext x
      simp only [List.mem_toFinset]
      constructor
      · intro hx; simpa using hk2.1 x hx
      · intro hx; simpa using hk2.2 x hx
    obtain ⟨c0, c1, c2, d01, d12, d20, hun, himg⟩ := tetSix_knownOK k hk
    refine ⟨k.2.1, k.2.2.1, k.2.2.2, c0, c1, c2, d01, d12, d20, hun, ?_⟩
    have himg' : C.image tetSix_enc = _ := (hch.symm.trans hck).trans himg.symm
    ext e
    constructor
    · intro he
      have h1 : tetSix_enc e ∈ C.image tetSix_enc := Finset.mem_image_of_mem _ he
      rw [himg'] at h1
      obtain ⟨f, hf, hfe⟩ := Finset.mem_image.mp h1
      have := tetSix_hinj6 f (Finset.mem_filter.mp hf).1 e (hC he) hfe
      subst this
      convert hf
    · intro he
      have he' : e ∈ ((Finset.univ : Finset (Fin 6)).powersetCard 3).filter (fun e =>
          ((e ∩ k.2.1).card = 2 ∧ (e ∩ k.2.2.1).card = 1) ∨
          ((e ∩ k.2.2.1).card = 2 ∧ (e ∩ k.2.2.2).card = 1) ∨
          ((e ∩ k.2.2.2).card = 2 ∧ (e ∩ k.2.1).card = 1)) := by convert he
      have h1 : tetSix_enc e ∈ C.image tetSix_enc := by
        rw [himg']; exact Finset.mem_image_of_mem _ he'
      obtain ⟨f, hf, hfe⟩ := Finset.mem_image.mp h1
      have := tetSix_hinj6 f (hC hf) e (Finset.mem_filter.mp he').1 hfe
      subst this
      exact hf
