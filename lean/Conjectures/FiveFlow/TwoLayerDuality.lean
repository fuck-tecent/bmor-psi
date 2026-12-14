import Mathlib

theorem Conjectures.FiveFlow.TwoLayerDuality : (by
  classical
  exact ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] (t h : E → V),
    let K : Type := ZMod 5
    let Cut : (E → V) → (E → V) → Finset V → Finset E := fun t h S => Finset.univ.filter (fun e => ¬(t e ∈ S ↔ h e ∈ S))
    let Arc : (E → Prop) → (E → Prop) → V → V → Prop := fun p q x y => ∃ e, (p e ∧ t e = x ∧ h e = y) ∨ (q e ∧ h e = x ∧ t e = y)
    let Reach : (E → Prop) → (E → Prop) → V → V → Prop := fun p q => Relation.ReflTransGen (Arc p q)
    let Safe : E → (E → K) → K → E → Prop := fun d f a e => e ≠ d ∧ f e + a ≠ 0
    let Single : E → (E → K) → K → E → V → V → Prop := fun d f a b => Reach (fun e => Safe d f a e ∨ (e=b ∧ b≠d)) (fun e => Safe d f (-a) e ∨ (e=b ∧ b≠d))
    let Rim : E → Finset V → Finset E := fun d S => (Cut t h S).erase d
    let Wall : E → (E → K) → K → Finset V → Prop := fun d f a S => h d ∈ S ∧ t d ∉ S ∧ ∀ e ∈ Rim d S, (if t e ∈ S then f e else -f e) = -a
    let Double : E → (E → K) → K → Prop := fun d f a => ∃ S T, S ⊆ T ∧ Wall d f a S ∧ Wall d f a T ∧ Disjoint (Rim d S) (Rim d T)
    (∀ d f a, (Double d f a ↔ (∀ b, ¬ Single d f a b (h d) (t d))))) := by
  classical
  intro V E _ _ _ _ t h K Cut Arc Reach Safe Single Rim Wall Double d f a
  constructor
  · rintro ⟨S, T, _, hs, ht, hdis⟩ b hb
    have cross (U : Finset V) (hu : Wall d f a U) : b ∈ Rim d U := by
      obtain ⟨hh, hnt, hwall⟩ := hu
      by_contra hnb
      have stay (v : V) (hv : Single d f a b (h d) v) : v ∈ U := by
        induction hv with
        | refl => exact hh
        | @tail x y _ hxy ih =>
          by_contra hny
          obtain ⟨e, he⟩ := hxy
          rcases he with ⟨he, h1, h2⟩ | ⟨he, h1, h2⟩
          · subst x
            subst y
            have hc : e ∈ Cut t h U := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, fun hf => hny (hf.mp ih)⟩
            rcases he with ⟨hne, hsafe⟩ | ⟨rfl, hne⟩
            · have hz := hwall e (Finset.mem_erase.mpr ⟨hne, hc⟩)
              rw [ite_eq_left ih] at hz
              exact hsafe (by rw [hz, neg_add_cancel])
            · exact hnb (Finset.mem_erase.mpr ⟨hne, hc⟩)
          · subst x
            subst y
            have hc : e ∈ Cut t h U := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, fun hf => hny (hf.mpr ih)⟩
            rcases he with ⟨hne, hsafe⟩ | ⟨rfl, hne⟩
            · have hz := hwall e (Finset.mem_erase.mpr ⟨hne, hc⟩)
              rw [ite_eq_right hny, neg_inj] at hz
              exact hsafe (by rw [hz, add_neg_cancel])
            · exact hnb (Finset.mem_erase.mpr ⟨hne, hc⟩)
      exact hnt (stay (t d) hb)
    exact Finset.disjoint_left.mp hdis (cross S hs) (cross T ht)
  · intro hn
    let p := Safe d f a
    let q := Safe d f (-a)
    let S := Finset.univ.filter (Reach p q (h d))
    let T := Finset.univ.filter (fun v => ∃ b, Single d f a b (h d) v)
    have incl (v : V) (b : E) (hv : v ∈ S) : Single d f a b (h d) v := by
      have hr : Reach p q (h d) v := (Finset.mem_filter.mp hv).2
      clear hv
      induction hr with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ he ih =>
        obtain ⟨e, he⟩ := he
        apply Relation.ReflTransGen.tail ih
        rcases he with ⟨hg, ht, hh⟩ | ⟨hg, hh, ht⟩
        · exact ⟨e, Or.inl ⟨Or.inl hg, ht, hh⟩⟩
        · exact ⟨e, Or.inr ⟨Or.inl hg, hh, ht⟩⟩
    have sub : S ⊆ T := fun v hv =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, incl v d hv⟩
    have start : h d ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    have stop : t d ∉ T := by
      intro ht
      obtain ⟨b, hb⟩ := (Finset.mem_filter.mp ht).2
      exact hn b hb
    have wall (U : Finset V) (hu : h d ∈ U) (ht : t d ∉ U)
        (step : ∀ x y, x ∈ U → Arc p q x y → y ∈ U) : Wall d f a U := by
      refine ⟨hu, ht, ?_⟩
      intro e he
      obtain ⟨hd, hc⟩ := Finset.mem_erase.mp he
      have hcross := (Finset.mem_filter.mp hc).2
      by_cases ht' : t e ∈ U
      · rw [ite_eq_left ht']
        apply eq_neg_of_add_eq_zero_left
        by_contra hbad
        have hh : h e ∈ U := step _ _ ht' ⟨e, Or.inl ⟨⟨hd, hbad⟩, rfl, rfl⟩⟩
        exact hcross (iff_of_true ht' hh)
      · have hh : h e ∈ U := by
          by_contra hbad
          exact hcross (iff_of_false ht' hbad)
        rw [ite_eq_right ht', neg_inj]
        apply sub_eq_zero.mp
        rw [sub_eq_add_neg]
        by_contra hbad
        exact ht' (step _ _ hh ⟨e, Or.inr ⟨⟨hd, hbad⟩, rfl, rfl⟩⟩)
    refine ⟨S, T, sub, wall S start (fun ht => stop (sub ht)) ?_, wall T (sub start) stop ?_, ?_⟩
    · intro x y hx hxy
      have hr : Reach p q (h d) x := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.tail hr hxy⟩
    · intro x y hx hxy
      obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, b, Relation.ReflTransGen.tail hb ?_⟩
      obtain ⟨e, he⟩ := hxy
      rcases he with ⟨hg, ht, hh⟩ | ⟨hg, hh, ht⟩
      · exact ⟨e, Or.inl ⟨Or.inl hg, ht, hh⟩⟩
      · exact ⟨e, Or.inr ⟨Or.inl hg, hh, ht⟩⟩
    · apply Finset.disjoint_left.mpr
      intro e hs ht
      obtain ⟨hd, hc⟩ := Finset.mem_erase.mp hs
      have hcross := (Finset.mem_filter.mp hc).2
      have ht' := (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).2
      apply ht'
      by_cases he : t e ∈ S
      · exact iff_of_true (sub he) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e,
          Relation.ReflTransGen.tail (incl _ e he) ⟨e, Or.inl ⟨Or.inr ⟨rfl, hd⟩, rfl, rfl⟩⟩⟩)
      · have hh : h e ∈ S := by
          by_contra hbad
          exact hcross (iff_of_false he hbad)
        exact iff_of_true (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e,
          Relation.ReflTransGen.tail (incl _ e hh) ⟨e, Or.inr ⟨Or.inr ⟨rfl, hd⟩, rfl, rfl⟩⟩⟩) (sub hh)
